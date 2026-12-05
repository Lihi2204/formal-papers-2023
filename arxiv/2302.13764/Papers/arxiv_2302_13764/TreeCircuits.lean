module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Iteration
public import Papers.arxiv_2302_13764.GuardedRecursionCore

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# Balanced Fan-in-2 Tree Combinators and Generalized Wire-Auxiliary Formula Compilation

This module provides reusable algebraic circuit combinators and compilation infrastructure needed
for Section 4 (`Theorem 4.18`, `Corollary 4.19`) and Section 5 (`Theorem 5.2`, `Theorem 5.3`):

* Input-support invariance (`eval_eq_of_eq_on_inputSupport`) for fan-in-2 constant-depth lower
  bounds (`NC^0`).
* Balanced binary-tree fan-in-2 aggregators (`treeBigSumCirc`, `treeBigProdCirc`) of logarithmic
  depth `O(log m)` and linear gate overhead.
* Binary and unbounded maximum combinators (`maxCirc`, `bigMaxCirc`) over linearly ordered
  commutative rings.
* Structural preservation lemmas for `Circuit.FanInAtMost`, `Circuit.depth`, and `Circuit.size`
  under `mapInputs`, `comapOutputs`, and `iterate`.
* Unified compilation (`compileNumTermWire`, `compileFormulaWire`) of `FO_R + SUM + PROD` number
  terms and formulae on `n + extra` input wires (where auxiliary symbols may be either static
  constants or live input wires from outer `GFR^i` bindings), targeting either constant depth
  (`AC`, `bounded = false`) or `O(log n)` depth with fan-in `≤ 2` (`NC`, `bounded = true`).
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits PaperLib.OrderedRingCircuit

public section

universe u

/-! ## Input-Support Evaluation Invariance -/

private theorem program_trace_eq_of_eq_on_wireSupport {σ : Signature.{u}} {U : Type*}
    (I : Interpretation σ U) {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) {x y : Fin n → U} (w : Wire n g),
      (∀ i ∈ p.wireSupport w, x i = y i) →
      p.trace I x w = p.trace I y w
  | 0, .empty, x, y, .input i, h => h i (by simp [Program.wireSupport_input])
  | 0, .empty, _, _, .gate j, _ => j.elim0
  | g + 1, .gate p line, x, y, w, h => by
    cases w with
    | input i => exact h i (by simp [Program.wireSupport_input])
    | gate j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Program.trace_gate_last, Program.trace_gate_last]
        congr 1
        funext a
        apply program_trace_eq_of_eq_on_wireSupport I p (line.wires a)
        intro i hi
        apply h i
        rw [Program.wireSupport_gate_last, Line.mem_inputSupport]
        exact ⟨a, hi⟩
      | cast j' =>
        have hcast : (Wire.gate j'.castSucc : Wire n (g + 1)) = (Wire.gate j').castSucc := rfl
        rw [hcast, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        apply program_trace_eq_of_eq_on_wireSupport I p (.gate j')
        intro i hi
        apply h i
        rw [hcast, Program.wireSupport_gate_castSucc]
        exact hi

/-- A circuit's evaluation depends only on the coordinates in `C.inputSupport`. -/
theorem eval_eq_of_eq_on_inputSupport {σ : Signature.{u}} {U : Type*}
    (I : Interpretation σ U) {n m : ℕ} (C : Circuit σ n m) {x y : Fin n → U}
    (h : ∀ i ∈ C.inputSupport, x i = y i) :
    C.eval I x = C.eval I y := by
  funext j
  apply program_trace_eq_of_eq_on_wireSupport I C.program (C.outputs j)
  intro i hi
  exact h i (Circuit.mem_inputSupport.mpr ⟨j, hi⟩)

/-- Structural preservation and depth lemmas for `mapInputs`, `comapOutputs`, and `iterate`. -/
private theorem program_fanInAtMost_mapInputs {σ : Signature.{u}} {n n' r : ℕ}
    (f : Fin n → Fin n') :
    ∀ {g : ℕ} {p : Program σ n g}, p.FanInAtMost r → (p.mapInputs f).FanInAtMost r
  | 0, .empty, _ => trivial
  | _ + 1, .gate _ _, h => ⟨program_fanInAtMost_mapInputs f h.1, h.2⟩

theorem fanInAtMost_mapInputs {σ : Signature.{u}} {n n' m r : ℕ}
    {C : Circuit σ n m} (h : C.FanInAtMost r) (f : Fin n → Fin n') :
    (C.mapInputs f).FanInAtMost r := program_fanInAtMost_mapInputs f h

theorem fanInAtMost_comapOutputs {σ : Signature.{u}} {n m m' r : ℕ}
    {C : Circuit σ n m} (h : C.FanInAtMost r) (f : Fin m' → Fin m) :
    (C.comapOutputs f).FanInAtMost r := h

theorem fanInAtMost_iterate {σ : Signature.{u}} {m r : ℕ}
    {C : Circuit σ m m} (h : C.FanInAtMost r) : ∀ t : ℕ, (C.iterate t).FanInAtMost r
  | 0 => Circuit.fanInAtMost_wiring id r
  | t + 1 => h.comp (fanInAtMost_iterate h t)

private theorem program_wireDepths_mapInputs {σ : Signature.{u}} {n n' : ℕ}
    (f : Fin n → Fin n') :
    ∀ {g : ℕ} (p : Program σ n g) (w : Wire n g),
      (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w
  | 0, .empty, .input _ => rfl
  | 0, .empty, .gate j => j.elim0
  | g + 1, .gate p line, w => by
    cases w with
    | input _ => rfl
    | gate j =>
      induction j using Fin.lastCases with
      | last =>
        change ((p.mapInputs f).gate (line.mapInputs f)).wireDepths (.gate (Fin.last g)) = _
        rw [Program.wireDepths_gateWire, Program.depths_gate_last,
          Program.wireDepths_gateWire, Program.depths_gate_last]
        apply le_antisymm
        · have hpos := Line.depth_pos line p.wireDepths
          have hle : (line.mapInputs f).depth (p.mapInputs f).wireDepths ≤
              (line.depth p.wireDepths - 1) + 1 := by
            refine (Line.depth_le_add_one_iff (line.mapInputs f) (p.mapInputs f).wireDepths).mpr
              fun a => ?_
            have h1 := (Line.depth_le_add_one_iff line p.wireDepths
              (d := line.depth p.wireDepths - 1)).mp (by omega) a
            change (p.mapInputs f).wireDepths ((line.wires a).mapInputs f) ≤ _
            rw [program_wireDepths_mapInputs f p (line.wires a)]
            exact h1
          omega
        · have hpos := Line.depth_pos (line.mapInputs f) (p.mapInputs f).wireDepths
          have hle : line.depth p.wireDepths ≤
              ((line.mapInputs f).depth (p.mapInputs f).wireDepths - 1) + 1 := by
            refine (Line.depth_le_add_one_iff line p.wireDepths).mpr fun a => ?_
            have h1 := (Line.depth_le_add_one_iff (line.mapInputs f) (p.mapInputs f).wireDepths
              (d := (line.mapInputs f).depth (p.mapInputs f).wireDepths - 1)).mp (by omega) a
            change p.wireDepths (line.wires a) ≤ _
            rw [← program_wireDepths_mapInputs f p (line.wires a)]
            exact h1
          omega
      | cast j' =>
        have h1 : (Wire.gate j'.castSucc : Wire n (g + 1)).mapInputs f =
            ((Wire.gate j' : Wire n g).mapInputs f).castSucc := rfl
        have h2 : (Wire.gate j'.castSucc : Wire n (g + 1)) = (Wire.gate j' : Wire n g).castSucc :=
          rfl
        change ((p.mapInputs f).gate (line.mapInputs f)).wireDepths
            ((Wire.gate j'.castSucc).mapInputs f) = _
        rw [h1, Program.wireDepths_gate_castSucc, h2, Program.wireDepths_gate_castSucc]
        exact program_wireDepths_mapInputs f p (.gate j')

theorem depth_mapInputs_le {σ : Signature.{u}} {n n' m : ℕ}
    (C : Circuit σ n m) (f : Fin n → Fin n') :
    (C.mapInputs f).depth ≤ C.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  change (C.program.mapInputs f).wireDepths ((C.outputs j).mapInputs f) ≤ C.depth
  rw [program_wireDepths_mapInputs]
  exact C.outputDepths_le_depth j

theorem depth_comapOutputs_le {σ : Signature.{u}} {n m m' : ℕ}
    (C : Circuit σ n m) (f : Fin m' → Fin m) : (C.comapOutputs f).depth ≤ C.depth :=
  (Circuit.depth_le_iff _).mpr fun j => C.outputDepths_le_depth (f j)

@[simp]
theorem size_mapInputs {σ : Signature.{u}} {n n' m : ℕ} (C : Circuit σ n m) (f : Fin n → Fin n') :
    (C.mapInputs f).size = C.size := rfl

@[simp]
theorem size_comapOutputs {σ : Signature.{u}} {n m m' : ℕ} (C : Circuit σ n m)
    (f : Fin m' → Fin m) : (C.comapOutputs f).size = C.size := rfl

/-- The depth of any program is at most its gate count. -/
theorem program_depth_le_size {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) :
    p.depth ≤ g := by
  induction p with
  | empty => simp
  | @gate g q line ih =>
    rw [Program.depth_gate]
    refine max_le (ih.trans (Nat.le_succ g)) ?_
    refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
    exact (q.wireDepths_le_depth _).trans ih

/-! ## Binary and Unbounded Maximum Combinators -/

/-- Fan-in-2 algebraic circuit computing `max a b = a + χ[a < b] * (b + (-1) * a)`. -/
def maxCirc {R : Type u} [CommRing R] {n : ℕ}
    (c₁ c₂ : AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  addCirc c₁ (mulCirc (ltCirc c₁ c₂) (addCirc c₂ (mulCirc (constCirc n (-1)) c₁)))

theorem eval_maxCirc {R : Type u} [CommRing R] [LinearOrder R] {n : ℕ}
    (c₁ c₂ : AlgebraicCircuit R n 1) (x : Fin n → R) :
    (maxCirc c₁ c₂).eval (algInterpretation R) x 0 =
      max (c₁.eval (algInterpretation R) x 0) (c₂.eval (algInterpretation R) x 0) := by
  simp only [maxCirc, eval_addCirc, eval_mulCirc, eval_ltCirc, eval_constCirc]
  by_cases h : c₁.eval (algInterpretation R) x 0 < c₂.eval (algInterpretation R) x 0
  · simp only [h, ↓reduceIte, one_mul, neg_one_mul]
    rw [max_eq_right (le_of_lt h)]
    ring
  · simp [h, max_eq_left (not_lt.mp h)]

theorem size_maxCirc {R : Type u} [CommRing R] {n : ℕ}
    (c₁ c₂ : AlgebraicCircuit R n 1) :
    (maxCirc c₁ c₂).size = 3 * c₁.size + 2 * c₂.size + 6 := by
  simp only [maxCirc, size_addCirc, size_mulCirc, size_ltCirc, size_constCirc]
  ring

theorem depth_maxCirc_le {R : Type u} [CommRing R] {n D : ℕ}
    (c₁ c₂ : AlgebraicCircuit R n 1) (h₁ : c₁.depth ≤ D) (h₂ : c₂.depth ≤ D) :
    (maxCirc c₁ c₂).depth ≤ D + 5 := by
  have hlt : (ltCirc c₁ c₂).depth ≤ D + 3 := (depth_ltCirc_le c₁ c₂ h₁ h₂).trans (by omega)
  have hneg : (mulCirc (constCirc n (-1 : R)) c₁).depth ≤ D + 2 :=
    depth_mulCirc_le _ _ (by rw [depth_constCirc]; omega) (by omega)
  have hsub : (addCirc c₂ (mulCirc (constCirc n (-1 : R)) c₁)).depth ≤ D + 3 :=
    depth_addCirc_le c₂ _ (by omega) hneg
  have hmul : (mulCirc (ltCirc c₁ c₂) (addCirc c₂ (mulCirc (constCirc n (-1 : R)) c₁))).depth ≤
      D + 4 := depth_mulCirc_le _ _ hlt hsub
  exact depth_addCirc_le c₁ _ (by omega) hmul

theorem fanIn_maxCirc {R : Type u} [CommRing R] {n r : ℕ}
    (c₁ c₂ : AlgebraicCircuit R n 1)
    (h₁ : c₁.FanInAtMost r) (h₂ : c₂.FanInAtMost r) (hr : 2 ≤ r) :
    (maxCirc c₁ c₂).FanInAtMost r :=
  fanIn_addCirc _ _ h₁
    (fanIn_mulCirc _ _ (fanIn_ltCirc _ _ h₁ h₂ hr)
      (fanIn_addCirc _ _ h₂ (fanIn_mulCirc _ _ (fanIn_constCirc _ _ _) h₁ hr) hr) hr) hr

/-- Constant-depth unbounded-fan-in circuit computing the maximum of a nonempty family
`cs : Fin (m + 1) → AlgebraicCircuit R n 1`:
`∑ j, (∏ k < j, χ[c_k < c_j]) * (∏ k > j, χ[¬ (c_j < c_k)]) * c_j`. -/
noncomputable def bigMaxCirc {R : Type u} [CommRing R] {n m : ℕ}
    (cs : Fin (m + 1) → AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  let isFirstMax (j : Fin (m + 1)) : AlgebraicCircuit R n 1 :=
    bigProdCirc fun k : Fin (m + 1) =>
      if k < j then ltCirc (cs k) (cs j)
      else if j < k then notCirc (ltCirc (cs j) (cs k))
      else constCirc n 1
  bigSumCirc fun j : Fin (m + 1) => mulCirc (isFirstMax j) (cs j)

theorem eval_bigMaxCirc {R : Type u} [CommRing R] [LinearOrder R] {n m : ℕ}
    (cs : Fin (m + 1) → AlgebraicCircuit R n 1) (x : Fin n → R) :
    (bigMaxCirc cs).eval (algInterpretation R) x 0 =
      ((Finset.univ : Finset (Fin (m + 1))).image
        (fun j => (cs j).eval (algInterpretation R) x 0)).max'
        (Finset.univ_nonempty.image _) := by
  let v : Fin (m + 1) → R := fun j => (cs j).eval (algInterpretation R) x 0
  let M : R := (Finset.univ.image v).max' (Finset.univ_nonempty.image v)
  have hMle : ∀ j, v j ≤ M :=
    fun j => Finset.le_max' _ _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
  have hMex : ∃ j : Fin (m + 1), v j = M := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image v))
    exact ⟨j, hj⟩
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => v j = M)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hMex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin (m + 1) := S.min' hSne
  have hj₀Mem : v j₀ = M := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hj₀Min : ∀ k : Fin (m + 1), k < j₀ → v k < M := by
    intro k hk
    have hne : v k ≠ M := fun heq =>
      not_le_of_gt hk (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩))
    exact lt_of_le_of_ne (hMle k) hne
  have hind : ∀ j : Fin (m + 1),
      (bigProdCirc fun k : Fin (m + 1) =>
        if k < j then ltCirc (cs k) (cs j)
        else if j < k then notCirc (ltCirc (cs j) (cs k))
        else constCirc n 1).eval (algInterpretation R) x 0 =
      if j = j₀ then (1 : R) else 0 := by
    intro j
    rw [eval_bigProdCirc]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun k _ => ?_
      split_ifs with h1 h2
      · simp [eval_ltCirc, v, hj₀Mem, hj₀Min k h1]
      · have hnot : ¬ v j₀ < v k := by rw [hj₀Mem]; exact not_lt.mpr (hMle k)
        simp [eval_notCirc, eval_ltCirc, v, hnot]
      · simp [eval_constCirc]
    · simp only [hj, ↓reduceIte]
      refine Finset.prod_eq_zero (i := j₀) (Finset.mem_univ j₀) ?_
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hnot1 : ¬ j₀ < j := not_lt.mpr (le_of_lt hlt)
        have hltVal : v j < v j₀ := by rw [hj₀Mem]; exact hj₀Min j hlt
        simp [hnot1, hlt, eval_notCirc, eval_ltCirc, v, hltVal]
      · have hnotLt : ¬ v j₀ < v j := by rw [hj₀Mem]; exact not_lt.mpr (hMle j)
        simp [hgt, eval_ltCirc, v, hnotLt]
  simp only [bigMaxCirc, eval_bigSumCirc, eval_mulCirc]
  rw [Finset.sum_eq_single j₀]
  · rw [hind j₀]
    simp only [↓reduceIte, one_mul]
    exact hj₀Mem
  · intro j _ hne
    rw [hind j]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

theorem depth_bigMaxCirc_le {R : Type u} [CommRing R] {n m D : ℕ}
    (cs : Fin (m + 1) → AlgebraicCircuit R n 1) (hD : ∀ j, (cs j).depth ≤ D) :
    (bigMaxCirc cs).depth ≤ D + 7 := by
  refine (depth_bigSumCirc_le _ (D := D + 6) fun j => ?_).trans (by omega)
  have hprod : (bigProdCirc fun k : Fin (m + 1) =>
      if k < j then ltCirc (cs k) (cs j)
      else if j < k then notCirc (ltCirc (cs j) (cs k))
      else constCirc n 1).depth ≤ D + 5 := by
    refine (depth_bigProdCirc_le _ (D := D + 4) fun k => ?_).trans (by omega)
    split_ifs
    · exact (depth_ltCirc_le _ _ (hD k) (hD j)).trans (by omega)
    · exact (depth_notCirc_le _ (depth_ltCirc_le _ _ (hD j) (hD k))).trans (by omega)
    · rw [depth_constCirc]; omega
  exact depth_mulCirc_le _ _ hprod ((hD j).trans (by omega))

theorem size_bigMaxCirc_le {R : Type u} [CommRing R] {n m S : ℕ}
    (cs : Fin (m + 1) → AlgebraicCircuit R n 1) (hS : ∀ j, (cs j).size ≤ S) :
    (bigMaxCirc cs).size ≤ (m + 1) * ((m + 1) * (2 * S + 5) + S + 2) + 1 := by
  unfold bigMaxCirc
  have hsum := size_bigSumCirc_le
    (fun j : Fin (m + 1) =>
      mulCirc (bigProdCirc fun k : Fin (m + 1) =>
        if k < j then ltCirc (cs k) (cs j)
        else if j < k then notCirc (ltCirc (cs j) (cs k))
        else constCirc n 1) (cs j))
    (S := (m + 1) * (2 * S + 5) + S + 2) fun j => by
      rw [size_mulCirc]
      have hprod := size_bigProdCirc_le
        (fun k : Fin (m + 1) =>
          if k < j then ltCirc (cs k) (cs j)
          else if j < k then notCirc (ltCirc (cs j) (cs k))
          else constCirc n 1)
        (S := 2 * S + 5) fun k => by
          split_ifs
          · rw [size_ltCirc]; have := hS k; have := hS j; omega
          · rw [size_notCirc, size_ltCirc]; have := hS j; have := hS k; omega
          · rw [size_constCirc]; omega
      rw [Fintype.card_fin] at hprod
      have := hS j
      omega
  simpa only [Fintype.card_fin] using hsum

theorem fanIn_bigMaxCirc {R : Type u} [CommRing R] {n m r : ℕ}
    (cs : Fin (m + 1) → AlgebraicCircuit R n 1)
    (hF : ∀ j, (cs j).FanInAtMost r) (hm : m + 1 ≤ r) (hr : 2 ≤ r) :
    (bigMaxCirc cs).FanInAtMost r := by
  unfold bigMaxCirc
  refine fanIn_bigSumCirc _ (fun j => fanIn_mulCirc _ _ ?_ (hF j) hr) (by simpa using hm)
  refine fanIn_bigProdCirc _ (fun k => ?_) (by simpa using hm)
  split_ifs
  · exact fanIn_ltCirc _ _ (hF k) (hF j) hr
  · exact fanIn_notCirc _ (fanIn_ltCirc _ _ (hF j) (hF k) hr) hr
  · exact fanIn_constCirc _ _ r

/-! ## Balanced Fan-in-2 Binary Tree Sum and Product Combinators -/

/-- Pairwise adjacent reduction step for a binary tree over `addCirc` or `mulCirc`. -/
def pairStep {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1) :
    List (AlgebraicCircuit R n 1) → List (AlgebraicCircuit R n 1)
  | [] => []
  | [c] => [c]
  | c₁ :: c₂ :: rest => comb c₁ c₂ :: pairStep comb rest

private theorem pairStep_length {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1) :
    ∀ l : List (AlgebraicCircuit R n 1), (pairStep comb l).length = (l.length + 1) / 2
  | [] => by simp [pairStep]
  | [_] => by simp [pairStep]
  | _ :: _ :: rest => by
    simp only [pairStep, List.length_cons, pairStep_length comb rest]
    omega

private theorem pairStep_sum_eval {R : Type u} [CommRing R] [LT R] {n : ℕ}
    (x : Fin n → R) :
    ∀ l : List (AlgebraicCircuit R n 1),
      ((pairStep addCirc l).map fun c => c.eval (algInterpretation R) x 0).sum =
        (l.map fun c => c.eval (algInterpretation R) x 0).sum
  | [] => rfl
  | [_] => rfl
  | c₁ :: c₂ :: rest => by
    simp only [pairStep, List.map_cons, List.sum_cons, eval_addCirc,
      pairStep_sum_eval x rest, add_assoc]

private theorem pairStep_prod_eval {R : Type u} [CommRing R] [LT R] {n : ℕ}
    (x : Fin n → R) :
    ∀ l : List (AlgebraicCircuit R n 1),
      ((pairStep mulCirc l).map fun c => c.eval (algInterpretation R) x 0).prod =
        (l.map fun c => c.eval (algInterpretation R) x 0).prod
  | [] => rfl
  | [_] => rfl
  | c₁ :: c₂ :: rest => by
    simp only [pairStep, List.map_cons, List.prod_cons, eval_mulCirc,
      pairStep_prod_eval x rest, mul_assoc]

private theorem pairStep_depth {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1)
    (hcomb : ∀ c₁ c₂ D, c₁.depth ≤ D → c₂.depth ≤ D → (comb c₁ c₂).depth ≤ D + 1) :
    ∀ (l : List (AlgebraicCircuit R n 1)) (D : ℕ),
      (∀ c ∈ l, c.depth ≤ D) → ∀ c ∈ pairStep comb l, c.depth ≤ D + 1
  | [], _, _, _, hc => nomatch hc
  | [c], D, hD, c', hc' => by
    simp only [pairStep, List.mem_singleton] at hc'
    subst hc'
    exact (hD c' (by simp)).trans (Nat.le_succ D)
  | c₁ :: c₂ :: rest, D, hD, c', hc' => by
    simp only [pairStep, List.mem_cons] at hc'
    rcases hc' with rfl | hmem
    · exact hcomb c₁ c₂ D (hD c₁ (by simp)) (hD c₂ (by simp))
    · exact pairStep_depth comb hcomb rest D (fun c hc => hD c (by simp [hc])) c' hmem

private theorem pairStep_size_sum {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1)
    (hcomb : ∀ c₁ c₂, (comb c₁ c₂).size = c₁.size + c₂.size + 1) :
    ∀ l : List (AlgebraicCircuit R n 1),
      ((pairStep comb l).map Circuit.size).sum ≤ (l.map Circuit.size).sum + l.length / 2
  | [] => by simp [pairStep]
  | [c] => by simp [pairStep]
  | c₁ :: c₂ :: rest => by
    have ih := pairStep_size_sum comb hcomb rest
    simp only [pairStep, List.map_cons, List.sum_cons, List.length_cons, hcomb]
    omega

private theorem pairStep_fanIn {R : Type u} [CommRing R] {n r : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1)
    (hcomb : ∀ c₁ c₂, c₁.FanInAtMost r → c₂.FanInAtMost r → (comb c₁ c₂).FanInAtMost r) :
    ∀ (l : List (AlgebraicCircuit R n 1)),
      (∀ c ∈ l, c.FanInAtMost r) → ∀ c ∈ pairStep comb l, c.FanInAtMost r
  | [], _, _, hc => nomatch hc
  | [c], hF, c', hc' => by
    simp only [pairStep, List.mem_singleton] at hc'
    subst hc'
    exact hF c' (by simp)
  | c₁ :: c₂ :: rest, hF, c', hc' => by
    simp only [pairStep, List.mem_cons] at hc'
    rcases hc' with rfl | hmem
    · exact hcomb c₁ c₂ (hF c₁ (by simp)) (hF c₂ (by simp))
    · exact pairStep_fanIn comb hcomb rest (fun c hc => hF c (by simp [hc])) c' hmem

/-- Iterate `pairStep` `fuel` times to reduce a circuit list into a balanced binary tree. -/
def treeReduce {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1)
    (dflt : R) : ℕ → List (AlgebraicCircuit R n 1) → AlgebraicCircuit R n 1
  | _, [] => constCirc n dflt
  | _, [c] => c
  | 0, c :: _ => c
  | fuel + 1, l => treeReduce comb dflt fuel (pairStep comb l)

private theorem treeReduce_sum_eval {R : Type u} [CommRing R] [LT R] {n : ℕ} (x : Fin n → R) :
    ∀ (fuel : ℕ) (l : List (AlgebraicCircuit R n 1)), l.length ≤ 2 ^ fuel →
      (treeReduce addCirc 0 fuel l).eval (algInterpretation R) x 0 =
        (l.map fun c => c.eval (algInterpretation R) x 0).sum
  | _, [], _ => by simp [treeReduce, eval_constCirc]
  | _, [c], _ => by simp [treeReduce]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | fuel + 1, c₁ :: c₂ :: rest, hlen => by
    have hstepLen : (pairStep addCirc (c₁ :: c₂ :: rest)).length ≤ 2 ^ fuel := by
      rw [pairStep_length]
      rw [pow_succ'] at hlen
      omega
    simpa only [treeReduce, pairStep_sum_eval x (c₁ :: c₂ :: rest)] using
      treeReduce_sum_eval x fuel (pairStep addCirc (c₁ :: c₂ :: rest)) hstepLen

private theorem treeReduce_prod_eval {R : Type u} [CommRing R] [LT R] {n : ℕ} (x : Fin n → R) :
    ∀ (fuel : ℕ) (l : List (AlgebraicCircuit R n 1)), l.length ≤ 2 ^ fuel →
      (treeReduce mulCirc 1 fuel l).eval (algInterpretation R) x 0 =
        (l.map fun c => c.eval (algInterpretation R) x 0).prod
  | _, [], _ => by simp [treeReduce, eval_constCirc]
  | _, [c], _ => by simp [treeReduce]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | fuel + 1, c₁ :: c₂ :: rest, hlen => by
    have hstepLen : (pairStep mulCirc (c₁ :: c₂ :: rest)).length ≤ 2 ^ fuel := by
      rw [pairStep_length]
      rw [pow_succ'] at hlen
      omega
    simpa only [treeReduce, pairStep_prod_eval x (c₁ :: c₂ :: rest)] using
      treeReduce_prod_eval x fuel (pairStep mulCirc (c₁ :: c₂ :: rest)) hstepLen

private theorem treeReduce_depth_le {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1) (dflt : R)
    (hcomb : ∀ c₁ c₂ D, c₁.depth ≤ D → c₂.depth ≤ D → (comb c₁ c₂).depth ≤ D + 1) :
    ∀ (fuel D : ℕ) (l : List (AlgebraicCircuit R n 1)),
      (∀ c ∈ l, c.depth ≤ D) → (treeReduce comb dflt fuel l).depth ≤ D + fuel + 1
  | _, D, [], _ => by simp only [treeReduce, depth_constCirc]; omega
  | _, D, [c], hD => by simp only [treeReduce]; have := hD c (by simp); omega
  | 0, D, c :: _ :: _, hD => by simp only [treeReduce]; have := hD c (by simp); omega
  | fuel + 1, D, c₁ :: c₂ :: rest, hD => by
    have ih := treeReduce_depth_le comb dflt hcomb fuel (D + 1)
      (pairStep comb (c₁ :: c₂ :: rest))
      (pairStep_depth comb hcomb (c₁ :: c₂ :: rest) D hD)
    simp only [treeReduce]
    omega

private theorem treeReduce_size_le {R : Type u} [CommRing R] {n : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1) (dflt : R)
    (hcomb : ∀ c₁ c₂, (comb c₁ c₂).size = c₁.size + c₂.size + 1) :
    ∀ (fuel : ℕ) (l : List (AlgebraicCircuit R n 1)),
      (treeReduce comb dflt fuel l).size ≤ (l.map Circuit.size).sum + l.length + 1
  | _, [] => by simp [treeReduce, size_constCirc]
  | _, [c] => by simp [treeReduce]; omega
  | 0, c :: _ :: _ => by simp [treeReduce]; omega
  | fuel + 1, c₁ :: c₂ :: rest => by
    have ih := treeReduce_size_le comb dflt hcomb fuel (pairStep comb (c₁ :: c₂ :: rest))
    have hstepSz := pairStep_size_sum comb hcomb (c₁ :: c₂ :: rest)
    have hstepLen := pairStep_length comb (c₁ :: c₂ :: rest)
    simp only [treeReduce]
    have hlen : (c₁ :: c₂ :: rest).length = rest.length + 2 := rfl
    omega

private theorem treeReduce_fanIn {R : Type u} [CommRing R] {n r : ℕ}
    (comb : AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1 → AlgebraicCircuit R n 1) (dflt : R)
    (hcomb : ∀ c₁ c₂, c₁.FanInAtMost r → c₂.FanInAtMost r → (comb c₁ c₂).FanInAtMost r) :
    ∀ (fuel : ℕ) (l : List (AlgebraicCircuit R n 1)),
      (∀ c ∈ l, c.FanInAtMost r) → (treeReduce comb dflt fuel l).FanInAtMost r
  | _, [], _ => by simp only [treeReduce]; exact fanIn_constCirc n dflt r
  | _, [c], hF => by simp only [treeReduce]; exact hF c (by simp)
  | 0, c :: _ :: _, hF => by simp only [treeReduce]; exact hF c (by simp)
  | fuel + 1, c₁ :: c₂ :: rest, hF => by
    simp only [treeReduce]
    exact treeReduce_fanIn comb dflt hcomb fuel (pairStep comb (c₁ :: c₂ :: rest))
      (pairStep_fanIn comb hcomb (c₁ :: c₂ :: rest) hF)

/-- Fan-in-2 balanced binary-tree sum over a finite index type `ι`. -/
noncomputable def treeBigSumCirc {R : Type u} [CommRing R] {n : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  let l := (Finset.univ : Finset ι).toList.map cs
  treeReduce addCirc 0 (Nat.log 2 (Fintype.card ι) + 1) l

/-- Fan-in-2 balanced binary-tree product over a finite index type `ι`. -/
noncomputable def treeBigProdCirc {R : Type u} [CommRing R] {n : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) : AlgebraicCircuit R n 1 :=
  let l := (Finset.univ : Finset ι).toList.map cs
  treeReduce mulCirc 1 (Nat.log 2 (Fintype.card ι) + 1) l

theorem eval_treeBigSumCirc {R : Type u} [CommRing R] [LT R] {n : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (x : Fin n → R) :
    (treeBigSumCirc cs).eval (algInterpretation R) x 0 =
      ∑ i : ι, (cs i).eval (algInterpretation R) x 0 := by
  unfold treeBigSumCirc
  have hlen : ((Finset.univ : Finset ι).toList.map cs).length ≤
      2 ^ (Nat.log 2 (Fintype.card ι) + 1) := by
    simp only [List.length_map, Finset.length_toList, Finset.card_univ]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) _)
  rw [treeReduce_sum_eval x _ _ hlen, List.map_map]
  change ((Finset.univ : Finset ι).toList.map fun i => (cs i).eval (algInterpretation R) x 0).sum =
    _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem eval_treeBigProdCirc {R : Type u} [CommRing R] [LT R] {n : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (x : Fin n → R) :
    (treeBigProdCirc cs).eval (algInterpretation R) x 0 =
      ∏ i : ι, (cs i).eval (algInterpretation R) x 0 := by
  unfold treeBigProdCirc
  have hlen : ((Finset.univ : Finset ι).toList.map cs).length ≤
      2 ^ (Nat.log 2 (Fintype.card ι) + 1) := by
    simp only [List.length_map, Finset.length_toList, Finset.card_univ]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) _)
  rw [treeReduce_prod_eval x _ _ hlen, List.map_map]
  change ((Finset.univ : Finset ι).toList.map fun i => (cs i).eval (algInterpretation R) x 0).prod =
    _
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem depth_treeBigSumCirc_le {R : Type u} [CommRing R] {n D : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hD : ∀ i, (cs i).depth ≤ D) :
    (treeBigSumCirc cs).depth ≤ D + Nat.log 2 (Fintype.card ι) + 2 := by
  unfold treeBigSumCirc
  have h := treeReduce_depth_le addCirc 0
    (fun c₁ c₂ D' h₁ h₂ => depth_addCirc_le c₁ c₂ h₁ h₂)
    (Nat.log 2 (Fintype.card ι) + 1) D ((Finset.univ : Finset ι).toList.map cs)
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hD i)
  omega

theorem depth_treeBigProdCirc_le {R : Type u} [CommRing R] {n D : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hD : ∀ i, (cs i).depth ≤ D) :
    (treeBigProdCirc cs).depth ≤ D + Nat.log 2 (Fintype.card ι) + 2 := by
  unfold treeBigProdCirc
  have h := treeReduce_depth_le mulCirc 1
    (fun c₁ c₂ D' h₁ h₂ => depth_mulCirc_le c₁ c₂ h₁ h₂)
    (Nat.log 2 (Fintype.card ι) + 1) D ((Finset.univ : Finset ι).toList.map cs)
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hD i)
  omega

private theorem list_map_size_sum_le {R : Type u} {n S : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hS : ∀ i, (cs i).size ≤ S) :
    (((Finset.univ : Finset ι).toList.map cs).map Circuit.size).sum ≤ Fintype.card ι * S := by
  rw [List.map_map]
  have hle : ((Finset.univ : Finset ι).toList.map (fun i => (cs i).size)).sum =
      ∑ i : ι, (cs i).size := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  change ((Finset.univ : Finset ι).toList.map (fun i => (cs i).size)).sum ≤ _
  rw [hle]
  calc ∑ i : ι, (cs i).size ≤ ∑ _ : ι, S := Finset.sum_le_sum fun i _ => hS i
    _ = Fintype.card ι * S := by simp

theorem size_treeBigSumCirc_le {R : Type u} [CommRing R] {n S : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hS : ∀ i, (cs i).size ≤ S) :
    (treeBigSumCirc cs).size ≤ Fintype.card ι * (S + 1) + 1 := by
  have h := treeReduce_size_le addCirc 0 size_addCirc
    (Nat.log 2 (Fintype.card ι) + 1) ((Finset.univ : Finset ι).toList.map cs)
  have hsum := list_map_size_sum_le cs hS
  have hlen : ((Finset.univ : Finset ι).toList.map cs).length = Fintype.card ι := by simp
  unfold treeBigSumCirc; rw [hlen] at h; nlinarith

theorem size_treeBigProdCirc_le {R : Type u} [CommRing R] {n S : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hS : ∀ i, (cs i).size ≤ S) :
    (treeBigProdCirc cs).size ≤ Fintype.card ι * (S + 1) + 1 := by
  have h := treeReduce_size_le mulCirc 1 size_mulCirc
    (Nat.log 2 (Fintype.card ι) + 1) ((Finset.univ : Finset ι).toList.map cs)
  have hsum := list_map_size_sum_le cs hS
  have hlen : ((Finset.univ : Finset ι).toList.map cs).length = Fintype.card ι := by simp
  unfold treeBigProdCirc; rw [hlen] at h; nlinarith

theorem fanIn_treeBigSumCirc {R : Type u} [CommRing R] {n r : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hF : ∀ i, (cs i).FanInAtMost r) (hr : 2 ≤ r) :
    (treeBigSumCirc cs).FanInAtMost r :=
  treeReduce_fanIn addCirc 0 (fun _ _ h₁ h₂ => fanIn_addCirc _ _ h₁ h₂ hr) _ _
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hF i)

theorem fanIn_treeBigProdCirc {R : Type u} [CommRing R] {n r : ℕ} {ι : Type*} [Fintype ι]
    (cs : ι → AlgebraicCircuit R n 1) (hF : ∀ i, (cs i).FanInAtMost r) (hr : 2 ≤ r) :
    (treeBigProdCirc cs).FanInAtMost r :=
  treeReduce_fanIn mulCirc 1 (fun _ _ h₁ h₂ => fanIn_mulCirc _ _ h₁ h₂ hr) _ _
    (fun c hc => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hF i)

/-! ## Unified Wire-Auxiliary Formula Compilation (`AC^0` and `NC^1`) -/

/-- A circuit-level binding for auxiliary symbols `L_a` on `n + extra` input wires: each symbol
application `g(args)` is either a static ring constant `Sum.inl c` (for `Arb R` tables) or a live
wire index `Sum.inr w` (for previously computed `GFR^i` tables). -/
abbrev WireAuxSpec (R : Type u) (n extra : ℕ) (L_a : ℕ → Type) : Type u :=
  ∀ {k : ℕ}, L_a k → (Fin k → Fin n) → R ⊕ Fin (n + extra)

/-- Value of a `WireAuxSpec` on input `(x, ext) : Fin (n + extra) → R`. -/
def WireAuxSpec.toAuxInterp {R : Type u} {n extra : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (ext : Fin extra → R) (x : Fin n → R) :
    AuxInterp R (Fin n) L_a :=
  fun {_} g args =>
    match spec g args with
    | .inl c => c
    | .inr w => Fin.append x ext w

theorem WireAuxSpec.toAuxInterp_apply {R : Type u} {n extra k : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (ext : Fin extra → R) (x : Fin n → R)
    (g : L_a k) (args : Fin k → Fin n) :
    spec.toAuxInterp ext x g args =
      match spec g args with
      | .inl c => c
      | .inr w => Fin.append x ext w := by
  rfl

/-- Compile a `WireAuxSpec` lookup into a single depth-`≤ 1`, size-`≤ 1`, fan-in-`≤ 2` circuit. -/
def WireAuxSpec.lookupCirc {R : Type u} {n extra k : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (g : L_a k) (args : Fin k → Fin n) :
    AlgebraicCircuit R (n + extra) 1 :=
  match spec g args with
  | .inl c => constCirc (n + extra) c
  | .inr w => inputCirc R (n + extra) w

private theorem eval_lookupCirc {R : Type u} [CommRing R] [LT R] {n extra k : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (g : L_a k) (args : Fin k → Fin n)
    (x : Fin n → R) (ext : Fin extra → R) :
    (spec.lookupCirc g args).eval (algInterpretation R) (Fin.append x ext) 0 =
      spec.toAuxInterp ext x g args := by
  unfold WireAuxSpec.lookupCirc WireAuxSpec.toAuxInterp
  cases spec g args with
  | inl c => simp [eval_constCirc]
  | inr w => simp [eval_inputCirc]

private theorem depth_lookupCirc_le {R : Type u} {n extra k : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (g : L_a k) (args : Fin k → Fin n) :
    (spec.lookupCirc g args).depth ≤ 1 := by
  unfold WireAuxSpec.lookupCirc
  cases spec g args with
  | inl c => rw [depth_constCirc]
  | inr w => simp [depth_inputCirc]

private theorem size_lookupCirc_le {R : Type u} {n extra k : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (g : L_a k) (args : Fin k → Fin n) :
    (spec.lookupCirc g args).size ≤ 1 := by
  unfold WireAuxSpec.lookupCirc
  cases spec g args with
  | inl c => simp [size_constCirc]
  | inr w => simp [size_inputCirc]

private theorem fanIn_lookupCirc {R : Type u} {n extra k r : ℕ} {L_a : ℕ → Type}
    (spec : WireAuxSpec R n extra L_a) (g : L_a k) (args : Fin k → Fin n) :
    (spec.lookupCirc g args).FanInAtMost r := by
  unfold WireAuxSpec.lookupCirc
  cases spec g args with
  | inl c => exact fanIn_constCirc _ c r
  | inr w => exact fanIn_inputCirc R _ w r

private def indexEvalWire {n v : ℕ} (env : Fin v → Fin n) : IndexTerm circuitSig v → Fin n
  | .var i => env i
  | .app f _ => nomatch f

private theorem indexEvalWire_eq {R : Type u} {n v : ℕ}
    (x : Fin n → R) (env : Fin v → Fin n) (h : IndexTerm circuitSig v) :
    h.eval (circuitStructure x) env = indexEvalWire env h := by
  cases h with
  | var i => simp [indexEvalWire]
  | app f _ => nomatch f

/-- Depth budget function: `D` when `bounded = false` (`AC^0`), `D * (log₂ n + 1)` when
`bounded = true` (`NC^1`). -/
private abbrev wireDepthCap (bounded : Bool) (D n : ℕ) : ℕ :=
  if bounded then D * (Nat.log 2 n + 1) else D

private theorem wireDepthCap_add_le (bounded : Bool) (D k n : ℕ) :
    wireDepthCap bounded D n + k ≤ wireDepthCap bounded (D + k) n := by
  cases bounded
  · simp [wireDepthCap]
  · simp only [wireDepthCap, ↓reduceIte, add_mul]
    have : k ≤ k * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
    omega

private theorem wireDepthCap_mono_left (bounded : Bool) (D₁ D₂ n : ℕ) :
    wireDepthCap bounded D₁ n ≤ wireDepthCap bounded (max D₁ D₂) n := by
  cases bounded
  · simp [wireDepthCap]
  · simp only [wireDepthCap, ↓reduceIte]
    exact Nat.mul_le_mul_right _ (le_max_left D₁ D₂)

private theorem wireDepthCap_mono_right (bounded : Bool) (D₁ D₂ n : ℕ) :
    wireDepthCap bounded D₂ n ≤ wireDepthCap bounded (max D₁ D₂) n := by
  cases bounded
  · simp [wireDepthCap]
  · simp only [wireDepthCap, ↓reduceIte]
    exact Nat.mul_le_mul_right _ (le_max_right D₁ D₂)

private theorem nat_log_pow_le (n k : ℕ) : Nat.log 2 (n ^ k) ≤ k * (Nat.log 2 n + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hpow : n ^ (k + 1) < (2 ^ (Nat.log 2 n + 1)) ^ (k + 1) :=
        Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero k)
      rw [← pow_mul, mul_comm] at hpow
      exact le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hpow)

/-- Compile a `NumTerm` on `n + extra` input wires into either a constant-depth unbounded-fan-in
circuit (`bounded = false`) or an `O(log n)`-depth fan-in-2 circuit (`bounded = true`). -/
noncomputable def compileNumTermWire {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags}
    (bounded : Bool) {n extra : ℕ} (spec : WireAuxSpec R n extra L_a) :
    ∀ {v : ℕ}, NumTerm R circuitSig L_a flags v → (Fin v → Fin n) → AlgebraicCircuit R (n + extra) 1
  | _, .const c, _ => constCirc (n + extra) c
  | _, @NumTerm.weightApp _ _ _ _ _ k X args, env =>
    match k, X with
    | 1, () => inputCirc R (n + extra) (Fin.castAdd extra (indexEvalWire env (args 0)))
  | _, .auxApp g args, env => spec.lookupCirc g (fun j => indexEvalWire env (args j))
  | _, .add t₁ t₂, env =>
    addCirc (compileNumTermWire bounded spec t₁ env) (compileNumTermWire bounded spec t₂ env)
  | _, .mul t₁ t₂, env =>
    mulCirc (compileNumTermWire bounded spec t₁ env) (compileNumTermWire bounded spec t₂ env)
  | _, .sign t, env => signCirc (compileNumTermWire bounded spec t env)
  | _, .cmpLt _ t₁ t₂, env =>
    ltCirc (compileNumTermWire bounded spec t₁ env) (compileNumTermWire bounded spec t₂ env)
  | _, .sum _ k body, env =>
    let cs := fun tup : Fin k → Fin n => compileNumTermWire bounded spec body (Fin.append env tup)
    if bounded then treeBigSumCirc cs else bigSumCirc cs
  | _, .prod _ k body, env =>
    let cs := fun tup : Fin k → Fin n => compileNumTermWire bounded spec body (Fin.append env tup)
    if bounded then treeBigProdCirc cs else bigProdCirc cs
  | _, .max _ _ _, _ => constCirc (n + extra) 0

theorem eval_compileNumTermWire {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} (hmax : flags.hasMax = false) (bounded : Bool)
    {n extra : ℕ} (spec : WireAuxSpec R n extra L_a) (x : Fin n → R) (ext : Fin extra → R) :
    ∀ {v : ℕ} (t : NumTerm R circuitSig L_a flags v) (env : Fin v → Fin n),
      (compileNumTermWire bounded spec t env).eval (algInterpretation R) (Fin.append x ext) 0 =
        t.eval (circuitStructure x) (spec.toAuxInterp ext x) env
  | _, .const c, _ => by simp [compileNumTermWire, eval_constCirc]
  | _, @NumTerm.weightApp _ _ _ _ _ k X args, env => by
    cases k with
    | zero => exact nomatch X
    | succ k =>
      cases k with
      | zero =>
        cases X
        simp only [compileNumTermWire, eval_inputCirc, Fin.append_left, NumTerm.eval_weightApp,
          circuitStructure]
        congr 1
        exact (indexEvalWire_eq x env (args 0)).symm
      | succ k => exact nomatch X
  | _, .auxApp g args, env => by
    simp only [compileNumTermWire, eval_lookupCirc, NumTerm.eval_auxApp]
    congr 1
    funext j
    exact (indexEvalWire_eq x env (args j)).symm
  | _, .add t₁ t₂, env => by
    simp only [compileNumTermWire, eval_addCirc, NumTerm.eval_add,
      eval_compileNumTermWire hmax bounded spec x ext t₁ env,
      eval_compileNumTermWire hmax bounded spec x ext t₂ env]
  | _, .mul t₁ t₂, env => by
    simp only [compileNumTermWire, eval_mulCirc, NumTerm.eval_mul,
      eval_compileNumTermWire hmax bounded spec x ext t₁ env,
      eval_compileNumTermWire hmax bounded spec x ext t₂ env]
  | _, .sign t, env => by
    simp only [compileNumTermWire, eval_signCirc, NumTerm.eval_sign,
      eval_compileNumTermWire hmax bounded spec x ext t env, signFromOrder]
  | _, .cmpLt h t₁ t₂, env => by
    simp only [compileNumTermWire, eval_ltCirc, NumTerm.eval_cmpLt,
      eval_compileNumTermWire hmax bounded spec x ext t₁ env,
      eval_compileNumTermWire hmax bounded spec x ext t₂ env]
    split_ifs <;> rfl
  | _, .sum h k body, env => by
    simp only [compileNumTermWire, NumTerm.eval_sum]
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_bigSumCirc]
      exact Finset.sum_congr rfl fun tup _ =>
        eval_compileNumTermWire hmax false spec x ext body (Fin.append env tup)
    · simp only [↓reduceIte, eval_treeBigSumCirc]
      exact Finset.sum_congr rfl fun tup _ =>
        eval_compileNumTermWire hmax true spec x ext body (Fin.append env tup)
  | _, .prod h k body, env => by
    simp only [compileNumTermWire, NumTerm.eval_prod]
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_bigProdCirc]
      exact Finset.prod_congr rfl fun tup _ =>
        eval_compileNumTermWire hmax false spec x ext body (Fin.append env tup)
    · simp only [↓reduceIte, eval_treeBigProdCirc]
      exact Finset.prod_congr rfl fun tup _ =>
        eval_compileNumTermWire hmax true spec x ext body (Fin.append env tup)
  | _, .max h _ _, _ => by rw [hmax] at h; cases h

/-- Depth, size, and fan-in bounds for `compileNumTermWire` (uniformly covering `AC^0` when
`bounded = false` and `NC^1` when `bounded = true`). -/
theorem compileNumTermWire_bounds {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags}
    (bounded : Bool) :
    ∀ {v : ℕ} (t : NumTerm R circuitSig L_a flags v),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n extra : ℕ) (spec : WireAuxSpec R n extra L_a) (env : Fin v → Fin n),
          (compileNumTermWire bounded spec t env).depth ≤
            (if bounded then D * (Nat.log 2 n + 1) else D) ∧
          (compileNumTermWire bounded spec t env).size ≤ s n ∧
          (bounded = true → (compileNumTermWire bounded spec t env).FanInAtMost 2)
  | _, .const c =>
    ⟨1, fun _ => 1, by fun_prop, fun n extra _ _ =>
      ⟨by simp only [compileNumTermWire, depth_constCirc]
          cases bounded <;> simp,
       by simp [compileNumTermWire, size_constCirc],
       fun _ => fanIn_constCirc _ _ 2⟩⟩
  | _, @NumTerm.weightApp _ _ _ _ _ k X _ => by
    cases k with
    | zero => exact nomatch X
    | succ k =>
      cases k with
      | zero =>
        cases X
        exact ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ =>
          ⟨by simp [compileNumTermWire, depth_inputCirc],
           by simp [compileNumTermWire, size_inputCirc],
           fun _ => fanIn_inputCirc _ _ _ 2⟩⟩
      | succ k => exact nomatch X
  | _, .auxApp g args =>
    ⟨1, fun _ => 1, by fun_prop, fun n extra spec env =>
      ⟨by
        have h := depth_lookupCirc_le spec g (fun j => indexEvalWire env (args j))
        cases bounded <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact h.trans (by omega),
       size_lookupCirc_le spec g _,
       fun _ => fanIn_lookupCirc spec g _⟩⟩
  | _, .add t₁ t₂ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := compileNumTermWire_bounds bounded t₁
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := compileNumTermWire_bounds bounded t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env
    obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_addCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
    · exact (depth_addCirc_le _ _ (hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n))
        (hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n))).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 1 n)
    · rw [compileNumTermWire, size_addCirc]; dsimp only; omega
  | _, .mul t₁ t₂ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := compileNumTermWire_bounds bounded t₁
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := compileNumTermWire_bounds bounded t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env
    obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_mulCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
    · exact (depth_mulCirc_le _ _ (hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n))
        (hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n))).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 1 n)
    · rw [compileNumTermWire, size_mulCirc]; dsimp only; omega
  | _, .sign t => by
    obtain ⟨D, s, hs, ih⟩ := compileNumTermWire_bounds bounded t
    refine ⟨D + 2, fun n => s n + 2, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd, hsz, hf⟩ := ih n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_signCirc _ (hf hb) le_rfl⟩
    · have h1 : (signCirc (compileNumTermWire bounded spec t env)).depth ≤
          max 1 (wireDepthCap bounded D n) + 1 := depth_signCirc_le _ hd
      have h2 : max 1 (wireDepthCap bounded D n) + 1 ≤ wireDepthCap bounded D n + 2 := by omega
      exact (h1.trans h2).trans (wireDepthCap_add_le bounded D 2 n)
    · rw [compileNumTermWire, size_signCirc]; dsimp only; omega
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := compileNumTermWire_bounds bounded t₁
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := compileNumTermWire_bounds bounded t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env
    obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_ltCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
    · exact (depth_ltCirc_le _ _ (hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n))
        (hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n))).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 1 n)
    · rw [compileNumTermWire, size_ltCirc]; dsimp only; omega
  | _, .sum _ k body => by
    obtain ⟨D, s, hs, ih⟩ := compileNumTermWire_bounds bounded body
    refine ⟨D + k + 2, fun n => n ^ k * (s n + 1) + 1, by fun_prop, fun n extra spec env => ?_⟩
    have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by simp
    cases bounded
    · refine ⟨?_, ?_, fun h => nomatch h⟩
      · simp only [compileNumTermWire, Bool.false_eq_true, ↓reduceIte]
        exact (depth_bigSumCirc_le _ fun tup => by
          simpa using (ih n extra spec (Fin.append env tup)).1).trans (by omega)
      · simp only [compileNumTermWire, Bool.false_eq_true, ↓reduceIte]
        have hsz := size_bigSumCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire false spec body (Fin.append env tup))
          (fun tup => (ih n extra spec (Fin.append env tup)).2.1)
        rw [hcard] at hsz
        nlinarith
    · refine ⟨?_, ?_, fun _ => fanIn_treeBigSumCirc _
          (fun tup => (ih n extra spec (Fin.append env tup)).2.2 rfl) le_rfl⟩
      · simp only [compileNumTermWire, ↓reduceIte]
        have hstep := depth_treeBigSumCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire true spec body (Fin.append env tup))
          (fun tup => by simpa using (ih n extra spec (Fin.append env tup)).1)
        rw [hcard] at hstep
        have hlog := nat_log_pow_le n k
        have hle : D * (Nat.log 2 n + 1) + k * (Nat.log 2 n + 1) + 2 ≤
            (D + k + 2) * (Nat.log 2 n + 1) := by
          rw [add_mul, add_mul]; omega
        exact hstep.trans (by omega)
      · simp only [compileNumTermWire, ↓reduceIte]
        have hsz := size_treeBigSumCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire true spec body (Fin.append env tup))
          (fun tup => (ih n extra spec (Fin.append env tup)).2.1)
        rwa [hcard] at hsz
  | _, .prod _ k body => by
    obtain ⟨D, s, hs, ih⟩ := compileNumTermWire_bounds bounded body
    refine ⟨D + k + 2, fun n => n ^ k * (s n + 1) + 1, by fun_prop, fun n extra spec env => ?_⟩
    have hcard : Fintype.card (Fin k → Fin n) = n ^ k := by simp
    cases bounded
    · refine ⟨?_, ?_, fun h => nomatch h⟩
      · simp only [compileNumTermWire, Bool.false_eq_true, ↓reduceIte]
        exact (depth_bigProdCirc_le _ fun tup => by
          simpa using (ih n extra spec (Fin.append env tup)).1).trans (by omega)
      · simp only [compileNumTermWire, Bool.false_eq_true, ↓reduceIte]
        have hsz := size_bigProdCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire false spec body (Fin.append env tup))
          (fun tup => (ih n extra spec (Fin.append env tup)).2.1)
        rw [hcard] at hsz
        nlinarith
    · refine ⟨?_, ?_, fun _ => fanIn_treeBigProdCirc _
          (fun tup => (ih n extra spec (Fin.append env tup)).2.2 rfl) le_rfl⟩
      · simp only [compileNumTermWire, ↓reduceIte]
        have hstep := depth_treeBigProdCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire true spec body (Fin.append env tup))
          (fun tup => by simpa using (ih n extra spec (Fin.append env tup)).1)
        rw [hcard] at hstep
        have hlog := nat_log_pow_le n k
        have hle : D * (Nat.log 2 n + 1) + k * (Nat.log 2 n + 1) + 2 ≤
            (D + k + 2) * (Nat.log 2 n + 1) := by
          rw [add_mul, add_mul]; omega
        exact hstep.trans (by omega)
      · simp only [compileNumTermWire, ↓reduceIte]
        have hsz := size_treeBigProdCirc_le
          (fun tup : Fin k → Fin n => compileNumTermWire true spec body (Fin.append env tup))
          (fun tup => (ih n extra spec (Fin.append env tup)).2.1)
        rwa [hcard] at hsz
  | _, .max _ _ _ =>
    ⟨1, fun _ => 1, by fun_prop, fun n extra _ _ =>
      ⟨by simp only [compileNumTermWire, depth_constCirc]
          cases bounded <;> simp,
       by simp [compileNumTermWire, size_constCirc],
       fun _ => fanIn_constCirc _ _ 2⟩⟩

/-- Compile an `FOFormula` on `n + extra` input wires into a `{0, 1}`-valued algebraic circuit of
constant depth (`bounded = false`, `AC^0`) or `O(log n)` depth with fan-in `≤ 2`
(`bounded = true`, `NC^1`). -/
noncomputable def compileFormulaWire {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags}
    (bounded : Bool) {n extra : ℕ} (spec : WireAuxSpec R n extra L_a) :
    ∀ {v : ℕ}, FOFormula R circuitSig L_a flags v → (Fin v → Fin n) →
      AlgebraicCircuit R (n + extra) 1
  | _, .idxEq h₁ h₂, env =>
    constCirc (n + extra) (if indexEvalWire env h₁ = indexEvalWire env h₂ then 1 else 0)
  | _, .idxLt h₁ h₂, env =>
    constCirc (n + extra) (if indexEvalWire env h₁ < indexEvalWire env h₂ then 1 else 0)
  | _, .relApp P _, _ => nomatch P
  | _, .numEq t₁ t₂, env =>
    let c₁ := compileNumTermWire bounded spec t₁ env
    let c₂ := compileNumTermWire bounded spec t₂ env
    mulCirc (notCirc (ltCirc c₁ c₂)) (notCirc (ltCirc c₂ c₁))
  | _, .numLt t₁ t₂, env =>
    ltCirc (compileNumTermWire bounded spec t₁ env) (compileNumTermWire bounded spec t₂ env)
  | _, .not φ, env => notCirc (compileFormulaWire bounded spec φ env)
  | _, .and φ ψ, env =>
    mulCirc (compileFormulaWire bounded spec φ env) (compileFormulaWire bounded spec ψ env)
  | _, .or φ ψ, env =>
    notCirc (mulCirc (notCirc (compileFormulaWire bounded spec φ env))
      (notCirc (compileFormulaWire bounded spec ψ env)))
  | _, .imp φ ψ, env =>
    notCirc (mulCirc (compileFormulaWire bounded spec φ env)
      (notCirc (compileFormulaWire bounded spec ψ env)))
  | _, .iff φ ψ, env =>
    let c₁ := compileFormulaWire bounded spec φ env
    let c₂ := compileFormulaWire bounded spec ψ env
    mulCirc (notCirc (mulCirc c₁ (notCirc c₂))) (notCirc (mulCirc c₂ (notCirc c₁)))
  | _, .ex φ, env =>
    let cs := fun a : Fin n => notCirc (compileFormulaWire bounded spec φ (Fin.snoc env a))
    notCirc (if bounded then treeBigProdCirc cs else bigProdCirc cs)
  | _, .all φ, env =>
    let cs := fun a : Fin n => compileFormulaWire bounded spec φ (Fin.snoc env a)
    if bounded then treeBigProdCirc cs else bigProdCirc cs

/-- Evaluation correctness of `compileFormulaWire` over any integral domain with linear order. -/
theorem eval_compileFormulaWire {R : Type u} [CommRing R] [IsDomain R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} (hmax : flags.hasMax = false) (bounded : Bool)
    {n extra : ℕ} (spec : WireAuxSpec R n extra L_a) (x : Fin n → R) (ext : Fin extra → R) :
    ∀ {v : ℕ} (φ : FOFormula R circuitSig L_a flags v) (env : Fin v → Fin n),
      (compileFormulaWire bounded spec φ env).eval (algInterpretation R) (Fin.append x ext) 0 =
        @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env)
          (Classical.propDecidable _) 1 0
  | _, .idxEq h₁ h₂, env => by
    simp only [compileFormulaWire, eval_constCirc, FOFormula.realize_idxEq,
      indexEvalWire_eq x env h₁, indexEvalWire_eq x env h₂]
  | _, .idxLt h₁ h₂, env => by
    simp only [compileFormulaWire, eval_constCirc, FOFormula.realize_idxLt,
      indexEvalWire_eq x env h₁, indexEvalWire_eq x env h₂]
  | _, .relApp P _, _ => nomatch P
  | _, .numEq t₁ t₂, env => by
    simp only [compileFormulaWire, eval_mulCirc, eval_notCirc, eval_ltCirc,
      eval_compileNumTermWire hmax bounded spec x ext t₁ env,
      eval_compileNumTermWire hmax bounded spec x ext t₂ env, FOFormula.realize_numEq]
    set a := t₁.eval (circuitStructure x) (spec.toAuxInterp ext x) env
    set b := t₂.eval (circuitStructure x) (spec.toAuxInterp ext x) env
    rcases lt_trichotomy a b with hlt | heq | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt), ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
  | _, .numLt t₁ t₂, env => by
    simp only [compileFormulaWire, eval_ltCirc,
      eval_compileNumTermWire hmax bounded spec x ext t₁ env,
      eval_compileNumTermWire hmax bounded spec x ext t₂ env, FOFormula.realize_numLt]
  | _, .not φ, env => by
    simp only [compileFormulaWire, eval_notCirc,
      eval_compileFormulaWire hmax bounded spec x ext φ env, FOFormula.realize_not]
    by_cases h : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;> simp [h]
  | _, .and φ ψ, env => by
    simp only [compileFormulaWire, eval_mulCirc,
      eval_compileFormulaWire hmax bounded spec x ext φ env,
      eval_compileFormulaWire hmax bounded spec x ext ψ env]
    by_cases h₁ : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      by_cases h₂ : ψ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      simp [FOFormula.realize_and, h₁, h₂]
  | _, .or φ ψ, env => by
    simp only [compileFormulaWire, eval_notCirc, eval_mulCirc,
      eval_compileFormulaWire hmax bounded spec x ext φ env,
      eval_compileFormulaWire hmax bounded spec x ext ψ env]
    by_cases h₁ : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      by_cases h₂ : ψ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      simp [FOFormula.realize_or, h₁, h₂]
  | _, .imp φ ψ, env => by
    simp only [compileFormulaWire, eval_notCirc, eval_mulCirc,
      eval_compileFormulaWire hmax bounded spec x ext φ env,
      eval_compileFormulaWire hmax bounded spec x ext ψ env]
    by_cases h₁ : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      by_cases h₂ : ψ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      simp [FOFormula.realize_imp, h₁, h₂]
  | _, .iff φ ψ, env => by
    simp only [compileFormulaWire, eval_notCirc, eval_mulCirc,
      eval_compileFormulaWire hmax bounded spec x ext φ env,
      eval_compileFormulaWire hmax bounded spec x ext ψ env]
    by_cases h₁ : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      by_cases h₂ : ψ.Realize (circuitStructure x) (spec.toAuxInterp ext x) env <;>
      simp [FOFormula.realize_iff, h₁, h₂]
  | _, .ex φ, env => by
    let cs : Fin n → AlgebraicCircuit R (n + extra) 1 :=
      fun a => notCirc (compileFormulaWire bounded spec φ (Fin.snoc env a))
    have hprodEval :
        (if bounded then treeBigProdCirc cs else bigProdCirc cs).eval
          (algInterpretation R) (Fin.append x ext) 0 =
        ∏ a : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a))
            (Classical.propDecidable _) 0 1 := by
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_bigProdCirc, cs]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [eval_notCirc, eval_compileFormulaWire hmax false spec x ext φ (Fin.snoc env a)]
        by_cases h : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a) <;>
          simp [h]
      · simp only [↓reduceIte, eval_treeBigProdCirc, cs]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [eval_notCirc, eval_compileFormulaWire hmax true spec x ext φ (Fin.snoc env a)]
        by_cases h : φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a) <;>
          simp [h]
    simp only [compileFormulaWire, eval_notCirc]
    change 1 - (if bounded then treeBigProdCirc cs else bigProdCirc cs).eval
      (algInterpretation R) (Fin.append x ext) 0 = _
    rw [hprodEval]
    by_cases hex : ∃ a : Fin n,
        φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a)
    · obtain ⟨a, ha⟩ := hex
      have hzero : ∏ b : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env b))
            (Classical.propDecidable _) 0 1 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      have hreal : φ.ex.Realize (circuitStructure x) (spec.toAuxInterp ext x) env := by
        rw [FOFormula.realize_ex]; exact ⟨a, ha⟩
      simp [hzero, hreal]
    · have hone : ∏ b : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env b))
            (Classical.propDecidable _) 0 1 = 1 :=
        Finset.prod_eq_one fun b _ => by
          have hb : ¬ φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env b) :=
            fun h => hex ⟨b, h⟩
          simp [hb]
      have hnot : ¬ φ.ex.Realize (circuitStructure x) (spec.toAuxInterp ext x) env := by
        rw [FOFormula.realize_ex]; exact hex
      simp [hone, hnot]
  | _, .all φ, env => by
    let cs : Fin n → AlgebraicCircuit R (n + extra) 1 :=
      fun a => compileFormulaWire bounded spec φ (Fin.snoc env a)
    have hprodEval :
        (if bounded then treeBigProdCirc cs else bigProdCirc cs).eval
          (algInterpretation R) (Fin.append x ext) 0 =
        ∏ a : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a))
            (Classical.propDecidable _) 1 0 := by
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_bigProdCirc, cs]
        exact Finset.prod_congr rfl fun a _ =>
          eval_compileFormulaWire hmax false spec x ext φ (Fin.snoc env a)
      · simp only [↓reduceIte, eval_treeBigProdCirc, cs]
        exact Finset.prod_congr rfl fun a _ =>
          eval_compileFormulaWire hmax true spec x ext φ (Fin.snoc env a)
    simp only [compileFormulaWire]
    change (if bounded then treeBigProdCirc cs else bigProdCirc cs).eval
      (algInterpretation R) (Fin.append x ext) 0 = _
    rw [hprodEval]
    by_cases hall : ∀ a : Fin n,
        φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env a)
    · have hone : ∏ b : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env b))
            (Classical.propDecidable _) 1 0 = 1 :=
        Finset.prod_eq_one fun b _ => by simp [hall b]
      have hreal : φ.all.Realize (circuitStructure x) (spec.toAuxInterp ext x) env := by
        rw [FOFormula.realize_all]; exact hall
      simp [hone, hreal]
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      have hzero : ∏ b : Fin n,
          @ite R (φ.Realize (circuitStructure x) (spec.toAuxInterp ext x) (Fin.snoc env b))
            (Classical.propDecidable _) 1 0 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      have hnotAll : ¬ φ.all.Realize (circuitStructure x) (spec.toAuxInterp ext x) env := by
        rw [FOFormula.realize_all]; exact fun h => ha (h a)
      simp [hzero, hnotAll]

/-- Depth, size, and fan-in bounds for `compileFormulaWire`. -/
theorem compileFormulaWire_bounds {R : Type u} [CommRing R] {L_a : ℕ → Type} {flags : TermFlags}
    (bounded : Bool) :
    ∀ {v : ℕ} (φ : FOFormula R circuitSig L_a flags v),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n extra : ℕ) (spec : WireAuxSpec R n extra L_a) (env : Fin v → Fin n),
          (compileFormulaWire bounded spec φ env).depth ≤
            (if bounded then D * (Nat.log 2 n + 1) else D) ∧
          (compileFormulaWire bounded spec φ env).size ≤ s n ∧
          (bounded = true → (compileFormulaWire bounded spec φ env).FanInAtMost 2)
  | _, .idxEq _ _ =>
    ⟨1, fun _ => 1, by fun_prop, fun n extra _ _ =>
      ⟨by simp only [compileFormulaWire, depth_constCirc]; cases bounded <;> simp,
       by simp [compileFormulaWire, size_constCirc],
       fun _ => fanIn_constCirc _ _ 2⟩⟩
  | _, .idxLt _ _ =>
    ⟨1, fun _ => 1, by fun_prop, fun n extra _ _ =>
      ⟨by simp only [compileFormulaWire, depth_constCirc]; cases bounded <;> simp,
       by simp [compileFormulaWire, size_constCirc],
       fun _ => fanIn_constCirc _ _ 2⟩⟩
  | _, .relApp P _ => nomatch P
  | _, .numEq t₁ t₂ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := compileNumTermWire_bounds (R := R) bounded t₁
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := compileNumTermWire_bounds (R := R) bounded t₂
    refine ⟨max D₁ D₂ + 5, fun n => 2 * (s₁ n + s₂ n) + 11, by fun_prop,
      fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env
    obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    have hm₁ := hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n)
    have hm₂ := hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n)
    refine ⟨?_, ?_, fun hb =>
      fanIn_mulCirc _ _
        (fanIn_notCirc _ (fanIn_ltCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl) le_rfl)
        (fanIn_notCirc _ (fanIn_ltCirc _ _ (hf₂ hb) (hf₁ hb) le_rfl) le_rfl) le_rfl⟩
    · have h1 := depth_notCirc_le _ (depth_ltCirc_le _ _ hm₁ hm₂)
      have h2 := depth_notCirc_le _ (depth_ltCirc_le _ _ hm₂ hm₁)
      exact ((depth_mulCirc_le _ _ h1 h2).trans (by omega)).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 5 n)
    · simp only [compileFormulaWire, size_mulCirc, size_notCirc, size_ltCirc]; omega
  | _, .numLt t₁ t₂ => by
    obtain ⟨D₁, s₁, hs₁, ih₁⟩ := compileNumTermWire_bounds (R := R) bounded t₁
    obtain ⟨D₂, s₂, hs₂, ih₂⟩ := compileNumTermWire_bounds (R := R) bounded t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env
    obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_ltCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
    · exact (depth_ltCirc_le _ _ (hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n))
        (hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n))).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 1 n)
    · rw [compileFormulaWire, size_ltCirc]; dsimp only; omega
  | _, .not φ => by
    obtain ⟨D, s, hs, ih⟩ := compileFormulaWire_bounds bounded φ
    refine ⟨D + 3, fun n => s n + 4, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd, hsz, hf⟩ := ih n extra spec env
    refine ⟨?_, ?_, fun hb => fanIn_notCirc _ (hf hb) le_rfl⟩
    · exact (depth_notCirc_le _ hd).trans (wireDepthCap_add_le bounded D 3 n)
    · rw [compileFormulaWire, size_notCirc]; dsimp only; omega
  | _, .and φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileFormulaWire_bounds bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileFormulaWire_bounds bounded ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env; obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    refine ⟨(depth_mulCirc_le _ _ (hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n))
      (hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n))).trans
      (wireDepthCap_add_le bounded (max D₁ D₂) 1 n),
      by rw [compileFormulaWire, size_mulCirc]; dsimp only; omega,
      fun hb => fanIn_mulCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
  | _, .or φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileFormulaWire_bounds bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileFormulaWire_bounds bounded ψ
    refine ⟨max D₁ D₂ + 7, fun n => s₁ n + s₂ n + 13, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env; obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    have hm₁ := hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n)
    have hm₂ := hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n)
    refine ⟨((depth_notCirc_le _ (depth_mulCirc_le _ _ (depth_notCirc_le _ hm₁)
        (depth_notCirc_le _ hm₂))).trans (by omega)).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 7 n),
      by simp only [compileFormulaWire, size_notCirc, size_mulCirc]; omega,
      fun hb => fanIn_notCirc _ (fanIn_mulCirc _ _ (fanIn_notCirc _ (hf₁ hb) le_rfl)
        (fanIn_notCirc _ (hf₂ hb) le_rfl) le_rfl) le_rfl⟩
  | _, .imp φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileFormulaWire_bounds bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileFormulaWire_bounds bounded ψ
    refine ⟨max D₁ D₂ + 7, fun n => s₁ n + s₂ n + 9, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env; obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    have hm₁ := hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n)
    have hm₂ := hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n)
    refine ⟨((depth_notCirc_le _ (depth_mulCirc_le _ _ (hm₁.trans (Nat.le_add_right _ 3))
        (depth_notCirc_le _ hm₂))).trans (by omega)).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 7 n),
      by simp only [compileFormulaWire, size_notCirc, size_mulCirc]; omega,
      fun hb => fanIn_notCirc _ (fanIn_mulCirc _ _ (hf₁ hb)
        (fanIn_notCirc _ (hf₂ hb) le_rfl) le_rfl) le_rfl⟩
  | _, .iff φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileFormulaWire_bounds bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileFormulaWire_bounds bounded ψ
    refine ⟨max D₁ D₂ + 8, fun n => 2 * (s₁ n + s₂ n) + 19, by fun_prop, fun n extra spec env => ?_⟩
    obtain ⟨hd₁, hsz₁, hf₁⟩ := ih₁ n extra spec env; obtain ⟨hd₂, hsz₂, hf₂⟩ := ih₂ n extra spec env
    have hm₁ := hd₁.trans (wireDepthCap_mono_left bounded D₁ D₂ n)
    have hm₂ := hd₂.trans (wireDepthCap_mono_right bounded D₁ D₂ n)
    have ha := depth_notCirc_le _ (depth_mulCirc_le _ _ (hm₁.trans (Nat.le_add_right _ 3))
      (depth_notCirc_le _ hm₂))
    have hb' := depth_notCirc_le _ (depth_mulCirc_le _ _ (hm₂.trans (Nat.le_add_right _ 3))
      (depth_notCirc_le _ hm₁))
    refine ⟨((depth_mulCirc_le _ _ ha hb').trans (by omega)).trans
        (wireDepthCap_add_le bounded (max D₁ D₂) 8 n),
      by simp only [compileFormulaWire, size_notCirc, size_mulCirc]; omega,
      fun hb => fanIn_mulCirc _ _
        (fanIn_notCirc _ (fanIn_mulCirc _ _ (hf₁ hb) (fanIn_notCirc _ (hf₂ hb) le_rfl) le_rfl)
          le_rfl)
        (fanIn_notCirc _ (fanIn_mulCirc _ _ (hf₂ hb) (fanIn_notCirc _ (hf₁ hb) le_rfl) le_rfl)
          le_rfl) le_rfl⟩
  | _, .ex φ => by
    obtain ⟨D, s, _, ih⟩ := compileFormulaWire_bounds bounded φ
    refine ⟨D + 9, fun n => n * (s n + 5) + 5, by fun_prop, fun n extra spec env => ?_⟩
    cases bounded
    · refine ⟨?_, ?_, fun h => nomatch h⟩
      · simp only [compileFormulaWire, Bool.false_eq_true, ↓reduceIte]
        have hp := depth_bigProdCirc_le
          (fun a : Fin n => notCirc (compileFormulaWire false spec φ (Fin.snoc env a)))
          (fun a => depth_notCirc_le _ (by simpa using (ih n extra spec (Fin.snoc env a)).1))
        exact (depth_notCirc_le _ hp).trans (by omega)
      · simp only [compileFormulaWire, Bool.false_eq_true, ↓reduceIte, size_notCirc]
        have hp := size_bigProdCirc_le
          (fun a : Fin n => notCirc (compileFormulaWire false spec φ (Fin.snoc env a)))
          (S := s n + 4) fun a => by
            rw [size_notCirc]; have := (ih n extra spec (Fin.snoc env a)).2.1; omega
        rw [Fintype.card_fin] at hp; nlinarith
    · refine ⟨?_, ?_, fun _ => fanIn_notCirc _ (fanIn_treeBigProdCirc _
          (fun a => fanIn_notCirc _ ((ih n extra spec (Fin.snoc env a)).2.2 rfl) le_rfl) le_rfl)
          le_rfl⟩
      · simp only [compileFormulaWire, ↓reduceIte]
        have hp := depth_treeBigProdCirc_le
          (fun a : Fin n => notCirc (compileFormulaWire true spec φ (Fin.snoc env a)))
          (fun a => depth_notCirc_le _ (by simpa using (ih n extra spec (Fin.snoc env a)).1))
        rw [Fintype.card_fin] at hp
        have hn := depth_notCirc_le _ hp
        have hle : D * (Nat.log 2 n + 1) + 3 + Nat.log 2 n + 2 + 3 ≤
            (D + 9) * (Nat.log 2 n + 1) := by rw [add_mul]; omega
        exact hn.trans (by omega)
      · simp only [compileFormulaWire, ↓reduceIte, size_notCirc]
        have hp := size_treeBigProdCirc_le
          (fun a : Fin n => notCirc (compileFormulaWire true spec φ (Fin.snoc env a)))
          (S := s n + 4) fun a => by
            rw [size_notCirc]; have := (ih n extra spec (Fin.snoc env a)).2.1; omega
        rw [Fintype.card_fin] at hp; nlinarith
  | _, .all φ => by
    obtain ⟨D, s, _, ih⟩ := compileFormulaWire_bounds bounded φ
    refine ⟨D + 3, fun n => n * (s n + 1) + 1, by fun_prop, fun n extra spec env => ?_⟩
    cases bounded
    · refine ⟨?_, ?_, fun h => nomatch h⟩
      · simp only [compileFormulaWire, Bool.false_eq_true, ↓reduceIte]
        exact (depth_bigProdCirc_le _ fun a => by
          simpa using (ih n extra spec (Fin.snoc env a)).1).trans (by omega)
      · simp only [compileFormulaWire, Bool.false_eq_true, ↓reduceIte]
        have hp := size_bigProdCirc_le
          (fun a : Fin n => compileFormulaWire false spec φ (Fin.snoc env a))
          (fun a => (ih n extra spec (Fin.snoc env a)).2.1)
        rw [Fintype.card_fin] at hp; nlinarith
    · refine ⟨?_, ?_, fun _ => fanIn_treeBigProdCirc _
          (fun a => (ih n extra spec (Fin.snoc env a)).2.2 rfl) le_rfl⟩
      · simp only [compileFormulaWire, ↓reduceIte]
        have hp := depth_treeBigProdCirc_le
          (fun a : Fin n => compileFormulaWire true spec φ (Fin.snoc env a))
          (fun a => by simpa using (ih n extra spec (Fin.snoc env a)).1)
        rw [Fintype.card_fin] at hp
        have hle : D * (Nat.log 2 n + 1) + Nat.log 2 n + 2 ≤ (D + 3) * (Nat.log 2 n + 1) := by
          rw [add_mul]; omega
        exact hp.trans hle
      · simp only [compileFormulaWire, ↓reduceIte]
        have hp := size_treeBigProdCirc_le
          (fun a : Fin n => compileFormulaWire true spec φ (Fin.snoc env a))
          (fun a => (ih n extra spec (Fin.snoc env a)).2.1)
        rwa [Fintype.card_fin] at hp

/-- Polynomial fan-in bound for `compileNumTermWire` (including `bounded = false`). -/
theorem compileNumTermWire_fanIn_poly {R : Type u} [CommRing R] {L_a : ℕ → Type}
    {flags : TermFlags} (bounded : Bool) :
    ∀ {v : ℕ} (t : NumTerm R circuitSig L_a flags v),
      ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
        ∀ (n extra : ℕ) (spec : WireAuxSpec R n extra L_a) (env : Fin v → Fin n),
          2 ≤ B n ∧ (compileNumTermWire bounded spec t env).FanInAtMost (B n)
  | _, .const _ => ⟨fun _ => 2, by fun_prop, fun _ _ _ _ => ⟨le_rfl, fanIn_constCirc _ _ 2⟩⟩
  | _, @NumTerm.weightApp _ _ _ _ _ k X _ => by
    cases k with
    | zero => exact nomatch X
    | succ k => cases k with
      | zero => cases X; exact ⟨fun _ => 2, by fun_prop, fun _ _ _ _ =>
          ⟨le_rfl, fanIn_inputCirc _ _ _ 2⟩⟩
      | succ _ => exact nomatch X
  | _, .auxApp g _ =>
    ⟨fun _ => 2, by fun_prop, fun _ _ spec _ => ⟨le_rfl, fanIn_lookupCirc spec g _⟩⟩
  | _, .add t₁ t₂ => by
    obtain ⟨B₁, _, h₁⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₁
    obtain ⟨B₂, _, h₂⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₂
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; exact ⟨by omega, fanIn_addCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      ((h₂ n extra spec env).2.mono (by omega)) (by omega)⟩
  | _, .mul t₁ t₂ => by
    obtain ⟨B₁, _, h₁⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₁
    obtain ⟨B₂, _, h₂⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₂
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; exact ⟨by omega, fanIn_mulCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      ((h₂ n extra spec env).2.mono (by omega)) (by omega)⟩
  | _, .sign t => by
    obtain ⟨B, hB, ih⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t
    exact ⟨B, hB, fun n extra spec env =>
      ⟨(ih n extra spec env).1, fanIn_signCirc _ (ih n extra spec env).2 (ih n extra spec env).1⟩⟩
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨B₁, _, h₁⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₁
    obtain ⟨B₂, _, h₂⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₂
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; exact ⟨by omega, fanIn_ltCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      ((h₂ n extra spec env).2.mono (by omega)) (by omega)⟩
  | _, .sum _ k body => by
    obtain ⟨B, _, ih⟩ := compileNumTermWire_fanIn_poly (R := R) bounded body
    refine ⟨fun n => B n + n ^ k + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; refine ⟨by omega, ?_⟩
    cases bounded
    · exact fanIn_bigSumCirc _ (fun tup => (ih n extra spec _).2.mono (by omega)) (by simp; omega)
    · exact fanIn_treeBigSumCirc _ (fun tup => (ih n extra spec _).2.mono (by omega)) (by omega)
  | _, .prod _ k body => by
    obtain ⟨B, _, ih⟩ := compileNumTermWire_fanIn_poly (R := R) bounded body
    refine ⟨fun n => B n + n ^ k + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; refine ⟨by omega, ?_⟩
    cases bounded
    · exact fanIn_bigProdCirc _ (fun tup => (ih n extra spec _).2.mono (by omega)) (by simp; omega)
    · exact fanIn_treeBigProdCirc _ (fun tup => (ih n extra spec _).2.mono (by omega)) (by omega)
  | _, .max _ _ _ => ⟨fun _ => 2, by fun_prop, fun _ _ _ _ => ⟨le_rfl, fanIn_constCirc _ _ 2⟩⟩

/-- Polynomial fan-in bound for `compileFormulaWire` (including `bounded = false`). -/
theorem compileFormulaWire_fanIn_poly {R : Type u} [CommRing R] {L_a : ℕ → Type}
    {flags : TermFlags} (bounded : Bool) :
    ∀ {v : ℕ} (φ : FOFormula R circuitSig L_a flags v),
      ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
        ∀ (n extra : ℕ) (spec : WireAuxSpec R n extra L_a) (env : Fin v → Fin n),
          2 ≤ B n ∧ (compileFormulaWire bounded spec φ env).FanInAtMost (B n)
  | _, .idxEq _ _ => ⟨fun _ => 2, by fun_prop, fun _ _ _ _ => ⟨le_rfl, fanIn_constCirc _ _ 2⟩⟩
  | _, .idxLt _ _ => ⟨fun _ => 2, by fun_prop, fun _ _ _ _ => ⟨le_rfl, fanIn_constCirc _ _ 2⟩⟩
  | _, .relApp P _ => nomatch P
  | _, .numEq t₁ t₂ => by
    obtain ⟨B₁, _, h₁⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₁
    obtain ⟨B₂, _, h₂⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₂
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B₁ n + B₂ n + 2 := by omega
    have f₁ := (h₁ n extra spec env).2.mono (s := B₁ n + B₂ n + 2) (by omega)
    have f₂ := (h₂ n extra spec env).2.mono (s := B₁ n + B₂ n + 2) (by omega)
    exact ⟨hge, fanIn_mulCirc _ _ (fanIn_notCirc _ (fanIn_ltCirc _ _ f₁ f₂ hge) hge)
      (fanIn_notCirc _ (fanIn_ltCirc _ _ f₂ f₁ hge) hge) hge⟩
  | _, .numLt t₁ t₂ => by
    obtain ⟨B₁, _, h₁⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₁
    obtain ⟨B₂, _, h₂⟩ := compileNumTermWire_fanIn_poly (R := R) bounded t₂
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; exact ⟨by omega, fanIn_ltCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      ((h₂ n extra spec env).2.mono (by omega)) (by omega)⟩
  | _, .not φ => by
    obtain ⟨B, hB, ih⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    exact ⟨B, hB, fun n extra spec env =>
      ⟨(ih n extra spec env).1, fanIn_notCirc _ (ih n extra spec env).2 (ih n extra spec env).1⟩⟩
  | _, .and φ ψ => by
    obtain ⟨B₁, _, h₁⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    obtain ⟨B₂, _, h₂⟩ := compileFormulaWire_fanIn_poly (R := R) bounded ψ
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; exact ⟨by omega, fanIn_mulCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      ((h₂ n extra spec env).2.mono (by omega)) (by omega)⟩
  | _, .or φ ψ => by
    obtain ⟨B₁, _, h₁⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    obtain ⟨B₂, _, h₂⟩ := compileFormulaWire_fanIn_poly (R := R) bounded ψ
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B₁ n + B₂ n + 2 := by omega
    exact ⟨hge, fanIn_notCirc _ (fanIn_mulCirc _ _
      (fanIn_notCirc _ ((h₁ n extra spec env).2.mono (by omega)) hge)
      (fanIn_notCirc _ ((h₂ n extra spec env).2.mono (by omega)) hge) hge) hge⟩
  | _, .imp φ ψ => by
    obtain ⟨B₁, _, h₁⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    obtain ⟨B₂, _, h₂⟩ := compileFormulaWire_fanIn_poly (R := R) bounded ψ
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B₁ n + B₂ n + 2 := by omega
    exact ⟨hge, fanIn_notCirc _ (fanIn_mulCirc _ _ ((h₁ n extra spec env).2.mono (by omega))
      (fanIn_notCirc _ ((h₂ n extra spec env).2.mono (by omega)) hge) hge) hge⟩
  | _, .iff φ ψ => by
    obtain ⟨B₁, _, h₁⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    obtain ⟨B₂, _, h₂⟩ := compileFormulaWire_fanIn_poly (R := R) bounded ψ
    refine ⟨fun n => B₁ n + B₂ n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B₁ n + B₂ n + 2 := by omega
    have f₁ := (h₁ n extra spec env).2.mono (s := B₁ n + B₂ n + 2) (by omega)
    have f₂ := (h₂ n extra spec env).2.mono (s := B₁ n + B₂ n + 2) (by omega)
    exact ⟨hge, fanIn_mulCirc _ _
      (fanIn_notCirc _ (fanIn_mulCirc _ _ f₁ (fanIn_notCirc _ f₂ hge) hge) hge)
      (fanIn_notCirc _ (fanIn_mulCirc _ _ f₂ (fanIn_notCirc _ f₁ hge) hge) hge) hge⟩
  | _, .ex φ => by
    obtain ⟨B, _, ih⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    refine ⟨fun n => B n + n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B n + n + 2 := by omega
    refine ⟨hge, ?_⟩
    cases bounded
    · exact fanIn_notCirc _ (fanIn_bigProdCirc _ (fun a =>
        fanIn_notCirc _ ((ih n extra spec _).2.mono (by omega)) hge) (by simp; omega)) hge
    · exact fanIn_notCirc _ (fanIn_treeBigProdCirc _ (fun a =>
        fanIn_notCirc _ ((ih n extra spec _).2.mono (by omega)) hge) hge) hge
  | _, .all φ => by
    obtain ⟨B, _, ih⟩ := compileFormulaWire_fanIn_poly (R := R) bounded φ
    refine ⟨fun n => B n + n + 2, by fun_prop, fun n extra spec env => ?_⟩
    dsimp only; have hge : 2 ≤ B n + n + 2 := by omega
    refine ⟨hge, ?_⟩
    cases bounded
    · exact fanIn_bigProdCirc _ (fun a => (ih n extra spec _).2.mono (by omega)) (by simp; omega)
    · exact fanIn_treeBigProdCirc _ (fun a => (ih n extra spec _).2.mono (by omega)) hge

end

end Papers.arxiv_2302_13764

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.GateDecomps
public import Papers.arxiv_2303_02131.LayeredCircuit

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Papers.arxiv_2303_02131.LowerBounds.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A Core Subroutines: Parallelization, `COPY_c`, `CS_t`, and `CopySwap`

This module constructs genuine layered `SpacetimeCircuit`s over `{H, S, T, CNOT}` (and hence also
over `{U(2), CNOT}`) for the foundational Appendix A subroutines of Gui et al. (`arXiv:2303.02131`):
1. General lockstep parallelization (`parallelBlock`) for disjoint subcircuits, with exact depth,
   spacetime allocation, `ActiveSound`, and product unitary semantics.
2. **`COPY_c`** (Appendix A.1, Algorithm 3, Fig. 7): depth `t = log₂ c`, exact SA `2c - 2`
   (for `c = 2^t`), exact bit-copying action `|b⟩|0^{c-1}⟩ ↦ |b^c⟩`.
3. **`CS_t`** (Appendix A.2, Algorithm 4, Fig. 8): `2^t` parallel Fredkin (CSWAP) gates in
   constant depth `O(1)` and SA `O(2^t)`.
4. **`CopySwap`** (Appendix A.6, Algorithm 7, Fig. 13): depth `O(m)`, exact SA `O(2^m)` (proving
   the geometric sum bound `∑_{t=0}^{m-1} (m - t + 1) * 2^{t+1} ≤ 6 * 2^m`), dirty-qubit
   compatibility, and exact routing of qubit `0` into address slot `k`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Classical Permutation Semantics Helper -/

/-- A circuit `C` implements a classical bijection `f : (Fin q → Bool) → (Fin q → Bool)` if it maps
every computational basis state `|x⟩` to `|f x⟩`. -/
@[expose] def ImplementsPerm {q : ℕ} (C : Circuit q) (f : (Fin q → Bool) → Fin q → Bool) : Prop :=
  ∀ x : Fin q → Bool, Circuit.eval C (ket x) = ket (f x)

theorem implementsPerm_nil {q : ℕ} : ImplementsPerm ([] : Circuit q) id :=
  fun x => Circuit.eval_nil (ket x)

theorem implementsPerm_append {q : ℕ} {C₁ C₂ : Circuit q}
    {f₁ f₂ : (Fin q → Bool) → Fin q → Bool}
    (h₁ : ImplementsPerm C₁ f₁) (h₂ : ImplementsPerm C₂ f₂) :
    ImplementsPerm (C₁ ++ C₂) (f₂ ∘ f₁) := by
  intro x
  rw [Circuit.eval_append, h₁ x, h₂ (f₁ x)]
  rfl

theorem implementsPerm_adjoint {q : ℕ} {C : Circuit q} {f g : (Fin q → Bool) → Fin q → Bool}
    (hC : ImplementsPerm C f) (hfg : ∀ x, f (g x) = x) :
    ImplementsPerm (SpacetimeCircuit.circuitAdjoint C) g := by
  intro x
  have h1 := congrArg (Circuit.eval (SpacetimeCircuit.circuitAdjoint C)) (hC (g x))
  rw [SpacetimeCircuit.eval_circuitAdjoint_eval, hfg x] at h1
  exact h1.symm

/-- If `C` implements a bijection `f` with inverse `g`, then `(C.eval ψ).ofLp y = ψ.ofLp (g y)`. -/
theorem eval_apply_of_implementsPerm {q : ℕ} {C : Circuit q}
    {f g : (Fin q → Bool) → Fin q → Bool}
    (hC : ImplementsPerm C f) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (ψ : Qubits q) (y : Fin q → Bool) :
    (Circuit.eval C ψ).ofLp y = ψ.ofLp (g y) := by
  have hmat : ∀ z : Fin q → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) y z = if z = g y then 1 else 0 := by
    intro z
    rw [← Circuit.eval_ket_apply, hC z, ket_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← hgf z, ← h]
    · rw [h, hfg y]
  simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, hmat, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### General Lockstep Parallelization Combinator (`parallelBlock`) -/

/-- Helper: every gate in a circuit over `gateSetHSTCNOT` has `arity ≥ 1`. -/
theorem arity_pos_of_mem_gateSetHSTCNOT {p : Σ k, Gate k} (hp : p ∈ gateSetHSTCNOT) :
    1 ≤ p.1 := by
  rcases hp with h | h | h | h <;> have := congrArg Sigma.fst h <;> dsimp at this <;> omega

/-- Helper: every gate in a circuit over `gateSetU2CNOT` has `arity ≥ 1`. -/
theorem arity_pos_of_mem_gateSetU2CNOT {p : Σ k, Gate k} (hp : p ∈ gateSetU2CNOT) :
    1 ≤ p.1 := by
  rcases hp with h | h
  · omega
  · have := congrArg Sigma.fst h; dsimp at this; omega

/-- Lockstep parallelization of `k` subcircuits `Cs : Fin k → Circuit q` acting on pairwise
disjoint wire sets `S : Fin k → Finset (Fin q)`, each of length `≤ d`.
Layer `r` (`0 ≤ r < d`) contains the `r`-th gate of each `Cs i` (for those `i` with
`r < (Cs i).length`), and the active qubits at every layer are `⋃ i, S i`. -/
def parallelBlock {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    SpacetimeCircuit q where
  layers := List.ofFn fun r : Fin d =>
    (List.finRange k).filterMap fun i => (Cs i)[r.val]?
  wellFormed := by
    intro L hL
    rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_filterMap.mp hg with ⟨i, _, hi⟩
      exact har i g (List.mem_of_getElem? hi)
    · -- Pairwise disjointness from `List.nodup_finRange` and `hdisj`
      have hpw : ∀ (is : List (Fin k)), is.Nodup →
          (is.filterMap fun i => (Cs i)[r.val]?).Pairwise
            (fun g₁ g₂ => ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) := by
        intro is hnd
        induction is with
        | nil => simp
        | cons i is ih =>
          rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
          simp only [List.filterMap_cons]
          cases hopt : (Cs i)[r.val]? with
          | none => exact ih hnd'
          | some g =>
            refine List.pairwise_cons.mpr ⟨?_, ih hnd'⟩
            intro g' hg' a b hEq
            rcases List.mem_filterMap.mp hg' with ⟨j, hj_mem, hj_opt⟩
            have hne : i ≠ j := fun h => hi_not (h ▸ hj_mem)
            have ha : g.wires a ∈ S i := hwire i g (List.mem_of_getElem? hopt) a
            have hb : g'.wires b ∈ S j := hwire j g' (List.mem_of_getElem? hj_opt) b
            exact Finset.disjoint_left.mp (hdisj i j hne) ha (hEq ▸ hb)
      exact hpw (List.finRange k) (List.nodup_finRange k)
  active := fun _ w => decide (∃ i : Fin k, w ∈ S i)
  gate_active := fun t g hg a => by
    have hg' : g ∈ (List.finRange k).filterMap fun i => (Cs i)[t.val]? := by
      simpa using hg
    rcases List.mem_filterMap.mp hg' with ⟨i, _, hi⟩
    simp only [decide_eq_true_eq]
    exact ⟨i, hwire i g (List.mem_of_getElem? hi) a⟩

theorem depth_parallelBlock {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    (parallelBlock d Cs S har hwire hdisj).depth = d := by
  simp [parallelBlock, SpacetimeCircuit.depth_eq]

theorem isOver_parallelBlock {q k : ℕ} {B : Set (Σ m, Gate m)} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j))
    (hover : ∀ i, (Cs i).IsOver B) :
    (parallelBlock d Cs S har hwire hdisj).IsOver B := by
  intro g hg
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
  rcases List.mem_filterMap.mp hgL with ⟨i, _, hi⟩
  exact hover i g (List.mem_of_getElem? hi)

theorem wires_parallelBlock {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    ∀ g ∈ (parallelBlock d Cs S har hwire hdisj).toCircuit,
      ∀ a : Fin g.arity, ∃ i : Fin k, g.wires a ∈ S i := by
  intro g hg a
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  rcases List.mem_ofFn.mp hL with ⟨r, rfl⟩
  rcases List.mem_filterMap.mp hgL with ⟨i, _, hi⟩
  exact ⟨i, hwire i g (List.mem_of_getElem? hi) a⟩

theorem spacetimeAlloc_parallelBlock_le {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    (parallelBlock d Cs S har hwire hdisj).spacetimeAlloc ≤ d * ∑ i : Fin k, (S i).card := by
  rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  have hlayer : ∀ t : Fin (parallelBlock d Cs S har hwire hdisj).depth,
      (parallelBlock d Cs S har hwire hdisj).layerActiveCount t ≤ ∑ i : Fin k, (S i).card := by
    intro t
    have hcard : (parallelBlock d Cs S har hwire hdisj).layerActiveCount t =
        (Finset.univ.biUnion S).card := by
      rw [SpacetimeCircuit.layerActiveCount_eq]
      have hact : ∀ w, (parallelBlock d Cs S har hwire hdisj).active t w =
          decide (∃ i : Fin k, w ∈ S i) := fun _ => rfl
      simp only [hact, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp
    rw [hcard]
    exact Finset.card_biUnion_le
  calc ∑ t : Fin (parallelBlock d Cs S har hwire hdisj).depth,
        (parallelBlock d Cs S har hwire hdisj).layerActiveCount t
      ≤ ∑ _t : Fin (parallelBlock d Cs S har hwire hdisj).depth, ∑ i : Fin k, (S i).card :=
        Finset.sum_le_sum fun t _ => hlayer t
    _ = d * ∑ i : Fin k, (S i).card := by
        simp [depth_parallelBlock]

/-- ActiveSound for `parallelBlock`: if all qubits outside `⋃ i, S i` are `|0⟩` in `ψ₀`,
then `parallelBlock` is `ActiveSound` on `ψ₀` (since no gate ever touches qubits outside `⋃ i,
  S i`). -/
theorem activeSound_parallelBlock {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j))
    (ψ₀ : Qubits q)
    (hψ₀ : ∀ w : Fin q, (∀ i : Fin k, w ∉ S i) → ∀ x : Fin q → Bool, x w = true → ψ₀.ofLp x = 0) :
    (parallelBlock d Cs S har hwire hdisj).ActiveSound ψ₀ := by
  intro t w hw x hxw
  have hw_not : ∀ i : Fin k, w ∉ S i := by
    simp only [parallelBlock, decide_eq_false_iff_not, not_exists] at hw
    exact hw
  have hno_touch : ∀ g ∈ (parallelBlock d Cs S har hwire hdisj).prefixCircuit t.val,
      ∀ a : Fin g.arity, g.wires a ≠ w := by
    intro g hg a hEq
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    have hLmem : L ∈ (parallelBlock d Cs S har hwire hdisj).layers := List.mem_of_mem_take hL
    rcases List.mem_ofFn.mp hLmem with ⟨r, rfl⟩
    rcases List.mem_filterMap.mp hgL with ⟨i, _, hi⟩
    exact hw_not i (hEq ▸ hwire i g (List.mem_of_getElem? hi) a)
  simp only [SpacetimeCircuit.stateBefore_eq, Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hyw : y w = true
  · rw [hψ₀ w hw_not y hyw, mul_zero]
  · have hne : x w ≠ y w := by rw [hxw]; exact Ne.symm hyw
    rw [Circuit.matrix_eq_zero_of_ne hno_touch hne, zero_mul]

/-- Unitary matrix of `parallelBlock`: when every `Cs i` has length `≤ d`, the lockstep parallel
execution has the exact same unitary matrix as running `Cs 0, Cs 1, ..., Cs (k-1)` sequentially! -/
theorem matrix_parallelBlock {q k : ℕ} (d : ℕ) (Cs : Fin k → Circuit q)
    (S : Fin k → Finset (Fin q))
    (har : ∀ i, ∀ g ∈ Cs i, 1 ≤ g.arity)
    (hwire : ∀ i, ∀ g ∈ Cs i, ∀ a : Fin g.arity, g.wires a ∈ S i)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j))
    (hlen : ∀ i, (Cs i).length ≤ d) :
    (parallelBlock d Cs S har hwire hdisj).matrix =
      Circuit.matrix ((List.finRange k).flatMap Cs) := by
  -- Helper: circuits on disjoint wire sets commute
  have hcomm_circ : ∀ (C₁ C₂ : Circuit q),
      (∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
      Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
    intro C₁ C₂ hd
    induction C₁ with
    | nil => simp
    | cons g₁ C₁ ih₁ =>
      simp only [Circuit.matrix_cons]
      have hg₁ : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
        have h2 : ∀ (M : Circuit q),
            (∀ g₂ ∈ M, ∀ (a : Fin g₁.arity) (b : Fin g₂.arity), g₁.wires a ≠ g₂.wires b) →
            g₁.matrix * Circuit.matrix M = Circuit.matrix M * g₁.matrix := by
          intro M hM; induction M with
          | nil => simp
          | cons g₂ M ihM =>
            simp only [Circuit.matrix_cons]
            rw [← mul_assoc, ihM (fun x hx => hM x (List.mem_cons_of_mem _ hx)), mul_assoc,
              PlacedGate.matrix_comm_of_disjoint g₁ g₂ (hM g₂ (List.mem_cons_self ..)), ← mul_assoc]
        exact h2 C₂ fun g₂ hg₂ => hd g₁ (List.mem_cons_self ..) g₂ hg₂
      rw [mul_assoc, hg₁, ← mul_assoc,
        ih₁ (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b hb), mul_assoc]
  -- Induct on r ≤ d: first r layers of parallelBlock equal flatMap (fun i => (Cs i).take r)
  have haux : ∀ (r : ℕ), r ≤ d →
      Circuit.matrix ((List.ofFn fun t : Fin r =>
        (List.finRange k).filterMap fun i => (Cs i)[t.val]?).flatten) =
      Circuit.matrix ((List.finRange k).flatMap fun i => (Cs i).take r) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.ofFn_zero, List.flatten_nil, List.take_zero]
      have hnil : ((List.finRange k).flatMap fun _ : Fin k => ([] : Circuit q)) = [] := by
        induction List.finRange k with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hnil]
    | succ r ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, Circuit.matrix_append]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      -- Now show: matrix (layer r) * matrix (flatMap (take r)) = matrix (flatMap (take (r + 1)))
      have hmerge : ∀ (is : List (Fin k)), is.Nodup →
          Circuit.matrix (is.filterMap fun i => (Cs i)[r]?) *
          Circuit.matrix (is.flatMap fun i => (Cs i).take r) =
          Circuit.matrix (is.flatMap fun i => (Cs i).take (r + 1)) := by
        intro is hnd
        induction is with
        | nil => simp
        | cons i is ih_is =>
          rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
          simp only [List.filterMap_cons, List.flatMap_cons, Circuit.matrix_append]
          -- (Cs i).take (r + 1) = (Cs i).take r ++ (match (Cs i)[r]? with | none => [] | some g =>
          -- [g])
          have htake : (Cs i).take (r + 1) =
              (Cs i).take r ++ match (Cs i)[r]? with | none => [] | some g => [g] := by
            by_cases hlt : r < (Cs i).length
            · rw [List.getElem?_eq_getElem hlt, List.take_succ_eq_append_getElem hlt]
            · have hge : (Cs i).length ≤ r := Nat.le_of_not_lt hlt
              rw [List.getElem?_eq_none hge, List.take_of_length_le hge,
                List.take_of_length_le (by omega), List.append_nil]
          -- Disjointness between i and is
          have hd_i_is : ∀ (C₁ C₂ : Circuit q),
              (∀ g ∈ C₁, ∀ a : Fin g.arity, g.wires a ∈ S i) →
              (∀ g ∈ C₂, ∃ j ∈ is, ∀ b : Fin g.arity, g.wires b ∈ S j) →
              Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
            intro C₁ C₂ h1 h2
            refine hcomm_circ C₁ C₂ fun g₁ hg₁ g₂ hg₂ a b hEq => ?_
            rcases h2 g₂ hg₂ with ⟨j, hj, h2j⟩
            have hne : i ≠ j := fun h => hi_not (h ▸ hj)
            exact Finset.disjoint_left.mp (hdisj i j hne) (h1 g₁ hg₁ a) (hEq ▸ h2j b)
          have hstep_is : ∀ g ∈ is.filterMap (fun j => (Cs j)[r]?),
              ∃ j ∈ is, ∀ b : Fin g.arity, g.wires b ∈ S j := by
            intro g hg
            rcases List.mem_filterMap.mp hg with ⟨j, hj, hopt⟩
            exact ⟨j, hj, fun b => hwire j g (List.mem_of_getElem? hopt) b⟩
          have htake_is : ∀ g ∈ is.flatMap (fun j => (Cs j).take r),
              ∃ j ∈ is, ∀ b : Fin g.arity, g.wires b ∈ S j := by
            intro g hg
            rcases List.mem_flatMap.mp hg with ⟨j, hj, hmem⟩
            exact ⟨j, hj, fun b => hwire j g (List.mem_of_mem_take hmem) b⟩
          have hcomm1 : Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
              Circuit.matrix ((Cs i).take r) =
              Circuit.matrix ((Cs i).take r) * Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) :=
            (hd_i_is _ _ (fun g hg a => hwire i g (List.mem_of_mem_take hg) a) hstep_is).symm
          cases hopt : (Cs i)[r]? with
          | none =>
            rw [htake, hopt, List.append_nil]
            calc Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
                  (Circuit.matrix (is.flatMap fun j => (Cs j).take r) *
                   Circuit.matrix ((Cs i).take r))
                = (Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
                   Circuit.matrix (is.flatMap fun j => (Cs j).take r)) *
                   Circuit.matrix ((Cs i).take r) := by rw [mul_assoc]
              _ = Circuit.matrix (is.flatMap fun j => (Cs j).take (r + 1)) *
                   Circuit.matrix ((Cs i).take r) := by rw [ih_is hnd']
          | some g =>
            rw [htake, hopt, Circuit.matrix_cons, Circuit.matrix_append,
              Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
            have hcomm2 : g.matrix * Circuit.matrix (is.flatMap fun j => (Cs j).take r) =
                Circuit.matrix (is.flatMap fun j => (Cs j).take r) * g.matrix := by
              have h1 := hd_i_is [g] (is.flatMap fun j => (Cs j).take r)
                (fun g' hg' a => by
                  have hg'_eq := List.mem_singleton.mp hg'
                  subst g'
                  exact hwire i g (List.mem_of_getElem? hopt) a)
                htake_is
              simpa [Circuit.matrix_cons, Circuit.matrix_nil] using h1
            calc Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) * g.matrix *
                  (Circuit.matrix (is.flatMap fun j => (Cs j).take r) *
                   Circuit.matrix ((Cs i).take r))
                = Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
                  (g.matrix * Circuit.matrix (is.flatMap fun j => (Cs j).take r)) *
                   Circuit.matrix ((Cs i).take r) := by simp [mul_assoc]
              _ = Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
                  (Circuit.matrix (is.flatMap fun j => (Cs j).take r) * g.matrix) *
                   Circuit.matrix ((Cs i).take r) := by rw [hcomm2]
              _ = (Circuit.matrix (is.filterMap fun j => (Cs j)[r]?) *
                   Circuit.matrix (is.flatMap fun j => (Cs j).take r)) *
                  (g.matrix * Circuit.matrix ((Cs i).take r)) := by simp [mul_assoc]
              _ = Circuit.matrix (is.flatMap fun j => (Cs j).take (r + 1)) *
                  (g.matrix * Circuit.matrix ((Cs i).take r)) := by rw [ih_is hnd']
      exact hmerge (List.finRange k) (List.nodup_finRange k)
  have hD := haux d le_rfl
  have htake_all : ((List.finRange k).flatMap fun i => (Cs i).take d) =
      (List.finRange k).flatMap Cs := by
    refine List.flatMap_congr fun i _ => List.take_of_length_le (hlen i)
  rw [htake_all] at hD
  exact hD

/-! ### Appendix A.1: `COPY_c` Subroutine (Algorithm 3, Fig. 7) -/

/-- One copying layer `⊕_j` on `2^t` qubits (`j < t`): applies `2^j` parallel `CNOT`s from
qubit `k` to qubit `k + 2^j` for `k = 0, ..., 2^j - 1`. -/
@[expose] noncomputable def copyLayer (t : ℕ) (j : Fin t) : Layer (2 ^ t) :=
  (List.finRange (2 ^ j.val)).map fun (k : Fin (2 ^ j.val)) =>
    have hlt1 : k.val < 2 ^ t := by
      calc k.val < 2 ^ j.val := k.isLt
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt j.isLt)
    have hlt2 : k.val + 2 ^ j.val < 2 ^ t := by
      have h1 : 2 ^ (j.val + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) j.isLt
      rw [pow_succ] at h1
      omega
    have hne : (⟨k.val, hlt1⟩ : Fin (2 ^ t)) ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      have : 0 < 2 ^ j.val := by positivity
      omega
    place2 Gate.cnot ⟨k.val, hlt1⟩ ⟨k.val + 2 ^ j.val, hlt2⟩ hne

theorem copyLayer_eq (t : ℕ) (j : Fin t) :
    copyLayer t j =
      (List.finRange (2 ^ j.val)).map fun (k : Fin (2 ^ j.val)) =>
        have hlt1 : k.val < 2 ^ t :=
          lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt j.isLt))
        have hlt2 : k.val + 2 ^ j.val < 2 ^ t := by
          have h1 : 2 ^ (j.val + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) j.isLt
          rw [pow_succ] at h1; omega
        have hne : (⟨k.val, hlt1⟩ : Fin (2 ^ t)) ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := fun h => by
          have hval := congrArg Fin.val h; dsimp only at hval
          have : 0 < 2 ^ j.val := by positivity
          omega
        place2 Gate.cnot ⟨k.val, hlt1⟩ ⟨k.val + 2 ^ j.val, hlt2⟩ hne := rfl

/-- Wire lookup for `place1` with the dependent arity index. -/
theorem place1_wires_eq {q : ℕ} (U : Gate 1) (a : Fin q) (i : Fin (place1 U a).arity) :
    (place1 U a).wires i = a := rfl

/-- Wire lookup for `place2` with the dependent arity index. -/
theorem place2_wires_eq {q : ℕ} (U : Gate 2) (a b : Fin q) (hab : a ≠ b)
    (i : Fin (place2 U a b hab).arity) :
    (place2 U a b hab).wires i = if i.val = 0 then a else b := by
  fin_cases i <;> rfl

theorem copyLayer_wellFormed (t : ℕ) (j : Fin t) : Layer.WellFormed (copyLayer t j) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [copyLayer] at hg
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    simp [place2_arity]
  · rw [copyLayer, List.pairwise_map]
    refine (List.nodup_finRange (2 ^ j.val)).imp fun {k₁ k₂} hne a b hEq => ?_
    have h1 := k₁.isLt; have h2 := k₂.isLt
    rw [place2_wires_eq, place2_wires_eq] at hEq
    split_ifs at hEq <;> have hval := congrArg Fin.val hEq <;> dsimp only at hval
    · exact hne (Fin.ext hval)
    · omega
    · omega
    · exact hne (Fin.ext (by omega))

theorem copyLayer_isOver_HSTCNOT (t : ℕ) (j : Fin t) :
    Layer.IsOver gateSetHSTCNOT (copyLayer t j) := by
  intro g hg
  rw [copyLayer] at hg
  rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
  exact cnot_mem_gateSetHSTCNOT

/-- **`COPY_{2^t}` (Appendix A.1, Algorithm 3, Fig. 7)**:
Copies qubit `0` into all `2^t` qubits in depth `t` and exact spacetime allocation `2 * 2^t - 2`. -/
@[expose] noncomputable def copyCircuit (t : ℕ) : SpacetimeCircuit (2 ^ t) where
  layers := List.ofFn (copyLayer t)
  wellFormed := by
    intro L hL
    rcases List.mem_ofFn.mp hL with ⟨j, rfl⟩
    exact copyLayer_wellFormed t j
  active := fun j w => decide (w.val < 2 ^ (j.val + 1))
  gate_active := fun j g hg a => by
    have hj : j.val < t := by simpa using j.isLt
    have hg' : g ∈ copyLayer t ⟨j.val, hj⟩ := by simpa using hg
    rw [copyLayer] at hg'
    rcases List.mem_map.mp hg' with ⟨k, _, rfl⟩
    simp only [decide_eq_true_eq]
    have hk : k.val < 2 ^ j.val := k.isLt
    rw [pow_succ, place2_wires_eq]
    split_ifs <;> dsimp only <;> omega

@[simp]
theorem depth_copyCircuit (t : ℕ) : (copyCircuit t).depth = t := by
  simp [copyCircuit, SpacetimeCircuit.depth_eq]

theorem isOver_copyCircuit_HSTCNOT (t : ℕ) : (copyCircuit t).IsOver gateSetHSTCNOT := by
  intro g hg
  rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
  rcases List.mem_ofFn.mp hL with ⟨j, rfl⟩
  exact copyLayer_isOver_HSTCNOT t j g hgL

/-- Exact spacetime allocation of `COPY_{2^t}` (Algorithm 3): `SA = 2 * 2^t - 2` (`= 2c - 2`). -/
theorem spacetimeAlloc_copyCircuit (t : ℕ) :
    (copyCircuit t).spacetimeAlloc = 2 * 2 ^ t - 2 := by
  rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
  let e : Fin t ≃ Fin (copyCircuit t).depth := finCongr (depth_copyCircuit t).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  have hlayer : ∀ j : Fin t, (copyCircuit t).layerActiveCount (e j) = 2 ^ (j.val + 1) := by
    intro j
    have hle : 2 ^ (j.val + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) j.isLt
    have hcard : (Finset.univ.filter fun w : Fin (2 ^ t) => w.val < 2 ^ (j.val + 1)).card =
        2 ^ (j.val + 1) := by
      let f : Fin (2 ^ (j.val + 1)) ↪ Fin (2 ^ t) := Fin.castLEEmb hle
      have heq : (Finset.univ.filter fun w : Fin (2 ^ t) => w.val < 2 ^ (j.val + 1)) =
          Finset.univ.image f := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hw; exact ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩; exact k.isLt
      rw [heq, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    simp only [SpacetimeCircuit.layerActiveCount_eq, copyCircuit, decide_eq_true_eq,
      Finset.sum_boole, Nat.cast_id]
    exact hcard
  simp_rw [hlayer]
  have hgeom : ∀ m : ℕ, ∑ j : Fin m, 2 ^ (j.val + 1) = 2 * 2 ^ m - 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
  exact hgeom t

/-- Classical action of `copyLayer t j` on a computational basis state `|x⟩`. -/
theorem eval_copyLayer_ket (t : ℕ) (j : Fin t) (x : Fin (2 ^ t) → Bool) :
    Circuit.eval (copyLayer t j) (ket x) =
      ket (fun w =>
        if h : 2 ^ j.val ≤ w.val ∧ w.val < 2 ^ (j.val + 1) then
          xor (x w) (x ⟨w.val - 2 ^ j.val, by omega⟩)
        else x w) := by
  -- Induct on prefix of `List.finRange (2 ^ j.val)`
  have haux : ∀ (ks : List (Fin (2 ^ j.val))) (_ : ks.Nodup) (x : Fin (2 ^ t) → Bool),
      Circuit.eval (ks.map fun (k : Fin (2 ^ j.val)) =>
        have hlt1 : k.val < 2 ^ t :=
          lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt j.isLt))
        have hlt2 : k.val + 2 ^ j.val < 2 ^ t := by
          have h1 : 2 ^ (j.val + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) j.isLt
          rw [pow_succ] at h1; omega
        have hne : (⟨k.val, hlt1⟩ : Fin (2 ^ t)) ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := by
          intro h
          have hval := congrArg Fin.val h
          dsimp only at hval
          have : 0 < 2 ^ j.val := by positivity
          omega
        place2 Gate.cnot ⟨k.val, hlt1⟩ ⟨k.val + 2 ^ j.val, hlt2⟩ hne) (ket x) =
      ket (fun w =>
        if h : ∃ k ∈ ks, w.val = k.val + 2 ^ j.val then
          xor (x w) (x ⟨w.val - 2 ^ j.val, by omega⟩)
        else x w) := by
    intro ks hnd
    induction ks with
    | nil => intro x; simp
    | cons k ks ih =>
      intro x
      rcases List.nodup_cons.mp hnd with ⟨hk_not, hnd'⟩
      simp only [List.map_cons, Circuit.eval_cons]
      -- Single CNOT action on ket x
      have hlt1 : k.val < 2 ^ t :=
        lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt j.isLt))
      have hlt2 : k.val + 2 ^ j.val < 2 ^ t := by
        have h1 : 2 ^ (j.val + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) j.isLt
        rw [pow_succ] at h1; omega
      have hne : (⟨k.val, hlt1⟩ : Fin (2 ^ t)) ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        have : 0 < 2 ^ j.val := by positivity
        omega
      let x₁ : Fin (2 ^ t) → Bool :=
        Function.update x ⟨k.val + 2 ^ j.val, hlt2⟩
          (xor (x ⟨k.val + 2 ^ j.val, hlt2⟩) (x ⟨k.val, hlt1⟩))
      have hcnot : (place2 Gate.cnot ⟨k.val, hlt1⟩ ⟨k.val + 2 ^ j.val, hlt2⟩ hne).eval (ket x) =
          ket x₁ := by
        exact place2_cnot_eval_ket ⟨k.val, hlt1⟩ ⟨k.val + 2 ^ j.val, hlt2⟩ hne x
      rw [hcnot, ih hnd' x₁]
      congr 1; ext w
      by_cases hwk : w.val = k.val + 2 ^ j.val
      · have hnot_ks : ¬∃ k' ∈ ks, w.val = k'.val + 2 ^ j.val := by
          rintro ⟨k', hk', hEq⟩
          exact hk_not ((Fin.ext (by omega) : k = k') ▸ hk')
        have hw_eq : w = ⟨k.val + 2 ^ j.val, hlt2⟩ := Fin.ext hwk
        have hsub : (⟨w.val - 2 ^ j.val, by omega⟩ : Fin (2 ^ t)) = ⟨k.val, hlt1⟩ :=
          Fin.ext (by dsimp only; omega)
        have hmem_cons : ∃ k' ∈ k :: ks, w.val = k'.val + 2 ^ j.val :=
          ⟨k, List.mem_cons_self .., hwk⟩
        rw [dite_eq_right hnot_ks, dite_eq_left hmem_cons, hsub]
        simp only [hw_eq, x₁, Function.update_self]
      · have hiff : (∃ k' ∈ k :: ks, w.val = k'.val + 2 ^ j.val) ↔
            (∃ k' ∈ ks, w.val = k'.val + 2 ^ j.val) := by
          simp [hwk]
        by_cases hks : ∃ k' ∈ ks, w.val = k'.val + 2 ^ j.val
        · have hne1 : w ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := fun h => hwk (congrArg Fin.val h)
          have hne2 : (⟨w.val - 2 ^ j.val, by omega⟩ : Fin (2 ^ t)) ≠
            ⟨k.val + 2 ^ j.val, hlt2⟩ := by
            rcases hks with ⟨k', _, hk'⟩
            have := k'.isLt
            intro h
            have hval := congrArg Fin.val h
            dsimp only at hval
            omega
          rw [dite_eq_left hks, dite_eq_left (hiff.mpr hks)]
          simp only [x₁, Function.update_of_ne hne1, Function.update_of_ne hne2]
        · have hne1 : w ≠ ⟨k.val + 2 ^ j.val, hlt2⟩ := fun h => hwk (congrArg Fin.val h)
          rw [dite_eq_right hks, dite_eq_right (mt hiff.mp hks)]
          simp only [x₁, Function.update_of_ne hne1]
  rw [copyLayer, haux (List.finRange (2 ^ j.val)) (List.nodup_finRange _) x]
  congr 1; ext w
  have hiff : (∃ k ∈ List.finRange (2 ^ j.val), w.val = k.val + 2 ^ j.val) ↔
      (2 ^ j.val ≤ w.val ∧ w.val < 2 ^ (j.val + 1)) := by
    rw [pow_succ]
    constructor
    · rintro ⟨k, _, hk⟩; have := k.isLt; omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨w.val - 2 ^ j.val, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
  by_cases h : 2 ^ j.val ≤ w.val ∧ w.val < 2 ^ (j.val + 1)
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]

/-- Exact action of `copyCircuit t` (`COPY_{2^t}`, Eq. 9):
on any basis state `|b⟩|0^{2^t - 1}⟩`, `(copyCircuit t).eval` produces `|b^{2^t}⟩`. -/
theorem eval_copyCircuit_ket (t : ℕ) (b : Bool) :
    (copyCircuit t).eval (ket fun w : Fin (2 ^ t) => if w.val = 0 then b else false) =
      ket (fun _ : Fin (2 ^ t) => b) := by
  have hpre : ∀ r : ℕ, r ≤ t →
      Circuit.eval ((copyCircuit t).prefixCircuit r)
        (ket fun w : Fin (2 ^ t) => if w.val = 0 then b else false) =
      ket (fun w : Fin (2 ^ t) => if w.val < 2 ^ r then b else false) := by
    intro r hr; induction r with
    | zero =>
      simp only [SpacetimeCircuit.prefixCircuit_eq, List.take_zero, List.flatten_nil,
        Circuit.eval_nil,
        pow_zero]
      congr 1; ext w; by_cases hw : w.val = 0 <;> simp [hw]
    | succ r ih =>
      have hr' : r < (copyCircuit t).layers.length := by simp [copyCircuit]; omega
      rw [SpacetimeCircuit.prefixCircuit_eq, List.take_succ_eq_append_getElem hr',
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        Circuit.eval_append]
      change Circuit.eval ((copyCircuit t).layers[r])
        (Circuit.eval ((copyCircuit t).prefixCircuit r) _) = _
      rw [ih (by omega)]
      have hlayer : (copyCircuit t).layers[r] = copyLayer t ⟨r, hr⟩ := by simp [copyCircuit]
      rw [hlayer, eval_copyLayer_ket]
      congr 1; ext w
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
      by_cases h1 : w.val < 2 ^ r
      · have hnot : ¬(2 ^ r ≤ w.val ∧ w.val < 2 ^ (r + 1)) := by omega
        have hlt2 : w.val < 2 ^ (r + 1) := by omega
        rw [dite_eq_right hnot, ite_eq_left h1, ite_eq_left hlt2]
      · by_cases h2 : w.val < 2 ^ (r + 1)
        · have hband : 2 ^ r ≤ w.val ∧ w.val < 2 ^ (r + 1) := ⟨by omega, h2⟩
          have hsub : w.val - 2 ^ r < 2 ^ r := by omega
          rw [dite_eq_left hband, ite_eq_right h1, ite_eq_left hsub, ite_eq_left h2, Bool.false_xor]
        · have hnot : ¬(2 ^ r ≤ w.val ∧ w.val < 2 ^ (r + 1)) := by omega
          rw [dite_eq_right hnot, ite_eq_right h1, ite_eq_right h2]
  have hfull := hpre t le_rfl
  have heq : (copyCircuit t).prefixCircuit t = (copyCircuit t).toCircuit := by
    rw [SpacetimeCircuit.prefixCircuit_eq, SpacetimeCircuit.toCircuit_eq,
      List.take_of_length_le (by simp [copyCircuit])]
  rw [heq] at hfull
  rw [SpacetimeCircuit.eval_eq, hfull]
  congr 1; ext w; simp [w.isLt]

/-- `ActiveSound` for `copyCircuit t`: any state with qubits `1..2^t-1` in `|0⟩` keeps all inactive
qubits in `|0⟩` at every layer `j`. -/
theorem activeSound_copyCircuit (t : ℕ) (ψ₀ : Qubits (2 ^ t))
    (hψ₀ : ∀ x : Fin (2 ^ t) → Bool, (∃ w : Fin (2 ^ t), w.val ≠ 0 ∧ x w = true) → ψ₀.ofLp x = 0) :
    (copyCircuit t).ActiveSound ψ₀ := by
  intro j w hw x hxw
  have hw_ge : 2 ^ (j.val + 1) ≤ w.val := by
    simp only [copyCircuit, decide_eq_false_iff_not, not_lt] at hw; exact hw
  -- Every gate in prefixCircuit j.val touches only wires < 2 ^ j.val < 2 ^ (j.val + 1) ≤ w.val
  have hno_touch : ∀ g ∈ (copyCircuit t).prefixCircuit j.val, ∀ a : Fin g.arity, g.wires a ≠ w := by
    intro g hg a hEq
    rcases List.mem_flatten.mp hg with ⟨L, hL, hgL⟩
    rcases List.getElem_of_mem hL with ⟨r, hr_len, rfl⟩
    have hr_lt : r < j.val := by
      have := List.length_take_le j.val (copyCircuit t).layers
      omega
    have hr_t : r < t := lt_trans hr_lt (by simpa [depth_copyCircuit] using j.isLt)
    have hL_eq : ((copyCircuit t).layers.take j.val)[r] = copyLayer t ⟨r, hr_t⟩ := by
      simp [copyCircuit, List.getElem_take]
    rw [hL_eq, copyLayer] at hgL
    rcases List.mem_map.mp hgL with ⟨k, _, rfl⟩
    have hk : k.val < 2 ^ r := k.isLt
    have hpow : 2 ^ (r + 1) ≤ 2 ^ j.val := Nat.pow_le_pow_right (by norm_num) hr_lt
    have hpow2 : 2 ^ j.val < 2 ^ (j.val + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ j.val := by positivity
      omega
    rw [place2_wires_eq] at hEq
    have hval := congrArg Fin.val hEq
    split_ifs at hval <;> (rw [pow_succ] at hpow; dsimp only at hval; omega)
  simp only [SpacetimeCircuit.stateBefore_eq, Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hyw : y w = true
  · have hw0 : w.val ≠ 0 := by
      have : 0 < 2 ^ (j.val + 1) := by positivity
      omega
    rw [hψ₀ y ⟨w, hw0, hyw⟩, mul_zero]
  · have hne : x w ≠ y w := by rw [hxw]; exact Ne.symm hyw
    rw [Circuit.matrix_eq_zero_of_ne hno_touch hne, zero_mul]

/-! ### Appendix A.2: Parallel CSWAP `CS_t` (Algorithm 4, Fig. 8) -/

/-- Exact length of `circuitFredkin` (constant across all wire placements). -/
@[expose] def fredkinDepth : ℕ := 27

theorem fredkinDepth_eq : fredkinDepth = 27 := rfl

theorem circuitFredkin_length_le {q : ℕ} (a b c : Fin q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (circuitFredkin a b c hab hac hbc).length ≤ fredkinDepth := by
  simp [circuitFredkin_length, fredkinDepth]

/-- Single Fredkin gate wire-containment lemma. -/
theorem circuitFredkin_wires_mem {q : ℕ} (a b c : Fin q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ g ∈ circuitFredkin a b c hab hac hbc, ∀ i : Fin g.arity, g.wires i ∈ ({a, b,
      c} : Finset (Fin q)) := by
  intro g hg i
  simp only [circuitFredkin_eq, circuitToffoli_eq, circuitTdag_eq, List.cons_append,
    List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (rw [place1_wires_eq]; simp)
  | (rw [place2_wires_eq]; split_ifs <;> simp)

/-- Single Fredkin gate classical permutation on computational basis states. -/
def fredkinPerm {q : ℕ} (a b c : Fin q) (x : Fin q → Bool) : Fin q → Bool :=
  fun w =>
    if x a = true then
      if w = b then x c else if w = c then x b else x w
    else x w

theorem circuitFredkin_implementsPerm {q : ℕ} (a b c : Fin q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ImplementsPerm (circuitFredkin a b c hab hac hbc) (fredkinPerm a b c) := by
  intro x
  have hmat := circuitFredkin_matrix a b c hab hac hbc
  have hev : Circuit.eval (circuitFredkin a b c hab hac hbc) (ket x) =
      (place3 gateFredkin a b c hab hac hbc).eval (ket x) := by
    simp only [Circuit.eval, PlacedGate.eval, hmat]
  rw [hev, place3_fredkin_eval_ket]
  split_ifs with hxa
  · congr 1; funext w
    by_cases hwb : w = b
    · subst hwb; simp [fredkinPerm, hxa, Function.update_of_ne hbc]
    · by_cases hwc : w = c
      · subst hwc; simp [fredkinPerm, hxa, hwb]
      · simp [fredkinPerm, hxa, hwb, hwc]
  · congr 1; funext w
    simp [fredkinPerm, hxa]

/-- **`CS` (Appendix A.2, Algorithm 4, Fig. 8)**:
`k` parallel Fredkin (CSWAP) gates on pairwise disjoint triples `(ctrl i, left i, right i)`
compiled into `{H, S, T, CNOT}` in constant depth `fredkinDepth = 27` and spacetime allocation
`≤ 81 * k`. -/
noncomputable def parallelFredkin {q k : ℕ}
    (ctrl left right : Fin k → Fin q)
    (hcl : ∀ i, ctrl i ≠ left i) (hcr : ∀ i, ctrl i ≠ right i) (hlr : ∀ i, left i ≠ right i)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint ({ctrl i, left i, right i} : Finset (Fin q)) {ctrl j, left j, right j}) :
    SpacetimeCircuit q :=
  parallelBlock fredkinDepth
    (fun i => circuitFredkin (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i))
    (fun i => {ctrl i, left i, right i})
    (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT
      (circuitFredkin_isOver_HSTCNOT _ _ _ _ _ _ g hg))
    (fun _ => circuitFredkin_wires_mem _ _ _ _ _ _)
    hdisj

theorem depth_parallelFredkin {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl hcr hlr hdisj) :
    (parallelFredkin ctrl left right hcl hcr hlr hdisj).depth = fredkinDepth :=
  depth_parallelBlock ..

theorem isOver_parallelFredkin_HSTCNOT {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl hcr hlr hdisj) :
    (parallelFredkin ctrl left right hcl hcr hlr hdisj).IsOver gateSetHSTCNOT :=
  isOver_parallelBlock _ _ _ _ _ _ fun _ => circuitFredkin_isOver_HSTCNOT _ _ _ _ _ _

theorem wires_parallelFredkin {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl hcr hlr hdisj) :
    ∀ g ∈ (parallelFredkin ctrl left right hcl hcr hlr hdisj).toCircuit,
      ∀ a : Fin g.arity, ∃ i : Fin k,
        g.wires a ∈ ({ctrl i, left i, right i} : Finset (Fin q)) :=
  wires_parallelBlock _ _ _ _ _ _

theorem spacetimeAlloc_parallelFredkin_le {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl hcr hlr hdisj) :
    (parallelFredkin ctrl left right hcl hcr hlr hdisj).spacetimeAlloc ≤ 81 * k := by
  calc (parallelFredkin ctrl left right hcl hcr hlr hdisj).spacetimeAlloc
      ≤ fredkinDepth * ∑ i : Fin k, ({ctrl i, left i, right i} : Finset (Fin q)).card :=
        spacetimeAlloc_parallelBlock_le ..
    _ ≤ fredkinDepth * ∑ _i : Fin k, 3 := by
        gcongr with i _
        calc ({ctrl i, left i, right i} : Finset (Fin q)).card
            ≤ ({left i, right i} : Finset (Fin q)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({right i} : Finset (Fin q)).card + 1 + 1 := by
              have := Finset.card_insert_le (left i) ({right i} : Finset (Fin q)); omega
          _ = 3 := by simp
    _ = 81 * k := by simp [fredkinDepth]; ring

/-- Classical permutation action of `parallelFredkin`: simultaneously swaps `left i ↔ right i`
for every `i` with `x (ctrl i) = true`. -/
@[expose] noncomputable def parallelFredkinPerm {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (x : Fin q → Bool) : Fin q → Bool :=
  fun w =>
    if h : ∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i) then
      let i := h.choose
      if w = left i then x (right i) else x (left i)
    else x w

theorem parallelFredkinPerm_apply {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (x : Fin q → Bool) (w : Fin q) :
    parallelFredkinPerm ctrl left right x w =
      if h : ∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i) then
        let i := h.choose
        if w = left i then x (right i) else x (left i)
      else x w := rfl

theorem eval_parallelFredkin_ket {q k : ℕ} (ctrl left right : Fin k → Fin q)
    (hcl : ∀ i, ctrl i ≠ left i) (hcr : ∀ i, ctrl i ≠ right i) (hlr : ∀ i, left i ≠ right i)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint ({ctrl i, left i, right i} : Finset (Fin q)) {ctrl j, left j, right j})
    (x : Fin q → Bool) :
    (parallelFredkin ctrl left right hcl hcr hlr hdisj).eval (ket x) =
      ket (parallelFredkinPerm ctrl left right x) := by
  have hmat := matrix_parallelBlock fredkinDepth
    (fun i => circuitFredkin (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i))
    (fun i => {ctrl i, left i, right i})
    (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT
      (circuitFredkin_isOver_HSTCNOT _ _ _ _ _ _ g hg))
    (fun _ => circuitFredkin_wires_mem _ _ _ _ _ _)
    hdisj
    (fun _ => circuitFredkin_length_le _ _ _ _ _ _)
  have hev : (parallelFredkin ctrl left right hcl hcr hlr hdisj).eval (ket x) =
      Circuit.eval ((List.finRange k).flatMap fun i =>
        circuitFredkin (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i)) (ket x) := by
    change (unitaryEquiv (parallelBlock fredkinDepth
      (fun i => circuitFredkin (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i))
      (fun i => {ctrl i, left i, right i})
      (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT
        (circuitFredkin_isOver_HSTCNOT _ _ _ _ _ _ g hg))
      (fun _ => circuitFredkin_wires_mem _ _ _ _ _ _)
      hdisj).matrix) (ket x) = _
    rw [hmat]; rfl
  rw [hev]
  -- Induct on is : List (Fin k) with Nodup
  have haux : ∀ (is : List (Fin k)), is.Nodup → ∀ y : Fin q → Bool,
      Circuit.eval (is.flatMap fun i =>
        circuitFredkin (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i)) (ket y) =
      ket (fun w =>
        if h : ∃ i ∈ is, y (ctrl i) = true ∧ (w = left i ∨ w = right i) then
          let i := h.choose
          if w = left i then y (right i) else y (left i)
        else y w) := by
    intro is hnd
    induction is with
    | nil => intro y; simp
    | cons i is ih =>
      intro y
      rcases List.nodup_cons.mp hnd with ⟨hi_not, hnd'⟩
      rw [List.flatMap_cons, Circuit.eval_append,
        circuitFredkin_implementsPerm (ctrl i) (left i) (right i) (hcl i) (hcr i) (hlr i) y,
        ih hnd']
      congr 1; ext w
      let y₁ := fredkinPerm (ctrl i) (left i) (right i) y
      have hy₁_off : ∀ j ∈ is,
          y₁ (ctrl j) = y (ctrl j) ∧ y₁ (left j) = y (left j) ∧ y₁ (right j) = y (right j) := by
        intro j hj
        have hne : i ≠ j := fun h => hi_not (h ▸ hj)
        have hd := hdisj i j hne
        have hnot : ∀ u ∈ ({ctrl j, left j, right j} : Finset (Fin q)),
            u ≠ left i ∧ u ≠ right i := by
          intro u hu
          have h1 : u ∉ ({ctrl i, left i, right i} : Finset (Fin q)) :=
            Finset.disjoint_right.mp hd hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
          exact ⟨h1.2.1, h1.2.2⟩
        refine ⟨?_, ?_, ?_⟩
        · have h := hnot (ctrl j) (by simp); simp [y₁, fredkinPerm, h.1, h.2]
        · have h := hnot (left j) (by simp); simp [y₁, fredkinPerm, h.1, h.2]
        · have h := hnot (right j) (by simp); simp [y₁, fredkinPerm, h.1, h.2]
      by_cases hwi : y (ctrl i) = true ∧ (w = left i ∨ w = right i)
      · have hnot_is : ¬∃ j ∈ is, y₁ (ctrl j) = true ∧ (w = left j ∨ w = right j) := by
          rintro ⟨j, hj, _, hwj⟩
          have hne : i ≠ j := fun h => hi_not (h ▸ hj)
          have h1 : w ∈ ({ctrl i, left i, right i} : Finset (Fin q)) := by
            rcases hwi.2 with rfl | rfl <;> simp
          have h2 : w ∈ ({ctrl j, left j, right j} : Finset (Fin q)) := by
            rcases hwj with rfl | rfl <;> simp
          exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2
        have hex : ∃ j ∈ i :: is, y (ctrl j) = true ∧ (w = left j ∨ w = right j) :=
          ⟨i, List.mem_cons_self .., hwi⟩
        have hch : hex.choose = i := by
          have hspec := hex.choose_spec
          by_contra hne
          have h1 : w ∈ ({ctrl i, left i, right i} : Finset (Fin q)) := by
            rcases hwi.2 with rfl | rfl <;> simp
          have h2 : w ∈ ({ctrl hex.choose, left hex.choose,
              right hex.choose} : Finset (Fin q)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hspec.2.2 with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          exact Finset.disjoint_left.mp (hdisj i hex.choose (Ne.symm hne)) h1 h2
        rw [dite_eq_right hnot_is, dite_eq_left hex]
        dsimp only
        rw [hch]
        rcases hwi.2 with rfl | rfl
        · simp [fredkinPerm, hwi.1]
        · simp [fredkinPerm, hwi.1, (hlr i).symm]
      · have hiff : (∃ j ∈ i :: is, y (ctrl j) = true ∧ (w = left j ∨ w = right j)) ↔
            (∃ j ∈ is, y₁ (ctrl j) = true ∧ (w = left j ∨ w = right j)) := by
          constructor
          · rintro ⟨j, hj, hcj, hwj⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact absurd ⟨hcj, hwj⟩ hwi
            · exact ⟨j, hj', (hy₁_off j hj').1 ▸ hcj, hwj⟩
          · rintro ⟨j, hj, hcj, hwj⟩
            exact ⟨j, List.mem_cons_of_mem _ hj, (hy₁_off j hj).1 ▸ hcj, hwj⟩
        by_cases his : ∃ j ∈ is, y₁ (ctrl j) = true ∧ (w = left j ∨ w = right j)
        · have hex := hiff.mpr his
          have hch_eq : his.choose = hex.choose := by
            by_contra hne
            have h1 : w ∈ ({ctrl his.choose, left his.choose,
                right his.choose} : Finset (Fin q)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases his.choose_spec.2.2 with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have h2 : w ∈ ({ctrl hex.choose, left hex.choose,
                right hex.choose} : Finset (Fin q)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hex.choose_spec.2.2 with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            exact Finset.disjoint_left.mp (hdisj _ _ hne) h1 h2
          rw [dite_eq_left his, dite_eq_left hex]
          dsimp only
          rw [← hch_eq]
          have hj := his.choose_spec.1
          change (if w = left his.choose then y₁ (right his.choose) else y₁ (left his.choose)) = _
          rw [(hy₁_off _ hj).2.1, (hy₁_off _ hj).2.2]
        · rw [dite_eq_right his, dite_eq_right (mt hiff.mp his)]
          dsimp [y₁, fredkinPerm]
          by_cases hc : y (ctrl i) = true
          · have hwl : w ≠ left i := fun h => hwi ⟨hc, Or.inl h⟩
            have hwr : w ≠ right i := fun h => hwi ⟨hc, Or.inr h⟩
            simp [hc, hwl, hwr]
          · simp [hc]
  rw [haux (List.finRange k) (List.nodup_finRange k) x]
  congr 1; ext w
  have hiff : (∃ i ∈ List.finRange k, x (ctrl i) = true ∧ (w = left i ∨ w = right i)) ↔
      (∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i)) := by
    simp [List.mem_finRange]
  dsimp [parallelFredkinPerm]
  by_cases h : ∃ i : Fin k, x (ctrl i) = true ∧ (w = left i ∨ w = right i)
  · have h' := hiff.mpr h
    have hch : h'.choose = h.choose := by
      by_contra hne
      have h1 : w ∈ ({ctrl h'.choose, left h'.choose, right h'.choose} : Finset (Fin q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h'.choose_spec.2.2 with hw | hw
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr hw)
      have h2 : w ∈ ({ctrl h.choose, left h.choose, right h.choose} : Finset (Fin q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h.choose_spec.2 with hw | hw
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr hw)
      exact Finset.disjoint_left.mp (hdisj _ _ hne) h1 h2
    rw [dite_eq_left h', dite_eq_left h]
    simp only [hch]
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]


end Papers.arxiv_2303_02131

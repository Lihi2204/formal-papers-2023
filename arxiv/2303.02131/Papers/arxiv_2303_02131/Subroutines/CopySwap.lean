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

public import Papers.arxiv_2303_02131.Subroutines.Core

import Papers.arxiv_2303_02131.LowerBounds.Common
import Papers.arxiv_2303_02131.Subroutines.Parallel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A.6: `CopySwap` Subroutine (Fig. 13, Algorithm 7)

This module proves the geometric spacetime-allocation bound `∑ (m - t + 1) 2^{t+1} ≤ 6 * 2^m`
and constructs the layered `SpacetimeCircuit` `copySwapCircuit` over `{H, S, T, CNOT}` with depth
`28 * m`, spacetime allocation `≤ 90 * 2^m`, dirty-qubit compatibility, and exact routing of qubit
`0` into address slot `k`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Appendix A.6: `CopySwap` Geometric SA Sum and Construction (Fig. 13, Algorithm 7) -/

/-- **Fig. 13 Geometric Spacetime-Allocation Sum (`APPappendix.tex:651`)**:
`∑_{t=0}^{m-1} (m - t + 1) * 2^{t+1} ≤ 6 * 2^m` (confirming `SA = O(2^m)` for `CopySwap`!). -/
theorem copySwap_sa_sum_bound (m : ℕ) :
    ∑ t : Fin m, (m - t.val + 1) * 2 ^ (t.val + 1) ≤ 6 * 2 ^ m := by
  -- Exact closed form: ∑_{t=0}^{m-1} (m - t + 1) * 2^{t+1} = 6 * 2^m - 2 * m - 6 (for m ≥ 0)
  have hexact : ∀ m : ℕ,
      (∑ t : Fin m, (m - t.val + 1) * 2 ^ (t.val + 1)) + 2 * m + 6 = 6 * 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      -- Split off t = 0? Better: split off last term t = m, and shift (m+1 - t + 1) = (m - t + 1) +
      -- 1!
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hsplit : ∑ t : Fin m, (m + 1 - t.val + 1) * 2 ^ (t.val + 1) =
          (∑ t : Fin m, (m - t.val + 1) * 2 ^ (t.val + 1)) + ∑ t : Fin m, 2 ^ (t.val + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsub : m + 1 - t.val + 1 = (m - t.val + 1) + 1 := by omega
        rw [hsub, add_mul, one_mul]
      have hgeom : (∑ t : Fin m, 2 ^ (t.val + 1)) + 2 = 2 * 2 ^ m := by
        clear ih hsplit
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hp1 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
          have hp2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
          omega
      have hp1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
      rw [hsplit]
      have hlast : (m + 1 - m + 1) * 2 ^ (m + 1) = 2 * 2 ^ (m + 1) := by
        have : m + 1 - m + 1 = 2 := by omega
        rw [this]
      rw [hlast]
      omega
  have := hexact m
  omega

/-- Qubit layout for `CopySwap` on `m` address bits and `2^m` target slots:
- `addrWire m u i` (`u : Fin m`, `i < 2^u`): the `i`-th copy of address bit `u` (total `2^m - 1`
  qubits, where `i = 0` is the original input address bit `d_u` and `i ≥ 1` are fresh ancillas).
- `targWire m p` (`p : Fin (2^m)`): the `p`-th target slot (where `p = 0` is the input qubit to be
  routed and `p ≥ 1` are fresh or dirty target qubits).
Total qubits: `(2^m - 1) + 2^m = 2 * 2^m - 1` (matching Fig. 13 verbatim!). -/
@[expose] def copySwapQubits (m : ℕ) : ℕ := (2 ^ m - 1) + 2 ^ m

theorem copySwapQubits_eq (m : ℕ) : copySwapQubits m = (2 ^ m - 1) + 2 ^ m := rfl

/-- Index of the `i`-th copy of address bit `u : Fin m` (`i < 2^u`) inside `Fin (copySwapQubits m)`:
`2^u - 1 + i < 2^m - 1`. -/
@[expose] def csAddrWire (m : ℕ) (u : Fin m) (i : Fin (2 ^ u.val)) : Fin (copySwapQubits m) :=
  ⟨(2 ^ u.val - 1) + i.val, by
    have h1 : 2 ^ u.val + 2 ^ u.val ≤ 2 ^ m := by
      have : 2 ^ (u.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) u.isLt
      rw [pow_succ] at this; omega
    have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
    dsimp [copySwapQubits]; omega⟩

/-- Index of target slot `p : Fin (2^m)` inside `Fin (copySwapQubits m)`: `(2^m - 1) + p`. -/
@[expose] def csTargWire (m : ℕ) (p : Fin (2 ^ m)) : Fin (copySwapQubits m) :=
  ⟨(2 ^ m - 1) + p.val, by dsimp [copySwapQubits]; omega⟩

theorem csTargWire_val (m : ℕ) (p : Fin (2 ^ m)) :
    (csTargWire m p).val = (2 ^ m - 1) + p.val := rfl

theorem csAddrWire_ne_csTargWire (m : ℕ) (u : Fin m) (i : Fin (2 ^ u.val)) (p : Fin (2 ^ m)) :
    csAddrWire m u i ≠ csTargWire m p := by
  intro h; have := congrArg Fin.val h
  simp only [csAddrWire, csTargWire] at this
  have h1 : 2 ^ (u.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) u.isLt
  have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
  rw [pow_succ] at h1; omega

theorem csAddrWire_inj (m : ℕ) {u₁ u₂ : Fin m} {i₁ : Fin (2 ^ u₁.val)} {i₂ : Fin (2 ^ u₂.val)}
    (h : csAddrWire m u₁ i₁ = csAddrWire m u₂ i₂) : u₁ = u₂ ∧ i₁.val = i₂.val := by
  have hv := congrArg Fin.val h
  simp only [csAddrWire] at hv
  have hu : u₁.val = u₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ (u₁.val + 1) ≤ 2 ^ u₂.val := Nat.pow_le_pow_right (by norm_num) hlt
      have h2 : 1 ≤ 2 ^ u₁.val := Nat.one_le_two_pow
      rw [pow_succ] at h1; omega
    · have h1 : 2 ^ (u₂.val + 1) ≤ 2 ^ u₁.val := Nat.pow_le_pow_right (by norm_num) hgt
      have h2 : 1 ≤ 2 ^ u₂.val := Nat.one_le_two_pow
      rw [pow_succ] at h1; omega
  refine ⟨Fin.ext hu, ?_⟩
  have hv' : (2 ^ u₁.val - 1) + i₁.val = (2 ^ u₁.val - 1) + i₂.val := by
    simpa [hu] using hv
  omega

/-- Stage `t : Fin m` of `CopySwap`:
1. In parallel, expand each remaining address register `u > t` from `2^t` copies to `2^{t+1}` copies
   via `2^t` parallel CNOTs (depth 1).
2. In parallel, run `CS_t` using the `2^t` copies of address bit `t` to conditionally swap
   `targ[p] ↔ targ[p + 2^t]` for `p = 0 .. 2^t - 1` (depth `fredkinDepth = 27`).
Every qubit with `u ≤ t` stays active only up to `2^u` copies; qubits `u > t` have `2^{t+1}` active
copies; target slots `< 2^{t+1}` are active; all other qubits are inactive! -/
noncomputable def copySwapCopyStage (m : ℕ) (t : Fin m) : SpacetimeCircuit (copySwapQubits m) :=
  let pairs : List {p : Fin m × Fin (2 ^ t.val) // t.val < p.1.val} :=
    ((List.finRange m).product (List.finRange (2 ^ t.val))).attach.filterMap fun ⟨⟨u, i⟩, _⟩ =>
      if h : t.val < u.val then some ⟨(u, i), h⟩ else none
  let mkGate (x : {p : Fin m × Fin (2 ^ t.val) // t.val < p.1.val}) :
      PlacedGate (copySwapQubits m) :=
    let u := x.1.1
    let i := x.1.2
    have hpow : 2 ^ (t.val + 1) ≤ 2 ^ u.val := Nat.pow_le_pow_right (by norm_num) x.2
    have h1 : i.val < 2 ^ u.val := by rw [pow_succ] at hpow; omega
    have h2 : i.val + 2 ^ t.val < 2 ^ u.val := by rw [pow_succ] at hpow; omega
    let w1 := csAddrWire m u ⟨i.val, h1⟩
    let w2 := csAddrWire m u ⟨i.val + 2 ^ t.val, h2⟩
    have hne : w1 ≠ w2 := fun h => by
      have hi := (csAddrWire_inj m h).2
      dsimp only at hi
      have : 0 < 2 ^ t.val := by positivity
      omega
    place2 Gate.cnot w1 w2 hne
  let L : Layer (copySwapQubits m) := pairs.map mkGate
  let act : Fin (copySwapQubits m) → Bool := fun w =>
    decide (w.val < 2 ^ m - 1 ∧
      ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
        csAddrWire m u i = w ∧ i.val < 2 ^ (min u.val (t.val + 1))) ||
    decide (2 ^ m - 1 ≤ w.val ∧ w.val < (2 ^ m - 1) + 2 ^ (t.val + 1))
  { layers := [L]
    wellFormed := fun L' hL' => by
      rw [List.mem_singleton.mp hL']
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_map.mp hg with ⟨x, _, rfl⟩; simp [mkGate, place2_arity]
      · rw [List.pairwise_map]
        have hnd : pairs.Nodup := by
          refine ((List.nodup_finRange m).product
            (List.nodup_finRange (2 ^ t.val))).attach.filterMap ?_
          intro ⟨⟨u₁, i₁⟩, _⟩ ⟨⟨u₂, i₂⟩, _⟩ y h1 h2
          dsimp only at h1 h2
          split_ifs at h1 with ht1
          · split_ifs at h2 with ht2
            · simp only [Option.mem_def, Option.some.injEq] at h1 h2
              have hEq := congrArg Subtype.val (h1.trans h2.symm)
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              rfl
            · cases h2
          · cases h1
        refine hnd.imp fun {x₁ x₂} hne a b hEq => ?_
        dsimp only [mkGate] at a b hEq
        rw [place2_wires_eq, place2_wires_eq] at hEq
        split_ifs at hEq <;>
          (have hinj := csAddrWire_inj m hEq; dsimp only at hinj)
        · apply hne; apply Subtype.ext; exact Prod.ext hinj.1 (Fin.ext hinj.2)
        · have := x₁.1.2.isLt; have := x₂.1.2.isLt; omega
        · have := x₁.1.2.isLt; have := x₂.1.2.isLt; omega
        · apply hne; apply Subtype.ext; exact Prod.ext hinj.1 (Fin.ext (by omega))
    active := fun _ => act
    gate_active := fun j g hg a => by
      have hg' : g ∈ L := by
        have hj0 : j.val = 0 := by have := j.isLt; simp only [List.length_singleton] at this; omega
        simpa [hj0] using hg
      rcases List.mem_map.mp hg' with ⟨⟨⟨u, i⟩, htu⟩, _, rfl⟩
      simp only [act, Bool.or_eq_true, decide_eq_true_eq]
      left
      have hpow : 2 ^ (t.val + 1) ≤ 2 ^ u.val := Nat.pow_le_pow_right (by norm_num) htu
      have hmin : min u.val (t.val + 1) = t.val + 1 := Nat.min_eq_right htu
      dsimp only [mkGate] at a ⊢
      rw [place2_wires_eq]
      split_ifs
      · refine ⟨?_, u, ⟨i.val, by rw [pow_succ] at hpow; omega⟩, rfl, ?_⟩
        · have h1 : 2 ^ (u.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) u.isLt
          have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
          dsimp [csAddrWire]; rw [pow_succ] at h1 hpow; omega
        · dsimp only; rw [hmin, pow_succ]; omega
      · refine ⟨?_, u, ⟨i.val + 2 ^ t.val, by rw [pow_succ] at hpow; omega⟩, rfl, ?_⟩
        · have h1 : 2 ^ (u.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) u.isLt
          have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
          dsimp [csAddrWire]; rw [pow_succ] at h1 hpow; omega
        · dsimp only; rw [hmin, pow_succ]; omega }

/-- Swap stage `t : Fin m` of `CopySwap`: `2^t` parallel Fredkin gates controlled by copies of
address bit `t`, swapping target slots `p ↔ p + 2^t` for `p < 2^t`. -/
noncomputable def copySwapCSStage (m : ℕ) (t : Fin m) : SpacetimeCircuit (copySwapQubits m) :=
  let ctrl : Fin (2 ^ t.val) → Fin (copySwapQubits m) := fun p => csAddrWire m t p
  let left : Fin (2 ^ t.val) → Fin (copySwapQubits m) := fun p =>
    csTargWire m ⟨p.val,
      lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt t.isLt))⟩
  let right : Fin (2 ^ t.val) → Fin (copySwapQubits m) := fun p =>
    csTargWire m ⟨p.val + 2 ^ t.val, by
      have h1 : 2 ^ (t.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) t.isLt
      rw [pow_succ] at h1; omega⟩
  parallelFredkin ctrl left right
    (fun p => csAddrWire_ne_csTargWire m t p _)
    (fun p => csAddrWire_ne_csTargWire m t p _)
    (fun p h => by
      have := congrArg Fin.val h; simp [left, right, csTargWire] at this)
    (fun p₁ p₂ hne => by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
      · exact hne (Fin.ext (csAddrWire_inj m h).2)
      · exact csAddrWire_ne_csTargWire m t p₁ _ h
      · exact csAddrWire_ne_csTargWire m t p₁ _ h
      · exact csAddrWire_ne_csTargWire m t p₂ _ h.symm
      · have hv := congrArg Fin.val h
        dsimp only [left, csTargWire] at hv
        exact hne (Fin.ext (by omega))
      · have hv := congrArg Fin.val h
        dsimp only [left, right, csTargWire] at hv
        have := p₁.isLt; omega
      · exact csAddrWire_ne_csTargWire m t p₂ _ h.symm
      · have hv := congrArg Fin.val h
        dsimp only [left, right, csTargWire] at hv
        have := p₂.isLt; omega
      · have hv := congrArg Fin.val h
        dsimp only [right, csTargWire] at hv
        exact hne (Fin.ext (by omega)))

/-- **`CopySwap` circuit (Appendix A.6, Algorithm 7, Fig. 13)** on `2 * 2^m - 1` qubits:
For `t = 0, ..., m - 1`, performs `copySwapCopyStage m t` followed by `copySwapCSStage m t`. -/
noncomputable def copySwapCircuit (m : ℕ) : SpacetimeCircuit (copySwapQubits m) :=
  (List.finRange m).foldl
    (fun acc t => (acc.append (copySwapCopyStage m t)).append (copySwapCSStage m t))
    (SpacetimeCircuit.empty (copySwapQubits m))

/-- Depth of `copySwapCircuit m` is `(1 + fredkinDepth) * m = 28 * m = O(m)`. -/
theorem depth_copySwapCircuit (m : ℕ) :
    (copySwapCircuit m).depth = (1 + fredkinDepth) * m := by
  have haux : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      (ts.foldl (fun a t => (a.append (copySwapCopyStage m t)).append
        (copySwapCSStage m t)) acc).depth =
        acc.depth + (1 + fredkinDepth) * ts.length := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, ih, SpacetimeCircuit.depth_append]
      have h1 : (copySwapCopyStage m t).depth = 1 := rfl
      have h2 : (copySwapCSStage m t).depth = fredkinDepth := depth_parallelFredkin ..
      rw [h1, h2]; ring
  rw [copySwapCircuit, haux, SpacetimeCircuit.depth_empty, zero_add, List.length_finRange]

theorem isOver_copySwapCircuit_HSTCNOT (m : ℕ) :
    (copySwapCircuit m).IsOver gateSetHSTCNOT := by
  have hcopy_over : ∀ t : Fin m, (copySwapCopyStage m t).IsOver gateSetHSTCNOT := by
    intro t g hg
    simp only [copySwapCopyStage, SpacetimeCircuit.toCircuit_eq,
      List.flatten_cons, List.flatten_nil, List.append_nil] at hg
    rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
    exact cnot_mem_gateSetHSTCNOT
  have haux : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      acc.IsOver gateSetHSTCNOT →
      (ts.foldl (fun a t => (a.append (copySwapCopyStage m t)).append
        (copySwapCSStage m t)) acc).IsOver
        gateSetHSTCNOT := by
    intro ts; induction ts with
    | nil => intro acc hacc; exact hacc
    | cons t ts ih =>
      intro acc hacc
      exact ih _ (SpacetimeCircuit.isOver_append
        (SpacetimeCircuit.isOver_append hacc (hcopy_over t))
        (by unfold copySwapCSStage; exact isOver_parallelFredkin_HSTCNOT _ _ _ _ _ _ _))
  exact haux (List.finRange m) _ (fun _ h => by simp [SpacetimeCircuit.toCircuit_empty] at h)

/-- **Spacetime Allocation of `CopySwap` (Fig. 13)**: `SA(copySwapCircuit m) ≤ 90 * 2^m = O(2^m)`!
Notice how `copySwap_sa_sum_bound` yields `O(2^m)` rather than `O(m * 2^m)`. -/
theorem spacetimeAlloc_copySwapCircuit_le (m : ℕ) :
    (copySwapCircuit m).spacetimeAlloc ≤ 90 * 2 ^ m := by
  have haux : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      (ts.foldl (fun a t => (a.append (copySwapCopyStage m t)).append
        (copySwapCSStage m t)) acc).spacetimeAlloc =
      acc.spacetimeAlloc +
        (ts.map fun t => (copySwapCopyStage m t).spacetimeAlloc +
          (copySwapCSStage m t).spacetimeAlloc).sum := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih,
        SpacetimeCircuit.spacetimeAlloc_append]
      ring
  rw [copySwapCircuit, haux, SpacetimeCircuit.spacetimeAlloc_empty, zero_add]
  -- Bound each copySwapCopyStage m t by (m - t + 1) * 2^(t+1) + 2^t ≤ (m - t + 2) * 2^(t+1)
  have hcopy_sa : ∀ t : Fin m,
      (copySwapCopyStage m t).spacetimeAlloc ≤
        (m - t.val + 1) * 2 ^ (t.val + 1) + 2 ^ (t.val + 1) := by
    intro t
    have hcard_eq : (copySwapCopyStage m t).spacetimeAlloc =
        (Finset.univ.filter fun w : Fin (copySwapQubits m) =>
          (decide (w.val < 2 ^ m - 1 ∧
            ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
              csAddrWire m u i = w ∧ i.val < 2 ^ (min u.val (t.val + 1))) ||
           decide (2 ^ m - 1 ≤ w.val ∧ w.val < (2 ^ m - 1) + 2 ^ (t.val + 1))) = true).card := by
      rw [SpacetimeCircuit.spacetimeAlloc_eq_sum_layers]
      have hdep : (copySwapCopyStage m t).depth = 1 := by
        simp [copySwapCopyStage, SpacetimeCircuit.depth_eq]
      rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin (copySwapCopyStage m t).depth)
        (fun i hi => absurd (Fin.ext (by have := i.isLt; omega)) hi)]
      have hact : (copySwapCopyStage m t).layerActiveCount ⟨0, by omega⟩ =
          ∑ w : Fin (copySwapQubits m),
            if (decide (w.val < 2 ^ m - 1 ∧
              ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
                csAddrWire m u i = w ∧ i.val < 2 ^ (min u.val (t.val + 1))) ||
             decide (2 ^ m - 1 ≤ w.val ∧ w.val < (2 ^ m - 1) + 2 ^ (t.val + 1))) = true
            then 1 else 0 := rfl
      rw [hact, Finset.sum_boole, Nat.cast_id]
    rw [hcard_eq]
    -- Split active qubits into address qubits (< 2^m - 1) and target qubits (≥ 2^m - 1)
    let Saddr : Finset (Fin (copySwapQubits m)) :=
      Finset.univ.biUnion fun u : Fin m =>
        (Finset.univ.filter fun i : Fin (2 ^ u.val) => i.val < 2 ^ (min u.val (t.val + 1))).image
          (csAddrWire m u)
    let Starg : Finset (Fin (copySwapQubits m)) :=
      Finset.univ.filter fun w : Fin (copySwapQubits m) =>
        2 ^ m - 1 ≤ w.val ∧ w.val < (2 ^ m - 1) + 2 ^ (t.val + 1)
    have hsub : (Finset.univ.filter fun w : Fin (copySwapQubits m) =>
        (decide (w.val < 2 ^ m - 1 ∧
          ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
            csAddrWire m u i = w ∧ i.val < 2 ^ (min u.val (t.val + 1))) ||
         decide (2 ^ m - 1 ≤ w.val ∧ w.val < (2 ^ m - 1) + 2 ^ (t.val + 1))) = true) ⊆
        Saddr ∪ Starg := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
        decide_eq_true_eq] at hw
      rcases hw with ⟨_, u, i, rfl, hi⟩ | htarg
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htarg⟩)
    have hcard_addr : Saddr.card ≤ (m - t.val) * 2 ^ (t.val + 1) + 2 ^ (t.val + 1) := by
      calc Saddr.card
          ≤ ∑ u : Fin m, ((Finset.univ.filter fun i : Fin (2 ^ u.val) =>
              i.val < 2 ^ (min u.val (t.val + 1))).image (csAddrWire m u)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u : Fin m, 2 ^ (min u.val (t.val + 1)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            calc _ ≤ (Finset.univ.filter fun i : Fin (2 ^ u.val) =>
                    i.val < 2 ^ (min u.val (t.val + 1))).card := Finset.card_image_le
              _ ≤ 2 ^ (min u.val (t.val + 1)) := by
                  have hle : 2 ^ (min u.val (t.val + 1)) ≤ 2 ^ u.val :=
                    Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)
                  have hcard_f : (Finset.univ.filter fun i : Fin (2 ^ u.val) =>
                      i.val < 2 ^ (min u.val (t.val + 1))).card = 2 ^ (min u.val (t.val + 1)) := by
                    let f : Fin (2 ^ (min u.val (t.val + 1))) ↪ Fin (2 ^ u.val) := Fin.castLEEmb hle
                    have heq : (Finset.univ.filter fun i : Fin (2 ^ u.val) =>
                        i.val < 2 ^ (min u.val (t.val + 1))) = Finset.univ.image f := by
                      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_image, f]
                      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
                    rw [heq, Finset.card_image_of_injective _ f.injective, Finset.card_univ,
                      Fintype.card_fin]
                  omega
        _ ≤ (m - t.val) * 2 ^ (t.val + 1) + 2 ^ (t.val + 1) := by
            -- Split sum over u < t + 1 (geometric sum < 2^(t+1)) and u ≥ t + 1 (at most m - t terms
            -- of 2^(t+1))
            have hsplit : ∑ u : Fin m, 2 ^ (min u.val (t.val + 1)) =
                (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < t.val + 1), 2 ^ u.val) +
                (∑ u ∈ Finset.univ.filter (fun u : Fin m => ¬(u.val < t.val + 1)), 2 ^ (t.val +
                  1)) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun u : Fin m => u.val < t.val + 1)]
              congr 1
              · refine Finset.sum_congr rfl fun u hu => ?_
                have := (Finset.mem_filter.mp hu).2
                rw [Nat.min_eq_left (Nat.le_of_lt this)]
              · refine Finset.sum_congr rfl fun u hu => ?_
                have := (Finset.mem_filter.mp hu).2
                rw [Nat.min_eq_right (by omega)]
            rw [hsplit]
            have h1 : (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < t.val + 1), 2 ^ u.val) ≤
                2 ^ (t.val + 1) := by
              have hsub1 : (Finset.univ.filter fun u : Fin m => u.val < t.val + 1).image Fin.val ⊆
                  Finset.range (t.val + 1) := by
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
              calc ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < t.val + 1), 2 ^ u.val
                  = ∑ k ∈ (Finset.univ.filter fun u : Fin m => u.val < t.val +
                    1).image Fin.val, 2 ^ k := by
                    rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
                _ ≤ ∑ k ∈ Finset.range (t.val + 1), 2 ^ k :=
                    Finset.sum_le_sum_of_subset hsub1
                _ ≤ 2 ^ (t.val + 1) := by
                    have hg : ∀ k : ℕ, ∑ r ∈ Finset.range k, 2 ^ r + 1 = 2 ^ k := by
                      intro k; induction k with
                      | zero => simp
                      | succ k ihk => rw [Finset.sum_range_succ, pow_succ]; omega
                    have := hg (t.val + 1); omega
            have h2 : (∑ _u ∈ Finset.univ.filter (fun u : Fin m => ¬(u.val < t.val +
              1)), 2 ^ (t.val + 1)) ≤
                (m - t.val) * 2 ^ (t.val + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
              refine Nat.mul_le_mul_right _ ?_
              have hcard_ge : (Finset.univ.filter fun u : Fin m => ¬(u.val < t.val + 1)).card ≤
                m - t.val := by
                let f : Fin m → ℕ := fun u => u.val - (t.val + 1)
                have hsub2 : (Finset.univ.filter fun u : Fin m => ¬(u.val < t.val + 1)).image f ⊆
                    Finset.range (m - t.val) := by
                  intro k hk
                  rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
                  have := (Finset.mem_filter.mp hu).2
                  have := u.isLt
                  exact Finset.mem_range.mpr (by dsimp [f]; omega)
                have hinj : Set.InjOn f (Finset.univ.filter fun u : Fin m => ¬(u.val < t.val +
                  1)) := by
                  intro u₁ hu₁ u₂ hu₂ hEq
                  have h1 := (Finset.mem_filter.mp hu₁).2
                  have h2 := (Finset.mem_filter.mp hu₂).2
                  dsimp [f] at hEq
                  exact Fin.ext (by omega)
                calc _ = ((Finset.univ.filter fun u : Fin m => ¬(u.val < t.val +
                  1)).image f).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.range (m - t.val)).card := Finset.card_le_card hsub2
                  _ = m - t.val := Finset.card_range _
              exact hcard_ge
            omega
    have hcard_targ : Starg.card ≤ 2 ^ (t.val + 1) := by
      have hsub_t : Starg.image (fun w => w.val - (2 ^ m - 1)) ⊆ Finset.range (2 ^ (t.val +
        1)) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
        have := (Finset.mem_filter.mp hw).2
        exact Finset.mem_range.mpr (by omega)
      have hinj_t : Set.InjOn (fun w : Fin (copySwapQubits m) => w.val - (2 ^ m - 1)) Starg := by
        intro w₁ hw₁ w₂ hw₂ hEq
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        dsimp only at hEq
        exact Fin.ext (by omega)
      calc Starg.card = (Starg.image (fun w => w.val - (2 ^ m - 1))).card :=
            (Finset.card_image_of_injOn hinj_t).symm
        _ ≤ (Finset.range (2 ^ (t.val + 1))).card := Finset.card_le_card hsub_t
        _ = 2 ^ (t.val + 1) := Finset.card_range _
    calc _ ≤ (Saddr ∪ Starg).card := Finset.card_le_card hsub
      _ ≤ Saddr.card + Starg.card := Finset.card_union_le _ _
      _ ≤ _ := by
          have : (m - t.val) * 2 ^ (t.val + 1) + 2 ^ (t.val + 1) =
            (m - t.val + 1) * 2 ^ (t.val + 1) := by ring
          omega
  -- Sum over t : Fin m
  have hsum_eq : ((List.finRange m).map fun t =>
      (copySwapCopyStage m t).spacetimeAlloc + (copySwapCSStage m t).spacetimeAlloc).sum =
      ∑ t : Fin m, ((copySwapCopyStage m t).spacetimeAlloc +
        (copySwapCSStage m t).spacetimeAlloc) := by
    have hfin : ∀ (f : Fin m → ℕ), ((List.finRange m).map f).sum = ∑ t : Fin m, f t := fun f => by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    exact hfin _
  rw [hsum_eq]
  have hcs_sa : ∀ t : Fin m, (copySwapCSStage m t).spacetimeAlloc ≤ 81 * 2 ^ t.val :=
    fun t => spacetimeAlloc_parallelFredkin_le ..
  have hgeom : ∑ t : Fin m, 2 ^ t.val ≤ 2 ^ m := by
    have hg : ∀ k : ℕ, ∑ t : Fin k, 2 ^ t.val + 1 = 2 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Fin.sum_univ_castSucc]; simp [pow_succ]; omega
    have := hg m; omega
  have hgeom2 : ∑ t : Fin m, 2 ^ (t.val + 1) ≤ 2 * 2 ^ m := by
    calc ∑ t : Fin m, 2 ^ (t.val + 1) = ∑ t : Fin m, 2 * 2 ^ t.val :=
          Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
      _ = 2 * ∑ t : Fin m, 2 ^ t.val := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hgeom
  calc ∑ t : Fin m, ((copySwapCopyStage m t).spacetimeAlloc + (copySwapCSStage m t).spacetimeAlloc)
      ≤ ∑ t : Fin m, (((m - t.val + 1) * 2 ^ (t.val + 1) + 2 ^ (t.val + 1)) + 81 * 2 ^ t.val) :=
        Finset.sum_le_sum fun t _ => Nat.add_le_add (hcopy_sa t) (hcs_sa t)
    _ = (∑ t : Fin m, (m - t.val + 1) * 2 ^ (t.val + 1)) +
        (∑ t : Fin m, 2 ^ (t.val + 1)) + 81 * ∑ t : Fin m, 2 ^ t.val := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 6 * 2 ^ m + 2 * 2 ^ m + 81 * 2 ^ m := by
        have := copySwap_sa_sum_bound m; omega
    _ ≤ 90 * 2 ^ m := by omega

/-- Little-endian integer index decoded from `m` address bits `d : Fin m → Bool`. -/
@[expose] def bitsToNatLE {m : ℕ} (d : Fin m → Bool) : ℕ :=
  ∑ t : Fin m, if d t then 2 ^ t.val else 0

theorem bitsToNatLE_lt {m : ℕ} (d : Fin m → Bool) : bitsToNatLE d < 2 ^ m := by
  have haux : ∀ (k : ℕ) (f : Fin k →
    Bool), (∑ t : Fin k, if f t then 2 ^ t.val else 0) < 2 ^ k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc, pow_succ]
      have h1 := ih (fun t => f t.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last]
      cases f (Fin.last k) <;> simp <;> omega
  exact haux m d

/-- Target-slot permutation induced by `CopySwap` for address `d : Fin m → Bool`:
XORs the slot index `p` with `bitsToNatLE d` bit-by-bit (wait: in stage `t`, `CS_t` only swaps
`p < 2^t` with `p + 2^t`, so starting from `p = 0` it maps `0 ↦ bitsToNatLE d`, and in general it
is an exact involution `copySwapTargetPerm m d` on `Fin (2^m)`!). -/
def copySwapStepPerm (m : ℕ) (t : Fin m) (b : Bool) (p : Fin (2 ^ m)) : Fin (2 ^ m) :=
  if b then
    if h1 : p.val < 2 ^ t.val then
      ⟨p.val + 2 ^ t.val, by
        have hpow : 2 ^ (t.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) t.isLt
        rw [pow_succ] at hpow; omega⟩
    else if h2 : p.val < 2 ^ (t.val + 1) then
      ⟨p.val - 2 ^ t.val, by omega⟩
    else p
  else p

theorem copySwapStepPerm_invol (m : ℕ) (t : Fin m) (b : Bool) (p : Fin (2 ^ m)) :
    copySwapStepPerm m t b (copySwapStepPerm m t b p) = p := by
  cases b
  · rfl
  · dsimp [copySwapStepPerm]
    by_cases h1 : p.val < 2 ^ t.val
    · have hlt2 : p.val + 2 ^ t.val < 2 ^ (t.val + 1) := by rw [pow_succ]; omega
      have hnot1 : ¬ (p.val + 2 ^ t.val < 2 ^ t.val) := by omega
      simp only [h1, ↓reduceDIte, hnot1, hlt2]
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : p.val < 2 ^ (t.val + 1)
      · have hsub : p.val - 2 ^ t.val < 2 ^ t.val := by rw [pow_succ] at h2; omega
        simp only [h1, h2, ↓reduceDIte, hsub]
        exact Fin.ext (by dsimp only; omega)
      · simp [h1, h2]

/-- Cumulative target-slot bijection `copySwapTargMap m d` after all `m` stages of `CopySwap`. -/
def copySwapTargMap (m : ℕ) (d : Fin m → Bool) : Fin (2 ^ m) → Fin (2 ^ m) :=
  (List.finRange m).foldl (fun f t => copySwapStepPerm m t (d t) ∘ f) id

/-- `CopySwap` routes target slot `0` to target slot `bitsToNatLE d`! -/
theorem copySwapTargMap_zero (m : ℕ) (d : Fin m → Bool) :
    (copySwapTargMap m d ⟨0, by positivity⟩).val = bitsToNatLE d := by
  have haux : ∀ (r : ℕ) (hr : r ≤ m),
      (((List.finRange m).take r).foldl (fun f t => copySwapStepPerm m t (d t) ∘ f) id
        ⟨0, by positivity⟩).val =
      ∑ t : Fin r, if d ⟨t.val, by omega⟩ then 2 ^ t.val else 0 := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r < (List.finRange m).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hr', List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget : (List.finRange m)[r] = ⟨r, hr⟩ := by simp
      rw [hget]
      dsimp only [Function.comp_apply]
      set cur := ((List.finRange m).take r).foldl (fun f t => copySwapStepPerm m t (d t) ∘ f) id
        ⟨0, by positivity⟩
      have hcur : cur.val = ∑ t : Fin r, if d ⟨t.val, by omega⟩ then 2 ^ t.val else 0 :=
        ih (by omega)
      have hcur_lt : cur.val < 2 ^ r := by
        rw [hcur]
        exact bitsToNatLE_lt (fun t : Fin r => d ⟨t.val, by omega⟩)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      cases hdb : d ⟨r, hr⟩
      · simp [copySwapStepPerm, hcur]
      · simp only [copySwapStepPerm, ↓reduceIte, hcur_lt, ↓reduceDIte]
        rw [hcur]
  have hfull := haux m le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

/-- Exact classical action of `copySwapCircuit m` on any basis state whose copy-ancillas
(`csAddrWire m u i` with `i ≥ 1`) start in `|0⟩` and whose target register starts in ANY
arbitrary (possibly **dirty**!) basis state `targ : Fin (2^m) → Bool`:
- Every address copy `csAddrWire m u i` becomes `d u`, and
- Every target slot `csTargWire m p` receives `targ (copySwapTargInv m d p)`, in particular
  slot `bitsToNatLE d` receives `targ 0`! -/
def copySwapTargInv (m : ℕ) (d : Fin m → Bool) : Fin (2 ^ m) → Fin (2 ^ m) :=
  (List.finRange m).foldr (fun t f => copySwapStepPerm m t (d t) ∘ f) id

theorem copySwapTargInv_apply_map (m : ℕ) (d : Fin m → Bool) (p : Fin (2 ^ m)) :
    copySwapTargInv m d (copySwapTargMap m d p) = p := by
  have hshift : ∀ (l : List (Fin m)) (g : Fin (2 ^ m) → Fin (2 ^ m)) (x : Fin (2 ^ m)),
      (l.foldl (fun f s => copySwapStepPerm m s (d s) ∘ f) g) x =
      (l.foldl (fun f s => copySwapStepPerm m s (d s) ∘ f) id) (g x) := by
    intro l; induction l with
    | nil => intro g x; rfl
    | cons s l ihl =>
      intro g x
      simp only [List.foldl_cons]
      rw [ihl (copySwapStepPerm m s (d s) ∘ g) x, ihl (copySwapStepPerm m s (d s) ∘ id) (g x)]
      rfl
  have haux : ∀ (ts : List (Fin m)) (p : Fin (2 ^ m)),
      (ts.foldr (fun t f => copySwapStepPerm m t (d t) ∘ f) id)
        ((ts.foldl (fun f t => copySwapStepPerm m t (d t) ∘ f) id) p) = p := by
    intro ts; induction ts with
    | nil => intro p; rfl
    | cons t ts ih =>
      intro p
      simp only [List.foldr_cons, List.foldl_cons, Function.comp_apply]
      rw [hshift ts (copySwapStepPerm m t (d t) ∘ id) p, ih, Function.comp_apply, id_eq,
        copySwapStepPerm_invol]
  exact haux (List.finRange m) p

theorem copySwapTargMap_apply_inv (m : ℕ) (d : Fin m → Bool) (p : Fin (2 ^ m)) :
    copySwapTargMap m d (copySwapTargInv m d p) = p := by
  have hshift : ∀ (l : List (Fin m)) (g : Fin (2 ^ m) → Fin (2 ^ m)) (x : Fin (2 ^ m)),
      (l.foldl (fun f s => copySwapStepPerm m s (d s) ∘ f) g) x =
      (l.foldl (fun f s => copySwapStepPerm m s (d s) ∘ f) id) (g x) := by
    intro l; induction l with
    | nil => intro g x; rfl
    | cons s l ihl =>
      intro g x
      simp only [List.foldl_cons]
      rw [ihl (copySwapStepPerm m s (d s) ∘ g) x, ihl (copySwapStepPerm m s (d s) ∘ id) (g x)]
      rfl
  have haux : ∀ (ts : List (Fin m)) (p : Fin (2 ^ m)),
      (ts.foldl (fun f t => copySwapStepPerm m t (d t) ∘ f) id)
        ((ts.foldr (fun t f => copySwapStepPerm m t (d t) ∘ f) id) p) = p := by
    intro ts; induction ts with
    | nil => intro p; rfl
    | cons t ts ih =>
      intro p
      simp only [List.foldr_cons, List.foldl_cons, Function.comp_apply]
      rw [hshift ts (copySwapStepPerm m t (d t) ∘ id), Function.comp_apply, id_eq,
        copySwapStepPerm_invol, ih]
  exact haux (List.finRange m) p

/-- Construct a basis bitstring on `copySwapQubits m` from address bits `addr u i` and target
bits `targ p`. -/
@[expose] noncomputable def mkCopySwapState (m : ℕ) (addr : (u : Fin m) → Fin (2 ^ u.val) → Bool)
    (targ : Fin (2 ^ m) → Bool) : Fin (copySwapQubits m) → Bool :=
  fun w =>
    if h : w.val < 2 ^ m - 1 then
      if hu : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = w then
        addr hu.choose hu.choose_spec.choose
      else false
    else
      targ ⟨w.val - (2 ^ m - 1), by have hw := w.isLt; unfold copySwapQubits at hw; omega⟩

theorem mkCopySwapState_apply (m : ℕ) (addr : (u : Fin m) → Fin (2 ^ u.val) → Bool)
    (targ : Fin (2 ^ m) → Bool) (w : Fin (copySwapQubits m)) :
    mkCopySwapState m addr targ w =
      if h : w.val < 2 ^ m - 1 then
        if hu : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = w then
          addr hu.choose hu.choose_spec.choose
        else false
      else
        targ ⟨w.val - (2 ^ m - 1), by have hw := w.isLt; unfold copySwapQubits at hw; omega⟩ :=
  rfl

@[simp]
theorem mkCopySwapState_addr (m : ℕ) (addr : (u : Fin m) → Fin (2 ^ u.val) → Bool)
    (targ : Fin (2 ^ m) → Bool) (u : Fin m) (i : Fin (2 ^ u.val)) :
    mkCopySwapState m addr targ (csAddrWire m u i) = addr u i := by
  have hlt : (csAddrWire m u i).val < 2 ^ m - 1 := by
    have h1 : 2 ^ (u.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) u.isLt
    have h2 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
    dsimp [csAddrWire]; rw [pow_succ] at h1; omega
  have hex : ∃ u' : Fin m, ∃ i' : Fin (2 ^ u'.val), csAddrWire m u' i' = csAddrWire m u i :=
    ⟨u, i, rfl⟩
  simp only [mkCopySwapState, hlt, ↓reduceDIte, hex]
  have hinj := csAddrWire_inj m hex.choose_spec.choose_spec
  have hpair : (⟨hex.choose, hex.choose_spec.choose⟩ : Σ u' : Fin m, Fin (2 ^ u'.val)) =
      ⟨u, i⟩ :=
    Sigma.ext hinj.1 (by simp [Fin.heq_ext_iff, hinj.1, hinj.2])
  exact congrArg (fun p : Σ u' : Fin m, Fin (2 ^ u'.val) => addr p.1 p.2) hpair

@[simp]
theorem mkCopySwapState_targ (m : ℕ) (addr : (u : Fin m) → Fin (2 ^ u.val) → Bool)
    (targ : Fin (2 ^ m) → Bool) (p : Fin (2 ^ m)) :
    mkCopySwapState m addr targ (csTargWire m p) = targ p := by
  have hnot : ¬ ((csTargWire m p).val < 2 ^ m - 1) := by dsimp [csTargWire]; omega
  simp only [mkCopySwapState, hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp [csTargWire]; omega

/-- **Exact action of `copySwapCircuit m` (Eq. 20 / Fig. 13)** on any input address `|d⟩`, clean
copy ancillas, and **arbitrary (possibly dirty!)** target register `|targ⟩`:
- Copies `d u` into all `2^u` slots `csAddrWire m u i`, and
- Permutes target register by `copySwapTargMap m d` (moving `targ 0` to slot `bitsToNatLE d`!). -/
theorem eval_copySwapCircuit_ket (m : ℕ) (d : Fin m → Bool) (targ : Fin (2 ^ m) → Bool) :
    (copySwapCircuit m).eval
      (ket (mkCopySwapState m (fun u i => if i.val = 0 then d u else false) targ)) =
    ket (mkCopySwapState m (fun u _ => d u) (fun p => targ (copySwapTargInv m d p))) := by
  -- Helper: action of copySwapCopyStage m t on a state with copies < 2^t filled and ≥ 2^t zero
  have hcopy_stage : ∀ (t : Fin m) (curTarg : Fin (2 ^ m) → Bool),
      (copySwapCopyStage m t).eval
        (ket (mkCopySwapState m
          (fun u i => if i.val < 2 ^ (min u.val t.val) then d u else false) curTarg)) =
      ket (mkCopySwapState m
        (fun u i => if i.val < 2 ^ (min u.val (t.val + 1)) then d u else false) curTarg) := by
    intro t curTarg
    let x₀ := mkCopySwapState m
      (fun u i => if i.val < 2 ^ (min u.val t.val) then d u else false) curTarg
    let x₁ := mkCopySwapState m
      (fun u i => if i.val < 2 ^ (min u.val (t.val + 1)) then d u else false) curTarg
    change Circuit.eval ((copySwapCopyStage m t).layers.flatten) (ket x₀) = ket x₁
    simp only [copySwapCopyStage, List.flatten_cons, List.flatten_nil, List.append_nil]
    set pairs := ((List.finRange m).product (List.finRange (2 ^ t.val))).attach.filterMap
      (fun ⟨⟨u, i⟩, _⟩ => if h : t.val < u.val then some (⟨(u, i),
        h⟩ : {p : Fin m × Fin (2 ^ t.val) // t.val < p.1.val}) else none)
    have hnd : pairs.Nodup := by
      refine ((List.nodup_finRange m).product
        (List.nodup_finRange (2 ^ t.val))).attach.filterMap ?_
      intro ⟨⟨u₁, i₁⟩, _⟩ ⟨⟨u₂, i₂⟩, _⟩ y h1 h2
      dsimp only at h1 h2
      split_ifs at h1 with ht1
      · split_ifs at h2 with ht2
        · simp only [Option.mem_def, Option.some.injEq] at h1 h2
          have hEq := congrArg Subtype.val (h1.trans h2.symm)
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; rfl
        · cases h2
      · cases h1
    have haux : ∀ (ps : List {p : Fin m × Fin (2 ^ t.val) // t.val < p.1.val}),
        ps.Nodup → ∀ y : Fin (copySwapQubits m) → Bool,
        (∀ x ∈ ps, y (csAddrWire m x.1.1 ⟨x.1.2.val, by
            have hpow : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
              Nat.pow_le_pow_right (by norm_num) x.2
            rw [pow_succ] at hpow; omega⟩) = d x.1.1 ∧
          y (csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
            have hpow : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
              Nat.pow_le_pow_right (by norm_num) x.2
            rw [pow_succ] at hpow; omega⟩) = false) →
        Circuit.eval (ps.map fun (x : {p : Fin m × Fin (2 ^ t.val) // t.val < p.1.val}) =>
          have hpow : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
            Nat.pow_le_pow_right (by norm_num) x.2
          have h1 : x.1.2.val < 2 ^ x.1.1.val := by rw [pow_succ] at hpow; omega
          have h2 : x.1.2.val + 2 ^ t.val < 2 ^ x.1.1.val := by rw [pow_succ] at hpow; omega
          have hne : csAddrWire m x.1.1 ⟨x.1.2.val, h1⟩ ≠
            csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, h2⟩ := by
            intro h; have hi := (csAddrWire_inj m h).2; dsimp only at hi
            have : 0 < 2 ^ t.val := by positivity
            omega
          place2 Gate.cnot (csAddrWire m x.1.1 ⟨x.1.2.val, h1⟩)
            (csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, h2⟩) hne) (ket y) =
        ket (fun w =>
          if h : ∃ x ∈ ps,
              w = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hpow : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hpow; omega⟩ then
            d h.choose.1.1
          else y w) := by
      intro ps hps_nd
      induction ps with
      | nil => intro y _; simp
      | cons p ps ih =>
        intro y hy
        rcases List.nodup_cons.mp hps_nd with ⟨hp_not, hps_nd'⟩
        simp only [List.map_cons, Circuit.eval_cons]
        have hpow : 2 ^ (t.val + 1) ≤ 2 ^ p.1.1.val := Nat.pow_le_pow_right (by norm_num) p.2
        have h1 : p.1.2.val < 2 ^ p.1.1.val := by rw [pow_succ] at hpow; omega
        have h2 : p.1.2.val + 2 ^ t.val < 2 ^ p.1.1.val := by rw [pow_succ] at hpow; omega
        let w1 := csAddrWire m p.1.1 ⟨p.1.2.val, h1⟩
        let w2 := csAddrWire m p.1.1 ⟨p.1.2.val + 2 ^ t.val, h2⟩
        have hne : w1 ≠ w2 := fun h => by
          have hi := (csAddrWire_inj m h).2; dsimp only at hi
          have : 0 < 2 ^ t.val := by positivity
          omega
        have hyp := hy p (List.mem_cons_self ..)
        let y' := Function.update y w2 (d p.1.1)
        have hstep : (place2 Gate.cnot w1 w2 hne).eval (ket y) = ket y' := by
          rw [place2_cnot_eval_ket, hyp.1, hyp.2, Bool.false_xor]
        rw [hstep, ih hps_nd' y']
        · congr 1; ext w
          by_cases hww2 : w = w2
          · subst hww2
            have hnot_ps : ¬∃ x ∈ ps, w2 = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hp2; omega⟩ := by
              rintro ⟨x, hx, hEq⟩
              have hinj := csAddrWire_inj m hEq
              dsimp only [w2] at hinj
              have : p = x := Subtype.ext (Prod.ext hinj.1 (Fin.ext (by omega)))
              exact hp_not (this ▸ hx)
            have hex : ∃ x ∈ p :: ps, w2 = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hp2; omega⟩ := ⟨p, List.mem_cons_self .., rfl⟩
            have hch : hex.choose.1.1 = p.1.1 := (csAddrWire_inj m hex.choose_spec.2).1.symm
            rw [dite_eq_right hnot_ps, dite_eq_left hex, hch]
            simp [y']
          · have hiff : (∃ x ∈ p :: ps, w = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hp2; omega⟩) ↔
                (∃ x ∈ ps, w = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hp2; omega⟩) := by
              simp [hww2, w2]
            by_cases hps : ∃ x ∈ ps, w = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
                have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                  Nat.pow_le_pow_right (by norm_num) x.2
                rw [pow_succ] at hp2; omega⟩
            · have hex := hiff.mpr hps
              have hch : hps.choose.1.1 = hex.choose.1.1 :=
                (csAddrWire_inj m (hps.choose_spec.2.symm.trans hex.choose_spec.2)).1
              rw [dite_eq_left hps, dite_eq_left hex, hch]
            · rw [dite_eq_right hps, dite_eq_right (mt hiff.mp hps)]
              simp [y', Function.update_of_ne hww2]
        · intro x hx
          have hx_ne : p ≠ x := fun h => hp_not (h ▸ hx)
          have hne1 : csAddrWire m x.1.1 ⟨x.1.2.val, by
              have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                Nat.pow_le_pow_right (by norm_num) x.2
              rw [pow_succ] at hp2; omega⟩ ≠ w2 := by
            intro h
            have hi := (csAddrWire_inj m h).2
            dsimp only [w2] at hi
            have := x.1.2.isLt; omega
          have hne2 : csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
              have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                Nat.pow_le_pow_right (by norm_num) x.2
              rw [pow_succ] at hp2; omega⟩ ≠ w2 := by
            intro h; have hinj := csAddrWire_inj m h
            dsimp only [w2] at hinj
            exact hx_ne (Subtype.ext (Prod.ext hinj.1.symm (Fin.ext (by omega))))
          have hyx := hy x (List.mem_cons_of_mem _ hx)
          simp [y', Function.update_of_ne hne1, Function.update_of_ne hne2, hyx.1, hyx.2]
    rw [haux pairs hnd x₀]
    · congr 1; ext w
      by_cases hlt : w.val < 2 ^ m - 1
      · -- w is some csAddrWire m u i
        have hex_ui : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = w := by
          have haux_u : ∀ (k : ℕ) (wval : ℕ), wval < 2 ^ k - 1 →
              ∃ u : Fin k, 2 ^ u.val - 1 ≤ wval ∧ wval < 2 ^ (u.val + 1) - 1 := by
            intro k; induction k with
            | zero => intro wval hw; simp at hw
            | succ k ihk =>
              intro wval hw
              by_cases hlt_k : wval < 2 ^ k - 1
              · rcases ihk wval hlt_k with ⟨u, hu1, hu2⟩
                exact ⟨u.castSucc, hu1, hu2⟩
              · refine ⟨Fin.last k, ?_, ?_⟩
                · simp; omega
                · simp; omega
          rcases haux_u m w.val hlt with ⟨u, hu1, hu2⟩
          have h1 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
          refine ⟨u, ⟨w.val - (2 ^ u.val - 1), by rw [pow_succ] at hu2; omega⟩,
            Fin.ext (by dsimp [csAddrWire]; omega)⟩
        rcases hex_ui with ⟨u, i, rfl⟩
        dsimp only [x₀, x₁]
        rw [mkCopySwapState_addr, mkCopySwapState_addr]
        by_cases hmem : ∃ x ∈ pairs,
            csAddrWire m u i = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
              have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                Nat.pow_le_pow_right (by norm_num) x.2
              rw [pow_succ] at hp2; omega⟩
        · have hinj := csAddrWire_inj m hmem.choose_spec.2
          have htu : t.val < u.val := hinj.1 ▸ hmem.choose.2
          have hi_lt : i.val < 2 ^ (min u.val (t.val + 1)) := by
            rw [Nat.min_eq_right htu, pow_succ]
            have := hmem.choose.1.2.isLt; dsimp only at hinj; omega
          rw [dite_eq_left hmem, ← hinj.1, ite_eq_left hi_lt]
        · rw [dite_eq_right hmem]
          by_cases htu : t.val < u.val
          · have hnot_band : ¬ (2 ^ t.val ≤ i.val ∧ i.val < 2 ^ (t.val + 1)) := by
              rintro ⟨h1, h2⟩
              apply hmem
              let idx : Fin (2 ^ t.val) := ⟨i.val - 2 ^ t.val, by rw [pow_succ] at h2; omega⟩
              refine ⟨⟨(u, idx), htu⟩, ?_, ?_⟩
              · simp only [pairs, List.mem_filterMap]
                refine ⟨⟨(u, idx), List.mem_product.mpr
                    ⟨List.mem_finRange _, List.mem_finRange _⟩⟩,
                  List.mem_attach _ _, ?_⟩
                simp [htu]
              · exact Fin.ext (by dsimp [csAddrWire, idx]; omega)
            rw [Nat.min_eq_right (Nat.le_of_lt htu), Nat.min_eq_right htu]
            by_cases hi : i.val < 2 ^ t.val
            · have hi2 : i.val < 2 ^ (t.val + 1) := by rw [pow_succ]; omega
              simp [hi, hi2]
            · have hi2 : ¬ (i.val < 2 ^ (t.val + 1)) := fun h => hnot_band ⟨by omega, h⟩
              simp [hi, hi2]
          · have hmin1 : min u.val t.val = u.val := Nat.min_eq_left (by omega)
            have hmin2 : min u.val (t.val + 1) = u.val := Nat.min_eq_left (by omega)
            simp [hmin1, hmin2]
      · -- w is a target wire: untouched by copySwapCopyStage
        let p : Fin (2 ^ m) :=
          ⟨w.val - (2 ^ m - 1), by have hwlt := w.isLt; unfold copySwapQubits at hwlt; omega⟩
        have hw : w = csTargWire m p := Fin.ext (by dsimp [csTargWire, p]; omega)
        rw [hw]
        have hnot : ¬∃ x ∈ pairs,
            csTargWire m p = csAddrWire m x.1.1 ⟨x.1.2.val + 2 ^ t.val, by
              have hp2 : 2 ^ (t.val + 1) ≤ 2 ^ x.1.1.val :=
                Nat.pow_le_pow_right (by norm_num) x.2
              rw [pow_succ] at hp2; omega⟩ := by
          rintro ⟨x, _, hEq⟩
          exact csAddrWire_ne_csTargWire m _ _ _ hEq.symm
        simp [hnot, x₀, x₁]
    · intro x _
      have hmin : min x.1.1.val t.val = t.val := Nat.min_eq_right (Nat.le_of_lt x.2)
      refine ⟨?_, ?_⟩
      · simp [x₀, hmin, x.1.2.isLt]
      · have : ¬ (x.1.2.val + 2 ^ t.val < 2 ^ t.val) := by omega
        simp [x₀, hmin, this]
  -- Helper: action of copySwapCSStage m t
  have hcs_stage : ∀ (t : Fin m) (curTarg : Fin (2 ^ m) → Bool),
      (copySwapCSStage m t).eval
        (ket (mkCopySwapState m
          (fun u i => if i.val < 2 ^ (min u.val (t.val + 1)) then d u else false) curTarg)) =
      ket (mkCopySwapState m
        (fun u i => if i.val < 2 ^ (min u.val (t.val + 1)) then d u else false)
        (fun p => curTarg (copySwapStepPerm m t (d t) p))) := by
    intro t curTarg
    rw [copySwapCSStage, eval_parallelFredkin_ket]
    congr 1; ext w
    have hpL : ∀ p : Fin (2 ^ t.val), p.val < 2 ^ m := fun p =>
      lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt t.isLt))
    have hpR : ∀ p : Fin (2 ^ t.val), p.val + 2 ^ t.val < 2 ^ m := fun p => by
      have h1 : 2 ^ (t.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) t.isLt
      rw [pow_succ] at h1; omega
    by_cases hlt : w.val < 2 ^ m - 1
    · have hnot : ¬∃ p : Fin (2 ^ t.val),
          mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val (t.val +
            1)) then d u else false) curTarg
            (csAddrWire m t p) = true ∧
          (w = csTargWire m ⟨p.val, hpL p⟩ ∨ w = csTargWire m ⟨p.val + 2 ^ t.val, hpR p⟩) := by
        rintro ⟨p, _, hw | hw⟩ <;> (rw [hw] at hlt; dsimp [csTargWire] at hlt; omega)
      rw [parallelFredkinPerm_apply, dite_eq_right hnot]
      simp only [mkCopySwapState, hlt, ↓reduceDIte]
    · let q : Fin (2 ^ m) :=
        ⟨w.val - (2 ^ m - 1), by have hwlt := w.isLt; unfold copySwapQubits at hwlt; omega⟩
      have hw : w = csTargWire m q := Fin.ext (by dsimp [csTargWire, q]; omega)
      rw [hw, mkCopySwapState_targ]
      have hmin_t : min t.val (t.val + 1) = t.val := Nat.min_eq_left (by omega)
      cases hdt : d t
      · have hnot : ¬∃ p : Fin (2 ^ t.val),
            mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val (t.val +
              1)) then d u else false) curTarg
              (csAddrWire m t p) = true ∧
            (csTargWire m q = csTargWire m ⟨p.val, hpL p⟩ ∨
              csTargWire m q = csTargWire m ⟨p.val + 2 ^ t.val, hpR p⟩) := by
          rintro ⟨p, hp, _⟩
          rw [mkCopySwapState_addr, hmin_t, ite_eq_left p.isLt, hdt] at hp
          cases hp
        rw [parallelFredkinPerm_apply, dite_eq_right hnot, mkCopySwapState_targ]
        simp [copySwapStepPerm]
      · by_cases hq1 : q.val < 2 ^ t.val
        · have hex : ∃ p : Fin (2 ^ t.val),
              mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val (t.val +
                1)) then d u else false) curTarg
                (csAddrWire m t p) = true ∧
              (csTargWire m q = csTargWire m ⟨p.val, hpL p⟩ ∨
                csTargWire m q = csTargWire m ⟨p.val + 2 ^ t.val, hpR p⟩) := by
            refine ⟨⟨q.val, hq1⟩, ?_, Or.inl (Fin.ext rfl)⟩
            rw [mkCopySwapState_addr, hmin_t, ite_eq_left hq1, hdt]
          have hch : hex.choose.val = q.val := by
            rcases hex.choose_spec.2 with h | h
            · have hv : (2 ^ m - 1) + q.val = (2 ^ m - 1) + hex.choose.val := congrArg Fin.val h
              omega
            · have hv : (2 ^ m - 1) + q.val = (2 ^ m - 1) + (hex.choose.val + 2 ^ t.val) :=
                congrArg Fin.val h
              omega
          have hleft : csTargWire m q = csTargWire m ⟨hex.choose.val, hpL hex.choose⟩ :=
            Fin.ext (show (2 ^ m - 1) + q.val = (2 ^ m - 1) + hex.choose.val by omega)
          rw [parallelFredkinPerm_apply, dite_eq_left hex, ite_eq_left hleft, mkCopySwapState_targ]
          simp only [copySwapStepPerm, hq1, ↓reduceIte, ↓reduceDIte]
          congr 1; exact Fin.ext (show hex.choose.val + 2 ^ t.val = q.val + 2 ^ t.val by omega)
        · by_cases hq2 : q.val < 2 ^ (t.val + 1)
          · have hsub_lt : q.val - 2 ^ t.val < 2 ^ t.val := by rw [pow_succ] at hq2; omega
            have hex : ∃ p : Fin (2 ^ t.val),
                mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val (t.val +
                  1)) then d u else false) curTarg
                  (csAddrWire m t p) = true ∧
                (csTargWire m q = csTargWire m ⟨p.val, hpL p⟩ ∨
                  csTargWire m q = csTargWire m ⟨p.val + 2 ^ t.val, hpR p⟩) := by
              refine ⟨⟨q.val - 2 ^ t.val, hsub_lt⟩, ?_,
                Or.inr (Fin.ext (by dsimp [csTargWire]; omega))⟩
              rw [mkCopySwapState_addr, hmin_t, ite_eq_left hsub_lt, hdt]
            have hch : hex.choose.val = q.val - 2 ^ t.val := by
              rcases hex.choose_spec.2 with h | h
              · have hv : (2 ^ m - 1) + q.val = (2 ^ m - 1) + hex.choose.val := congrArg Fin.val h
                have := hex.choose.isLt; omega
              · have hv : (2 ^ m - 1) + q.val = (2 ^ m - 1) + (hex.choose.val + 2 ^ t.val) :=
                  congrArg Fin.val h
                omega
            have hne_left : csTargWire m q ≠ csTargWire m ⟨hex.choose.val, hpL hex.choose⟩ := by
              intro h; have hv : (2 ^ m - 1) + q.val = (2 ^ m - 1) + hex.choose.val :=
                congrArg Fin.val h
              have := hex.choose.isLt; omega
            rw [parallelFredkinPerm_apply, dite_eq_left hex, ite_eq_right hne_left,
              mkCopySwapState_targ]
            simp only [copySwapStepPerm, hq1, hq2, ↓reduceIte, ↓reduceDIte]
            congr 1; exact Fin.ext (show hex.choose.val = q.val - 2 ^ t.val by omega)
          · have hnot : ¬∃ p : Fin (2 ^ t.val),
                mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val (t.val +
                  1)) then d u else false) curTarg
                  (csAddrWire m t p) = true ∧
                (csTargWire m q = csTargWire m ⟨p.val, hpL p⟩ ∨
                  csTargWire m q = csTargWire m ⟨p.val + 2 ^ t.val, hpR p⟩) := by
              rintro ⟨p, _, h | h⟩ <;> have hv := congrArg Fin.val h <;>
                dsimp only [csTargWire] at hv <;> (have := p.isLt; rw [pow_succ] at hq2; omega)
            rw [parallelFredkinPerm_apply, dite_eq_right hnot, mkCopySwapState_targ]
            simp [copySwapStepPerm, hq1, hq2]
  -- Induct on prefix length r ≤ m of List.finRange m
  have hrec : ∀ (r : ℕ) (hr : r ≤ m),
      (((List.finRange m).take r).foldl
        (fun acc t => (acc.append (copySwapCopyStage m t)).append (copySwapCSStage m t))
        (SpacetimeCircuit.empty (copySwapQubits m))).eval
        (ket (mkCopySwapState m (fun u i => if i.val = 0 then d u else false) targ)) =
      ket (mkCopySwapState m (fun u i => if i.val < 2 ^ (min u.val r) then d u else false)
        (fun p => targ (((List.finRange m).take r).foldr
          (fun t f => copySwapStepPerm m t (d t) ∘ f) id p))) := by
    intro r hr; induction r with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, List.foldr_nil, id_eq,
        SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty, Circuit.eval_nil]
      congr 1; ext w
      by_cases hlt : w.val < 2 ^ m - 1
      · simp only [mkCopySwapState, hlt, ↓reduceDIte]
        by_cases hu : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = w
        · rw [dite_eq_left hu, dite_eq_left hu]; simp
        · rw [dite_eq_right hu, dite_eq_right hu]
      · simp [mkCopySwapState, hlt]
    | succ r ih =>
      have hr' : r < (List.finRange m).length := by simp; omega
      have hget : (List.finRange m)[r] = ⟨r, hr⟩ := by simp
      rw [List.take_succ_eq_append_getElem hr', List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldr_append, List.foldr_cons, List.foldr_nil, hget]
      rw [SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append, ih (by omega),
        hcopy_stage ⟨r, hr⟩, hcs_stage ⟨r, hr⟩]
      congr 1; ext w
      by_cases hlt : w.val < 2 ^ m - 1
      · simp only [mkCopySwapState, hlt, ↓reduceDIte]
      · let p : Fin (2 ^ m) :=
          ⟨w.val - (2 ^ m - 1), by have hw := w.isLt; unfold copySwapQubits at hw; omega⟩
        have hw : w = csTargWire m p := Fin.ext (by dsimp [csTargWire, p]; omega)
        rw [hw, mkCopySwapState_targ, mkCopySwapState_targ]
        have hfoldr : ∀ (l : List (Fin m)) (g : Fin (2 ^ m) → Fin (2 ^ m)) (x : Fin (2 ^ m)),
            (l.foldr (fun t f => copySwapStepPerm m t (d t) ∘ f) g) x =
            (l.foldr (fun t f => copySwapStepPerm m t (d t) ∘ f) id) (g x) := by
          intro l; induction l with
          | nil => intro g x; rfl
          | cons s l ihl =>
            intro g x; simp only [List.foldr_cons, Function.comp_apply]; rw [ihl]
        rw [hfoldr (List.take r (List.finRange m)) (copySwapStepPerm m ⟨r, hr⟩ (d ⟨r, hr⟩) ∘ id) p]
        rfl
  have hfull := hrec m le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rw [copySwapCircuit, hfull]
  congr 1; ext w
  by_cases hlt : w.val < 2 ^ m - 1
  · simp only [mkCopySwapState, hlt, ↓reduceDIte]
    by_cases hu : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val), csAddrWire m u i = w
    · rw [dite_eq_left hu, dite_eq_left hu]
      have hmin : min hu.choose.val m = hu.choose.val :=
        Nat.min_eq_left (Nat.le_of_lt hu.choose.isLt)
      rw [ite_eq_left (by rw [hmin]; exact hu.choose_spec.choose.isLt)]
    · rw [dite_eq_right hu, dite_eq_right hu]
  · simp [mkCopySwapState, hlt, copySwapTargInv]

/-! ### Exact `{H, S, T, CNOT}` Inverse `copySwapCircuitInv` -/

/-- Exact `{H, S, T, CNOT}` inverse of `copySwapCircuit m`: reverses the `2 * m` self-inverse
stages (`copySwapCSStage` and `copySwapCopyStage`) in reverse index order. -/
noncomputable def copySwapCircuitInv (m : ℕ) : SpacetimeCircuit (copySwapQubits m) :=
  (List.finRange m).reverse.foldl
    (fun acc t => (acc.append (copySwapCSStage m t)).append (copySwapCopyStage m t))
    (SpacetimeCircuit.empty (copySwapQubits m))

theorem depth_copySwapCircuitInv (m : ℕ) :
    (copySwapCircuitInv m).depth = 28 * m := by
  have haux : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      (ts.foldl (fun a t => (a.append (copySwapCSStage m t)).append (copySwapCopyStage m t))
        acc).depth = acc.depth + 28 * ts.length := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, SpacetimeCircuit.depth_append, SpacetimeCircuit.depth_append]
      have hd1 : (copySwapCSStage m t).depth = 27 := by
        simp [copySwapCSStage, depth_parallelFredkin, fredkinDepth_eq]
      have hd2 : (copySwapCopyStage m t).depth = 1 := rfl
      rw [hd1, hd2]
      ring
  unfold copySwapCircuitInv
  rw [haux, SpacetimeCircuit.depth_empty, List.length_reverse, List.length_finRange, zero_add]

theorem isOver_copySwapCircuitInv_HSTCNOT (m : ℕ) :
    (copySwapCircuitInv m).IsOver gateSetHSTCNOT := by
  have hcopy_over : ∀ t : Fin m, (copySwapCopyStage m t).IsOver gateSetHSTCNOT := by
    intro t g hg
    simp only [SpacetimeCircuit.toCircuit_eq, copySwapCopyStage, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_map] at hg
    rcases hg with ⟨x, _, rfl⟩
    exact cnot_mem_gateSetHSTCNOT
  have hcs_over : ∀ t : Fin m, (copySwapCSStage m t).IsOver gateSetHSTCNOT := fun t =>
    isOver_parallelFredkin_HSTCNOT _ _ _ _ _ _ _
  have haux : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      acc.IsOver gateSetHSTCNOT →
      (ts.foldl (fun a t => (a.append (copySwapCSStage m t)).append (copySwapCopyStage m t))
        acc).IsOver gateSetHSTCNOT := by
    intro ts; induction ts with
    | nil => intro acc hacc; exact hacc
    | cons t ts ih =>
      intro acc hacc
      exact ih _ (SpacetimeCircuit.isOver_append
        (SpacetimeCircuit.isOver_append hacc (hcs_over t)) (hcopy_over t))
  exact haux _ _ (fun g hg => by simp [SpacetimeCircuit.toCircuit_empty] at hg)

theorem spacetimeAlloc_copySwapCircuitInv_eq (m : ℕ) :
    (copySwapCircuitInv m).spacetimeAlloc = (copySwapCircuit m).spacetimeAlloc := by
  have hfwd : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      (ts.foldl (fun a t => (a.append (copySwapCopyStage m t)).append (copySwapCSStage m t))
        acc).spacetimeAlloc =
      acc.spacetimeAlloc +
        (ts.map fun t => (copySwapCopyStage m t).spacetimeAlloc +
          (copySwapCSStage m t).spacetimeAlloc).sum := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, SpacetimeCircuit.spacetimeAlloc_append, SpacetimeCircuit.spacetimeAlloc_append]
      ring
  have hrev : ∀ (ts : List (Fin m)) (acc : SpacetimeCircuit (copySwapQubits m)),
      (ts.foldl (fun a t => (a.append (copySwapCSStage m t)).append (copySwapCopyStage m t))
        acc).spacetimeAlloc =
      acc.spacetimeAlloc +
        (ts.map fun t => (copySwapCopyStage m t).spacetimeAlloc +
          (copySwapCSStage m t).spacetimeAlloc).sum := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, SpacetimeCircuit.spacetimeAlloc_append, SpacetimeCircuit.spacetimeAlloc_append]
      ring
  unfold copySwapCircuitInv copySwapCircuit
  rw [hrev, hfwd, List.map_reverse, List.sum_reverse]

theorem spacetimeAlloc_copySwapCircuitInv_le (m : ℕ) :
    (copySwapCircuitInv m).spacetimeAlloc ≤ 90 * 2 ^ m := by
  rw [spacetimeAlloc_copySwapCircuitInv_eq]
  exact spacetimeAlloc_copySwapCircuit_le m

theorem eval_copySwapCopyStage_selfInv (m : ℕ) (t : Fin m)
    (ψ : Qubits (copySwapQubits m)) :
    (copySwapCopyStage m t).eval ((copySwapCopyStage m t).eval ψ) = ψ := by
  have hself : ∀ (L : Layer (copySwapQubits m)),
      (∀ g ∈ L, ∀ φ, g.eval (g.eval φ) = φ) →
      L.Pairwise (fun g₁ g₂ => ∀ (a : Fin g₁.arity) (b : Fin g₂.arity),
        g₁.wires a ≠ g₂.wires b) →
      ∀ φ : Qubits (copySwapQubits m), Circuit.eval L (Circuit.eval L φ) = φ := by
    intro L; induction L with
    | nil => intro _ _ φ; simp
    | cons g L ih =>
      intro hsq hpw φ
      rcases List.pairwise_cons.mp hpw with ⟨hd, hpw'⟩
      have hcomm : Circuit.matrix L * g.matrix = g.matrix * Circuit.matrix L := by
        have haux : ∀ (M : Circuit (copySwapQubits m)),
            (∀ g' ∈ M, ∀ (a : Fin g.arity) (b : Fin g'.arity), g.wires a ≠ g'.wires b) →
            Circuit.matrix M * g.matrix = g.matrix * Circuit.matrix M := by
          intro M; induction M with
          | nil => intro _; simp
          | cons g' M ihM =>
            intro hM
            simp only [Circuit.matrix_cons]
            rw [mul_assoc, PlacedGate.matrix_comm_of_disjoint g' g
                (fun a b => (hM g' (List.mem_cons_self ..) b a).symm),
              ← mul_assoc, ihM (fun x hx => hM x (List.mem_cons_of_mem _ hx)), mul_assoc]
        exact haux L hd
      have hcomm_ev : ∀ φ', Circuit.eval L (g.eval φ') = g.eval (Circuit.eval L φ') := by
        intro φ'
        have hl : Circuit.eval L (g.eval φ') = Circuit.eval ([g] ++ L) φ' := by simp
        have hr : g.eval (Circuit.eval L φ') = Circuit.eval (L ++ [g]) φ' := by
          simp [Circuit.eval_append]
        rw [hl, hr]
        change (unitaryEquiv (Circuit.matrix ([g] ++ L))) φ' =
          (unitaryEquiv (Circuit.matrix (L ++ [g]))) φ'
        rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
          one_mul, hcomm]
      simp only [Circuit.eval_cons]
      rw [← hcomm_ev, ih (fun x hx => hsq x (List.mem_cons_of_mem _ hx)) hpw']
      exact hsq g (List.mem_cons_self ..) φ
  have hcnot_inv : ∀ (a b : Fin (copySwapQubits m)) (hab : a ≠ b)
      (φ : Qubits (copySwapQubits m)),
      (place2 Gate.cnot a b hab).eval ((place2 Gate.cnot a b hab).eval φ) = φ := by
    intro a b hab φ
    have h1 : (place2 Gate.cnot a b hab).eval ((place2 Gate.cnot a b hab).eval φ) =
        Circuit.eval [place2 Gate.cnot a b hab] (Circuit.eval [place2 Gate.cnot a b hab] φ) := by
      simp
    rw [h1]
    refine Circuit.eval_inv_of_ket _ _ (fun y => ?_) φ
    simp only [Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket]
    congr 1; funext w
    by_cases h : w = b
    · subst h; simp [Function.update_of_ne hab]
    · simp [Function.update_of_ne h]
  have hwf := (copySwapCopyStage m t).wellFormed _ (List.mem_singleton_self _)
  have hsq : ∀ g ∈ (copySwapCopyStage m t).toCircuit, ∀ φ, g.eval (g.eval φ) = φ := by
    intro g hg φ
    simp only [SpacetimeCircuit.toCircuit_eq, copySwapCopyStage, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_map] at hg
    rcases hg with ⟨x, _, rfl⟩
    exact hcnot_inv _ _ _ φ
  have hlen : 0 < (copySwapCopyStage m t).layers.length := by simp [copySwapCopyStage]
  have htoC : (copySwapCopyStage m t).toCircuit = (copySwapCopyStage m t).layers[0]'hlen := by
    simp [SpacetimeCircuit.toCircuit_eq, copySwapCopyStage]
  change Circuit.eval (copySwapCopyStage m t).toCircuit
    (Circuit.eval (copySwapCopyStage m t).toCircuit ψ) = ψ
  rw [htoC]
  exact hself _ (fun g hg => hsq g (by rw [htoC]; exact hg)) hwf.2 ψ

theorem eval_copySwapCSStage_selfInv (m : ℕ) (t : Fin m)
    (ψ : Qubits (copySwapQubits m)) :
    (copySwapCSStage m t).eval ((copySwapCSStage m t).eval ψ) = ψ :=
  parallelFredkin_selfInv _ _ _ _ _ _ _ ψ

theorem eval_copySwapCircuitInv_copySwapCircuit (m : ℕ) (ψ : Qubits (copySwapQubits m)) :
    (copySwapCircuitInv m).eval ((copySwapCircuit m).eval ψ) = ψ := by
  have hempty : ∀ ξ : Qubits (copySwapQubits m),
      (SpacetimeCircuit.empty (copySwapQubits m)).eval ξ = ξ := by
    intro ξ; simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  have hshift : ∀ (l : List (Fin m)) (init : SpacetimeCircuit (copySwapQubits m))
      (ξ : Qubits (copySwapQubits m)),
      (l.foldl (fun a s => (a.append (copySwapCSStage m s)).append (copySwapCopyStage m s))
        init).eval ξ =
      (l.foldl (fun a s => (a.append (copySwapCSStage m s)).append (copySwapCopyStage m s))
        (SpacetimeCircuit.empty (copySwapQubits m))).eval (init.eval ξ) := by
    intro l; induction l with
    | nil => intro init ξ; simp [hempty]
    | cons s l ihl =>
      intro init ξ
      simp only [List.foldl_cons]
      rw [ihl, ihl (((SpacetimeCircuit.empty (copySwapQubits m)).append
        (copySwapCSStage m s)).append (copySwapCopyStage m s))]
      rw [SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append,
        SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append, hempty]
  have haux : ∀ (ts : List (Fin m)) (φ : Qubits (copySwapQubits m)),
      (ts.reverse.foldl
        (fun a t => (a.append (copySwapCSStage m t)).append (copySwapCopyStage m t))
        (SpacetimeCircuit.empty (copySwapQubits m))).eval
        ((ts.foldl
          (fun a t => (a.append (copySwapCopyStage m t)).append (copySwapCSStage m t))
          (SpacetimeCircuit.empty (copySwapQubits m))).eval φ) = φ := by
    intro ts; induction ts using List.reverseRecOn with
    | nil => intro φ; simp [hempty]
    | append_singleton ts t ih =>
      intro φ
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, hshift]
      rw [SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append, hempty,
        SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append]
      rw [eval_copySwapCSStage_selfInv, eval_copySwapCopyStage_selfInv, ih]
  exact haux (List.finRange m) ψ

theorem eval_copySwapCircuit_copySwapCircuitInv (m : ℕ) (ψ : Qubits (copySwapQubits m)) :
    (copySwapCircuit m).eval ((copySwapCircuitInv m).eval ψ) = ψ :=
  (copySwapCircuitInv m).eval.injective (eval_copySwapCircuitInv_copySwapCircuit m _)

end Papers.arxiv_2303_02131

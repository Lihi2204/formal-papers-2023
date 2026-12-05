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

public import Papers.arxiv_2303_02131.Subroutines.Flag

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A.4 Subroutine: `SPF` (Algorithm 6, Fig. 10, Eq. 12)

Using a conflict-free `3 * m`-stage pipelined schedule of `SWAP`, `CS_j`, and `COPY` layers
followed by the exact `{H, S, T, CNOT}` inverse of the non-`SWAP` pass, `spfCircuit m` maps any
product state `|0^m⟩|0^c⟩ ⨂_{s,p} |ψ_{s,p}⟩` to
`∑_d (∏_{s < m} ψ_{s, p_s(d)}(d_s)) |d⟩|0^c⟩ ⨂_{s,p} (if p = p_s(d) then |0⟩ else |ψ_{s,p}⟩)`
over `{H, S, T, CNOT}` in exact depth `162 * m` and spacetime allocation `≤ 162 * m * 2 ^ (m + 1)`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Pipelined Stage Construction for `SPF` -/

/-- One pipelined stage `t < 3 * m` of `SPF` (`doSwap = true` for forward pass, `doSwap = false`
for the non-`SWAP` circuit whose reverse forms the uncomputation pass).
At stage `t`, every `q < m` executes at most one disjoint operation:
- `t = 3 * q` (if `doSwap`): `SWAP(D_{q, 0}, A_{q, 0})` (depth `3`),
- `t = 3 * q + 2 * j + 1` (`q + 1 + j < m`): `CS_j(D_q, A_{q + 1 + j})` (depth `27`),
- `t = 3 * q + 2 * r + 2` (`q + 2 + r < m`): `⊕_r(D_q)` (depth `1`). -/
noncomputable def spfOpForQ (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m) :
    SpacetimeCircuit (2 ^ (m + 1)) :=
  if h0 : t = 3 * q.val then
    if doSwap then
      SpacetimeCircuit.ofCircuit
        (circuitSwap (spfDWire m q ⟨0, Nat.two_pow_pos _⟩) (spfAWire m q ⟨0, Nat.two_pow_pos _⟩)
          (spfDWire_ne_spfAWire m q _ q _))
        (fun g hg => arity_pos_of_mem_gateSetHSTCNOT (circuitSwap_isOver_HSTCNOT _ _ _ g hg))
    else SpacetimeCircuit.empty (2 ^ (m + 1))
  else if hgt : 3 * q.val < t then
    if hodd : (t - 3 * q.val) % 2 = 1 then
      if hjs : q.val + 1 + (t - 3 * q.val - 1) / 2 < m then
        spfCSBlock m q ⟨q.val + 1 + (t - 3 * q.val - 1) / 2, hjs⟩ ((t - 3 * q.val - 1) / 2)
          (by dsimp only; omega) (by rw [spfCopyExp_eq]; omega)
      else SpacetimeCircuit.empty (2 ^ (m + 1))
    else
      if hrm : q.val + 2 + (t - 3 * q.val - 2) / 2 < m then
        (SpacetimeCircuit.ofSingleLayer
          (copyLayer (spfCopyExp m q) ⟨(t - 3 * q.val - 2) / 2, by rw [spfCopyExp_eq]; omega⟩)
          (copyLayer_wellFormed ..)).mapWires (spfDEmb m q)
      else SpacetimeCircuit.empty (2 ^ (m + 1))
  else SpacetimeCircuit.empty (2 ^ (m + 1))

/-- Wire set touched by `spfOpForQ m doSwap t q`. -/
def spfOpWires (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m) : Finset (Fin (2 ^ (m + 1))) :=
  if t = 3 * q.val then
    if doSwap then spfDSet m q ∪ spfASet m q else ∅
  else if 3 * q.val < t then
    if (t - 3 * q.val) % 2 = 1 then
      if hjs : q.val + 1 + (t - 3 * q.val - 1) / 2 < m then
        spfDSet m q ∪ spfASet m ⟨q.val + 1 + (t - 3 * q.val - 1) / 2, hjs⟩
      else ∅
    else
      if q.val + 2 + (t - 3 * q.val - 2) / 2 < m then spfDSet m q else ∅
  else ∅

theorem spfOpForQ_depth_le (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m) :
    (spfOpForQ m doSwap t q).depth ≤ fredkinDepth := by
  unfold spfOpForQ
  split_ifs
  · simp [SpacetimeCircuit.depth_ofCircuit, circuitSwap_length, fredkinDepth_eq]
  · simp [SpacetimeCircuit.depth_empty]
  · rw [depth_spfCSBlock]
  · simp [SpacetimeCircuit.depth_empty]
  · rw [SpacetimeCircuit.depth_mapWires, SpacetimeCircuit.depth_ofSingleLayer]
    simp [fredkinDepth_eq]
  · simp [SpacetimeCircuit.depth_empty]
  · simp [SpacetimeCircuit.depth_empty]

theorem spfOpForQ_isOver_HSTCNOT (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m) :
    (spfOpForQ m doSwap t q).IsOver gateSetHSTCNOT := by
  unfold spfOpForQ
  split_ifs
  · exact SpacetimeCircuit.isOver_ofCircuit _ _ (circuitSwap_isOver_HSTCNOT _ _ _)
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · exact isOver_spfCSBlock_HSTCNOT m _ _ _ _ _
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · exact SpacetimeCircuit.isOver_mapWires _
      (SpacetimeCircuit.isOver_ofSingleLayer _ _ (copyLayer_isOver_HSTCNOT _ _))
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h

theorem spfOpForQ_wires (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m) :
    ∀ g ∈ (spfOpForQ m doSwap t q).toCircuit, ∀ a : Fin g.arity,
      g.wires a ∈ spfOpWires m doSwap t q := by
  unfold spfOpForQ spfOpWires
  split_ifs
  · intro g hg a
    rw [SpacetimeCircuit.toCircuit_ofCircuit] at hg
    have hmem := circuitSwap_wires_mem _ _ _ g hg a
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> rw [h]
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · exact wires_spfCSBlock m _ _ _ _ _
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · intro g hg a
    rw [SpacetimeCircuit.toCircuit_mapWires] at hg
    rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
    exact Finset.mem_image.mpr ⟨g₀.wires a, Finset.mem_univ _, rfl⟩
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h
  · intro _ h; simp [SpacetimeCircuit.toCircuit_empty] at h

theorem spfOpForQ_selfInv (m : ℕ) (doSwap : Bool) (t : ℕ) (q : Fin m)
    (ψ : Qubits (2 ^ (m + 1))) :
    (spfOpForQ m doSwap t q).eval ((spfOpForQ m doSwap t q).eval ψ) = ψ := by
  unfold spfOpForQ
  split_ifs
  · refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ψ
    rw [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit, circuitSwap_implementsPerm,
      circuitSwap_implementsPerm, swapPerm_invol]
  · simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  · exact spfCSBlock_selfInv m _ _ _ _ _ ψ
  · simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  · refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ψ
    have hx : ket x = embedKet (spfDEmb m q) x (ket (x ∘ spfDEmb m q)) := by
      rw [embedKet_ket, embedState_self]
    conv_lhs => rw [hx]
    rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
      SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofSingleLayer,
      eval_copyLayer_selfInv, ← hx]
  · simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  · simp [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]

/-- Zero-conflict lemma for the pipelined `3 * m`-stage `SPF` schedule:
at every timestamp `t`, distinct `q₁ ≠ q₂` touch pairwise disjoint wire sets! -/
theorem spfOpWires_disjoint (m : ℕ) (doSwap : Bool) (t : ℕ) {q₁ q₂ : Fin m} (hne : q₁ ≠ q₂) :
    Disjoint (spfOpWires m doSwap t q₁) (spfOpWires m doSwap t q₂) := by
  have hne_val : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
  have hDD : Disjoint (spfDSet m q₁) (spfDSet m q₂) := spfDSet_disjoint m hne
  have hDA : ∀ a b : Fin m, Disjoint (spfDSet m a) (spfASet m b) := spfDSet_disjoint_spfASet m
  have hDU : ∀ s₂ : Fin m, Disjoint (spfDSet m q₁) (spfDSet m q₂ ∪ spfASet m s₂) :=
    fun s₂ => Finset.disjoint_union_right.mpr ⟨hDD, hDA q₁ s₂⟩
  have hUD : ∀ s₁ : Fin m, Disjoint (spfDSet m q₁ ∪ spfASet m s₁) (spfDSet m q₂) :=
    fun s₁ => Finset.disjoint_union_left.mpr ⟨hDD, (hDA q₂ s₁).symm⟩
  have hUU : ∀ s₁ s₂ : Fin m, s₁ ≠ s₂ →
      Disjoint (spfDSet m q₁ ∪ spfASet m s₁) (spfDSet m q₂ ∪ spfASet m s₂) :=
    fun s₁ s₂ hs => Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hDD, hDA q₁ s₂⟩,
       Finset.disjoint_union_right.mpr ⟨(hDA q₂ s₁).symm, spfASet_disjoint m hs⟩⟩
  have hchar : ∀ q : Fin m,
      spfOpWires m doSwap t q = ∅ ∨
      spfOpWires m doSwap t q = spfDSet m q ∨
      ∃ s : Fin m, spfOpWires m doSwap t q = spfDSet m q ∪ spfASet m s ∧
        ((3 * q.val < t ∧ 2 * s.val = t + 1 - q.val) ∨ (t = 3 * q.val ∧ s = q)) := by
    intro q; unfold spfOpWires
    by_cases h0 : t = 3 * q.val
    · rw [ite_eq_left h0]
      cases doSwap
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨q, rfl, Or.inr ⟨h0, rfl⟩⟩)
    · rw [ite_eq_right h0]
      by_cases hgt : 3 * q.val < t
      · rw [ite_eq_left hgt]
        by_cases hodd : (t - 3 * q.val) % 2 = 1
        · rw [ite_eq_left hodd]
          by_cases hjs : q.val + 1 + (t - 3 * q.val - 1) / 2 < m
          · rw [dite_eq_left hjs]
            exact Or.inr (Or.inr ⟨⟨q.val + 1 + (t - 3 * q.val - 1) / 2, hjs⟩,
              rfl, Or.inl ⟨hgt, by dsimp only; omega⟩⟩)
          · rw [dite_eq_right hjs]; exact Or.inl rfl
        · rw [ite_eq_right hodd]
          by_cases hrm : q.val + 2 + (t - 3 * q.val - 2) / 2 < m
          · rw [ite_eq_left hrm]; exact Or.inr (Or.inl rfl)
          · rw [ite_eq_right hrm]; exact Or.inl rfl
      · rw [ite_eq_right hgt]; exact Or.inl rfl
  rcases hchar q₁ with h1 | h1 | ⟨s₁, h1, hs1⟩
  · rw [h1]; exact Finset.disjoint_empty_left _
  · rcases hchar q₂ with h2 | h2 | ⟨s₂, h2, _⟩
    · rw [h2]; exact Finset.disjoint_empty_right _
    · rw [h1, h2]; exact hDD
    · rw [h1, h2]; exact hDU s₂
  · rcases hchar q₂ with h2 | h2 | ⟨s₂, h2, hs2⟩
    · rw [h2]; exact Finset.disjoint_empty_right _
    · rw [h1, h2]; exact hUD s₁
    · rw [h1, h2]
      refine hUU s₁ s₂ (fun hEq => ?_)
      have hv : s₁.val = s₂.val := congrArg Fin.val hEq
      rcases hs1 with ⟨_, h1'⟩ | ⟨h1', rfl⟩ <;> rcases hs2 with ⟨_, h2'⟩ | ⟨h2', rfl⟩ <;> omega

/-- Stage `t` of `SPF` (`doSwap = true` for forward pass, `false` for non-`SWAP` pass):
constant depth `fredkinDepth = 27`, self-inverse! -/
noncomputable def spfStage (m : ℕ) (doSwap : Bool) (t : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelSpacetime fredkinDepth
    (spfOpForQ m doSwap t) (spfOpWires m doSwap t)
    (spfOpForQ_wires m doSwap t)
    (fun _ _ hne => spfOpWires_disjoint m doSwap t hne)

theorem eval_spfStage_selfInv (m : ℕ) (doSwap : Bool) (t : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (spfStage m doSwap t).eval ((spfStage m doSwap t).eval ψ) = ψ :=
  eval_parallelSpacetime_inv fredkinDepth fredkinDepth _ _ _ _ _ _
    (fun q => spfOpForQ_depth_le m doSwap t q)
    (fun q => spfOpForQ_depth_le m doSwap t q)
    (fun q φ => spfOpForQ_selfInv m doSwap t q φ) ψ

/-- Sequential composition of `spfStage m doSwap 0, ..., spfStage m doSwap (k - 1)`. -/
noncomputable def spfLoop (m : ℕ) (doSwap : Bool) : ℕ → SpacetimeCircuit (2 ^ (m + 1))
  | 0 => SpacetimeCircuit.empty (2 ^ (m + 1))
  | k + 1 => (spfLoop m doSwap k).append (spfStage m doSwap k)

/-- Exact `{H, S, T, CNOT}` inverse of `spfLoop m doSwap k`
(reverses the `k` self-inverse stages). -/
noncomputable def spfLoopInv (m : ℕ) (doSwap : Bool) : ℕ → SpacetimeCircuit (2 ^ (m + 1))
  | 0 => SpacetimeCircuit.empty (2 ^ (m + 1))
  | k + 1 => (spfStage m doSwap k).append (spfLoopInv m doSwap k)

/-- **`SPF` (Appendix A.4, Algorithm 6, Fig. 10, Eq. 12)**:
`spfLoop m true (3 * m)` followed by `spfLoopInv m false (3 * m)`!
Exact depth `162 * m`, 100% over `{H, S, T, CNOT}`, SA `≤ 162 * m * 2 ^ (m + 1)`. -/
noncomputable def spfCircuit (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  (spfLoop m true (3 * m)).append (spfLoopInv m false (3 * m))

/-- Exact `{H, S, T, CNOT}` inverse `SPF⁻¹` (`spfLoop m false (3 * m)` followed by
`spfLoopInv m true (3 * m)`). -/
noncomputable def spfCircuitInv (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  (spfLoop m false (3 * m)).append (spfLoopInv m true (3 * m))

theorem depth_spfLoop (m : ℕ) (doSwap : Bool) (k : ℕ) :
    (spfLoop m doSwap k).depth = fredkinDepth * k := by
  induction k with
  | zero => simp [spfLoop, SpacetimeCircuit.depth_empty]
  | succ k ih =>
    simp only [spfLoop, SpacetimeCircuit.depth_append, ih, spfStage, depth_parallelSpacetime]
    ring

theorem depth_spfLoopInv (m : ℕ) (doSwap : Bool) (k : ℕ) :
    (spfLoopInv m doSwap k).depth = fredkinDepth * k := by
  induction k with
  | zero => simp [spfLoopInv, SpacetimeCircuit.depth_empty]
  | succ k ih =>
    simp only [spfLoopInv, SpacetimeCircuit.depth_append, ih, spfStage, depth_parallelSpacetime]
    ring

theorem depth_spfCircuit (m : ℕ) : (spfCircuit m).depth = 162 * m := by
  simp only [spfCircuit, SpacetimeCircuit.depth_append, depth_spfLoop, depth_spfLoopInv,
    fredkinDepth_eq]
  ring

theorem depth_spfCircuitInv (m : ℕ) : (spfCircuitInv m).depth = 162 * m := by
  simp only [spfCircuitInv, SpacetimeCircuit.depth_append, depth_spfLoop, depth_spfLoopInv,
    fredkinDepth_eq]
  ring

theorem isOver_spfLoop_HSTCNOT (m : ℕ) (doSwap : Bool) (k : ℕ) :
    (spfLoop m doSwap k).IsOver gateSetHSTCNOT := by
  induction k with
  | zero => intro _ h; simp [spfLoop, SpacetimeCircuit.toCircuit_empty] at h
  | succ k ih =>
    exact SpacetimeCircuit.isOver_append ih
      (isOver_parallelSpacetime _ _ _ _ _ fun q => spfOpForQ_isOver_HSTCNOT m doSwap k q)

theorem isOver_spfLoopInv_HSTCNOT (m : ℕ) (doSwap : Bool) (k : ℕ) :
    (spfLoopInv m doSwap k).IsOver gateSetHSTCNOT := by
  induction k with
  | zero => intro _ h; simp [spfLoopInv, SpacetimeCircuit.toCircuit_empty] at h
  | succ k ih =>
    exact SpacetimeCircuit.isOver_append
      (isOver_parallelSpacetime _ _ _ _ _ fun q => spfOpForQ_isOver_HSTCNOT m doSwap k q) ih

theorem isOver_spfCircuit_HSTCNOT (m : ℕ) : (spfCircuit m).IsOver gateSetHSTCNOT :=
  SpacetimeCircuit.isOver_append (isOver_spfLoop_HSTCNOT m true (3 * m))
    (isOver_spfLoopInv_HSTCNOT m false (3 * m))

theorem isOver_spfCircuitInv_HSTCNOT (m : ℕ) : (spfCircuitInv m).IsOver gateSetHSTCNOT :=
  SpacetimeCircuit.isOver_append (isOver_spfLoop_HSTCNOT m false (3 * m))
    (isOver_spfLoopInv_HSTCNOT m true (3 * m))

theorem spacetimeAlloc_spfCircuit_le (m : ℕ) :
    (spfCircuit m).spacetimeAlloc ≤ 162 * m * 2 ^ (m + 1) := by
  have h := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits (spfCircuit m)
  rw [depth_spfCircuit] at h
  exact h

theorem spacetimeAlloc_spfCircuitInv_le (m : ℕ) :
    (spfCircuitInv m).spacetimeAlloc ≤ 162 * m * 2 ^ (m + 1) := by
  have h := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits (spfCircuitInv m)
  rw [depth_spfCircuitInv] at h
  exact h

theorem eval_spfLoopInv_spfLoop (m : ℕ) (doSwap : Bool) (k : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (spfLoopInv m doSwap k).eval ((spfLoop m doSwap k).eval ψ) = ψ := by
  induction k generalizing ψ with
  | zero => simp [spfLoop, spfLoopInv, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  | succ k ih =>
    rw [spfLoop, spfLoopInv, SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append,
      eval_spfStage_selfInv, ih]

theorem eval_spfLoop_spfLoopInv (m : ℕ) (doSwap : Bool) (k : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (spfLoop m doSwap k).eval ((spfLoopInv m doSwap k).eval ψ) = ψ :=
  (spfLoopInv m doSwap k).eval.injective (eval_spfLoopInv_spfLoop m doSwap k _)

theorem eval_spfCircuitInv_spfCircuit (m : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (spfCircuitInv m).eval ((spfCircuit m).eval ψ) = ψ := by
  simp only [spfCircuit, spfCircuitInv, SpacetimeCircuit.eval_append]
  rw [eval_spfLoop_spfLoopInv, eval_spfLoopInv_spfLoop]

/-! ### Exact Classical & Product-State Semantics of `SPF` (Eq. 12) -/

/-- Exact intermediate `D`-register state after `t` stages of `spfLoop m doSwap`. -/
def spfMidD (m : ℕ) (doSwap : Bool) (d : Fin m → Bool) (t : ℕ)
    (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)) : Bool :=
  if t ≤ 3 * q.val then
    if doSwap then false else if k.val = 0 then d q else false
  else if k.val < 2 ^ ((t - 3 * q.val - 1) / 2) then d q
  else false

/-- Exact intermediate `A`-register state after `t` stages of `spfLoop m doSwap`. -/
def spfMidA (m : ℕ) (doSwap : Bool) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) (t : ℕ)
    (s : Fin m) (p : Fin (2 ^ s.val)) : Bool :=
  let d := treePath m a
  let r := min s.val (t - (2 * s.val - 1))
  let a0 : Fin (2 ^ s.val) → Bool :=
    if doSwap then a s
    else Function.update (a s) (prefixValFin m d s.val (le_of_lt s.isLt)) false
  if doSwap ∧ 3 * s.val < t ∧ p.val = 0 then false
  else a0 (spfIndexMap m d s.val (le_of_lt s.isLt) r (Nat.min_le_left _ _) p)

theorem eval_spfLoop_ket (m : ℕ) (doSwap : Bool)
    (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) (t : ℕ) :
    (spfLoop m doSwap t).eval
      (ket (mkSpfState m (spfMidD m doSwap (treePath m a) 0) (spfMidA m doSwap a 0))) =
      ket (mkSpfState m (spfMidD m doSwap (treePath m a) t) (spfMidA m doSwap a t)) := by
  let d := treePath m a
  induction t with
  | zero =>
    simp [spfLoop, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  | succ t ih =>
    rw [spfLoop, SpacetimeCircuit.eval_append, ih]
    have hmat := matrix_parallelSpacetime fredkinDepth
      (spfOpForQ m doSwap t) (spfOpWires m doSwap t)
      (spfOpForQ_wires m doSwap t)
      (fun _ _ hne => spfOpWires_disjoint m doSwap t hne)
      (fun q => spfOpForQ_depth_le m doSwap t q)
    change (unitaryEquiv (parallelSpacetime fredkinDepth _ _ _ _).matrix) _ = _
    rw [hmat]
    change Circuit.eval ((List.finRange m).flatMap fun q : Fin m =>
      (spfOpForQ m doSwap t q).toCircuit) _ = _
    let xT := mkSpfState m (spfMidD m doSwap d t) (spfMidA m doSwap a t)
    let xT1 := mkSpfState m (spfMidD m doSwap d (t + 1)) (spfMidA m doSwap a (t + 1))
    -- Step A: single `q : Fin m` action on any state `y` agreeing with `xT` on `spfOpWires q`
    have hsingle : ∀ (q : Fin m) (y : Fin (2 ^ (m + 1)) → Bool),
        (∀ w ∈ spfOpWires m doSwap t q, y w = xT w) →
        Circuit.eval (spfOpForQ m doSwap t q).toCircuit (ket y) =
        ket (fun w => if w ∈ spfOpWires m doSwap t q then xT1 w else y w) := by
      intro q y hy
      unfold spfOpForQ spfOpWires at hy ⊢
      split_ifs at hy ⊢ with h0 hsw hgt hodd hjs hrm
      · -- Branch 1: `t = 3 * q` and `doSwap = true`: `SWAP(D_{q, 0}, A_{q, 0})`
        subst hsw
        rw [SpacetimeCircuit.toCircuit_ofCircuit, circuitSwap_implementsPerm]
        congr 1; funext w
        have hD0_mem : spfDWire m q ⟨0, Nat.two_pow_pos _⟩ ∈ spfDSet m q ∪ spfASet m q :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hA0_mem : spfAWire m q ⟨0, Nat.two_pow_pos _⟩ ∈ spfDSet m q ∪ spfASet m q :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        by_cases hmem : w ∈ spfDSet m q ∪ spfASet m q
        · rw [ite_eq_left hmem]
          rcases Finset.mem_union.mp hmem with hD | hA
          · rcases Finset.mem_image.mp hD with ⟨k, _, rfl⟩
            have hneA : spfDWire m q k ≠ spfAWire m q ⟨0, Nat.two_pow_pos _⟩ :=
              spfDWire_ne_spfAWire m q k q _
            rw [swapPerm_apply]
            by_cases hk0 : k.val = 0
            · have hk_eq : k = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hk0
              rw [hk_eq, ite_eq_left rfl, hy _ hA0_mem]
              simp only [xT, xT1, mkSpfState_A, mkSpfState_D, spfMidA, spfMidD, h0]
              have hnot_lt : ¬(3 * q.val < 3 * q.val) := lt_irrefl _
              have hle_t1 : ¬(3 * q.val + 1 ≤ 3 * q.val) := by omega
              have hmin : min q.val (3 * q.val - (2 * q.val - 1)) = q.val :=
                Nat.min_eq_left (by omega)
              have h1 : ∀ (u v : ℕ) (hu : u ≤ q.val) (hv : v ≤ q.val), u = v →
                  spfIndexMap m d q.val (le_of_lt q.isLt) u hu ⟨0, Nat.two_pow_pos _⟩ =
                  spfIndexMap m d q.val (le_of_lt q.isLt) v hv ⟨0, Nat.two_pow_pos _⟩ := by
                rintro u _ _ _ rfl; rfl
              simp only [hnot_lt, hle_t1, false_and, and_false, ↓reduceIte, Nat.add_sub_cancel_left,
                Nat.sub_self, Nat.zero_div, pow_zero, Nat.zero_lt_one]
              rw [h1 _ q.val _ le_rfl hmin, spfIndexMap_zero_apply]
              exact (treePath_apply m a q).symm
            · have hne0 : spfDWire m q k ≠ spfDWire m q ⟨0, Nat.two_pow_pos _⟩ := fun h =>
                hk0 (spfDWire_inj m h).2
              rw [ite_eq_right hne0, ite_eq_right hneA, hy _ hmem]
              simp only [xT, xT1, mkSpfState_D, spfMidD, h0]
              have hle1 : ¬(3 * q.val + 1 ≤ 3 * q.val) := by omega
              simp [hle1, show ¬(k.val < 1) by omega]
          · rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
            have hneD : spfAWire m q p ≠ spfDWire m q ⟨0, Nat.two_pow_pos _⟩ :=
              (spfDWire_ne_spfAWire m q _ q p).symm
            rw [swapPerm_apply]
            by_cases hp0 : p.val = 0
            · have hp_eq : p = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hp0
              rw [ite_eq_right hneD, hp_eq, ite_eq_left rfl, hy _ hD0_mem]
              simp [xT, xT1, mkSpfState_D, mkSpfState_A, spfMidD, spfMidA, h0]
            · have hne0 : spfAWire m q p ≠ spfAWire m q ⟨0, Nat.two_pow_pos _⟩ := fun h =>
                hp0 (spfAWire_inj m h).2
              rw [ite_eq_right hneD, ite_eq_right hne0, hy _ hmem]
              simp only [xT, xT1, mkSpfState_A, spfMidA, h0, hp0, and_false, ↓reduceIte]
              have hm1 : min q.val (3 * q.val - (2 * q.val - 1)) = q.val :=
                Nat.min_eq_left (by omega)
              have hm2 : min q.val (3 * q.val + 1 - (2 * q.val - 1)) = q.val :=
                Nat.min_eq_left (by omega)
              have h1 : ∀ (u v : ℕ) (hu : u ≤ q.val) (hv : v ≤ q.val), u = v →
                  spfIndexMap m d q.val (le_of_lt q.isLt) u hu p =
                  spfIndexMap m d q.val (le_of_lt q.isLt) v hv p := by
                rintro u _ _ _ rfl; rfl
              rw [h1 _ _ _ _ (hm1.trans hm2.symm)]
        · rw [ite_eq_right hmem]
          have hne1 : w ≠ spfDWire m q ⟨0, Nat.two_pow_pos _⟩ := fun h => hmem (h ▸ hD0_mem)
          have hne2 : w ≠ spfAWire m q ⟨0, Nat.two_pow_pos _⟩ := fun h => hmem (h ▸ hA0_mem)
          rw [swapPerm_apply, ite_eq_right hne1, ite_eq_right hne2]
      · simp [SpacetimeCircuit.toCircuit_empty]
      · -- Branch 3: `t = 3 * q + 2 * j + 1`, `s = q + 1 + j < m`: `CS_j(D_q, A_s)`
        let j := (t - 3 * q.val - 1) / 2
        let s : Fin m := ⟨q.val + 1 + j, hjs⟩
        have ht_eq : t = 3 * q.val + 2 * j + 1 := by omega
        have hctrl : ∀ k : Fin (2 ^ j),
            y (spfDWire m q ⟨k.val, lt_of_lt_of_le k.isLt
              (Nat.pow_le_pow_right (by norm_num) (by rw [spfCopyExp_eq]; omega))⟩) = d q := by
          intro k
          have hk_lt : k.val < 2 ^ spfCopyExp m q :=
            lt_of_lt_of_le k.isLt
              (Nat.pow_le_pow_right (by norm_num) (by rw [spfCopyExp_eq]; omega))
          have hmem_k : spfDWire m q ⟨k.val, hk_lt⟩ ∈ spfDSet m q ∪ spfASet m s :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k.val, hk_lt⟩, Finset.mem_univ _, rfl⟩)
          rw [hy _ hmem_k]
          simp only [xT, mkSpfState_D, spfMidD]
          have hnot_le : ¬(t ≤ 3 * q.val) := by omega
          have hdiv : (t - 3 * q.val - 1) / 2 = j := rfl
          rw [ite_eq_right hnot_le, hdiv, ite_eq_left k.isLt]
        change (spfCSBlock m q s j (by dsimp [s]; omega) (by rw [spfCopyExp_eq]; omega)).eval
          (ket y) = _
        rw [eval_spfCSBlock_ket m q s j _ _ (d q) y hctrl]
        congr 1; funext w
        by_cases hmem : w ∈ spfDSet m q ∪ spfASet m s
        · rw [ite_eq_left hmem]
          rcases Finset.mem_union.mp hmem with hD | hA
          · rcases Finset.mem_image.mp hD with ⟨k, _, rfl⟩
            have hnotA : ¬∃ p, spfDWire m q k = spfAWire m s p := by
              rintro ⟨p, h⟩; exact spfDWire_ne_spfAWire m q k s p h
            rw [dite_eq_right hnotA, hy _ hmem]
            simp only [xT, xT1, mkSpfState_D, spfMidD]
            have h1 : ¬(t ≤ 3 * q.val) := by omega
            have h2 : ¬(t + 1 ≤ 3 * q.val) := by omega
            have hdiv : (t + 1 - 3 * q.val - 1) / 2 = (t - 3 * q.val - 1) / 2 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, hdiv]
          · rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
            have hex : ∃ p', spfAWire m s p = spfAWire m s p' := ⟨p, rfl⟩
            have hch : hex.choose = p := Fin.ext (spfAWire_inj m hex.choose_spec).2.symm
            rw [dite_eq_left hex, hch]
            have hmem_sw : spfAWire m s (csIndexSwap s.val j (by dsimp [s]; omega) (d q) p) ∈
                spfDSet m q ∪ spfASet m s :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            rw [hy _ hmem_sw]
            simp only [xT, xT1, mkSpfState_A, spfMidA]
            have hlt_3s : ¬(3 * s.val < t) := by dsimp [s]; omega
            have hlt_3s1 : ¬(3 * s.val < t + 1) := by dsimp [s]; omega
            simp only [hlt_3s, hlt_3s1, false_and, and_false, ↓reduceIte]
            have hm0 : min s.val (t - (2 * s.val - 1)) = q.val := by
              rw [Nat.min_eq_right (by dsimp [s]; omega)]; dsimp [s]; omega
            have hm1 : min s.val (t + 1 - (2 * s.val - 1)) = q.val + 1 := by
              rw [Nat.min_eq_right (by dsimp [s]; omega)]; dsimp [s]; omega
            have hj_eq : s.val - 1 - q.val = j := by dsimp [s]; omega
            have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val) (x : Fin (2 ^ s.val)), u = v →
                spfIndexMap m d s.val (le_of_lt s.isLt) u hu x =
                spfIndexMap m d s.val (le_of_lt s.isLt) v hv x := by
              rintro u _ _ _ _ rfl; rfl
            rw [h1 _ q.val _ (by dsimp [s]; omega) _ hm0,
              h1 _ (q.val + 1) _ (by dsimp [s]; omega) _ hm1]
            simp only [spfIndexMap_succ, Function.comp_apply]
            simp only [csIndexSwap_eq, hj_eq]
        · rw [ite_eq_right hmem]
          have hnotA : ¬∃ p, w = spfAWire m s p := by
            rintro ⟨p, rfl⟩
            exact hmem (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
          rw [dite_eq_right hnotA]
      · simp [SpacetimeCircuit.toCircuit_empty]
      · -- Branch 5: `t = 3 * q + 2 * r + 2`, `q + 2 + r < m`: `⊕_r(D_q)` via `eval_mapWires_ket`!
        let r := (t - 3 * q.val - 2) / 2
        have ht_eq : t = 3 * q.val + 2 * r + 2 := by omega
        have hr_lt : r < spfCopyExp m q := by rw [spfCopyExp_eq]; omega
        change ((SpacetimeCircuit.ofSingleLayer (copyLayer (spfCopyExp m q) ⟨r, hr_lt⟩)
          (copyLayer_wellFormed ..)).mapWires (spfDEmb m q)).eval (ket y) = _
        rw [SpacetimeCircuit.eval_mapWires_ket (spfDEmb m q) _ y _
          (by rw [SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofSingleLayer]
              exact eval_copyLayer_ket (spfCopyExp m q) ⟨r, hr_lt⟩ (y ∘ spfDEmb m q))]
        congr 1; funext w
        have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
        by_cases hmem : w ∈ spfDSet m q
        · rw [ite_eq_left hmem]
          rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
          change embedState (spfDEmb m q) y _ (spfDEmb m q k) = _
          rw [embedState_apply_emb]
          dsimp only
          have hnot_le : ¬(t ≤ 3 * q.val) := by omega
          have hnot_le1 : ¬(t + 1 ≤ 3 * q.val) := by omega
          have hdiv0 : (t - 3 * q.val - 1) / 2 = r := by omega
          have hdiv1 : (t + 1 - 3 * q.val - 1) / 2 = r + 1 := by omega
          have hy_k : y (spfDWire m q k) = xT (spfDWire m q k) := hy _ hmem
          by_cases hk1 : k.val < 2 ^ r
          · have hnotb : ¬(2 ^ r ≤ k.val ∧ k.val < 2 ^ (r + 1)) := by omega
            rw [dite_eq_right hnotb]
            change y (spfDWire m q k) = _
            rw [hy_k]
            simp only [xT, xT1, mkSpfState_D, spfMidD, hnot_le, hnot_le1, ↓reduceIte, hdiv0, hdiv1,
              hk1, show k.val < 2 ^ (r + 1) by omega]
          · by_cases hk2 : k.val < 2 ^ (r + 1)
            · have hb : 2 ^ r ≤ k.val ∧ k.val < 2 ^ (r + 1) := ⟨by omega, hk2⟩
              rw [dite_eq_left hb]
              change xor (y (spfDWire m q k)) (y (spfDWire m q ⟨k.val - 2 ^ r, _⟩)) = _
              rw [hy_k, hy _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)]
              simp only [xT, xT1, mkSpfState_D, spfMidD, hnot_le, hnot_le1, ↓reduceIte,
                hdiv0, hdiv1, hk1, hk2, show k.val - 2 ^ r < 2 ^ r by omega, Bool.false_xor]
            · have hnotb : ¬(2 ^ r ≤ k.val ∧ k.val < 2 ^ (r + 1)) := by omega
              rw [dite_eq_right hnotb]
              change y (spfDWire m q k) = _
              rw [hy_k]
              simp only [xT, xT1, mkSpfState_D, spfMidD, hnot_le, hnot_le1, ↓reduceIte,
                hdiv0, hdiv1, hk1, hk2]
        · rw [ite_eq_right hmem]
          have hnot : ¬∃ k : Fin (2 ^ spfCopyExp m q), spfDEmb m q k = w := by
            rintro ⟨k, rfl⟩
            exact hmem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
          exact embedState_apply_not_mem (spfDEmb m q) y _ w hnot
      · simp [SpacetimeCircuit.toCircuit_empty]
      · simp [SpacetimeCircuit.toCircuit_empty]
    -- Step B: induct over `qs : List (Fin m)` with `Nodup` using `hsingle` and disjointness!
    have hrun : ∀ (qs : List (Fin m)), qs.Nodup →
        ∀ (y : Fin (2 ^ (m + 1)) → Bool),
        (∀ q ∈ qs, ∀ w ∈ spfOpWires m doSwap t q, y w = xT w) →
        Circuit.eval (qs.flatMap fun q => (spfOpForQ m doSwap t q).toCircuit) (ket y) =
        ket (fun w => if ∃ q ∈ qs, w ∈ spfOpWires m doSwap t q then xT1 w else y w) := by
      intro qs hnd; induction qs with
      | nil => intro y _; simp
      | cons q qs ihq =>
        intro y hy
        rcases List.nodup_cons.mp hnd with ⟨hq_not, hnd'⟩
        rw [List.flatMap_cons, Circuit.eval_append,
          hsingle q y (hy q (List.mem_cons_self ..)),
          ihq hnd' _ (fun q' hq' w hw => by
            have hne : q ≠ q' := fun h => hq_not (h ▸ hq')
            have hnot : w ∉ spfOpWires m doSwap t q :=
              Finset.disjoint_right.mp (spfOpWires_disjoint m doSwap t hne) hw
            rw [ite_eq_right hnot, hy q' (List.mem_cons_of_mem _ hq') w hw])]
        congr 1; funext w
        by_cases hqs : ∃ q' ∈ qs, w ∈ spfOpWires m doSwap t q'
        · rcases hqs with ⟨q', hq', hw⟩
          rw [ite_eq_left ⟨q', hq', hw⟩, ite_eq_left ⟨q', List.mem_cons_of_mem _ hq', hw⟩]
        · rw [ite_eq_right hqs]
          by_cases hwq : w ∈ spfOpWires m doSwap t q
          · rw [ite_eq_left hwq, ite_eq_left ⟨q, List.mem_cons_self .., hwq⟩]
          · have hnot : ¬∃ q' ∈ q :: qs, w ∈ spfOpWires m doSwap t q' := by
              rintro ⟨q', hq', hw⟩
              rcases List.mem_cons.mp hq' with rfl | hq''
              · exact hwq hw
              · exact hqs ⟨q', hq'', hw⟩
            rw [ite_eq_right hwq, ite_eq_right hnot]
    rw [hrun (List.finRange m) (List.nodup_finRange m) xT (fun _ _ _ _ => rfl)]
    -- Step C: show every wire `w` NOT in `⋃_q spfOpWires m doSwap t q` satisfies `xT w = xT1 w`!
    congr 1; funext w
    by_cases hmem : ∃ q ∈ List.finRange m, w ∈ spfOpWires m doSwap t q
    · rw [ite_eq_left hmem]
    · rw [ite_eq_right hmem]
      by_cases hd : ∃ q k, w = spfDWire m q k
      · rcases hd with ⟨q, k, rfl⟩
        have hnot_q : spfDWire m q k ∉ spfOpWires m doSwap t q :=
          fun h => hmem ⟨q, List.mem_finRange q, h⟩
        simp only [xT, mkSpfState_D, spfMidD]
        by_cases h0 : t = 3 * q.val
        · subst h0
          cases hsw : doSwap
          · simp; rfl
          · exfalso; apply hnot_q
            simp [spfOpWires, hsw, spfDSet_eq]
        · by_cases hlt : t < 3 * q.val
          · have h1 : t ≤ 3 * q.val := by omega
            have h2 : t + 1 ≤ 3 * q.val := by omega
            simp [h1, h2]; rfl
          · have h1 : ¬(t ≤ 3 * q.val) := by omega
            have h2 : ¬(t + 1 ≤ 3 * q.val) := by omega
            rw [ite_eq_right h1, ite_eq_right h2]
            by_cases hodd : (t - 3 * q.val) % 2 = 1
            · have hdiv : (t + 1 - 3 * q.val - 1) / 2 = (t - 3 * q.val - 1) / 2 := by omega
              rw [hdiv]
            · have hge : m ≤ q.val + 2 + (t - 3 * q.val - 2) / 2 := by
                by_contra hltm; push Not at hltm
                apply hnot_q
                simp only [spfOpWires, h0, show 3 * q.val < t by omega, hodd, hltm, ↓reduceIte]
                exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
              have hk_lt : k.val < 2 ^ spfCopyExp m q := k.isLt
              have hle1 : spfCopyExp m q ≤ (t - 3 * q.val - 1) / 2 := by rw [spfCopyExp_eq]; omega
              have hle2 : spfCopyExp m q ≤ (t + 1 - 3 * q.val - 1) / 2 := by
                rw [spfCopyExp_eq]; omega
              have hk1 : k.val < 2 ^ ((t - 3 * q.val - 1) / 2) :=
                lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by norm_num) hle1)
              have hk2 : k.val < 2 ^ ((t + 1 - 3 * q.val - 1) / 2) :=
                lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by norm_num) hle2)
              rw [ite_eq_left hk1, ite_eq_left hk2]
      · by_cases ha : ∃ s p, w = spfAWire m s p
        · rcases ha with ⟨s, p, rfl⟩
          simp only [xT, mkSpfState_A, spfMidA]
          by_cases h0 : t = 3 * s.val
          · subst h0
            cases hsw : doSwap
            · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
              have hm1 : min s.val (3 * s.val - (2 * s.val - 1)) = s.val :=
                Nat.min_eq_left (by omega)
              have hm2 : min s.val (3 * s.val + 1 - (2 * s.val - 1)) = s.val :=
                Nat.min_eq_left (by omega)
              have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val), u = v →
                  spfIndexMap m d s.val (le_of_lt s.isLt) u hu p =
                  spfIndexMap m d s.val (le_of_lt s.isLt) v hv p := by
                rintro u _ _ _ rfl; rfl
              rw [h1 _ _ _ _ (hm1.trans hm2.symm)]
            · exfalso
              apply hmem ⟨s, List.mem_finRange s, ?_⟩
              simp [spfOpWires, hsw, spfASet_eq]
          · have hiff3 : (3 * s.val < t) ↔ (3 * s.val < t + 1) := by omega
            have hmin_eq : min s.val (t - (2 * s.val - 1)) =
                min s.val (t + 1 - (2 * s.val - 1)) := by
              by_cases hlt1 : t + 1 < 2 * s.val
              · have : t - (2 * s.val - 1) = 0 := by omega
                have : t + 1 - (2 * s.val - 1) = 0 := by omega
                omega
              · by_cases hge1 : 3 * s.val - 1 ≤ t
                · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
                · exfalso
                  let q : Fin m := ⟨t + 1 - 2 * s.val, by omega⟩
                  apply hmem ⟨q, List.mem_finRange q, ?_⟩
                  have hne0 : t ≠ 3 * q.val := by dsimp [q]; omega
                  have hgtq : 3 * q.val < t := by dsimp [q]; omega
                  have hoddq : (t - 3 * q.val) % 2 = 1 := by dsimp [q]; omega
                  have hjsq : q.val + 1 + (t - 3 * q.val - 1) / 2 < m := by dsimp [q]; omega
                  have hs_eq : (⟨q.val + 1 + (t - 3 * q.val - 1) / 2, hjsq⟩ : Fin m) = s :=
                    Fin.ext (by dsimp [q]; omega)
                  simp only [spfOpWires, hne0, hgtq, hoddq, hjsq, ↓reduceDIte, hs_eq]
                  exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
            have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val), u = v →
                spfIndexMap m d s.val (le_of_lt s.isLt) u hu p =
                spfIndexMap m d s.val (le_of_lt s.isLt) v hv p := by
              rintro u _ _ _ rfl; rfl
            simp only [hiff3]
            rw [h1 _ _ _ _ hmin_eq]
        · dsimp only [xT]
          rw [mkSpfState_other m _ _ w (fun q k h => hd ⟨q, k, h⟩) (fun s p h => ha ⟨s, p, h⟩),
            mkSpfState_other m _ _ w (fun q k h => hd ⟨q, k, h⟩) (fun s p h => ha ⟨s, p, h⟩)]

/-- **Exact Basis-State Action of `SPF` (Appendix A.4, Eq. 12)**:
On any basis state `|0^m⟩_D |0^c⟩ |a⟩_A`, `spfCircuit m` outputs `|d⟩_D |0^c⟩ |a'⟩_A`, where
`d = treePath m a` and `a'` matches `a` except `a' s (prefixValFin m d s) = false`. -/
theorem eval_spfCircuit_ket (m : ℕ) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
    (spfCircuit m).eval (ket (mkSpfState m (fun _ _ => false) a)) =
      ket (mkSpfState m
        (fun q k => if k.val = 0 then treePath m a q else false)
        (fun s p => if p = prefixValFin m (treePath m a) s.val (le_of_lt s.isLt) then false
                    else a s p)) := by
  let d := treePath m a
  have h0_true : mkSpfState m (spfMidD m true d 0) (spfMidA m true a 0) =
      mkSpfState m (fun _ _ => false) a := by
    refine congrArg₂ (mkSpfState m) ?_ ?_
    · funext q k; simp [spfMidD]
    · funext s p
      have hmin : min s.val (0 - (2 * s.val - 1)) = 0 := by simp
      have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val), u = v →
          spfIndexMap m d s.val (le_of_lt s.isLt) u hu p =
          spfIndexMap m d s.val (le_of_lt s.isLt) v hv p := by
        rintro u _ _ _ rfl; rfl
      simp only [spfMidA, Nat.not_lt_zero, false_and, and_false, ↓reduceIte]
      rw [h1 _ 0 _ (Nat.zero_le _) hmin]; rfl
  have h0_false : mkSpfState m (spfMidD m false d 0) (spfMidA m false a 0) =
      mkSpfState m
        (fun q k => if k.val = 0 then d q else false)
        (fun s p => if p = prefixValFin m d s.val (le_of_lt s.isLt) then false else a s p) := by
    refine congrArg₂ (mkSpfState m) ?_ ?_
    · funext q k; simp [spfMidD]
    · funext s p
      have hmin : min s.val (0 - (2 * s.val - 1)) = 0 := by simp
      have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val), u = v →
          spfIndexMap m d s.val (le_of_lt s.isLt) u hu p =
          spfIndexMap m d s.val (le_of_lt s.isLt) v hv p := by
        rintro u _ _ _ rfl; rfl
      simp only [spfMidA, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [h1 _ 0 _ (Nat.zero_le _) hmin]
      simp only [spfIndexMap_zero, id_eq, Function.update]
      by_cases hp : p = prefixValFin m d s.val (le_of_lt s.isLt)
      · subst hp; simp [d]
      · simp [d, hp]
  have hmatch : mkSpfState m (spfMidD m true d (3 * m)) (spfMidA m true a (3 * m)) =
      mkSpfState m (spfMidD m false d (3 * m)) (spfMidA m false a (3 * m)) := by
    refine congrArg₂ (mkSpfState m) ?_ ?_
    · funext q k
      have hnot : ¬(3 * m ≤ 3 * q.val) := by omega
      simp [spfMidD, hnot]
    · funext s p
      simp only [spfMidA, show 3 * s.val < 3 * m by omega, true_and, Bool.false_eq_true,
        false_and, ↓reduceIte]
      have hmin : min s.val (3 * m - (2 * s.val - 1)) = s.val := Nat.min_eq_left (by omega)
      have h1 : ∀ (u v : ℕ) (hu : u ≤ s.val) (hv : v ≤ s.val), u = v →
          spfIndexMap m d s.val (le_of_lt s.isLt) u hu p =
          spfIndexMap m d s.val (le_of_lt s.isLt) v hv p := by
        rintro u _ _ _ rfl; rfl
      rw [h1 _ s.val _ le_rfl hmin]
      by_cases hp0 : p.val = 0
      · have hp_eq : p = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hp0
        rw [ite_eq_left hp0, hp_eq, spfIndexMap_zero_apply, Function.update_self]
      · have hp_ne : spfIndexMap m d s.val (le_of_lt s.isLt) s.val le_rfl p ≠
            prefixValFin m d s.val (le_of_lt s.isLt) := by
          intro h
          rw [← spfIndexMap_zero_apply] at h
          have heq := spfIndexMap_inj m d s.val (le_of_lt s.isLt) s.val le_rfl h
          exact hp0 (congrArg Fin.val heq)
        rw [ite_eq_right hp0, Function.update_of_ne hp_ne]
  have hfwd := eval_spfLoop_ket m true a (3 * m)
  have hbwd := eval_spfLoop_ket m false a (3 * m)
  rw [h0_true] at hfwd
  rw [h0_false] at hbwd
  rw [spfCircuit, SpacetimeCircuit.eval_append, hfwd, hmatch, ← hbwd,
    eval_spfLoopInv_spfLoop]

/-- **Product-State Action of `SPF` (Appendix A.4, Eq. 12)**:
For any family of single-qubit amplitudes `ψ (s, p) : Bool → ℂ` across all `2^m - 1` tree nodes,
applying `spfCircuit m` to `|0^m⟩_D |0^c⟩ ⨂_{s,p} (ψ_{s,p}(0)|0⟩ + ψ_{s,p}(1)|1⟩)` produces
`∑_d (∏_{s < m} ψ_{s, p_s(d)}(d_s)) |d⟩_D |0^c⟩ ⨂_{s,p} (if p = p_s(d) then |0⟩ else |ψ_{s,p}⟩)`! -/
theorem eval_spfCircuit_productState (m : ℕ)
    (ψ : (s : Fin m) → Fin (2 ^ s.val) → Bool → ℂ) :
    (spfCircuit m).eval
      (∑ a : (s : Fin m) → Fin (2 ^ s.val) → Bool,
        (∏ s : Fin m, ∏ p : Fin (2 ^ s.val), ψ s p (a s p)) •
          ket (mkSpfState m (fun _ _ => false) a)) =
      ∑ d : Fin m → Bool,
        (∏ s : Fin m, ψ s (prefixValFin m d s.val (le_of_lt s.isLt)) (d s)) •
          ∑ b : (s : Fin m) → Fin (2 ^ s.val) → Bool,
            (∏ s : Fin m, ∏ p : Fin (2 ^ s.val),
              if p = prefixValFin m d s.val (le_of_lt s.isLt) then
                if b s p = false then 1 else 0
              else ψ s p (b s p)) •
            ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) b) := by
  rw [map_sum]
  simp_rw [map_smul, eval_spfCircuit_ket]
  rw [← Finset.sum_fiberwise_of_maps_to (g := treePath m) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.smul_sum]
  let zeroPath (b : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
      (s : Fin m) → Fin (2 ^ s.val) → Bool :=
    fun s p => if p = prefixValFin m d s.val (le_of_lt s.isLt) then false else b s p
  let restorePath (b : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
      (s : Fin m) → Fin (2 ^ s.val) → Bool :=
    fun s p => if p = prefixValFin m d s.val (le_of_lt s.isLt) then d s else b s p
  let Sd : Finset ((s : Fin m) → Fin (2 ^ s.val) → Bool) :=
    Finset.univ.filter fun b => ∀ s : Fin m, b s (prefixValFin m d s.val (le_of_lt s.isLt)) = false
  have hRHS_sub :
      ∑ b : (s : Fin m) → Fin (2 ^ s.val) → Bool,
        (∏ s : Fin m, ψ s (prefixValFin m d s.val (le_of_lt s.isLt)) (d s)) •
          ((∏ s : Fin m, ∏ p : Fin (2 ^ s.val),
            if p = prefixValFin m d s.val (le_of_lt s.isLt) then
              if b s p = false then (1 : ℂ) else 0
            else ψ s p (b s p)) •
          ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) b)) =
      ∑ b ∈ Sd,
        (∏ s : Fin m, ψ s (prefixValFin m d s.val (le_of_lt s.isLt)) (d s)) •
          ((∏ s : Fin m, ∏ p : Fin (2 ^ s.val),
            if p = prefixValFin m d s.val (le_of_lt s.isLt) then (1 : ℂ)
            else ψ s p (b s p)) •
          ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) b)) := by
    rw [← Finset.sum_subset (Finset.subset_univ Sd)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 := (Finset.mem_filter.mp hb).2
      congr 2
      refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p = prefixValFin m d s.val (le_of_lt s.isLt)
      · subst hp; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (hb0 s)]
      · rw [ite_eq_right hp, ite_eq_right hp]
    · intro b _ hb
      simp only [Sd, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hb
      rcases hb with ⟨s₀, hs₀⟩
      have hzero : ∏ s : Fin m, ∏ p : Fin (2 ^ s.val),
          (if p = prefixValFin m d s.val (le_of_lt s.isLt) then
            if b s p = false then (1 : ℂ) else 0
          else ψ s p (b s p)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ (prefixValFin m d s₀.val (le_of_lt s₀.isLt))) ?_
        simp [hs₀]
      rw [hzero, zero_smul, smul_zero]
  rw [hRHS_sub]
  refine Finset.sum_nbij' zeroPath restorePath ?_ ?_ ?_ ?_ ?_
  · intro a _; simp [Sd, zeroPath]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext s
    suffices h : ∀ (k : ℕ) (hk : k < m), treePath m (restorePath b) ⟨k, hk⟩ = d ⟨k, hk⟩ from
      h s.val s.isLt
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [treePath_apply]
      have hpre : prefixValFin m (treePath m (restorePath b)) k (le_of_lt hk) =
          prefixValFin m d k (le_of_lt hk) := by
        apply Fin.ext
        exact prefixVal_congr _ _ k (le_of_lt hk) (le_of_lt hk) fun i hi => ih i hi (by omega)
      rw [hpre]
      simp [restorePath]
  · intro a ha
    have hda : treePath m a = d := (Finset.mem_filter.mp ha).2
    funext s p
    simp only [restorePath, zeroPath]
    split_ifs with hp
    · rw [← hda, hp, treePath_apply, hda]
    · rfl
  · intro b hb
    have hb0 := (Finset.mem_filter.mp hb).2
    funext s p
    simp only [zeroPath, restorePath]
    split_ifs with hp
    · rw [hp, hb0 s]
    · rfl
  · intro a ha
    have hda : treePath m a = d := (Finset.mem_filter.mp ha).2
    rw [hda, smul_smul]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    let p₀ := prefixValFin m d s.val (le_of_lt s.isLt)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀),
      ← Finset.mul_prod_erase _ (fun p => if p = p₀ then (1 : ℂ) else ψ s p (zeroPath a s p))
        (Finset.mem_univ p₀)]
    simp only [↓reduceIte, one_mul]
    congr 1
    · rw [← hda, treePath_apply, hda]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
      rw [ite_eq_right hne]
      simp [zeroPath, show p ≠ prefixValFin m d s.val (le_of_lt s.isLt) from hne]

end Papers.arxiv_2303_02131

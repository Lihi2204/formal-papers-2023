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

public import Papers.arxiv_2303_02131.Subroutines
public import Papers.arxiv_2303_02131.SPCSP.Tree
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact Conditional State Preparation (`CSP`) over `{U(2), CNOT}` (Section 3.3 & Appendix C)

This file constructs the exact conditional state preparation circuit `cspExactCircuit m r params`
over the continuous universal gate set `{U(2), CNOT}` (`gateSetU2CNOT`).

Given an `m`-qubit control register `D`, an `r`-qubit target register `E`, and arbitrary dirty
qubits `dirty` in the `B₁` blocks, `cspExactCircuit` prepares any conditional `r`-qubit state
`|d⟩_D |0^r⟩_E |dirty⟩_{B₁} |0⟩ ↦ |d⟩_D |ψ^{(d)}⟩_E |dirty⟩_{B₁} |0⟩`
in depth `O(m + r)` and spacetime allocation `O(m 2^r + 2^{m+r} + r 2^r)`, restoring all clean
ancillas to `|0⟩` and preserving all dirty qubits `B₁` identically.
-/

open Cslib.Quantum

namespace Papers.arxiv_2303_02131

public section

/-! ### 1. Binary-Tree Node Indexing (`Fin (2^r - 1) ≃ Σ s : Fin r, Fin (2^s)`) -/

/-- Index `2^s - 1 + p ∈ {0, ..., 2^r - 2}` of binary-tree node `(s, p)` matching `spfAWire`. -/
@[expose] def treeIdx (r : ℕ) (s : Fin r) (p : Fin (2 ^ s.val)) : Fin (2 ^ r) :=
  ⟨2 ^ s.val - 1 + p.val, by
    have h1 : 1 ≤ 2 ^ s.val := Nat.two_pow_pos s.val
    have h2 : 2 ^ (s.val + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) s.isLt
    rw [Nat.pow_succ] at h2
    have hp := p.isLt
    omega⟩

theorem treeIdx_lt (r : ℕ) (s : Fin r) (p : Fin (2 ^ s.val)) :
    (treeIdx r s p).val < 2 ^ r - 1 := by
  simp only [treeIdx]
  have h1 : 1 ≤ 2 ^ s.val := Nat.two_pow_pos s.val
  have h2 : 2 ^ (s.val + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) s.isLt
  rw [Nat.pow_succ] at h2
  have hp := p.isLt
  omega

theorem spfAWire_val_eq_treeIdx (r : ℕ) (s : Fin r) (p : Fin (2 ^ s.val)) :
    (spfAWire r s p).val = 2 ^ r + (treeIdx r s p).val := by
  simp only [spfAWire_val, treeIdx]; omega

theorem treeIdx_inj (r : ℕ) {s₁ s₂ : Fin r} {p₁ : Fin (2 ^ s₁.val)} {p₂ : Fin (2 ^ s₂.val)}
    (h : treeIdx r s₁ p₁ = treeIdx r s₂ p₂) : s₁ = s₂ ∧ HEq p₁ p₂ := by
  have haw : spfAWire r s₁ p₁ = spfAWire r s₂ p₂ := Fin.ext (by
    rw [spfAWire_val_eq_treeIdx, spfAWire_val_eq_treeIdx, h])
  have ⟨hs, hp⟩ := spfAWire_inj r haw
  subst hs
  exact ⟨rfl, heq_of_eq (Fin.ext hp)⟩

/-- Constructive inverse of `treeIdx`: maps any `k < 2^r - 1` to its unique tree node `(s, p)`. -/
@[expose] def treeNodeOfIdx (r : ℕ) (k : Fin (2 ^ r)) (hk : k.val < 2 ^ r - 1) :
    (s : Fin r) × Fin (2 ^ s.val) :=
  let s_val := Nat.log 2 (k.val + 1)
  have hle : 2 ^ s_val ≤ k.val + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt_succ : k.val + 1 < 2 ^ (s_val + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs_lt : s_val < r := by
    by_contra hge; push Not at hge
    have hpow : 2 ^ r ≤ 2 ^ s_val := Nat.pow_le_pow_right (by norm_num) hge
    have := Nat.two_pow_pos r
    omega
  ⟨⟨s_val, hs_lt⟩, ⟨k.val + 1 - 2 ^ s_val, by
    have h2 : 2 ^ (s_val + 1) = 2 * 2 ^ s_val := by rw [Nat.pow_succ, mul_comm]
    dsimp only; omega⟩⟩

theorem treeIdx_treeNodeOfIdx (r : ℕ) (k : Fin (2 ^ r)) (hk : k.val < 2 ^ r - 1) :
    treeIdx r (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2 = k := by
  apply Fin.ext
  simp only [treeIdx, treeNodeOfIdx]
  have hle : 2 ^ Nat.log 2 (k.val + 1) ≤ k.val + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 1 ≤ 2 ^ Nat.log 2 (k.val + 1) := Nat.two_pow_pos _
  omega

theorem treeNodeOfIdx_treeIdx (r : ℕ) (s : Fin r) (p : Fin (2 ^ s.val)) :
    treeNodeOfIdx r (treeIdx r s p) (treeIdx_lt r s p) = ⟨s, p⟩ := by
  have h := treeIdx_inj r (treeIdx_treeNodeOfIdx r (treeIdx r s p) (treeIdx_lt r s p))
  exact Sigma.ext h.1 h.2

/-- Equivalence between `Fin (2^r - 1)` and binary-tree nodes `(s : Fin r) × Fin (2^s)`. -/
@[expose] def treeIdxEquiv (r : ℕ) : ((s : Fin r) × Fin (2 ^ s.val)) ≃ Fin (2 ^ r - 1) where
  toFun sp := ⟨(treeIdx r sp.1 sp.2).val, treeIdx_lt r sp.1 sp.2⟩
  invFun k := treeNodeOfIdx r ⟨k.val, by have := k.isLt; omega⟩ k.isLt
  left_inv sp := treeNodeOfIdx_treeIdx r sp.1 sp.2
  right_inv k := Fin.ext (by
    dsimp only
    exact congrArg Fin.val (treeIdx_treeNodeOfIdx r ⟨k.val, by have := k.isLt; omega⟩ k.isLt))

/-! ### 2. Qubit Layout & Wire Embeddings for Exact `CSP` -/

/-- Total qubits for exact `CSP(m, r)`: `loadfExactQubits m r` plus `2^r` wires for the `E`-block
of `SPF`/`FLAG` (holding the `r` output qubits `E` and `2^r - r` clean copy ancillas). -/
@[expose] def cspExactQubits (m r : ℕ) : ℕ := loadfExactQubits m r + 2 ^ r

theorem cspExactQubits_eq (m r : ℕ) : cspExactQubits m r = loadfExactQubits m r + 2 ^ r := rfl

theorem cspExactQubits_le (m r : ℕ) : cspExactQubits m r ≤ 5 * 2 ^ (m + r) := by
  have h1 := loadfExactQubits_le m r
  have h2 : 2 ^ r ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [cspExactQubits]; omega

/-- Embedding of `cloadfExactCircuit m r` wires into `cspExactQubits m r`. -/
@[expose] def cspExactLoadfEmb (m r : ℕ) :
    Fin (loadfExactQubits m r) ↪ Fin (cspExactQubits m r) where
  toFun w := ⟨w.val, by
    simp only [cspExactQubits]; have := Nat.zero_le (2 ^ r); omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; exact this)

/-- Embedding of `spfCircuit r` wires into `cspExactQubits m r`:
- `j < 2^r` maps to the `E`-block `[loadfExactQubits m r, loadfExactQubits m r + 2^r)`,
- `j ≥ 2^r` maps to clean target wires `leBTarg m r ⟨j - 2^r, _⟩ 0` (`B_0`). -/
@[expose] def cspExactSpfEmb (m r : ℕ) :
    Fin (2 ^ (r + 1)) ↪ Fin (cspExactQubits m r) where
  toFun j :=
    if hj : j.val < 2 ^ r then
      ⟨loadfExactQubits m r + j.val, by simp only [cspExactQubits]; omega⟩
    else
      cspExactLoadfEmb m r
        (leBTarg m r ⟨j.val - 2 ^ r, by
            have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
            omega⟩
          ⟨0, Nat.two_pow_pos m⟩)
  inj' j₁ j₂ h := by
    by_cases h1 : j₁.val < 2 ^ r <;> by_cases h2 : j₂.val < 2 ^ r
    · simp only [h1, h2, ↓reduceDIte] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hj2 : j₂.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₂.isLt
      have hlt := (leBTarg m r ⟨j₂.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).isLt
      change loadfExactQubits m r + j₁.val =
        (leBTarg m r ⟨j₂.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).val at hv
      omega
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hj1 : j₁.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₁.isLt
      have hlt := (leBTarg m r ⟨j₁.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).isLt
      change (leBTarg m r ⟨j₁.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).val =
        loadfExactQubits m r + j₂.val at hv
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hle := (cspExactLoadfEmb m r).injective h
      have hq : 0 < copySwapQubits m := by
        simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
      have hv : (2 ^ r + (j₁.val - 2 ^ r)) * copySwapQubits m +
            (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val =
          (2 ^ r + (j₂.val - 2 ^ r)) * copySwapQubits m +
            (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val :=
        congrArg Fin.val hle
      have hmul : (2 ^ r + (j₁.val - 2 ^ r)) * copySwapQubits m =
          (2 ^ r + (j₂.val - 2 ^ r)) * copySwapQubits m :=
        Nat.add_right_cancel hv
      have heq := Nat.eq_of_mul_eq_mul_right hq hmul
      exact Fin.ext (by omega)

/-- Embedding of `flagCircuit r` wires into `cspExactQubits m r`:
- `j < 2^r` maps to the `E`-block `[loadfExactQubits m r, loadfExactQubits m r + 2^r)`,
- `j ≥ 2^r` maps to flag wires `leFTarg m r ⟨j - 2^r, _⟩ 0` (`F_0`). -/
@[expose] def cspExactFlagEmb (m r : ℕ) :
    Fin (2 ^ (r + 1)) ↪ Fin (cspExactQubits m r) where
  toFun j :=
    if hj : j.val < 2 ^ r then
      ⟨loadfExactQubits m r + j.val, by simp only [cspExactQubits]; omega⟩
    else
      cspExactLoadfEmb m r
        (leFTarg m r ⟨j.val - 2 ^ r, by
            have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
            omega⟩
          ⟨0, Nat.two_pow_pos m⟩)
  inj' j₁ j₂ h := by
    by_cases h1 : j₁.val < 2 ^ r <;> by_cases h2 : j₂.val < 2 ^ r
    · simp only [h1, h2, ↓reduceDIte] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hj2 : j₂.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₂.isLt
      have hlt := (leFTarg m r ⟨j₂.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).isLt
      change loadfExactQubits m r + j₁.val =
        (leFTarg m r ⟨j₂.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).val at hv
      omega
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hj1 : j₁.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₁.isLt
      have hlt := (leFTarg m r ⟨j₁.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).isLt
      change (leFTarg m r ⟨j₁.val - 2 ^ r, by omega⟩ ⟨0, Nat.two_pow_pos m⟩).val =
        loadfExactQubits m r + j₂.val at hv
      omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hle := (cspExactLoadfEmb m r).injective h
      have hq : 0 < copySwapQubits m := by
        simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
      have hv : (j₁.val - 2 ^ r) * copySwapQubits m +
            (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val =
          (j₂.val - 2 ^ r) * copySwapQubits m +
            (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val :=
        congrArg Fin.val hle
      have hmul : (j₁.val - 2 ^ r) * copySwapQubits m = (j₂.val - 2 ^ r) * copySwapQubits m :=
        Nat.add_right_cancel hv
      have heq := Nat.eq_of_mul_eq_mul_right hq hmul
      exact Fin.ext (by omega)

/-- Control input wire `u : Fin m` (`D` register) in exact `CSP`. -/
@[expose] def cspExactDWire (m r : ℕ) (u : Fin m) : Fin (cspExactQubits m r) :=
  cspExactLoadfEmb m r (leDWire m r u)

/-- Target output wire `q : Fin r` (`E` register) in exact `CSP`. -/
@[expose] def cspExactEWire (m r : ℕ) (q : Fin r) : Fin (cspExactQubits m r) :=
  cspExactSpfEmb m r (spfDWire r q ⟨0, Nat.two_pow_pos _⟩)

private theorem cspExactSpfEmb_val_of_lt (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : j.val < 2 ^ r) :
    (cspExactSpfEmb m r j).val = loadfExactQubits m r + j.val := by
  simp [cspExactSpfEmb, hj]

private theorem cspExactSpfEmb_of_ge (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : ¬j.val < 2 ^ r) :
    cspExactSpfEmb m r j = cspExactLoadfEmb m r
      (leBTarg m r ⟨j.val - 2 ^ r, by
          have : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
          omega⟩ ⟨0, Nat.two_pow_pos m⟩) := by
  simp [cspExactSpfEmb, hj]

private theorem cspExactFlagEmb_val_of_lt (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : j.val < 2 ^ r) :
    (cspExactFlagEmb m r j).val = loadfExactQubits m r + j.val := by
  simp [cspExactFlagEmb, hj]

private theorem cspExactFlagEmb_of_ge (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : ¬j.val < 2 ^ r) :
    cspExactFlagEmb m r j = cspExactLoadfEmb m r
      (leFTarg m r ⟨j.val - 2 ^ r, by
          have : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
          omega⟩ ⟨0, Nat.two_pow_pos m⟩) := by
  simp [cspExactFlagEmb, hj]

theorem cspExactEWire_val (m r : ℕ) (q : Fin r) :
    (cspExactEWire m r q).val =
      loadfExactQubits m r + (spfDWire r q ⟨0, Nat.two_pow_pos _⟩).val :=
  cspExactSpfEmb_val_of_lt m r _ (spfDWire_lt_two_pow r q _)

/-! ### 3. Parallel Flag-Flip Layer & Exact `CSP` Circuit (9-Step Protocol) -/

private noncomputable def x1SC : SpacetimeCircuit 1 :=
  SpacetimeCircuit.ofCircuit [place1 Gate.not 0]
    (fun g hg => by rw [List.mem_singleton.mp hg]; simp [place1_arity])

private def cspExactFlipEmb (m r : ℕ) (k : Fin (2 ^ r - 1)) :
    Fin 1 ↪ Fin (cspExactQubits m r) where
  toFun _ := cspExactLoadfEmb m r (leFTarg m r ⟨k.val, by have := k.isLt; omega⟩
    ⟨0, Nat.two_pow_pos m⟩)
  inj' a b _ := by fin_cases a; fin_cases b; rfl

private theorem cspExactFlipEmb_disjoint (m r : ℕ) (k₁ k₂ : Fin (2 ^ r - 1)) (hne : k₁ ≠ k₂) :
    Disjoint (Finset.univ.map (cspExactFlipEmb m r k₁))
      (Finset.univ.map (cspExactFlipEmb m r k₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
  have hle := (cspExactLoadfEmb m r).injective hEq
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hv : k₂.val * copySwapQubits m + (csTargWire m ⟨0, _⟩).val =
      k₁.val * copySwapQubits m + (csTargWire m ⟨0, _⟩).val := congrArg Fin.val hle
  exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hq (by omega)).symm)

private noncomputable def cspExactFlipF0 (m r : ℕ) : SpacetimeCircuit (cspExactQubits m r) :=
  parallelSpacetimeTight 1
    (fun k => x1SC.mapWires (cspExactFlipEmb m r k))
    (fun k => Finset.univ.map (cspExactFlipEmb m r k))
    (fun k => wires_mapWires_mem (cspExactFlipEmb m r k) x1SC)
    (cspExactFlipEmb_disjoint m r)

/-- **Exact Conditional State Preparation Circuit (`CSP(m, r)`, Section 3.3 / Appendix C)**
over `{U(2), CNOT}`:
1. Flip `F_0(k)` for `k < 2^r - 1` to `|1⟩`,
2. Forward `cloadfExactCircuit` prepares all `2^r - 1` tree-node rotations into `B_0`,
3. Reset `F_0` to `|0⟩`,
4. `spfCircuit r` extracts the `r`-qubit path `|e⟩_E` and resets on-path `B_0` qubits to `|0⟩`,
5. `flagCircuit r` marks on-path flags `F_0(s, p_s(e)) = |1⟩`,
6. Flip `F_0(k)` (`k < 2^r - 1`) so precisely the **off-path** flags are `|1⟩`,
7. Inverse `cloadfExactCircuitInv` uncomputes all off-path `B_0` qubits back to `|0⟩`,
8. Flip `F_0(k)` (`k < 2^r - 1`) back to on-path flags,
9. `flagCircuitInv r` resets `F_0` back to `|0⟩`. -/
noncomputable def cspExactCircuit (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (cspExactQubits m r) :=
  let flip := cspExactFlipF0 m r
  let fwd := (cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)
  let inv := (cloadfExactCircuitInv m r params).mapWires (cspExactLoadfEmb m r)
  let spf := (spfCircuit r).mapWires (cspExactSpfEmb m r)
  let flg := (flagCircuit r).mapWires (cspExactFlagEmb m r)
  let flgI := (flagCircuitInv r).mapWires (cspExactFlagEmb m r)
  (((((((flip.append fwd).append flip).append spf).append flg).append flip).append inv).append
    flip).append flgI

theorem depth_cspExactCircuit_le (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cspExactCircuit m r params).depth ≤ 112 * m + 224 * r + 34 := by
  simp only [cspExactCircuit, SpacetimeCircuit.depth_append, SpacetimeCircuit.depth_mapWires,
    cspExactFlipF0, depth_parallelSpacetimeTight, cloadfExactCircuit_eq, cloadfExactCircuitInv_eq,
    depth_cloadfExactCore, depth_spfCircuit]
  have hf := depth_flagCircuit_le r
  have hfi := depth_flagCircuitInv_le r
  omega

theorem isOver_cspExactCircuit_U2CNOT (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cspExactCircuit m r params).IsOver gateSetU2CNOT := by
  have hX : x1SC.IsOver gateSetU2CNOT :=
    SpacetimeCircuit.isOver_ofCircuit _ _ fun g hg => by
      rw [List.mem_singleton.mp hg]; exact mem_gateSetU2CNOT_single _
  have hflip : (cspExactFlipF0 m r).IsOver gateSetU2CNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ => SpacetimeCircuit.isOver_mapWires _ hX
  have hfwd : ((cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)).IsOver
      gateSetU2CNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_cloadfExactCore_U2CNOT m r false params)
  have hinv : ((cloadfExactCircuitInv m r params).mapWires (cspExactLoadfEmb m r)).IsOver
      gateSetU2CNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_cloadfExactCore_U2CNOT m r true params)
  have hspf : ((spfCircuit r).mapWires (cspExactSpfEmb m r)).IsOver gateSetU2CNOT :=
    SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
      gateSetHSTCNOT_subset_U2CNOT (isOver_spfCircuit_HSTCNOT r g hg))
  have hflg : ((flagCircuit r).mapWires (cspExactFlagEmb m r)).IsOver gateSetU2CNOT :=
    SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
      gateSetHSTCNOT_subset_U2CNOT (isOver_flagCircuit_HSTCNOT r g hg))
  have hflgI : ((flagCircuitInv r).mapWires (cspExactFlagEmb m r)).IsOver gateSetU2CNOT :=
    SpacetimeCircuit.isOver_mapWires _ (fun g hg =>
      gateSetHSTCNOT_subset_U2CNOT (isOver_flagCircuitInv_HSTCNOT r g hg))
  exact SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
      (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
        (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append hflip hfwd) hflip) hspf)
      hflg) hflip) hinv) hflip) hflgI

theorem spacetimeAlloc_cspExactCircuit_le (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    (cspExactCircuit m r params).spacetimeAlloc ≤
      16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r := by
  have hflip : (cspExactFlipF0 m r).spacetimeAlloc ≤ 2 ^ r := by
    calc (cspExactFlipF0 m r).spacetimeAlloc
        ≤ ∑ k : Fin (2 ^ r - 1), (x1SC.mapWires (cspExactFlipEmb m r k)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _k : Fin (2 ^ r - 1), 1 := Finset.sum_le_sum fun k _ => by
          rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
          have h := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits x1SC
          simpa [x1SC, SpacetimeCircuit.depth_ofCircuit] using h
      _ = 2 ^ r - 1 := by simp
      _ ≤ 2 ^ r := Nat.sub_le _ _
  have hfwd : ((cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)).spacetimeAlloc ≤
      8 * m * 2 ^ r + 378 * 2 ^ (m + r) := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    exact spacetimeAlloc_cloadfExactCore_le m r false params
  have hinv : ((cloadfExactCircuitInv m r params).mapWires (cspExactLoadfEmb m r)).spacetimeAlloc ≤
      8 * m * 2 ^ r + 378 * 2 ^ (m + r) := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    exact spacetimeAlloc_cloadfExactCore_le m r true params
  have hspf : ((spfCircuit r).mapWires (cspExactSpfEmb m r)).spacetimeAlloc ≤
      324 * r * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (spfCircuit r).spacetimeAlloc ≤ 162 * r * 2 ^ (r + 1) := spacetimeAlloc_spfCircuit_le r
      _ = 324 * r * 2 ^ r := by rw [Nat.pow_succ]; ring
  have hflg : ((flagCircuit r).mapWires (cspExactFlagEmb m r)).spacetimeAlloc ≤
      (58 * r + 8) * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (flagCircuit r).spacetimeAlloc ≤ (29 * r + 4) * 2 ^ (r + 1) :=
          spacetimeAlloc_flagCircuit_le r
      _ = (58 * r + 8) * 2 ^ r := by rw [Nat.pow_succ]; ring
  have hflgI : ((flagCircuitInv r).mapWires (cspExactFlagEmb m r)).spacetimeAlloc ≤
      (58 * r + 8) * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (flagCircuitInv r).spacetimeAlloc ≤ (29 * r + 4) * 2 ^ (r + 1) :=
          spacetimeAlloc_flagCircuitInv_le r
      _ = (58 * r + 8) * 2 ^ r := by rw [Nat.pow_succ]; ring
  simp only [cspExactCircuit, SpacetimeCircuit.spacetimeAlloc_append]
  have hlin : 16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r =
      2 ^ r + (8 * m * 2 ^ r + 378 * 2 ^ (m + r)) + 2 ^ r + 324 * r * 2 ^ r +
      (58 * r + 8) * 2 ^ r + 2 ^ r + (8 * m * 2 ^ r + 378 * 2 ^ (m + r)) +
      2 ^ r + (58 * r + 8) * 2 ^ r := by ring
  omega

/-! ### 4. Exact Basis-State Semantics of `cspExactCircuit` -/

/-- Basis state of exact `CSP(m, r)`:
- `d : Fin m → Bool` on control register `D`,
- `e : Fin r → Bool` on target output register `E`,
- `f, b0 : Fin (2^r) → Bool` on `F_0` and `B_0`,
- `dirty : Fin (2^r) → Fin (2^m) → Bool` on dirty target slots `B_1`,
- all other ancillas initialized to `|0⟩`. -/
@[expose] noncomputable def mkCspExactState (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    Fin (cspExactQubits m r) → Bool := fun w =>
  if hw : w.val < loadfExactQubits m r then
    mkLoadfExactState m r d f b0 dirty ⟨w.val, hw⟩
  else
    mkSpfState r (fun q k => if k.val = 0 then e q else false) (fun _ _ => false)
      ⟨w.val - loadfExactQubits m r, by
        have hlt : w.val < loadfExactQubits m r + 2 ^ r := w.isLt
        have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega⟩

theorem mkCspExactState_apply (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (cspExactQubits m r)) :
    mkCspExactState m r d e f b0 dirty w =
      if hw : w.val < loadfExactQubits m r then
        mkLoadfExactState m r d f b0 dirty ⟨w.val, hw⟩
      else
        mkSpfState r (fun q k => if k.val = 0 then e q else false) (fun _ _ => false)
          ⟨w.val - loadfExactQubits m r, by
            have : w.val < loadfExactQubits m r + 2 ^ r := w.isLt
            have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega⟩ := rfl

theorem mkCspExactState_D (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (u : Fin m) :
    mkCspExactState m r d e f b0 dirty (cspExactDWire m r u) = d u := by
  have hlt : (cspExactDWire m r u).val < loadfExactQubits m r := (leDWire m r u).isLt
  simp only [mkCspExactState, hlt, ↓reduceDIte]
  have hfin : (⟨(cspExactDWire m r u).val, hlt⟩ : Fin (loadfExactQubits m r)) =
      leDWire m r u := Fin.ext rfl
  rw [hfin]
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (leDWire m r u).val = (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val := by
    change 0 * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val = _
    omega
  have hcw := (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).isLt
  have hdiv : (leDWire m r u).val / copySwapQubits m = 0 := by
    rw [hval]; exact Nat.div_eq_of_lt hcw
  have hmod : (leDWire m r u).val % copySwapQubits m =
      (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val := by
    rw [hval]; exact Nat.mod_eq_of_lt hcw
  have hoff : (⟨(leDWire m r u).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ :=
    Fin.ext hmod
  simp only [mkLoadfExactState_apply, hdiv, hoff, Nat.two_pow_pos r, ↓reduceDIte,
    mkCopySwapState_addr,
    true_and, ↓reduceIte]

theorem mkCspExactState_E (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (q : Fin r) :
    mkCspExactState m r d e f b0 dirty (cspExactEWire m r q) = e q := by
  have hval := cspExactEWire_val m r q
  have hge : ¬((cspExactEWire m r q).val < loadfExactQubits m r) := by rw [hval]; omega
  rw [mkCspExactState, dite_eq_right hge]
  have heq : (⟨(cspExactEWire m r q).val - loadfExactQubits m r, by
        have hlt2 : (cspExactEWire m r q).val < loadfExactQubits m r + 2 ^ r :=
          (cspExactEWire m r q).isLt
        have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega⟩ : Fin (2 ^ (r + 1))) = spfDWire r q ⟨0, Nat.two_pow_pos _⟩ :=
    Fin.ext (by dsimp only; rw [hval]; omega)
  rw [heq, mkSpfState_D]; simp

private theorem mkLoadfExactState_F0 (m r : ℕ) (d : Fin m → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (k : Fin (2 ^ r)) :
    mkLoadfExactState m r d f b0 dirty (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩) = f k := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val =
      k.val * copySwapQubits m + (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := rfl
  have hdiv : (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val / copySwapQubits m = k.val := by
    rw [hval]
    exact Nat.div_eq_of_lt_le (by omega)
      (by rw [Nat.add_mul, one_mul]; have := (csTargWire m ⟨0, Nat.two_pow_pos m⟩).isLt; omega)
  have hmod : (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m =
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (csTargWire m _).isLt]
  have hoff : (⟨(leFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext hmod
  simp only [mkLoadfExactState_apply, hdiv, hoff, k.isLt, ↓reduceDIte, mkCopySwapState_targ]
  rfl

private theorem mkLoadfExactState_B0 (m r : ℕ) (d : Fin m → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (k : Fin (2 ^ r)) :
    mkLoadfExactState m r d f b0 dirty (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩) = b0 k := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val =
      (2 ^ r + k.val) * copySwapQubits m + (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := rfl
  have hdiv : (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val / copySwapQubits m = 2 ^ r + k.val := by
    rw [hval]
    exact Nat.div_eq_of_lt_le (by omega)
      (by rw [Nat.add_mul (2 ^ r + k.val) 1, one_mul]
          have := (csTargWire m ⟨0, Nat.two_pow_pos m⟩).isLt; omega)
  have hmod : (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m =
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (csTargWire m _).isLt]
  have hoff : (⟨(leBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext hmod
  have hnot : ¬(2 ^ r + k.val < 2 ^ r) := by omega
  simp only [mkLoadfExactState_apply, hdiv, hoff, hnot, ↓reduceDIte, mkCopySwapState_targ]
  simp

private theorem embedKet_cspExactLoadfEmb (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 f' b0' : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspExactLoadfEmb m r) (mkCspExactState m r d e f b0 dirty)
      (ket (mkLoadfExactState m r d f' b0' dirty)) =
    ket (mkCspExactState m r d e f' b0' dirty) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hw : w.val < loadfExactQubits m r
  · have heq : w = cspExactLoadfEmb m r ⟨w.val, hw⟩ := Fin.ext rfl
    rw [heq, embedState_apply_emb]
    have hlt : (cspExactLoadfEmb m r ⟨w.val, hw⟩).val < loadfExactQubits m r := hw
    simp only [mkCspExactState, hlt, ↓reduceDIte]
    rfl
  · have hnot : ¬∃ a : Fin (loadfExactQubits m r), cspExactLoadfEmb m r a = w := by
      rintro ⟨a, ha⟩; exact hw (ha ▸ a.isLt)
    rw [embedState_apply_not_mem _ _ _ _ hnot]
    simp [mkCspExactState, hw]

private theorem eval_cspExactFlipF0_ket (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cspExactFlipF0 m r).eval (ket (mkCspExactState m r d e f b0 dirty)) =
      ket (mkCspExactState m r d e
        (fun k => if k.val < 2 ^ r - 1 then !f k else f k) b0 dirty) := by
  have hev := eval_parallelSpacetimeTight_mapWires_ket 1
    (fun _ : Fin (2 ^ r - 1) => x1SC) (cspExactFlipEmb m r) (cspExactFlipEmb_disjoint m r)
    (fun _ => by simp [x1SC, SpacetimeCircuit.depth_ofCircuit])
    (mkCspExactState m r d e f b0 dirty)
    (fun k _ => !f ⟨k.val, by have := k.isLt; omega⟩)
    (fun k => by
      simp only [x1SC, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit,
        Circuit.eval_cons, Circuit.eval_nil]
      have hm : (place1 Gate.not (0 : Fin 1)).eval
          (ket (mkCspExactState m r d e f b0 dirty ∘ cspExactFlipEmb m r k)) =
          Circuit.eval (circuitX 0)
            (ket (mkCspExactState m r d e f b0 dirty ∘ cspExactFlipEmb m r k)) := by
        simp [Circuit.eval, PlacedGate.eval, circuitX_matrix]
      rw [hm, circuitX_implementsPerm 0]
      congr 1; funext j; fin_cases j
      have h0 : (mkCspExactState m r d e f b0 dirty ∘ cspExactFlipEmb m r k) 0 =
          f ⟨k.val, by have := k.isLt; omega⟩ := by
        let k' : Fin (2 ^ r) := ⟨k.val, by have := k.isLt; omega⟩
        change mkCspExactState m r d e f b0 dirty
          (cspExactLoadfEmb m r (leFTarg m r k' ⟨0, Nat.two_pow_pos m⟩)) = f k'
        have hlt : (cspExactLoadfEmb m r (leFTarg m r k' ⟨0, Nat.two_pow_pos m⟩)).val <
            loadfExactQubits m r := (leFTarg m r k' _).isLt
        simp only [mkCspExactState, hlt, ↓reduceDIte]
        exact mkLoadfExactState_F0 m r d f b0 dirty k'
      change Function.update (mkCspExactState m r d e f b0 dirty ∘ cspExactFlipEmb m r k)
        (0 : Fin 1) (!((mkCspExactState m r d e f b0 dirty ∘ cspExactFlipEmb m r k) 0))
        (0 : Fin 1) = _
      rw [Function.update_self, h0])
  rw [cspExactFlipF0, hev]
  congr 1; funext w
  by_cases hhit : ∃ k : Fin (2 ^ r - 1), ∃ j : Fin 1, cspExactFlipEmb m r k j = w
  · rw [dite_eq_left hhit]
    have ⟨k, j, hj⟩ := hhit
    have hEq_k : hhit.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (cspExactFlipEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hhit.choose_spec.choose_spec⟩)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [hEq_k, ← hj]
    let k' : Fin (2 ^ r) := ⟨k.val, by have := k.isLt; omega⟩
    have hlt : (cspExactFlipEmb m r k j).val < loadfExactQubits m r := (leFTarg m r k' _).isLt
    have hw_eq : (⟨(cspExactFlipEmb m r k j).val, hlt⟩ : Fin (loadfExactQubits m r)) =
        leFTarg m r k' ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
    rw [mkCspExactState, dite_eq_left hlt, hw_eq, mkLoadfExactState_F0]
    simp only [k', k.isLt, ↓reduceIte]
  · rw [dite_eq_right hhit]
    by_cases hw : w.val < loadfExactQubits m r
    · simp only [mkCspExactState, hw, ↓reduceDIte, mkLoadfExactState_apply]
      by_cases hb : w.val / copySwapQubits m < 2 ^ r
      · simp only [hb, ↓reduceDIte]
        by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
        · simp [mkCopySwapState_apply, hlt]
        · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
          by_cases hp0 : w.val % copySwapQubits m - (2 ^ m - 1) = 0
          · simp only [hp0, ↓reduceIte]
            by_cases hklt : w.val / copySwapQubits m < 2 ^ r - 1
            · exfalso; apply hhit
              refine ⟨⟨w.val / copySwapQubits m, hklt⟩, 0, Fin.ext ?_⟩
              change (w.val / copySwapQubits m) * copySwapQubits m + (2 ^ m - 1 + 0) = w.val
              have hdm := Nat.div_add_mod w.val (copySwapQubits m)
              rw [mul_comm] at hdm; omega
            · simp [hklt]
          · simp [hp0]
      · simp [hb]
    · simp [mkCspExactState, hw]

private theorem embedKet_cspExactSpfEmb (m r : ℕ) (d : Fin m → Bool) (e e' : Fin r → Bool)
    (f : Fin (2 ^ r) → Bool) (a : (s : Fin r) → Fin (2 ^ s.val) → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspExactSpfEmb m r)
      (mkCspExactState m r d e f (fun _ => false) dirty)
      (ket (mkSpfState r (fun q k => if k.val = 0 then e' q else false) a)) =
    ket (mkCspExactState m r d e' f
      (fun k => if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2
        else false) dirty) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ j : Fin (2 ^ (r + 1)), cspExactSpfEmb m r j = w
  · rcases hhit with ⟨j, rfl⟩
    rw [embedState_apply_emb]
    by_cases hj : j.val < 2 ^ r
    · have hval := cspExactSpfEmb_val_of_lt m r j hj
      have hge : ¬((cspExactSpfEmb m r j).val < loadfExactQubits m r) := by rw [hval]; omega
      rw [mkCspExactState, dite_eq_right hge]
      have heq : (⟨(cspExactSpfEmb m r j).val - loadfExactQubits m r, by
          have hlt2 : (cspExactSpfEmb m r j).val < loadfExactQubits m r + 2 ^ r :=
            (cspExactSpfEmb m r j).isLt
          have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega⟩ : Fin (2 ^ (r + 1))) = j := Fin.ext (by dsimp only; rw [hval]; omega)
      rw [heq]
      by_cases hD : ∃ (q : Fin r) (k : Fin (2 ^ spfCopyExp r q)), j = spfDWire r q k
      · rcases hD with ⟨q, k, rfl⟩; simp only [mkSpfState_D]
      · have hNA : ¬∃ (s : Fin r) (p : Fin (2 ^ s.val)), j = spfAWire r s p := by
          rintro ⟨s, p, rfl⟩
          have hv := spfAWire_val_eq_treeIdx r s p; omega
        rw [mkSpfState_other r _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hNA ⟨s, p, h⟩),
          mkSpfState_other r _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hNA ⟨s, p, h⟩)]
    · have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
      let k : Fin (2 ^ r) := ⟨j.val - 2 ^ r, by omega⟩
      have hemb : cspExactSpfEmb m r j =
          cspExactLoadfEmb m r (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩) :=
        cspExactSpfEmb_of_ge m r j hj
      rw [hemb]
      have hlt : (cspExactLoadfEmb m r (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val <
          loadfExactQubits m r := (leBTarg m r k _).isLt
      have hw_eq : (⟨(cspExactLoadfEmb m r (leBTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val, hlt⟩ :
          Fin (loadfExactQubits m r)) = leBTarg m r k ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
      rw [mkCspExactState, dite_eq_left hlt, hw_eq, mkLoadfExactState_B0]
      by_cases hk : k.val < 2 ^ r - 1
      · rw [dite_eq_left hk]
        have hj_eq : j = spfAWire r (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2 := by
          apply Fin.ext
          rw [spfAWire_val_eq_treeIdx, treeIdx_treeNodeOfIdx]
          dsimp only [k]; omega
        rw [hj_eq, mkSpfState_A]
      · rw [dite_eq_right hk]
        refine mkSpfState_other r _ _ j (fun q i => ?_) (fun s p => ?_)
        · intro he; have := spfDWire_lt_two_pow r q i; rw [← he] at this; omega
        · intro he
          have hv := congrArg Fin.val he
          rw [spfAWire_val_eq_treeIdx] at hv
          have hlt' := treeIdx_lt r s p
          dsimp only [k] at hk; omega
  · rw [embedState_apply_not_mem _ _ _ _ hhit]
    have hw : w.val < loadfExactQubits m r := by
      by_contra hge; push Not at hge
      have hlt : w.val - loadfExactQubits m r < 2 ^ r := by
        have := w.isLt; simp only [cspExactQubits] at this; omega
      apply hhit
      refine ⟨⟨w.val - loadfExactQubits m r, by rw [Nat.pow_succ]; omega⟩, Fin.ext ?_⟩
      rw [cspExactSpfEmb_val_of_lt m r _ hlt]; dsimp only; omega
    simp only [mkCspExactState, hw, ↓reduceDIte, mkLoadfExactState_apply]
    by_cases hb : w.val / copySwapQubits m < 2 ^ r
    · simp [hb]
    · simp only [hb, ↓reduceDIte]
      by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
      · simp [mkCopySwapState_apply, hlt]
      · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
        by_cases hp0 : w.val % copySwapQubits m - (2 ^ m - 1) = 0
        · exfalso; apply hhit
          have hblt : w.val / copySwapQubits m < 2 * 2 ^ r :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
          have hlt2 : w.val / copySwapQubits m < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
          refine ⟨⟨w.val / copySwapQubits m, hlt2⟩, Fin.ext ?_⟩
          rw [congrArg Fin.val (cspExactSpfEmb_of_ge m r ⟨w.val / copySwapQubits m, hlt2⟩ hb)]
          change (2 ^ r + (w.val / copySwapQubits m - 2 ^ r)) * copySwapQubits m +
            (2 ^ m - 1 + 0) = w.val
          have hdm := Nat.div_add_mod w.val (copySwapQubits m)
          have hsub : 2 ^ r + (w.val / copySwapQubits m - 2 ^ r) = w.val / copySwapQubits m := by
            omega
          rw [hsub]; rw [mul_comm] at hdm; omega
        · simp [hp0]

private theorem embedKet_cspExactFlagEmb (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (b0 : Fin (2 ^ r) → Bool) (a : (s : Fin r) → Fin (2 ^ s.val) → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspExactFlagEmb m r)
      (mkCspExactState m r d e (fun _ => false) b0 dirty)
      (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false) a)) =
    ket (mkCspExactState m r d e
      (fun k => if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2
        else false) b0 dirty) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ j : Fin (2 ^ (r + 1)), cspExactFlagEmb m r j = w
  · rcases hhit with ⟨j, rfl⟩
    rw [embedState_apply_emb]
    by_cases hj : j.val < 2 ^ r
    · have hval := cspExactFlagEmb_val_of_lt m r j hj
      have hge : ¬((cspExactFlagEmb m r j).val < loadfExactQubits m r) := by rw [hval]; omega
      rw [mkCspExactState, dite_eq_right hge]
      have heq : (⟨(cspExactFlagEmb m r j).val - loadfExactQubits m r, by
          have hlt2 : (cspExactFlagEmb m r j).val < loadfExactQubits m r + 2 ^ r :=
            (cspExactFlagEmb m r j).isLt
          have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega⟩ : Fin (2 ^ (r + 1))) = j := Fin.ext (by dsimp only; rw [hval]; omega)
      rw [heq]
      by_cases hD : ∃ (q : Fin r) (k : Fin (2 ^ spfCopyExp r q)), j = spfDWire r q k
      · rcases hD with ⟨q, k, rfl⟩; simp only [mkSpfState_D]
      · have hNA : ¬∃ (s : Fin r) (p : Fin (2 ^ s.val)), j = spfAWire r s p := by
          rintro ⟨s, p, rfl⟩
          have hv := spfAWire_val_eq_treeIdx r s p; omega
        rw [mkSpfState_other r _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hNA ⟨s, p, h⟩),
          mkSpfState_other r _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hNA ⟨s, p, h⟩)]
    · have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
      let k : Fin (2 ^ r) := ⟨j.val - 2 ^ r, by omega⟩
      have hemb : cspExactFlagEmb m r j =
          cspExactLoadfEmb m r (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩) :=
        cspExactFlagEmb_of_ge m r j hj
      rw [hemb]
      have hlt : (cspExactLoadfEmb m r (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val <
          loadfExactQubits m r := (leFTarg m r k _).isLt
      have hw_eq : (⟨(cspExactLoadfEmb m r (leFTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val, hlt⟩ :
          Fin (loadfExactQubits m r)) = leFTarg m r k ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
      rw [mkCspExactState, dite_eq_left hlt, hw_eq, mkLoadfExactState_F0]
      by_cases hk : k.val < 2 ^ r - 1
      · rw [dite_eq_left hk]
        have hj_eq : j = spfAWire r (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2 := by
          apply Fin.ext
          rw [spfAWire_val_eq_treeIdx, treeIdx_treeNodeOfIdx]
          dsimp only [k]; omega
        rw [hj_eq, mkSpfState_A]
      · rw [dite_eq_right hk]
        refine mkSpfState_other r _ _ j (fun q i => ?_) (fun s p => ?_)
        · intro he; have := spfDWire_lt_two_pow r q i; rw [← he] at this; omega
        · intro he
          have hv := congrArg Fin.val he
          rw [spfAWire_val_eq_treeIdx] at hv
          have hlt' := treeIdx_lt r s p
          dsimp only [k] at hk; omega
  · rw [embedState_apply_not_mem _ _ _ _ hhit]
    have hw : w.val < loadfExactQubits m r := by
      by_contra hge; push Not at hge
      have hlt : w.val - loadfExactQubits m r < 2 ^ r := by
        have := w.isLt; simp only [cspExactQubits] at this; omega
      apply hhit
      refine ⟨⟨w.val - loadfExactQubits m r, by rw [Nat.pow_succ]; omega⟩, Fin.ext ?_⟩
      rw [cspExactFlagEmb_val_of_lt m r _ hlt]; dsimp only; omega
    simp only [mkCspExactState, hw, ↓reduceDIte, mkLoadfExactState_apply]
    by_cases hb : w.val / copySwapQubits m < 2 ^ r
    · simp only [hb, ↓reduceDIte]
      by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
      · simp [mkCopySwapState_apply, hlt]
      · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
        by_cases hp0 : w.val % copySwapQubits m - (2 ^ m - 1) = 0
        · exfalso; apply hhit
          have hlt2 : 2 ^ r + w.val / copySwapQubits m < 2 ^ (r + 1) := by
            rw [Nat.pow_succ]; omega
          refine ⟨⟨2 ^ r + w.val / copySwapQubits m, hlt2⟩, Fin.ext ?_⟩
          have hge_r : ¬(2 ^ r + w.val / copySwapQubits m < 2 ^ r) :=
            Nat.not_lt.mpr (Nat.le_add_right _ _)
          rw [congrArg Fin.val (cspExactFlagEmb_of_ge m r ⟨2 ^ r + w.val / copySwapQubits m, hlt2⟩
            hge_r)]
          change (2 ^ r + w.val / copySwapQubits m - 2 ^ r) * copySwapQubits m +
            (2 ^ m - 1 + 0) = w.val
          have hdm := Nat.div_add_mod w.val (copySwapQubits m)
          have hsub : 2 ^ r + w.val / copySwapQubits m - 2 ^ r = w.val / copySwapQubits m := by
            omega
          rw [hsub]; rw [mul_comm] at hdm; omega
        · simp [hp0]
    · simp [hb]

/-- **Exact Action of `cspExactCircuit` (Section 3.3, Appendix A.5, Appendix C)**:
On `|d⟩_D |0^r⟩_E |dirty⟩_{B₁} |0⟩`, prepares
`∑_e (∏_{s < r} treeAmp (params d (treeIdx r s (p_s(e)))) (e s)) • |d⟩_D |e⟩_E |dirty⟩_{B₁} |0⟩`
with ZERO error, restoring all clean ancillas to `|0⟩` and preserving all dirty qubits `dirty`
identically! -/
theorem eval_cspExactCircuit_ket (m r : ℕ)
    (params : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ)
    (d : Fin m → Bool) (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cspExactCircuit m r params).eval
      (ket (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false) dirty)) =
    ∑ e : Fin r → Bool,
      (∏ s : Fin r,
        treeAmp (params ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
          (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))) (e s)) •
      ket (mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty) := by
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  let fAll : Fin (2 ^ r) → Bool := fun k => decide (k.val < 2 ^ r - 1)
  let ampK (k : Fin (2 ^ r)) (b : Bool) : ℂ := treeAmp (params p0 k) b
  let ampNode (s : Fin r) (p : Fin (2 ^ s.val)) (b : Bool) : ℂ := ampK (treeIdx r s p) b
  -- Step 1: flip `F_0` on `k < 2^r - 1`.
  have hS1 : (cspExactFlipF0 m r).eval
      (ket (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false) dirty)) =
      ket (mkCspExactState m r d (fun _ => false) fAll (fun _ => false) dirty) := by
    rw [eval_cspExactFlipF0_ket]
    congr 2; funext k; simp [fAll]
  -- Step 2: forward `CLOADF`.
  have hS2 : ((cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)).eval
      (ket (mkCspExactState m r d (fun _ => false) fAll (fun _ => false) dirty)) =
      ∑ y : Fin (2 ^ r) → Bool,
        (∏ k : Fin (2 ^ r),
          if fAll k then ampK k (y k) else if y k = false then 1 else 0) •
        ket (mkCspExactState m r d (fun _ => false) fAll y dirty) := by
    rw [← embedKet_cspExactLoadfEmb m r d (fun _ => false) fAll (fun _ => false) fAll
      (fun _ => false) dirty,
      SpacetimeCircuit.eval_mapWires_embedKet, eval_cloadfExactCircuit_ket, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, embedKet_cspExactLoadfEmb]
    rfl
  -- Step 3: flip `F_0` back to `false` and rewrite sum over `y` as sum over tree-node assignments.
  let yOfA (a : (s : Fin r) → Fin (2 ^ s.val) → Bool) : Fin (2 ^ r) → Bool := fun k =>
    if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2 else false
  have hS3 : (cspExactFlipF0 m r).eval
      (∑ y : Fin (2 ^ r) → Bool,
        (∏ k : Fin (2 ^ r),
          if fAll k then ampK k (y k) else if y k = false then 1 else 0) •
        ket (mkCspExactState m r d (fun _ => false) fAll y dirty)) =
      embedKet (cspExactSpfEmb m r)
        (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false) dirty)
        (∑ a : (s : Fin r) → Fin (2 ^ s.val) → Bool,
          (∏ s : Fin r, ∏ p : Fin (2 ^ s.val), ampNode s p (a s p)) •
          ket (mkSpfState r (fun _ _ => false) a)) := by
    rw [map_sum, map_sum]
    have hflipAll : (fun k : Fin (2 ^ r) => if k.val < 2 ^ r - 1 then !fAll k else fAll k) =
        fun _ => false := by
      funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fAll, hk]
    have hzeroD : (fun (q : Fin r) (k : Fin (2 ^ spfCopyExp r q)) =>
        if k.val = 0 then (fun _ : Fin r => false) q else false) = fun _ _ => false := by
      funext q k; simp
    simp_rw [map_smul, eval_cspExactFlipF0_ket, hflipAll, ← hzeroD, embedKet_cspExactSpfEmb]
    let S : Finset (Fin (2 ^ r) → Bool) :=
      Finset.univ.filter fun y => y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ = false
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let aOfY (y : Fin (2 ^ r) → Bool) : (s : Fin r) → Fin (2 ^ s.val) → Bool :=
        fun s p => y (treeIdx r s p)
      refine Finset.sum_nbij' aOfY yOfA ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _; simp [S, yOfA]
      · intro y hy
        have hlast := (Finset.mem_filter.mp hy).2
        funext k
        by_cases hk : k.val < 2 ^ r - 1
        · simp [yOfA, aOfY, hk, treeIdx_treeNodeOfIdx]
        · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
            apply Fin.ext; dsimp only; have := k.isLt; omega
          simp [yOfA, hkeq, hlast]
      · intro a _
        funext s p
        simp only [aOfY, yOfA, treeIdx_lt, ↓reduceDIte]
        exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => a x.1 x.2)
          (treeNodeOfIdx_treeIdx r s p)
      · intro y hy
        have hlast := (Finset.mem_filter.mp hy).2
        congr 1
        · let T : Finset (Fin (2 ^ r)) := Finset.univ.filter fun k => k.val < 2 ^ r - 1
          rw [← Finset.prod_subset (Finset.subset_univ T)]
          · have hsig : (∏ s : Fin r, ∏ p : Fin (2 ^ s.val), ampNode s p (aOfY y s p)) =
                ∏ sp : (s : Fin r) × Fin (2 ^ s.val), ampNode sp.1 sp.2 (aOfY y sp.1 sp.2) :=
              (Fintype.prod_sigma (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
                ampNode sp.1 sp.2 (aOfY y sp.1 sp.2))).symm
            rw [hsig]
            refine Finset.prod_bij (fun k hk => treeNodeOfIdx r k (Finset.mem_filter.mp hk).2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := treeIdx_treeNodeOfIdx r k₁ (Finset.mem_filter.mp hk₁).2
              have h2 := treeIdx_treeNodeOfIdx r k₂ (Finset.mem_filter.mp hk₂).2
              rw [← h1, ← h2, heq]
            · intro sp _
              exact ⟨treeIdx r sp.1 sp.2, by simp [T, treeIdx_lt],
                treeNodeOfIdx_treeIdx r sp.1 sp.2⟩
            · intro k hk
              have hlt : k.val < 2 ^ r - 1 := (Finset.mem_filter.mp hk).2
              simp [fAll, hlt, ampNode, aOfY, treeIdx_treeNodeOfIdx]
          · intro k _ hnot
            have hge : ¬(k.val < 2 ^ r - 1) := by simpa [T] using hnot
            have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [fAll, hkeq, hlast]
        · congr 2; funext k
          by_cases hk : k.val < 2 ^ r - 1
          · simp [aOfY, hk, treeIdx_treeNodeOfIdx]
          · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [hkeq, hlast]
    · intro y _ hnot
      have hne : y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ ≠ false := by
        simpa [S] using hnot
      have h0 : (∏ k : Fin (2 ^ r),
          if fAll k then ampK k (y k) else if y k = false then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩)
          (by simp [fAll, hne])
      rw [h0, zero_smul]
  -- Step 4: `SPF` on `(E, B_0)` via `eval_spfCircuit_productState`!
  -- Step 5--9 per branch `e : Fin r → Bool`!
  let fOn (e : Fin r → Bool) : Fin (2 ^ r) → Bool := fun k =>
    if hk : k.val < 2 ^ r - 1 then
      let sp := treeNodeOfIdx r k hk
      decide (sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt))
    else false
  let fOff (e : Fin r → Bool) : Fin (2 ^ r) → Bool := fun k =>
    if hk : k.val < 2 ^ r - 1 then
      let sp := treeNodeOfIdx r k hk
      decide (sp.2 ≠ prefixValFin r e sp.1.val (le_of_lt sp.1.isLt))
    else false
  have hbranch (e : Fin r → Bool) :
      ((flagCircuitInv r).mapWires (cspExactFlagEmb m r)).eval
        ((cspExactFlipF0 m r).eval
          (((cloadfExactCircuitInv m r params).mapWires (cspExactLoadfEmb m r)).eval
            ((cspExactFlipF0 m r).eval
              (((flagCircuit r).mapWires (cspExactFlagEmb m r)).eval
                (embedKet (cspExactSpfEmb m r)
                  (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false) dirty)
                  (∑ b : (s : Fin r) → Fin (2 ^ s.val) → Bool,
                    (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
                      if p = prefixValFin r e s.val (le_of_lt s.isLt) then
                        if b s p = false then 1 else 0
                      else ampNode s p (b s p)) •
                    ket (mkSpfState r (fun q k => if k.val = 0 then e q else false) b))))))) =
      ket (mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty) := by
    -- Step 5: `flagCircuit r` sets `F_0` to `fOn e` on each basis term `b`.
    have h5 : ((flagCircuit r).mapWires (cspExactFlagEmb m r)).eval
        (embedKet (cspExactSpfEmb m r)
          (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false) dirty)
          (∑ b : (s : Fin r) → Fin (2 ^ s.val) → Bool,
            (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
              if p = prefixValFin r e s.val (le_of_lt s.isLt) then
                if b s p = false then 1 else 0
              else ampNode s p (b s p)) •
            ket (mkSpfState r (fun q k => if k.val = 0 then e q else false) b))) =
        ∑ b : (s : Fin r) → Fin (2 ^ s.val) → Bool,
          (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
            if p = prefixValFin r e s.val (le_of_lt s.isLt) then
              if b s p = false then 1 else 0
            else ampNode s p (b s p)) •
          ket (mkCspExactState m r d e (fOn e) (yOfA b) dirty) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, embedKet_cspExactSpfEmb]
      congr 1
      have hpre : ket (mkCspExactState m r d e (fun _ => false) (yOfA b) dirty) =
          embedKet (cspExactFlagEmb m r)
            (mkCspExactState m r d e (fun _ => false) (yOfA b) dirty)
            (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false)
              (fun _ _ => false))) := by
        rw [embedKet_cspExactFlagEmb]; congr 2; funext k; simp
      rw [hpre, SpacetimeCircuit.eval_mapWires_embedKet, eval_flagCircuit_ket,
        embedKet_cspExactFlagEmb]
    -- Step 6: `cspExactFlipF0` flips `fOn e` to `fOff e`, matching forward `CLOADF(fOff e) |0⟩`!
    have h6 : (cspExactFlipF0 m r).eval
        (∑ b : (s : Fin r) → Fin (2 ^ s.val) → Bool,
          (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
            if p = prefixValFin r e s.val (le_of_lt s.isLt) then
              if b s p = false then 1 else 0
            else ampNode s p (b s p)) •
          ket (mkCspExactState m r d e (fOn e) (yOfA b) dirty)) =
        ((cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)).eval
          (ket (mkCspExactState m r d e (fOff e) (fun _ => false) dirty)) := by
      rw [← embedKet_cspExactLoadfEmb m r d e (fOff e) (fun _ => false) (fOff e) (fun _ => false)
        dirty, SpacetimeCircuit.eval_mapWires_embedKet, eval_cloadfExactCircuit_ket, map_sum,
        map_sum]
      have hflipOn : (fun k : Fin (2 ^ r) => if k.val < 2 ^ r - 1 then !(fOn e k) else fOn e k) =
          fOff e := by
        funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fOn, fOff, hk]
      simp_rw [map_smul, eval_cspExactFlipF0_ket, hflipOn, embedKet_cspExactLoadfEmb]
      symm
      let S : Finset (Fin (2 ^ r) → Bool) :=
        Finset.univ.filter fun y => y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ = false
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · let aOfY (y : Fin (2 ^ r) → Bool) : (s : Fin r) → Fin (2 ^ s.val) → Bool :=
          fun s p => y (treeIdx r s p)
        refine Finset.sum_nbij' aOfY yOfA ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _; simp [S, yOfA]
        · intro y hy
          have hlast := (Finset.mem_filter.mp hy).2
          funext k
          by_cases hk : k.val < 2 ^ r - 1
          · simp [yOfA, aOfY, hk, treeIdx_treeNodeOfIdx]
          · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [yOfA, hkeq, hlast]
        · intro b _
          funext s p
          simp only [aOfY, yOfA, treeIdx_lt, ↓reduceDIte]
          exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => b x.1 x.2)
            (treeNodeOfIdx_treeIdx r s p)
        · intro y hy
          have hlast := (Finset.mem_filter.mp hy).2
          congr 1
          · let T : Finset (Fin (2 ^ r)) := Finset.univ.filter fun k => k.val < 2 ^ r - 1
            rw [← Finset.prod_subset (Finset.subset_univ T)]
            · have hsig : (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
                  if p = prefixValFin r e s.val (le_of_lt s.isLt) then
                    if aOfY y s p = false then 1 else 0
                  else ampNode s p (aOfY y s p)) =
                  ∏ sp : (s : Fin r) × Fin (2 ^ s.val),
                    if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then
                      if aOfY y sp.1 sp.2 = false then 1 else 0
                    else ampNode sp.1 sp.2 (aOfY y sp.1 sp.2) :=
                (Fintype.prod_sigma (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
                  if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then
                    if aOfY y sp.1 sp.2 = false then 1 else 0
                  else ampNode sp.1 sp.2 (aOfY y sp.1 sp.2))).symm
              rw [hsig]
              refine Finset.prod_bij (fun k hk => treeNodeOfIdx r k (Finset.mem_filter.mp hk).2)
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro k₁ hk₁ k₂ hk₂ heq
                have h1 := treeIdx_treeNodeOfIdx r k₁ (Finset.mem_filter.mp hk₁).2
                have h2 := treeIdx_treeNodeOfIdx r k₂ (Finset.mem_filter.mp hk₂).2
                rw [← h1, ← h2, heq]
              · intro sp _
                exact ⟨treeIdx r sp.1 sp.2, by simp [T, treeIdx_lt],
                  treeNodeOfIdx_treeIdx r sp.1 sp.2⟩
              · intro k hk
                have hlt : k.val < 2 ^ r - 1 := (Finset.mem_filter.mp hk).2
                simp only [hlt, ↓reduceDIte, fOff, ampNode, aOfY, treeIdx_treeNodeOfIdx]
                by_cases hpeq : (treeNodeOfIdx r k hlt).2 =
                    prefixValFin r e (treeNodeOfIdx r k hlt).1.val
                      (le_of_lt (treeNodeOfIdx r k hlt).1.isLt)
                · simp [hpeq]
                · simp [hpeq, ampK, treeAmp_eq, p0]
            · intro k _ hnot
              have hge : ¬(k.val < 2 ^ r - 1) := by simpa [T] using hnot
              have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
                apply Fin.ext; dsimp only; have := k.isLt; omega
              simp [fOff, hkeq, hlast]
          · congr 2; funext k
            by_cases hk : k.val < 2 ^ r - 1
            · simp [yOfA, aOfY, hk, treeIdx_treeNodeOfIdx]
            · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
                apply Fin.ext; dsimp only; have := k.isLt; omega
              simp [yOfA, hkeq, hlast]
      · intro y _ hnot
        have hne : y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ ≠ false := by
          simpa [S] using hnot
        have h0 : (∏ k : Fin (2 ^ r),
            if fOff e k then
              let par := params p0 k
              if y k then Complex.exp (Complex.I * (par.2.2 : ℂ)) * (Real.sin (par.1 / 2) : ℂ)
              else Complex.exp (Complex.I * (par.2.1 : ℂ)) * (Real.cos (par.1 / 2) : ℂ)
            else if y k = false then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩)
            (by simp [fOff, hne])
        rw [h0, zero_smul]
    -- Step 7: `CLOADF†` cancels `CLOADF` identically!
    have h7 : ((cloadfExactCircuitInv m r params).mapWires (cspExactLoadfEmb m r)).eval
        (((cloadfExactCircuit m r params).mapWires (cspExactLoadfEmb m r)).eval
          (ket (mkCspExactState m r d e (fOff e) (fun _ => false) dirty))) =
        ket (mkCspExactState m r d e (fOff e) (fun _ => false) dirty) := by
      have hk := (embedKet_cspExactLoadfEmb m r d e (fOff e) (fun _ => false) (fOff e)
        (fun _ => false) dirty).symm
      conv_lhs => rw [hk]
      rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
        eval_cloadfExactCircuitInv_cloadfExactCircuit, ← hk]
    -- Step 8: `cspExactFlipF0` flips `fOff e` back to `fOn e`.
    have h8 : (cspExactFlipF0 m r).eval
        (ket (mkCspExactState m r d e (fOff e) (fun _ => false) dirty)) =
        ket (mkCspExactState m r d e (fOn e) (fun _ => false) dirty) := by
      rw [eval_cspExactFlipF0_ket]
      congr 2; funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fOff, fOn, hk]
    -- Step 9: `flagCircuitInv r` resets `fOn e` to `false`!
    have h9 : ((flagCircuitInv r).mapWires (cspExactFlagEmb m r)).eval
        (ket (mkCspExactState m r d e (fOn e) (fun _ => false) dirty)) =
        ket (mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty) := by
      have hpre : ket (mkCspExactState m r d e (fOn e) (fun _ => false) dirty) =
          embedKet (cspExactFlagEmb m r)
            (mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty)
            ((flagCircuit r).eval
              (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false)
                (fun _ _ => false)))) := by
        rw [eval_flagCircuit_ket, embedKet_cspExactFlagEmb]
      rw [hpre, SpacetimeCircuit.eval_mapWires_embedKet, eval_flagCircuitInv_flagCircuit,
        embedKet_cspExactFlagEmb]
      congr 2; funext k; simp
    rw [h5, h6, h7, h8, h9]
  -- Assemble all 9 steps!
  simp only [cspExactCircuit, SpacetimeCircuit.eval_append]
  rw [hS1, hS2, hS3, SpacetimeCircuit.eval_mapWires_embedKet, eval_spfCircuit_productState,
    map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [map_smul]
  rw [hbranch e]

end

end Papers.arxiv_2303_02131

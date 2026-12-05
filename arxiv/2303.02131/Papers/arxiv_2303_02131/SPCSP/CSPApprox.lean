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

public import Papers.arxiv_2303_02131.SPCSP.CSPExact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Approximate Conditional State Preparation (`CSP`) over `{H, S, T, CNOT}` (Section 3.3, App. A.5)

This file constructs the approximate conditional state preparation circuit
`cspApproxCircuit m r L ops` over the discrete fault-tolerant gate set `{H, S, T, CNOT}`
(`gateSetHSTCNOT`).

Each tree node `(s, p)` uses `laBTarg` (wire 0 = synthesis ancilla `|0⟩_anc`) and `laSTarg`
(wire 1 = target qubit) with `synthOpsToCircuit` of length `≤ L`. `SPF` acts on `(E, S_0)`,
`FLAG` marks the unique path on `F_0`, and the adjoint `CLOADF†` uncomputes **all off-path**
node pairs `(B_0(k), S_0(k))` back to `|00⟩` **exactly** (zero error!). Only the `r` on-path
synthesis ancillas `B_0(s, p_s(e))` retain approximation error, so by `tree_error_linear_bound`
the total Euclidean state error is at most `r * δ`, while preserving all dirty qubits
`dirtyB, dirtyS` identically!
-/

open Cslib.Quantum

namespace Papers.arxiv_2303_02131

public section

/-! ### 1. Exact Adjoint Cancellation for `cloadfApproxCircuit` -/

private theorem synth2Amp_adjoint_cancel (ops : List SynthOp) (b0 s0 zb zs : Bool) :
    ∑ y : Bool × Bool,
      synth2Amp ops b0 s0 y.1 y.2 * synth2Amp (synthOpsAdjoint ops) y.1 y.2 zb zs =
    if zb = b0 ∧ zs = s0 then 1 else 0 := by
  let x0 : Fin 2 → Bool := fun j => if j.val = 0 then b0 else s0
  let xz : Fin 2 → Bool := fun j => if j.val = 0 then zb else zs
  set ψ := Circuit.eval (synthOpsToCircuit 0 1 (by decide) ops) (ket x0)
  have hexp : ψ = ∑ y : Bool × Bool,
      synth2Amp ops b0 s0 y.1 y.2 • ket (fun j : Fin 2 => if j.val = 0 then y.1 else y.2) := by
    ext z
    change ψ.ofLp z = (∑ y : Bool × Bool,
      synth2Amp ops b0 s0 y.1 y.2 •
        ket (fun j : Fin 2 => if j.val = 0 then y.1 else y.2)).ofLp z
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (z 0, z 1)]
    · have hz : (fun j : Fin 2 => if j.val = 0 then z 0 else z 1) = z := by
        funext j; fin_cases j <;> rfl
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hz,
        ↓reduceIte, mul_one, synth2Amp_eq, ψ, x0]
    · intro y _ hne
      have hne' : z ≠ fun j : Fin 2 => if j.val = 0 then y.1 else y.2 := by
        intro hEq; apply hne; ext
        · simpa using (congrFun hEq 0).symm
        · simpa using (congrFun hEq 1).symm
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hne',
        ↓reduceIte, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcan := synthOpsAdjoint_eval_cancel (0 : Fin 2) (1 : Fin 2) (by decide) ops (ket x0)
  have hval := congrArg (fun v : Qubits 2 => v.ofLp xz) hcan
  conv_lhs at hval => rw [show Circuit.eval (synthOpsToCircuit 0 1 (by decide) ops) (ket x0) = ψ
    from rfl, hexp, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply] at hval
  have hlhs : (∑ y : Bool × Bool, synth2Amp ops b0 s0 y.1 y.2 *
      synth2Amp (synthOpsAdjoint ops) y.1 y.2 zb zs) =
      if xz = x0 then 1 else 0 := hval
  rw [hlhs]
  have hiff : xz = x0 ↔ zb = b0 ∧ zs = s0 := by
    constructor
    · intro h
      exact ⟨by simpa [xz, x0] using congrFun h 0, by simpa [xz, x0] using congrFun h 1⟩
    · rintro ⟨h1, h2⟩; funext j; fin_cases j <;> simp [xz, x0, h1, h2]
  by_cases h : zb = b0 ∧ zs = s0
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- **Exact Adjoint Cancellation of `cloadfApproxCircuit`**:
Running `cloadfApproxCircuit` with `synthOpsAdjoint` immediately after `cloadfApproxCircuit` with
`ops` restores every basis state `mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS` **identically**
(with zero approximation error!). -/
theorem eval_cloadfApproxCircuit_adjoint_cancel (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L)
    (d : Fin m → Bool) (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).eval
      ((cloadfApproxCircuit m r L ops).eval
        (ket (mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS))) =
    ket (mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS) := by
  have hlenAdj : ∀ p k, (synthOpsAdjoint (ops p k)).length ≤ 7 * L := fun p k =>
    (synthOpsAdjoint_length_le _).trans (Nat.mul_le_mul_left 7 (hlen p k))
  rw [eval_cloadfApproxCircuit_ket m r L ops hlen, map_sum]
  simp_rw [map_smul, eval_cloadfApproxCircuit_ket m r (7 * L) _ hlenAdj, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  let z0 : Fin (2 ^ r) → Bool × Bool := fun k => (b0 k, s0 k)
  have hcoeff (z : Fin (2 ^ r) → Bool × Bool) :
      (∑ y : Fin (2 ^ r) → Bool × Bool,
        (∏ k : Fin (2 ^ r),
          if f k then synth2Amp (ops p0 k) (b0 k) (s0 k) (y k).1 (y k).2
          else if (y k).1 = b0 k ∧ (y k).2 = s0 k then 1 else 0) *
        (∏ k : Fin (2 ^ r),
          if f k then synth2Amp (synthOpsAdjoint (ops p0 k)) (y k).1 (y k).2 (z k).1 (z k).2
          else if (z k).1 = (y k).1 ∧ (z k).2 = (y k).2 then 1 else 0)) =
      if z = z0 then 1 else 0 := by
    simp_rw [← Finset.prod_mul_distrib]
    have hps := (Fintype.prod_sum (fun (k : Fin (2 ^ r)) (yk : Bool × Bool) =>
      (if f k then synth2Amp (ops p0 k) (b0 k) (s0 k) yk.1 yk.2
       else if yk.1 = b0 k ∧ yk.2 = s0 k then 1 else 0) *
      (if f k then synth2Amp (synthOpsAdjoint (ops p0 k)) yk.1 yk.2 (z k).1 (z k).2
       else if (z k).1 = yk.1 ∧ (z k).2 = yk.2 then 1 else 0))).symm
    rw [hps]
    have hfac (k : Fin (2 ^ r)) :
        (∑ yk : Bool × Bool,
          (if f k then synth2Amp (ops p0 k) (b0 k) (s0 k) yk.1 yk.2
           else if yk.1 = b0 k ∧ yk.2 = s0 k then 1 else 0) *
          (if f k then synth2Amp (synthOpsAdjoint (ops p0 k)) yk.1 yk.2 (z k).1 (z k).2
           else if (z k).1 = yk.1 ∧ (z k).2 = yk.2 then 1 else 0)) =
        if (z k).1 = b0 k ∧ (z k).2 = s0 k then 1 else 0 := by
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (b0 k, s0 k)]
        · simp [eq_comm]
        · intro yk _ hne
          have hn : ¬(yk.1 = b0 k ∧ yk.2 = s0 k) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp [hn]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [↓reduceIte]
        exact synth2Amp_adjoint_cancel (ops p0 k) (b0 k) (s0 k) (z k).1 (z k).2
    simp_rw [hfac]
    by_cases hz : z = z0
    · subst hz; simp [z0]
    · rw [ite_eq_right hz]
      have hex : ∃ k : Fin (2 ^ r), ¬((z k).1 = b0 k ∧ (z k).2 = s0 k) := by
        by_contra hall; push Not at hall
        exact hz (funext fun k => Prod.ext (hall k).1 (hall k).2)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  have hsum : (∑ z : Fin (2 ^ r) → Bool × Bool,
      ∑ y : Fin (2 ^ r) → Bool × Bool,
        ((∏ k : Fin (2 ^ r),
            if f k then synth2Amp (ops p0 k) (b0 k) (s0 k) (y k).1 (y k).2
            else if (y k).1 = b0 k ∧ (y k).2 = s0 k then 1 else 0) *
          (∏ k : Fin (2 ^ r),
            if f k then synth2Amp (synthOpsAdjoint (ops p0 k)) (y k).1 (y k).2 (z k).1 (z k).2
            else if (z k).1 = (y k).1 ∧ (z k).2 = (y k).2 then 1 else 0)) •
          ket (mkLoadfApproxState m r d f (fun k => (z k).1) (fun k => (z k).2) dirtyB dirtyS)) =
      ∑ z : Fin (2 ^ r) → Bool × Bool,
        (if z = z0 then (1 : ℂ) else 0) •
          ket (mkLoadfApproxState m r d f (fun k => (z k).1) (fun k => (z k).2) dirtyB dirtyS) :=
    Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_smul, hcoeff z]
  rw [hsum, Finset.sum_eq_single z0]
  · simp [z0]
  · intro z _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ### 2. Qubit Layout & Wire Embeddings for Approximate `CSP` -/

/-- Total qubits for approximate `CSP(m, r)`: `loadfApproxQubits m r + 2^r`. -/
@[expose] def cspApproxQubits (m r : ℕ) : ℕ := loadfApproxQubits m r + 2 ^ r

theorem cspApproxQubits_eq (m r : ℕ) : cspApproxQubits m r = loadfApproxQubits m r + 2 ^ r := rfl

theorem cspApproxQubits_le (m r : ℕ) : cspApproxQubits m r ≤ 8 * 2 ^ (m + r) := by
  have h1 := loadfApproxQubits_le m r
  have h2 : 2 ^ r ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [cspApproxQubits]; omega

/-- Embedding of `cloadfApproxCircuit m r` wires into `cspApproxQubits m r`. -/
@[expose] def cspApproxLoadfEmb (m r : ℕ) :
    Fin (loadfApproxQubits m r) ↪ Fin (cspApproxQubits m r) where
  toFun w := ⟨w.val, by simp only [cspApproxQubits]; have := Nat.zero_le (2 ^ r); omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; exact this)

/-- Embedding of `spfCircuit r` wires into `cspApproxQubits m r`:
- `j < 2^r` maps to the `E`-block `[loadfApproxQubits m r, loadfApproxQubits m r + 2^r)`,
- `j ≥ 2^r` maps to target wires `laSTarg m r ⟨j - 2^r, _⟩ 0` (`S_0`, wire 1 of synthesis!). -/
@[expose] def cspApproxSpfEmb (m r : ℕ) :
    Fin (2 ^ (r + 1)) ↪ Fin (cspApproxQubits m r) where
  toFun j :=
    if hj : j.val < 2 ^ r then
      ⟨loadfApproxQubits m r + j.val, by simp only [cspApproxQubits]; omega⟩
    else
      cspApproxLoadfEmb m r
        (laSTarg m r ⟨j.val - 2 ^ r, by
            have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
            omega⟩
          ⟨0, Nat.two_pow_pos m⟩)
  inj' j₁ j₂ h := by
    by_cases h1 : j₁.val < 2 ^ r <;> by_cases h2 : j₂.val < 2 ^ r
    · simp only [h1, h2, ↓reduceDIte] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hlt := (laSTarg m r ⟨j₂.val - 2 ^ r, by
          have hj2 : j₂.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₂.isLt
          omega⟩
        ⟨0, Nat.two_pow_pos m⟩).isLt
      change loadfApproxQubits m r + j₁.val = (laSTarg m r _ _).val at hv; omega
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hlt := (laSTarg m r ⟨j₁.val - 2 ^ r, by
          have hj1 : j₁.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₁.isLt
          omega⟩
        ⟨0, Nat.two_pow_pos m⟩).isLt
      change (laSTarg m r _ _).val = loadfApproxQubits m r + j₂.val at hv; omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hle := (cspApproxLoadfEmb m r).injective h
      have hq : 0 < copySwapQubits m := by
        simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
      have hv : (2 * 2 ^ r + (j₁.val - 2 ^ r)) * copySwapQubits m + (csTargWire m ⟨0, _⟩).val =
          (2 * 2 ^ r + (j₂.val - 2 ^ r)) * copySwapQubits m + (csTargWire m ⟨0, _⟩).val :=
        congrArg Fin.val hle
      have hmul : (2 * 2 ^ r + (j₁.val - 2 ^ r)) * copySwapQubits m =
          (2 * 2 ^ r + (j₂.val - 2 ^ r)) * copySwapQubits m := Nat.add_right_cancel hv
      have heq := Nat.eq_of_mul_eq_mul_right hq hmul
      exact Fin.ext (by omega)

/-- Embedding of `flagCircuit r` wires into `cspApproxQubits m r`:
- `j < 2^r` maps to the `E`-block `[loadfApproxQubits m r, loadfApproxQubits m r + 2^r)`,
- `j ≥ 2^r` maps to flag wires `laFTarg m r ⟨j - 2^r, _⟩ 0` (`F_0`). -/
@[expose] def cspApproxFlagEmb (m r : ℕ) :
    Fin (2 ^ (r + 1)) ↪ Fin (cspApproxQubits m r) where
  toFun j :=
    if hj : j.val < 2 ^ r then
      ⟨loadfApproxQubits m r + j.val, by simp only [cspApproxQubits]; omega⟩
    else
      cspApproxLoadfEmb m r
        (laFTarg m r ⟨j.val - 2 ^ r, by
            have hj2 : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
            omega⟩
          ⟨0, Nat.two_pow_pos m⟩)
  inj' j₁ j₂ h := by
    by_cases h1 : j₁.val < 2 ^ r <;> by_cases h2 : j₂.val < 2 ^ r
    · simp only [h1, h2, ↓reduceDIte] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hlt := (laFTarg m r ⟨j₂.val - 2 ^ r, by
          have hj2 : j₂.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₂.isLt
          omega⟩
        ⟨0, Nat.two_pow_pos m⟩).isLt
      change loadfApproxQubits m r + j₁.val = (laFTarg m r _ _).val at hv; omega
    · exfalso; simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val h
      have hlt := (laFTarg m r ⟨j₁.val - 2 ^ r, by
          have hj1 : j₁.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j₁.isLt
          omega⟩
        ⟨0, Nat.two_pow_pos m⟩).isLt
      change (laFTarg m r _ _).val = loadfApproxQubits m r + j₂.val at hv; omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hle := (cspApproxLoadfEmb m r).injective h
      have hq : 0 < copySwapQubits m := by
        simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
      have hv : (j₁.val - 2 ^ r) * copySwapQubits m + (csTargWire m ⟨0, _⟩).val =
          (j₂.val - 2 ^ r) * copySwapQubits m + (csTargWire m ⟨0, _⟩).val :=
        congrArg Fin.val hle
      have hmul : (j₁.val - 2 ^ r) * copySwapQubits m =
          (j₂.val - 2 ^ r) * copySwapQubits m := Nat.add_right_cancel hv
      have heq := Nat.eq_of_mul_eq_mul_right hq hmul
      exact Fin.ext (by omega)

/-- Control input wire `u : Fin m` (`D` register) in approximate `CSP`. -/
@[expose] def cspApproxDWire (m r : ℕ) (u : Fin m) : Fin (cspApproxQubits m r) :=
  cspApproxLoadfEmb m r (laDWire m r u)

/-- Target output wire `q : Fin r` (`E` register) in approximate `CSP`. -/
@[expose] def cspApproxEWire (m r : ℕ) (q : Fin r) : Fin (cspApproxQubits m r) :=
  cspApproxSpfEmb m r (spfDWire r q ⟨0, Nat.two_pow_pos _⟩)

private theorem cspApproxSpfEmb_val_of_lt (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : j.val < 2 ^ r) :
    (cspApproxSpfEmb m r j).val = loadfApproxQubits m r + j.val := by
  simp [cspApproxSpfEmb, hj]

private theorem cspApproxSpfEmb_of_ge (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : ¬j.val < 2 ^ r) :
    cspApproxSpfEmb m r j = cspApproxLoadfEmb m r
      (laSTarg m r ⟨j.val - 2 ^ r, by
          have : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
          omega⟩ ⟨0, Nat.two_pow_pos m⟩) := by
  simp [cspApproxSpfEmb, hj]

private theorem cspApproxFlagEmb_val_of_lt (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : j.val < 2 ^ r) :
    (cspApproxFlagEmb m r j).val = loadfApproxQubits m r + j.val := by
  simp [cspApproxFlagEmb, hj]

private theorem cspApproxFlagEmb_of_ge (m r : ℕ) (j : Fin (2 ^ (r + 1))) (hj : ¬j.val < 2 ^ r) :
    cspApproxFlagEmb m r j = cspApproxLoadfEmb m r
      (laFTarg m r ⟨j.val - 2 ^ r, by
          have : j.val < 2 * 2 ^ r := by simpa [Nat.pow_succ, mul_comm] using j.isLt
          omega⟩ ⟨0, Nat.two_pow_pos m⟩) := by
  simp [cspApproxFlagEmb, hj]

theorem cspApproxEWire_val (m r : ℕ) (q : Fin r) :
    (cspApproxEWire m r q).val =
      loadfApproxQubits m r + (spfDWire r q ⟨0, Nat.two_pow_pos _⟩).val :=
  cspApproxSpfEmb_val_of_lt m r _ (spfDWire_lt_two_pow r q _)

/-! ### 3. Parallel Flag-Flip Layer & Approximate `CSP` Circuit over `{H, S, T, CNOT}` -/

private noncomputable def x1ApproxSC : SpacetimeCircuit 1 :=
  SpacetimeCircuit.ofCircuit (circuitX 0)
    (fun g hg => arity_pos_of_mem_gateSetHSTCNOT (circuitX_isOver_HSTCNOT 0 g hg))

private def cspApproxFlipEmb (m r : ℕ) (k : Fin (2 ^ r - 1)) :
    Fin 1 ↪ Fin (cspApproxQubits m r) where
  toFun _ := cspApproxLoadfEmb m r (laFTarg m r ⟨k.val, by have := k.isLt; omega⟩
    ⟨0, Nat.two_pow_pos m⟩)
  inj' a b _ := by fin_cases a; fin_cases b; rfl

private theorem cspApproxFlipEmb_disjoint (m r : ℕ) (k₁ k₂ : Fin (2 ^ r - 1)) (hne : k₁ ≠ k₂) :
    Disjoint (Finset.univ.map (cspApproxFlipEmb m r k₁))
      (Finset.univ.map (cspApproxFlipEmb m r k₂)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
  have hle := (cspApproxLoadfEmb m r).injective hEq
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hv : k₂.val * copySwapQubits m + (csTargWire m ⟨0, _⟩).val =
      k₁.val * copySwapQubits m + (csTargWire m ⟨0, _⟩).val := congrArg Fin.val hle
  have hmul : k₂.val * copySwapQubits m = k₁.val * copySwapQubits m := Nat.add_right_cancel hv
  exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hq hmul).symm)

private noncomputable def cspApproxFlipF0 (m r : ℕ) : SpacetimeCircuit (cspApproxQubits m r) :=
  parallelSpacetimeTight 4
    (fun k => x1ApproxSC.mapWires (cspApproxFlipEmb m r k))
    (fun k => Finset.univ.map (cspApproxFlipEmb m r k))
    (fun k => wires_mapWires_mem (cspApproxFlipEmb m r k) x1ApproxSC)
    (cspApproxFlipEmb_disjoint m r)

/-- **Approximate Conditional State Preparation Circuit (`CSP(m, r)`, Section 3.3 / App. A.5)**
over the discrete fault-tolerant gate set `{H, S, T, CNOT}` (`gateSetHSTCNOT`). -/
noncomputable def cspApproxCircuit (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    SpacetimeCircuit (cspApproxQubits m r) :=
  let flip := cspApproxFlipF0 m r
  let fwd := (cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)
  let inv := (cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).mapWires
    (cspApproxLoadfEmb m r)
  let spf := (spfCircuit r).mapWires (cspApproxSpfEmb m r)
  let flg := (flagCircuit r).mapWires (cspApproxFlagEmb m r)
  let flgI := (flagCircuitInv r).mapWires (cspApproxFlagEmb m r)
  (((((((flip.append fwd).append flip).append spf).append flg).append flip).append inv).append
    flip).append flgI

theorem depth_cspApproxCircuit_le (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    (cspApproxCircuit m r L ops).depth ≤ 112 * m + 224 * r + 480 * L + 32 := by
  simp only [cspApproxCircuit, SpacetimeCircuit.depth_append, SpacetimeCircuit.depth_mapWires,
    cspApproxFlipF0, depth_parallelSpacetimeTight, depth_cloadfApproxCircuit, depth_spfCircuit]
  have hf := depth_flagCircuit_le r
  have hfi := depth_flagCircuitInv_le r
  omega

theorem isOver_cspApproxCircuit_HSTCNOT (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    (cspApproxCircuit m r L ops).IsOver gateSetHSTCNOT := by
  have hX : x1ApproxSC.IsOver gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_ofCircuit _ _ (circuitX_isOver_HSTCNOT 0)
  have hflip : (cspApproxFlipF0 m r).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetimeTight _ _ _ _ _ fun _ => SpacetimeCircuit.isOver_mapWires _ hX
  have hfwd : ((cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)).IsOver
      gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_cloadfApproxCircuit_HSTCNOT m r L ops)
  have hinv : ((cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).mapWires
      (cspApproxLoadfEmb m r)).IsOver gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_mapWires _
      (isOver_cloadfApproxCircuit_HSTCNOT m r (7 * L) (fun p k => synthOpsAdjoint (ops p k)))
  have hspf : ((spfCircuit r).mapWires (cspApproxSpfEmb m r)).IsOver gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_spfCircuit_HSTCNOT r)
  have hflg : ((flagCircuit r).mapWires (cspApproxFlagEmb m r)).IsOver gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_flagCircuit_HSTCNOT r)
  have hflgI : ((flagCircuitInv r).mapWires (cspApproxFlagEmb m r)).IsOver gateSetHSTCNOT :=
    SpacetimeCircuit.isOver_mapWires _ (isOver_flagCircuitInv_HSTCNOT r)
  exact SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
      (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append
        (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append hflip hfwd) hflip) hspf)
      hflg) hflip) hinv) hflip) hflgI

theorem spacetimeAlloc_cspApproxCircuit_le (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L) :
    (cspApproxCircuit m r L ops).spacetimeAlloc ≤
      24 * m * 2 ^ r + (1080 + 1920 * L) * 2 ^ (m + r) + (440 * r + 32) * 2 ^ r := by
  have hlenAdj : ∀ p k, (synthOpsAdjoint (ops p k)).length ≤ 7 * L := fun p k =>
    (synthOpsAdjoint_length_le _).trans (Nat.mul_le_mul_left 7 (hlen p k))
  have hflip : (cspApproxFlipF0 m r).spacetimeAlloc ≤ 4 * 2 ^ r := by
    calc (cspApproxFlipF0 m r).spacetimeAlloc
        ≤ ∑ k : Fin (2 ^ r - 1), (x1ApproxSC.mapWires (cspApproxFlipEmb m r k)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _k : Fin (2 ^ r - 1), 4 := Finset.sum_le_sum fun k _ => by
          rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
          have h := SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits x1ApproxSC
          simpa [x1ApproxSC, SpacetimeCircuit.depth_ofCircuit, circuitX_length] using h
      _ = (2 ^ r - 1) * 4 := by simp
      _ ≤ 4 * 2 ^ r := by omega
  have hfwd : ((cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)).spacetimeAlloc ≤
      12 * m * 2 ^ r + (540 + 240 * L) * 2 ^ (m + r) := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    exact spacetimeAlloc_cloadfApproxCircuit_le m r L ops hlen
  have hinv : ((cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).mapWires
      (cspApproxLoadfEmb m r)).spacetimeAlloc ≤
      12 * m * 2 ^ r + (540 + 1680 * L) * 2 ^ (m + r) := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    have h := spacetimeAlloc_cloadfApproxCircuit_le m r (7 * L)
      (fun p k => synthOpsAdjoint (ops p k)) hlenAdj
    have hring : (540 + 240 * (7 * L)) * 2 ^ (m + r) = (540 + 1680 * L) * 2 ^ (m + r) := by ring
    omega
  have hspf : ((spfCircuit r).mapWires (cspApproxSpfEmb m r)).spacetimeAlloc ≤
      324 * r * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (spfCircuit r).spacetimeAlloc ≤ 162 * r * 2 ^ (r + 1) := spacetimeAlloc_spfCircuit_le r
      _ = 324 * r * 2 ^ r := by rw [Nat.pow_succ]; ring
  have hflg : ((flagCircuit r).mapWires (cspApproxFlagEmb m r)).spacetimeAlloc ≤
      (58 * r + 8) * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (flagCircuit r).spacetimeAlloc ≤ (29 * r + 4) * 2 ^ (r + 1) :=
          spacetimeAlloc_flagCircuit_le r
      _ = (58 * r + 8) * 2 ^ r := by rw [Nat.pow_succ]; ring
  have hflgI : ((flagCircuitInv r).mapWires (cspApproxFlagEmb m r)).spacetimeAlloc ≤
      (58 * r + 8) * 2 ^ r := by
    rw [SpacetimeCircuit.spacetimeAlloc_mapWires]
    calc (flagCircuitInv r).spacetimeAlloc ≤ (29 * r + 4) * 2 ^ (r + 1) :=
          spacetimeAlloc_flagCircuitInv_le r
      _ = (58 * r + 8) * 2 ^ r := by rw [Nat.pow_succ]; ring
  simp only [cspApproxCircuit, SpacetimeCircuit.spacetimeAlloc_append]
  have hlin : (4 * 2 ^ r) + (12 * m * 2 ^ r + (540 + 240 * L) * 2 ^ (m + r)) + (4 * 2 ^ r) +
      (324 * r * 2 ^ r) + ((58 * r + 8) * 2 ^ r) + (4 * 2 ^ r) +
      (12 * m * 2 ^ r + (540 + 1680 * L) * 2 ^ (m + r)) + (4 * 2 ^ r) +
      ((58 * r + 8) * 2 ^ r) =
      24 * m * 2 ^ r + (1080 + 1920 * L) * 2 ^ (m + r) + (440 * r + 32) * 2 ^ r := by ring
  omega

/-! ### 4. Basis-State Semantics & Linear Error Bound for `cspApproxCircuit` -/

/-- Basis state of approximate `CSP(m, r)`:
- `d : Fin m → Bool` on control register `D`,
- `e : Fin r → Bool` on target output register `E`,
- `f, b0, s0 : Fin (2^r) → Bool` on `F_0`, `B_0` (synthesis ancilla), and `S_0` (synthesis target),
- `dirtyB, dirtyS` on dirty qubit blocks `B_1, S_1`,
- all other clean ancillas initialized to `|0⟩`. -/
@[expose] noncomputable def mkCspApproxState (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    Fin (cspApproxQubits m r) → Bool := fun w =>
  if hw : w.val < loadfApproxQubits m r then
    mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS ⟨w.val, hw⟩
  else
    mkSpfState r (fun q k => if k.val = 0 then e q else false) (fun _ _ => false)
      ⟨w.val - loadfApproxQubits m r, by
        have hlt : w.val < loadfApproxQubits m r + 2 ^ r := w.isLt
        have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega⟩

theorem mkCspApproxState_apply (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (cspApproxQubits m r)) :
    mkCspApproxState m r d e f b0 s0 dirtyB dirtyS w =
      if hw : w.val < loadfApproxQubits m r then
        mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS ⟨w.val, hw⟩
      else
        mkSpfState r (fun q k => if k.val = 0 then e q else false) (fun _ _ => false)
          ⟨w.val - loadfApproxQubits m r, by
            have : w.val < loadfApproxQubits m r + 2 ^ r := w.isLt
            have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega⟩ := rfl

/-- On-path synthesis ancilla assignment: places `a s` at the on-path node `(s, p_s(e))` and
`false` at all off-path nodes and at `2^r - 1`. -/
@[expose] def onPathA (r : ℕ) (e a : Fin r → Bool) : Fin (2 ^ r) → Bool := fun k =>
  if hk : k.val < 2 ^ r - 1 then
    let sp := treeNodeOfIdx r k hk
    if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then a sp.1 else false
  else false

theorem onPathA_false (r : ℕ) (e : Fin r → Bool) :
    onPathA r e (fun _ => false) = fun _ => false := by
  funext k; simp [onPathA]

private theorem onPathA_treeIdx (r : ℕ) (e a : Fin r → Bool) (s : Fin r) (p : Fin (2 ^ s.val)) :
    onPathA r e a (treeIdx r s p) =
      if p = prefixValFin r e s.val (le_of_lt s.isLt) then a s else false := by
  simp only [onPathA, treeIdx_lt, ↓reduceDIte]
  exact congrArg (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
    if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then a sp.1 else false)
    (treeNodeOfIdx_treeIdx r s p)

theorem mkCspApproxState_D (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (u : Fin m) :
    mkCspApproxState m r d e f b0 s0 dirtyB dirtyS (cspApproxDWire m r u) = d u := by
  have hval : (laDWire m r u).val = (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val := by
    change 0 * copySwapQubits m + (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val = _; simp
  have hlt : (cspApproxDWire m r u).val < loadfApproxQubits m r := (laDWire m r u).isLt
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hcw := (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).isLt
  have hblk : (laDWire m r u).val < 3 * 2 ^ r * copySwapQubits m := by
    rw [hval]
    have h1 : 1 ≤ 3 * 2 ^ r := by have := Nat.two_pow_pos r; omega
    have h2 : copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdiv : (laDWire m r u).val / copySwapQubits m = 0 := by
    rw [hval]; exact Nat.div_eq_of_lt hcw
  have hmod : (laDWire m r u).val % copySwapQubits m =
      (csAddrWire m u ⟨0, Nat.two_pow_pos _⟩).val := by
    rw [hval]; exact Nat.mod_eq_of_lt hcw
  have hoff : (⟨(laDWire m r u).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csAddrWire m u ⟨0, Nat.two_pow_pos _⟩ :=
    Fin.ext hmod
  have hw_eq : (⟨(cspApproxDWire m r u).val, hlt⟩ : Fin (loadfApproxQubits m r)) =
      laDWire m r u := Fin.ext rfl
  rw [mkCspApproxState, dite_eq_left hlt, hw_eq]
  simp only [mkLoadfApproxState_apply, hblk, ↓reduceDIte, hdiv, hoff, Nat.two_pow_pos r,
    mkCopySwapState_addr, true_and, ↓reduceIte]

theorem mkCspApproxState_E (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (q : Fin r) :
    mkCspApproxState m r d e f b0 s0 dirtyB dirtyS (cspApproxEWire m r q) = e q := by
  have hval := cspApproxEWire_val m r q
  have hge : ¬((cspApproxEWire m r q).val < loadfApproxQubits m r) := by rw [hval]; omega
  rw [mkCspApproxState, dite_eq_right hge]
  have heq : (⟨(cspApproxEWire m r q).val - loadfApproxQubits m r, by
        have hlt2 : (cspApproxEWire m r q).val < loadfApproxQubits m r + 2 ^ r :=
          (cspApproxEWire m r q).isLt
        have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega⟩ : Fin (2 ^ (r + 1))) = spfDWire r q ⟨0, Nat.two_pow_pos _⟩ :=
    Fin.ext (by dsimp only; rw [hval]; omega)
  rw [heq, mkSpfState_D]; simp

private theorem laBlock_lt (m r : ℕ) (b : Fin (3 * 2 ^ r)) (w : Fin (copySwapQubits m)) :
    (laBlockEmb m r b w).val < 3 * 2 ^ r * copySwapQubits m := by
  have hb : b.val + 1 ≤ 3 * 2 ^ r := b.isLt
  have hmul : (b.val + 1) * copySwapQubits m ≤ 3 * 2 ^ r * copySwapQubits m :=
    Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, one_mul] at hmul
  change b.val * copySwapQubits m + w.val < _; have := w.isLt; omega

private theorem mkLoadfApproxState_F0 (m r : ℕ) (d : Fin m → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (k : Fin (2 ^ r)) :
    mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS
      (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩) = f k := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val =
      k.val * copySwapQubits m + (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := rfl
  have hblk : (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val < 3 * 2 ^ r * copySwapQubits m :=
    laBlock_lt m r ⟨k.val, by have := k.isLt; omega⟩ (csTargWire m ⟨0, Nat.two_pow_pos m⟩)
  have hdiv : (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val / copySwapQubits m = k.val :=
    Nat.div_eq_of_lt_le (by rw [hval]; omega)
      (by rw [hval, Nat.add_mul, one_mul]
          have := (csTargWire m ⟨0, Nat.two_pow_pos m⟩).isLt; omega)
  have hmod : (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m =
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (csTargWire m _).isLt]
  have hoff : (⟨(laFTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext hmod
  simp only [mkLoadfApproxState_apply, hblk, ↓reduceDIte, hdiv, hoff, k.isLt,
    mkCopySwapState_targ,
    ↓reduceIte]

private theorem mkLoadfApproxState_B0 (m r : ℕ) (d : Fin m → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (k : Fin (2 ^ r)) :
    mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩) =
      b0 k := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val =
      (2 ^ r + k.val) * copySwapQubits m + (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := rfl
  have hblk : (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val < 3 * 2 ^ r * copySwapQubits m :=
    laBlock_lt m r ⟨2 ^ r + k.val, by have := k.isLt; omega⟩ (csTargWire m ⟨0, Nat.two_pow_pos m⟩)
  have hdiv : (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val / copySwapQubits m = 2 ^ r + k.val :=
    Nat.div_eq_of_lt_le (by rw [hval]; omega)
      (by rw [hval, Nat.add_mul (2 ^ r + k.val) 1, one_mul]
          have := (csTargWire m ⟨0, Nat.two_pow_pos m⟩).isLt; omega)
  have hmod : (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m =
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (csTargWire m _).isLt]
  have hoff : (⟨(laBTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext hmod
  have hn1 : ¬(2 ^ r + k.val < 2 ^ r) := by omega
  have h2 : 2 ^ r + k.val < 2 * 2 ^ r := by have := k.isLt; omega
  simp only [mkLoadfApproxState_apply, hblk, ↓reduceDIte, hdiv, hoff, hn1, h2,
    mkCopySwapState_targ]
  simp

private theorem mkLoadfApproxState_S0 (m r : ℕ) (d : Fin m → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (k : Fin (2 ^ r)) :
    mkLoadfApproxState m r d f b0 s0 dirtyB dirtyS (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩) =
      s0 k := by
  have hq : 0 < copySwapQubits m := by
    simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
  have hval : (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩).val =
      (2 * 2 ^ r + k.val) * copySwapQubits m + (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := rfl
  have hblk : (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩).val < 3 * 2 ^ r * copySwapQubits m :=
    laBlock_lt m r ⟨2 * 2 ^ r + k.val, by have := k.isLt; omega⟩
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩)
  have hdiv : (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩).val / copySwapQubits m = 2 * 2 ^ r + k.val :=
    Nat.div_eq_of_lt_le (by rw [hval]; omega)
      (by rw [hval, Nat.add_mul (2 * 2 ^ r + k.val) 1, one_mul]
          have := (csTargWire m ⟨0, Nat.two_pow_pos m⟩).isLt; omega)
  have hmod : (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m =
      (csTargWire m ⟨0, Nat.two_pow_pos m⟩).val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (csTargWire m _).isLt]
  have hoff : (⟨(laSTarg m r k ⟨0, Nat.two_pow_pos m⟩).val % copySwapQubits m,
      Nat.mod_lt _ hq⟩ : Fin (copySwapQubits m)) = csTargWire m ⟨0, Nat.two_pow_pos m⟩ :=
    Fin.ext hmod
  have hn1 : ¬(2 * 2 ^ r + k.val < 2 ^ r) := by omega
  have hn2 : ¬(2 * 2 ^ r + k.val < 2 * 2 ^ r) := by omega
  simp only [mkLoadfApproxState_apply, hblk, ↓reduceDIte, hdiv, hoff, hn1, hn2,
    mkCopySwapState_targ]
  simp

private theorem embedKet_cspApproxLoadfEmb (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 f' b0' s0' : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspApproxLoadfEmb m r) (mkCspApproxState m r d e f b0 s0 dirtyB dirtyS)
      (ket (mkLoadfApproxState m r d f' b0' s0' dirtyB dirtyS)) =
    ket (mkCspApproxState m r d e f' b0' s0' dirtyB dirtyS) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hw : w.val < loadfApproxQubits m r
  · have heq : w = cspApproxLoadfEmb m r ⟨w.val, hw⟩ := Fin.ext rfl
    rw [heq, embedState_apply_emb]
    have hlt : (cspApproxLoadfEmb m r ⟨w.val, hw⟩).val < loadfApproxQubits m r := hw
    simp only [mkCspApproxState, hlt, ↓reduceDIte]
    rfl
  · have hnot : ¬∃ a : Fin (loadfApproxQubits m r), cspApproxLoadfEmb m r a = w := by
      rintro ⟨a, ha⟩; exact hw (ha ▸ a.isLt)
    rw [embedState_apply_not_mem _ _ _ _ hnot]
    simp [mkCspApproxState, hw]

private theorem eval_cspApproxFlipF0_ket (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cspApproxFlipF0 m r).eval (ket (mkCspApproxState m r d e f b0 s0 dirtyB dirtyS)) =
      ket (mkCspApproxState m r d e (fun k => if k.val < 2 ^ r - 1 then !f k else f k)
        b0 s0 dirtyB dirtyS) := by
  have hev := eval_parallelSpacetimeTight_mapWires_ket 4
    (fun _ : Fin (2 ^ r - 1) => x1ApproxSC) (cspApproxFlipEmb m r) (cspApproxFlipEmb_disjoint m r)
    (fun _ => by simp [x1ApproxSC, SpacetimeCircuit.depth_ofCircuit, circuitX_length])
    (mkCspApproxState m r d e f b0 s0 dirtyB dirtyS)
    (fun k _ => !f ⟨k.val, by have := k.isLt; omega⟩)
    (fun k => by
      simp only [x1ApproxSC, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_ofCircuit]
      rw [circuitX_implementsPerm 0]
      congr 1; funext j; fin_cases j
      have h0 : (mkCspApproxState m r d e f b0 s0 dirtyB dirtyS ∘ cspApproxFlipEmb m r k) 0 =
          f ⟨k.val, by have := k.isLt; omega⟩ := by
        let k' : Fin (2 ^ r) := ⟨k.val, by have := k.isLt; omega⟩
        change mkCspApproxState m r d e f b0 s0 dirtyB dirtyS
          (cspApproxLoadfEmb m r (laFTarg m r k' ⟨0, Nat.two_pow_pos m⟩)) = f k'
        have hlt : (cspApproxLoadfEmb m r (laFTarg m r k' ⟨0, Nat.two_pow_pos m⟩)).val <
            loadfApproxQubits m r := (laFTarg m r k' _).isLt
        simp only [mkCspApproxState, hlt, ↓reduceDIte]
        exact mkLoadfApproxState_F0 m r d f b0 s0 dirtyB dirtyS k'
      change Function.update
        (mkCspApproxState m r d e f b0 s0 dirtyB dirtyS ∘ cspApproxFlipEmb m r k)
        (0 : Fin 1) (!((mkCspApproxState m r d e f b0 s0 dirtyB dirtyS ∘ cspApproxFlipEmb m r k) 0))
        (0 : Fin 1) = _
      rw [Function.update_self, h0])
  rw [cspApproxFlipF0, hev]
  congr 1; funext w
  by_cases hhit : ∃ k : Fin (2 ^ r - 1), ∃ j : Fin 1, cspApproxFlipEmb m r k j = w
  · rw [dite_eq_left hhit]
    have ⟨k, j, hj⟩ := hhit
    have hEq_k : hhit.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (cspApproxFlipEmb_disjoint m r _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hhit.choose_spec.choose_spec⟩)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [hEq_k, ← hj]
    let k' : Fin (2 ^ r) := ⟨k.val, by have := k.isLt; omega⟩
    have hlt : (cspApproxFlipEmb m r k j).val < loadfApproxQubits m r := (laFTarg m r k' _).isLt
    have hw_eq : (⟨(cspApproxFlipEmb m r k j).val, hlt⟩ : Fin (loadfApproxQubits m r)) =
        laFTarg m r k' ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
    rw [mkCspApproxState, dite_eq_left hlt, hw_eq, mkLoadfApproxState_F0]
    simp only [k', k.isLt, ↓reduceIte]
  · rw [dite_eq_right hhit]
    by_cases hw : w.val < loadfApproxQubits m r
    · simp only [mkCspApproxState, hw, ↓reduceDIte, mkLoadfApproxState_apply]
      by_cases hblk : w.val < 3 * 2 ^ r * copySwapQubits m
      · simp only [hblk, ↓reduceDIte]
        by_cases hb1 : w.val / copySwapQubits m < 2 ^ r
        · simp only [hb1, ↓reduceDIte]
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
        · simp [hb1]
      · simp [hblk]
    · simp [mkCspApproxState, hw]

private theorem embedKet_cspApproxSpfEmb (m r : ℕ) (d : Fin m → Bool) (e e' : Fin r → Bool)
    (f b0 : Fin (2 ^ r) → Bool) (a : (s : Fin r) → Fin (2 ^ s.val) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspApproxSpfEmb m r)
      (mkCspApproxState m r d e f b0 (fun _ => false) dirtyB dirtyS)
      (ket (mkSpfState r (fun q k => if k.val = 0 then e' q else false) a)) =
    ket (mkCspApproxState m r d e' f b0
      (fun k => if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2
        else false) dirtyB dirtyS) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ j : Fin (2 ^ (r + 1)), cspApproxSpfEmb m r j = w
  · rcases hhit with ⟨j, rfl⟩
    rw [embedState_apply_emb]
    by_cases hj : j.val < 2 ^ r
    · have hval := cspApproxSpfEmb_val_of_lt m r j hj
      have hge : ¬((cspApproxSpfEmb m r j).val < loadfApproxQubits m r) := by rw [hval]; omega
      rw [mkCspApproxState, dite_eq_right hge]
      have heq : (⟨(cspApproxSpfEmb m r j).val - loadfApproxQubits m r, by
          have hlt2 : (cspApproxSpfEmb m r j).val < loadfApproxQubits m r + 2 ^ r :=
            (cspApproxSpfEmb m r j).isLt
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
      have hemb : cspApproxSpfEmb m r j =
          cspApproxLoadfEmb m r (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩) :=
        cspApproxSpfEmb_of_ge m r j hj
      rw [hemb]
      have hlt : (cspApproxLoadfEmb m r (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val <
          loadfApproxQubits m r := (laSTarg m r k _).isLt
      have hw_eq : (⟨(cspApproxLoadfEmb m r (laSTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val, hlt⟩ :
          Fin (loadfApproxQubits m r)) = laSTarg m r k ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
      rw [mkCspApproxState, dite_eq_left hlt, hw_eq, mkLoadfApproxState_S0]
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
    have hw : w.val < loadfApproxQubits m r := by
      by_contra hge; push Not at hge
      have hlt : w.val - loadfApproxQubits m r < 2 ^ r := by
        have := w.isLt; simp only [cspApproxQubits] at this; omega
      apply hhit
      refine ⟨⟨w.val - loadfApproxQubits m r, by rw [Nat.pow_succ]; omega⟩, Fin.ext ?_⟩
      rw [cspApproxSpfEmb_val_of_lt m r _ hlt]; dsimp only; omega
    simp only [mkCspApproxState, hw, ↓reduceDIte, mkLoadfApproxState_apply]
    by_cases hblk : w.val < 3 * 2 ^ r * copySwapQubits m
    · simp only [hblk, ↓reduceDIte]
      by_cases hb1 : w.val / copySwapQubits m < 2 ^ r
      · simp [hb1]
      · by_cases hb2 : w.val / copySwapQubits m < 2 * 2 ^ r
        · simp [hb1, hb2]
        · simp only [hb1, hb2, ↓reduceDIte]
          by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
          · simp [mkCopySwapState_apply, hlt]
          · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
            by_cases hp0 : w.val % copySwapQubits m - (2 ^ m - 1) = 0
            · exfalso; apply hhit
              have hblt : w.val / copySwapQubits m < 3 * 2 ^ r :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hblk)
              have hlt2 : w.val / copySwapQubits m - 2 ^ r < 2 ^ (r + 1) := by
                rw [Nat.pow_succ]; omega
              refine ⟨⟨w.val / copySwapQubits m - 2 ^ r, hlt2⟩, Fin.ext ?_⟩
              have hnot : ¬(w.val / copySwapQubits m - 2 ^ r < 2 ^ r) := by omega
              rw [congrArg Fin.val (cspApproxSpfEmb_of_ge m r
                ⟨w.val / copySwapQubits m - 2 ^ r, hlt2⟩ hnot)]
              change (2 * 2 ^ r + (w.val / copySwapQubits m - 2 ^ r - 2 ^ r)) * copySwapQubits m +
                (2 ^ m - 1 + 0) = w.val
              have hdm := Nat.div_add_mod w.val (copySwapQubits m)
              have hsub : 2 * 2 ^ r + (w.val / copySwapQubits m - 2 ^ r - 2 ^ r) =
                  w.val / copySwapQubits m := by omega
              rw [hsub]; rw [mul_comm] at hdm; omega
            · simp [hp0]
    · simp [hblk]

private theorem embedKet_cspApproxFlagEmb (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (b0 s0 : Fin (2 ^ r) → Bool) (a : (s : Fin r) → Fin (2 ^ s.val) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspApproxFlagEmb m r)
      (mkCspApproxState m r d e (fun _ => false) b0 s0 dirtyB dirtyS)
      (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false) a)) =
    ket (mkCspApproxState m r d e
      (fun k => if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2
        else false) b0 s0 dirtyB dirtyS) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ j : Fin (2 ^ (r + 1)), cspApproxFlagEmb m r j = w
  · rcases hhit with ⟨j, rfl⟩
    rw [embedState_apply_emb]
    by_cases hj : j.val < 2 ^ r
    · have hval := cspApproxFlagEmb_val_of_lt m r j hj
      have hge : ¬((cspApproxFlagEmb m r j).val < loadfApproxQubits m r) := by rw [hval]; omega
      rw [mkCspApproxState, dite_eq_right hge]
      have heq : (⟨(cspApproxFlagEmb m r j).val - loadfApproxQubits m r, by
          have hlt2 : (cspApproxFlagEmb m r j).val < loadfApproxQubits m r + 2 ^ r :=
            (cspApproxFlagEmb m r j).isLt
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
      have hemb : cspApproxFlagEmb m r j =
          cspApproxLoadfEmb m r (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩) :=
        cspApproxFlagEmb_of_ge m r j hj
      rw [hemb]
      have hlt : (cspApproxLoadfEmb m r (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val <
          loadfApproxQubits m r := (laFTarg m r k _).isLt
      have hw_eq : (⟨(cspApproxLoadfEmb m r (laFTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val, hlt⟩ :
          Fin (loadfApproxQubits m r)) = laFTarg m r k ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
      rw [mkCspApproxState, dite_eq_left hlt, hw_eq, mkLoadfApproxState_F0]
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
    have hw : w.val < loadfApproxQubits m r := by
      by_contra hge; push Not at hge
      have hlt : w.val - loadfApproxQubits m r < 2 ^ r := by
        have := w.isLt; simp only [cspApproxQubits] at this; omega
      apply hhit
      refine ⟨⟨w.val - loadfApproxQubits m r, by rw [Nat.pow_succ]; omega⟩, Fin.ext ?_⟩
      rw [cspApproxFlagEmb_val_of_lt m r _ hlt]; dsimp only; omega
    simp only [mkCspApproxState, hw, ↓reduceDIte, mkLoadfApproxState_apply]
    by_cases hblk : w.val < 3 * 2 ^ r * copySwapQubits m
    · simp only [hblk, ↓reduceDIte]
      by_cases hb1 : w.val / copySwapQubits m < 2 ^ r
      · simp only [hb1, ↓reduceDIte]
        by_cases hlt : w.val % copySwapQubits m < 2 ^ m - 1
        · simp [mkCopySwapState_apply, hlt]
        · simp only [mkCopySwapState_apply, hlt, ↓reduceDIte]
          by_cases hp0 : w.val % copySwapQubits m - (2 ^ m - 1) = 0
          · exfalso; apply hhit
            have hlt2 : 2 ^ r + w.val / copySwapQubits m < 2 ^ (r + 1) := by
              rw [Nat.pow_succ]; omega
            refine ⟨⟨2 ^ r + w.val / copySwapQubits m, hlt2⟩, Fin.ext ?_⟩
            have hnot : ¬(2 ^ r + w.val / copySwapQubits m < 2 ^ r) :=
              Nat.not_lt.mpr (Nat.le_add_right _ _)
            rw [congrArg Fin.val (cspApproxFlagEmb_of_ge m r
              ⟨2 ^ r + w.val / copySwapQubits m, hlt2⟩ hnot)]
            change (2 ^ r + w.val / copySwapQubits m - 2 ^ r) * copySwapQubits m +
              (2 ^ m - 1 + 0) = w.val
            have hdm := Nat.div_add_mod w.val (copySwapQubits m)
            have hsub : 2 ^ r + w.val / copySwapQubits m - 2 ^ r = w.val / copySwapQubits m := by
              omega
            rw [hsub]; rw [mul_comm] at hdm; omega
          · simp [hp0]
      · simp [hb1]
    · simp [hblk]

/-- **Exact State Prepared by `cspApproxCircuit` (Section 3.3 / Appendix A.5)**:
All off-path nodes are uncomputed to `|00⟩` **exactly**, all clean ancillas outside the `r`
on-path synthesis ancillas `B_0(s, p_s(e))` return to `|0⟩`, and all dirty qubits `dirtyB, dirtyS`
are preserved identically! -/
theorem eval_cspApproxCircuit_ket (m r L : ℕ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L)
    (d : Fin m → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    (cspApproxCircuit m r L ops).eval
      (ket (mkCspApproxState m r d (fun _ => false) (fun _ => false) (fun _ => false)
        (fun _ => false) dirtyB dirtyS)) =
    ∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
      (∏ s : Fin r,
        synth2Amp (ops ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
          (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))))
          false false (a s) (e s)) •
      ket (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
        dirtyB dirtyS) := by
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  let fAll : Fin (2 ^ r) → Bool := fun k => decide (k.val < 2 ^ r - 1)
  let vK (k : Fin (2 ^ r)) (yb ys : Bool) : ℂ := synth2Amp (ops p0 k) false false yb ys
  let vNode (s : Fin r) (p : Fin (2 ^ s.val)) (yb ys : Bool) : ℂ := vK (treeIdx r s p) yb ys
  let yOfA (a : (s : Fin r) → Fin (2 ^ s.val) → Bool) : Fin (2 ^ r) → Bool := fun k =>
    if hk : k.val < 2 ^ r - 1 then a (treeNodeOfIdx r k hk).1 (treeNodeOfIdx r k hk).2 else false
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
  -- Step 1: flip `F_0` on `k < 2^r - 1`.
  have hS1 : (cspApproxFlipF0 m r).eval
      (ket (mkCspApproxState m r d (fun _ => false) (fun _ => false) (fun _ => false)
        (fun _ => false) dirtyB dirtyS)) =
      ket (mkCspApproxState m r d (fun _ => false) fAll (fun _ => false)
        (fun _ => false) dirtyB dirtyS) := by
    rw [eval_cspApproxFlipF0_ket]; congr 2; funext k; simp [fAll]
  -- Step 2: forward `CLOADF`.
  have hS2 : ((cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)).eval
      (ket (mkCspApproxState m r d (fun _ => false) fAll (fun _ => false)
        (fun _ => false) dirtyB dirtyS)) =
      ∑ y : Fin (2 ^ r) → Bool × Bool,
        (∏ k : Fin (2 ^ r),
          if fAll k then vK k (y k).1 (y k).2
          else if (y k).1 = false ∧ (y k).2 = false then 1 else 0) •
        ket (mkCspApproxState m r d (fun _ => false) fAll (fun k => (y k).1) (fun k => (y k).2)
          dirtyB dirtyS) := by
    rw [← embedKet_cspApproxLoadfEmb m r d (fun _ => false) fAll (fun _ => false) (fun _ => false)
      fAll (fun _ => false) (fun _ => false) dirtyB dirtyS,
      SpacetimeCircuit.eval_mapWires_embedKet, eval_cloadfApproxCircuit_ket m r L ops hlen, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, embedKet_cspApproxLoadfEmb]
  -- Step 3: flip `F_0` back to `false` and separate `B_0` (`bA`) from `S_0` (`sA`).
  have hS3 : (cspApproxFlipF0 m r).eval
      (∑ y : Fin (2 ^ r) → Bool × Bool,
        (∏ k : Fin (2 ^ r),
          if fAll k then vK k (y k).1 (y k).2
          else if (y k).1 = false ∧ (y k).2 = false then 1 else 0) •
        ket (mkCspApproxState m r d (fun _ => false) fAll (fun k => (y k).1) (fun k => (y k).2)
          dirtyB dirtyS)) =
      ∑ bA : (s : Fin r) → Fin (2 ^ s.val) → Bool,
        embedKet (cspApproxSpfEmb m r)
          (mkCspApproxState m r d (fun _ => false) (fun _ => false) (yOfA bA) (fun _ => false)
            dirtyB dirtyS)
          (∑ sA : (s : Fin r) → Fin (2 ^ s.val) → Bool,
            (∏ s : Fin r, ∏ p : Fin (2 ^ s.val), vNode s p (bA s p) (sA s p)) •
            ket (mkSpfState r (fun _ _ => false) sA)) := by
    rw [map_sum]
    have hflipAll : (fun k : Fin (2 ^ r) => if k.val < 2 ^ r - 1 then !fAll k else fAll k) =
        fun _ => false := by
      funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fAll, hk]
    have hzeroD : (fun (q : Fin r) (k : Fin (2 ^ spfCopyExp r q)) =>
        if k.val = 0 then (fun _ : Fin r => false) q else false) = fun _ _ => false := by
      funext q k; simp
    simp_rw [map_smul, eval_cspApproxFlipF0_ket, hflipAll, map_sum, map_smul, ← hzeroD,
      embedKet_cspApproxSpfEmb]
    rw [← Fintype.sum_prod_type']
    let S : Finset (Fin (2 ^ r) → Bool × Bool) :=
      Finset.univ.filter fun y =>
        y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ = (false, false)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · let toBS (y : Fin (2 ^ r) → Bool × Bool) :
          ((s : Fin r) → Fin (2 ^ s.val) → Bool) × ((s : Fin r) → Fin (2 ^ s.val) → Bool) :=
        (fun s p => (y (treeIdx r s p)).1, fun s p => (y (treeIdx r s p)).2)
      let ofBS (bs : ((s : Fin r) → Fin (2 ^ s.val) → Bool) ×
          ((s : Fin r) → Fin (2 ^ s.val) → Bool)) : Fin (2 ^ r) → Bool × Bool :=
        fun k => (yOfA bs.1 k, yOfA bs.2 k)
      refine Finset.sum_nbij' toBS ofBS ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro bs _; simp [S, ofBS, yOfA]
      · intro y hy
        have hlast := (Finset.mem_filter.mp hy).2
        funext k
        by_cases hk : k.val < 2 ^ r - 1
        · simp [ofBS, toBS, yOfA, hk, treeIdx_treeNodeOfIdx]
        · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
            apply Fin.ext; dsimp only; have := k.isLt; omega
          simp [ofBS, yOfA, hkeq, hlast]
      · intro bs _
        ext s p
        · simp only [toBS, ofBS, yOfA, treeIdx_lt, ↓reduceDIte]
          exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => bs.1 x.1 x.2)
            (treeNodeOfIdx_treeIdx r s p)
        · simp only [toBS, ofBS, yOfA, treeIdx_lt, ↓reduceDIte]
          exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => bs.2 x.1 x.2)
            (treeNodeOfIdx_treeIdx r s p)
      · intro y hy
        have hlast := (Finset.mem_filter.mp hy).2
        congr 1
        · let T : Finset (Fin (2 ^ r)) := Finset.univ.filter fun k => k.val < 2 ^ r - 1
          rw [← Finset.prod_subset (Finset.subset_univ T)]
          · have hsig : (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
                vNode s p ((toBS y).1 s p) ((toBS y).2 s p)) =
                ∏ sp : (s : Fin r) × Fin (2 ^ s.val),
                  vNode sp.1 sp.2 ((toBS y).1 sp.1 sp.2) ((toBS y).2 sp.1 sp.2) :=
              (Fintype.prod_sigma (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
                vNode sp.1 sp.2 ((toBS y).1 sp.1 sp.2) ((toBS y).2 sp.1 sp.2))).symm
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
              simp [fAll, hlt, vNode, toBS, treeIdx_treeNodeOfIdx]
          · intro k _ hnot
            have hge : ¬(k.val < 2 ^ r - 1) := by simpa [T] using hnot
            have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [fAll, hkeq, hlast]
        · congr 2 <;> (funext k; by_cases hk : k.val < 2 ^ r - 1)
          · simp [yOfA, toBS, hk, treeIdx_treeNodeOfIdx]
          · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [yOfA, hkeq, hlast]
          · simp [toBS, hk, treeIdx_treeNodeOfIdx]
          · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
              apply Fin.ext; dsimp only; have := k.isLt; omega
            simp [hkeq, hlast]
    · intro y _ hnot
      have hne : y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ ≠ (false, false) := by
        simpa [S] using hnot
      have hne' : ¬((y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩).1 = false ∧
          (y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩).2 = false) :=
        fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      have h0 : (∏ k : Fin (2 ^ r),
          if fAll k then vK k (y k).1 (y k).2
          else if (y k).1 = false ∧ (y k).2 = false then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩)
          (by simp [fAll, hne'])
      rw [h0, zero_smul]
  -- Step 4: apply `SPF` on `(E, S_0)` and regroup by `(e, a)`!
  have hS4 : ((spfCircuit r).mapWires (cspApproxSpfEmb m r)).eval
      (∑ bA : (s : Fin r) → Fin (2 ^ s.val) → Bool,
        embedKet (cspApproxSpfEmb m r)
          (mkCspApproxState m r d (fun _ => false) (fun _ => false) (yOfA bA) (fun _ => false)
            dirtyB dirtyS)
          (∑ sA : (s : Fin r) → Fin (2 ^ s.val) → Bool,
            (∏ s : Fin r, ∏ p : Fin (2 ^ s.val), vNode s p (bA s p) (sA s p)) •
            ket (mkSpfState r (fun _ _ => false) sA))) =
      ∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
        (∏ s : Fin r, vNode s (prefixValFin r e s.val (le_of_lt s.isLt)) (a s) (e s)) •
        ∑ y : Fin (2 ^ r) → Bool × Bool,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1) (fun k => (y k).2)
            dirtyB dirtyS) := by
    rw [map_sum]
    simp_rw [SpacetimeCircuit.eval_mapWires_embedKet, eval_spfCircuit_productState, map_sum,
      map_smul, map_sum, map_smul, embedKet_cspApproxSpfEmb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    -- Re-index `(bA, sA)` into `(a, y)` along the active path `p_s(e)`.
    let S (a : Fin r → Bool) : Finset (Fin (2 ^ r) → Bool × Bool) :=
      Finset.univ.filter fun y =>
        (y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ = (false, false)) ∧
        (∀ s : Fin r, (y (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))).1 = a s)
    have hRHS_sub (a : Fin r → Bool) :
        (∑ y : Fin (2 ^ r) → Bool × Bool,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1) (fun k => (y k).2)
            dirtyB dirtyS)) =
        ∑ y ∈ S a,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1) (fun k => (y k).2)
            dirtyB dirtyS) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall] at hnot
      rcases hnot with hlast | ⟨s, hs⟩
      · have hn : ¬((y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩).1 = false ∧
            (y ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩).2 = false) :=
          fun ⟨h1, h2⟩ => hlast (Prod.ext h1 h2)
        have h0 : (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩)
            (by simp [fOff, onPathA, hn])
        rw [h0, zero_smul]
      · let k := treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))
        have hlt : k.val < 2 ^ r - 1 := treeIdx_lt r s _
        have hnode := treeNodeOfIdx_treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))
        have hf0 : fOff e k = false := by
          simp only [fOff, hlt, ↓reduceDIte, k]
          exact (congrArg (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
            decide (sp.2 ≠ prefixValFin r e sp.1.val (le_of_lt sp.1.isLt))) hnode).trans (by simp)
        have hoa : onPathA r e a k = a s := by
          simp [k, onPathA_treeIdx]
        have h0 : (∏ k' : Fin (2 ^ r),
            if fOff e k' then vK k' (y k').1 (y k').2
            else if (y k').1 = onPathA r e a k' ∧ (y k').2 = false then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hf0, hoa, k, hs])
        rw [h0, zero_smul]
    simp_rw [hRHS_sub, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type', Finset.sum_sigma']
    let toAY (bs : ((s : Fin r) → Fin (2 ^ s.val) → Bool) ×
        ((s : Fin r) → Fin (2 ^ s.val) → Bool)) :
        (a : Fin r → Bool) × (Fin (2 ^ r) → Bool × Bool) :=
      ⟨fun s => bs.1 s (prefixValFin r e s.val (le_of_lt s.isLt)),
       fun k => (yOfA bs.1 k, yOfA bs.2 k)⟩
    let ofAY (ay : (a : Fin r → Bool) × (Fin (2 ^ r) → Bool × Bool)) :
        ((s : Fin r) → Fin (2 ^ s.val) → Bool) × ((s : Fin r) → Fin (2 ^ s.val) → Bool) :=
      (fun s p => (ay.2 (treeIdx r s p)).1, fun s p => (ay.2 (treeIdx r s p)).2)
    refine Finset.sum_nbij' toAY ofAY ?_ ?_ ?_ ?_ ?_
    · intro bs _
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_filter, toAY]
      refine ⟨by simp [yOfA], fun s => ?_⟩
      simp only [yOfA, treeIdx_lt, ↓reduceDIte]
      exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => bs.1 x.1 x.2)
        (treeNodeOfIdx_treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))
    · intro _ _; exact Finset.mem_univ _
    · intro bs _
      ext s p
      · simp only [ofAY, toAY, yOfA, treeIdx_lt, ↓reduceDIte]
        exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => bs.1 x.1 x.2)
          (treeNodeOfIdx_treeIdx r s p)
      · simp only [ofAY, toAY, yOfA, treeIdx_lt, ↓reduceDIte]
        exact congrArg (fun x : (s : Fin r) × Fin (2 ^ s.val) => bs.2 x.1 x.2)
          (treeNodeOfIdx_treeIdx r s p)
    · intro ay hay
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_filter] at hay
      refine Sigma.ext ?_ ?_
      · funext s; exact hay.2 s
      · apply heq_of_eq
        funext k
        by_cases hk : k.val < 2 ^ r - 1
        · simp [toAY, ofAY, yOfA, hk, treeIdx_treeNodeOfIdx]
        · have hkeq : k = ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩ := by
            apply Fin.ext; dsimp only; have := k.isLt; omega
          simp [toAY, yOfA, hkeq, hay.1]
    · intro bs _
      congr 1
      · congr 1
        let T : Finset (Fin (2 ^ r)) := Finset.univ.filter fun k => k.val < 2 ^ r - 1
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        · have hsig : (∏ s : Fin r, ∏ p : Fin (2 ^ s.val),
              if p = prefixValFin r e s.val (le_of_lt s.isLt) then
                if bs.2 s p = false then 1 else 0
              else vNode s p (bs.1 s p) (bs.2 s p)) =
              ∏ sp : (s : Fin r) × Fin (2 ^ s.val),
                if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then
                  if bs.2 sp.1 sp.2 = false then 1 else 0
                else vNode sp.1 sp.2 (bs.1 sp.1 sp.2) (bs.2 sp.1 sp.2) :=
            (Fintype.prod_sigma (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
              if sp.2 = prefixValFin r e sp.1.val (le_of_lt sp.1.isLt) then
                if bs.2 sp.1 sp.2 = false then 1 else 0
              else vNode sp.1 sp.2 (bs.1 sp.1 sp.2) (bs.2 sp.1 sp.2))).symm
          rw [hsig]
          symm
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
            simp only [hlt, ↓reduceDIte, fOff, onPathA, toAY, yOfA, vNode, treeIdx_treeNodeOfIdx]
            by_cases hpeq : (treeNodeOfIdx r k hlt).2 =
                prefixValFin r e (treeNodeOfIdx r k hlt).1.val
                  (le_of_lt (treeNodeOfIdx r k hlt).1.isLt)
            · simp [hpeq]
            · simp [hpeq]
        · intro k _ hnot
          have hge : ¬(k.val < 2 ^ r - 1) := by simpa [T] using hnot
          simp [fOff, onPathA, toAY, yOfA, hge]
  -- Steps 5--9 per branch `(e, a)`:
  have hbranch (e a : Fin r → Bool) :
      ((flagCircuitInv r).mapWires (cspApproxFlagEmb m r)).eval
        ((cspApproxFlipF0 m r).eval
          (((cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).mapWires
              (cspApproxLoadfEmb m r)).eval
            ((cspApproxFlipF0 m r).eval
              (((flagCircuit r).mapWires (cspApproxFlagEmb m r)).eval
                (∑ y : Fin (2 ^ r) → Bool × Bool,
                  (∏ k : Fin (2 ^ r),
                    if fOff e k then vK k (y k).1 (y k).2
                    else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
                  ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1)
                    (fun k => (y k).2) dirtyB dirtyS)))))) =
      ket (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
        dirtyB dirtyS) := by
    -- Step 5: `flagCircuit r` sets `F_0` to `fOn e`.
    have h5 : ((flagCircuit r).mapWires (cspApproxFlagEmb m r)).eval
        (∑ y : Fin (2 ^ r) → Bool × Bool,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1)
            (fun k => (y k).2) dirtyB dirtyS)) =
        ∑ y : Fin (2 ^ r) → Bool × Bool,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fOn e) (fun k => (y k).1)
            (fun k => (y k).2) dirtyB dirtyS) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul]; congr 1
      have hpre : ket (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1)
            (fun k => (y k).2) dirtyB dirtyS) =
          embedKet (cspApproxFlagEmb m r)
            (mkCspApproxState m r d e (fun _ => false) (fun k => (y k).1)
              (fun k => (y k).2) dirtyB dirtyS)
            (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false)
              (fun _ _ => false))) := by
        rw [embedKet_cspApproxFlagEmb]; congr 2; funext k; simp
      rw [hpre, SpacetimeCircuit.eval_mapWires_embedKet, eval_flagCircuit_ket,
        embedKet_cspApproxFlagEmb]
    -- Step 6: `cspApproxFlipF0` flips `fOn e` to `fOff e`, matching forward `CLOADF(fOff e)`!
    have h6 : (cspApproxFlipF0 m r).eval
        (∑ y : Fin (2 ^ r) → Bool × Bool,
          (∏ k : Fin (2 ^ r),
            if fOff e k then vK k (y k).1 (y k).2
            else if (y k).1 = onPathA r e a k ∧ (y k).2 = false then 1 else 0) •
          ket (mkCspApproxState m r d e (fOn e) (fun k => (y k).1)
            (fun k => (y k).2) dirtyB dirtyS)) =
        ((cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)).eval
          (ket (mkCspApproxState m r d e (fOff e) (onPathA r e a) (fun _ => false)
            dirtyB dirtyS)) := by
      rw [← embedKet_cspApproxLoadfEmb m r d e (fOff e) (onPathA r e a) (fun _ => false)
        (fOff e) (onPathA r e a) (fun _ => false) dirtyB dirtyS,
        SpacetimeCircuit.eval_mapWires_embedKet, eval_cloadfApproxCircuit_ket m r L ops hlen,
        map_sum, map_sum]
      have hflipOn : (fun k : Fin (2 ^ r) => if k.val < 2 ^ r - 1 then !(fOn e k) else fOn e k) =
          fOff e := by
        funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fOn, fOff, hk]
      have hoff_zero : ∀ k : Fin (2 ^ r), fOff e k = true → onPathA r e a k = false := by
        intro k hk
        by_cases hlt : k.val < 2 ^ r - 1
        · simp only [fOff, hlt, ↓reduceDIte, decide_eq_true_eq] at hk
          simp [onPathA, hlt, hk]
        · simp [fOff, hlt] at hk
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, map_smul, eval_cspApproxFlipF0_ket, hflipOn, embedKet_cspApproxLoadfEmb]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hfk : fOff e k = true
      · simp [hfk, hoff_zero k hfk, vK, p0]
      · simp [hfk]
    -- Step 7: `CLOADF†` cancels `CLOADF` identically!
    have h7 : ((cloadfApproxCircuit m r (7 * L) (fun p k => synthOpsAdjoint (ops p k))).mapWires
          (cspApproxLoadfEmb m r)).eval
        (((cloadfApproxCircuit m r L ops).mapWires (cspApproxLoadfEmb m r)).eval
          (ket (mkCspApproxState m r d e (fOff e) (onPathA r e a) (fun _ => false)
            dirtyB dirtyS))) =
        ket (mkCspApproxState m r d e (fOff e) (onPathA r e a) (fun _ => false)
          dirtyB dirtyS) := by
      have hk := (embedKet_cspApproxLoadfEmb m r d e (fOff e) (onPathA r e a) (fun _ => false)
        (fOff e) (onPathA r e a) (fun _ => false) dirtyB dirtyS).symm
      conv_lhs => rw [hk]
      rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
        eval_cloadfApproxCircuit_adjoint_cancel m r L ops hlen, ← hk]
    -- Step 8: flip `fOff e` back to `fOn e`.
    have h8 : (cspApproxFlipF0 m r).eval
        (ket (mkCspApproxState m r d e (fOff e) (onPathA r e a) (fun _ => false)
          dirtyB dirtyS)) =
        ket (mkCspApproxState m r d e (fOn e) (onPathA r e a) (fun _ => false)
          dirtyB dirtyS) := by
      rw [eval_cspApproxFlipF0_ket]
      congr 2; funext k; by_cases hk : k.val < 2 ^ r - 1 <;> simp [fOff, fOn, hk]
    -- Step 9: `flagCircuitInv r` resets `fOn e` to `false`!
    have h9 : ((flagCircuitInv r).mapWires (cspApproxFlagEmb m r)).eval
        (ket (mkCspApproxState m r d e (fOn e) (onPathA r e a) (fun _ => false)
          dirtyB dirtyS)) =
        ket (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
          dirtyB dirtyS) := by
      have hpre : ket (mkCspApproxState m r d e (fOn e) (onPathA r e a) (fun _ => false)
            dirtyB dirtyS) =
          embedKet (cspApproxFlagEmb m r)
            (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
              dirtyB dirtyS)
            ((flagCircuit r).eval
              (ket (mkSpfState r (fun q k => if k.val = 0 then e q else false)
                (fun _ _ => false)))) := by
        rw [eval_flagCircuit_ket, embedKet_cspApproxFlagEmb]
      rw [hpre, SpacetimeCircuit.eval_mapWires_embedKet, eval_flagCircuitInv_flagCircuit,
        embedKet_cspApproxFlagEmb]
      congr 2; funext k; simp
    rw [h5, h6, h7, h8, h9]
  -- Assemble all 9 steps!
  simp only [cspApproxCircuit, SpacetimeCircuit.eval_append]
  rw [hS1, hS2, hS3, hS4, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_smul]
  rw [hbranch e a]

/-- **Linear Error Bound for `cspApproxCircuit` (`≤ r * δ`, Appendix A.5)**:
If each single-qubit synthesis list `ops d (treeIdx r s p)` prepares the ideal tree-node state
`c s p false |0⟩ + c s p true |1⟩` within Euclidean distance `δ ≥ 0`, then `cspApproxCircuit`
prepares the ideal `r`-qubit conditional state `∑_e (∏_s c s (p_s(e)) (e s)) • |d⟩_D |e⟩_E |0⟩`
within Euclidean distance at most `r * δ`, preserving `d` and `dirtyB, dirtyS` identically! -/
theorem cspApproxCircuit_error_le (m r L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ops : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp)
    (hlen : ∀ p k, (ops p k).length ≤ L)
    (d : Fin m → Bool)
    (c : (s : Fin r) → Fin (2 ^ s.val) → Bool → ℂ)
    (hc : ∀ s p, ‖c s p false‖ ^ 2 + ‖c s p true‖ ^ 2 = 1)
    (herr : ∀ s p,
      let v := synth2Amp (ops ⟨bitsToNatLE d, bitsToNatLE_lt d⟩ (treeIdx r s p)) false false
      ‖v false false - c s p false‖ ^ 2 + ‖v false true - c s p true‖ ^ 2 +
      ‖v true false‖ ^ 2 + ‖v true true‖ ^ 2 ≤ δ ^ 2)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    ‖(cspApproxCircuit m r L ops).eval
        (ket (mkCspApproxState m r d (fun _ => false) (fun _ => false) (fun _ => false)
          (fun _ => false) dirtyB dirtyS)) -
      ∑ e : Fin r → Bool,
        (∏ s : Fin r, c s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)) •
        ket (mkCspApproxState m r d e (fun _ => false) (fun _ => false) (fun _ => false)
          dirtyB dirtyS)‖ ≤ (r : ℝ) * δ := by
  rw [eval_cspApproxCircuit_ket m r L ops hlen d dirtyB dirtyS]
  let p0 : Fin (2 ^ m) := ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
  let v (s : Fin r) (p : Fin (2 ^ s.val)) (a b : Bool) : ℂ :=
    synth2Amp (ops p0 (treeIdx r s p)) false false a b
  have hv_unit : ∀ s p, ∑ a : Bool, ∑ b : Bool, ‖v s p a b‖ ^ 2 = 1 := by
    intro s p
    set ψ : Qubits 2 :=
      Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide)
        (ops p0 (treeIdx r s p))) (ket (fun j : Fin 2 => if j.val = 0 then false else false))
    have hnorm : ‖ψ‖ ^ 2 = 1 := by
      have h1 : ‖ψ‖ = 1 := by
        rw [Circuit.norm_eval, norm_ket]
      rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun ab j => if j.val = 0 then ab.1 else ab.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by funext j; fin_cases j <;> rfl }
    rw [← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fintype.sum_prod_type] at hnorm
    exact hnorm
  -- Injectivity of `(e, a) ↦ mkCspApproxState ... e 0 (onPathA r e a) 0 dirtyB dirtyS`:
  let φ (ea : (Fin r → Bool) × (Fin r → Bool)) : Fin (cspApproxQubits m r) → Bool :=
    mkCspApproxState m r d ea.1 (fun _ => false) (onPathA r ea.1 ea.2) (fun _ => false)
      dirtyB dirtyS
  have hφ_inj : Function.Injective φ := by
    rintro ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ hEq
    have he : e₁ = e₂ := by
      funext q
      have hq := congrFun hEq (cspApproxEWire m r q)
      simpa only [φ, mkCspApproxState_E] using hq
    subst he
    have ha : a₁ = a₂ := by
      funext s
      let k := treeIdx r s (prefixValFin r e₁ s.val (le_of_lt s.isLt))
      have hk := congrFun hEq (cspApproxLoadfEmb m r (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩))
      have hlt_w : (cspApproxLoadfEmb m r (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val <
          loadfApproxQubits m r := (laBTarg m r k _).isLt
      have hw_eq : (⟨(cspApproxLoadfEmb m r (laBTarg m r k ⟨0, Nat.two_pow_pos m⟩)).val, hlt_w⟩ :
          Fin (loadfApproxQubits m r)) = laBTarg m r k ⟨0, Nat.two_pow_pos m⟩ := Fin.ext rfl
      simp only [φ, mkCspApproxState, hlt_w, ↓reduceDIte, hw_eq, mkLoadfApproxState_B0] at hk
      simpa only [k, onPathA_treeIdx, ↓reduceIte] using hk
    exact Prod.ext rfl ha
  -- Rewrite the difference as a single sum over `(e, a)` of orthogonal basis states!
  let coeff (ea : (Fin r → Bool) × (Fin r → Bool)) : ℂ :=
    (∏ s : Fin r, v s (prefixValFin r ea.1 s.val (le_of_lt s.isLt)) (ea.2 s) (ea.1 s)) -
    (if ∀ s : Fin r, ea.2 s = false then
       ∏ s : Fin r, c s (prefixValFin r ea.1 s.val (le_of_lt s.isLt)) (ea.1 s)
     else 0)
  have hdiff :
      (∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
        (∏ s : Fin r, v s (prefixValFin r e s.val (le_of_lt s.isLt)) (a s) (e s)) •
        ket (φ (e, a))) -
      (∑ e : Fin r → Bool,
        (∏ s : Fin r, c s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)) •
        ket (mkCspApproxState m r d e (fun _ => false) (fun _ => false) (fun _ => false)
          dirtyB dirtyS)) =
      ∑ ea : (Fin r → Bool) × (Fin r → Bool), coeff ea • ket (φ ea) := by
    have h2 : (∑ e : Fin r → Bool,
        (∏ s : Fin r, c s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)) •
        ket (mkCspApproxState m r d e (fun _ => false) (fun _ => false) (fun _ => false)
          dirtyB dirtyS)) =
        ∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
          (if ∀ s : Fin r, a s = false then
             ∏ s : Fin r, c s (prefixValFin r e s.val (le_of_lt s.isLt)) (e s)
           else 0) • ket (φ (e, a)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      symm
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [φ, onPathA_false]
      · intro a _ hne
        have hnot : ¬(∀ s, a s = false) := fun h => hne (funext h)
        simp [hnot]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h2, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_smul]
  have hnorm_orth : ‖∑ ea : (Fin r → Bool) × (Fin r → Bool), coeff ea • ket (φ ea)‖ =
      Real.sqrt (∑ e : Fin r → Bool, ∑ a : Fin r → Bool, ‖coeff (e, a)‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [← Fintype.sum_prod_type']
    let img : Finset (Fin (cspApproxQubits m r) → Bool) :=
      Finset.univ.image φ
    rw [← Finset.sum_subset (Finset.subset_univ img)]
    · rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun ea _ => ?_
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      rw [Finset.sum_eq_single ea]
      · simp
      · intro ea' _ hne
        have hne' : φ ea ≠ φ ea' := fun h => hne (hφ_inj h.symm)
        simp [hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro x _ hx
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      have hsum0 : (∑ ea : (Fin r → Bool) × (Fin r → Bool),
          coeff ea * if x = φ ea then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun ea _ => ?_
        have hne : x ≠ φ ea := fun h => hx (Finset.mem_image.mpr ⟨ea, Finset.mem_univ _, h.symm⟩)
        simp [hne]
      rw [hsum0, norm_zero, zero_pow (by norm_num)]
  rw [hdiff, hnorm_orth]
  exact tree_error_linear_bound r hδ c hc v hv_unit herr

end

end Papers.arxiv_2303_02131

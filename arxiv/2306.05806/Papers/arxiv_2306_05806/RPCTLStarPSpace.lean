module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarPSpaceCerts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `PSPACE` Membership of `PCTL*(◇,□)` and `rPCTL*` Model Checking (Theorem 3, Upper Bound)

This module completes the `PSPACE` upper bound for **Theorem 3** (`main.tex:632-634`):

1. Using the polynomial-space SCC oracles from `RPCTLStarPSpaceCerts`, the modular Csanky
   determinant `detModPrime`, the CRT exact sign procedure `polySpaceSign`, and the invertible
   integer linear system `vwIntSysMat` / Cramer's rule from `VardiWolperSystem`, we evaluate every
   probabilistic threshold query `P_{∼λ}(Φ)` in polynomial space (`vwProbCompBool`).
2. Iterating bottom-up across the formula DAG yields a polynomial-space decider `decidePCTLStarMC`
   for `PCTL*(◇,□)` (`pctlStarModelChecking_mem_PSPACE`).
3. Composing with the polynomial-time backward DAG translation `rpctlStarToPCTLStarDAG` from
   **Theorem 2** places `rPCTL*` model checking in `PSPACE` (`rpctlStarModelChecking_mem_PSPACE`).

## Main results

* `Papers.arxiv_2306_05806.pctlStarModelChecking_mem_PSPACE`
* `Papers.arxiv_2306_05806.rpctlStarModelChecking_mem_PSPACE`
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime Cslib Cslib.PrimeWindowSign
open scoped Papers.arxiv_2306_05806

/-! ### Modular Entries of `vwIntSysMat` and Exact Probability Threshold Test -/

/-- Modular entry `vwIntSysMat i j mod p`. -/
@[expose] def vwSysEntryMod (P : VWParam) (s_init pathRoot p i j : ℕ) : ℕ :=
  let N := vwProdSize P
  if p = 0 then 0
  else if i < N then
    if j < N then
      if vwVZeroBool P i then
        if i = j then 1 % p else 0
      else if vwVRecBool P i then
        if vwIsSCCMinBool P i then
          if vwStateIdx P j = vwStateIdx P i && vwSameSCCBool P i j then 1 % p else 0
        else
          ((if i = j then P.denom % p else 0) + p -
            (if vwSameSCCBool P i j then vwScaledEntryNat P i j % p else 0)) % p
      else
        ((if i = j then P.denom % p else 0) + p - vwScaledEntryNat P i j % p) % p
    else 0
  else
    if j < N then
      if vwStateIdx P j = s_init && Nat.testBit j pathRoot then (p - 1 % p) % p else 0
    else 1 % p

/-- Modular entry `vwIntSysRHS i mod p`. -/
@[expose] def vwSysRHSEntryMod (P : VWParam) (p i : ℕ) : ℕ :=
  if p = 0 then 0
  else if i < vwProdSize P && vwVRecBool P i && vwIsSCCMinBool P i then 1 % p else 0

/-- Modular entry `(vwIntSysMat.updateCol (Fin.last N) vwIntSysRHS) i j mod p`. -/
@[expose] def vwSysUpdEntryMod (P : VWParam) (s_init pathRoot p i j : ℕ) : ℕ :=
  if j = vwProdSize P then vwSysRHSEntryMod P p i else vwSysEntryMod P s_init pathRoot p i j

/-- Bit bound `m` for both `|det(vwIntSysMat)|` and
`|lam.den * det(upd) - lam.num * det(sys)| ≤ 2 ^ m`. -/
@[expose] def vwSysBoundBits (P : VWParam) (lam : ℚ) : ℕ :=
  (vwProdSize P + 1) * ((vwProdSize P + 1).size + P.denom.size + 1) +
    lam.den.size + lam.num.natAbs.size + 4

/-- Modular residue of `lam.den * det(upd) - lam.num * det(sys)` modulo `p`. -/
@[expose] def vwDiffMod (P : VWParam) (s_init pathRoot : ℕ) (lam : ℚ) (p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    let N1 := vwProdSize P + 1
    let d_den := detModPrime N1 p (vwSysEntryMod P s_init pathRoot p)
    let d_num := detModPrime N1 p (vwSysUpdEntryMod P s_init pathRoot p)
    if lam.num < 0 then
      ((lam.den % p) * d_num + (lam.num.natAbs % p) * d_den) % p
    else
      (((lam.den % p) * d_num) % p + p - ((lam.num.natAbs % p) * d_den) % p) % p

/-- Exact `PolySpace` decision procedure for `op.eval (M.prob s_init {π | Φ.Sat M π}) lam`. -/
@[expose] def vwProbCompBool (P : VWParam) (s_init pathRoot : ℕ) (op : CompOp) (lam : ℚ) : Bool :=
  let m := vwSysBoundBits P lam
  let L := vwProdSize P + 2
  let s_den := polySpaceSign m L
    (fun p => detModPrime (vwProdSize P + 1) p (vwSysEntryMod P s_init pathRoot p))
  let s_diff := polySpaceSign m L (fun p => vwDiffMod P s_init pathRoot lam p)
  let s_rel :=
    if s_den = 2 then s_diff
    else if s_diff = 2 then 1
    else if s_diff = 1 then 2
    else 0
  match op with
  | .lt => decide (s_rel = 1)
  | .le => decide (s_rel = 1) || decide (s_rel = 0)
  | .eq => decide (s_rel = 0)
  | .ge => decide (s_rel = 2) || decide (s_rel = 0)
  | .gt => decide (s_rel = 2)

/-! ### Semantic Correctness of `vwProbCompBool` -/

private theorem zmod_sub_natCast_eq' (p a b : ℕ) [Fact p.Prime] :
    (((a % p + p - b % p) % p : ℕ) : ZMod p) = ((a : ℤ) - (b : ℤ) : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle : b % p ≤ a % p + p := by have := Nat.mod_lt b hp_pos; omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self,
    add_zero]
  simp [ZMod.natCast_mod]

private theorem zmod_neg_one_eq (p : ℕ) [Fact p.Prime] :
    ((((p - 1 % p) % p : ℕ) : ZMod p)) = (-1 : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle : 1 % p ≤ p := (Nat.mod_lt 1 hp_pos).le
  rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
    Nat.cast_one]

theorem vwProbCompBool_eq_true_iff {numAP : ℕ} (P : VWParam) (hM : P.dtmc.Valid)
    (hD : P.denom = dtmcDenom P.dtmc)
    (hvalid : ∀ j < P.k, (P.nodes.getD j (.stateAtom 0)).ValidAt P.nodes numAP j)
    (hstate : ∀ i < P.k, (P.nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin P.dtmc.numStates,
        vwTableVal P.table i s.1 = true ↔
          (PCTLStarDAG.unfoldState P.nodes i).Sat (P.dtmc.toNatDTMC hM) s)
    (s_init : Fin P.dtmc.numStates) (pathRoot : Fin P.k)
    (hpath : (P.nodes.getD pathRoot.1 (.stateAtom 0)).isState = false)
    (op : CompOp) (lam : ℚ) :
    vwProbCompBool P s_init.1 pathRoot.1 op lam = true ↔
      op.eval ((P.dtmc.toNatDTMC hM).prob s_init
        {π | (PCTLStarDAG.unfoldPath P.nodes pathRoot.1).Sat (P.dtmc.toNatDTMC hM) π})
        (lam : ℝ) := by
  classical
  let M_sem := P.dtmc.toNatDTMC hM
  let stateVal : ℕ → Fin P.dtmc.numStates → Bool := fun i s => vwTableVal P.table i s.1
  let Q := vwProdMat M_sem P.nodes stateVal P.k
  let N := P.dtmc.numStates * 2 ^ P.k
  let e := vwEquiv P.dtmc.numStates P.k
  let A_int : Matrix (Fin N) (Fin N) ℤ := fun u v => (vwScaledEntryNat P u.1 v.1 : ℤ)
  have hDpos : 0 < P.denom := by rw [hD]; exact dtmcDenom_pos P.dtmc
  have hD1 : 1 ≤ P.denom := hDpos
  have hA : ∀ u v : Fin N, (A_int u v : ℝ) = (P.denom : ℝ) * Q (e u) (e v) := fun u v => by
    simpa [A_int, Q, e, M_sem, stateVal] using vwScaledEntryNat_cast P hM hD u v
  have hA_bounds : ∀ u v : Fin N, 0 ≤ A_int u v ∧ A_int u v ≤ (P.denom : ℤ) := fun u v =>
    ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (vwScaledEntryNat_le P hM hD u v)⟩
  let M_int := vwIntSysMat P.nodes P.k Q P.denom A_int s_init pathRoot
  let b_int := vwIntSysRHS P.nodes P.k Q
  let M_upd := M_int.updateCol (Fin.last N) b_int
  have hdet_ne : M_int.det ≠ 0 :=
    vwIntSysMat_det_ne_zero M_sem P.nodes stateVal P.k hvalid hstate P.denom hDpos A_int hA s_init
      pathRoot
  have hcramer : (M_upd.det : ℝ) = (M_int.det : ℝ) *
      M_sem.prob s_init {π | (PCTLStarDAG.unfoldPath P.nodes pathRoot.1).Sat M_sem π} :=
    vwIntSysMat_cramer_prob M_sem P.nodes stateVal P.k hvalid hstate P.denom hDpos A_int hA s_init
      pathRoot hpath
  have habs_entries :=
    vwIntSysMat_entry_abs_le P.nodes P.k Q P.denom hD1 A_int hA_bounds s_init pathRoot
  have hDpow : (P.denom : ℤ) ≤ (2 : ℤ) ^ (P.denom.size + 1) := by
    have h1 : P.denom ≤ 2 ^ (P.denom.size + 1) :=
      (Nat.lt_size_self P.denom).le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    exact_mod_cast h1
  let Bdet := (N + 1) * ((N + 1).size + (P.denom.size + 1))
  have hdet_le : |M_int.det| ≤ (2 : ℤ) ^ Bdet :=
    abs_det_le_two_pow M_int fun i j => (habs_entries.1 i j).trans hDpow
  have hupd_le : |M_upd.det| ≤ (2 : ℤ) ^ Bdet :=
    abs_det_le_two_pow M_upd fun i j => (habs_entries.2 i j).trans hDpow
  let m := vwSysBoundBits P lam
  let L := N + 2
  have hBdet_le_m : Bdet ≤ m := by
    unfold Bdet m vwSysBoundBits
    dsimp only [N]
    rw [vwProdSize_eq]
    rw [← Nat.add_assoc (P.dtmc.numStates * 2 ^ P.k + 1).size]
    omega
  have hdet_bound : |M_int.det| ≤ (2 : ℤ) ^ m :=
    hdet_le.trans (pow_le_pow_right₀ (by norm_num) hBdet_le_m)
  let diff : ℤ := (lam.den : ℤ) * M_upd.det - lam.num * M_int.det
  have hdiff_bound : |diff| ≤ (2 : ℤ) ^ m := by
    have hden_lt : (lam.den : ℤ) ≤ (2 : ℤ) ^ lam.den.size := by
      exact_mod_cast (Nat.lt_size_self lam.den).le
    have hnum_lt : |lam.num| ≤ (2 : ℤ) ^ lam.num.natAbs.size := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.lt_size_self lam.num.natAbs).le
    have h1 : |(lam.den : ℤ) * M_upd.det| ≤ (2 : ℤ) ^ (lam.den.size + Bdet) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
      exact mul_le_mul hden_lt hupd_le (abs_nonneg _) (by positivity)
    have h2 : |lam.num * M_int.det| ≤ (2 : ℤ) ^ (lam.num.natAbs.size + Bdet) := by
      rw [abs_mul, pow_add]
      exact mul_le_mul hnum_lt hdet_le (abs_nonneg _) (by positivity)
    have h3 : (2 : ℤ) ^ (lam.den.size + Bdet) ≤ (2 : ℤ) ^ (Bdet + lam.den.size +
        lam.num.natAbs.size) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℤ) ^ (lam.num.natAbs.size + Bdet) ≤ (2 : ℤ) ^ (Bdet + lam.den.size +
        lam.num.natAbs.size) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : |diff| ≤ (2 : ℤ) ^ (Bdet + lam.den.size + lam.num.natAbs.size + 1) := by
      have htri : |diff| ≤ |(lam.den : ℤ) * M_upd.det| + |lam.num * M_int.det| :=
        abs_sub _ _
      rw [pow_succ, mul_two]
      linarith
    refine h5.trans (pow_le_pow_right₀ (by norm_num) ?_)
    unfold Bdet m vwSysBoundBits
    dsimp only [N]
    rw [vwProdSize_eq]
    rw [← Nat.add_assoc (P.dtmc.numStates * 2 ^ P.k + 1).size]
    omega
  -- Verify modular residues for every prime p ∈ primes m L.
  have hsys_entry : ∀ (p : ℕ) [Fact p.Prime] (i j : Fin (N + 1)),
      ((vwSysEntryMod P s_init.1 pathRoot.1 p i.1 j.1 % p : ℕ) : ZMod p) =
        (M_int i j : ZMod p) := by
    intro p _ i j
    have hp_prime : p.Prime := Fact.out
    have hp0 : p ≠ 0 := hp_prime.ne_zero
    unfold vwSysEntryMod
    simp only [vwProdSize_eq, hp0, ↓reduceIte]
    by_cases hi : i.1 < P.dtmc.numStates * 2 ^ P.k
    · let u : Fin N := ⟨i.1, hi⟩
      by_cases hj : j.1 < P.dtmc.numStates * 2 ^ P.k
      · let v : Fin N := ⟨j.1, hj⟩
        have hMij := vwIntSysMat_castSucc_castSucc P.nodes P.k Q P.denom A_int s_init pathRoot u v
        rw [show M_int i j = vwIntSysMat P.nodes P.k Q P.denom A_int s_init pathRoot
            u.castSucc v.castSucc from congrArg₂ M_int (Fin.ext rfl) (Fin.ext rfl), hMij]
        simp only [hi, hj, ↓reduceIte, show vwEquiv P.dtmc.numStates P.k = e from rfl]
        have hu_zero : vwVZeroBool P u.1 = true ↔ e u ∈ vwVZero Q P.nodes :=
          vwVZeroBool_eq_true_iff P hM hD u
        have hu_rec : vwVRecBool P u.1 = true ↔ e u ∈ vwVRec Q P.nodes :=
          vwVRecBool_eq_true_iff P hM hD u
        have hu_min : vwIsSCCMinBool P u.1 = true ↔ vwIsSCCMin Q u :=
          vwIsSCCMinBool_eq_true_iff P hM hD u
        have huv_scc : vwSameSCCBool P u.1 v.1 = true ↔ e v ∈ vwSCC Q (e u) :=
          vwSameSCCBool_eq_true_iff P hM hD u v
        have hst_u : vwStateIdx P u.1 = (e u).1.1 := vwStateIdx_eq P (u := u)
        have hst_v : vwStateIdx P v.1 = (e v).1.1 := vwStateIdx_eq P (u := v)
        have huv_eq : (i.1 = j.1) ↔ u = v := by simp [u, v, Fin.ext_iff]
        by_cases h0 : e u ∈ vwVZero Q P.nodes
        · have hb0 : vwVZeroBool P i.1 = true := hu_zero.mpr h0
          simp only [hb0, h0, ↓reduceIte]
          by_cases hij : i.1 = j.1
          · have huv : u = v := huv_eq.mp hij
            simp [hij, huv, ZMod.natCast_mod]
          · have huv : u ≠ v := fun h => hij (huv_eq.mpr h)
            simp [hij, huv]
        · have hb0 : vwVZeroBool P i.1 = false := Bool.eq_false_iff.mpr fun h => h0 (hu_zero.mp h)
          simp only [hb0, h0, Bool.false_eq_true, ↓reduceIte]
          by_cases hrec : e u ∈ vwVRec Q P.nodes
          · have hbrec : vwVRecBool P i.1 = true := hu_rec.mpr hrec
            simp only [hbrec, hrec, ↓reduceIte]
            by_cases hmin : vwIsSCCMin Q u
            · have hbmin : vwIsSCCMinBool P i.1 = true := hu_min.mpr hmin
              simp only [hbmin, hmin, ↓reduceIte]
              have hcond : (vwStateIdx P j.1 = vwStateIdx P i.1 ∧
                  vwSameSCCBool P i.1 j.1 = true) ↔
                  ((e v).1 = (e u).1 ∧ e v ∈ vwSCC Q (e u)) := by
                rw [hst_u, hst_v, huv_scc, Fin.ext_iff]
              by_cases hc : (e v).1 = (e u).1 ∧ e v ∈ vwSCC Q (e u)
              · have hbc : (decide (vwStateIdx P j.1 = vwStateIdx P i.1) &&
                    vwSameSCCBool P i.1 j.1) = true := by
                  rw [Bool.and_eq_true, decide_eq_true_eq]; exact hcond.mpr hc
                simp [hbc, hc, ZMod.natCast_mod]
              · have hbc : (decide (vwStateIdx P j.1 = vwStateIdx P i.1) &&
                    vwSameSCCBool P i.1 j.1) = false := by
                  rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
                  exact fun h => hc (hcond.mp h)
                simp [hbc, hc]
            · have hbmin : vwIsSCCMinBool P i.1 = false :=
                Bool.eq_false_iff.mpr fun h => hmin (hu_min.mp h)
              simp only [hbmin, hmin, Bool.false_eq_true, ↓reduceIte]
              by_cases hscc : e v ∈ vwSCC Q (e u)
              · have hbscc : vwSameSCCBool P i.1 j.1 = true := huv_scc.mpr hscc
                simp only [hbscc, hscc, ↓reduceIte]
                by_cases hij : i.1 = j.1
                · have huv : u = v := huv_eq.mp hij
                  simp only [hij, huv, ↓reduceIte, Nat.mod_mod, Int.cast_sub, Int.cast_natCast,
                    A_int]
                  simpa [v] using zmod_sub_natCast_eq' p P.denom (vwScaledEntryNat P j.1 j.1)
                · have huv : u ≠ v := fun h => hij (huv_eq.mpr h)
                  simp only [hij, huv, ↓reduceIte, Nat.mod_mod, Int.cast_sub, Int.cast_zero,
                    Int.cast_natCast, A_int]
                  simpa using zmod_sub_natCast_eq' p 0 (vwScaledEntryNat P i.1 j.1)
              · have hbscc : vwSameSCCBool P i.1 j.1 = false :=
                  Bool.eq_false_iff.mpr fun h => hscc (huv_scc.mp h)
                simp only [hbscc, hscc, Bool.false_eq_true, ↓reduceIte]
                by_cases hij : i.1 = j.1
                · have huv : u = v := huv_eq.mp hij
                  simp [hij, huv, ZMod.natCast_mod]
                · have huv : u ≠ v := fun h => hij (huv_eq.mpr h)
                  simp [hij, huv]
          · have hbrec : vwVRecBool P i.1 = false :=
              Bool.eq_false_iff.mpr fun h => hrec (hu_rec.mp h)
            simp only [hbrec, hrec, Bool.false_eq_true, ↓reduceIte]
            by_cases hij : i.1 = j.1
            · have huv : u = v := huv_eq.mp hij
              simp only [hij, huv, ↓reduceIte, Nat.mod_mod, Int.cast_sub, Int.cast_natCast, A_int]
              simpa [v] using zmod_sub_natCast_eq' p P.denom (vwScaledEntryNat P j.1 j.1)
            · have huv : u ≠ v := fun h => hij (huv_eq.mpr h)
              simp only [hij, huv, ↓reduceIte, Nat.mod_mod, Int.cast_sub, Int.cast_zero,
                Int.cast_natCast, A_int]
              simpa using zmod_sub_natCast_eq' p 0 (vwScaledEntryNat P i.1 j.1)
      · have hMij : M_int i j = 0 := by
          have hjlt := j.2
          have hj_eq : j = Fin.last N :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only [N] at hjlt ⊢; omega)
          rw [show i = u.castSucc from Fin.ext rfl, hj_eq]
          exact vwIntSysMat_castSucc_last P.nodes P.k Q P.denom A_int s_init pathRoot u
        rw [hMij]; simp [hi, hj]
    · by_cases hj : j.1 < P.dtmc.numStates * 2 ^ P.k
      · let v : Fin N := ⟨j.1, hj⟩
        have hilt := i.2
        have hi_eq : i = Fin.last N :=
          Fin.ext (by simp only [Fin.val_last]; dsimp only [N] at hilt ⊢; omega)
        have hMij := vwIntSysMat_last_castSucc P.nodes P.k Q P.denom A_int s_init pathRoot v
        rw [show M_int i j = vwIntSysMat P.nodes P.k Q P.denom A_int s_init pathRoot
            (Fin.last N) v.castSucc from congrArg₂ M_int hi_eq (Fin.ext rfl), hMij]
        simp only [hi, hj, ↓reduceIte]
        change _ = ((if (e v).1 = s_init ∧ (e v).2 pathRoot = true then -1 else 0 : ℤ) : ZMod p)
        have hst_v : vwStateIdx P v.1 = (e v).1.1 := vwStateIdx_eq P (u := v)
        have hbit : Nat.testBit v.1 pathRoot.1 = (e v).2 pathRoot := by
          simp [e, vwEquiv_snd, natBitVec_apply, Nat.testBit_mod_two_pow, pathRoot.2]
        have hcond : (vwStateIdx P j.1 = s_init.1 ∧ Nat.testBit j.1 pathRoot.1 = true) ↔
            ((e v).1 = s_init ∧ (e v).2 pathRoot = true) := by
          rw [hst_v, hbit, Fin.ext_iff]
        by_cases hc : (e v).1 = s_init ∧ (e v).2 pathRoot = true
        · have hbc :
            (decide (vwStateIdx P j.1 = s_init.1) && Nat.testBit j.1 pathRoot.1) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq]; exact hcond.mpr hc
          simp only [hbc, hc, and_self, ↓reduceIte, Nat.mod_mod, Int.cast_neg, Int.cast_one]
          exact zmod_neg_one_eq p
        · have hbc :
            (decide (vwStateIdx P j.1 = s_init.1) && Nat.testBit j.1 pathRoot.1) = false := by
            rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
            exact fun h => hc (hcond.mp h)
          simp [hbc, hc]
      · have hMij : M_int i j = 1 := by
          have hilt := i.2
          have hjlt := j.2
          have hi_eq : i = Fin.last N :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only [N] at hilt ⊢; omega)
          have hj_eq : j = Fin.last N :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only [N] at hjlt ⊢; omega)
          rw [hi_eq, hj_eq]
          exact vwIntSysMat_last_last P.nodes P.k Q P.denom A_int s_init pathRoot
        rw [hMij]; simp [hi, hj, ZMod.natCast_mod]
  have hupd_entry : ∀ (p : ℕ) [Fact p.Prime] (i j : Fin (N + 1)),
      ((vwSysUpdEntryMod P s_init.1 pathRoot.1 p i.1 j.1 % p : ℕ) : ZMod p) =
        (M_upd i j : ZMod p) := by
    intro p _ i j
    have hp_prime : p.Prime := Fact.out
    have hp0 : p ≠ 0 := hp_prime.ne_zero
    by_cases hjl : j = Fin.last N
    · subst hjl
      change ((vwSysUpdEntryMod P s_init.1 pathRoot.1 p i.1 (Fin.last N).1 % p : ℕ) : ZMod p) =
        ((M_int.updateCol (Fin.last N) b_int) i (Fin.last N) : ZMod p)
      rw [Matrix.updateCol_self]
      simp only [vwSysUpdEntryMod, Fin.val_last, vwProdSize_eq, ↓reduceIte, vwSysRHSEntryMod, hp0]
      dsimp only [N]
      by_cases hi : i.1 < P.dtmc.numStates * 2 ^ P.k
      · let u : Fin N := ⟨i.1, hi⟩
        have hbi := vwIntSysRHS_castSucc P.nodes P.k Q u
        rw [show b_int i = vwIntSysRHS P.nodes P.k Q u.castSucc from
          congrArg b_int (Fin.ext rfl), hbi]
        have hrec : vwVRecBool P i.1 = true ↔ e u ∈ vwVRec Q P.nodes :=
          vwVRecBool_eq_true_iff P hM hD u
        have hmin : vwIsSCCMinBool P i.1 = true ↔ vwIsSCCMin Q u :=
          vwIsSCCMinBool_eq_true_iff P hM hD u
        simp only [hi, decide_true, Bool.true_and, ↓reduceIte,
          show vwEquiv P.dtmc.numStates P.k = e from rfl]
        by_cases hc : e u ∈ vwVRec Q P.nodes ∧ vwIsSCCMin Q u
        · simp [hrec.mpr hc.1, hmin.mpr hc.2, hc, ZMod.natCast_mod]
        · have hbc : (vwVRecBool P i.1 && vwIsSCCMinBool P i.1) = false := by
            rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true]
            rintro ⟨h1, h2⟩
            exact hc ⟨hrec.mp h1, hmin.mp h2⟩
          simp [hbc, hc]
      · have hbi : b_int i = 0 := by
          have hilt := i.2
          have hi_eq : i = Fin.last N :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only [N] at hilt ⊢; omega)
          rw [hi_eq]
          exact vwIntSysRHS_last P.nodes P.k Q
        rw [hbi]; simp [hi]
    · have hne_val : j.1 ≠ P.dtmc.numStates * 2 ^ P.k := fun h => hjl (Fin.ext h)
      change ((vwSysUpdEntryMod P s_init.1 pathRoot.1 p i.1 j.1 % p : ℕ) : ZMod p) =
        ((M_int.updateCol (Fin.last N) b_int) i j : ZMod p)
      rw [Matrix.updateCol_ne hjl]
      simp only [vwSysUpdEntryMod, vwProdSize_eq, hne_val, ↓reduceIte]
      exact hsys_entry p i j
  have hres_den : ∀ p ∈ primes m L,
      (detModPrime (N + 1) p (vwSysEntryMod P s_init.1 pathRoot.1 p) : ℤ) ≡
        M_int.det [ZMOD (p : ℤ)] := by
    intro p hp
    have hp_prime : p.Prime := PrimeWindowSign.prime m L ⟨p, hp⟩
    have hp_gt : L < p := (Nat.mem_primesLE_sdiff_primesLE_iff.mp hp).2.1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hN1p : N + 1 < p := by dsimp only [L] at hp_gt; omega
    rw [detModPrime_spec hN1p _ M_int (hsys_entry p), ← ZMod.intCast_eq_intCast_iff]
    simp
  have hres_diff : ∀ p ∈ primes m L,
      (vwDiffMod P s_init.1 pathRoot.1 lam p : ℤ) ≡ diff [ZMOD (p : ℤ)] := by
    intro p hp
    have hp_prime : p.Prime := PrimeWindowSign.prime m L ⟨p, hp⟩
    have hp_gt : L < p := (Nat.mem_primesLE_sdiff_primesLE_iff.mp hp).2.1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hN1p : N + 1 < p := by dsimp only [L] at hp_gt; omega
    have hdd : ((detModPrime (N + 1) p (vwSysEntryMod P s_init.1 pathRoot.1 p) : ℕ) : ZMod p) =
        (M_int.det : ZMod p) := by
      rw [detModPrime_spec hN1p _ M_int (hsys_entry p), ZMod.natCast_zmod_val]
    have hdn : ((detModPrime (N + 1) p (vwSysUpdEntryMod P s_init.1 pathRoot.1 p) : ℕ) : ZMod p) =
        (M_upd.det : ZMod p) := by
      rw [detModPrime_spec hN1p _ M_upd (hupd_entry p), ZMod.natCast_zmod_val]
    rw [← ZMod.intCast_eq_intCast_iff]
    unfold vwDiffMod
    simp only [hp_prime.ne_zero, ↓reduceIte, Int.cast_natCast, diff, Int.cast_sub, Int.cast_mul,
      vwProdSize_eq]
    split_ifs with hneg
    · have hnum_eq : (lam.num.natAbs : ℤ) = -lam.num := Int.ofNat_natAbs_of_nonpos hneg.le
      have hnum_z : ((lam.num.natAbs : ℕ) : ZMod p) = -(lam.num : ZMod p) := by
        have := congrArg (Int.cast : ℤ → ZMod p) hnum_eq
        simpa using this
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod,
        ZMod.natCast_mod, hdd, hdn, hnum_z]
      ring
    · have hnum_eq : (lam.num.natAbs : ℤ) = lam.num := Int.natAbs_of_nonneg (not_lt.mp hneg)
      have hnum_z : ((lam.num.natAbs : ℕ) : ZMod p) = (lam.num : ZMod p) := by
        have := congrArg (Int.cast : ℤ → ZMod p) hnum_eq
        simpa using this
      have hsub := zmod_sub_natCast_eq' p
        ((lam.den % p) * detModPrime (N + 1) p (vwSysUpdEntryMod P s_init.1 pathRoot.1 p))
        ((lam.num.natAbs % p) * detModPrime (N + 1) p (vwSysEntryMod P s_init.1 pathRoot.1 p))
      rw [hsub]
      rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod,
        ZMod.natCast_mod, hdd, hdn, hnum_z]
  -- Combine exact sign specs with Cramer's rule.
  have hspec_den := polySpaceSign_spec m L
    (fun p => detModPrime (N + 1) p (vwSysEntryMod P s_init.1 pathRoot.1 p))
    M_int.det hdet_bound hres_den
  have hspec_diff := polySpaceSign_spec m L
    (fun p => vwDiffMod P s_init.1 pathRoot.1 lam p)
    diff hdiff_bound hres_diff
  set p_val : ℝ := M_sem.prob s_init {π | (PCTLStarDAG.unfoldPath P.nodes pathRoot.1).Sat M_sem π}
  have hdiff_real : (diff : ℝ) = (M_int.det : ℝ) * (lam.den : ℝ) * (p_val - (lam : ℝ)) := by
    have hlam_eq : (lam : ℝ) = (lam.num : ℝ) / (lam.den : ℝ) := Rat.cast_def lam
    have hlden_pos : (0 : ℝ) < (lam.den : ℝ) := Nat.cast_pos.mpr lam.pos
    have hcast :
        (diff : ℝ) = (lam.den : ℝ) * (M_upd.det : ℝ) - (lam.num : ℝ) * (M_int.det : ℝ) := by
      simp [diff]
    rw [hcast, hcramer, hlam_eq]
    field_simp [hlden_pos.ne']
  have hlden_pos : (0 : ℝ) < (lam.den : ℝ) := Nat.cast_pos.mpr lam.pos
  set s_den := polySpaceSign m L
    (fun p => detModPrime (N + 1) p (vwSysEntryMod P s_init.1 pathRoot.1 p))
  set s_diff := polySpaceSign m L (fun p => vwDiffMod P s_init.1 pathRoot.1 lam p)
  set s_rel :=
    if s_den = 2 then s_diff
    else if s_diff = 2 then 1
    else if s_diff = 1 then 2
    else 0
  have hs_rel_iff :
      (s_rel = 2 ↔ (lam : ℝ) < p_val) ∧
      (s_rel = 1 ↔ p_val < (lam : ℝ)) ∧
      (s_rel = 0 ↔ p_val = (lam : ℝ)) := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hsden1 : s_den = 1 := hspec_den.2.1.mpr hneg
      have hdet_r : (M_int.det : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      have hmul_neg : (M_int.det : ℝ) * (lam.den : ℝ) < 0 :=
        mul_neg_of_neg_of_pos hdet_r hlden_pos
      have hsrel_eq : s_rel = if s_diff = 2 then 1 else if s_diff = 1 then 2 else 0 := by
        simp [s_rel, hsden1]
      have hdiff_pos : 0 < diff ↔ p_val < (lam : ℝ) := by
        rw [← Int.cast_pos (R := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hdiff_neg : diff < 0 ↔ (lam : ℝ) < p_val := by
        rw [← Int.cast_lt_zero (R := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hdiff_zero : diff = 0 ↔ p_val = (lam : ℝ) := by
        rw [← Int.cast_eq_zero (α := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hsrel_eq]
        by_cases h2 : s_diff = 2
        · have : 0 < diff := hspec_diff.1.mp h2
          simp [h2, ← hdiff_neg]; omega
        · by_cases h1 : s_diff = 1
          · simp [h1, hdiff_neg.mp (hspec_diff.2.1.mp h1)]
          · have h0 : diff = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hn | hp
              · exact h1 (hspec_diff.2.1.mpr hn)
              · exact h2 (hspec_diff.1.mpr hp)
            simp [h2, h1, hdiff_zero.mp h0]
      · rw [hsrel_eq]
        by_cases h2 : s_diff = 2
        · simp [h2, hdiff_pos.mp (hspec_diff.1.mp h2)]
        · by_cases h1 : s_diff = 1
          · have : diff < 0 := hspec_diff.2.1.mp h1
            simp [h1, ← hdiff_pos]; omega
          · have h0 : diff = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hn | hp
              · exact h1 (hspec_diff.2.1.mpr hn)
              · exact h2 (hspec_diff.1.mpr hp)
            simp [h2, h1, hdiff_zero.mp h0]
      · rw [hsrel_eq]
        by_cases h2 : s_diff = 2
        · have : 0 < diff := hspec_diff.1.mp h2
          simp [h2, ← hdiff_zero]; omega
        · by_cases h1 : s_diff = 1
          · have : diff < 0 := hspec_diff.2.1.mp h1
            simp [h1, ← hdiff_zero]; omega
          · have h0 : diff = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hn | hp
              · exact h1 (hspec_diff.2.1.mpr hn)
              · exact h2 (hspec_diff.1.mpr hp)
            simp [h2, h1, hdiff_zero.mp h0]
    · have hsden2 : s_den = 2 := hspec_den.1.mpr hpos
      have hdet_r : (0 : ℝ) < (M_int.det : ℝ) := Int.cast_pos.mpr hpos
      have hmul_pos : 0 < (M_int.det : ℝ) * (lam.den : ℝ) := mul_pos hdet_r hlden_pos
      have hsrel_eq : s_rel = s_diff := by simp [s_rel, hsden2]
      rw [hsrel_eq]
      refine ⟨hspec_diff.1.trans ?_, hspec_diff.2.1.trans ?_, hspec_diff.2.2.trans ?_⟩
      · rw [← Int.cast_pos (R := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      · rw [← Int.cast_lt_zero (R := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      · rw [← Int.cast_eq_zero (α := ℝ), hdiff_real]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  unfold vwProbCompBool
  dsimp only
  change (match op with
    | .lt => decide (s_rel = 1)
    | .le => decide (s_rel = 1) || decide (s_rel = 0)
    | .eq => decide (s_rel = 0)
    | .ge => decide (s_rel = 2) || decide (s_rel = 0)
    | .gt => decide (s_rel = 2)) = true ↔ op.eval p_val (lam : ℝ)
  cases op with
  | lt => simpa using hs_rel_iff.2.1
  | le =>
    simp only [CompOp.eval_le, Bool.or_eq_true, decide_eq_true_eq, hs_rel_iff.2.1, hs_rel_iff.2.2]
    exact le_iff_lt_or_eq.symm
  | eq => simpa using hs_rel_iff.2.2
  | ge =>
    simp only [CompOp.eval_ge, Bool.or_eq_true, decide_eq_true_eq, hs_rel_iff.1, hs_rel_iff.2.2]
    exact ⟨fun h => h.elim le_of_lt (fun he => he.symm.le),
      fun h => (lt_or_eq_of_le h).imp id Eq.symm⟩
  | gt => simpa using hs_rel_iff.1

/-! ### Bottom-Up Formula DAG Evaluator and `decidePCTLStarMC` -/

/-- Evaluate DAG node `idx` at state `s` given truth table `table` for all nodes `< idx`. -/
@[expose] def evalStarDAGState (M : RatDTMC) (D : ℕ) (nodes : List StarDAGNode)
    (table : List (List Bool)) (idx s : ℕ) : Bool :=
  match nodes.getD idx (.stateAtom 0) with
  | .stateAtom p => M.labelAt s p
  | .stateNeg i => !(vwTableVal table i s)
  | .stateAnd i j => vwTableVal table i s && vwTableVal table j s
  | .stateOr i j => vwTableVal table i s || vwTableVal table j s
  | .stateImp i j => !(vwTableVal table i s) || vwTableVal table j s
  | .stateProb op lam i => vwProbCompBool ⟨M, nodes, table, idx, D⟩ s i op lam
  | _ => false

/-- Evaluate DAG node `idx` across all states `0, ..., M.numStates - 1`. -/
@[expose] def evalStarDAGRow (M : RatDTMC) (D : ℕ) (nodes : List StarDAGNode)
    (table : List (List Bool)) (idx : ℕ) : List Bool :=
  M.numStates.fold (fun s _ row => row ++ [evalStarDAGState M D nodes table idx s]) []

/-- Bottom-up evaluation table for all nodes `0, ..., nodes.length - 1`. -/
@[expose] def evalStarDAGTable (M : RatDTMC) (D : ℕ) (nodes : List StarDAGNode) :
    List (List Bool) :=
  nodes.length.fold (fun idx _ tab => tab ++ [evalStarDAGRow M D nodes tab idx]) []

/-- Polynomial-space decider for `PCTL*(◇,□)` model checking on formula DAGs. -/
@[expose] def decidePCTLStarMC (inst : PCTLStarMCInstance) : Bool :=
  checkValidDTMC inst.dtmc &&
  checkValidStarDAG inst.dtmc.numAP inst.dag &&
  vwTableVal (evalStarDAGTable inst.dtmc (dtmcDenom inst.dtmc) inst.dag.nodes)
    inst.dag.root inst.dtmc.init

private theorem fold_append_length {α : Type*} (n : ℕ) (f : ℕ → List α → α) :
    (n.fold (fun i _ acc => acc ++ [f i acc]) []).length = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, List.length_append, ih]; simp

private theorem fold_append_getD {α : Type*} (n : ℕ) (f : ℕ → List α → α) (d : α) {k : ℕ}
    (hk : k < n) :
    (n.fold (fun i _ acc => acc ++ [f i acc]) []).getD k d =
      f k (k.fold (fun i _ acc => acc ++ [f i acc]) []) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.fold_succ]
    set prev := n.fold (fun i _ acc => acc ++ [f i acc]) []
    have hlen : prev.length = n := fold_append_length n f
    by_cases hkn : k < n
    · have hget : (prev ++ [f n prev]).getD k d = prev.getD k d := by
        rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega),
          List.getD_eq_getElem _ _ (by omega)]
      rw [hget]
      exact ih hkn
    · have hkeq : k = n := by omega
      subst hkeq
      rw [List.getD_eq_getElem _ _ (by simp [hlen]),
        List.getElem_append_right (by omega)]
      simp [hlen, prev]

theorem decidePCTLStarMC_eq_true_iff (inst : PCTLStarMCInstance) :
    decidePCTLStarMC inst = true ↔ inst ∈ pctlStarModelChecking := by
  have hmain : ∀ (hM : inst.dtmc.Valid) (hD : inst.dag.Valid inst.dtmc.numAP),
      vwTableVal (evalStarDAGTable inst.dtmc (dtmcDenom inst.dtmc) inst.dag.nodes)
        inst.dag.root inst.dtmc.init = true ↔
        inst.dag.toFormula.Sat (inst.dtmc.toNatDTMC hM) ⟨inst.dtmc.init, hM.2.1⟩ := by
    intro hM hD
    let M_sem := inst.dtmc.toNatDTMC hM
    let D := dtmcDenom inst.dtmc
    let nodes := inst.dag.nodes
    let build : ℕ → List (List Bool) :=
      fun k => k.fold (fun j _ tab => tab ++ [evalStarDAGRow inst.dtmc D nodes tab j]) []
    have htable : ∀ k ≤ nodes.length,
        ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
          ∀ s : Fin inst.dtmc.numStates,
            vwTableVal (build k) i s.1 = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M_sem s := by
      intro k hk
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi hst s
        have hget_row := fold_append_getD (k + 1)
          (fun j tab => evalStarDAGRow inst.dtmc D nodes tab j) [] hi
        have hget_s := fold_append_getD inst.dtmc.numStates
          (fun r _ => evalStarDAGState inst.dtmc D nodes (build i) i r) false s.2
        have hvw : vwTableVal (build (k + 1)) i s.1 =
            evalStarDAGState inst.dtmc D nodes (build i) i s.1 := by
          unfold build
          rw [vwTableVal_eq, hget_row]
          exact hget_s
        rw [hvw]
        have htab_i := ih (by omega)
        have hprev_i : ∀ r < i, (nodes.getD r (.stateAtom 0)).isState = true →
            ∀ s' : Fin inst.dtmc.numStates,
              vwTableVal (build i) r s'.1 = true ↔
                (PCTLStarDAG.unfoldState nodes r).Sat M_sem s' := by
          intro r hr hstr s'
          have hrk : r < k := by omega
          have hget1 := fold_append_getD i
            (fun j tab => evalStarDAGRow inst.dtmc D nodes tab j) [] hr
          have hget2 := fold_append_getD k
            (fun j tab => evalStarDAGRow inst.dtmc D nodes tab j) [] hrk
          have heq_val : vwTableVal (build i) r s'.1 = vwTableVal (build k) r s'.1 := by
            unfold build; simp only [vwTableVal_eq]; rw [hget1, hget2]
          rw [heq_val]
          exact htab_i r hrk hstr s'
        have hi_len : i < inst.dag.nodes.length := by dsimp only [nodes] at hk; omega
        have hv_i : (nodes.getD i (.stateAtom 0)).ValidAt nodes inst.dtmc.numAP i := by
          rw [List.getD_eq_getElem _ _ hi_len]
          exact hD.2.2 i hi_len
        unfold evalStarDAGState
        rw [PCTLStarDAG.unfoldState]
        cases hnd : nodes.getD i (.stateAtom 0) with
        | stateAtom p =>
          rw [hnd] at hv_i
          have hp : p < inst.dtmc.numAP := hv_i
          simp [PCTLStarState.Sat, M_sem, Set.mem_ofPred_eq, hp]
        | stateNeg j =>
          rw [hnd] at hv_i
          simp only [hv_i.1, ↓reduceDIte, PCTLStarState.Sat, Bool.not_eq_true', Bool.eq_false_iff,
            ne_eq]
          exact not_congr (hprev_i j hv_i.1 hv_i.2 s)
        | stateAnd j₁ j₂ =>
          rw [hnd] at hv_i
          simp only [hv_i.1, hv_i.2.1, and_self, ↓reduceDIte, PCTLStarState.Sat, Bool.and_eq_true]
          exact and_congr (hprev_i j₁ hv_i.1 hv_i.2.2.1 s) (hprev_i j₂ hv_i.2.1 hv_i.2.2.2 s)
        | stateOr j₁ j₂ =>
          rw [hnd] at hv_i
          simp only [hv_i.1, hv_i.2.1, and_self, ↓reduceDIte, PCTLStarState.Sat, Bool.or_eq_true]
          exact or_congr (hprev_i j₁ hv_i.1 hv_i.2.2.1 s) (hprev_i j₂ hv_i.2.1 hv_i.2.2.2 s)
        | stateImp j₁ j₂ =>
          rw [hnd] at hv_i
          simp only [hv_i.1, hv_i.2.1, and_self, ↓reduceDIte, PCTLStarState.Sat, Bool.or_eq_true,
            Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
          rw [hprev_i j₁ hv_i.1 hv_i.2.2.1 s, hprev_i j₂ hv_i.2.1 hv_i.2.2.2 s, imp_iff_not_or]
        | stateProb op lam j =>
          rw [hnd] at hv_i
          simp only [hv_i.2.2.1, ↓reduceDIte, PCTLStarState.Sat]
          have hvalid_pref :
              ∀ r < i, (nodes.getD r (.stateAtom 0)).ValidAt nodes inst.dtmc.numAP r := by
            intro r hr
            have hr_len : r < inst.dag.nodes.length := lt_trans hr hi_len
            rw [List.getD_eq_getElem _ _ hr_len]
            exact hD.2.2 r hr_len
          exact vwProbCompBool_eq_true_iff
            ⟨inst.dtmc, nodes, build i, i, D⟩
            hM rfl hvalid_pref hprev_i s ⟨j, hv_i.2.2.1⟩ hv_i.2.2.2 op lam
        | pathOfState _ | pathNeg _ | pathAnd _ _ | pathOr _ _ | pathImp _ _
        | pathNext _ | pathEventually _ | pathAlways _ =>
          rw [hnd] at hst; simp at hst
    exact htable nodes.length le_rfl inst.dag.root hD.1 hD.2.1 ⟨inst.dtmc.init, hM.2.1⟩
  rw [mem_pctlStarModelChecking_iff]
  unfold decidePCTLStarMC
  simp only [Bool.and_eq_true, checkValidDTMC_eq_true_iff, checkValidStarDAG_eq_true_iff]
  exact ⟨fun ⟨⟨hM, hD⟩, hv⟩ => ⟨hM, hD, (hmain hM hD).mp hv⟩,
    fun ⟨hM, hD, hs⟩ => ⟨⟨hM, hD⟩, (hmain hM hD).mpr hs⟩⟩

/-! ### Polynomial-Space Certificates and `PSPACE` Membership -/

section PSpaceMembership

private instance : Inhabited CompOp := ⟨.ge⟩
private instance : Inhabited RatDTMC := ⟨⟨1, 0, [[1]], 0, [[]]⟩⟩
private instance : Inhabited PCTLStarDAG := ⟨⟨[], 0⟩⟩

@[local fun_prop]
private theorem starDAGNode_toFields_poly'' :
    ComputableInPolyTime StarDAGNode.toFields encStarDAGNode encStarDAGNodeFields :=
  of_eq fun _ => rfl

attribute [local irreducible] encRat encIntBin encNat encUnary encRatDTMC
  encStarDAGNode encPCTLStarDAG encPCTLStarMCInstance encRPCTLStarMCInstance encVWParam
  vwScaledEntryNat vwReachBool vwSameSCCBool vwIsSingularBool vwAccSCCBool
  vwVRecBool vwReachesVRecBool vwVZeroBool vwIsSCCMinBool

private theorem binEq_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  (bool_and' (binary_le' hf hg) (binary_le' hg hf)).of_enc_eq fun x => congrArg encBool (by
    by_cases h : f x = g x
    · simp [h]
    · simp [h]; omega)

private theorem vwStateIdx_poly' {α : Type} {encIn : α ↪ List Bool}
    {P : α → VWParam} {u : α → ℕ}
    (hP : ComputableInPolyTime P encIn encVWParam)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun a => vwStateIdx (P a) (u a)) encIn encUnary := by
  have hn := encRatDTMC_numStates_polyTime (encVWParam_dtmc_polyTime hP)
  have h2k := binary_two_pow.comp (encVWParam_k_polyTime hP)
  exact binary_min_unary' hn (binary_div.comp (hu.prod h2k))

private theorem vwSysEntryMod_polySpace :
    ComputableInPolySpace
      (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) =>
        vwSysEntryMod q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encVWParam (encPair encUnary encUnary)) encNat)
        (encPair encNat encNat)) encNat := by
  let encA := encPair (encPair encVWParam (encPair encUnary encUnary)) encNat
  let encIn := encPair encA (encPair encNat encNat)
  have hP : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.1.1)
      encIn encVWParam := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hs0 : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.1.2.1)
      encIn encUnary := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hpr : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.1.2.2)
      encIn encUnary := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hp : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.2)
      encIn encNat := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hj : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hN := vwProdSize_poly.comp hP
  have hD := encVWParam_denom_polyTime hP
  have hA := vwScaledEntryNat_poly.comp (hP.prod (hi.prod hj))
  have h1p := binary_mod.comp ((const 1).prod hp)
  have hneg1p := binary_mod.comp ((binary_sub' hp h1p).prod hp)
  have hDp := binary_mod.comp (hD.prod hp)
  have hAp := binary_mod.comp (hA.prod hp)
  have hdiagD := (binEq_poly hi hj).ite hDp (const 0)
  have hsti := vwStateIdx_poly' hP hi
  have hstj := vwStateIdx_poly' hP hj
  have hsame := vwSameSCCBool_polySpace.comp
    (ComputableInPolySpace.of_polyTime (hP.prod (hi.prod hj)))
  have hv0 := vwVZeroBool_polySpace.comp (ComputableInPolySpace.of_polyTime (hP.prod hi))
  have hvrec := vwVRecBool_polySpace.comp (ComputableInPolySpace.of_polyTime (hP.prod hi))
  have hmin := vwIsSCCMinBool_polySpace.comp (ComputableInPolySpace.of_polyTime (hP.prod hi))
  have hbr_zero := ComputableInPolySpace.of_polyTime ((binEq_poly hi hj).ite h1p (const 0))
  have hbr_recMin :=
    ((ComputableInPolySpace.of_polyTime bool_and).comp
      ((ComputableInPolySpace.of_polyTime (unary_eq' hstj hsti)).prod hsame)).ite
      (ComputableInPolySpace.of_polyTime h1p) (ComputableInPolySpace.of_polyTime (const 0))
  have hsubA := hsame.ite (ComputableInPolySpace.of_polyTime hAp)
    (ComputableInPolySpace.of_polyTime (const 0))
  have hbr_recOther :=
    (ComputableInPolySpace.of_polyTime binary_mod).comp
      (((ComputableInPolySpace.of_polyTime binary_sub).comp
          ((ComputableInPolySpace.of_polyTime (binary_add' hdiagD hp)).prod hsubA)).prod
        (ComputableInPolySpace.of_polyTime hp))
  have hbr_unk := ComputableInPolySpace.of_polyTime
    (binary_mod.comp ((binary_sub' (binary_add' hdiagD hp) hAp).prod hp))
  have hbr_in := hv0.ite hbr_zero (hvrec.ite (hmin.ite hbr_recMin hbr_recOther) hbr_unk)
  have hbr_i := (ComputableInPolySpace.of_polyTime (binary_lt' hj hN)).ite hbr_in
    (ComputableInPolySpace.of_polyTime (const 0))
  have hlast_cond := bool_and' (unary_eq' hstj hs0) (binary_testBit hj hpr)
  have hbr_last := ComputableInPolySpace.of_polyTime
    ((binary_lt' hj hN).ite (hlast_cond.ite hneg1p (const 0)) h1p)
  have hbody := (ComputableInPolySpace.of_polyTime (binary_lt' hi hN)).ite hbr_i hbr_last
  exact ((ComputableInPolySpace.of_polyTime (binEq_poly hp (const 0))).ite
    (ComputableInPolySpace.of_polyTime (const 0)) hbody).congr fun q => by
    simp only [vwSysEntryMod, decide_eq_true_eq, Function.comp_apply]

private theorem vwSysUpdEntryMod_polySpace :
    ComputableInPolySpace
      (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) =>
        vwSysUpdEntryMod q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encVWParam (encPair encUnary encUnary)) encNat)
        (encPair encNat encNat)) encNat := by
  let encA := encPair (encPair encVWParam (encPair encUnary encUnary)) encNat
  let encIn := encPair encA (encPair encNat encNat)
  have hP : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.1.1)
      encIn encVWParam := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hp : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.1.2)
      encIn encNat := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.2.1)
      encIn encNat := (fst _ _).comp (snd _ _)
  have hj : ComputableInPolyTime (fun q : (((VWParam × ℕ × ℕ) × ℕ) × ℕ × ℕ) => q.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hN := vwProdSize_poly.comp hP
  have h1p := binary_mod.comp ((const 1).prod hp)
  have hvrec := vwVRecBool_polySpace.comp (ComputableInPolySpace.of_polyTime (hP.prod hi))
  have hmin := vwIsSCCMinBool_polySpace.comp (ComputableInPolySpace.of_polyTime (hP.prod hi))
  have hrhs_cond := (ComputableInPolySpace.of_polyTime bool_and).comp
    (((ComputableInPolySpace.of_polyTime bool_and).comp
      ((ComputableInPolySpace.of_polyTime (binary_lt' hi hN)).prod hvrec)).prod hmin)
  have hrhs := (ComputableInPolySpace.of_polyTime (binEq_poly hp (const 0))).ite
    (ComputableInPolySpace.of_polyTime (const 0))
    (hrhs_cond.ite (ComputableInPolySpace.of_polyTime h1p)
      (ComputableInPolySpace.of_polyTime (const 0)))
  exact ((ComputableInPolySpace.of_polyTime (binEq_poly hj hN)).ite hrhs
    vwSysEntryMod_polySpace).congr fun q => by
    simp only [vwSysUpdEntryMod, vwSysRHSEntryMod, decide_eq_true_eq, Function.comp_apply]

private theorem vwSysBoundBits_poly :
    ComputableInPolyTime (fun p : VWParam × ℚ => vwSysBoundBits p.1 p.2)
      (encPair encVWParam encRat) encNat := by
  unfold vwSysBoundBits
  let encIn := encPair encVWParam encRat
  have hP : ComputableInPolyTime (fun p : VWParam × ℚ => p.1) encIn encVWParam := fst _ _
  have hlam : ComputableInPolyTime (fun p : VWParam × ℚ => p.2) encIn encRat := snd _ _
  have hN1 := binary_add' (vwProdSize_poly.comp hP) (const 1)
  have hN1s := unary_to_binary.comp (binary_size.comp hN1)
  have hDs := unary_to_binary.comp (binary_size.comp (encVWParam_denom_polyTime hP))
  have hldens := unary_to_binary.comp (binary_size.comp (rat_den.comp hlam))
  have hlnums := unary_to_binary.comp (binary_size.comp (intBin_natAbs.comp (rat_num.comp hlam)))
  exact binary_add' (binary_add' (binary_add'
    (binary_mul.comp (hN1.prod (binary_add' (binary_add' hN1s hDs) (const 1)))) hldens) hlnums)
    (const 4)

private theorem vwDiffMod_polySpace :
    ComputableInPolySpace
      (fun q : ((VWParam × ℕ × ℕ) × ℚ) × ℕ =>
        vwDiffMod q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encVWParam (encPair encUnary encUnary)) encRat) encNat)
      encNat := by
  let encQ := encPair (encPair encVWParam (encPair encUnary encUnary)) encRat
  let encIn := encPair encQ encNat
  have hBase : ComputableInPolyTime
      (fun q : ((VWParam × ℕ × ℕ) × ℚ) × ℕ => (q.1.1, q.2))
      encIn (encPair (encPair encVWParam (encPair encUnary encUnary)) encNat) :=
    ((fst _ _).comp (fst _ _)).prod (snd _ _)
  have hlam : ComputableInPolyTime (fun q : ((VWParam × ℕ × ℕ) × ℚ) × ℕ => q.1.2)
      encIn encRat := (snd _ _).comp (fst _ _)
  have hp : ComputableInPolyTime (fun q : ((VWParam × ℕ × ℕ) × ℚ) × ℕ => q.2)
      encIn encNat := snd _ _
  have hdetDen0 := detModPrime_polySpace
    (dim := fun r : (VWParam × ℕ × ℕ) × ℕ => vwProdSize r.1.1 + 1)
    (modP := fun r : (VWParam × ℕ × ℕ) × ℕ => r.2)
    (binary_add' (vwProdSize_poly.comp ((fst _ _).comp (fst _ _))) (const 1))
    (snd _ _) vwSysEntryMod_polySpace
  have hdetNum0 := detModPrime_polySpace
    (dim := fun r : (VWParam × ℕ × ℕ) × ℕ => vwProdSize r.1.1 + 1)
    (modP := fun r : (VWParam × ℕ × ℕ) × ℕ => r.2)
    (binary_add' (vwProdSize_poly.comp ((fst _ _).comp (fst _ _))) (const 1))
    (snd _ _) vwSysUpdEntryMod_polySpace
  have hdd := hdetDen0.comp (ComputableInPolySpace.of_polyTime hBase)
  have hdn := hdetNum0.comp (ComputableInPolySpace.of_polyTime hBase)
  have hldenp := binary_mod.comp ((rat_den.comp hlam).prod hp)
  have hlnump := binary_mod.comp ((intBin_natAbs.comp (rat_num.comp hlam)).prod hp)
  have hneg : ComputableInPolyTime
      (fun q : ((VWParam × ℕ × ℕ) × ℚ) × ℕ => decide (q.1.2.num < 0)) encIn encBool :=
    intBin_lt' (rat_num.comp hlam) (const 0)
  have ht1 := (ComputableInPolySpace.of_polyTime binary_mul).comp
    ((ComputableInPolySpace.of_polyTime hldenp).prod hdn)
  have ht2 := (ComputableInPolySpace.of_polyTime binary_mul).comp
    ((ComputableInPolySpace.of_polyTime hlnump).prod hdd)
  have hposBr := (ComputableInPolySpace.of_polyTime binary_mod).comp
    (((ComputableInPolySpace.of_polyTime binary_sub).comp
      (((ComputableInPolySpace.of_polyTime binary_add).comp
          (((ComputableInPolySpace.of_polyTime binary_mod).comp
              (ht1.prod (ComputableInPolySpace.of_polyTime hp))).prod
            (ComputableInPolySpace.of_polyTime hp))).prod
        ((ComputableInPolySpace.of_polyTime binary_mod).comp
          (ht2.prod (ComputableInPolySpace.of_polyTime hp))))).prod
      (ComputableInPolySpace.of_polyTime hp))
  have hnegBr := (ComputableInPolySpace.of_polyTime binary_mod).comp
    (((ComputableInPolySpace.of_polyTime binary_add).comp (ht1.prod ht2)).prod
      (ComputableInPolySpace.of_polyTime hp))
  exact ((ComputableInPolySpace.of_polyTime (binEq_poly hp (const 0))).ite
    (ComputableInPolySpace.of_polyTime (const 0))
    ((ComputableInPolySpace.of_polyTime hneg).ite hnegBr hposBr)).congr fun q => by
    simp only [vwDiffMod, decide_eq_true_eq, Function.comp_apply]

attribute [local irreducible] vwSysEntryMod vwSysUpdEntryMod vwDiffMod

/-- `vwProbCompBool` is computable in `PolySpace`. -/
theorem vwProbCompBool_polySpace :
    ComputableInPolySpace
      (fun q : ((VWParam × ℕ × ℕ) × CompOp × ℚ) =>
        vwProbCompBool q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair encVWParam (encPair encUnary encUnary)) (encPair encCompOp encRat))
      encBool := by
  let encIn := encPair (encPair encVWParam (encPair encUnary encUnary)) (encPair encCompOp encRat)
  have hP : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × CompOp × ℚ => q.1.1)
      encIn encVWParam := (fst _ _).comp (fst _ _)
  have hbase : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × CompOp × ℚ => q.1)
      encIn (encPair encVWParam (encPair encUnary encUnary)) := fst _ _
  have hop : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × CompOp × ℚ => q.2.1)
      encIn encCompOp := (fst _ _).comp (snd _ _)
  have hlam : ComputableInPolyTime (fun q : (VWParam × ℕ × ℕ) × CompOp × ℚ => q.2.2)
      encIn encRat := (snd _ _).comp (snd _ _)
  have hdetDen0 := detModPrime_polySpace
    (dim := fun r : (VWParam × ℕ × ℕ) × ℕ => vwProdSize r.1.1 + 1)
    (modP := fun r : (VWParam × ℕ × ℕ) × ℕ => r.2)
    (binary_add' (vwProdSize_poly.comp ((fst _ _).comp (fst _ _))) (const 1))
    (snd _ _) vwSysEntryMod_polySpace
  have hdetDen := hdetDen0.comp (ComputableInPolySpace.of_polyTime
    ((hbase.comp (fst _ _)).prod (snd _ _)))
  have hdiff := vwDiffMod_polySpace.comp (ComputableInPolySpace.of_polyTime
    (((hbase.comp (fst _ _)).prod (hlam.comp (fst _ _))).prod (snd _ _)))
  have hm := vwSysBoundBits_poly.comp (hP.prod hlam)
  have hL := binary_add' (vwProdSize_poly.comp hP) (const 2)
  have hs_den := polySpaceSign_polySpace hm hL hdetDen
  have hs_diff := polySpaceSign_polySpace hm hL hdiff
  have hcmp : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × CompOp =>
        let s_rel :=
          if r.1.1 = 2 then r.1.2
          else if r.1.2 = 2 then 1
          else if r.1.2 = 1 then 2
          else 0
        match r.2 with
        | .lt => decide (s_rel = 1)
        | .le => decide (s_rel = 1) || decide (s_rel = 0)
        | .eq => decide (s_rel = 0)
        | .ge => decide (s_rel = 2) || decide (s_rel = 0)
        | .gt => decide (s_rel = 2))
      (encPair (encPair encNat encNat) encCompOp) encBool := by
    let encR := encPair (encPair encNat encNat) encCompOp
    have hd : ComputableInPolyTime (fun r : (ℕ × ℕ) × CompOp => r.1.1) encR encNat :=
      (fst _ _).comp (fst _ _)
    have hf : ComputableInPolyTime (fun r : (ℕ × ℕ) × CompOp => r.1.2) encR encNat :=
      (snd _ _).comp (fst _ _)
    have ho : ComputableInPolyTime (fun r : (ℕ × ℕ) × CompOp => r.2) encR encCompOp := snd _ _
    have hsrel : ComputableInPolyTime
        (fun r : (ℕ × ℕ) × CompOp =>
          if r.1.1 = 2 then r.1.2
          else if r.1.2 = 2 then 1
          else if r.1.2 = 1 then 2
          else 0) encR encNat :=
      ((binEq_poly hd (const 2)).ite hf
        ((binEq_poly hf (const 2)).ite (const 1)
          ((binEq_poly hf (const 1)).ite (const 2) (const 0)))).of_enc_eq fun _ =>
        congrArg encNat (by simp)
    refine finite_cases (input := encR) (output := encBool)
      (tag := fun r : (ℕ × ℕ) × CompOp => r.2)
      (branch := fun op r =>
        let s_rel :=
          if r.1.1 = 2 then r.1.2
          else if r.1.2 = 2 then 1
          else if r.1.2 = 1 then 2
          else 0
        match op with
        | .lt => decide (s_rel = 1)
        | .le => decide (s_rel = 1) || decide (s_rel = 0)
        | .eq => decide (s_rel = 0)
        | .ge => decide (s_rel = 2) || decide (s_rel = 0)
        | .gt => decide (s_rel = 2))
      ho fun op => ?_
    cases op
    · exact binEq_poly hsrel (const 1)
    · exact bool_or' (binEq_poly hsrel (const 1)) (binEq_poly hsrel (const 0))
    · exact binEq_poly hsrel (const 0)
    · exact bool_or' (binEq_poly hsrel (const 2)) (binEq_poly hsrel (const 0))
    · exact binEq_poly hsrel (const 2)
  exact ((ComputableInPolySpace.of_polyTime hcmp).comp
    ((hs_den.prod hs_diff).prod (ComputableInPolySpace.of_polyTime hop))).congr fun q => by
    simp only [vwProbCompBool, Function.comp_apply]

attribute [local irreducible] vwProbCompBool

private theorem evalStarDAGState_polySpace :
    ComputableInPolySpace
      (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ × ℕ =>
        evalStarDAGState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encPair
        (encPair (encPair encRatDTMC (encPair encNat (encList encStarDAGNode)))
          (encList (encList encBool)))
        (encPair encUnary encUnary)) encBool := by
  let encB := encPair (encPair encRatDTMC (encPair encNat (encList encStarDAGNode)))
    (encList (encList encBool))
  let encIn := encPair encB (encPair encUnary encUnary)
  have hM : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) ×
      ℕ × ℕ => q.1.1.1) encIn encRatDTMC := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) ×
      ℕ × ℕ => q.1.1.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hnodes : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) ×
      List (List Bool)) × ℕ × ℕ => q.1.1.2.2) encIn (encList encStarDAGNode) :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have htab : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) ×
      ℕ × ℕ => q.1.2) encIn (encList (encList encBool)) := (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) ×
      ℕ × ℕ => q.2.1) encIn encUnary := (fst _ _).comp (snd _ _)
  have hs : ComputableInPolyTime (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) ×
      ℕ × ℕ => q.2.2) encIn encUnary := (snd _ _).comp (snd _ _)
  have hnd := listGetDWithInput hnodes hidx (.stateAtom 0)
  have hf := starDAGNode_toFields_poly''.comp hnd
  have hkind := (fst _ _).comp hf
  have hi := (fst _ _).comp ((snd _ _).comp hf)
  have hj := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
  have hop := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hlam := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hvi := listGetDWithInput (listGetDWithInput htab hi []) hs false
  have hvj := listGetDWithInput (listGetDWithInput htab hj []) hs false
  have hparam : ComputableInPolyTime
      (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ × ℕ =>
        VWParam.mk q.1.1.1 q.1.1.2.2 q.1.2 q.2.1 q.1.1.2.1) encIn encVWParam :=
    encVWParam_mk_polyTime hM hnodes htab hidx hD
  have hprob := vwProbCompBool_polySpace.comp
    (ComputableInPolySpace.of_polyTime ((hparam.prod (hs.prod hi)).prod (hop.prod hlam)))
  have hcases : ComputableInPolySpace
      (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ × ℕ =>
        let f := (q.1.1.2.2.getD q.2.1 (.stateAtom 0)).toFields
        if f.1 = .stateAtom then q.1.1.1.labelAt q.2.2 f.2.1
        else if f.1 = .stateNeg then !(vwTableVal q.1.2 f.2.1 q.2.2)
        else if f.1 = .stateAnd then vwTableVal q.1.2 f.2.1 q.2.2 && vwTableVal q.1.2 f.2.2.1 q.2.2
        else if f.1 = .stateOr then vwTableVal q.1.2 f.2.1 q.2.2 || vwTableVal q.1.2 f.2.2.1 q.2.2
        else if f.1 = .stateImp then
          !(vwTableVal q.1.2 f.2.1 q.2.2) || vwTableVal q.1.2 f.2.2.1 q.2.2
        else if f.1 = .stateProb then
          vwProbCompBool ⟨q.1.1.1, q.1.1.2.2, q.1.2, q.2.1, q.1.1.2.1⟩
            q.2.2 f.2.1 f.2.2.2.1 f.2.2.2.2
        else false) encIn encBool := by
    have heqK (k : StarDAGNodeKind) :
        ComputableInPolyTime
          (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ × ℕ =>
            decide ((q.1.1.2.2.getD q.2.1 (.stateAtom 0)).toFields.1 = k)) encIn encBool :=
      (finite_cases (input := encStarDAGNodeKind) (output := encBool) (tag := id)
        (branch := fun k' _ => decide (k' = k)) id' fun k' => const _).comp hkind
    exact ((ComputableInPolySpace.of_polyTime (heqK .stateAtom)).ite
      (ComputableInPolySpace.of_polyTime (labelAt_poly hM hs hi))
      ((ComputableInPolySpace.of_polyTime (heqK .stateNeg)).ite
        (ComputableInPolySpace.of_polyTime (bool_not.comp hvi))
        ((ComputableInPolySpace.of_polyTime (heqK .stateAnd)).ite
          (ComputableInPolySpace.of_polyTime (bool_and' hvi hvj))
          ((ComputableInPolySpace.of_polyTime (heqK .stateOr)).ite
            (ComputableInPolySpace.of_polyTime (bool_or' hvi hvj))
            ((ComputableInPolySpace.of_polyTime (heqK .stateImp)).ite
              (ComputableInPolySpace.of_polyTime (bool_or' (bool_not.comp hvi) hvj))
              ((ComputableInPolySpace.of_polyTime (heqK .stateProb)).ite hprob
                (ComputableInPolySpace.of_polyTime (const false)))))))).congr fun q => by
      simp only [vwTableVal_eq, decide_eq_true_eq, Function.comp_apply]
  exact hcases.congr fun q => by
    unfold evalStarDAGState
    cases q.1.1.2.2.getD q.2.1 (.stateAtom 0) <;> rfl

attribute [local irreducible] evalStarDAGState

private theorem length_encList_encBool_le (l : List Bool) :
    (encList encBool l).length ≤ 4 * l.length := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 4 * 0
    simp
  | cons b l ih =>
    have hcons : (encList encBool (b :: l)).length =
        2 * (encBool b).length + 1 + (encList encBool l).length := by
      change (Turing.MultiTapeTM.frame (encBool b) ++ encList encBool l).length = _
      rw [List.length_append, length_frame]
    have hb : (encBool b).length = 1 := by cases b <;> rfl
    simp only [List.length_cons]
    omega

private theorem length_encList_encList_encBool_le (t : List (List Bool)) {n : ℕ}
    (h : ∀ r ∈ t, r.length ≤ n) :
    (encList (encList encBool) t).length ≤ t.length * (8 * n + 2) := by
  induction t with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (8 * n + 2)
    simp
  | cons r t ih =>
    have hcons : (encList (encList encBool) (r :: t)).length =
        2 * (encList encBool r).length + 1 + (encList (encList encBool) t).length := by
      change (Turing.MultiTapeTM.frame (encList encBool r) ++
        encList (encList encBool) t).length = _
      rw [List.length_append, length_frame]
    have hr := (length_encList_encBool_le r).trans (Nat.mul_le_mul_left 4 (h r (by simp)))
    have ht := ih fun r' hr' => h r' (by simp [hr'])
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem evalStarDAGRow_polySpace :
    ComputableInPolySpace
      (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ =>
        evalStarDAGRow q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair
        (encPair (encPair encRatDTMC (encPair encNat (encList encStarDAGNode)))
          (encList (encList encBool)))
        encUnary) (encList encBool) := by
  let encB := encPair (encPair encRatDTMC (encPair encNat (encList encStarDAGNode)))
    (encList (encList encBool))
  let encQ := encPair encB encUnary
  let encStep := encPair encQ (encPair encNat (encList encBool))
  have hstep : ComputableInPolySpace
      (fun r : (((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ) × ℕ × List Bool =>
        let s := min r.1.1.1.1.numStates r.2.1
        r.2.2 ++ [evalStarDAGState r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.1.1.2 r.1.2 s])
      encStep (encList encBool) := by
    have hB : ComputableInPolyTime (fun r : (((RatDTMC × ℕ × List StarDAGNode) ×
        List (List Bool)) × ℕ) × ℕ × List Bool => r.1.1) encStep encB :=
      (fst _ _).comp (fst _ _)
    have hidx : ComputableInPolyTime (fun r : (((RatDTMC × ℕ × List StarDAGNode) ×
        List (List Bool)) × ℕ) × ℕ × List Bool => r.1.2) encStep encUnary :=
      (snd _ _).comp (fst _ _)
    have hs_bin : ComputableInPolyTime (fun r : (((RatDTMC × ℕ × List StarDAGNode) ×
        List (List Bool)) × ℕ) × ℕ × List Bool => r.2.1) encStep encNat :=
      (fst _ _).comp (snd _ _)
    have hrow : ComputableInPolyTime (fun r : (((RatDTMC × ℕ × List StarDAGNode) ×
        List (List Bool)) × ℕ) × ℕ × List Bool => r.2.2) encStep (encList encBool) :=
      (snd _ _).comp (snd _ _)
    have hn := encRatDTMC_numStates_polyTime ((fst _ _).comp ((fst _ _).comp hB))
    have hs := binary_min_unary' hn hs_bin
    have hbit := evalStarDAGState_polySpace.comp
      (ComputableInPolySpace.of_polyTime (hB.prod (hidx.prod hs)))
    have happ : ComputableInPolyTime (fun p : List Bool × Bool => p.1 ++ [p.2])
        (encPair (encList encBool) encBool) (encList encBool) :=
      (listAppend encBool).comp ((fst _ _).prod ((cons encBool).comp ((snd _ _).prod (const []))))
    exact (ComputableInPolySpace.of_polyTime happ).comp
      ((ComputableInPolySpace.of_polyTime hrow).prod hbit)
  have hn_q : ComputableInPolyTime
      (fun q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ => q.1.1.1.numStates)
      encQ encUnary := encRatDTMC_numStates_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hfold := (ComputableInPolySpace.natFold_spec
    (step := fun (q : ((RatDTMC × ℕ × List StarDAGNode) × List (List Bool)) × ℕ) s row =>
      row ++ [evalStarDAGState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 (min q.1.1.1.numStates s)])
    (init := fun _ => []) (count := fun q => q.1.1.1.numStates)
    (bound := fun q => 4 * q.1.1.1.numStates)
    (unary_to_binary.comp hn_q) (ComputableInPolySpace.of_polyTime (const [])) hstep
    (fun _ i row => row.length = i) (fun _ => rfl) (fun _ _ _ _ h => by simp [h])
    ((PolyBounded.const 4).mul (by
      simpa only [encUnary_apply, List.length_replicate] using hn_q.polyBounded_length))
    (fun q i row hi hlen => (length_encList_encBool_le row).trans (by omega))).1
  exact hfold.congr fun q => by
    unfold evalStarDAGRow
    have hcongr : ∀ m ≤ q.1.1.1.numStates,
        m.fold (fun s _ row => row ++ [evalStarDAGState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2
          (min q.1.1.1.numStates s)]) [] =
        m.fold (fun s _ row => row ++ [evalStarDAGState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 s])
          [] := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (by omega), Nat.min_eq_right (by omega)]
    exact hcongr q.1.1.1.numStates le_rfl

attribute [local irreducible] evalStarDAGRow

private theorem evalStarDAGTable_polySpace :
    ComputableInPolySpace
      (fun q : RatDTMC × ℕ × List StarDAGNode => evalStarDAGTable q.1 q.2.1 q.2.2)
      (encPair encRatDTMC (encPair encNat (encList encStarDAGNode)))
      (encList (encList encBool)) := by
  let encQ := encPair encRatDTMC (encPair encNat (encList encStarDAGNode))
  let encStep := encPair encQ (encPair encNat (encList (encList encBool)))
  have hstep : ComputableInPolySpace
      (fun r : (RatDTMC × ℕ × List StarDAGNode) × ℕ × List (List Bool) =>
        let idx := min r.1.2.2.length r.2.1
        r.2.2 ++ [evalStarDAGRow r.1.1 r.1.2.1 r.1.2.2 r.2.2 idx])
      encStep (encList (encList encBool)) := by
    have hq : ComputableInPolyTime (fun r : (RatDTMC × ℕ × List StarDAGNode) × ℕ ×
        List (List Bool) => r.1) encStep encQ := fst _ _
    have hidx_bin : ComputableInPolyTime (fun r : (RatDTMC × ℕ × List StarDAGNode) × ℕ ×
        List (List Bool) => r.2.1) encStep encNat := (fst _ _).comp (snd _ _)
    have htab : ComputableInPolyTime (fun r : (RatDTMC × ℕ × List StarDAGNode) × ℕ ×
        List (List Bool) => r.2.2) encStep (encList (encList encBool)) :=
      (snd _ _).comp (snd _ _)
    have hlen := (ComputableInPolyTime.length encStarDAGNode).comp
      ((snd _ _).comp ((snd _ _).comp hq))
    have hidx := binary_min_unary' hlen hidx_bin
    have hrow := evalStarDAGRow_polySpace.comp
      (ComputableInPolySpace.of_polyTime ((hq.prod htab).prod hidx))
    have happ : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1 ++ [p.2])
        (encPair (encList (encList encBool)) (encList encBool)) (encList (encList encBool)) :=
      (listAppend (encList encBool)).comp
        ((fst _ _).prod ((cons (encList encBool)).comp ((snd _ _).prod (const []))))
    exact (ComputableInPolySpace.of_polyTime happ).comp
      ((ComputableInPolySpace.of_polyTime htab).prod hrow)
  have hlen_q : ComputableInPolyTime
      (fun q : RatDTMC × ℕ × List StarDAGNode => q.2.2.length) encQ encUnary :=
    (ComputableInPolyTime.length encStarDAGNode).comp ((snd _ _).comp (snd _ _))
  have hn_q : ComputableInPolyTime
      (fun q : RatDTMC × ℕ × List StarDAGNode => q.1.numStates) encQ encUnary :=
    encRatDTMC_numStates_polyTime (fst _ _)
  have hfold := (ComputableInPolySpace.natFold_spec
    (step := fun (q : RatDTMC × ℕ × List StarDAGNode) idx tab =>
      tab ++ [evalStarDAGRow q.1 q.2.1 q.2.2 tab (min q.2.2.length idx)])
    (init := fun _ => []) (count := fun q => q.2.2.length)
    (bound := fun q => q.2.2.length * (8 * q.1.numStates + 2))
    (unary_to_binary.comp hlen_q) (ComputableInPolySpace.of_polyTime (const [])) hstep
    (fun q i tab => tab.length = i ∧ ∀ r ∈ tab, r.length = q.1.numStates)
    (fun _ => ⟨rfl, by simp⟩)
    (fun q _ tab _ ⟨hlen, hrows⟩ => by
      refine ⟨by simp [hlen], fun r hr => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hrows r hr
      · unfold evalStarDAGRow
        exact fold_append_length q.1.numStates _)
    ((show PolyBounded (fun q => (encQ q).length) (fun q => q.2.2.length) from by
        simpa only [encUnary_apply, List.length_replicate] using hlen_q.polyBounded_length).mul
      (((PolyBounded.const 8).mul
        (show PolyBounded (fun q => (encQ q).length) (fun q => q.1.numStates) from by
          simpa only [encUnary_apply, List.length_replicate] using hn_q.polyBounded_length)).add
        (PolyBounded.const 2)))
    (fun q i tab hi ⟨hlen, hrows⟩ =>
      (length_encList_encList_encBool_le tab (fun r hr => (hrows r hr).le)).trans
        (Nat.mul_le_mul_right _ (by omega)))).1
  exact hfold.congr fun q => by
    unfold evalStarDAGTable
    have hcongr : ∀ m ≤ q.2.2.length,
        m.fold (fun idx _ tab =>
          tab ++ [evalStarDAGRow q.1 q.2.1 q.2.2 tab (min q.2.2.length idx)]) [] =
        m.fold (fun idx _ tab => tab ++ [evalStarDAGRow q.1 q.2.1 q.2.2 tab idx]) [] := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.fold_succ, Nat.fold_succ, ih (by omega), Nat.min_eq_right (by omega)]
    exact hcongr q.2.2.length le_rfl

/-- `decidePCTLStarMC` is computable in polynomial space. -/
theorem decidePCTLStarMC_polySpace :
    ComputableInPolySpace decidePCTLStarMC encPCTLStarMCInstance encBool := by
  have hM := encPCTLStarMCInstance_dtmc_polyTime id'
  have hdag := encPCTLStarMCInstance_dag_polyTime id'
  have hvalidM := checkValidDTMC_poly.comp hM
  have hvalidD := checkValidStarDAG_poly.comp ((encRatDTMC_numAP_polyTime hM).prod hdag)
  have htab := evalStarDAGTable_polySpace.comp
    (ComputableInPolySpace.of_polyTime
      (hM.prod ((dtmcDenom_poly.comp hM).prod (encPCTLStarDAG_nodes_polyTime hdag))))
  have hlookup : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ × ℕ => vwTableVal p.1 p.2.1 p.2.2)
      (encPair (encList (encList encBool)) (encPair encUnary encUnary)) encBool :=
    listGetDWithInput (listGetDWithInput (fst _ _) ((fst _ _).comp (snd _ _)) [])
      ((snd _ _).comp (snd _ _)) false
  have hval := (ComputableInPolySpace.of_polyTime hlookup).comp
    (htab.prod (ComputableInPolySpace.of_polyTime
      ((encPCTLStarDAG_root_polyTime hdag).prod (encRatDTMC_init_polyTime hM))))
  exact ((ComputableInPolySpace.of_polyTime bool_and).comp
    ((ComputableInPolySpace.of_polyTime (bool_and' hvalidM hvalidD)).prod hval)).congr
    fun inst => by
    simp [decidePCTLStarMC]

/-- **Theorem 3 (Upper Bound, `PCTL*(◇,□)`)**: `PCTL*(◇,□)` model checking is in `PSPACE`. -/
theorem pctlStarModelChecking_mem_PSPACE :
    pctlStarModelChecking ∈ Cslib.Complexity.PSPACE encPCTLStarMCInstance :=
  ⟨decidePCTLStarMC, decidePCTLStarMC_polySpace,
    fun inst => (decidePCTLStarMC_eq_true_iff inst).symm⟩

/-! ### Polynomial-Time Reduction `rPCTL* → PCTL*(◇,□)` and `rPCTL* ∈ PSPACE` -/

/-- Pad a `RatDTMC` with one dummy `false` atomic proposition if `numAP = 0`, preserving validity
and the semantic labeling on every state (with identical `numStates`, `init`, and `trans`). -/
@[expose] def padRatDTMCAP (M : RatDTMC) : RatDTMC where
  numStates := M.numStates
  init := M.init
  trans := M.trans
  numAP := if M.numAP = 0 then 1 else M.numAP
  label := if M.numAP = 0 then M.label.map (fun _ => [false]) else M.label

private theorem padRatDTMCAP_valid {M : RatDTMC} (hM : M.Valid) :
    (padRatDTMCAP M).Valid ∧ 0 < (padRatDTMCAP M).numAP := by
  by_cases h0 : M.numAP = 0
  · refine ⟨⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, ?_, ?_⟩, ?_⟩
    · simp [padRatDTMCAP, h0, hM.2.2.2.2.2.2.1]
    · intro r hr
      simp only [padRatDTMCAP, h0, ↓reduceIte, List.mem_map] at hr ⊢
      obtain ⟨_, _, rfl⟩ := hr
      rfl
    · simp [padRatDTMCAP, h0]
  · refine ⟨⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, ?_, ?_⟩, ?_⟩
    · simp [padRatDTMCAP, h0, hM.2.2.2.2.2.2.1]
    · intro r hr
      simp only [padRatDTMCAP, h0, ↓reduceIte] at hr ⊢
      exact hM.2.2.2.2.2.2.2 r hr
    · simp only [padRatDTMCAP, h0, ↓reduceIte]; omega

private theorem padRatDTMCAP_toNatDTMC {M : RatDTMC} (hM : M.Valid) :
    (padRatDTMCAP M).toNatDTMC (padRatDTMCAP_valid hM).1 = M.toNatDTMC hM := by
  refine DTMC.ext rfl ?_ ?_
  · funext s s'
    rw [RatDTMC.toNatDTMC_trans (padRatDTMCAP M) (padRatDTMCAP_valid hM).1 s s',
      RatDTMC.toNatDTMC_trans M hM s s']
    rfl
  · funext s
    ext p
    rw [RatDTMC.toNatDTMC_label (padRatDTMCAP M) (padRatDTMCAP_valid hM).1 s,
      RatDTMC.toNatDTMC_label M hM s]
    simp only [Set.mem_ofPred_eq]
    by_cases h0 : M.numAP = 0
    · simp only [padRatDTMCAP, h0, ↓reduceIte, Nat.not_lt_zero, false_and, iff_false, not_and]
      intro hp1
      have hi : s.1 < M.label.length := by rw [hM.2.2.2.2.2.2.1]; exact s.2
      have hget : (M.label.map fun _ => [false]).getD s.1 [] = [false] := by
        rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp
      rw [RatDTMC.labelAt_eq_getD, hget]
      have hp0 : p = 0 := by omega
      subst hp0; simp
    · simp [padRatDTMCAP, h0]

private theorem padRatDTMCAP_poly :
    ComputableInPolyTime padRatDTMCAP encRatDTMC encRatDTMC := by
  have h0 : ComputableInPolyTime (fun M : RatDTMC => decide (M.numAP = 0)) encRatDTMC encBool :=
    unary_eq' (encRatDTMC_numAP_polyTime id') (const 0)
  have hnumAP := h0.ite (const 1) (encRatDTMC_numAP_polyTime id')
  have hlab := h0.ite ((map (const [false])).comp (encRatDTMC_label_polyTime id'))
    (encRatDTMC_label_polyTime id')
  have hmk := encRatDTMC_mk_polyTime (encRatDTMC_numStates_polyTime id')
    (encRatDTMC_init_polyTime id') (encRatDTMC_trans_polyTime id') hnumAP hlab
  exact hmk.of_enc_eq fun M => congrArg encRatDTMC (by
    unfold padRatDTMCAP
    by_cases h : M.numAP = 0 <;> simp [h])

/-- Polynomial-time many-one reduction from `rPCTL*` model checking to `PCTL*(◇,□)` model checking
via Theorem 2 (`rpctlStarToPCTLStarDAG`). -/
@[expose] def rpctlStarToPCTLStarInst (inst : RPCTLStarMCInstance) : PCTLStarMCInstance :=
  if checkValidDTMC inst.dtmc && checkValidStarDAG inst.dtmc.numAP inst.dag then
    ⟨padRatDTMCAP inst.dtmc, rpctlStarToPCTLStarDAG 0 inst.dag inst.threshold⟩
  else
    ⟨⟨0, 0, [], 0, []⟩, ⟨[], 0⟩⟩

theorem rpctlStarToPCTLStarInst_poly :
    ComputableInPolyTime rpctlStarToPCTLStarInst encRPCTLStarMCInstance encPCTLStarMCInstance := by
  have hM := encRPCTLStarMCInstance_dtmc_polyTime id'
  have hdag := encRPCTLStarMCInstance_dag_polyTime id'
  have hthr := encRPCTLStarMCInstance_threshold_polyTime id'
  have hcond := bool_and' (checkValidDTMC_poly.comp hM)
    (checkValidStarDAG_poly.comp ((encRatDTMC_numAP_polyTime hM).prod hdag))
  have hyes := encPCTLStarMCInstance_mk_polyTime (padRatDTMCAP_poly.comp hM)
    (rpctlStarToPCTLStarDAG_computableInPolyTime.comp (((const 0).prod hdag).prod hthr))
  exact (hcond.ite hyes (const ⟨⟨0, 0, [], 0, []⟩, ⟨[], 0⟩⟩)).of_enc_eq fun inst =>
    congrArg encPCTLStarMCInstance (by
      unfold rpctlStarToPCTLStarInst
      simp only [Function.comp_apply])

theorem rpctlStarToPCTLStarInst_mem_iff (inst : RPCTLStarMCInstance) :
    inst ∈ rPCTLStarModelChecking ↔ rpctlStarToPCTLStarInst inst ∈ pctlStarModelChecking := by
  unfold rpctlStarToPCTLStarInst
  by_cases hvalid :
      (checkValidDTMC inst.dtmc && checkValidStarDAG inst.dtmc.numAP inst.dag) = true
  · simp only [hvalid, ↓reduceIte]
    rw [Bool.and_eq_true, checkValidDTMC_eq_true_iff, checkValidStarDAG_eq_true_iff] at hvalid
    obtain ⟨hM, hD⟩ := hvalid
    obtain ⟨hMp, hpos⟩ := padRatDTMCAP_valid hM
    have hD_pad : inst.dag.Valid (padRatDTMCAP inst.dtmc).numAP := by
      by_cases h0 : inst.dtmc.numAP = 0
      · refine ⟨hD.1, hD.2.1, fun k hk => ?_⟩
        have hvk := hD.2.2 k hk
        cases hnd : inst.dag.nodes[k] with
        | stateAtom p =>
          rw [hnd] at hvk
          rw [StarDAGNode.validAt_stateAtom] at hvk ⊢
          simp only [padRatDTMCAP, h0, ↓reduceIte]; omega
        | _ =>
          rw [hnd] at hvk; exact hvk
      · simpa [padRatDTMCAP, h0] using hD
    have hD_out : (rpctlStarToPCTLStarDAG 0 inst.dag inst.threshold).Valid
        (padRatDTMCAP inst.dtmc).numAP :=
      rpctlStarToPCTLStarDAG_valid 0 hpos inst.dag hD_pad inst.threshold
    rw [mem_rPCTLStarModelChecking_iff, mem_pctlStarModelChecking_iff]
    constructor
    · rintro ⟨_, _, hsat⟩
      refine ⟨hMp, hD_out, ?_⟩
      have hsem := rpctlStarToPCTLStarDAG_sem 0 inst.dag hD_pad inst.threshold
        ((padRatDTMCAP inst.dtmc).toNatDTMC hMp) ⟨(padRatDTMCAP inst.dtmc).init, hMp.2.1⟩
      rw [← hsem, padRatDTMCAP_toNatDTMC hM]
      exact hsat
    · rintro ⟨_, _, hsat⟩
      refine ⟨hM, hD, ?_⟩
      have hsem := rpctlStarToPCTLStarDAG_sem 0 inst.dag hD_pad inst.threshold
        ((padRatDTMCAP inst.dtmc).toNatDTMC hMp) ⟨(padRatDTMCAP inst.dtmc).init, hMp.2.1⟩
      rw [← hsem, padRatDTMCAP_toNatDTMC hM] at hsat
      exact hsat
  · simp only [Bool.not_eq_true] at hvalid
    simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
    rw [mem_rPCTLStarModelChecking_iff, mem_pctlStarModelChecking_iff]
    constructor
    · rintro ⟨hM, hD, _⟩
      have ht :
          (checkValidDTMC inst.dtmc && checkValidStarDAG inst.dtmc.numAP inst.dag) = true := by
        rw [Bool.and_eq_true, checkValidDTMC_eq_true_iff, checkValidStarDAG_eq_true_iff]
        exact ⟨hM, hD⟩
      exact False.elim (by rw [hvalid] at ht; cases ht)
    · rintro ⟨hM0, _, _⟩
      exact False.elim (Nat.lt_irrefl 0 hM0.1)

/-- Polynomial-time reducibility of `rPCTL*` model checking to `PCTL*(◇,□)` model checking. -/
theorem polyTimeReducible_rPCTLStar_to_pctlStar :
    Cslib.Complexity.PolyTimeReducible encRPCTLStarMCInstance encPCTLStarMCInstance
      rPCTLStarModelChecking pctlStarModelChecking :=
  ⟨rpctlStarToPCTLStarInst, rpctlStarToPCTLStarInst_poly, rpctlStarToPCTLStarInst_mem_iff⟩

/-- **Theorem 3 (Upper Bound, `rPCTL*`)**: `rPCTL*` model checking is in `PSPACE`. -/
theorem rpctlStarModelChecking_mem_PSPACE :
    rPCTLStarModelChecking ∈ Cslib.Complexity.PSPACE encRPCTLStarMCInstance :=
  ⟨fun inst => decidePCTLStarMC (rpctlStarToPCTLStarInst inst),
    decidePCTLStarMC_polySpace.comp
      (ComputableInPolySpace.of_polyTime rpctlStarToPCTLStarInst_poly),
    fun inst =>
      (rpctlStarToPCTLStarInst_mem_iff inst).trans
        (decidePCTLStarMC_eq_true_iff (rpctlStarToPCTLStarInst inst)).symm⟩

end PSpaceMembership

end Papers.arxiv_2306_05806

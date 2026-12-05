module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2310_08070.BlockCircuit
public import Papers.arxiv_2310_08070.BlockGE
public import Papers.arxiv_2310_08070.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Parity Learning Upper Bound (`arXiv:2310.08070`, Appendix C)

This module combines block circuits (`BlockCircuit.lean`) and block Gaussian elimination over
`ZMod 2` (`BlockGE.lean`) to prove Theorem 5 (`upperbound.tex:12-14`, `theo:multi-pass-algorithm`;
`intro.tex:57-59`): for every `n ≥ 1` and `2 ≤ q ≤ 2^n`, there exists a `q`-pass ordered
branching program for `n`-bit parity learning with length at most `q · n`, width at most
`2^(400 · n^2 / log₂ q)`, and success probability at least `1 / 4`.

## Main results

- `theo_multi_pass_algorithm`: Theorem 5 (`upperbound.tex:12-14`) / Theorem 3 (`intro.tex:57-59`).
-/

public section

namespace Papers.arxiv_2310_08070

open scoped Matrix

private def zmod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  fin_cases z <;> rfl

private def paritySignToZMod2 (s : ℤˣ) : ZMod 2 :=
  if s = -1 then 1 else 0

private theorem parityMatrix_mulVec_eq (n : ℕ) (a x : Fin n → Bool) :
    paritySignToZMod2 (parityMatrix n a x) =
      ∑ i : Fin n, boolToZMod2 (a i) * boolToZMod2 (x i) := by
  rw [parityMatrix_eq_prod]
  have hprod : ∀ s : Finset (Fin n),
      paritySignToZMod2 (∏ i ∈ s, if a i && x i then (-1 : ℤˣ) else 1) =
        ∑ i ∈ s, boolToZMod2 (a i) * boolToZMod2 (x i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [paritySignToZMod2]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih]
      set p := ∏ j ∈ s, if a j && x j then (-1 : ℤˣ) else 1
      have hp : p = 1 ∨ p = -1 := Int.units_eq_one_or p
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hp with hp | hp <;> cases a i <;> cases x i <;>
        simp [hp, paritySignToZMod2, boolToZMod2, h11]
  exact hprod Finset.univ

private def encodeOptMat {b : ℕ} (om : Option (Matrix (Fin b) (Fin b) (ZMod 2))) :
    Fin (b * b + 1) → Bool :=
  fun k =>
    if hk : k.val < b * b then
      match om with
      | none => false
      | some M =>
        have hb : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hk
        zmod2ToBool (M ⟨k.val / b, Nat.div_lt_of_lt_mul hk⟩ ⟨k.val % b, Nat.mod_lt _ hb⟩)
    else
      om.isSome

private def decodeOptMat {b : ℕ} (bits : Fin (b * b + 1) → Bool) :
    Option (Matrix (Fin b) (Fin b) (ZMod 2)) :=
  if bits ⟨b * b, Nat.lt_succ_self _⟩ then
    some (Matrix.of fun r c =>
      boolToZMod2 (bits ⟨r.val * b + c.val, by have := r.isLt; have := c.isLt; nlinarith⟩))
  else none

private theorem decodeOptMat_encodeOptMat {b : ℕ}
    (om : Option (Matrix (Fin b) (Fin b) (ZMod 2))) :
    decodeOptMat (encodeOptMat om) = om := by
  cases om with
  | none => simp [decodeOptMat, encodeOptMat]
  | some M =>
    simp only [decodeOptMat, encodeOptMat, lt_irrefl, ↓reduceDIte, Option.isSome_some,
      ↓reduceIte, Option.some.injEq]
    ext r c
    have hlt : r.val * b + c.val < b * b := by have := r.isLt; have := c.isLt; nlinarith
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 r
    simp only [Matrix.of_apply, hlt, ↓reduceDIte]
    have hdiv : (r.val * b + c.val) / b = r.val := by
      rw [mul_comm r.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : (r.val * b + c.val) % b = c.val := by
      rw [mul_comm r.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, Fin.eta, boolToZMod2_zmod2ToBool]

private noncomputable def blockGEWire (K b : ℕ) :
    (s : ℕ) → s ≤ K → Fin K → Fin (K + 1) → BlockWire (K * (K + 1)) (b * b + 1) s
  | 0, _, j, k =>
    BlockWire.input 0 ⟨j.val * (K + 1) + k.val, by have := j.isLt; have := k.isLt; nlinarith⟩
  | s + 1, hs, j, k => by
    classical
    let prev := blockGEWire K b s (Nat.le_of_succ_le hs)
    let p : Fin K := ⟨s, hs⟩
    let p' : Fin (K + 1) := ⟨s, Nat.lt_succ_of_lt hs⟩
    exact BlockWire.gate ⟨4, by norm_num⟩
      (fun idx => match idx with
        | ⟨0, _⟩ => prev p p'
        | ⟨1, _⟩ => prev p k
        | ⟨2, _⟩ => prev j p'
        | ⟨3, _⟩ => prev j k)
      (fun args =>
        encodeOptMat <|
          match decodeOptMat (args ⟨0, by norm_num⟩), decodeOptMat (args ⟨1, by norm_num⟩),
                decodeOptMat (args ⟨2, by norm_num⟩), decodeOptMat (args ⟨3, by norm_num⟩) with
          | some piv, some row_pk, some col_jp, some cur_jk =>
            if IsUnit piv.det then
              if j = p then some (piv⁻¹ * row_pk)
              else some (cur_jk - col_jp * piv⁻¹ * row_pk)
            else none
          | _, _, _, _ => none)

private theorem blockGEWire_eval (K b : ℕ)
    (M₀ : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)))
    (s : ℕ) (hs : s ≤ K) (j : Fin K) (k : Fin (K + 1)) :
    (blockGEWire K b s hs j k).eval
      (fun idx => encodeOptMat (M₀
        ⟨idx.val / (K + 1), Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm K (K + 1)])⟩
        ⟨idx.val % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩)) =
    encodeOptMat (blockGERun M₀ s hs j k) := by
  classical
  induction s generalizing j k with
  | zero =>
    simp only [blockGEWire, BlockWire.eval_input, blockGERun_zero]
    have hdiv : (j.val * (K + 1) + k.val) / (K + 1) = j.val := by
      rw [mul_comm j.val (K + 1), Nat.mul_add_div (Nat.succ_pos K), Nat.div_eq_of_lt k.isLt,
        add_zero]
    have hmod : (j.val * (K + 1) + k.val) % (K + 1) = k.val := by
      rw [mul_comm j.val (K + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    simp only [hdiv, hmod, Fin.eta]
  | succ s ih =>
    have hs' : s ≤ K := Nat.le_of_succ_le hs
    simp only [blockGEWire, BlockWire.eval_gate, blockGERun_succ, blockGEStep_apply]
    simp only [ih hs' ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩, ih hs' ⟨s, hs⟩ k,
      ih hs' j ⟨s, Nat.lt_succ_of_lt hs⟩, ih hs' j k, decodeOptMat_encodeOptMat]
    congr 1
    cases blockGERun M₀ s hs' ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ <;>
      cases blockGERun M₀ s hs' ⟨s, hs⟩ k <;>
      cases blockGERun M₀ s hs' j ⟨s, Nat.lt_succ_of_lt hs⟩ <;>
      cases blockGERun M₀ s hs' j k <;>
      simp

private theorem exists_single_trial_bp {n K b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hK : 0 < K) (hKb : n ≤ K * b) :
    ∃ B : MultiPassOrderedBP (K * 4 ^ K) n (Fin (2 ^ (8 * K * (b * b + 1))))
      ((Fin n → Bool) × ℤˣ) (Option (Fin n → Bool)),
      ∀ (x : Fin n → Bool) (a : Fin n → Fin n → Bool),
        let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => boolToZMod2 (a i j)
        (PivotsOK (K := K) (b := b) A K le_rfl →
          B.eval (fun i => (a i, parityMatrix n (a i) x)) = some x) ∧
        (∀ y : Fin n → Bool,
          B.eval (fun i => (a i, parityMatrix n (a i) x)) = some y → y = x) := by
  classical
  let c := b * b + 1
  let C : BlockCircuit (K * (K + 1)) K c K :=
    ⟨fun j => blockGEWire K b K le_rfl j ⟨K, Nat.lt_succ_self K⟩⟩
  let eBlock : (Fin c → Bool) ≃ Fin (2 ^ c) :=
    (Fintype.equivFin (Fin c → Bool)).trans (finCongr (by simp))
  let extract : Fin (K * (K + 1)) →
      MultiPassOrderedBP 1 n (Fin (2 ^ c)) ((Fin n → Bool) × ℤˣ) (Fin c → Bool) :=
    fun idx =>
      let j : Fin K :=
        ⟨idx.val / (K + 1), Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm K (K + 1)])⟩
      let k : Fin (K + 1) := ⟨idx.val % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
      let initMat : Matrix (Fin b) (Fin b) (ZMod 2) :=
        if hk : k.val < K then
          Matrix.of fun r col =>
            if j.val * b + r.val < n then 0
            else if j.val * b + r.val = k.val * b + col.val then 1 else 0
        else 0
      { start := eBlock (encodeOptMat (some initMat))
        step := fun _ pos s sample =>
          if hrow : j.val * b ≤ pos.val ∧ pos.val < j.val * b + b then
            let r : Fin b := ⟨pos.val - j.val * b, by omega⟩
            let M := (decodeOptMat (eBlock.symm s)).getD 0
            let M' : Matrix (Fin b) (Fin b) (ZMod 2) :=
              if hk : k.val < K then
                Matrix.of fun r' col =>
                  if r' = r then
                    if hc : k.val * b + col.val < n then
                      boolToZMod2 (sample.1 ⟨k.val * b + col.val, hc⟩)
                    else 0
                  else M r' col
              else
                Matrix.of fun r' col =>
                  if r' = r ∧ col.val = 0 then paritySignToZMod2 sample.2
                  else M r' col
            eBlock (encodeOptMat (some M'))
          else s
        output := fun s => eBlock.symm s }
  have hextract : ∀ (idx : Fin (K * (K + 1))) (x : Fin n → Bool) (a : Fin n → Fin n → Bool),
      (extract idx).eval (fun i => (a i, parityMatrix n (a i) x)) =
        encodeOptMat (initAugBlocks (K := K) (b := b)
          (Matrix.of fun i j => boolToZMod2 (a i j))
          (fun i => paritySignToZMod2 (parityMatrix n (a i) x))
          ⟨idx.val / (K + 1), Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm K (K + 1)])⟩
          ⟨idx.val % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩) := by
    intro idx x a
    set j : Fin K :=
      ⟨idx.val / (K + 1), Nat.div_lt_of_lt_mul (by linarith [idx.isLt, mul_comm K (K + 1)])⟩
    set k : Fin (K + 1) := ⟨idx.val % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
    set A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => boolToZMod2 (a i j)
    set rhs : Fin n → ZMod 2 := fun i => paritySignToZMod2 (parityMatrix n (a i) x)
    set target : Matrix (Fin b) (Fin b) (ZMod 2) :=
      if hk : k.val < K then matBlock (padMatrix (K := K) (b := b) A) j ⟨k.val, hk⟩
      else vecToBlock (vecBlock (padVec (K := K) (b := b) rhs) j)
    have hinv : ∀ (t : ℕ) (ht : t ≤ n),
        ∃ M : Matrix (Fin b) (Fin b) (ZMod 2),
          (extract idx).runPassPrefix (fun i => (a i, parityMatrix n (a i) x))
            ⟨0, Nat.zero_lt_one⟩ (extract idx).start t ht = eBlock (encodeOptMat (some M)) ∧
          ∀ r col : Fin b, M r col =
            if j.val * b + r.val < t then target r col
            else if hk : k.val < K then
              if j.val * b + r.val < n then 0
              else if j.val * b + r.val = k.val * b + col.val then 1 else 0
            else 0 := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨_, MultiPassOrderedBP.runPassPrefix_zero _ _ _ _ ht, fun r col => ?_⟩
        simp only [Nat.not_lt_zero, ↓reduceIte]
        by_cases hk : idx.val % (K + 1) < K <;> simp [hk, j, k]
      | succ t iht =>
        obtain ⟨M, hMrun, hMval⟩ := iht (Nat.le_of_succ_le ht)
        rw [MultiPassOrderedBP.runPassPrefix_succ, hMrun]
        by_cases hrow : j.val * b ≤ t ∧ t < j.val * b + b
        · have hrow' : idx.val / (K + 1) * b ≤ t ∧ t < idx.val / (K + 1) * b + b := hrow
          simp only [extract, hrow', and_self, ↓reduceDIte, Equiv.symm_apply_apply,
            decodeOptMat_encodeOptMat, Option.getD_some]
          refine ⟨_, rfl, fun r col => ?_⟩
          by_cases heq : r.val = t - j.val * b
          · have hlt : j.val * b + r.val < t + 1 := by omega
            have hteq : j.val * b + r.val = t := by omega
            have hreq : r = ⟨t - idx.val / (K + 1) * b, by omega⟩ := Fin.ext heq
            have hfin_t : (⟨t, ht⟩ : Fin n) =
                ⟨idx.val / (K + 1) * b + (t - idx.val / (K + 1) * b), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [hlt, ↓reduceIte]
            by_cases hk : idx.val % (K + 1) < K
            · simp only [hk, ↓reduceDIte, Matrix.of_apply, hreq, ↓reduceIte,
                target, matBlock_apply, padMatrix_apply, A, j, k]
              simp only [show idx.val / (K + 1) * b + (t - idx.val / (K + 1) * b) < n by omega,
                ↓reduceDIte]
              by_cases hc : idx.val % (K + 1) * b + col.val < n
              · simp only [hc, ↓reduceDIte, hfin_t]
              · simp [hc]
            · simp only [hk, ↓reduceDIte, Matrix.of_apply, hreq, true_and,
                target, vecToBlock_apply, vecBlock_apply, padVec_apply, rhs, j, k]
              by_cases hc0 : col.val = 0
              · simp only [hc0, ↓reduceIte,
                  show idx.val / (K + 1) * b + (t - idx.val / (K + 1) * b) < n by omega,
                  ↓reduceDIte, hfin_t]
              · simp only [hc0, ↓reduceIte]
                rw [← hreq, hMval r col]
                simp [hteq, k, hk]
          · have hne : r ≠ ⟨t - idx.val / (K + 1) * b, by omega⟩ := fun h =>
              heq (congrArg Fin.val h)
            have hiff : j.val * b + r.val < t ↔ j.val * b + r.val < t + 1 := by omega
            by_cases hk : idx.val % (K + 1) < K
            · simp only [hk, ↓reduceDIte, Matrix.of_apply, hne, ↓reduceIte, hMval r col]
              by_cases hlt : j.val * b + r.val < t
              · simp [hlt, hiff.mp hlt]
              · simp [hlt, mt hiff.mpr hlt]
            · simp only [hk, ↓reduceDIte, Matrix.of_apply, hne, false_and, ↓reduceIte,
                hMval r col]
              by_cases hlt : j.val * b + r.val < t
              · simp [hlt, hiff.mp hlt]
              · simp [hlt, mt hiff.mpr hlt]
        · have hrow' : ¬ (idx.val / (K + 1) * b ≤ t ∧ t < idx.val / (K + 1) * b + b) := hrow
          refine ⟨M, ?_, fun r col => ?_⟩
          · simp only [extract, hrow', ↓reduceDIte]
          · have hiff : j.val * b + r.val < t ↔ j.val * b + r.val < t + 1 := by
              have := r.isLt; omega
            rw [hMval r col]
            by_cases hlt : j.val * b + r.val < t
            · simp [hlt, hiff.mp hlt]
            · simp [hlt, mt hiff.mpr hlt]
    obtain ⟨M, hMrun, hMval⟩ := hinv n le_rfl
    have hMeq : M = target := by
      ext r col
      rw [hMval r col]
      by_cases hlt : j.val * b + r.val < n
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, target]
        by_cases hk : k.val < K
        · simp only [hk, ↓reduceDIte, matBlock_apply, padMatrix_apply, hlt]
          have hfin_iff : (⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩ :
              Fin (K * b)) =
              ⟨k.val * b + col.val, by have := col.isLt; nlinarith⟩ ↔
              j.val * b + r.val = k.val * b + col.val :=
            ⟨congrArg Fin.val, fun h => Fin.ext h⟩
          simp [hfin_iff]
        · simp [hk, vecToBlock_apply, vecBlock_apply, padVec_apply, hlt]
    have htarget : some target = initAugBlocks (K := K) (b := b) A rhs j k := by
      rw [initAugBlocks_apply]
      dsimp only [target]
      split_ifs <;> rfl
    rw [MultiPassOrderedBP.eval_eq, MultiPassOrderedBP.runPasses_succ,
      MultiPassOrderedBP.runPasses_zero, MultiPassOrderedBP.runPass_eq_runPassPrefix,
      hMrun, hMeq, ← htarget]
    simp only [extract, Equiv.symm_apply_apply]
  obtain ⟨B0, hB0⟩ := blockCircuit_stream_transfer hn extract C
  have hW_eq : 4 * c * (K + K) = 8 * K * (b * b + 1) := by dsimp only [c]; ring
  let readOut : (Fin K → Fin c → Bool) → Option (Fin n → Bool) := fun blks =>
    if h : ∀ j : Fin K, (decodeOptMat (blks j)).isSome then
      some fun i =>
        let j : Fin K :=
          ⟨i.val / b, Nat.div_lt_of_lt_mul (by linarith [i.isLt, hKb, mul_comm K b])⟩
        let r : Fin b := ⟨i.val % b, Nat.mod_lt _ hb⟩
        zmod2ToBool (((decodeOptMat (blks j)).get (h j)) r ⟨0, hb⟩)
    else none
  have hW0_ne : Nonempty (Fin (2 ^ (4 * c * (K + K)))) := ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
  let B : MultiPassOrderedBP (K * 4 ^ K) n (Fin (2 ^ (8 * K * (b * b + 1))))
      ((Fin n → Bool) × ℤˣ) (Option (Fin n → Bool)) :=
    (B0.embedStates (finCongr (by rw [hW_eq])).toEmbedding).mapOutput readOut
  have hB_eval : ∀ inp, B.eval inp = readOut (B0.eval inp) := fun inp => by
    rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_embedStates]
  refine ⟨B, fun x a => ?_⟩
  set A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => boolToZMod2 (a i j)
  set rhs : Fin n → ZMod 2 := fun i => paritySignToZMod2 (parityMatrix n (a i) x)
  have hAx : A *ᵥ (fun i => boolToZMod2 (x i)) = rhs := by
    funext i
    simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact (parityMatrix_mulVec_eq n (a i) x).symm
  have hB0_eq : ∀ j : Fin K,
      decodeOptMat (B0.eval (fun i => (a i, parityMatrix n (a i) x)) j) =
        blockGERun (initAugBlocks (K := K) (b := b) A rhs) K le_rfl j ⟨K, Nat.lt_succ_self K⟩ := by
    intro j
    rw [hB0, BlockCircuit.eval_apply]
    simp only [C, hextract]
    rw [blockGEWire_eval, decodeOptMat_encodeOptMat]
  have hsound : ∀ hsome : ∀ j : Fin K,
      (decodeOptMat (B0.eval (fun i => (a i, parityMatrix n (a i) x)) j)).isSome,
      PivotsOK (K := K) (b := b) A K le_rfl := by
    intro hsome
    rw [pivotsOK_iff]
    intro i
    by_contra hfail
    have hnone_step : ∀ (s : ℕ) (hs : s ≤ K), i.val < s → ∀ j k,
        blockGERun (initAugBlocks (K := K) (b := b) A rhs) s hs j k = none := by
      intro s hs hlt
      induction s with
      | zero => omega
      | succ s ihs =>
        intro j k
        by_cases hlt' : i.val < s
        · simp only [blockGERun_succ, blockGEStep_apply, ihs (Nat.le_of_succ_le hs) hlt']
        · have heq : s = i.val := by omega
          subst heq
          simp only [blockGERun_succ, blockGEStep_apply]
          cases hcur : blockGERun (initAugBlocks (K := K) (b := b) A rhs) i.val
              (Nat.le_of_succ_le hs) ⟨i.val, hs⟩ ⟨i.val, Nat.lt_succ_of_lt hs⟩ with
          | none => rfl
          | some P =>
            have hnotu : ¬ IsUnit P.det := by
              intro hu
              apply hfail
              refine ⟨P, ?_, hu⟩
              rw [← blockGERun_A_indep_rhs A rhs i.val (Nat.le_of_succ_le hs)
                ⟨i.val, hs⟩ ⟨i.val, hs⟩]
              exact hcur
            cases blockGERun (initAugBlocks (K := K) (b := b) A rhs) i.val (Nat.le_of_succ_le hs)
              ⟨i.val, hs⟩ k <;>
            cases blockGERun (initAugBlocks (K := K) (b := b) A rhs) i.val (Nat.le_of_succ_le hs)
              j ⟨i.val, Nat.lt_succ_of_lt hs⟩ <;>
            cases blockGERun (initAugBlocks (K := K) (b := b) A rhs) i.val (Nat.le_of_succ_le hs)
              j k <;>
            simp only [ite_eq_right_iff]
            exact fun h1 => absurd h1 hnotu
    have h0 := hsome ⟨0, hK⟩
    rw [hB0_eq ⟨0, hK⟩, hnone_step K le_rfl i.isLt] at h0
    simp at h0
  have hrec : PivotsOK (K := K) (b := b) A K le_rfl →
      B.eval (fun i => (a i, parityMatrix n (a i) x)) = some x := by
    intro hok
    rw [hB_eval]
    have hsome : ∀ j : Fin K,
        (decodeOptMat (B0.eval (fun i => (a i, parityMatrix n (a i) x)) j)).isSome := by
      intro j
      rw [hB0_eq j, blockGE_correct hb hKb A (fun i => boolToZMod2 (x i)) rhs hAx hok j]
      rfl
    dsimp only [readOut]
    split_ifs
    congr 1
    funext i
    have hjlt : i.val / b < K := Nat.div_lt_of_lt_mul (by linarith [i.isLt, hKb, mul_comm K b])
    have heq :=
      blockGE_correct hb hKb A (fun i => boolToZMod2 (x i)) rhs hAx hok ⟨i.val / b, hjlt⟩
    have hget : (decodeOptMat (B0.eval (fun i => (a i, parityMatrix n (a i) x))
        ⟨i.val / b, hjlt⟩)).get (hsome ⟨i.val / b, hjlt⟩) =
        vecToBlock (vecBlock (padVec (K := K) (b := b) (fun t => boolToZMod2 (x t)))
          ⟨i.val / b, hjlt⟩) := by
      apply Option.some.inj
      rw [Option.some_get, hB0_eq, heq]
    rw [hget]
    simp only [vecToBlock_apply, vecBlock_apply, padVec_apply, ↓reduceIte]
    have hidx : i.val / b * b + i.val % b = i.val := by
      rw [mul_comm]; exact Nat.div_add_mod i.val b
    have hlt : i.val / b * b + i.val % b < n := by rw [hidx]; exact i.isLt
    simp only [hlt, ↓reduceDIte, zmod2ToBool_boolToZMod2]
    congr 1
    exact Fin.ext hidx
  refine ⟨hrec, fun y hy => ?_⟩
  rw [hB_eval] at hy
  by_cases hsome : ∀ j : Fin K,
      (decodeOptMat (B0.eval (fun i => (a i, parityMatrix n (a i) x)) j)).isSome
  · have hok := hsound hsome
    have hrx := hrec hok
    rw [hB_eval] at hrx
    exact Option.some.inj (hy.symm.trans hrx)
  · simp [readOut, hsome] at hy

private theorem unifProb_exists_independent_ge {α : Type*} [Fintype α] [Nonempty α]
    (M : ℕ) (E : α → Prop) {p : ℝ} (hp : p ≤ unifProb E) :
    1 - (1 - p) ^ M ≤ unifProb (fun f : Fin M → α => ∃ t : Fin M, E (f t)) := by
  classical
  have hnot_eq : unifProb (fun f : Fin M → α => ¬ ∃ t : Fin M, E (f t)) =
      (1 - unifProb E) ^ M := by
    induction M with
    | zero =>
      rw [pow_zero]
      have : unifProb (fun f : Fin 0 → α => ¬ ∃ t : Fin 0, E (f t)) =
          unifProb (fun _ : Fin 0 → α => True) :=
        unifProb_congr fun _ => by simp
      rw [this, unifProb_true]
    | succ M ih =>
      let e : (Fin (M + 1) → α) ≃ α × (Fin M → α) :=
        { toFun := fun f => (f 0, fun t => f t.succ)
          invFun := fun pair => Fin.cons pair.1 pair.2
          left_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, g⟩ => by ext <;> simp }
      rw [← unifProb_equiv e.symm]
      have hcongr : (fun pair : α × (Fin M → α) => ¬ ∃ t : Fin (M + 1), E (e.symm pair t)) =
          fun pair => (¬ E pair.1) ∧ (¬ ∃ t : Fin M, E (pair.2 t)) := by
        funext ⟨a, g⟩
        simp only [e, Equiv.coe_fn_symm_mk, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
          not_or]
      rw [hcongr,
        unifProb_prod_and (E₁ := fun a : α => ¬ E a)
          (E₂ := fun g : Fin M → α => ¬ ∃ t : Fin M, E (g t)),
        unifProb_not, ih, pow_succ']
  rw [show unifProb (fun f : Fin M → α => ∃ t : Fin M, E (f t)) =
      1 - unifProb (fun f : Fin M → α => ¬ ∃ t : Fin M, E (f t)) by
        rw [unifProb_not]; ring, hnot_eq]
  have h0 : 0 ≤ 1 - unifProb E := by linarith [unifProb_le_one E]
  have h1 : 1 - unifProb E ≤ 1 - p := by linarith
  linarith [pow_le_pow_left₀ h0 h1 M]

private theorem learningBP_runPasses_eq_of_eq {q T : ℕ} {V A X : Type*}
    (B : LearningBP q T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ q) (hk₂ : k₂ ≤ q) :
    B.runPasses M x a k₁ hk₁ = B.runPasses M x a k₂ hk₂ := by
  subst h; rfl

/-- Helper for `theo_multi_pass_algorithm` in the main regime `32 ≤ q ≤ 2^n`: given parameters
`K, b, M, P` with `M * P ≤ q` and a single-trial `P`-pass program `B1`, construct the `q`-pass
amplified program running `M` independent trials on `M * n` samples. -/
private theorem exists_amplified_bp {n q K b M P W1 : ℕ}
    (hn0 : 0 < n) (hM_pos : 0 < M) (hP_pos : 0 < P) (hMP_le_q : M * P ≤ q)
    (B1 : MultiPassOrderedBP P n (Fin W1) ((Fin n → Bool) × ℤˣ) (Option (Fin n → Bool)))
    (hB1 : ∀ (x : Fin n → Bool) (a : Fin n → Fin n → Bool),
      let A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => boolToZMod2 (a i j)
      (PivotsOK (K := K) (b := b) A K le_rfl →
        B1.eval (fun i => (a i, parityMatrix n (a i) x)) = some x) ∧
      (∀ y : Fin n → Bool,
        B1.eval (fun i => (a i, parityMatrix n (a i) x)) = some y → y = x)) :
    ∃ B : LearningBP q (M * n) (Fin ((2 ^ n + 1) * W1)) (Fin n → Bool) (Fin n → Bool),
      ∀ (x : Fin n → Bool) (a : Fin (M * n) → Fin n → Bool),
        (∃ t : Fin M,
          PivotsOK (K := K) (b := b)
            (Matrix.of fun r c => boolToZMod2
              (a ⟨t.val * n + r.val, by
                have hle : (t.val + 1) * n ≤ M * n := Nat.mul_le_mul_right n t.isLt
                have hadd : (t.val + 1) * n = t.val * n + n := by ring
                have := r.isLt; omega⟩ c))
            K le_rfl) →
        B.eval (parityMatrix n) x a = x := by
  classical
  let W := (2 ^ n + 1) * W1
  let eState : Option (Fin n → Bool) × Fin W1 ≃ Fin W :=
    (Fintype.equivFin _).trans (finCongr (by simp [W]))
  let B : LearningBP q (M * n) (Fin W) (Fin n → Bool) (Fin n → Bool) :=
    { start := eState (none, B1.start)
      step := fun p pos s a_in b_in =>
        if hp : p.val < M * P then
          let t := p.val / P
          let rp : Fin P := ⟨p.val % P, Nat.mod_lt _ hP_pos⟩
          let cur := eState.symm s
          if hseg : t * n ≤ pos.val ∧ pos.val < t * n + n then
            let s1' := B1.step rp ⟨pos.val - t * n, by omega⟩ cur.2 (a_in, b_in)
            if rp.val + 1 = P ∧ pos.val + 1 = M * n then
              let ans := cur.1.or (B1.output s1')
              eState (ans, B1.start)
            else
              eState (cur.1, s1')
          else if rp.val + 1 = P ∧ pos.val + 1 = M * n then
            let ans := cur.1.or (B1.output cur.2)
            eState (ans, B1.start)
          else
            s
        else s
      output := fun s => (eState.symm s).1.getD (fun _ => false) }
  have hpass_trace : ∀ (x : Fin n → Bool) (a : Fin (M * n) → Fin n → Bool)
      (t : ℕ) (ht : t < M) (r : ℕ) (hr : r < P) (found : Option (Fin n → Bool)) (s1 : Fin W1),
      let subInp : Fin n → (Fin n → Bool) × ℤˣ :=
        fun i =>
          let ai := a ⟨t * n + i.val, by
            have hle : (t + 1) * n ≤ M * n := Nat.mul_le_mul_right n ht
            have hadd : (t + 1) * n = t * n + n := by ring
            have := i.isLt; omega⟩
          (ai, parityMatrix n ai x)
      B.runPass (parityMatrix n) x a ⟨t * P + r, by
          have hle : (t + 1) * P ≤ M * P := Nat.mul_le_mul_right P ht
          have hadd : (t + 1) * P = t * P + P := by ring
          omega⟩ (eState (found, s1)) =
        if r + 1 = P then
          eState (found.or (B1.output (B1.runPass subInp ⟨r, hr⟩ s1)), B1.start)
        else
          eState (found, B1.runPass subInp ⟨r, hr⟩ s1) := by
    intro x a t ht r hr found s1
    have hlt_MP : t * P + r < M * P := by
      have hle : (t + 1) * P ≤ M * P := Nat.mul_le_mul_right P ht
      have hadd : (t + 1) * P = t * P + P := by ring
      omega
    have htn_le_Mn : (t + 1) * n ≤ M * n := Nat.mul_le_mul_right n ht
    have htn_add : (t + 1) * n = t * n + n := by ring
    set subInp : Fin n → (Fin n → Bool) × ℤˣ :=
      fun i =>
        let ai := a ⟨t * n + i.val, by have := i.isLt; omega⟩
        (ai, parityMatrix n ai x)
    have hdiv : (t * P + r) / P = t := by
      rw [mul_comm t P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hr, add_zero]
    have hmod : (t * P + r) % P = r := by
      rw [mul_comm t P, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hpref : ∀ (u : ℕ) (hu : u ≤ M * n),
        B.runPassPrefix (parityMatrix n) x a ⟨t * P + r, lt_of_lt_of_le hlt_MP hMP_le_q⟩
            (eState (found, s1)) u hu =
          if r + 1 = P ∧ u = M * n then
            eState (found.or (B1.output (B1.runPassPrefix subInp ⟨r, hr⟩ s1 n le_rfl)), B1.start)
          else
            eState (found, B1.runPassPrefix subInp ⟨r, hr⟩ s1
              (min (u - t * n) n) (min_le_right _ _)) := by
      intro u hu
      induction u with
      | zero =>
        have hne : ¬ (r + 1 = P ∧ 0 = M * n) := by
          have : 0 < M * n := Nat.mul_pos hM_pos hn0; omega
        rw [LearningBP.runPassPrefix_zero]
        simp only [hne, ↓reduceIte, Nat.zero_sub, Nat.min_eq_left (Nat.zero_le n),
          MultiPassOrderedBP.runPassPrefix_zero]
      | succ u ihu =>
        rw [LearningBP.runPassPrefix_succ, ihu (Nat.le_of_succ_le hu)]
        have hne_prev : ¬ (r + 1 = P ∧ u = M * n) := by omega
        simp only [hne_prev, ↓reduceIte]
        by_cases hseg : t * n ≤ u ∧ u < t * n + n
        · have hmin_u : min (u - t * n) n = u - t * n := min_eq_left (by omega)
          have hmin_su : min (u + 1 - t * n) n = (u - t * n) + 1 := by omega
          have hstep_B1 :
              B1.step ⟨r, hr⟩ ⟨u - t * n, by omega⟩
                (B1.runPassPrefix subInp ⟨r, hr⟩ s1 (min (u - t * n) n) (min_le_right _ _))
                (a ⟨u, hu⟩, parityMatrix n (a ⟨u, hu⟩) x) =
              B1.runPassPrefix subInp ⟨r, hr⟩ s1 (min (u + 1 - t * n) n) (min_le_right _ _) := by
            have hu_eq : t * n + (u - t * n) = u := by omega
            have hfin_eq : (⟨t * n + (u - t * n), by omega⟩ : Fin (M * n)) = ⟨u, hu⟩ :=
              Fin.ext hu_eq
            have hsub_eq : subInp ⟨u - t * n, by omega⟩ =
                (a ⟨u, hu⟩, parityMatrix n (a ⟨u, hu⟩) x) := by
              simp only [subInp, hfin_eq]
            rw [← hsub_eq,
              MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_u _ (by omega),
              MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_su _ (by omega),
              MultiPassOrderedBP.runPassPrefix_succ]
          simp only [B, hlt_MP, ↓reduceDIte, hdiv, hmod, Equiv.symm_apply_apply, hseg, and_self,
            hstep_B1]
          by_cases hlast : r + 1 = P ∧ u + 1 = M * n
          · simp only [hlast, and_self, ↓reduceIte]
            have hmin_n : min (M * n - t * n) n = n := min_eq_right (by omega)
            rw [MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_n _ le_rfl]
          · simp [hlast]
        · have hmin_eq : min (u + 1 - t * n) n = min (u - t * n) n := by omega
          simp only [B, hlt_MP, ↓reduceDIte, hdiv, hmod, Equiv.symm_apply_apply, hseg]
          by_cases hlast : r + 1 = P ∧ u + 1 = M * n
          · simp only [hlast, and_self, ↓reduceIte]
            have hmin_n : min (u - t * n) n = n := min_eq_right (by omega)
            rw [MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_n _ le_rfl]
          · simp only [hlast, ↓reduceIte]
            rw [MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_eq.symm
              (min_le_right _ _) (min_le_right _ _)]
    have hfull := hpref (M * n) le_rfl
    rw [LearningBP.runPass_eq_runPassPrefix, hfull]
    have hmin_full : min (M * n - t * n) n = n := min_eq_right (by omega)
    by_cases hlast : r + 1 = P
    · simp [hlast, MultiPassOrderedBP.runPass_eq_runPassPrefix]
    · simp only [hlast, false_and, ↓reduceIte, MultiPassOrderedBP.runPass_eq_runPassPrefix]
      rw [MultiPassOrderedBP.runPassPrefix_eq_of_eq B1 subInp ⟨r, hr⟩ s1 hmin_full _ le_rfl]
  have htrial_trace : ∀ (x : Fin n → Bool) (a : Fin (M * n) → Fin n → Bool)
      (t : ℕ) (ht : t ≤ M),
      ∃ found : Option (Fin n → Bool),
        B.runPasses (parityMatrix n) x a (t * P)
            (le_trans (Nat.mul_le_mul_right P ht) hMP_le_q) = eState (found, B1.start) ∧
        (∀ y, found = some y → y = x) ∧
        ((∃ j : Fin t,
            PivotsOK (K := K) (b := b)
              (Matrix.of fun r c => boolToZMod2
                (a ⟨j.val * n + r.val, by
                  have hle : (j.val + 1) * n ≤ M * n :=
                    Nat.mul_le_mul_right n (lt_of_lt_of_le j.isLt ht)
                  have hadd : (j.val + 1) * n = j.val * n + n := by ring
                  have := r.isLt; omega⟩ c))
              K le_rfl) →
          found = some x) := by
    intro x a t ht
    induction t with
    | zero =>
      refine ⟨none, ?_, fun _ h => by simp at h, fun ⟨j, _⟩ => Fin.elim0 j⟩
      rw [learningBP_runPasses_eq_of_eq B (parityMatrix n) x a (zero_mul P) _ (Nat.zero_le q),
        LearningBP.runPasses_zero]
    | succ t iht =>
      have htM : t < M := ht
      have htn_le : (t + 1) * n ≤ M * n := Nat.mul_le_mul_right n htM
      have htn_add : (t + 1) * n = t * n + n := by ring
      have htP_le : (t + 1) * P ≤ M * P := Nat.mul_le_mul_right P htM
      have htP_add : (t + 1) * P = t * P + P := by ring
      obtain ⟨found, hrun, hsound, hcomp⟩ := iht (Nat.le_of_succ_le ht)
      set subA : Fin n → Fin n → Bool :=
        fun i => a ⟨t * n + i.val, by have := i.isLt; omega⟩
      set subInp : Fin n → (Fin n → Bool) × ℤˣ :=
        fun i => (subA i, parityMatrix n (subA i) x)
      have hr_step : ∀ (r : ℕ) (hr : r < P),
          B.runPasses (parityMatrix n) x a (t * P + r) (by omega) =
            eState (found, B1.runPasses subInp r (le_of_lt hr)) := by
        intro r hr
        induction r with
        | zero =>
          rw [learningBP_runPasses_eq_of_eq B (parityMatrix n) x a (add_zero _) _
                (le_trans (Nat.mul_le_mul_right P (Nat.le_of_succ_le ht)) hMP_le_q),
            MultiPassOrderedBP.runPasses_zero]
          exact hrun
        | succ r ihr =>
          rw [learningBP_runPasses_eq_of_eq B (parityMatrix n) x a
                (show t * P + (r + 1) = (t * P + r) + 1 by omega) _ (by omega),
            LearningBP.runPasses_succ, ihr (Nat.lt_of_succ_lt hr),
            hpass_trace x a t htM r (Nat.lt_of_succ_lt hr)]
          have hne : r + 1 ≠ P := by omega
          simp only [hne, ↓reduceIte, MultiPassOrderedBP.runPasses_succ]
          rfl
      have hlast_pass : B.runPasses (parityMatrix n) x a ((t + 1) * P)
          (le_trans htP_le hMP_le_q) = eState (found.or (B1.eval subInp), B1.start) := by
        let P' := P - 1
        have hlast : P' + 1 = P := by omega
        have hlt : P' < P := by omega
        have heq : (t + 1) * P = (t * P + P') + 1 := by omega
        have hprev := hr_step P' hlt
        have hpass := hpass_trace x a t htM P' hlt found
          (B1.runPasses subInp P' (le_of_lt hlt))
        simp only [hlast, ↓reduceIte] at hpass
        rw [learningBP_runPasses_eq_of_eq B (parityMatrix n) x a heq _ (by omega),
          LearningBP.runPasses_succ, hprev, hpass]
        have hev_eq : B1.output (B1.runPass subInp ⟨P', hlt⟩
            (B1.runPasses subInp P' (le_of_lt hlt))) = B1.eval subInp := by
          rw [MultiPassOrderedBP.eval_eq,
            MultiPassOrderedBP.runPasses_eq_of_eq B1 subInp hlast.symm le_rfl (by omega),
            MultiPassOrderedBP.runPasses_succ]
        rw [hev_eq]
      refine ⟨found.or (B1.eval subInp), hlast_pass, ?_, ?_⟩
      · intro y hy
        cases hf : found with
        | none =>
          rw [hf, Option.none_or] at hy
          exact (hB1 x subA).2 y hy
        | some z =>
          rw [hf, Option.some_or] at hy
          exact hsound y (hf.trans hy)
      · rintro ⟨j, hj⟩
        by_cases hjt : j.val < t
        · rw [hcomp ⟨⟨j.val, hjt⟩, hj⟩, Option.some_or]
        · have hjeq : j.val = t := by omega
          have hsub_ok : PivotsOK (K := K) (b := b)
              (Matrix.of fun r c => boolToZMod2 (subA r c)) K le_rfl := by
            simpa [subA, hjeq] using hj
          have hB1x := (hB1 x subA).1 hsub_ok
          cases hf : found with
          | none => rw [Option.none_or, hB1x]
          | some z => rw [hsound z hf, Option.some_or]
  have hfinal_stay : ∀ (x : Fin n → Bool) (a : Fin (M * n) → Fin n → Bool)
      (k : ℕ) (hk1 : M * P ≤ k) (hk2 : k ≤ q),
      B.runPasses (parityMatrix n) x a k hk2 =
        B.runPasses (parityMatrix n) x a (M * P) hMP_le_q := by
    intro x a k hk1 hk2
    induction k with
    | zero =>
      have : 0 < M * P := Nat.mul_pos hM_pos hP_pos
      omega
    | succ k ihk =>
      by_cases hk' : M * P ≤ k
      · rw [LearningBP.runPasses_succ, ihk hk' (Nat.le_of_succ_le hk2),
          LearningBP.runPass_eq_runPassPrefix]
        have hstay : ∀ (u : ℕ) (hu : u ≤ M * n) (s : Fin W),
            B.runPassPrefix (parityMatrix n) x a ⟨k, hk2⟩ s u hu = s := by
          intro u hu s
          induction u with
          | zero => exact LearningBP.runPassPrefix_zero _ _ _ _ _ _ _
          | succ u ihu =>
            have hnot : ¬ k < M * P := by omega
            rw [LearningBP.runPassPrefix_succ, ihu (Nat.le_of_succ_le hu)]
            simp only [B, hnot, ↓reduceDIte]
        exact hstay (M * n) le_rfl _
      · have heq : k + 1 = M * P := by omega
        exact learningBP_runPasses_eq_of_eq B (parityMatrix n) x a heq hk2 hMP_le_q
  refine ⟨B, fun x a hex => ?_⟩
  obtain ⟨found, hrun, _, hcomp⟩ := htrial_trace x a M le_rfl
  have hfx := hcomp hex
  rw [LearningBP.eval_eq, LearningBP.finalVertex_eq, hfinal_stay x a q hMP_le_q le_rfl,
    hrun, hfx]
  simp [B]

/-- **Theorem 5 (`upperbound.tex:12-14`, `theo:multi-pass-algorithm`; `intro.tex:57-59`)**:
There is a universal constant `C_W = 400` such that for all `n ≥ 1` and `2 ≤ q ≤ 2^n`, there
exists a `q`-pass ordered branching program `B` for `n`-bit parity learning with:
- length `T ≤ q * n`,
- width `W ≤ 2 ^ (400 * n^2 / log₂ q)`,
- success probability `B.successProb (parityMatrix n) ≥ 1 / 4`. -/
theorem theo_multi_pass_algorithm {n q : ℕ} (hn : 1 ≤ n) (hq2 : 2 ≤ q) (hqn : q ≤ 2 ^ n) :
    ∃ (T : ℕ) (W : ℕ) (B : LearningBP q T (Fin W) (Fin n → Bool) (Fin n → Bool)),
      T ≤ q * n ∧
      (W : ℝ) ≤ (2 : ℝ) ^ (400 * (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ)) ∧
      (1 : ℝ) / 4 ≤ B.successProb (parityMatrix n) := by
  classical
  have hn0 : 0 < n := by omega
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    apply Real.logb_pos (by norm_num)
    exact_mod_cast (by omega : 1 < q)
  have hlogq_le_n : Real.logb 2 (q : ℝ) ≤ (n : ℝ) := by
    have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hqn
    calc Real.logb 2 (q : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (n : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hq_le
      _ = (n : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
  by_cases hq32 : q < 32
  · -- Small `q` (`2 ≤ q < 32`): 1-pass exact buffering of `n` samples in `n * (n + 1)` bits.
    let W := 2 ^ (n * (n + 1))
    have hcardBuf : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) = W := by
      rw [Fintype.card_prod]
      have hM : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
        change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
      have hV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [hM, hV, ← pow_add]
      dsimp only [W]
      congr 1
    let eBuf : (Matrix (Fin n) (Fin n) (ZMod 2) × (Fin n → ZMod 2)) ≃ Fin W :=
      (Fintype.equivFin _).trans (finCongr hcardBuf)
    let solve : Matrix (Fin n) (Fin n) (ZMod 2) × (Fin n → ZMod 2) → Fin n → Bool := fun p =>
      fun i => zmod2ToBool ((p.1⁻¹ *ᵥ p.2) i)
    let B : LearningBP q n (Fin W) (Fin n → Bool) (Fin n → Bool) :=
      { start := eBuf (0, 0)
        step := fun p pos s a b =>
          if p.val = 0 then
            let cur := eBuf.symm s
            let A' : Matrix (Fin n) (Fin n) (ZMod 2) :=
              Matrix.of fun r c => if r = pos then boolToZMod2 (a c) else cur.1 r c
            let rhs' : Fin n → ZMod 2 :=
              Function.update cur.2 pos (paritySignToZMod2 b)
            eBuf (A', rhs')
          else s
        output := fun s => solve (eBuf.symm s) }
    have hB_correct : ∀ (x : Fin n → Bool) (a : Fin n → Fin n → Bool),
        IsUnit (Matrix.of fun r c => boolToZMod2 (a r c) : Matrix (Fin n) (Fin n) (ZMod 2)).det →
        B.eval (parityMatrix n) x a = x := by
      intro x a hunit
      have hpass0 : ∀ (t : ℕ) (ht : t ≤ n),
          B.runPassPrefix (parityMatrix n) x a ⟨0, by omega⟩ B.start t ht =
            eBuf (Matrix.of fun r c => if r.val < t then boolToZMod2 (a r c) else 0,
              fun r => if r.val < t then paritySignToZMod2 (parityMatrix n (a r) x) else 0) := by
        intro t ht
        induction t with
        | zero =>
          rw [LearningBP.runPassPrefix_zero]
          simp only [B, Nat.not_lt_zero, ↓reduceIte]
          congr 1
        | succ t iht =>
          rw [LearningBP.runPassPrefix_succ, iht (Nat.le_of_succ_le ht)]
          simp only [B, ↓reduceIte, Equiv.symm_apply_apply]
          congr 1
          apply Prod.ext
          · ext r c
            simp only [Matrix.of_apply]
            by_cases hr : r.val = t
            · have hreq : r = ⟨t, ht⟩ := Fin.ext hr
              simp [hreq]
            · have hrne : r ≠ ⟨t, ht⟩ := fun h => hr (congrArg Fin.val h)
              have hiff : r.val < t ↔ r.val < t + 1 := by omega
              simp [hrne, hiff]
          · funext r
            by_cases hr : r.val = t
            · have hreq : r = ⟨t, ht⟩ := Fin.ext hr
              simp [hreq]
            · have hrne : r ≠ ⟨t, ht⟩ := fun h => hr (congrArg Fin.val h)
              have hiff : r.val < t ↔ r.val < t + 1 := by omega
              simp [hrne, hiff]
      have hpasses : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ q),
          B.runPasses (parityMatrix n) x a k hk =
            eBuf (Matrix.of fun r c => boolToZMod2 (a r c),
              fun r => paritySignToZMod2 (parityMatrix n (a r) x)) := by
        intro k hk1 hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0
            have h0 := hpass0 n le_rfl
            rw [LearningBP.runPasses_succ, LearningBP.runPasses_zero,
              LearningBP.runPass_eq_runPassPrefix, h0]
            congr 1; apply Prod.ext <;> ext r <;> simp [r.isLt]
          · rw [LearningBP.runPasses_succ, ihk (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hk),
              LearningBP.runPass_eq_runPassPrefix]
            have hstay : ∀ (t : ℕ) (ht : t ≤ n) (s : Fin W),
                B.runPassPrefix (parityMatrix n) x a ⟨k, hk⟩ s t ht = s := by
              intro t ht s
              induction t with
              | zero => exact LearningBP.runPassPrefix_zero _ _ _ _ _ _ _
              | succ t iht =>
                rw [LearningBP.runPassPrefix_succ, iht (Nat.le_of_succ_le ht)]
                simp only [B, hk0, ↓reduceIte]
            exact hstay n le_rfl _
      rw [LearningBP.eval_eq, LearningBP.finalVertex_eq, hpasses q (by omega) le_rfl]
      simp only [B, Equiv.symm_apply_apply, solve]
      set A : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun r c => boolToZMod2 (a r c)
      set xv : Fin n → ZMod 2 := fun c => boolToZMod2 (x c)
      have hAx : A *ᵥ xv = fun r => paritySignToZMod2 (parityMatrix n (a r) x) := by
        funext r
        simp only [A, xv, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact (parityMatrix_mulVec_eq n (a r) x).symm
      rw [← hAx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      funext i
      exact zmod2ToBool_boolToZMod2 (x i)
    refine ⟨n, W, B, Nat.le_mul_of_pos_left n (by omega), ?_, ?_⟩
    · have hlog5 : Real.logb 2 (q : ℝ) ≤ 5 := by
        have hq32' : (q : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num; exact_mod_cast (le_of_lt hq32)
        calc Real.logb 2 (q : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hq32'
          _ = 5 := Real.logb_rpow (by norm_num) (by norm_num)
      have hexp : (n * (n + 1) : ℝ) ≤ 400 * (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by
        rw [le_div_iff₀ hlogq_pos]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      calc (W : ℝ) = (2 : ℝ) ^ ((n * (n + 1) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; simp [W]
        _ ≤ (2 : ℝ) ^ (400 * (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            simpa [Nat.cast_mul, Nat.cast_add] using hexp
    · let eA : (Fin n → Fin n → Bool) ≃ Matrix (Fin n) (Fin n) (ZMod 2) :=
        { toFun := fun a => Matrix.of fun r c => boolToZMod2 (a r c)
          invFun := fun A r c => zmod2ToBool (A r c)
          left_inv := fun a => by funext r c; exact zmod2ToBool_boolToZMod2 _
          right_inv := fun A => by ext r c; exact boolToZMod2_zmod2ToBool _ }
      rw [LearningBP.successProb_eq]
      calc (1 : ℝ) / 4
          ≤ unifProb (fun M : Matrix (Fin n) (Fin n) (ZMod 2) => IsUnit M.det) :=
            unifProb_isUnit_det_zmod2 n
        _ = unifProb (fun a : Fin n → Fin n → Bool => IsUnit (eA a).det) :=
            (unifProb_equiv eA (fun M => IsUnit M.det)).symm
        _ = unifProb (fun p : (Fin n → Bool) × (Fin n → Fin n → Bool) => IsUnit (eA p.2).det) :=
            (unifProb_snd _).symm
        _ ≤ unifProb (fun p : (Fin n → Bool) × (Fin n → Fin n → Bool) =>
              B.eval (parityMatrix n) p.1 p.2 = p.1) :=
            unifProb_mono fun ⟨x, a⟩ hu => hB_correct x a hu
  · -- Main regime (`32 ≤ q ≤ 2^n`): block Gaussian elimination with `K = ⌊(log₂ q) / 5⌋`.
    have hq32' : 32 ≤ q := le_of_not_gt hq32
    let K := Nat.log 2 q / 5
    have hlogq_ge5 : 5 ≤ Nat.log 2 q := by
      have : Nat.log 2 32 ≤ Nat.log 2 q := Nat.log_mono_right hq32'
      have h32 : Nat.log 2 32 = 5 := by decide
      omega
    have hK_pos : 0 < K := by dsimp only [K]; omega
    have h5K_le : 5 * K ≤ Nat.log 2 q := Nat.mul_div_le (Nat.log 2 q) 5
    have h2_5K_le_q : 2 ^ (5 * K) ≤ q :=
      (Nat.pow_le_pow_right (by norm_num) h5K_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hK_le_n : K ≤ n := by
      have hlog_le : Nat.log 2 q ≤ n := by
        have := Nat.log_mono_right (b := 2) hqn
        rwa [Nat.log_pow (by norm_num)] at this
      dsimp only [K]; omega
    let b := (n + K - 1) / K
    have hb_pos : 0 < b := by
      dsimp only [b]
      exact Nat.div_pos (by omega) hK_pos
    have hKb : n ≤ K * b := by
      dsimp only [b]
      have hdiv := Nat.div_add_mod (n + K - 1) K
      have hmod := Nat.mod_lt (n + K - 1) hK_pos
      omega
    let M := 4 ^ K
    let P := K * 4 ^ K
    have hMP_le_q : M * P ≤ q := by
      have hK_le_2K : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
      have hcalc : M * P = K * 2 ^ (4 * K) := by
        dsimp only [M, P]
        have h4 : (4 : ℕ) ^ K = 2 ^ (2 * K) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h4]
        calc 2 ^ (2 * K) * (K * 2 ^ (2 * K))
            = K * (2 ^ (2 * K) * 2 ^ (2 * K)) := by ring
          _ = K * 2 ^ (2 * K + 2 * K) := by rw [← pow_add]
          _ = K * 2 ^ (4 * K) := by congr 2; ring
      calc M * P = K * 2 ^ (4 * K) := hcalc
        _ ≤ 2 ^ K * 2 ^ (4 * K) := Nat.mul_le_mul_right _ hK_le_2K
        _ = 2 ^ (5 * K) := by rw [← pow_add]; congr 1; ring
        _ ≤ q := h2_5K_le_q
    have hMn_le : M * n ≤ q * n := by
      have hMq : M ≤ q :=
        (Nat.le_mul_of_pos_right M (Nat.mul_pos hK_pos (Nat.pow_pos (by norm_num)))).trans hMP_le_q
      exact Nat.mul_le_mul_right n hMq
    obtain ⟨B1, hB1⟩ := exists_single_trial_bp (n := n) (K := K) (b := b) hn0 hb_pos hK_pos hKb
    let W1 := 2 ^ (8 * K * (b * b + 1))
    let W := (2 ^ n + 1) * W1
    have hP_pos : 0 < P := Nat.mul_pos hK_pos (Nat.pow_pos (by norm_num))
    have hM_pos : 0 < M := Nat.pow_pos (by norm_num)
    obtain ⟨B, hB_succ⟩ := exists_amplified_bp hn0 hM_pos hP_pos hMP_le_q B1 hB1
    refine ⟨M * n, W, B, hMn_le, ?_, ?_⟩
    · have hK_ge : Real.logb 2 (q : ℝ) / 10 ≤ (K : ℝ) := by
        have hlt_log : Real.logb 2 (q : ℝ) < (Nat.log 2 q : ℝ) + 1 := by
          have hlt : (q : ℝ) < (2 : ℝ) ^ ((Nat.log 2 q + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) q
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have hlg := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hqpos hlt
          rw [Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_add, Nat.cast_one] at hlg
          exact hlg
        have hK5 : (Nat.log 2 q : ℝ) ≤ 5 * (K : ℝ) + 4 := by
          have : Nat.log 2 q ≤ 5 * K + 4 := by dsimp only [K]; omega
          exact_mod_cast this
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
        linarith
      have hb_le : (b : ℝ) ≤ 2 * (n : ℝ) / (K : ℝ) := by
        have h1 : b ≤ n / K + 1 := by
          dsimp only [b]
          have hdiv1 := Nat.div_le_div_right (c := K) (by omega : n + K - 1 ≤ n + K)
          rw [Nat.add_div_right n hK_pos] at hdiv1
          exact hdiv1
        have h2 : (n / K : ℕ) * K ≤ n := Nat.div_mul_le_self n K
        have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
        have hKleR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK_le_n
        rw [le_div_iff₀ hKposR]
        have h1R : (b : ℝ) ≤ ((n / K : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have h2R : ((n / K : ℕ) : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        nlinarith
      have hW_le_pow : (W : ℝ) ≤ (2 : ℝ) ^ ((n + 1 + 8 * K * (b * b + 1) : ℕ) : ℝ) := by
        have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
          rw [pow_succ']
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        have hnat : W ≤ 2 ^ (n + 1 + 8 * K * (b * b + 1)) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right W1 h2n1
        rw [Real.rpow_natCast]
        exact_mod_cast hnat
      refine hW_le_pow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hKleR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK_le_n
      have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have h2nK_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) / (K : ℝ) := by positivity
      have hb_sq : (K : ℝ) * (b : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 / (K : ℝ) := by
        have hb2 : (b : ℝ) ^ 2 ≤ (2 * (n : ℝ) / (K : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hb_le
        calc (K : ℝ) * (b : ℝ) ^ 2
            ≤ (K : ℝ) * (2 * (n : ℝ) / (K : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hb2 (le_of_lt hKposR)
          _ = 4 * (n : ℝ) ^ 2 / (K : ℝ) := by field_simp [ne_of_gt hKposR]; ring
      have hinvK : 1 / (K : ℝ) ≤ 10 / Real.logb 2 (q : ℝ) := by
        rw [div_le_div_iff₀ hKposR hlogq_pos]
        linarith
      have hmain : (n : ℝ) ^ 2 / (K : ℝ) ≤ 10 * (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by
        calc (n : ℝ) ^ 2 / (K : ℝ) = (n : ℝ) ^ 2 * (1 / (K : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ 2 * (10 / Real.logb 2 (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hinvK (sq_nonneg _)
          _ = 10 * (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by ring
      have hn_le_q : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by
        rw [le_div_iff₀ hlogq_pos]; nlinarith
      have h1_le_q : (1 : ℝ) ≤ (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := by linarith
      have hK_le_q : (K : ℝ) ≤ (n : ℝ) ^ 2 / Real.logb 2 (q : ℝ) := le_trans hKleR hn_le_q
      have hKbb : (K : ℝ) * ((b : ℝ) * (b : ℝ)) ≤ 40 * ((n : ℝ) ^ 2 / Real.logb 2 (q : ℝ)) := by
        calc (K : ℝ) * ((b : ℝ) * (b : ℝ)) = (K : ℝ) * (b : ℝ) ^ 2 := by ring
          _ ≤ 4 * ((n : ℝ) ^ 2 / (K : ℝ)) := by rw [← mul_div_assoc]; exact hb_sq
          _ ≤ 4 * (10 * ((n : ℝ) ^ 2 / Real.logb 2 (q : ℝ))) := by
              rw [mul_div_assoc] at hmain; linarith
          _ = 40 * ((n : ℝ) ^ 2 / Real.logb 2 (q : ℝ)) := by ring
      have hgoal : (n : ℝ) + 1 + 8 * (K : ℝ) * ((b : ℝ) * (b : ℝ) + 1) ≤
          400 * ((n : ℝ) ^ 2 / Real.logb 2 (q : ℝ)) := by
        have : 8 * (K : ℝ) * ((b : ℝ) * (b : ℝ) + 1) =
            8 * ((K : ℝ) * ((b : ℝ) * (b : ℝ))) + 8 * (K : ℝ) := by ring
        linarith
      push_cast
      rw [mul_div_assoc]
      exact hgoal
    · let eStream :
          (Fin (M * n) → Fin n → Bool) ≃ (Fin M → Matrix (Fin n) (Fin n) (ZMod 2)) :=
        { toFun := fun a t => Matrix.of fun r c =>
            boolToZMod2 (a ⟨t.val * n + r.val, by have := t.isLt; have := r.isLt; nlinarith⟩ c)
          invFun := fun f pos => fun c =>
            zmod2ToBool (f ⟨pos.val / n,
              Nat.div_lt_of_lt_mul (by linarith [pos.isLt, mul_comm M n])⟩
              ⟨pos.val % n, Nat.mod_lt _ hn0⟩ c)
          left_inv := fun a => by
            funext pos c
            simp only [Matrix.of_apply, zmod2ToBool_boolToZMod2]
            congr 1
            apply Fin.ext
            dsimp only
            rw [mul_comm]
            exact Nat.div_add_mod pos.val n
          right_inv := fun f => by
            funext t
            ext r c
            simp only [Matrix.of_apply, boolToZMod2_zmod2ToBool]
            have hdiv : (t.val * n + r.val) / n = t.val := by
              rw [mul_comm t.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt r.isLt, add_zero]
            have hmod : (t.val * n + r.val) % n = r.val := by
              rw [mul_comm t.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            simp only [hdiv, hmod, Fin.eta] }
      have hsucc_of_ex : ∀ (x : Fin n → Bool) (a : Fin (M * n) → Fin n → Bool),
          (∃ t : Fin M, PivotsOK (K := K) (b := b) (eStream a t) K le_rfl) →
          B.eval (parityMatrix n) x a = x :=
        fun x a hex => hB_succ x a hex
      have hprob_ex : 1 - (1 - ((1 : ℝ) / 4) ^ K) ^ M ≤
          unifProb (fun f : Fin M → Matrix (Fin n) (Fin n) (ZMod 2) =>
            ∃ t : Fin M, PivotsOK (K := K) (b := b) (f t) K le_rfl) :=
        unifProb_exists_independent_ge M _ (unifProb_pivotsOK (n := n) (K := K) (b := b))
      have hexp_bound : (1 - ((1 : ℝ) / 4) ^ K) ^ M ≤ 3 / 4 := by
        have hM_eq : ((1 : ℝ) / 4) ^ K = (M : ℝ)⁻¹ := by
          simp [M, one_div, inv_pow]
        rw [hM_eq]
        have h1 : 1 - (M : ℝ)⁻¹ ≤ Real.exp (-(M : ℝ)⁻¹) := by
          linarith [Real.add_one_le_exp (-(M : ℝ)⁻¹)]
        have h0 : 0 ≤ 1 - (M : ℝ)⁻¹ := by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
          have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
          linarith
        calc (1 - (M : ℝ)⁻¹) ^ M
            ≤ (Real.exp (-(M : ℝ)⁻¹)) ^ M := pow_le_pow_left₀ h0 h1 M
          _ = Real.exp ((M : ℝ) * (-(M : ℝ)⁻¹)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-1) := by
              congr 1
              have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
              field_simp [hMne]
          _ ≤ 3 / 4 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by
                linarith [Real.add_one_le_exp (1 : ℝ)]
              rw [Real.exp_neg]
              have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
              rw [inv_le_iff_one_le_mul₀ hexp_pos]
              linarith
      rw [LearningBP.successProb_eq]
      calc (1 : ℝ) / 4
          ≤ 1 - (1 - ((1 : ℝ) / 4) ^ K) ^ M := by linarith
        _ ≤ unifProb (fun f : Fin M → Matrix (Fin n) (Fin n) (ZMod 2) =>
              ∃ t : Fin M, PivotsOK (K := K) (b := b) (f t) K le_rfl) := hprob_ex
        _ = unifProb (fun a : Fin (M * n) → Fin n → Bool =>
              ∃ t : Fin M, PivotsOK (K := K) (b := b) (eStream a t) K le_rfl) :=
            (unifProb_equiv eStream (fun f => ∃ t : Fin M,
              PivotsOK (K := K) (b := b) (f t) K le_rfl)).symm
        _ = unifProb (fun p : (Fin n → Bool) × (Fin (M * n) → Fin n → Bool) =>
              ∃ t : Fin M, PivotsOK (K := K) (b := b) (eStream p.2 t) K le_rfl) :=
            (unifProb_snd _).symm
        _ ≤ unifProb (fun p : (Fin n → Bool) × (Fin (M * n) → Fin n → Bool) =>
              B.eval (parityMatrix n) p.1 p.2 = p.1) :=
            unifProb_mono fun ⟨x, a⟩ hex => hsucc_of_ex x a hex

end Papers.arxiv_2310_08070

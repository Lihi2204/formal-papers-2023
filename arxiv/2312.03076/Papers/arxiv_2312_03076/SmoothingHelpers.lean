module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.SmoothingDefs
public import Papers.arxiv_2312_03076.MkProtocolDist
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothing Construction Helpers

Helper definitions, transcript equivalences, and protocol kernels for `Smoothing.lean`
(`sim-analysis-2.tex:228-296`). Kept in a separate module from `SmoothingDefs` so that
`DivConcentrate` does not depend on the protocol construction, and so `Smoothing.lean` stays well
within `style.longFile`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SmoothingHelpers

/-- Posterior probability that the original bit is `true` given previous block bits `rPrev`. -/
@[expose] noncomputable def blockPostTrue (β pTrue : ℝ) (t : ℕ) (rPrev : Fin t → Bool) : ℝ :=
  let wF : ℝ := (1 - pTrue) * ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor false (rPrev k)) * β)
  let wT : ℝ := pTrue * ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor true (rPrev k)) * β)
  wT / (wF + wT)

/-- Stepwise conditional probability of the next bit `b` in a `β`-biased majority block. -/
@[expose] noncomputable def blockStepProb (β pTrue : ℝ) (t : ℕ) (rPrev : Fin t → Bool)
    (b : Bool) : ℝ :=
  let post := blockPostTrue β pTrue t rPrev
  (1 - post) * ((1 / 2 : ℝ) + boolSign (xor false b) * β) +
    post * ((1 / 2 : ℝ) + boolSign (xor true b) * β)

theorem blockStepProb_smooth {β pTrue : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hp0 : 0 ≤ pTrue) (hp1 : pTrue ≤ 1) (t : ℕ) (rPrev : Fin t → Bool) (b : Bool) :
    |blockStepProb β pTrue t rPrev b - (1 / 2 : ℝ)| ≤ β := by
  have hpost_01 : 0 ≤ blockPostTrue β pTrue t rPrev ∧ blockPostTrue β pTrue t rPrev ≤ 1 := by
    dsimp [blockPostTrue]
    have h1 : 0 ≤ (1 - pTrue) *
        ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor false (rPrev k)) * β) :=
      mul_nonneg (by linarith) (Finset.prod_nonneg fun k _ => by
        cases xor false (rPrev k) <;> simp [boolSign_eq_ite] <;> linarith)
    have h2 : 0 ≤ pTrue * ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor true (rPrev k)) * β) :=
      mul_nonneg hp0 (Finset.prod_nonneg fun k _ => by
        cases xor true (rPrev k) <;> simp [boolSign_eq_ite] <;> linarith)
    have hsum_pos : 0 < (1 - pTrue) *
        ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor false (rPrev k)) * β) +
        pTrue * ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor true (rPrev k)) * β) := by
      have hpF : 0 < ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor false (rPrev k)) * β) :=
        Finset.prod_pos fun k _ => by
          cases xor false (rPrev k) <;> simp [boolSign_eq_ite] <;> linarith
      have hpT : 0 < ∏ k : Fin t, ((1 / 2 : ℝ) + boolSign (xor true (rPrev k)) * β) :=
        Finset.prod_pos fun k _ => by
          cases xor true (rPrev k) <;> simp [boolSign_eq_ite] <;> linarith
      by_cases h0 : pTrue = 0
      · subst h0; linarith
      · nlinarith
    exact ⟨div_nonneg h2 hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith)⟩
  dsimp [blockStepProb]
  have hp0' : 0 ≤ blockPostTrue β pTrue t rPrev := hpost_01.1
  have hp1' : blockPostTrue β pTrue t rPrev ≤ 1 := hpost_01.2
  cases b <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      boolSign_false, boolSign_true, one_mul, neg_mul] <;>
    rw [abs_le] <;> constructor <;> nlinarith

theorem blockStepProb_sum (β pTrue : ℝ) (t : ℕ) (rPrev : Fin t → Bool) :
    blockStepProb β pTrue t rPrev false + blockStepProb β pTrue t rPrev true = 1 := by
  dsimp [blockStepProb]; simp [boolSign_eq_ite]; ring

theorem blockStepProb_tele {K : ℕ} {β pTrue : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hp0 : 0 ≤ pTrue) (hp1 : pTrue ≤ 1) (r : Fin (2 * K + 1) → Bool) :
    (∏ t : Fin (2 * K + 1),
      blockStepProb β pTrue t.val (fun k : Fin t.val => r ⟨k.val, by omega⟩) (r t)) =
    (1 - pTrue) * biasedBlockWeight β false r + pTrue * biasedBlockWeight β true r := by
  have hind : ∀ (n : ℕ) (hn : n ≤ 2 * K + 1),
      (∏ t : Fin n, blockStepProb β pTrue t.val (fun k : Fin t.val => r ⟨k.val, by omega⟩)
        (r ⟨t.val, by omega⟩)) =
      (1 - pTrue) * (∏ t : Fin n, ((1 / 2 : ℝ) +
        boolSign (xor false (r ⟨t.val, by omega⟩)) * β)) +
      pTrue * (∏ t : Fin n, ((1 / 2 : ℝ) +
        boolSign (xor true (r ⟨t.val, by omega⟩)) * β)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      set wF : ℝ := (1 - pTrue) * ∏ k : Fin n, ((1 / 2 : ℝ) +
        boolSign (xor false (r ⟨k.val, by omega⟩)) * β)
      set wT : ℝ := pTrue * ∏ k : Fin n, ((1 / 2 : ℝ) +
        boolSign (xor true (r ⟨k.val, by omega⟩)) * β)
      have hpos : 0 < wF + wT := by
        have hpF : 0 < ∏ k : Fin n, ((1 / 2 : ℝ) +
            boolSign (xor false (r ⟨k.val, by omega⟩)) * β) :=
          Finset.prod_pos fun k _ => by
            cases xor false (r ⟨k.val, by omega⟩) <;> simp [boolSign_eq_ite] <;> linarith
        have hpT : 0 < ∏ k : Fin n, ((1 / 2 : ℝ) +
            boolSign (xor true (r ⟨k.val, by omega⟩)) * β) :=
          Finset.prod_pos fun k _ => by
            cases xor true (r ⟨k.val, by omega⟩) <;> simp [boolSign_eq_ite] <;> linarith
        by_cases h0 : pTrue = 0
        · subst h0; dsimp [wF, wT]; linarith
        · have hp_pos : 0 < pTrue := lt_of_le_of_ne hp0 (Ne.symm h0)
          dsimp [wF, wT]; nlinarith
      have hstep_eq : blockStepProb β pTrue n (fun k : Fin n => r ⟨k.val, by omega⟩)
          (r ⟨n, by omega⟩) =
          (wF * ((1 / 2 : ℝ) + boolSign (xor false (r ⟨n, by omega⟩)) * β) +
           wT * ((1 / 2 : ℝ) + boolSign (xor true (r ⟨n, by omega⟩)) * β)) / (wF + wT) := by
        have hpost_eq : blockPostTrue β pTrue n (fun k : Fin n => r ⟨k.val, by omega⟩) =
            wT / (wF + wT) := rfl
        dsimp only [blockStepProb]
        rw [hpost_eq]
        have h1m : 1 - wT / (wF + wT) = wF / (wF + wT) := by field_simp [hpos.ne']; ring
        rw [h1m]; field_simp [hpos.ne']
      rw [hstep_eq, mul_div_cancel₀ _ hpos.ne']
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      dsimp [wF, wT]; ring
  simpa [biasedBlockWeight_eq] using hind (2 * K + 1) le_rfl

/-- Number of messages in the smoothed protocol: `C' = 1 + (C - 1) * (4 * K + 1)`. -/
abbrev smoothC' (C K : ℕ) : ℕ := 1 + (C - 1) * (4 * K + 1)

/-- Smoothed round-1 index in `Fin (C + 1)`. -/
@[expose] def smoothIdx1 {C : ℕ} (hC : 2 ≤ C) : Fin (C + 1) := ⟨1, by omega⟩

/-- Smoothed round-1 index in `Fin (smoothC' C K + 1)`. -/
@[expose] def smoothIdx1New {C : ℕ} (K : ℕ) : Fin (smoothC' C K + 1) :=
  ⟨1, by dsimp [smoothC']; omega⟩

/-- Smoothed message alphabet: preserves `M 0` and `M 1`, and uses `Bool` for all `j > 1`. -/
@[expose] def smoothMNew {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type) :
    Fin (smoothC' C K + 1) → Type := fun j =>
  if j.val = 0 then M 0
  else if j.val = 1 then M (smoothIdx1 hC)
  else Bool

theorem smoothMNew_zero {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type) :
    smoothMNew K hC M 0 = M 0 := by
  dsimp [smoothMNew]

theorem smoothMNew_one {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type) :
    smoothMNew K hC M (smoothIdx1New K) = M (smoothIdx1 hC) := by
  dsimp [smoothMNew, smoothIdx1New]

theorem smoothMNew_eq_bool {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type)
    {j : Fin (smoothC' C K + 1)} (hj : 1 < j.val) :
    smoothMNew K hC M j = Bool := by
  dsimp [smoothMNew]
  simp only [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, ↓reduceIte]

instance instFintypeSmoothMNew {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type)
    [∀ j, Fintype (M j)] (j : Fin (smoothC' C K + 1)) : Fintype (smoothMNew K hC M j) := by
  dsimp [smoothMNew]; split_ifs <;> infer_instance

instance instNonemptySmoothMNew {C : ℕ} (K : ℕ) (hC : 2 ≤ C) (M : Fin (C + 1) → Type)
    [∀ j, Nonempty (M j)] (j : Fin (smoothC' C K + 1)) : Nonempty (smoothMNew K hC M j) := by
  dsimp [smoothMNew]; split_ifs <;> infer_instance

/-- Cast `M j` to `Bool` for `j > 1`. -/
@[expose] def toBoolM {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (v : M j) : Bool :=
  cast (hM_bool j hj) v

/-- Cast `Bool` to `M j` for `j > 1`. -/
@[expose] def ofBoolM {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (b : Bool) : M j :=
  cast (hM_bool j hj).symm b

theorem toBoolM_ofBoolM {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (b : Bool) :
    toBoolM hM_bool j hj (ofBoolM hM_bool j hj b) = b :=
  cast_cast _ _ b

theorem ofBoolM_toBoolM {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (v : M j) :
    ofBoolM hM_bool j hj (toBoolM hM_bool j hj v) = v :=
  cast_cast _ _ v

/-- Extract the `2 * K + 1` real (even-offset) bits of block `blk < C - 1`. -/
@[expose] def smoothRealBits {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m' : Transcript (smoothMNew K hC M)) (blk : ℕ) (hblk : blk < C - 1) :
    Fin (2 * K + 1) → Bool := fun t =>
  let idx := 2 + blk * (4 * K + 1) + 2 * t.val
  have hidx : idx < smoothC' C K + 1 := by
    have h1 : blk * (4 * K + 1) + 2 * t.val < (blk + 1) * (4 * K + 1) := by
      rw [Nat.add_mul, one_mul]; omega
    have h2 : (blk + 1) * (4 * K + 1) ≤ (C - 1) * (4 * K + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp [smoothC']; omega
  cast (smoothMNew_eq_bool K hC M (j := ⟨idx, hidx⟩) (by dsimp [idx]; omega)) (m' ⟨idx, hidx⟩)

/-- Extract the `2 * K` dummy (odd-offset) bits of each block `blk : Fin (C - 1)`. -/
@[expose] def smoothDummyBits {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m' : Transcript (smoothMNew K hC M)) : Fin (C - 1) → Fin (2 * K) → Bool := fun blk t =>
  let idx := 2 + blk.val * (4 * K + 1) + (2 * t.val + 1)
  have hidx : idx < smoothC' C K + 1 := by
    have h1 : blk.val * (4 * K + 1) + (2 * t.val + 1) < (blk.val + 1) * (4 * K + 1) := by
      rw [Nat.add_mul, one_mul]; omega
    have h2 : (blk.val + 1) * (4 * K + 1) ≤ (C - 1) * (4 * K + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp [smoothC']; omega
  cast (smoothMNew_eq_bool K hC M (j := ⟨idx, hidx⟩) (by dsimp [idx]; omega)) (m' ⟨idx, hidx⟩)

/-- Decode a single block `blk < C - 1` by majority vote on its `2 * K + 1` real bits. -/
@[expose] def smoothDecodeBlock {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m' : Transcript (smoothMNew K hC M)) (blk : ℕ) (hblk : blk < C - 1) : Bool :=
  majorityBool (smoothRealBits hC m' blk hblk)

/-- Decode a smoothed transcript `m' : Transcript (smoothMNew K hC M)` to `Transcript M`. -/
@[expose] def smoothDecodeTrans {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m' : Transcript (smoothMNew K hC M)) : Transcript M := fun j =>
  if h0 : j.val = 0 then
    cast (congrArg M (Fin.ext h0).symm) (cast (smoothMNew_zero K hC M) (m' 0))
  else if h1 : j.val = 1 then
    cast (congrArg M (Fin.ext h1 : j = smoothIdx1 hC).symm)
      (cast (smoothMNew_one K hC M) (m' (smoothIdx1New K)))
  else
    ofBoolM hM_bool j (by omega) (smoothDecodeBlock hC m' (j.val - 2) (by omega))

/-- Decode a smoothed prefix `PrefixLT (smoothMNew K hC M) j` to `PrefixLT M i`. -/
@[expose] def smoothDecodePrefix {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (smoothC' C K + 1)) (hj : 1 < j.val)
    (pre : PrefixLT (smoothMNew K hC M) j) :
    PrefixLT M ⟨(j.val - 2) / (4 * K + 1) + 2, by
      have : (j.val - 2) / (4 * K + 1) < C - 1 := Nat.div_lt_of_lt_mul
        (by have hj_lt := j.isLt; dsimp only [smoothC'] at hj_lt; rw [Nat.mul_comm]; omega)
      omega⟩ := fun k =>
  if hk0 : k.1.val = 0 then
    cast (congrArg M (Fin.ext hk0).symm)
      (cast (smoothMNew_zero K hC M) (pre ⟨0, by rw [Fin.val_zero]; omega⟩))
  else if hk1 : k.1.val = 1 then
    cast (congrArg M (Fin.ext hk1 : k.1 = smoothIdx1 hC).symm)
      (cast (smoothMNew_one K hC M) (pre ⟨smoothIdx1New K, by dsimp [smoothIdx1New]; omega⟩))
  else
    let blk' := k.1.val - 2
    have hblk'_lt : blk' < (j.val - 2) / (4 * K + 1) := by
      have hk := k.2; dsimp only at hk; omega
    ofBoolM hM_bool k.1 (by omega) (majorityBool fun t : Fin (2 * K + 1) =>
      let idx := 2 + blk' * (4 * K + 1) + 2 * t.val
      have hidx_lt : idx < j.val := by
        have hmul : (blk' + 1) * (4 * K + 1) ≤ (j.val - 2) / (4 * K + 1) * (4 * K + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hdiv : (j.val - 2) / (4 * K + 1) * (4 * K + 1) ≤ j.val - 2 := Nat.div_mul_le_self _ _
        rw [Nat.add_mul, one_mul] at hmul; omega
      cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by omega⟩) (by dsimp [idx]; omega))
        (pre ⟨⟨idx, by omega⟩, hidx_lt⟩))

/-- Assemble a smoothed transcript from `(m0, m1, realBits, dummyBits)`. -/
@[expose] def smoothAssembleM' {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m0 : M 0) (m1 : M (smoothIdx1 hC))
    (rb : Fin (C - 1) → Fin (2 * K + 1) → Bool)
    (db : Fin (C - 1) → Fin (2 * K) → Bool) : Transcript (smoothMNew K hC M) := fun j =>
  if h0 : j.val = 0 then
    cast (congrArg (smoothMNew K hC M) (Fin.ext h0).symm)
      (cast (smoothMNew_zero K hC M).symm m0)
  else if h1 : j.val = 1 then
    cast (congrArg (smoothMNew K hC M) (Fin.ext h1 : j = smoothIdx1New K).symm)
      (cast (smoothMNew_one K hC M).symm m1)
  else
    let Blen := 4 * K + 1
    let blk : Fin (C - 1) :=
      ⟨(j.val - 2) / Blen, Nat.div_lt_of_lt_mul
        (by have hj_lt := j.isLt; dsimp only [smoothC'] at hj_lt
            rw [Nat.mul_comm Blen (C - 1)]; dsimp only [Blen]; omega)⟩
    let off := (j.val - 2) % Blen
    have hoff_lt : off < Blen := Nat.mod_lt _ (by dsimp [Blen]; omega)
    let b : Bool :=
      if hoff : off % 2 = 0 then rb blk ⟨off / 2, by dsimp [Blen] at hoff_lt ⊢; omega⟩
      else db blk ⟨off / 2, by dsimp [Blen] at hoff_lt ⊢; omega⟩
    cast (smoothMNew_eq_bool K hC M (by omega)).symm b

theorem smoothRealBits_assemble {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m0 : M 0) (m1 : M (smoothIdx1 hC))
    (rb : Fin (C - 1) → Fin (2 * K + 1) → Bool) (db : Fin (C - 1) → Fin (2 * K) → Bool)
    (blk : Fin (C - 1)) (t : Fin (2 * K + 1)) :
    smoothRealBits hC (smoothAssembleM' hC m0 m1 rb db) blk.val blk.isLt t = rb blk t := by
  dsimp [smoothRealBits, smoothAssembleM']
  have hBlen : 0 < 4 * K + 1 := by omega
  have ht : 2 * t.val < 4 * K + 1 := by omega
  have hne0 : 2 + blk.val * (4 * K + 1) + 2 * t.val ≠ 0 := by omega
  have hne1 : 2 + blk.val * (4 * K + 1) + 2 * t.val ≠ 1 := by omega
  have hdiv : (2 + blk.val * (4 * K + 1) + 2 * t.val - 2) / (4 * K + 1) = blk.val := by
    rw [show 2 + blk.val * (4 * K + 1) + 2 * t.val - 2 = (4 * K + 1) * blk.val + 2 * t.val by
        rw [Nat.mul_comm]; omega,
      Nat.mul_add_div hBlen, Nat.div_eq_of_lt ht, add_zero]
  have hmod : (2 + blk.val * (4 * K + 1) + 2 * t.val - 2) % (4 * K + 1) = 2 * t.val := by
    rw [show 2 + blk.val * (4 * K + 1) + 2 * t.val - 2 = (4 * K + 1) * blk.val + 2 * t.val by
        rw [Nat.mul_comm]; omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  simp only [hne0, hne1, ↓reduceDIte, hdiv, hmod]
  have hev : (2 * t.val) % 2 = 0 := by omega
  simp only [hev, ↓reduceDIte, cast_cast]
  have h2t : (2 * t.val) / 2 = t.val := by omega
  rw [cast_eq]
  exact congrArg (rb blk) (Fin.ext h2t)

theorem smoothDummyBits_assemble {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m0 : M 0) (m1 : M (smoothIdx1 hC))
    (rb : Fin (C - 1) → Fin (2 * K + 1) → Bool) (db : Fin (C - 1) → Fin (2 * K) → Bool)
    (blk : Fin (C - 1)) (t : Fin (2 * K)) :
    smoothDummyBits hC (smoothAssembleM' hC m0 m1 rb db) blk t = db blk t := by
  dsimp [smoothDummyBits, smoothAssembleM']
  have hBlen : 0 < 4 * K + 1 := by omega
  have ht : 2 * t.val + 1 < 4 * K + 1 := by omega
  have hne1 : 2 + blk.val * (4 * K + 1) + (2 * t.val + 1) ≠ 1 := by omega
  have hdiv : (2 + blk.val * (4 * K + 1) + (2 * t.val + 1) - 2) / (4 * K + 1) = blk.val := by
    rw [show 2 + blk.val * (4 * K + 1) + (2 * t.val + 1) - 2 =
          (4 * K + 1) * blk.val + (2 * t.val + 1) by rw [Nat.mul_comm]; omega,
      Nat.mul_add_div hBlen, Nat.div_eq_of_lt ht, add_zero]
  have hmod : (2 + blk.val * (4 * K + 1) + (2 * t.val + 1) - 2) % (4 * K + 1) =
      2 * t.val + 1 := by
    rw [show 2 + blk.val * (4 * K + 1) + (2 * t.val + 1) - 2 =
          (4 * K + 1) * blk.val + (2 * t.val + 1) by rw [Nat.mul_comm]; omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  simp only [hne1, ↓reduceDIte, hdiv, hmod]
  have hodd : (2 * t.val + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceDIte, cast_cast]
  have h2t : (2 * t.val + 1) / 2 = t.val := by omega
  rw [cast_eq]
  exact congrArg (db blk) (Fin.ext h2t)

theorem smoothDecodeTrans_assemble {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M (smoothIdx1 hC))
    (rb : Fin (C - 1) → Fin (2 * K + 1) → Bool) (db : Fin (C - 1) → Fin (2 * K) → Bool) :
    smoothDecodeTrans hC hM_bool (smoothAssembleM' hC m0 m1 rb db) = fun j =>
      if h0 : j.val = 0 then cast (congrArg M (Fin.ext h0).symm) m0
      else if h1 : j.val = 1 then
        cast (congrArg M (Fin.ext h1 : j = smoothIdx1 hC).symm) m1
      else ofBoolM hM_bool j (by omega) (majorityBool (rb ⟨j.val - 2, by omega⟩)) := by
  funext j
  by_cases h0 : j.val = 0
  · have hj : j = 0 := Fin.ext h0; subst hj
    simp only [smoothDecodeTrans, smoothAssembleM', Fin.val_zero, ↓reduceDIte, cast_cast]
  · by_cases h1 : j.val = 1
    · have hj : j = smoothIdx1 hC := Fin.ext h1; subst hj
      simp only [smoothDecodeTrans, smoothAssembleM', smoothIdx1, smoothIdx1New,
        Nat.one_ne_zero, ↓reduceDIte]
      exact cast_cast _ _ _
    · simp only [smoothDecodeTrans, h0, h1, ↓reduceDIte]
      congr 1
      dsimp only [smoothDecodeBlock]
      congr 1; funext t
      exact smoothRealBits_assemble hC m0 m1 rb db ⟨j.val - 2, by omega⟩ t

/-- Product decomposition of `Transcript (smoothMNew K hC M)`. -/
@[expose] def smoothEquivM' {C K : ℕ} (hC : 2 ≤ C) (M : Fin (C + 1) → Type) :
    Transcript (smoothMNew K hC M) ≃
      M 0 × M (smoothIdx1 hC) ×
        (Fin (C - 1) → Fin (2 * K + 1) → Bool) × (Fin (C - 1) → Fin (2 * K) → Bool) where
  toFun m' :=
    (cast (smoothMNew_zero K hC M) (m' 0),
     cast (smoothMNew_one K hC M) (m' (smoothIdx1New K)),
     fun blk => smoothRealBits hC m' blk.val blk.isLt,
     smoothDummyBits hC m')
  invFun z := smoothAssembleM' hC z.1 z.2.1 z.2.2.1 z.2.2.2
  left_inv m' := by
    funext j; dsimp only [smoothAssembleM', smoothRealBits, smoothDummyBits]
    by_cases h0 : j.val = 0
    · have hj : j = 0 := Fin.ext h0; subst hj
      simp only [Fin.val_zero, ↓reduceDIte, cast_cast]; exact cast_eq _ _
    · by_cases h1 : j.val = 1
      · have hj : j = smoothIdx1New K := Fin.ext h1; subst hj
        simp only [smoothIdx1New, Nat.one_ne_zero, ↓reduceDIte]; exact cast_eq _ _
      · simp only [h0, h1, ↓reduceDIte]
        set Blen := 4 * K + 1
        have hdiv : ((j.val - 2) / Blen) * Blen + (j.val - 2) % Blen = j.val - 2 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hmk : ∀ (k : Fin (smoothC' C K + 1)) (hk : k = j) (hk1 : 1 < k.val),
            cast (smoothMNew_eq_bool K hC M (by omega)).symm
              (cast (smoothMNew_eq_bool K hC M hk1) (m' k)) = m' j := fun k hk _ => by
          subst hk; exact cast_cast _ _ _
        by_cases hoff : ((j.val - 2) % Blen) % 2 = 0
        · simp only [show ((j.val - 2) % (4 * K + 1)) % 2 = 0 from hoff, ↓reduceDIte]
          exact hmk ⟨2 + (j.val - 2) / Blen * Blen + 2 * ((j.val - 2) % Blen / 2), by omega⟩
            (Fin.ext (by dsimp; omega)) (by dsimp; omega)
        · simp only [show ¬(((j.val - 2) % (4 * K + 1)) % 2 = 0) from hoff, ↓reduceDIte]
          exact hmk ⟨2 + (j.val - 2) / Blen * Blen + (2 * ((j.val - 2) % Blen / 2) + 1), by omega⟩
            (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  right_inv := fun ⟨m0, m1, rb, db⟩ => by
    refine Prod.ext
      (by simp only [smoothAssembleM', Fin.val_zero, ↓reduceDIte]; exact cast_cast _ _ _)
      (Prod.ext
        (by simp only [smoothAssembleM', smoothIdx1New, Nat.one_ne_zero, ↓reduceDIte]
            exact cast_cast _ _ _)
        (Prod.ext
          (funext fun blk => funext fun t => smoothRealBits_assemble hC m0 m1 rb db blk t)
          (funext fun blk => funext fun t => smoothDummyBits_assemble hC m0 m1 rb db blk t)))

/-- Product decomposition of `Transcript M` for bit-by-bit protocols (`M j = Bool` for `j > 1`). -/
@[expose] def smoothEquivM {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) :
    Transcript M ≃ M 0 × M (smoothIdx1 hC) × (Fin (C - 1) → Bool) where
  toFun m :=
    (m 0, m (smoothIdx1 hC),
     fun blk => toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
       (m ⟨blk.val + 2, by omega⟩))
  invFun z j :=
    if h0 : j.val = 0 then cast (congrArg M (Fin.ext h0).symm) z.1
    else if h1 : j.val = 1 then
      cast (congrArg M (Fin.ext h1 : j = smoothIdx1 hC).symm) z.2.1
    else ofBoolM hM_bool j (by omega) (z.2.2 ⟨j.val - 2, by omega⟩)
  left_inv m := by
    funext j; by_cases h0 : j.val = 0
    · have hj : j = 0 := Fin.ext h0; subst hj; simp
    · by_cases h1 : j.val = 1
      · have hj : j = smoothIdx1 hC := Fin.ext h1; subst hj
        simp only [smoothIdx1, Nat.one_ne_zero, ↓reduceDIte]; exact cast_eq _ _
      · simp only [h0, h1, ↓reduceDIte]
        have hstep : ∀ (k : Fin (C + 1)) (hk : k = j) (hk1 : 1 < k.val),
            ofBoolM hM_bool j (by omega) (toBoolM hM_bool k hk1 (m k)) = m j :=
          fun k hk hk1 => by subst hk; exact ofBoolM_toBoolM hM_bool k hk1 (m k)
        exact hstep ⟨j.val - 2 + 2, by omega⟩ (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  right_inv := fun ⟨m0, m1, bs⟩ => by
    refine Prod.ext (by simp) (Prod.ext (by
      simp only [smoothIdx1, Nat.one_ne_zero, ↓reduceDIte]; exact cast_eq _ _) ?_)
    funext blk; simp [toBoolM_ofBoolM]

/-- Build a `PMF Bool` from a nonnegative probability table summing to `1`. -/
@[expose] noncomputable def mkBoolPMF (bProb : Bool → ℝ) (hnn : ∀ b, 0 ≤ bProb b)
    (hsum : bProb false + bProb true = 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (bProb b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (hnn true) (hnn false),
      add_comm, hsum, ENNReal.ofReal_one])

/-- Conditional probability `p(m_i = true | x, preM)` for Alice's round `i > 1`. -/
@[expose] noncomputable def smoothPTrueA {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (x : X) (preM : PrefixLT M i) : ℝ :=
  let num := (margXPrefixLE p i (x, fun k =>
    if hlt : k.1.val < i.val then preM ⟨k.1, hlt⟩
    else cast (congrArg M (show i = k.1 from
      Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i hi true))).toReal
  let den := (margXPrefixLT p i (x, preM)).toReal
  if den = 0 then 1 / 2 else num / den

/-- Conditional probability `p(m_i = true | y, preM)` for Bob's round `i > 1`. -/
@[expose] noncomputable def smoothPTrueB {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (y : Y) (preM : PrefixLT M i) : ℝ :=
  let num := (margYPrefixLE p i (y, fun k =>
    if hlt : k.1.val < i.val then preM ⟨k.1, hlt⟩
    else cast (congrArg M (show i = k.1 from
      Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i hi true))).toReal
  let den := (margYPrefixLT p i (y, preM)).toReal
  if den = 0 then 1 / 2 else num / den

theorem smoothPTrueA_mem_Icc {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (x : X) (preM : PrefixLT M i) :
    0 ≤ smoothPTrueA hM_bool p i hi x preM ∧ smoothPTrueA hM_bool p i hi x preM ≤ 1 := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  dsimp [smoothPTrueA]
  split_ifs with h0
  · constructor <;> norm_num
  · have hpos : 0 < (margXPrefixLT p i (x, preM)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    refine ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).mpr ?_⟩
    rw [margXPrefixLE_eq_map, margXPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      simp only [Prod.mk.injEq] at h1 ⊢
      exact ⟨h1.1, funext fun k => by
        have := congrFun h1.2 ⟨k.1, le_of_lt k.2⟩
        simpa [prefixLE_apply, prefixLT_apply, k.2] using this⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

theorem smoothPTrueB_mem_Icc {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (y : Y) (preM : PrefixLT M i) :
    0 ≤ smoothPTrueB hM_bool p i hi y preM ∧ smoothPTrueB hM_bool p i hi y preM ≤ 1 := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  dsimp [smoothPTrueB]
  split_ifs with h0
  · constructor <;> norm_num
  · have hpos : 0 < (margYPrefixLT p i (y, preM)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    refine ⟨div_nonneg ENNReal.toReal_nonneg hpos.le, (div_le_one hpos).mpr ?_⟩
    rw [margYPrefixLE_eq_map, margYPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      simp only [Prod.mk.injEq] at h1 ⊢
      exact ⟨h1.1, funext fun k => by
        have := congrFun h1.2 ⟨k.1, le_of_lt k.2⟩
        simpa [prefixLE_apply, prefixLT_apply, k.2] using this⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Alice's smoothed message kernel `πA` for `mkProtocolDist`. -/
@[expose] noncomputable def smoothPiA {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 1 }) →
      X → PrefixLT (smoothMNew K hC M) j.1 → PMF (smoothMNew K hC M j.1) := fun j x pre => by
  classical
  exact if h1 : j.1.val = 1 then
    let m0 : M 0 := cast (smoothMNew_zero K hC M) (pre ⟨0, by rw [Fin.val_zero]; exact j.2.1⟩)
    let i1 := smoothIdx1 hC
    let pre0 : PrefixLT M i1 := fun k =>
      cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
        Fin.ext (by
          have hk := k.2; dsimp only [i1, smoothIdx1] at hk; rw [Fin.val_zero]; omega))) m0
    let m1PMF : PMF (M i1) :=
      if hpos : 0 < (margXPrefixLT p i1 (x, pre0)).toReal then
        PMF.ofFintype (fun v => ENNReal.ofReal
          ((margXPrefixLE p i1 (x, fun k =>
            if hlt : k.1.val < 1 then
              cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
                Fin.ext (by rw [Fin.val_zero]; omega))) m0
            else
              cast (congrArg M (show i1 = k.1 from
                Fin.ext (by
                  have hk := k.2; dsimp only [i1, smoothIdx1] at hk ⊢; omega))) v)).toReal /
          (margXPrefixLT p i1 (x, pre0)).toReal)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg ENNReal.toReal_nonneg hpos.le)]
          have hs : ∑ v : M i1,
              (margXPrefixLE p i1 (x, fun k =>
                if hlt : k.1.val < 1 then
                  cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
                    Fin.ext (by rw [Fin.val_zero]; omega))) m0
                else
                  cast (congrArg M (show i1 = k.1 from
                    Fin.ext (by
                      have hk := k.2; dsimp only [i1, smoothIdx1] at hk ⊢; omega))) v)).toReal =
              (margXPrefixLT p i1 (x, pre0)).toReal := by
            rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
            simp_rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : (x, pre0) = (u.1, prefixLT u.2.2 i1)
            · simp only [hu, ↓reduceIte]
              rw [Finset.sum_eq_single (u.2.2 i1)]
              · have heq : (x, fun k : { k : Fin (C + 1) // k.val ≤ i1.val } =>
                    if hlt : k.1.val < 1 then
                      cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
                        Fin.ext (by rw [Fin.val_zero]; omega))) m0
                    else
                      cast (congrArg M (show i1 = k.1 from
                        Fin.ext (by have hk := k.2; dsimp only [i1, smoothIdx1] at hk ⊢; omega)))
                        (u.2.2 i1)) = (u.1, prefixLE u.2.2 i1) := by
                  simp only [Prod.mk.injEq] at hu ⊢
                  refine ⟨hu.1, funext fun k => ?_⟩
                  by_cases hk : k.1.val < 1
                  · have := congrFun hu.2 ⟨k.1, hk⟩
                    simpa [pre0, prefixLT_apply, prefixLE_apply, hk] using this
                  · have hk1 : k.1 = i1 := Fin.ext
                      (by have hk' := k.2; dsimp only [i1, smoothIdx1] at hk' ⊢; omega)
                    rcases k with ⟨k1, hk1_le⟩; dsimp only at hk1 ⊢; subst hk1
                    simp [prefixLE_apply, hk]
                simp only [heq, ↓reduceIte]
              · intro v _ hv; split_ifs with h'
                · exfalso; apply hv
                  simp only [Prod.mk.injEq] at h'
                  have := congrFun h'.2 ⟨i1, le_rfl⟩
                  have hni1 : ¬(i1.val < 1) := by dsimp [i1, smoothIdx1]; omega
                  simp only [prefixLE_apply, hni1, ↓reduceDIte, cast_eq] at this
                  exact this
                · rfl
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · simp only [hu, ↓reduceIte]
              refine Finset.sum_eq_zero fun v _ => ?_
              split_ifs with h'
              · exfalso; apply hu
                simp only [Prod.mk.injEq] at h' ⊢
                exact ⟨h'.1, funext fun k => by
                  have := congrFun h'.2 ⟨k.1, le_of_lt k.2⟩
                  have hk1 : k.1.val < 1 := k.2
                  simpa [pre0, prefixLE_apply, prefixLT_apply, hk1] using this⟩
              · rfl
          rw [← Finset.sum_div, hs, div_self hpos.ne', ENNReal.ofReal_one])
      else PMF.uniformOfFintype _
    m1PMF.map (cast (by
      have hj : j.1 = smoothIdx1New K := Fin.ext h1
      rw [hj, smoothMNew_one]))
  else
    let Blen := 4 * K + 1
    let off := (j.1.val - 2) % Blen
    let bPMF : PMF Bool :=
      if hoff : off % 2 = 1 then PMF.uniformOfFintype Bool
      else
        let i : Fin (C + 1) := ⟨(j.1.val - 2) / Blen + 2, by
          have : (j.1.val - 2) / Blen < C - 1 := Nat.div_lt_of_lt_mul
            (by have hj_lt := j.1.isLt; dsimp only [smoothC'] at hj_lt
                rw [Nat.mul_comm Blen (C - 1)]; dsimp only [Blen]; omega)
          omega⟩
        have hi1 : 1 < i.val := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)
        let preM := smoothDecodePrefix hC hM_bool j.1 (by have := j.2.1; omega) pre
        let pT := smoothPTrueA hM_bool p i hi1 x preM
        let t := off / 2
        let rPrev : Fin t → Bool := fun k =>
          let idx := 2 + ((j.1.val - 2) / Blen) * Blen + 2 * k.val
          have hidx : idx < j.1.val := by
            have hdiv : ((j.1.val - 2) / Blen) * Blen + (j.1.val - 2) % Blen = j.1.val - 2 := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
            have hk_lt := k.isLt; dsimp only [off, t] at hk_lt ⊢; have := j.2.1; omega
          cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by omega⟩) (by dsimp [idx]; omega))
            (pre ⟨⟨idx, by omega⟩, hidx⟩)
        mkBoolPMF (blockStepProb β pT t rPrev)
          (fun b => by
            have h01 := smoothPTrueA_mem_Icc hM_bool p i hi1 x preM
            have hs := blockStepProb_smooth hβ0 hβ1 h01.1 h01.2 t rPrev b
            rw [abs_le] at hs; linarith)
          (blockStepProb_sum β pT t rPrev)
    bPMF.map (cast (smoothMNew_eq_bool K hC M (by have := j.2.1; omega)).symm)

/-- Bob's smoothed message kernel `πB` for `mkProtocolDist`. -/
@[expose] noncomputable def smoothPiB {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 0 }) →
      Y → PrefixLT (smoothMNew K hC M) j.1 → PMF (smoothMNew K hC M j.1) := fun j y pre => by
  classical
  have hj1 : 1 < j.1.val := by have := j.2.1; have := j.2.2; omega
  let Blen := 4 * K + 1
  let off := (j.1.val - 2) % Blen
  let bPMF : PMF Bool :=
    if hoff : off % 2 = 1 then PMF.uniformOfFintype Bool
    else
      let i : Fin (C + 1) := ⟨(j.1.val - 2) / Blen + 2, by
        have : (j.1.val - 2) / Blen < C - 1 := Nat.div_lt_of_lt_mul
          (by have hj_lt := j.1.isLt; dsimp only [smoothC'] at hj_lt
              rw [Nat.mul_comm Blen (C - 1)]; dsimp only [Blen]; omega)
        omega⟩
      have hi1 : 1 < i.val := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)
      let preM := smoothDecodePrefix hC hM_bool j.1 hj1 pre
      let pT := smoothPTrueB hM_bool p i hi1 y preM
      let t := off / 2
      let rPrev : Fin t → Bool := fun k =>
        let idx := 2 + ((j.1.val - 2) / Blen) * Blen + 2 * k.val
        have hidx : idx < j.1.val := by
          have hdiv : ((j.1.val - 2) / Blen) * Blen + (j.1.val - 2) % Blen = j.1.val - 2 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have hk_lt := k.isLt; dsimp only [off, t] at hk_lt ⊢; omega
        cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by omega⟩) (by dsimp [idx]; omega))
          (pre ⟨⟨idx, by omega⟩, hidx⟩)
      mkBoolPMF (blockStepProb β pT t rPrev)
        (fun b => by
          have h01 := smoothPTrueB_mem_Icc hM_bool p i hi1 y preM
          have hs := blockStepProb_smooth hβ0 hβ1 h01.1 h01.2 t rPrev b
          rw [abs_le] at hs; linarith)
        (blockStepProb_sum β pT t rPrev)
  exact bPMF.map (cast (smoothMNew_eq_bool K hC M hj1).symm)

/-- Initial public-randomness distribution for the smoothed protocol. -/
@[expose] noncomputable def smoothMu0 {X Y : Type*}
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) : PMF (smoothMNew K hC M 0) :=
  (margM0 p).map (cast (smoothMNew_zero K hC M).symm)

/-- The smoothed protocol distribution constructed via `mkProtocolDist`. -/
@[expose] noncomputable def smoothProtoDist {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    PMF (X × Y × Transcript (smoothMNew K hC M)) :=
  mkProtocolDist (margXY p) (smoothMu0 hC p)
    (smoothPiA hC hM_bool p hβ0 hβ1) (smoothPiB hC hM_bool p hβ0 hβ1)

theorem cast_map_apply_toReal.{u} {α β : Type u} (h : α = β) (ν : PMF α) (a : α) :
    ((ν.map (cast h)) (cast h a)).toReal = (ν a).toReal := by
  subst h; simp

theorem smoothC'_eq (C K : ℕ) : smoothC' C K = 1 + (C - 1) * (4 * K + 1) := rfl

theorem smoothIdx1_eq {C : ℕ} (hC : 2 ≤ C) : smoothIdx1 hC = ⟨1, by omega⟩ := rfl

theorem smoothIdx1_val {C : ℕ} (hC : 2 ≤ C) : (smoothIdx1 hC).val = 1 := rfl

theorem smoothIdx1New_val {C : ℕ} (K : ℕ) : (smoothIdx1New (C := C) K).val = 1 := rfl

theorem smoothRealBits_apply {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m' : Transcript (smoothMNew K hC M)) (blk : ℕ) (hblk : blk < C - 1) (t : Fin (2 * K + 1)) :
    smoothRealBits hC m' blk hblk t =
      let idx := 2 + blk * (4 * K + 1) + 2 * t.val
      have hidx : idx < smoothC' C K + 1 := by
        have h1 : blk * (4 * K + 1) + 2 * t.val < (blk + 1) * (4 * K + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have h2 : (blk + 1) * (4 * K + 1) ≤ (C - 1) * (4 * K + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp [smoothC']; omega
      cast (smoothMNew_eq_bool K hC M (j := ⟨idx, hidx⟩) (by dsimp [idx]; omega))
        (m' ⟨idx, hidx⟩) := rfl

theorem smoothDecodeBlock_eq {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (m' : Transcript (smoothMNew K hC M)) (blk : ℕ) (hblk : blk < C - 1) :
    smoothDecodeBlock hC m' blk hblk = majorityBool (smoothRealBits hC m' blk hblk) := rfl

theorem smoothDecodeTrans_apply {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m' : Transcript (smoothMNew K hC M)) (j : Fin (C + 1)) :
    smoothDecodeTrans hC hM_bool m' j =
      if h0 : j.val = 0 then
        cast (congrArg M (Fin.ext h0).symm) (cast (smoothMNew_zero K hC M) (m' 0))
      else if h1 : j.val = 1 then
        cast (congrArg M (Fin.ext h1 : j = smoothIdx1 hC).symm)
          (cast (smoothMNew_one K hC M) (m' (smoothIdx1New K)))
      else
        ofBoolM hM_bool j (by omega) (smoothDecodeBlock hC m' (j.val - 2) (by omega)) := rfl

theorem smoothDecodePrefix_apply {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (smoothC' C K + 1)) (hj : 1 < j.val) (pre : PrefixLT (smoothMNew K hC M) j)
    (k : {k : Fin (C + 1) // k.val < ((j.val - 2) / (4 * K + 1) + 2)}) :
    smoothDecodePrefix hC hM_bool j hj pre k =
      if hk0 : k.1.val = 0 then
        cast (congrArg M (Fin.ext hk0).symm)
          (cast (smoothMNew_zero K hC M) (pre ⟨0, by rw [Fin.val_zero]; omega⟩))
      else if hk1 : k.1.val = 1 then
        cast (congrArg M (Fin.ext hk1 : k.1 = smoothIdx1 hC).symm)
          (cast (smoothMNew_one K hC M) (pre ⟨smoothIdx1New K, by dsimp [smoothIdx1New]; omega⟩))
      else
        let blk' := k.1.val - 2
        have hblk'_lt : blk' < (j.val - 2) / (4 * K + 1) := by
          have := k.2; omega
        ofBoolM hM_bool k.1 (by omega) (majorityBool fun t : Fin (2 * K + 1) =>
          let idx := 2 + blk' * (4 * K + 1) + 2 * t.val
          have hidx_lt : idx < j.val := by
            have hmul : (blk' + 1) * (4 * K + 1) ≤ (j.val - 2) / (4 * K + 1) * (4 * K + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have hdiv : (j.val - 2) / (4 * K + 1) * (4 * K + 1) ≤ j.val - 2 :=
              Nat.div_mul_le_self _ _
            rw [Nat.add_mul, one_mul] at hmul; omega
          cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by omega⟩) (by dsimp [idx]; omega))
            (pre ⟨⟨idx, by omega⟩, hidx_lt⟩)) := rfl

theorem smoothEquivM_apply {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m : Transcript M) :
    smoothEquivM hC hM_bool m =
      (m 0, m (smoothIdx1 hC),
       fun blk => toBoolM hM_bool ⟨blk.val + 2, by omega⟩ (by dsimp; omega)
         (m ⟨blk.val + 2, by omega⟩)) := rfl

theorem mkBoolPMF_apply_toReal (bProb : Bool → ℝ) (hnn : ∀ b, 0 ≤ bProb b)
    (hsum : bProb false + bProb true = 1) (b : Bool) :
    (mkBoolPMF bProb hnn hsum b).toReal = bProb b := by
  dsimp [mkBoolPMF]; exact ENNReal.toReal_ofReal (hnn b)

theorem smoothPTrueA_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (x : X) (preM : PrefixLT M i) :
    smoothPTrueA hM_bool p i hi x preM =
      let num := (margXPrefixLE p i (x, fun k =>
        if hlt : k.1.val < i.val then preM ⟨k.1, hlt⟩
        else cast (congrArg M (show i = k.1 from
          Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i hi true))).toReal
      let den := (margXPrefixLT p i (x, preM)).toReal
      if den = 0 then 1 / 2 else num / den := rfl

theorem smoothPTrueB_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type}
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (hi : 1 < i.val)
    (y : Y) (preM : PrefixLT M i) :
    smoothPTrueB hM_bool p i hi y preM =
      let num := (margYPrefixLE p i (y, fun k =>
        if hlt : k.1.val < i.val then preM ⟨k.1, hlt⟩
        else cast (congrArg M (show i = k.1 from
          Fin.ext (le_antisymm k.2 (not_lt.mp hlt)).symm)) (ofBoolM hM_bool i hi true))).toReal
      let den := (margYPrefixLT p i (y, preM)).toReal
      if den = 0 then 1 / 2 else num / den := rfl

theorem smoothMu0_eq {X Y : Type*} {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) :
    smoothMu0 (K := K) hC p = (margM0 p).map (cast (smoothMNew_zero K hC M).symm) := rfl

theorem smoothProtoDist_eq {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    smoothProtoDist (K := K) hC hM_bool p hβ0 hβ1 =
      mkProtocolDist (margXY p) (smoothMu0 hC p)
        (smoothPiA hC hM_bool p hβ0 hβ1) (smoothPiB hC hM_bool p hβ0 hβ1) := rfl

/-- Original round index `i = (j - 2) / (4K + 1) + 2` corresponding to smoothed round `j`. -/
@[expose] def smoothBlockOrigIdx {C K : ℕ} (hC : 2 ≤ C) (j : Fin (smoothC' C K + 1)) :
    Fin (C + 1) :=
  ⟨(j.val - 2) / (4 * K + 1) + 2, by
    have hpos : 0 < (C - 1) * (4 * K + 1) := Nat.mul_pos (by omega) (by omega)
    have : (j.val - 2) / (4 * K + 1) < C - 1 := Nat.div_lt_of_lt_mul
      (by have hj_lt := j.isLt; dsimp only [smoothC'] at hj_lt
          rw [Nat.mul_comm (4 * K + 1) (C - 1)]; omega)
    omega⟩

/-- Previous real-step bits within the current block of smoothed round `j`. -/
@[expose] def smoothBlockPrevBits {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (j : Fin (smoothC' C K + 1)) (hj : 1 < j.val) (pre : PrefixLT (smoothMNew K hC M) j) :
    Fin ((j.val - 2) % (4 * K + 1) / 2) → Bool := fun k =>
  let idx := 2 + ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + 2 * k.val
  have hidx : idx < j.val := by
    have hdiv : ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + (j.val - 2) % (4 * K + 1) =
        j.val - 2 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hk_lt := k.isLt; dsimp only [idx]; omega
  cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by omega⟩) (by dsimp [idx]; omega))
    (pre ⟨⟨idx, by omega⟩, hidx⟩)

theorem smoothBlockOrigIdx_val {C K : ℕ} (hC : 2 ≤ C) (j : Fin (smoothC' C K + 1)) :
    (smoothBlockOrigIdx hC j).val = (j.val - 2) / (4 * K + 1) + 2 := rfl

theorem smoothBlockPrevBits_apply {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (j : Fin (smoothC' C K + 1)) (hj : 1 < j.val) (pre : PrefixLT (smoothMNew K hC M) j)
    (k : Fin ((j.val - 2) % (4 * K + 1) / 2)) :
    smoothBlockPrevBits hC j hj pre k =
      let idx := 2 + ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + 2 * k.val
      cast (smoothMNew_eq_bool K hC M (j := ⟨idx, by
        have hdiv : ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + (j.val - 2) % (4 * K + 1) =
            j.val - 2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
        have hk_lt := k.isLt; have := j.isLt; dsimp only [idx]; omega⟩) (by dsimp [idx]; omega))
        (pre ⟨⟨idx, by
          have hdiv : ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + (j.val - 2) % (4 * K + 1) =
              j.val - 2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have hk_lt := k.isLt; have := j.isLt; dsimp only [idx]; omega⟩, by
          have hdiv : ((j.val - 2) / (4 * K + 1)) * (4 * K + 1) + (j.val - 2) % (4 * K + 1) =
              j.val - 2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
          have hk_lt := k.isLt; dsimp only [idx]; omega⟩) := rfl

theorem smoothPiA_apply_gt_one_odd {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 1 }) (hj : 1 < j.1.val)
    (hoff : ((j.1.val - 2) % (4 * K + 1)) % 2 = 1)
    (x : X) (pre : PrefixLT (smoothMNew K hC M) j.1) (b : Bool) :
    (smoothPiA hC hM_bool p hβ0 hβ1 j x pre
      (cast (smoothMNew_eq_bool K hC M hj).symm b)).toReal = 1 / 2 := by
  have hj1 : j.1.val ≠ 1 := by omega
  dsimp only [smoothPiA]
  simp only [hj1, ↓reduceDIte, cast_map_apply_toReal, hoff, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem smoothPiA_apply_gt_one_even {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 1 }) (hj : 1 < j.1.val)
    (hoff : ((j.1.val - 2) % (4 * K + 1)) % 2 ≠ 1)
    (x : X) (pre : PrefixLT (smoothMNew K hC M) j.1) (b : Bool) :
    (smoothPiA hC hM_bool p hβ0 hβ1 j x pre
      (cast (smoothMNew_eq_bool K hC M hj).symm b)).toReal =
      blockStepProb β
        (smoothPTrueA hM_bool p (smoothBlockOrigIdx hC j.1)
          (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)) x
          (smoothDecodePrefix hC hM_bool j.1 hj pre))
        ((j.1.val - 2) % (4 * K + 1) / 2)
        (smoothBlockPrevBits hC j.1 hj pre) b := by
  have hj1 : j.1.val ≠ 1 := by omega
  dsimp only [smoothPiA]
  simp only [hj1, ↓reduceDIte, cast_map_apply_toReal, hoff, mkBoolPMF_apply_toReal]
  rfl

theorem smoothPiA_one_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 1 }) (h1 : j.1.val = 1)
    (x : X) (pre : PrefixLT (smoothMNew K hC M) j.1) (v : M (smoothIdx1 hC))
    (hpos : 0 < (margXPrefixLT p (smoothIdx1 hC) (x, fun k =>
      cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
        Fin.ext (by have hk := k.2; dsimp only [smoothIdx1] at hk; rw [Fin.val_zero]; omega)))
        (cast (smoothMNew_zero K hC M) (pre ⟨0, by rw [Fin.val_zero]; exact j.2.1⟩)))).toReal) :
    (smoothPiA hC hM_bool p hβ0 hβ1 j x pre
      (cast (by have hj : j.1 = smoothIdx1New K := Fin.ext h1; rw [hj, smoothMNew_one]) v)).toReal =
      (margXPrefixLE p (smoothIdx1 hC) (x, fun k =>
        if hlt : k.1.val < 1 then
          cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
            Fin.ext (by rw [Fin.val_zero]; omega)))
            (cast (smoothMNew_zero K hC M) (pre ⟨0, by rw [Fin.val_zero]; exact j.2.1⟩))
        else
          cast (congrArg M (show smoothIdx1 hC = k.1 from
            Fin.ext (by have hk := k.2; dsimp only [smoothIdx1] at hk ⊢; omega))) v)).toReal /
      (margXPrefixLT p (smoothIdx1 hC) (x, fun k =>
        cast (congrArg M (show (0 : Fin (C + 1)) = k.1 from
          Fin.ext (by have hk := k.2; dsimp only [smoothIdx1] at hk; rw [Fin.val_zero]; omega)))
          (cast (smoothMNew_zero K hC M) (pre ⟨0,
            by rw [Fin.val_zero]; exact j.2.1⟩)))).toReal := by
  dsimp only [smoothPiA]; simp only [h1, ↓reduceDIte, hpos]
  rw [cast_map_apply_toReal, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)]

theorem smoothPiB_apply_odd {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 0 }) (hj : 1 < j.1.val)
    (hoff : ((j.1.val - 2) % (4 * K + 1)) % 2 = 1)
    (y : Y) (pre : PrefixLT (smoothMNew K hC M) j.1) (b : Bool) :
    (smoothPiB hC hM_bool p hβ0 hβ1 j y pre
      (cast (smoothMNew_eq_bool K hC M hj).symm b)).toReal = 1 / 2 := by
  dsimp only [smoothPiB]
  simp only [cast_map_apply_toReal, hoff, ↓reduceDIte, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem smoothPiB_apply_even {X Y : Type*} [Fintype X] [Fintype Y]
    {C K : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (hM_bool : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (j : { j : Fin (smoothC' C K + 1) // 0 < j.val ∧ j.val % 2 = 0 }) (hj : 1 < j.1.val)
    (hoff : ((j.1.val - 2) % (4 * K + 1)) % 2 ≠ 1)
    (y : Y) (pre : PrefixLT (smoothMNew K hC M) j.1) (b : Bool) :
    (smoothPiB hC hM_bool p hβ0 hβ1 j y pre
      (cast (smoothMNew_eq_bool K hC M hj).symm b)).toReal =
      blockStepProb β
        (smoothPTrueB hM_bool p (smoothBlockOrigIdx hC j.1)
          (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 2 _)) y
          (smoothDecodePrefix hC hM_bool j.1 hj pre))
        ((j.1.val - 2) % (4 * K + 1) / 2)
        (smoothBlockPrevBits hC j.1 hj pre) b := by
  dsimp only [smoothPiB]
  simp only [cast_map_apply_toReal, hoff, ↓reduceDIte, mkBoolPMF_apply_toReal]
  rfl

end SmoothingHelpers

end Papers.arxiv_2312_03076

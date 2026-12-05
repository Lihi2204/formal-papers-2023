module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.DTMC
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Syntax and Semantics of PCTL(◇,□), rPCTL, PCTL*(◇,□), and rPCTL*

This module defines:
- The five-element truth-value lattice `TruthVal` (`𝔹₄ = {1111, 0111, 0011, 0001, 0000}`),
  its linear order, Heyting connectives, and bit accessors (Section 3).
- Probability comparison operators `CompOp` (`<, ≤, =, ≥, >`).
- Shared syntax (`PCTLFormula`, `PCTLStarState`, `PCTLStarPath`) and classical vs. robust
  semantics for `PCTL(◇,□)`, `rPCTL`, `PCTL*(◇,□)`, and `rPCTL*` (Sections 3–4).
- Measurability of all `PCTL*(◇,□)` and `rPCTL*` path events.
- Formula DAGs (`PCTLStarDAG`) whose node count matches the subformula closure size `|cl(φ)|`
  of Section 3.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset

/-! ### The Five-Valued Truth Lattice `𝔹₄` -/

/-- The five truth values `𝔹₄ = {0000, 0001, 0011, 0111, 1111}` ordered by
`0000 ≺ 0001 ≺ 0011 ≺ 0111 ≺ 1111` (Section 3). -/
inductive TruthVal : Type
  | v0000
  | v0001
  | v0011
  | v0111
  | v1111
  deriving DecidableEq, Repr

namespace TruthVal

/-- Numeric rank of a truth value in `{0, 1, 2, 3, 4}`. -/
@[expose] def toNat : TruthVal → ℕ
  | v0000 => 0
  | v0001 => 1
  | v0011 => 2
  | v0111 => 3
  | v1111 => 4

theorem toNat_injective : Function.Injective toNat := by
  intro a b h; cases a <;> cases b <;> simp [toNat] at h <;> rfl

instance instLinearOrder : LinearOrder TruthVal :=
  LinearOrder.lift' toNat toNat_injective

instance instBoundedOrder : BoundedOrder TruthVal where
  top := v1111
  le_top a := by cases a <;> decide
  bot := v0000
  bot_le a := by cases a <;> decide

instance instFintype : Fintype TruthVal where
  elems := {v0000, v0001, v0011, v0111, v1111}
  complete a := by cases a <;> simp

instance instInhabited : Inhabited TruthVal := ⟨v0000⟩

/-- Threshold truth value corresponding to bit index `k ∈ {0, 1, 2, 3}` (1-based `k+1` in paper):
`0 ↦ 1111`, `1 ↦ 0111`, `2 ↦ 0011`, `3 ↦ 0001`. -/
@[expose] def ofBitIdx : Fin 4 → TruthVal
  | ⟨0, _⟩ => v1111
  | ⟨1, _⟩ => v0111
  | ⟨2, _⟩ => v0011
  | ⟨3, _⟩ => v0001

@[simp] theorem ofBitIdx_zero : ofBitIdx 0 = v1111 := rfl
@[simp] theorem ofBitIdx_one : ofBitIdx 1 = v0111 := rfl
@[simp] theorem ofBitIdx_two : ofBitIdx 2 = v0011 := rfl
@[simp] theorem ofBitIdx_three : ofBitIdx 3 = v0001 := rfl

/-- Bit accessor `t[k]` (0-indexed: `k = 0` is the first bit `t[1]` in the paper). -/
@[expose] def bit (t : TruthVal) (k : Fin 4) : Bool :=
  decide (ofBitIdx k ≤ t)

@[simp] theorem bit_v1111 (k : Fin 4) : v1111.bit k = true := by fin_cases k <;> decide
@[simp] theorem bit_v0000 (k : Fin 4) : v0000.bit k = false := by fin_cases k <;> decide

theorem bit_eq_true_iff (t : TruthVal) (k : Fin 4) :
    t.bit k = true ↔ ofBitIdx k ≤ t := by
  simp [bit]

theorem bit_mono (t : TruthVal) {k₁ k₂ : Fin 4} (h : k₁ ≤ k₂) :
    t.bit k₁ = true → t.bit k₂ = true := by
  revert h
  fin_cases k₁ <;> fin_cases k₂ <;> cases t <;> decide

/-- A 4-bit vector `b : Fin 4 → Bool` belongs to `𝔹₄` iff it is monotone
(`b 0 ≤ b 1 ≤ b 2 ≤ b 3`). -/
@[expose] def IsValidBitVec (b : Fin 4 → Bool) : Prop :=
  ∀ k₁ k₂ : Fin 4, k₁ ≤ k₂ → b k₁ = true → b k₂ = true

theorem bit_isValidBitVec (t : TruthVal) : IsValidBitVec t.bit :=
  fun _ _ h => bit_mono t h

/-- Construct a `TruthVal` from the supremum of a Boolean predicate on `TruthVal`,
returning `v0000` when the predicate is false everywhere. -/
@[expose] def supPred (p : TruthVal → Bool) : TruthVal :=
  if p v1111 then v1111
  else if p v0111 then v0111
  else if p v0011 then v0011
  else if p v0001 then v0001
  else v0000

theorem le_supPred_iff (p : TruthVal → Bool) {t : TruthVal} (ht : t ≠ v0000) :
    t ≤ supPred p ↔ ∃ b : TruthVal, t ≤ b ∧ p b = true := by
  unfold supPred
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ => ⟨v1111, le_top, h1⟩, fun _ => le_top⟩
  · constructor
    · intro hle; exact ⟨v0111, hle, h2⟩
    · rintro ⟨b, htb, hpb⟩
      cases b
      · exact False.elim (ht (le_antisymm (htb.trans (by decide)) bot_le))
      · exact htb.trans (by decide)
      · exact htb.trans (by decide)
      · exact htb
      · exact False.elim (h1 hpb)
  · constructor
    · intro hle; exact ⟨v0011, hle, h3⟩
    · rintro ⟨b, htb, hpb⟩
      cases b
      · exact False.elim (ht (le_antisymm (htb.trans (by decide)) bot_le))
      · exact htb.trans (by decide)
      · exact htb
      · exact False.elim (h2 hpb)
      · exact False.elim (h1 hpb)
  · constructor
    · intro hle; exact ⟨v0001, hle, h4⟩
    · rintro ⟨b, htb, hpb⟩
      cases b
      · exact False.elim (ht (le_antisymm (htb.trans (by decide)) bot_le))
      · exact htb
      · exact False.elim (h3 hpb)
      · exact False.elim (h2 hpb)
      · exact False.elim (h1 hpb)
  · constructor
    · intro hle; exact False.elim (ht (le_antisymm hle bot_le))
    · rintro ⟨b, htb, hpb⟩
      cases b
      · exact False.elim (ht (le_antisymm htb bot_le))
      · exact False.elim (h4 hpb)
      · exact False.elim (h3 hpb)
      · exact False.elim (h2 hpb)
      · exact False.elim (h1 hpb)

theorem supPred_eq_v1111_iff (p : TruthVal → Bool) :
    supPred p = v1111 ↔ p v1111 = true := by
  have h := le_supPred_iff p (t := v1111) (by decide)
  constructor
  · intro heq
    obtain ⟨b, htb, hpb⟩ := h.mp (le_of_eq heq.symm)
    have : b = v1111 := le_antisymm (le_top) htb
    rwa [← this]
  · intro hp
    exact le_antisymm le_top (h.mpr ⟨v1111, le_rfl, hp⟩)

theorem le_supPred_iff_of_antitone (p : TruthVal → Bool)
    (hanti : ∀ b₁ b₂ : TruthVal, b₁ ≤ b₂ → p b₂ = true → p b₁ = true)
    {t : TruthVal} (ht : t ≠ v0000) :
    t ≤ supPred p ↔ p t = true := by
  rw [le_supPred_iff p ht]
  exact ⟨fun ⟨b, htb, hpb⟩ => hanti t b htb hpb, fun hpt => ⟨t, le_rfl, hpt⟩⟩

/-- Assemble a `TruthVal` from a 4-bit predicate `b : Fin 4 → Bool` by taking the supremum over
bit thresholds (`v0000` if all bits are false). When `b` is monotone (`IsValidBitVec b`),
`(ofBits b).bit k = b k` for every `k : Fin 4`. -/
@[expose] def ofBits (b : Fin 4 → Bool) : TruthVal :=
  if b 0 then v1111
  else if b 1 then v0111
  else if b 2 then v0011
  else if b 3 then v0001
  else v0000

theorem ofBits_eq_v1111_iff (b : Fin 4 → Bool) : ofBits b = v1111 ↔ b 0 = true := by
  unfold ofBits; split_ifs <;> simp_all

theorem ofBits_of_b0 (b : Fin 4 → Bool) (h0 : b 0 = true) : ofBits b = v1111 := by
  simp [ofBits, h0]

theorem ofBits_of_b1 (b : Fin 4 → Bool) (h0 : b 0 = false) (h1 : b 1 = true) :
    ofBits b = v0111 := by
  simp [ofBits, h0, h1]

theorem ofBits_of_b2 (b : Fin 4 → Bool) (h0 : b 0 = false) (h1 : b 1 = false) (h2 : b 2 = true) :
    ofBits b = v0011 := by
  simp [ofBits, h0, h1, h2]

theorem ofBits_of_b3 (b : Fin 4 → Bool) (h0 : b 0 = false) (h1 : b 1 = false)
    (h2 : b 2 = false) (h3 : b 3 = true) : ofBits b = v0001 := by
  simp [ofBits, h0, h1, h2, h3]

theorem ofBits_of_all_false (b : Fin 4 → Bool) (h0 : b 0 = false) (h1 : b 1 = false)
    (h2 : b 2 = false) (h3 : b 3 = false) : ofBits b = v0000 := by
  simp [ofBits, h0, h1, h2, h3]

theorem bit_ofBits_of_valid {b : Fin 4 → Bool} (hb : IsValidBitVec b) (k : Fin 4) :
    (ofBits b).bit k = b k := by
  have h01 := hb 0 1 (by decide)
  have h12 := hb 1 2 (by decide)
  have h23 := hb 2 3 (by decide)
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3
  all_goals first
    | exact absurd (h01 hb0) (by rw [hb1]; decide)
    | exact absurd (h12 hb1) (by rw [hb2]; decide)
    | exact absurd (h23 hb2) (by rw [hb3]; decide)
    | (fin_cases k
       · change (ofBits b).bit 0 = b 0
         simp only [ofBits, bit, ofBitIdx, hb0, hb1, hb2, hb3]; decide
       · change (ofBits b).bit 1 = b 1
         simp only [ofBits, bit, ofBitIdx, hb0, hb1, hb2, hb3]; decide
       · change (ofBits b).bit 2 = b 2
         simp only [ofBits, bit, ofBitIdx, hb0, hb1, hb2, hb3]; decide
       · change (ofBits b).bit 3 = b 3
         simp only [ofBits, bit, ofBitIdx, hb0, hb1, hb2, hb3]; decide)

/-- Robust intuitionistic negation in `𝔹₄` (Section 3). -/
@[expose] def rNeg (t : TruthVal) : TruthVal :=
  if t < v1111 then v1111 else v0000

@[simp] theorem rNeg_v1111 : rNeg v1111 = v0000 := rfl
@[simp] theorem rNeg_v0111 : rNeg v0111 = v1111 := rfl
@[simp] theorem rNeg_v0011 : rNeg v0011 = v1111 := rfl
@[simp] theorem rNeg_v0001 : rNeg v0001 = v1111 := rfl
@[simp] theorem rNeg_v0000 : rNeg v0000 = v1111 := rfl

/-- Robust conjunction in `𝔹₄`: `min`. -/
@[expose] def rAnd (t₁ t₂ : TruthVal) : TruthVal := min t₁ t₂

/-- Robust disjunction in `𝔹₄`: `max`. -/
@[expose] def rOr (t₁ t₂ : TruthVal) : TruthVal := max t₁ t₂

/-- Robust Heyting implication in `𝔹₄` (Section 3). -/
@[expose] def rImp (t₁ t₂ : TruthVal) : TruthVal :=
  if t₁ ≤ t₂ then v1111 else t₂

theorem rImp_eq_ite (t₁ t₂ : TruthVal) :
    rImp t₁ t₂ = if t₁ ≤ t₂ then v1111 else t₂ := rfl

theorem rImp_of_le {t₁ t₂ : TruthVal} (h : t₁ ≤ t₂) : rImp t₁ t₂ = v1111 := by simp [rImp, h]

theorem rImp_of_not_le {t₁ t₂ : TruthVal} (h : ¬ t₁ ≤ t₂) : rImp t₁ t₂ = t₂ := by simp [rImp, h]

theorem rNeg_eq_v1111_iff (t : TruthVal) : rNeg t = v1111 ↔ t ≠ v1111 := by
  cases t <;> decide

theorem le_rNeg_iff {t₁ t : TruthVal} (ht : t ≠ v0000) :
    t ≤ rNeg t₁ ↔ ¬ (v1111 ≤ t₁) := by
  revert ht
  cases t <;> cases t₁ <;> decide

theorem rAnd_eq_v1111_iff (t₁ t₂ : TruthVal) :
    rAnd t₁ t₂ = v1111 ↔ t₁ = v1111 ∧ t₂ = v1111 := by
  cases t₁ <;> cases t₂ <;> decide

theorem rOr_eq_v1111_iff (t₁ t₂ : TruthVal) :
    rOr t₁ t₂ = v1111 ↔ t₁ = v1111 ∨ t₂ = v1111 := by
  cases t₁ <;> cases t₂ <;> decide

theorem le_rAnd_iff (t₁ t₂ t : TruthVal) :
    t ≤ rAnd t₁ t₂ ↔ t ≤ t₁ ∧ t ≤ t₂ := le_min_iff

theorem le_rOr_iff (t₁ t₂ t : TruthVal) :
    t ≤ rOr t₁ t₂ ↔ t ≤ t₁ ∨ t ≤ t₂ := le_max_iff

theorem rImp_eq_v1111_iff (t₁ t₂ : TruthVal) :
    rImp t₁ t₂ = v1111 ↔ t₁ ≤ t₂ := by
  cases t₁ <;> cases t₂ <;> decide

theorem le_rImp_iff_of_ne_bot (t₁ t₂ : TruthVal) {t : TruthVal} (ht : t ≠ v0000) :
    t ≤ rImp t₁ t₂ ↔ (t₁ ≤ t₂ ∨ t ≤ t₂) := by
  revert ht
  cases t₁ <;> cases t₂ <;> cases t <;> decide

theorem le_iff_forall_ne_bot (t₁ t₂ : TruthVal) :
    t₁ ≤ t₂ ↔ ∀ u : TruthVal, u ≠ v0000 → u ≤ t₁ → u ≤ t₂ := by
  cases t₁ <;> cases t₂ <;> decide

theorem v0000_le (t : TruthVal) : v0000 ≤ t := by cases t <;> decide

theorem le_v1111 (t : TruthVal) : t ≤ v1111 := by cases t <;> decide

theorem v1111_le_iff (t : TruthVal) : v1111 ≤ t ↔ t = v1111 := by cases t <;> decide

theorem le_v0000_iff (t : TruthVal) : t ≤ v0000 ↔ t = v0000 := by cases t <;> decide

end TruthVal

/-! ### Probability Comparison Operators -/

/-- Comparison operators `∼ ∈ {<, ≤, =, ≥, >}` for probability thresholds (Section 3). -/
inductive CompOp : Type
  | lt
  | le
  | eq
  | ge
  | gt
  deriving DecidableEq, Repr

namespace CompOp

/-- Real-valued comparison predicate `p ∼ λ`. -/
@[expose] def eval : CompOp → ℝ → ℝ → Prop
  | lt, p, q => p < q
  | le, p, q => p ≤ q
  | eq, p, q => p = q
  | ge, p, q => p ≥ q
  | gt, p, q => p > q

@[simp] theorem eval_lt (p q : ℝ) : CompOp.lt.eval p q ↔ p < q := Iff.rfl
@[simp] theorem eval_le (p q : ℝ) : CompOp.le.eval p q ↔ p ≤ q := Iff.rfl
@[simp] theorem eval_eq (p q : ℝ) : CompOp.eq.eval p q ↔ p = q := Iff.rfl
@[simp] theorem eval_ge (p q : ℝ) : CompOp.ge.eval p q ↔ p ≥ q := Iff.rfl
@[simp] theorem eval_gt (p q : ℝ) : CompOp.gt.eval p q ↔ p > q := Iff.rfl

/-- Decidable rational comparison `p ∼ λ`. -/
@[expose] def evalRat : CompOp → ℚ → ℚ → Bool
  | lt, p, q => decide (p < q)
  | le, p, q => decide (p ≤ q)
  | eq, p, q => decide (p = q)
  | ge, p, q => decide (q ≤ p)
  | gt, p, q => decide (q < p)

@[simp] theorem evalRat_lt (p q : ℚ) : CompOp.lt.evalRat p q = decide (p < q) := rfl
@[simp] theorem evalRat_le (p q : ℚ) : CompOp.le.evalRat p q = decide (p ≤ q) := rfl
@[simp] theorem evalRat_eq (p q : ℚ) : CompOp.eq.evalRat p q = decide (p = q) := rfl
@[simp] theorem evalRat_ge (p q : ℚ) : CompOp.ge.evalRat p q = decide (q ≤ p) := rfl
@[simp] theorem evalRat_gt (p q : ℚ) : CompOp.gt.evalRat p q = decide (q < p) := rfl

theorem evalRat_eq_true_iff (op : CompOp) (p q : ℚ) :
    op.evalRat p q = true ↔ op.eval (p : ℝ) (q : ℝ) := by
  cases op <;> simp [evalRat, eval, ge_iff_le, gt_iff_lt]

/-- Upward-closed comparators (`≥` and `>`), for which monotone probabilities yield valid `𝔹₄`
bit vectors in Section 3's bit-by-bit definition. -/
@[expose] def IsUpward : CompOp → Prop
  | ge => True
  | gt => True
  | _ => False

theorem eval_mono_of_isUpward {op : CompOp} (hop : op.IsUpward) {p₁ p₂ q : ℝ}
    (hp : p₁ ≤ p₂) (h : op.eval p₁ q) : op.eval p₂ q := by
  cases op
  · exact False.elim hop
  · exact False.elim hop
  · exact False.elim hop
  · exact le_trans h hp
  · exact lt_of_lt_of_le h hp

end CompOp

/-! ### PCTL(◇,□) and rPCTL Syntax and Semantics (Section 3) -/

/-- Shared syntax of `PCTL(◇,□)` and `rPCTL` formulas over atomic propositions `AP` (Section 3). -/
inductive PCTLFormula (AP : Type*) : Type _
  | atom (p : AP)
  | neg (φ : PCTLFormula AP)
  | and (φ₁ φ₂ : PCTLFormula AP)
  | or (φ₁ φ₂ : PCTLFormula AP)
  | imp (φ₁ φ₂ : PCTLFormula AP)
  | probNext (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP)
  | probEventually (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP)
  | probAlways (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP)
  deriving DecidableEq, Repr

/-- `rPCTL` shares the exact same syntax as `PCTL(◇,□)` (Section 3). -/
abbrev RPCTLFormula (AP : Type*) := PCTLFormula AP

namespace PCTLFormula

variable {S AP : Type*} [Fintype S] [DecidableEq S]

/-- Whether a `PCTL(◇,□)` / `rPCTL` formula contains no implication connectives. -/
@[expose] def ImplicationFree : PCTLFormula AP → Prop
  | atom _ => True
  | neg φ => φ.ImplicationFree
  | and φ₁ φ₂ => φ₁.ImplicationFree ∧ φ₂.ImplicationFree
  | or φ₁ φ₂ => φ₁.ImplicationFree ∧ φ₂.ImplicationFree
  | imp _ _ => False
  | probNext _ _ φ => φ.ImplicationFree
  | probEventually _ _ φ => φ.ImplicationFree
  | probAlways _ _ φ => φ.ImplicationFree

/-- Whether all thresholds lie in `[0, 1]` and (for `AP = ℕ`) all atoms are `< numAP`. -/
@[expose] def ValidThresholds : PCTLFormula AP → Prop
  | atom _ => True
  | neg φ => φ.ValidThresholds
  | and φ₁ φ₂ => φ₁.ValidThresholds ∧ φ₂.ValidThresholds
  | or φ₁ φ₂ => φ₁.ValidThresholds ∧ φ₂.ValidThresholds
  | imp φ₁ φ₂ => φ₁.ValidThresholds ∧ φ₂.ValidThresholds
  | probNext _ lam φ => 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds
  | probEventually _ lam φ => 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds
  | probAlways _ lam φ => 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds

@[simp] theorem validThresholds_atom (p : AP) : (atom p).ValidThresholds ↔ True := Iff.rfl
@[simp] theorem validThresholds_neg (φ : PCTLFormula AP) :
    (neg φ).ValidThresholds ↔ φ.ValidThresholds := Iff.rfl
theorem validThresholds_and (φ₁ φ₂ : PCTLFormula AP) :
    (and φ₁ φ₂).ValidThresholds ↔ φ₁.ValidThresholds ∧ φ₂.ValidThresholds := Iff.rfl
theorem validThresholds_or (φ₁ φ₂ : PCTLFormula AP) :
    (or φ₁ φ₂).ValidThresholds ↔ φ₁.ValidThresholds ∧ φ₂.ValidThresholds := Iff.rfl
theorem validThresholds_imp (φ₁ φ₂ : PCTLFormula AP) :
    (imp φ₁ φ₂).ValidThresholds ↔ φ₁.ValidThresholds ∧ φ₂.ValidThresholds := Iff.rfl
theorem validThresholds_probNext (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    (probNext op lam φ).ValidThresholds ↔ 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds := Iff.rfl
theorem validThresholds_probEventually (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    (probEventually op lam φ).ValidThresholds ↔ 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds := Iff.rfl
theorem validThresholds_probAlways (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    (probAlways op lam φ).ValidThresholds ↔ 0 ≤ lam ∧ lam ≤ 1 ∧ φ.ValidThresholds := Iff.rfl

/-- Whether every probabilistic operator uses an upward comparator (`≥` or `>`). -/
@[expose] def UpwardOnly : PCTLFormula AP → Prop
  | atom _ => True
  | neg φ => φ.UpwardOnly
  | and φ₁ φ₂ => φ₁.UpwardOnly ∧ φ₂.UpwardOnly
  | or φ₁ φ₂ => φ₁.UpwardOnly ∧ φ₂.UpwardOnly
  | imp φ₁ φ₂ => φ₁.UpwardOnly ∧ φ₂.UpwardOnly
  | probNext op _ φ => op.IsUpward ∧ φ.UpwardOnly
  | probEventually op _ φ => op.IsUpward ∧ φ.UpwardOnly
  | probAlways op _ φ => op.IsUpward ∧ φ.UpwardOnly

/-- Classical satisfaction relation `M, s ⊨ φ` for `PCTL(◇,□)` (Section 3). -/
@[expose] noncomputable def Sat [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : S → PCTLFormula AP → Prop
  | s, atom p => p ∈ M.label s
  | s, neg φ => ¬ Sat M s φ
  | s, and φ₁ φ₂ => Sat M s φ₁ ∧ Sat M s φ₂
  | s, or φ₁ φ₂ => Sat M s φ₁ ∨ Sat M s φ₂
  | s, imp φ₁ φ₂ => Sat M s φ₁ → Sat M s φ₂
  | s, probNext op lam φ =>
      op.eval (M.prob s {π | Sat M (π 1) φ}) (lam : ℝ)
  | s, probEventually op lam φ =>
      op.eval (M.prob s (DTMC.ReachEvent {s' | Sat M s' φ})) (lam : ℝ)
  | s, probAlways op lam φ =>
      op.eval (M.prob s (DTMC.SafeEvent {s' | Sat M s' φ})) (lam : ℝ)

@[simp] theorem sat_atom [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (p : AP) : Sat M s (atom p) ↔ p ∈ M.label s := Iff.rfl
@[simp] theorem sat_neg [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : PCTLFormula AP) : Sat M s (neg φ) ↔ ¬ Sat M s φ := Iff.rfl
theorem sat_and [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : PCTLFormula AP) :
    Sat M s (and φ₁ φ₂) ↔ Sat M s φ₁ ∧ Sat M s φ₂ := Iff.rfl
theorem sat_or [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : PCTLFormula AP) :
    Sat M s (or φ₁ φ₂) ↔ Sat M s φ₁ ∨ Sat M s φ₂ := Iff.rfl
theorem sat_imp [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : PCTLFormula AP) :
    Sat M s (imp φ₁ φ₂) ↔ (Sat M s φ₁ → Sat M s φ₂) := Iff.rfl
theorem sat_probNext [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    Sat M s (probNext op lam φ) ↔ op.eval (M.prob s {π | Sat M (π 1) φ}) (lam : ℝ) := Iff.rfl
theorem sat_probEventually [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    Sat M s (probEventually op lam φ) ↔
      op.eval (M.prob s (DTMC.ReachEvent {s' | Sat M s' φ})) (lam : ℝ) := Iff.rfl
theorem sat_probAlways [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : PCTLFormula AP) :
    Sat M s (probAlways op lam φ) ↔
      op.eval (M.prob s (DTMC.SafeEvent {s' | Sat M s' φ})) (lam : ℝ) := Iff.rfl

/-- Robust `rPCTL` evaluation `V_M(s, φ) ∈ 𝔹₄` using the lattice-supremum semantics
consistent with Section 4 (`rPCTL*`) for all five comparators `{<, ≤, =, ≥, >}` and
coinciding identically with Section 3's bit-by-bit semantics on `{≥, >}`. -/
@[expose] noncomputable def rEval [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : S → RPCTLFormula AP → TruthVal
  | s, atom p => by
      classical
      exact if p ∈ M.label s then TruthVal.v1111 else TruthVal.v0000
  | s, neg φ => TruthVal.rNeg (rEval M s φ)
  | s, and φ₁ φ₂ => TruthVal.rAnd (rEval M s φ₁) (rEval M s φ₂)
  | s, or φ₁ φ₂ => TruthVal.rOr (rEval M s φ₁) (rEval M s φ₂)
  | s, imp φ₁ φ₂ => TruthVal.rImp (rEval M s φ₁) (rEval M s φ₂)
  | s, probNext op lam φ => by
      classical
      exact TruthVal.ofBits fun k =>
        decide (op.eval (M.prob s {π | (rEval M (π 1) φ).bit k = true}) (lam : ℝ))
  | s, probEventually op lam φ => by
      classical
      exact TruthVal.ofBits fun k =>
        decide (op.eval (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit k = true})) (lam : ℝ))
  | s, probAlways op lam φ => by
      classical
      exact TruthVal.ofBits fun k =>
        match k with
        | ⟨0, _⟩ => decide (op.eval
            (M.prob s (DTMC.SafeEvent {s' | (rEval M s' φ).bit 0 = true})) (lam : ℝ))
        | ⟨1, _⟩ => decide (op.eval
            (M.prob s (DTMC.CoBuchiEvent {s' | (rEval M s' φ).bit 1 = true})) (lam : ℝ))
        | ⟨2, _⟩ => decide (op.eval
            (M.prob s (DTMC.BuchiEvent {s' | (rEval M s' φ).bit 2 = true})) (lam : ℝ))
        | ⟨3, _⟩ => decide (op.eval
            (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit 3 = true})) (lam : ℝ))

theorem rEval_atom [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (p : AP) :
    rEval M s (atom p) = by
      classical exact if p ∈ M.label s then TruthVal.v1111 else TruthVal.v0000 := rfl

theorem rEval_atom_of_mem [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (p : AP) (hp : p ∈ M.label s) :
    rEval M s (atom p) = TruthVal.v1111 := by
  classical simp [rEval, hp]

theorem rEval_atom_of_not_mem [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (p : AP) (hp : p ∉ M.label s) :
    rEval M s (atom p) = TruthVal.v0000 := by
  classical simp [rEval, hp]

@[simp] theorem rEval_neg [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : RPCTLFormula AP) :
    rEval M s (neg φ) = TruthVal.rNeg (rEval M s φ) := rfl

@[simp] theorem rEval_and [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : RPCTLFormula AP) :
    rEval M s (and φ₁ φ₂) = TruthVal.rAnd (rEval M s φ₁) (rEval M s φ₂) := rfl

@[simp] theorem rEval_or [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : RPCTLFormula AP) :
    rEval M s (or φ₁ φ₂) = TruthVal.rOr (rEval M s φ₁) (rEval M s φ₂) := rfl

@[simp] theorem rEval_imp [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ₁ φ₂ : RPCTLFormula AP) :
    rEval M s (imp φ₁ φ₂) = TruthVal.rImp (rEval M s φ₁) (rEval M s φ₂) := rfl

theorem rEval_probNext [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : RPCTLFormula AP) :
    rEval M s (probNext op lam φ) = by
      classical
      exact TruthVal.ofBits fun k =>
        decide (op.eval (M.prob s {π | (rEval M (π 1) φ).bit k = true}) (lam : ℝ)) := rfl

theorem rEval_probEventually [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : RPCTLFormula AP) :
    rEval M s (probEventually op lam φ) = by
      classical
      exact TruthVal.ofBits fun k =>
        decide (op.eval (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit k = true}))
          (lam : ℝ)) := rfl

theorem rEval_probAlways [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : RPCTLFormula AP) :
    rEval M s (probAlways op lam φ) = by
      classical
      exact TruthVal.ofBits fun k =>
        match k with
        | ⟨0, _⟩ => decide (op.eval
            (M.prob s (DTMC.SafeEvent {s' | (rEval M s' φ).bit 0 = true})) (lam : ℝ))
        | ⟨1, _⟩ => decide (op.eval
            (M.prob s (DTMC.CoBuchiEvent {s' | (rEval M s' φ).bit 1 = true})) (lam : ℝ))
        | ⟨2, _⟩ => decide (op.eval
            (M.prob s (DTMC.BuchiEvent {s' | (rEval M s' φ).bit 2 = true})) (lam : ℝ))
        | ⟨3, _⟩ => decide (op.eval
            (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit 3 = true})) (lam : ℝ)) := rfl

/-- Literal bit-vector semantics for top-level `rPCTL` probabilistic operators from
Section 3 (`main.tex:361-376`), returning a 4-bit vector `Fin 4 → Bool` that need not lie
in `𝔹₄` when `op ∈ {<, ≤, =}`. -/
@[expose] noncomputable def literalProbBits [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : RPCTLFormula AP → Fin 4 → Bool
  | probNext op lam φ, k => by
      classical
      exact decide (op.eval (M.prob s {π | (rEval M (π 1) φ).bit k = true}) (lam : ℝ))
  | probEventually op lam φ, k => by
      classical
      exact decide (op.eval
        (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit k = true})) (lam : ℝ))
  | probAlways op lam φ, k => by
      classical
      exact match k with
        | ⟨0, _⟩ => decide (op.eval
            (M.prob s (DTMC.SafeEvent {s' | (rEval M s' φ).bit 0 = true})) (lam : ℝ))
        | ⟨1, _⟩ => decide (op.eval
            (M.prob s (DTMC.CoBuchiEvent {s' | (rEval M s' φ).bit 1 = true})) (lam : ℝ))
        | ⟨2, _⟩ => decide (op.eval
            (M.prob s (DTMC.BuchiEvent {s' | (rEval M s' φ).bit 2 = true})) (lam : ℝ))
        | ⟨3, _⟩ => decide (op.eval
            (M.prob s (DTMC.ReachEvent {s' | (rEval M s' φ).bit 3 = true})) (lam : ℝ))
  | φ, k => (rEval M s φ).bit k

theorem literalProbBits_probAlways_zero [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : RPCTLFormula AP) :
    literalProbBits M s (probAlways op lam φ) 0 = true ↔
      op.eval (M.prob s (DTMC.SafeEvent {s' | (rEval M s' φ).bit 0 = true})) (lam : ℝ) := by
  classical simp [literalProbBits]

theorem literalProbBits_probAlways_one [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (op : CompOp) (lam : ℚ) (φ : RPCTLFormula AP) :
    literalProbBits M s (probAlways op lam φ) 1 = true ↔
      op.eval (M.prob s (DTMC.CoBuchiEvent {s' | (rEval M s' φ).bit 1 = true})) (lam : ℝ) := by
  classical simp [literalProbBits]

/-- On upward comparators (`≥, >`), Section 3's bit-vector definition is always monotone
(lies in `𝔹₄`) and coincides bit-for-bit with `rEval`. -/
theorem literalProbBits_isValid_of_isUpward [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : RPCTLFormula AP) (hup : φ.UpwardOnly) :
    TruthVal.IsValidBitVec (literalProbBits M s φ) ∧
      ∀ k : Fin 4, (rEval M s φ).bit k = literalProbBits M s φ k := by
  have hbit : ∀ (b : Fin 4 → Bool), TruthVal.IsValidBitVec b →
      TruthVal.IsValidBitVec b ∧ ∀ k, (TruthVal.ofBits b).bit k = b k :=
    fun b hb => ⟨hb, TruthVal.bit_ofBits_of_valid hb⟩
  cases φ with
  | atom _ | neg _ | and _ _ | or _ _ | imp _ _ =>
    exact ⟨TruthVal.bit_isValidBitVec _, fun _ => rfl⟩
  | probNext op lam ψ =>
    classical
    refine hbit _ fun k₁ k₂ hk h1 => ?_
    simp only [literalProbBits, decide_eq_true_eq] at h1 ⊢
    refine CompOp.eval_mono_of_isUpward hup.1 ?_ h1
    exact M.prob_mono s fun π hπ => TruthVal.bit_mono _ hk hπ
  | probEventually op lam ψ =>
    classical
    refine hbit _ fun k₁ k₂ hk h1 => ?_
    simp only [literalProbBits, decide_eq_true_eq] at h1 ⊢
    refine CompOp.eval_mono_of_isUpward hup.1 ?_ h1
    exact M.prob_mono s fun π ⟨n, hn⟩ => ⟨n, TruthVal.bit_mono _ hk hn⟩
  | probAlways op lam ψ =>
    classical
    refine hbit _ fun k₁ k₂ hk h1 => ?_
    have hmono : ∀ (i j : Fin 4), i ≤ j →
        {s' : S | (rEval M s' ψ).bit i = true} ⊆ {s' : S | (rEval M s' ψ).bit j = true} :=
      fun _ _ hij _ h => TruthVal.bit_mono _ hij h
    have hsub_ev : ∀ (i j : Fin 4), i ≤ j →
        (match i with
          | ⟨0, _⟩ => DTMC.SafeEvent {s' | (rEval M s' ψ).bit 0 = true}
          | ⟨1, _⟩ => DTMC.CoBuchiEvent {s' | (rEval M s' ψ).bit 1 = true}
          | ⟨2, _⟩ => DTMC.BuchiEvent {s' | (rEval M s' ψ).bit 2 = true}
          | ⟨3, _⟩ => DTMC.ReachEvent {s' | (rEval M s' ψ).bit 3 = true}) ⊆
        (match j with
          | ⟨0, _⟩ => DTMC.SafeEvent {s' | (rEval M s' ψ).bit 0 = true}
          | ⟨1, _⟩ => DTMC.CoBuchiEvent {s' | (rEval M s' ψ).bit 1 = true}
          | ⟨2, _⟩ => DTMC.BuchiEvent {s' | (rEval M s' ψ).bit 2 = true}
          | ⟨3, _⟩ => DTMC.ReachEvent {s' | (rEval M s' ψ).bit 3 = true}) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact Set.Subset.rfl
      · exact fun π hπ =>
          DTMC.safeEvent_subset_coBuchiEvent _ (fun n => hmono 0 1 (by decide) (hπ n))
      · exact fun π hπ =>
          DTMC.coBuchiEvent_subset_buchiEvent _ (DTMC.safeEvent_subset_coBuchiEvent _
            (fun n => hmono 0 2 (by decide) (hπ n)))
      · exact fun π hπ =>
          DTMC.buchiEvent_subset_reachEvent _ (DTMC.coBuchiEvent_subset_buchiEvent _
            (DTMC.safeEvent_subset_coBuchiEvent _ (fun n => hmono 0 3 (by decide) (hπ n))))
      · exact absurd hij (by decide)
      · exact Set.Subset.rfl
      · exact fun π ⟨m, hm⟩ => DTMC.coBuchiEvent_subset_buchiEvent _
          ⟨m, fun n hn => hmono 1 2 (by decide) (hm n hn)⟩
      · exact fun π ⟨m, hm⟩ => DTMC.buchiEvent_subset_reachEvent _
          (DTMC.coBuchiEvent_subset_buchiEvent _ ⟨m, fun n hn => hmono 1 3 (by decide) (hm n hn)⟩)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact Set.Subset.rfl
      · exact fun π hπ => DTMC.buchiEvent_subset_reachEvent _
          (fun m => let ⟨n, hn, h⟩ := hπ m; ⟨n, hn, hmono 2 3 (by decide) h⟩)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact Set.Subset.rfl
    have heval : ∀ k : Fin 4, literalProbBits M s (probAlways op lam ψ) k = true ↔
        op.eval (M.prob s (match k with
          | ⟨0, _⟩ => DTMC.SafeEvent {s' | (rEval M s' ψ).bit 0 = true}
          | ⟨1, _⟩ => DTMC.CoBuchiEvent {s' | (rEval M s' ψ).bit 1 = true}
          | ⟨2, _⟩ => DTMC.BuchiEvent {s' | (rEval M s' ψ).bit 2 = true}
          | ⟨3, _⟩ => DTMC.ReachEvent {s' | (rEval M s' ψ).bit 3 = true})) (lam : ℝ) := by
      intro k; fin_cases k <;> simp [literalProbBits]
    rw [heval] at h1 ⊢
    exact CompOp.eval_mono_of_isUpward hup.1 (M.prob_mono s (hsub_ev k₁ k₂ hk)) h1

/-- Eliminate classical implications `φ₁ → φ₂` via `¬φ₁ ∨ φ₂`. -/
@[expose] def elimImp : PCTLFormula AP → PCTLFormula AP
  | atom p => atom p
  | neg φ => neg φ.elimImp
  | and φ₁ φ₂ => and φ₁.elimImp φ₂.elimImp
  | or φ₁ φ₂ => or φ₁.elimImp φ₂.elimImp
  | imp φ₁ φ₂ => or (neg φ₁.elimImp) φ₂.elimImp
  | probNext op lam φ => probNext op lam φ.elimImp
  | probEventually op lam φ => probEventually op lam φ.elimImp
  | probAlways op lam φ => probAlways op lam φ.elimImp

theorem elimImp_implicationFree (φ : PCTLFormula AP) : φ.elimImp.ImplicationFree := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | probNext _ _ _ ih => exact ih
  | probEventually _ _ _ ih => exact ih
  | probAlways _ _ _ ih => exact ih

theorem sat_elimImp [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : PCTLFormula AP) :
    φ.elimImp.Sat M s ↔ φ.Sat M s := by
  induction φ generalizing s with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih s)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | imp _ _ ih₁ ih₂ =>
    simp only [elimImp, Sat, ih₁ s, ih₂ s, imp_iff_not_or]
  | probNext op lam ψ ih =>
    have hset : {π : ℕ → S | ψ.elimImp.Sat M (π 1)} = {π | ψ.Sat M (π 1)} := by
      ext π; exact ih (π 1)
    simp only [elimImp, Sat, hset]
  | probEventually op lam ψ ih =>
    have hset : {s' : S | ψ.elimImp.Sat M s'} = {s' | ψ.Sat M s'} := by
      ext s'; exact ih s'
    simp only [elimImp, Sat, hset]
  | probAlways op lam ψ ih =>
    have hset : {s' : S | ψ.elimImp.Sat M s'} = {s' | ψ.Sat M s'} := by
      ext s'; exact ih s'
    simp only [elimImp, Sat, hset]

end PCTLFormula

/-! ### PCTL*(◇,□) and rPCTL* Syntax and Semantics (Section 4) -/

mutual
  /-- Shared state-formula syntax of `PCTL*(◇,□)` and `rPCTL*` (Section 4). -/
  inductive PCTLStarState.{u} (AP : Type u) : Type u
    | atom (p : AP)
    | neg (φ : PCTLStarState AP)
    | and (φ₁ φ₂ : PCTLStarState AP)
    | or (φ₁ φ₂ : PCTLStarState AP)
    | imp (φ₁ φ₂ : PCTLStarState AP)
    | prob (op : CompOp) (lam : ℚ) (Φ : PCTLStarPath AP)
    deriving DecidableEq, Repr

  /-- Shared path-formula syntax of `PCTL*(◇,□)` and `rPCTL*` (Section 4). -/
  inductive PCTLStarPath.{u} (AP : Type u) : Type u
    | state (φ : PCTLStarState AP)
    | neg (Φ : PCTLStarPath AP)
    | and (Φ₁ Φ₂ : PCTLStarPath AP)
    | or (Φ₁ Φ₂ : PCTLStarPath AP)
    | imp (Φ₁ Φ₂ : PCTLStarPath AP)
    | next (Φ : PCTLStarPath AP)
    | eventually (Φ : PCTLStarPath AP)
    | always (Φ : PCTLStarPath AP)
    deriving DecidableEq, Repr
end

/-- `rPCTL*` state formulas share the syntax of `PCTL*(◇,□)` state formulas (Section 4). -/
abbrev RPCTLStarState (AP : Type*) := PCTLStarState AP

/-- `rPCTL*` path formulas share the syntax of `PCTL*(◇,□)` path formulas (Section 4). -/
abbrev RPCTLStarPath (AP : Type*) := PCTLStarPath AP

/-- Embed an `rPCTL` / `PCTL(◇,□)` formula into `rPCTL*` / `PCTL*(◇,□)`. -/
@[expose] def PCTLFormula.toStar {AP : Type*} : PCTLFormula AP → PCTLStarState AP
  | .atom p => .atom p
  | .neg φ => .neg φ.toStar
  | .and φ₁ φ₂ => .and φ₁.toStar φ₂.toStar
  | .or φ₁ φ₂ => .or φ₁.toStar φ₂.toStar
  | .imp φ₁ φ₂ => .imp φ₁.toStar φ₂.toStar
  | .probNext op lam φ => .prob op lam (.next (.state φ.toStar))
  | .probEventually op lam φ => .prob op lam (.eventually (.state φ.toStar))
  | .probAlways op lam φ => .prob op lam (.always (.state φ.toStar))

@[simp] theorem PCTLFormula.toStar_atom {AP : Type*} (p : AP) :
    (PCTLFormula.atom p).toStar = .atom p := rfl
@[simp] theorem PCTLFormula.toStar_neg {AP : Type*} (φ : PCTLFormula AP) :
    (PCTLFormula.neg φ).toStar = .neg φ.toStar := rfl
@[simp] theorem PCTLFormula.toStar_and {AP : Type*} (φ₁ φ₂ : PCTLFormula AP) :
    (PCTLFormula.and φ₁ φ₂).toStar = .and φ₁.toStar φ₂.toStar := rfl
@[simp] theorem PCTLFormula.toStar_or {AP : Type*} (φ₁ φ₂ : PCTLFormula AP) :
    (PCTLFormula.or φ₁ φ₂).toStar = .or φ₁.toStar φ₂.toStar := rfl
@[simp] theorem PCTLFormula.toStar_imp {AP : Type*} (φ₁ φ₂ : PCTLFormula AP) :
    (PCTLFormula.imp φ₁ φ₂).toStar = .imp φ₁.toStar φ₂.toStar := rfl
@[simp] theorem PCTLFormula.toStar_probNext {AP : Type*} (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula AP) :
    (PCTLFormula.probNext op lam φ).toStar = .prob op lam (.next (.state φ.toStar)) := rfl
@[simp] theorem PCTLFormula.toStar_probEventually {AP : Type*} (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula AP) :
    (PCTLFormula.probEventually op lam φ).toStar =
      .prob op lam (.eventually (.state φ.toStar)) := rfl
@[simp] theorem PCTLFormula.toStar_probAlways {AP : Type*} (op : CompOp) (lam : ℚ)
    (φ : PCTLFormula AP) :
    (PCTLFormula.probAlways op lam φ).toStar = .prob op lam (.always (.state φ.toStar)) := rfl

section PCTLStarSemantics

variable {S AP : Type*} [Fintype S] [DecidableEq S]

mutual
  /-- Classical satisfaction `M, s ⊨ φ` for `PCTL*(◇,□)` state formulas (Section 4). -/
  @[expose] noncomputable def PCTLStarState.Sat [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : S → PCTLStarState AP → Prop
    | s, .atom p => p ∈ M.label s
    | s, .neg φ => ¬ φ.Sat M s
    | s, .and φ₁ φ₂ => φ₁.Sat M s ∧ φ₂.Sat M s
    | s, .or φ₁ φ₂ => φ₁.Sat M s ∨ φ₂.Sat M s
    | s, .imp φ₁ φ₂ => φ₁.Sat M s → φ₂.Sat M s
    | s, .prob op lam Φ => op.eval (M.prob s {π | Φ.Sat M π}) (lam : ℝ)

  /-- Classical satisfaction `M, π ⊨ Φ` for `PCTL*(◇,□)` path formulas (Section 4). -/
  @[expose] noncomputable def PCTLStarPath.Sat [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : (ℕ → S) → PCTLStarPath AP → Prop
    | π, .state φ => φ.Sat M (π 0)
    | π, .neg Φ => ¬ Φ.Sat M π
    | π, .and Φ₁ Φ₂ => Φ₁.Sat M π ∧ Φ₂.Sat M π
    | π, .or Φ₁ Φ₂ => Φ₁.Sat M π ∨ Φ₂.Sat M π
    | π, .imp Φ₁ Φ₂ => Φ₁.Sat M π → Φ₂.Sat M π
    | π, .next Φ => Φ.Sat M (DTMC.shiftPath π)
    | π, .eventually Φ => ∃ n : ℕ, Φ.Sat M (DTMC.suffixPath π n)
    | π, .always Φ => ∀ n : ℕ, Φ.Sat M (DTMC.suffixPath π n)
end

mutual
  /-- Robust evaluation `V_M(s, φ) ∈ 𝔹₄` for `rPCTL*` state formulas (Section 4, with
  `sup ∅ = v0000` in the bounded lattice `𝔹₄`). -/
  @[expose] noncomputable def PCTLStarState.rEval [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : S → RPCTLStarState AP → TruthVal
    | s, .atom p => by
        classical
        exact if p ∈ M.label s then TruthVal.v1111 else TruthVal.v0000
    | s, .neg φ => TruthVal.rNeg (φ.rEval M s)
    | s, .and φ₁ φ₂ => TruthVal.rAnd (φ₁.rEval M s) (φ₂.rEval M s)
    | s, .or φ₁ φ₂ => TruthVal.rOr (φ₁.rEval M s) (φ₂.rEval M s)
    | s, .imp φ₁ φ₂ => TruthVal.rImp (φ₁.rEval M s) (φ₂.rEval M s)
    | s, .prob op lam Φ => by
        classical
        exact TruthVal.supPred fun b =>
          decide (op.eval (M.prob s {π | b ≤ Φ.rEval M π}) (lam : ℝ))

  /-- Robust evaluation `V_M(π, Φ) ∈ 𝔹₄` for `rPCTL*` path formulas (Section 4). -/
  @[expose] noncomputable def PCTLStarPath.rEval [MeasurableSpace S] [DiscreteMeasurableSpace S]
      (M : DTMC S AP) : (ℕ → S) → RPCTLStarPath AP → TruthVal
    | π, .state φ => φ.rEval M (π 0)
    | π, .neg Φ => TruthVal.rNeg (Φ.rEval M π)
    | π, .and Φ₁ Φ₂ => TruthVal.rAnd (Φ₁.rEval M π) (Φ₂.rEval M π)
    | π, .or Φ₁ Φ₂ => TruthVal.rOr (Φ₁.rEval M π) (Φ₂.rEval M π)
    | π, .imp Φ₁ Φ₂ => TruthVal.rImp (Φ₁.rEval M π) (Φ₂.rEval M π)
    | π, .next Φ => Φ.rEval M (DTMC.shiftPath π)
    | π, .eventually Φ => by
        classical
        exact TruthVal.ofBits fun k =>
          decide (∃ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit k = true)
    | π, .always Φ => by
        classical
        exact TruthVal.ofBits fun k =>
          match k with
          | ⟨0, _⟩ => decide (∀ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit 0 = true)
          | ⟨1, _⟩ => decide (∃ m : ℕ, ∀ n ≥ m, (Φ.rEval M (DTMC.suffixPath π n)).bit 1 = true)
          | ⟨2, _⟩ => decide (∀ m : ℕ, ∃ n ≥ m, (Φ.rEval M (DTMC.suffixPath π n)).bit 2 = true)
          | ⟨3, _⟩ => decide (∃ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit 3 = true)
end

/-- Bit monotonicity for `PCTLStarPath.rEval (.eventually Φ)` and `(.always Φ)`:
the underlying 4-bit vectors always lie in `𝔹₄`. -/
theorem PCTLStarPath.le_rEval_eventually_iff [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (π : ℕ → S) (Φ : RPCTLStarPath AP) {t : TruthVal} (ht : t ≠ TruthVal.v0000) :
    t ≤ (PCTLStarPath.eventually Φ).rEval M π ↔
      ∃ n : ℕ, t ≤ Φ.rEval M (DTMC.suffixPath π n) := by
  classical
  have hvalid : TruthVal.IsValidBitVec (fun k =>
      decide (∃ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit k = true)) := by
    intro k₁ k₂ hk h1
    simp only [decide_eq_true_eq] at h1 ⊢
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, TruthVal.bit_mono _ hk hn⟩
  cases t
  · exact False.elim (ht rfl)
  · have hb := TruthVal.bit_ofBits_of_valid hvalid 3
    change TruthVal.ofBitIdx 3 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval, hb]
    simp [TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · have hb := TruthVal.bit_ofBits_of_valid hvalid 2
    change TruthVal.ofBitIdx 2 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval, hb]
    simp [TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · have hb := TruthVal.bit_ofBits_of_valid hvalid 1
    change TruthVal.ofBitIdx 1 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval, hb]
    simp [TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · have hb := TruthVal.bit_ofBits_of_valid hvalid 0
    change TruthVal.ofBitIdx 0 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval, hb]
    simp [TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]

theorem PCTLStarPath.le_rEval_always_iff [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (π : ℕ → S) (Φ : RPCTLStarPath AP) :
    (TruthVal.v1111 ≤ (PCTLStarPath.always Φ).rEval M π ↔
        ∀ n : ℕ, TruthVal.v1111 ≤ Φ.rEval M (DTMC.suffixPath π n)) ∧
    (TruthVal.v0111 ≤ (PCTLStarPath.always Φ).rEval M π ↔
        ∃ m : ℕ, ∀ n ≥ m, TruthVal.v0111 ≤ Φ.rEval M (DTMC.suffixPath π n)) ∧
    (TruthVal.v0011 ≤ (PCTLStarPath.always Φ).rEval M π ↔
        ∀ m : ℕ, ∃ n ≥ m, TruthVal.v0011 ≤ Φ.rEval M (DTMC.suffixPath π n)) ∧
    (TruthVal.v0001 ≤ (PCTLStarPath.always Φ).rEval M π ↔
        ∃ n : ℕ, TruthVal.v0001 ≤ Φ.rEval M (DTMC.suffixPath π n)) := by
  classical
  let bits : Fin 4 → Bool := fun k =>
    match k with
    | ⟨0, _⟩ => decide (∀ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit 0 = true)
    | ⟨1, _⟩ => decide (∃ m : ℕ, ∀ n ≥ m, (Φ.rEval M (DTMC.suffixPath π n)).bit 1 = true)
    | ⟨2, _⟩ => decide (∀ m : ℕ, ∃ n ≥ m, (Φ.rEval M (DTMC.suffixPath π n)).bit 2 = true)
    | ⟨3, _⟩ => decide (∃ n : ℕ, (Φ.rEval M (DTMC.suffixPath π n)).bit 3 = true)
  have hvalid : TruthVal.IsValidBitVec bits := by
    intro k₁ k₂ hk h1
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [bits, decide_eq_true_eq] at h1 ⊢
    all_goals first
      | exact absurd hk (by decide)
      | exact h1
      | exact ⟨0, fun n _ => TruthVal.bit_mono _ (by decide) (h1 n)⟩
      | exact fun m => ⟨m, le_rfl, TruthVal.bit_mono _ (by decide) (h1 m)⟩
      | exact ⟨0, TruthVal.bit_mono _ (by decide) (h1 0)⟩
      | (obtain ⟨m, hm⟩ := h1
         exact fun k => ⟨max m k, le_max_right m k,
           TruthVal.bit_mono _ (by decide) (hm _ (le_max_left m k))⟩)
      | (obtain ⟨m, hm⟩ := h1
         exact ⟨m, TruthVal.bit_mono _ (by decide) (hm m le_rfl)⟩)
      | (obtain ⟨n, _, hn⟩ := h1 0
         exact ⟨n, TruthVal.bit_mono _ (by decide) hn⟩)
  have hb0 := TruthVal.bit_ofBits_of_valid hvalid 0
  have hb1 := TruthVal.bit_ofBits_of_valid hvalid 1
  have hb2 := TruthVal.bit_ofBits_of_valid hvalid 2
  have hb3 := TruthVal.bit_ofBits_of_valid hvalid 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change TruthVal.ofBitIdx 0 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval]
    rw [show TruthVal.ofBits _ = TruthVal.ofBits bits from rfl, hb0]
    simp [bits, TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · change TruthVal.ofBitIdx 1 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval]
    rw [show TruthVal.ofBits _ = TruthVal.ofBits bits from rfl, hb1]
    simp [bits, TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · change TruthVal.ofBitIdx 2 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval]
    rw [show TruthVal.ofBits _ = TruthVal.ofBits bits from rfl, hb2]
    simp [bits, TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
  · change TruthVal.ofBitIdx 3 ≤ _ ↔ _
    rw [← TruthVal.bit_eq_true_iff, PCTLStarPath.rEval]
    rw [show TruthVal.ofBits _ = TruthVal.ofBits bits from rfl, hb3]
    simp [bits, TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]

/-- Every `PCTL*(◇,□)` path formula defines a measurable set of paths (Section 2.1). -/
theorem PCTLStarPath.measurableSet_sat [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : ∀ (Φ : PCTLStarPath AP), MeasurableSet {π | Φ.Sat M π}
  | .state φ => by
      change MeasurableSet ((fun π : ℕ → S => π 0) ⁻¹' {s | φ.Sat M s})
      exact (measurable_pi_apply 0) MeasurableSet.of_discrete
  | .neg Φ => (Φ.measurableSet_sat M).compl
  | .and Φ₁ Φ₂ => (Φ₁.measurableSet_sat M).inter (Φ₂.measurableSet_sat M)
  | .or Φ₁ Φ₂ => (Φ₁.measurableSet_sat M).union (Φ₂.measurableSet_sat M)
  | .imp Φ₁ Φ₂ => by
      have h : {π | (PCTLStarPath.imp Φ₁ Φ₂).Sat M π} =
          {π | Φ₁.Sat M π}ᶜ ∪ {π | Φ₂.Sat M π} := by
        ext π; simp [PCTLStarPath.Sat, imp_iff_not_or]
      rw [h]; exact (Φ₁.measurableSet_sat M).compl.union (Φ₂.measurableSet_sat M)
  | .next Φ => DTMC.measurable_shiftPath (Φ.measurableSet_sat M)
  | .eventually Φ => by
      have h : {π | (PCTLStarPath.eventually Φ).Sat M π} =
          ⋃ n : ℕ, (fun π => DTMC.suffixPath π n) ⁻¹' {π | Φ.Sat M π} := by
        ext π; simp [PCTLStarPath.Sat]
      rw [h]; exact MeasurableSet.iUnion fun n =>
        (DTMC.measurable_suffixPath n) (Φ.measurableSet_sat M)
  | .always Φ => by
      have h : {π | (PCTLStarPath.always Φ).Sat M π} =
          ⋂ n : ℕ, (fun π => DTMC.suffixPath π n) ⁻¹' {π | Φ.Sat M π} := by
        ext π; simp [PCTLStarPath.Sat]
      rw [h]; exact MeasurableSet.iInter fun n =>
        (DTMC.measurable_suffixPath n) (Φ.measurableSet_sat M)

/-- Every `rPCTL*` path formula threshold event `{π | b ≤ Φ.rEval M π}` is measurable. -/
theorem PCTLStarPath.measurableSet_le_rEval [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : ∀ (Φ : RPCTLStarPath AP) (b : TruthVal),
      MeasurableSet {π | b ≤ Φ.rEval M π}
  | .state φ, b => by
      change MeasurableSet ((fun π : ℕ → S => π 0) ⁻¹' {s | b ≤ φ.rEval M s})
      exact (measurable_pi_apply 0) MeasurableSet.of_discrete
  | .neg Φ, b => by
      by_cases hb : b = TruthVal.v0000
      · subst hb
        have : {π | TruthVal.v0000 ≤ (PCTLStarPath.neg Φ).rEval M π} = Set.univ := by
          ext π; exact iff_of_true (show (⊥ : TruthVal) ≤ _ from bot_le) trivial
        rw [this]; exact MeasurableSet.univ
      · have : {π | b ≤ (PCTLStarPath.neg Φ).rEval M π} =
            {π | TruthVal.v1111 ≤ Φ.rEval M π}ᶜ := by
          ext π; exact TruthVal.le_rNeg_iff hb
        rw [this]; exact (Φ.measurableSet_le_rEval M TruthVal.v1111).compl
  | .and Φ₁ Φ₂, b => by
      have : {π | b ≤ (PCTLStarPath.and Φ₁ Φ₂).rEval M π} =
          {π | b ≤ Φ₁.rEval M π} ∩ {π | b ≤ Φ₂.rEval M π} := by
        ext π; exact TruthVal.le_rAnd_iff _ _ _
      rw [this]; exact (Φ₁.measurableSet_le_rEval M b).inter (Φ₂.measurableSet_le_rEval M b)
  | .or Φ₁ Φ₂, b => by
      have : {π | b ≤ (PCTLStarPath.or Φ₁ Φ₂).rEval M π} =
          {π | b ≤ Φ₁.rEval M π} ∪ {π | b ≤ Φ₂.rEval M π} := by
        ext π; exact TruthVal.le_rOr_iff _ _ _
      rw [this]; exact (Φ₁.measurableSet_le_rEval M b).union (Φ₂.measurableSet_le_rEval M b)
  | .imp Φ₁ Φ₂, b => by
      by_cases hb : b = TruthVal.v0000
      · subst hb
        have : {π | TruthVal.v0000 ≤ (PCTLStarPath.imp Φ₁ Φ₂).rEval M π} = Set.univ := by
          ext π; exact iff_of_true (show (⊥ : TruthVal) ≤ _ from bot_le) trivial
        rw [this]; exact MeasurableSet.univ
      · have hle : MeasurableSet {π | Φ₁.rEval M π ≤ Φ₂.rEval M π} := by
          have h : {π | Φ₁.rEval M π ≤ Φ₂.rEval M π} =
              ⋂ u : TruthVal, if u ≠ TruthVal.v0000 then
                {π | u ≤ Φ₁.rEval M π}ᶜ ∪ {π | u ≤ Φ₂.rEval M π} else Set.univ := by
            ext π
            simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            rw [TruthVal.le_iff_forall_ne_bot]
            constructor
            · intro h u; split_ifs with hu
              · exact (imp_iff_not_or).mp (h u hu)
              · trivial
            · intro h u hu
              have h' := h u; rw [ite_eq_left_iff.mpr fun hnot => False.elim (hnot hu)] at h'
              exact (imp_iff_not_or).mpr h'
          rw [h]
          exact MeasurableSet.iInter fun u => by
            split_ifs
            · exact (Φ₁.measurableSet_le_rEval M u).compl.union (Φ₂.measurableSet_le_rEval M u)
            · exact MeasurableSet.univ
        have : {π | b ≤ (PCTLStarPath.imp Φ₁ Φ₂).rEval M π} =
            {π | Φ₁.rEval M π ≤ Φ₂.rEval M π} ∪ {π | b ≤ Φ₂.rEval M π} := by
          ext π; exact TruthVal.le_rImp_iff_of_ne_bot _ _ hb
        rw [this]; exact hle.union (Φ₂.measurableSet_le_rEval M b)
  | .next Φ, b => DTMC.measurable_shiftPath (Φ.measurableSet_le_rEval M b)
  | .eventually Φ, b => by
      by_cases hb : b = TruthVal.v0000
      · subst hb
        have : {π | TruthVal.v0000 ≤ (PCTLStarPath.eventually Φ).rEval M π} = Set.univ := by
          ext π; exact iff_of_true (show (⊥ : TruthVal) ≤ _ from bot_le) trivial
        rw [this]; exact MeasurableSet.univ
      · have : {π | b ≤ (PCTLStarPath.eventually Φ).rEval M π} =
            ⋃ n : ℕ, (fun π => DTMC.suffixPath π n) ⁻¹' {π | b ≤ Φ.rEval M π} := by
          ext π; simp [PCTLStarPath.le_rEval_eventually_iff M π Φ hb]
        rw [this]
        exact MeasurableSet.iUnion fun n =>
          (DTMC.measurable_suffixPath n) (Φ.measurableSet_le_rEval M b)
  | .always Φ, .v0000 => by
      have : {π | TruthVal.v0000 ≤ (PCTLStarPath.always Φ).rEval M π} = Set.univ := by
        ext π; exact iff_of_true (show (⊥ : TruthVal) ≤ _ from bot_le) trivial
      rw [this]; exact MeasurableSet.univ
  | .always Φ, .v1111 => by
      have : {π | TruthVal.v1111 ≤ (PCTLStarPath.always Φ).rEval M π} =
          ⋂ n : ℕ, (fun π => DTMC.suffixPath π n) ⁻¹' {π | TruthVal.v1111 ≤ Φ.rEval M π} := by
        ext π; simp [(PCTLStarPath.le_rEval_always_iff M π Φ).1]
      rw [this]
      exact MeasurableSet.iInter fun n =>
        (DTMC.measurable_suffixPath n) (Φ.measurableSet_le_rEval M _)
  | .always Φ, .v0111 => by
      have : {π | TruthVal.v0111 ≤ (PCTLStarPath.always Φ).rEval M π} =
          ⋃ m : ℕ, ⋂ n : ℕ, (fun π => DTMC.suffixPath π (m + n)) ⁻¹'
            {π | TruthVal.v0111 ≤ Φ.rEval M π} := by
        ext π
        simp only [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π Φ).2.1,
          Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun ⟨m, hm⟩ => ⟨m, fun n => hm (m + n) (Nat.le_add_right m n)⟩,
          fun ⟨m, hm⟩ => ⟨m, fun n hn => by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hm k⟩⟩
      rw [this]
      exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
        (DTMC.measurable_suffixPath (m + n)) (Φ.measurableSet_le_rEval M _)
  | .always Φ, .v0011 => by
      have : {π | TruthVal.v0011 ≤ (PCTLStarPath.always Φ).rEval M π} =
          ⋂ m : ℕ, ⋃ n : ℕ, (fun π => DTMC.suffixPath π (m + n)) ⁻¹'
            {π | TruthVal.v0011 ≤ Φ.rEval M π} := by
        ext π
        simp only [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π Φ).2.2.1,
          Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h m => let ⟨n, hn, hΦ⟩ := h m; let ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn;
            ⟨k, hk ▸ hΦ⟩,
          fun h m => let ⟨k, hk⟩ := h m; ⟨m + k, Nat.le_add_right m k, hk⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
        (DTMC.measurable_suffixPath (m + n)) (Φ.measurableSet_le_rEval M _)
  | .always Φ, .v0001 => by
      have : {π | TruthVal.v0001 ≤ (PCTLStarPath.always Φ).rEval M π} =
          ⋃ n : ℕ, (fun π => DTMC.suffixPath π n) ⁻¹' {π | TruthVal.v0001 ≤ Φ.rEval M π} := by
        ext π; simp [(PCTLStarPath.le_rEval_always_iff M π Φ).2.2.2]
      rw [this]
      exact MeasurableSet.iUnion fun n =>
        (DTMC.measurable_suffixPath n) (Φ.measurableSet_le_rEval M _)

/-- `rPCTL*` generalizes `rPCTL` (`main.tex:571`): for every `rPCTL` formula `φ`,
`φ.toStar.rEval M s = φ.rEval M s` for all states `s` and all five comparators. -/
theorem PCTLFormula.toStar_rEval [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : RPCTLFormula AP) :
    φ.toStar.rEval M s = φ.rEval M s := by
  induction φ generalizing s with
  | atom p => rfl
  | neg ψ ih => simp [toStar, PCTLStarState.rEval, PCTLFormula.rEval, ih s]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [toStar, PCTLStarState.rEval, PCTLFormula.rEval, ih₁ s, ih₂ s]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [toStar, PCTLStarState.rEval, PCTLFormula.rEval, ih₁ s, ih₂ s]
  | imp ψ₁ ψ₂ ih₁ ih₂ => simp [toStar, PCTLStarState.rEval, PCTLFormula.rEval, ih₁ s, ih₂ s]
  | probNext op lam ψ ih =>
    classical
    simp only [toStar, PCTLStarState.rEval, PCTLFormula.rEval, TruthVal.supPred, TruthVal.ofBits]
    have hset : ∀ k : Fin 4,
        {π : ℕ → S | TruthVal.ofBitIdx k ≤
          (PCTLStarPath.next (.state ψ.toStar)).rEval M π} =
        {π : ℕ → S | (ψ.rEval M (π 1)).bit k = true} := by
      intro k; ext π
      simp [PCTLStarPath.rEval, DTMC.shiftPath_apply, ih (π 1), TruthVal.bit_eq_true_iff]
    simp only [show TruthVal.v1111 = TruthVal.ofBitIdx 0 from rfl,
      show TruthVal.v0111 = TruthVal.ofBitIdx 1 from rfl,
      show TruthVal.v0011 = TruthVal.ofBitIdx 2 from rfl,
      show TruthVal.v0001 = TruthVal.ofBitIdx 3 from rfl, hset]
  | probEventually op lam ψ ih =>
    classical
    simp only [toStar, PCTLStarState.rEval, PCTLFormula.rEval, TruthVal.supPred, TruthVal.ofBits]
    have hset : ∀ k : Fin 4,
        {π : ℕ → S | TruthVal.ofBitIdx k ≤
          (PCTLStarPath.eventually (.state ψ.toStar)).rEval M π} =
        DTMC.ReachEvent {s' : S | (ψ.rEval M s').bit k = true} := by
      intro k
      have hne : TruthVal.ofBitIdx k ≠ TruthVal.v0000 := by fin_cases k <;> decide
      ext π
      rw [Set.mem_ofPred_eq, PCTLStarPath.le_rEval_eventually_iff M π _ hne]
      simp [DTMC.mem_reachEvent_iff, DTMC.suffixPath_apply, PCTLStarPath.rEval, ih,
        TruthVal.bit_eq_true_iff]
    simp only [show TruthVal.v1111 = TruthVal.ofBitIdx 0 from rfl,
      show TruthVal.v0111 = TruthVal.ofBitIdx 1 from rfl,
      show TruthVal.v0011 = TruthVal.ofBitIdx 2 from rfl,
      show TruthVal.v0001 = TruthVal.ofBitIdx 3 from rfl, hset]
  | probAlways op lam ψ ih =>
    classical
    simp only [toStar, PCTLStarState.rEval, PCTLFormula.rEval, TruthVal.supPred, TruthVal.ofBits]
    have h0 : {π : ℕ → S | TruthVal.v1111 ≤ (PCTLStarPath.always (.state ψ.toStar)).rEval M π} =
        DTMC.SafeEvent {s' : S | (ψ.rEval M s').bit 0 = true} := by
      ext π
      rw [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π _).1]
      simp [DTMC.mem_safeEvent_iff, DTMC.suffixPath_apply, PCTLStarPath.rEval, ih,
        TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
    have h1 : {π : ℕ → S | TruthVal.v0111 ≤ (PCTLStarPath.always (.state ψ.toStar)).rEval M π} =
        DTMC.CoBuchiEvent {s' : S | (ψ.rEval M s').bit 1 = true} := by
      ext π
      rw [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π _).2.1]
      simp [DTMC.mem_coBuchiEvent_iff, DTMC.suffixPath_apply, PCTLStarPath.rEval, ih,
        TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
    have h2 : {π : ℕ → S | TruthVal.v0011 ≤ (PCTLStarPath.always (.state ψ.toStar)).rEval M π} =
        DTMC.BuchiEvent {s' : S | (ψ.rEval M s').bit 2 = true} := by
      ext π
      rw [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π _).2.2.1]
      simp [DTMC.mem_buchiEvent_iff, DTMC.suffixPath_apply, PCTLStarPath.rEval, ih,
        TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
    have h3 : {π : ℕ → S | TruthVal.v0001 ≤ (PCTLStarPath.always (.state ψ.toStar)).rEval M π} =
        DTMC.ReachEvent {s' : S | (ψ.rEval M s').bit 3 = true} := by
      ext π
      rw [Set.mem_ofPred_eq, (PCTLStarPath.le_rEval_always_iff M π _).2.2.2]
      simp [DTMC.mem_reachEvent_iff, DTMC.suffixPath_apply, PCTLStarPath.rEval, ih,
        TruthVal.bit_eq_true_iff, TruthVal.ofBitIdx]
    simp only [h0, h1, h2, h3]

/-- Classical `PCTL*(◇,□)` agrees with `PCTL(◇,□)` under `toStar`. -/
theorem PCTLFormula.toStar_sat [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (φ : PCTLFormula AP) :
    φ.toStar.Sat M s ↔ φ.Sat M s := by
  induction φ generalizing s with
  | atom p => rfl
  | neg ψ ih => exact not_congr (ih s)
  | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or ψ₁ ψ₂ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | imp ψ₁ ψ₂ ih₁ ih₂ => exact imp_congr (ih₁ s) (ih₂ s)
  | probNext op lam ψ ih =>
    have h : {π : ℕ → S | (PCTLStarPath.next (.state ψ.toStar)).Sat M π} =
        {π : ℕ → S | ψ.Sat M (π 1)} := by
      ext π; simp [PCTLStarPath.Sat, DTMC.shiftPath_apply, ih]
    simp [toStar, PCTLStarState.Sat, PCTLFormula.Sat, h]
  | probEventually op lam ψ ih =>
    have h : {π : ℕ → S | (PCTLStarPath.eventually (.state ψ.toStar)).Sat M π} =
        DTMC.ReachEvent {s' : S | ψ.Sat M s'} := by
      ext π; simp [PCTLStarPath.Sat, DTMC.mem_reachEvent_iff, DTMC.suffixPath_apply, ih]
    simp [toStar, PCTLStarState.Sat, PCTLFormula.Sat, h]
  | probAlways op lam ψ ih =>
    have h : {π : ℕ → S | (PCTLStarPath.always (.state ψ.toStar)).Sat M π} =
        DTMC.SafeEvent {s' : S | ψ.Sat M s'} := by
      ext π; simp [PCTLStarPath.Sat, DTMC.mem_safeEvent_iff, DTMC.suffixPath_apply, ih]
    simp [toStar, PCTLStarState.Sat, PCTLFormula.Sat, h]

/-! ### Subformula-Shared Formula DAGs (Section 3, Formula Size `|cl(φ)|`) -/

/-- A node in a `PCTL*(◇,□)` / `rPCTL*` formula DAG over `ℕ`-indexed atomic propositions,
referencing strictly smaller node indices (representing the subformula closure `cl(φ)`). -/
inductive StarDAGNode : Type
  | stateAtom (p : ℕ)
  | stateNeg (i : ℕ)
  | stateAnd (i j : ℕ)
  | stateOr (i j : ℕ)
  | stateImp (i j : ℕ)
  | stateProb (op : CompOp) (lam : ℚ) (i : ℕ)
  | pathOfState (i : ℕ)
  | pathNeg (i : ℕ)
  | pathAnd (i j : ℕ)
  | pathOr (i j : ℕ)
  | pathImp (i j : ℕ)
  | pathNext (i : ℕ)
  | pathEventually (i : ℕ)
  | pathAlways (i : ℕ)
  deriving DecidableEq, Repr

namespace StarDAGNode

/-- Whether a DAG node represents a state formula (`true`) or a path formula (`false`). -/
@[expose] def isState : StarDAGNode → Bool
  | stateAtom _ | stateNeg _ | stateAnd _ _ | stateOr _ _ | stateImp _ _ | stateProb _ _ _ => true
  | _ => false

@[simp] theorem isState_stateAtom (p : ℕ) : (stateAtom p).isState = true := rfl
@[simp] theorem isState_stateNeg (i : ℕ) : (stateNeg i).isState = true := rfl
@[simp] theorem isState_stateAnd (i j : ℕ) : (stateAnd i j).isState = true := rfl
@[simp] theorem isState_stateOr (i j : ℕ) : (stateOr i j).isState = true := rfl
@[simp] theorem isState_stateImp (i j : ℕ) : (stateImp i j).isState = true := rfl
@[simp] theorem isState_stateProb (op : CompOp) (lam : ℚ) (i : ℕ) :
    (stateProb op lam i).isState = true := rfl
@[simp] theorem isState_pathOfState (i : ℕ) : (pathOfState i).isState = false := rfl
@[simp] theorem isState_pathNeg (i : ℕ) : (pathNeg i).isState = false := rfl
@[simp] theorem isState_pathAnd (i j : ℕ) : (pathAnd i j).isState = false := rfl
@[simp] theorem isState_pathOr (i j : ℕ) : (pathOr i j).isState = false := rfl
@[simp] theorem isState_pathImp (i j : ℕ) : (pathImp i j).isState = false := rfl
@[simp] theorem isState_pathNext (i : ℕ) : (pathNext i).isState = false := rfl
@[simp] theorem isState_pathEventually (i : ℕ) : (pathEventually i).isState = false := rfl
@[simp] theorem isState_pathAlways (i : ℕ) : (pathAlways i).isState = false := rfl

/-- Check well-typedness and acyclicity of node `k` inside a DAG `nodes`. -/
@[expose] def ValidAt (nodes : List StarDAGNode) (numAP : ℕ) (k : ℕ) : StarDAGNode → Prop
  | stateAtom p => p < numAP
  | stateNeg i => i < k ∧ (nodes.getD i (stateAtom 0)).isState = true
  | stateAnd i j | stateOr i j | stateImp i j =>
      i < k ∧ j < k ∧
      (nodes.getD i (stateAtom 0)).isState = true ∧
      (nodes.getD j (stateAtom 0)).isState = true
  | stateProb _ lam i =>
      0 ≤ lam ∧ lam ≤ 1 ∧ i < k ∧ (nodes.getD i (stateAtom 0)).isState = false
  | pathOfState i => i < k ∧ (nodes.getD i (stateAtom 0)).isState = true
  | pathNeg i | pathNext i | pathEventually i | pathAlways i =>
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = false
  | pathAnd i j | pathOr i j | pathImp i j =>
      i < k ∧ j < k ∧
      (nodes.getD i (stateAtom 0)).isState = false ∧
      (nodes.getD j (stateAtom 0)).isState = false

@[simp] theorem validAt_stateAtom (nodes : List StarDAGNode) (numAP k p : ℕ) :
    (stateAtom p).ValidAt nodes numAP k ↔ p < numAP := Iff.rfl
theorem validAt_stateNeg (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (stateNeg i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = true := Iff.rfl
theorem validAt_stateAnd (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (stateAnd i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = true ∧
      (nodes.getD j (stateAtom 0)).isState = true := Iff.rfl
theorem validAt_stateOr (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (stateOr i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = true ∧
      (nodes.getD j (stateAtom 0)).isState = true := Iff.rfl
theorem validAt_stateImp (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (stateImp i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = true ∧
      (nodes.getD j (stateAtom 0)).isState = true := Iff.rfl
theorem validAt_stateProb (nodes : List StarDAGNode) (numAP k : ℕ) (op : CompOp) (lam : ℚ)
    (i : ℕ) :
    (stateProb op lam i).ValidAt nodes numAP k ↔
      0 ≤ lam ∧ lam ≤ 1 ∧ i < k ∧ (nodes.getD i (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathOfState (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (pathOfState i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = true := Iff.rfl
theorem validAt_pathNeg (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (pathNeg i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathAnd (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (pathAnd i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = false ∧
      (nodes.getD j (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathOr (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (pathOr i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = false ∧
      (nodes.getD j (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathImp (nodes : List StarDAGNode) (numAP k i j : ℕ) :
    (pathImp i j).ValidAt nodes numAP k ↔
      i < k ∧ j < k ∧ (nodes.getD i (stateAtom 0)).isState = false ∧
      (nodes.getD j (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathNext (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (pathNext i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathEventually (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (pathEventually i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = false := Iff.rfl
theorem validAt_pathAlways (nodes : List StarDAGNode) (numAP k i : ℕ) :
    (pathAlways i).ValidAt nodes numAP k ↔
      i < k ∧ (nodes.getD i (stateAtom 0)).isState = false := Iff.rfl

end StarDAGNode

/-- A `PCTL*(◇,□)` / `rPCTL*` formula DAG: a list of nodes whose last node is the root
state formula. Its node count directly captures `|cl(φ)|` (Section 3, line 329). -/
@[ext]
structure PCTLStarDAG where
  /-- Topologically ordered nodes `0, ..., nodes.length - 1`. -/
  nodes : List StarDAGNode
  /-- Root node index (must be `< nodes.length` and a state node). -/
  root : ℕ
  deriving DecidableEq, Repr

/-- `rPCTL*` formula DAGs share the same representation as `PCTL*(◇,□)` DAGs. -/
abbrev RPCTLStarDAG := PCTLStarDAG

namespace PCTLStarDAG

/-- Well-formedness of a formula DAG with respect to `numAP` atomic propositions. -/
@[expose] def Valid (D : PCTLStarDAG) (numAP : ℕ) : Prop :=
  D.root < D.nodes.length ∧
  (D.nodes.getD D.root (.stateAtom 0)).isState = true ∧
  ∀ k (hk : k < D.nodes.length), (D.nodes[k]).ValidAt D.nodes numAP k

theorem valid_iff (D : PCTLStarDAG) (numAP : ℕ) :
    D.Valid numAP ↔
      D.root < D.nodes.length ∧
      (D.nodes.getD D.root (.stateAtom 0)).isState = true ∧
      ∀ k (hk : k < D.nodes.length), (D.nodes[k]).ValidAt D.nodes numAP k := Iff.rfl

mutual
  /-- Unfold node `k` of a DAG as a `PCTLStarState ℕ` (defaulting to `atom 0` on path nodes). -/
  @[expose] def unfoldState (nodes : List StarDAGNode) : ℕ → PCTLStarState ℕ
    | k =>
      match nodes.getD k (.stateAtom 0) with
      | .stateAtom p => .atom p
      | .stateNeg i => if _ : i < k then .neg (unfoldState nodes i) else .atom 0
      | .stateAnd i j =>
          if _ : i < k ∧ j < k then .and (unfoldState nodes i) (unfoldState nodes j) else .atom 0
      | .stateOr i j =>
          if _ : i < k ∧ j < k then .or (unfoldState nodes i) (unfoldState nodes j) else .atom 0
      | .stateImp i j =>
          if _ : i < k ∧ j < k then .imp (unfoldState nodes i) (unfoldState nodes j) else .atom 0
      | .stateProb op lam i =>
          if _ : i < k then .prob op lam (unfoldPath nodes i) else .atom 0
      | _ => .atom 0
  termination_by k => k

  /-- Unfold node `k` of a DAG as a `PCTLStarPath ℕ` (defaulting to `.state (.atom 0)`). -/
  @[expose] def unfoldPath (nodes : List StarDAGNode) : ℕ → PCTLStarPath ℕ
    | k =>
      match nodes.getD k (.stateAtom 0) with
      | .pathOfState i => if _ : i < k then .state (unfoldState nodes i) else .state (.atom 0)
      | .pathNeg i => if _ : i < k then .neg (unfoldPath nodes i) else .state (.atom 0)
      | .pathAnd i j =>
          if _ : i < k ∧ j < k then .and (unfoldPath nodes i) (unfoldPath nodes j)
          else .state (.atom 0)
      | .pathOr i j =>
          if _ : i < k ∧ j < k then .or (unfoldPath nodes i) (unfoldPath nodes j)
          else .state (.atom 0)
      | .pathImp i j =>
          if _ : i < k ∧ j < k then .imp (unfoldPath nodes i) (unfoldPath nodes j)
          else .state (.atom 0)
      | .pathNext i => if _ : i < k then .next (unfoldPath nodes i) else .state (.atom 0)
      | .pathEventually i =>
          if _ : i < k then .eventually (unfoldPath nodes i) else .state (.atom 0)
      | .pathAlways i => if _ : i < k then .always (unfoldPath nodes i) else .state (.atom 0)
      | _ => .state (.atom 0)
  termination_by k => k
end

/-- Unfold the root of a formula DAG into its denoted `PCTLStarState ℕ` formula. -/
@[expose] def toFormula (D : PCTLStarDAG) : PCTLStarState ℕ :=
  unfoldState D.nodes D.root

theorem toFormula_eq_unfoldState (D : PCTLStarDAG) :
    D.toFormula = unfoldState D.nodes D.root := rfl

end PCTLStarDAG

end PCTLStarSemantics

end Papers.arxiv_2306_05806

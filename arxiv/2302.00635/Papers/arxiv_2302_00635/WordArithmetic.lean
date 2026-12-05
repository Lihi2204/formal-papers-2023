module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00635.Karatsuba
public import Papers.arxiv_2302_00635.TseitinBuilder

/-!
# Word-Level SAT Transformation Functions: Negation, Addition, and Karatsuba Multiplication

Formalization of the three integer transformation functions (`negation`, `sum_with`, and
`product_with`) on literal-list integers in `SatCnf` from Section 5.3 of Sergejs Kozlovičs,
*Shared SAT Solvers and SAT Memory in Distributed Business Applications* (`arXiv:2302.00635`,
`main.tex:251-276`).

## Main definitions

* `Papers.arxiv_2302_00635.pow2`: `2^k` defined via doubling (`pow2 (k + 1) = pow2 k + pow2 k`)
  matching the halving structure of `2^k`-bit Karatsuba multiplication (`main.tex:247, 266`).
* `Papers.arxiv_2302_00635.emitNegation`: `L₁.negation() → L₂` inverting all literals and adding
  `1` via ripple half-adders (`main.tex:264`).
* `Papers.arxiv_2302_00635.emitSumWith`: `L₁.sum_with(L₂) → L₃` using 1 half adder and `m - 1`
  full adders (`main.tex:265`).
* `Papers.arxiv_2302_00635.emitSubWith`: two's-complement difference via `sum_with` and
  `negation` (`main.tex:269`).
* `Papers.arxiv_2302_00635.emitUnsignedKaratsuba`, `emitProductWith`: recursive `2^k`-bit
  Karatsuba multiplier implementing the repaired Equation (1) (`main.tex:245, 266-272`) in
  `2^(k+1)`-bit two's-complement notation.

## Main results

* `emitNegation_spec`, `emitSumWith_spec`, `emitSubWith_spec`: exact `BitVec` semantics,
  `ValidStep` unique auxiliary-variable determination, and linear variable/clause bounds.
* `emitUnsignedKaratsuba_spec`, `emitProductWith_spec`: exact `BitVec` and signed `toInt` product
  correctness, `ValidStep` uniqueness, and `O(3^k)` variable and clause bounds (`main.tex:236`).
-/

public section

namespace Papers.arxiv_2302_00635

open Cslib.Logic.PL

/-! ### Bit-Vector Tail/Cons Helpers -/

private theorem eval_lit_of_agree {l : Literal ℕ} {σ τ : ℕ → Bool} (h : σ l.1 = τ l.1) :
    l.eval σ = l.eval τ := by
  simp only [Literal.eval, h]

private theorem bitvec_toNat_cons {m : ℕ} (b : Bool) (hi : BitVec m) :
    (Cslib.BitString.equivBitVec (Fin.cons b (fun i : Fin m => hi.getLsbD i.val))).toNat =
      b.toNat + 2 * hi.toNat := by
  have heq : Cslib.BitString.equivBitVec (Fin.cons b (fun i : Fin m => hi.getLsbD i.val)) =
      BitVec.ofNat (m + 1) (b.toNat + 2 * hi.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    rw [Cslib.BitString.getLsbD_equivBitVec _ ⟨i, hi_lt⟩, BitVec.getLsbD_ofNat,
      decide_eq_true hi_lt, Bool.true_and]
    cases i with
    | zero =>
      have h0 : (⟨0, hi_lt⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, Fin.cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ j =>
      have hs : (⟨j + 1, hi_lt⟩ : Fin (m + 1)) = Fin.succ ⟨j, by omega⟩ := rfl
      rw [hs, Fin.cons_succ, Nat.testBit_succ, ← BitVec.testBit_toNat]
      have hdiv : (b.toNat + 2 * hi.toNat) / 2 = hi.toNat := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
  rw [heq, BitVec.toNat_ofNat]
  have hlt : b.toNat + 2 * hi.toNat < 2 ^ (m + 1) := by
    have := hi.isLt
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [pow_succ]
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem bitvec_toNat_split_lsb {m : ℕ} (w : LitWord (m + 1)) (σ : ℕ → Bool) :
    (w.evalBitVec σ).toNat =
      ((w 0).eval σ).toNat + 2 * (w.tail.evalBitVec σ).toNat := by
  have heq : w.evalBitVec σ =
      Cslib.BitString.equivBitVec
        (Fin.cons ((w 0).eval σ) (fun i : Fin m => (w.tail.evalBitVec σ).getLsbD i.val)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec σ w ⟨i, hi⟩,
      Cslib.BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
    cases i with
    | zero =>
      have h0 : (⟨0, hi⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, Fin.cons_zero]
    | succ j =>
      have hs : (⟨j + 1, hi⟩ : Fin (m + 1)) = Fin.succ ⟨j, by omega⟩ := rfl
      rw [hs, Fin.cons_succ, LitWord.getLsbD_evalBitVec σ w.tail ⟨j, by omega⟩, LitWord.tail_apply]
  rw [heq]
  exact bitvec_toNat_cons _ _

private theorem evalBitVec_cons {m : ℕ} (l : Literal ℕ) (hi : LitWord m) (σ : ℕ → Bool) :
    ((LitWord.cons l hi).evalBitVec σ).toNat =
      (l.eval σ).toNat + 2 * (hi.evalBitVec σ).toNat := by
  have htail : (LitWord.cons l hi).tail = hi := by
    funext i
    simp [LitWord.tail_apply, LitWord.cons_succ]
  rw [bitvec_toNat_split_lsb (LitWord.cons l hi) σ, LitWord.cons_zero, htail]

/-! ### `negation`: Two's-Complement Negation via Half Adders (`main.tex:264`) -/

/-- Ripple half-adder chain adding a 1-bit carry `cin` to `w : LitWord m` (`main.tex:264`). -/
def emitIncChain : ∀ {m : ℕ}, SatCnf → LitWord m → Literal ℕ → (LitWord m × Literal ℕ) × SatCnf
  | 0, st, _, cin => ((Fin.elim0, cin), st)
  | _ + 1, st, w, cin =>
    let ((s0, c1), st1) := emitHalfAdder st (w 0) cin
    let ((sHi, cout), st2) := emitIncChain st1 w.tail c1
    ((LitWord.cons s0 sHi, cout), st2)

/-- Specification of `emitIncChain`: `ValidStep`, exact modular + carry arithmetic, `+4m` vars,
`≤ +12m` clauses. -/
theorem emitIncChain_spec : ∀ {m : ℕ} {st : SatCnf}, st.WellFormed →
    ∀ {w : LitWord m} {cin : Literal ℕ}, w.WellFormed st.numVars → cin.1 < st.numVars →
    let res := emitIncChain st w cin
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1.WellFormed res.2.numVars ∧ res.1.2.1 < res.2.numVars ∧
      (∀ σ, (res.1.1.evalBitVec (ext σ)).toNat + 2 ^ m * (res.1.2.eval (ext σ)).toNat =
        (w.evalBitVec σ).toNat + (cin.eval σ).toNat) ∧
      res.2.numVars = st.numVars + 4 * m ∧
      res.2.clauses.length ≤ st.clauses.length + 12 * m
  | 0, st, _, w, cin, _, hcin => by
    refine ⟨id, ValidStep.refl st, LitWord.WellFormed.elim0 st.numVars, hcin, fun σ => ?_,
      by simp [emitIncChain], by simp [emitIncChain]⟩
    have hw0 : (w.evalBitVec σ).toNat = 0 := by have := (w.evalBitVec σ).isLt; omega
    have hr0 : (LitWord.evalBitVec σ (Fin.elim0 : LitWord 0)).toNat = 0 := by
      have := (LitWord.evalBitVec σ (Fin.elim0 : LitWord 0)).isLt; omega
    simp [emitIncChain, hw0, hr0]
  | k + 1, st, hwf, w, cin, hw, hcin => by
    obtain ⟨e1, h1, hs0_w, hc1_w, h1e, h1v, h1c⟩ := emitHalfAdder_spec hwf (hw.lit_lt 0) hcin
    set r1 := emitHalfAdder st (w 0) cin
    have hwf1 := h1.wellFormed hwf
    have hwHi : w.tail.WellFormed r1.2.numVars := hw.tail.mono h1.numVars_le
    obtain ⟨e2, h2, hsHi_w, hcout_w, h2e, h2v, h2c⟩ := emitIncChain_spec hwf1 hwHi hc1_w
    set r2 := emitIncChain r1.2 w.tail r1.1.2
    have hres_eq : emitIncChain st w cin = ((LitWord.cons r1.1.1 r2.1.1, r2.1.2), r2.2) := rfl
    refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h1.trans h2
    · rw [hres_eq]
      exact LitWord.WellFormed.cons (lt_of_lt_of_le hs0_w h2.numVars_le) hsHi_w
    · rw [hres_eq]; exact hcout_w
    · intro σ
      rw [hres_eq]
      dsimp only
      rw [evalBitVec_cons, bitvec_toNat_split_lsb w σ]
      have hs0_eq : r1.1.1.eval (e2 (e1 σ)) = r1.1.1.eval (e1 σ) := by
        simp only [Literal.eval, h2.ext_agree _ r1.1.1.1 hs0_w]
      have hha : (r1.1.1.eval (e1 σ)).toNat + 2 * (r1.1.2.eval (e1 σ)).toNat =
          ((w 0).eval σ).toNat + (cin.eval σ).toNat := by
        obtain ⟨hs, hc⟩ := h1e σ
        rw [hs, hc]
        cases (w 0).eval σ <;> cases cin.eval σ <;> decide
      have hwHi_eq : w.tail.evalBitVec (e1 σ) = w.tail.evalBitVec σ :=
        LitWord.evalBitVec_congr hw.tail (fun v hv => h1.ext_agree σ v hv)
      have hrec := h2e (e1 σ)
      rw [hwHi_eq] at hrec
      rw [hs0_eq, pow_succ', mul_assoc]
      omega
    · rw [hres_eq]; dsimp only; omega
    · rw [hres_eq]; dsimp only; omega

/-- **`L.negation()` (`main.tex:264`)**: computes `-L` in `m`-bit two's-complement notation by
inverting all literals of `L` and adding `1` via half adders. -/
def emitNegation {m : ℕ} (st : SatCnf) (L : LitWord m) : LitWord m × SatCnf :=
  let (one, st1) := emitConst st true
  let ((res, _), st2) := emitIncChain st1 L.bitNot one
  (res, st2)

/-- Specification of `emitNegation`: exact `BitVec m` negation (`-L`), `ValidStep`, `4m + 1` vars,
`≤ 12m + 1` clauses (`main.tex:264`). -/
theorem emitNegation_spec {m : ℕ} {st : SatCnf} (hwf : st.WellFormed) {L : LitWord m}
    (hL : L.WellFormed st.numVars) :
    let res := emitNegation st L
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = -(L.evalBitVec σ)) ∧
      res.2.numVars = st.numVars + 4 * m + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 12 * m + 1 := by
  obtain ⟨e1, h1, hone_w, hone_e, h1v, h1c⟩ := emitConst_spec hwf true
  set r1 := emitConst st true
  have hwf1 := h1.wellFormed hwf
  have hnot_w : L.bitNot.WellFormed r1.2.numVars :=
    (LitWord.wellFormed_bitNot hL).mono h1.numVars_le
  obtain ⟨e2, h2, hres_w, _, h2e, h2v, h2c⟩ := emitIncChain_spec hwf1 hnot_w hone_w
  set r2 := emitIncChain r1.2 L.bitNot r1.1
  have hres_eq : emitNegation st L = (r2.1.1, r2.2) := rfl
  refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h1.trans h2
  · rw [hres_eq]; exact hres_w
  · intro σ
    rw [hres_eq]
    dsimp only
    apply BitVec.eq_of_toNat_eq
    have hrec := h2e (e1 σ)
    have hnot_eq : L.bitNot.evalBitVec (e1 σ) = ~~~ L.evalBitVec σ := by
      rw [LitWord.evalBitVec_bitNot]
      congr 1
      exact LitWord.evalBitVec_congr hL (fun v hv => h1.ext_agree σ v hv)
    rw [hnot_eq, hone_e σ] at hrec
    have hmod : (r2.1.1.evalBitVec (e2 (e1 σ))).toNat =
        ((~~~ L.evalBitVec σ).toNat + 1) % 2 ^ m := by
      have hlt := (r2.1.1.evalBitVec (e2 (e1 σ))).isLt
      have hsum : (~~~ L.evalBitVec σ).toNat + 1 =
          (r2.1.1.evalBitVec (e2 (e1 σ))).toNat + 2 ^ m * (r2.1.2.eval (e2 (e1 σ))).toNat := by
        simpa using hrec.symm
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod, BitVec.toNat_neg, BitVec.toNat_not]
    have hlt := (L.evalBitVec σ).isLt
    by_cases hz : (L.evalBitVec σ).toNat = 0
    · rw [hz]
      have h1' : 2 ^ m - 1 - 0 + 1 = 2 ^ m := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [h1', Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have h1' : 2 ^ m - 1 - (L.evalBitVec σ).toNat + 1 = 2 ^ m - (L.evalBitVec σ).toNat := by
        omega
      rw [h1']
  · rw [hres_eq]; dsimp only; omega
  · rw [hres_eq]; dsimp only; omega

/-! ### `sum_with` and `sub_with`: Ripple-Carry Addition and Subtraction (`main.tex:265, 269`) -/

/-- Ripple full-adder chain computing `a + b + cin` on `m`-bit literal words (`main.tex:265`). -/
def emitRippleAdd : ∀ {m : ℕ}, SatCnf → LitWord m → LitWord m → Literal ℕ →
    (LitWord m × Literal ℕ) × SatCnf
  | 0, st, _, _, cin => ((Fin.elim0, cin), st)
  | _ + 1, st, a, b, cin =>
    let ((s0, c1), st1) := emitFullAdder st (a 0) (b 0) cin
    let ((sHi, cout), st2) := emitRippleAdd st1 a.tail b.tail c1
    ((LitWord.cons s0 sHi, cout), st2)

/-- Specification of `emitRippleAdd`: `ValidStep`, exact `s + 2^m * cout = a + b + cin`,
`+11m` vars, `≤ +33m` clauses. -/
theorem emitRippleAdd_spec : ∀ {m : ℕ} {st : SatCnf}, st.WellFormed →
    ∀ {a b : LitWord m} {cin : Literal ℕ},
    a.WellFormed st.numVars → b.WellFormed st.numVars → cin.1 < st.numVars →
    let res := emitRippleAdd st a b cin
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1.WellFormed res.2.numVars ∧ res.1.2.1 < res.2.numVars ∧
      (∀ σ, (res.1.1.evalBitVec (ext σ)).toNat + 2 ^ m * (res.1.2.eval (ext σ)).toNat =
        (a.evalBitVec σ).toNat + (b.evalBitVec σ).toNat + (cin.eval σ).toNat) ∧
      res.2.numVars = st.numVars + 11 * m ∧
      res.2.clauses.length ≤ st.clauses.length + 33 * m
  | 0, st, _, a, b, cin, _, _, hcin => by
    refine ⟨id, ValidStep.refl st, LitWord.WellFormed.elim0 st.numVars, hcin, fun σ => ?_,
      by simp [emitRippleAdd], by simp [emitRippleAdd]⟩
    have ha0 : (a.evalBitVec σ).toNat = 0 := by have := (a.evalBitVec σ).isLt; omega
    have hb0 : (b.evalBitVec σ).toNat = 0 := by have := (b.evalBitVec σ).isLt; omega
    have hr0 : (LitWord.evalBitVec σ (Fin.elim0 : LitWord 0)).toNat = 0 := by
      have := (LitWord.evalBitVec σ (Fin.elim0 : LitWord 0)).isLt; omega
    simp [emitRippleAdd, ha0, hb0, hr0]
  | k + 1, st, hwf, a, b, cin, ha, hb, hcin => by
    obtain ⟨e1, h1, hs0_w, hc1_w, h1e, h1v, h1c⟩ :=
      emitFullAdder_spec hwf (ha.lit_lt 0) (hb.lit_lt 0) hcin
    set r1 := emitFullAdder st (a 0) (b 0) cin
    have hwf1 := h1.wellFormed hwf
    have haHi : a.tail.WellFormed r1.2.numVars := ha.tail.mono h1.numVars_le
    have hbHi : b.tail.WellFormed r1.2.numVars := hb.tail.mono h1.numVars_le
    obtain ⟨e2, h2, hsHi_w, hcout_w, h2e, h2v, h2c⟩ := emitRippleAdd_spec hwf1 haHi hbHi hc1_w
    set r2 := emitRippleAdd r1.2 a.tail b.tail r1.1.2
    have hres_eq : emitRippleAdd st a b cin = ((LitWord.cons r1.1.1 r2.1.1, r2.1.2), r2.2) := rfl
    refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h1.trans h2
    · rw [hres_eq]
      exact LitWord.WellFormed.cons (lt_of_lt_of_le hs0_w h2.numVars_le) hsHi_w
    · rw [hres_eq]; exact hcout_w
    · intro σ
      rw [hres_eq]
      dsimp only
      rw [evalBitVec_cons, bitvec_toNat_split_lsb a σ, bitvec_toNat_split_lsb b σ]
      have hs0_eq : r1.1.1.eval (e2 (e1 σ)) = r1.1.1.eval (e1 σ) := by
        simp only [Literal.eval, h2.ext_agree _ r1.1.1.1 hs0_w]
      have hfa : (r1.1.1.eval (e1 σ)).toNat + 2 * (r1.1.2.eval (e1 σ)).toNat =
          ((a 0).eval σ).toNat + ((b 0).eval σ).toNat + (cin.eval σ).toNat := by
        obtain ⟨hs, hc⟩ := h1e σ
        rw [hs, hc]
        exact Cslib.Circuits.Boolean.toNat_xor_add_two_mul_toNat_maj3 _ _ _
      have haHi_eq : a.tail.evalBitVec (e1 σ) = a.tail.evalBitVec σ :=
        LitWord.evalBitVec_congr ha.tail (fun v hv => h1.ext_agree σ v hv)
      have hbHi_eq : b.tail.evalBitVec (e1 σ) = b.tail.evalBitVec σ :=
        LitWord.evalBitVec_congr hb.tail (fun v hv => h1.ext_agree σ v hv)
      have hrec := h2e (e1 σ)
      rw [haHi_eq, hbHi_eq] at hrec
      rw [hs0_eq, pow_succ', mul_assoc]
      omega
    · rw [hres_eq]; dsimp only; omega
    · rw [hres_eq]; dsimp only; omega

/-- **`L₁.sum_with(L₂)` (`main.tex:265`)**: transforms two `m`-bit two's-complement integers
to their `m`-bit sum (ignoring overflow) using 1 half adder and `m - 1` full adders. -/
def emitSumWith : ∀ {m : ℕ}, SatCnf → LitWord m → LitWord m → LitWord m × SatCnf
  | 0, st, _, _ => (Fin.elim0, st)
  | _ + 1, st, a, b =>
    let ((s0, c1), st1) := emitHalfAdder st (a 0) (b 0)
    let ((sHi, _), st2) := emitRippleAdd st1 a.tail b.tail c1
    (LitWord.cons s0 sHi, st2)

/-- Specification of `emitSumWith`: exact `BitVec m` addition (`a + b`), `ValidStep`,
`≤ 11m` vars, `≤ 33m` clauses (`main.tex:265`). -/
theorem emitSumWith_spec {m : ℕ} {st : SatCnf} (hwf : st.WellFormed) {a b : LitWord m}
    (ha : a.WellFormed st.numVars) (hb : b.WellFormed st.numVars) :
    let res := emitSumWith st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = a.evalBitVec σ + b.evalBitVec σ) ∧
      res.2.numVars ≤ st.numVars + 11 * m ∧
      res.2.clauses.length ≤ st.clauses.length + 33 * m := by
  cases m with
  | zero =>
    refine ⟨id, ValidStep.refl st, LitWord.WellFormed.elim0 st.numVars, fun σ => ?_,
      by simp [emitSumWith], by simp [emitSumWith]⟩
    apply BitVec.eq_of_toNat_eq
    have h1 := ((emitSumWith st a b).1.evalBitVec σ).isLt
    have h2 := (a.evalBitVec σ + b.evalBitVec σ).isLt
    omega
  | succ k =>
    obtain ⟨e1, h1, hs0_w, hc1_w, h1e, h1v, h1c⟩ :=
      emitHalfAdder_spec hwf (ha.lit_lt 0) (hb.lit_lt 0)
    set r1 := emitHalfAdder st (a 0) (b 0)
    have hwf1 := h1.wellFormed hwf
    have haHi : a.tail.WellFormed r1.2.numVars := ha.tail.mono h1.numVars_le
    have hbHi : b.tail.WellFormed r1.2.numVars := hb.tail.mono h1.numVars_le
    obtain ⟨e2, h2, hsHi_w, _, h2e, h2v, h2c⟩ := emitRippleAdd_spec hwf1 haHi hbHi hc1_w
    set r2 := emitRippleAdd r1.2 a.tail b.tail r1.1.2
    have hres_eq : emitSumWith st a b = (LitWord.cons r1.1.1 r2.1.1, r2.2) := rfl
    refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h1.trans h2
    · rw [hres_eq]
      exact LitWord.WellFormed.cons (lt_of_lt_of_le hs0_w h2.numVars_le) hsHi_w
    · intro σ
      rw [hres_eq]
      dsimp only
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      have hs0_eq : r1.1.1.eval (e2 (e1 σ)) = r1.1.1.eval (e1 σ) := by
        simp only [Literal.eval, h2.ext_agree _ r1.1.1.1 hs0_w]
      have hha : (r1.1.1.eval (e1 σ)).toNat + 2 * (r1.1.2.eval (e1 σ)).toNat =
          ((a 0).eval σ).toNat + ((b 0).eval σ).toNat := by
        obtain ⟨hs, hc⟩ := h1e σ
        rw [hs, hc]
        cases (a 0).eval σ <;> cases (b 0).eval σ <;> decide
      have haHi_eq : a.tail.evalBitVec (e1 σ) = a.tail.evalBitVec σ :=
        LitWord.evalBitVec_congr ha.tail (fun v hv => h1.ext_agree σ v hv)
      have hbHi_eq : b.tail.evalBitVec (e1 σ) = b.tail.evalBitVec σ :=
        LitWord.evalBitVec_congr hb.tail (fun v hv => h1.ext_agree σ v hv)
      have hrec := h2e (e1 σ)
      rw [haHi_eq, hbHi_eq] at hrec
      have htot : (a.evalBitVec σ).toNat + (b.evalBitVec σ).toNat =
          ((LitWord.cons r1.1.1 r2.1.1).evalBitVec (e2 (e1 σ))).toNat +
            2 ^ (k + 1) * (r2.1.2.eval (e2 (e1 σ))).toNat := by
        rw [evalBitVec_cons, bitvec_toNat_split_lsb a σ, bitvec_toNat_split_lsb b σ,
          hs0_eq, pow_succ', mul_assoc]
        omega
      have hlt := ((LitWord.cons r1.1.1 r2.1.1).evalBitVec (e2 (e1 σ))).isLt
      rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rw [hres_eq]; dsimp only; omega
    · rw [hres_eq]; dsimp only; omega

/-- Difference `a - b` constructed via `sum_with` and `negation` (`main.tex:269`). -/
def emitSubWith {m : ℕ} (st : SatCnf) (a b : LitWord m) : LitWord m × SatCnf :=
  let (nb, st1) := emitNegation st b
  emitSumWith st1 a nb

/-- Specification of `emitSubWith`: exact `BitVec m` difference (`a - b`), `ValidStep`,
`≤ 15m + 1` vars, `≤ 45m + 1` clauses (`main.tex:269`). -/
theorem emitSubWith_spec {m : ℕ} {st : SatCnf} (hwf : st.WellFormed) {a b : LitWord m}
    (ha : a.WellFormed st.numVars) (hb : b.WellFormed st.numVars) :
    let res := emitSubWith st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = a.evalBitVec σ - b.evalBitVec σ) ∧
      res.2.numVars ≤ st.numVars + 15 * m + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 45 * m + 1 := by
  obtain ⟨e1, h1, hnb_w, hnb_e, h1v, h1c⟩ := emitNegation_spec hwf hb
  set r1 := emitNegation st b
  have hwf1 := h1.wellFormed hwf
  obtain ⟨e2, h2, hres_w, hres_e, h2v, h2c⟩ := emitSumWith_spec hwf1 (ha.mono h1.numVars_le) hnb_w
  set r2 := emitSumWith r1.2 a r1.1
  have hres_eq : emitSubWith st a b = r2 := rfl
  refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h1.trans h2
  · rw [hres_eq]; exact hres_w
  · intro σ
    rw [hres_eq, hres_e (e1 σ), hnb_e σ,
      LitWord.evalBitVec_congr ha (fun v hv => h1.ext_agree σ v hv), ← BitVec.sub_eq_add_neg]
  · rw [hres_eq]; omega
  · rw [hres_eq]; omega

/-! ### Word Multiplexer, Masking, Zero-Extension, and Left-Shift -/

/-- Bitwise multiplexer `if sel then t else f` on `m`-bit literal words. -/
def emitMuxWord : ∀ {m : ℕ}, SatCnf → Literal ℕ → LitWord m → LitWord m → LitWord m × SatCnf
  | 0, st, _, _, _ => (Fin.elim0, st)
  | _ + 1, st, sel, t, f =>
    let (b0, st1) := emitMux st sel (t 0) (f 0)
    let (bHi, st2) := emitMuxWord st1 sel t.tail f.tail
    (LitWord.cons b0 bHi, st2)

/-- Specification of `emitMuxWord`: `ValidStep`, exact word selection, `+3m` vars,
`≤ +9m` clauses. -/
theorem emitMuxWord_spec : ∀ {m : ℕ} {st : SatCnf}, st.WellFormed →
    ∀ {sel : Literal ℕ} {t f : LitWord m},
    sel.1 < st.numVars → t.WellFormed st.numVars → f.WellFormed st.numVars →
    let res := emitMuxWord st sel t f
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = if sel.eval σ then t.evalBitVec σ else f.evalBitVec σ) ∧
      res.2.numVars = st.numVars + 3 * m ∧
      res.2.clauses.length ≤ st.clauses.length + 9 * m
  | 0, st, _, sel, t, f, _, _, _ => by
    refine ⟨id, ValidStep.refl st, LitWord.WellFormed.elim0 st.numVars, fun σ => ?_,
      by simp [emitMuxWord], by simp [emitMuxWord]⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; omega
  | k + 1, st, hwf, sel, t, f, hsel, ht, hf => by
    obtain ⟨e1, h1, hb0_w, hb0_e, h1v, h1c⟩ := emitMux_spec hwf hsel (ht.lit_lt 0) (hf.lit_lt 0)
    set r1 := emitMux st sel (t 0) (f 0)
    have hwf1 := h1.wellFormed hwf
    obtain ⟨e2, h2, hbHi_w, hbHi_e, h2v, h2c⟩ := emitMuxWord_spec hwf1
      (lt_of_lt_of_le hsel h1.numVars_le) (ht.tail.mono h1.numVars_le) (hf.tail.mono h1.numVars_le)
    set r2 := emitMuxWord r1.2 sel t.tail f.tail
    have hres_eq : emitMuxWord st sel t f = (LitWord.cons r1.1 r2.1, r2.2) := rfl
    refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h1.trans h2
    · rw [hres_eq]
      exact LitWord.WellFormed.cons (lt_of_lt_of_le hb0_w h2.numVars_le) hbHi_w
    · intro σ
      rw [hres_eq]
      dsimp only
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [LitWord.getLsbD_evalBitVec _ (LitWord.cons r1.1 r2.1) ⟨i, hi⟩]
      have hsel1 : sel.eval (e1 σ) = sel.eval σ := by
        simp only [Literal.eval, h1.ext_agree _ sel.1 hsel]
      cases i with
      | zero =>
        have h0 : (⟨0, hi⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, LitWord.cons_zero]
        have hb0_eq : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
          simp only [Literal.eval, h2.ext_agree _ r1.1.1 hb0_w]
        rw [hb0_eq, hb0_e σ]
        cases sel.eval σ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (LitWord.getLsbD_evalBitVec σ f 0).symm
        · simp only [↓reduceIte]
          exact (LitWord.getLsbD_evalBitVec σ t 0).symm
      | succ j =>
        have hs : (⟨j + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨j, by omega⟩ := rfl
        rw [hs, LitWord.cons_succ]
        have hstep := congrArg (fun bv : BitVec k => bv.getLsbD j) (hbHi_e (e1 σ))
        rw [LitWord.getLsbD_evalBitVec (e2 (e1 σ)) r2.1 ⟨j, by omega⟩, hsel1] at hstep
        rw [hstep]
        have ht1 := LitWord.evalBitVec_congr ht.tail (fun v hv => h1.ext_agree σ v hv)
        have hf1 := LitWord.evalBitVec_congr hf.tail (fun v hv => h1.ext_agree σ v hv)
        rw [ht1, hf1]
        cases sel.eval σ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [LitWord.getLsbD_evalBitVec σ f.tail ⟨j, by omega⟩, LitWord.tail_apply,
            LitWord.getLsbD_evalBitVec σ f ⟨j + 1, hi⟩]
          rfl
        · simp only [↓reduceIte]
          rw [LitWord.getLsbD_evalBitVec σ t.tail ⟨j, by omega⟩, LitWord.tail_apply,
            LitWord.getLsbD_evalBitVec σ t ⟨j + 1, hi⟩]
          rfl
    · rw [hres_eq]; dsimp only; omega
    · rw [hres_eq]; dsimp only; omega

/-- Mask an `m`-bit word by a Boolean literal: `if flag then w else 0`. -/
def emitMaskWord : ∀ {m : ℕ}, SatCnf → Literal ℕ → LitWord m → LitWord m × SatCnf
  | 0, st, _, _ => (Fin.elim0, st)
  | _ + 1, st, flag, w =>
    let (b0, st1) := emitAnd st flag (w 0)
    let (bHi, st2) := emitMaskWord st1 flag w.tail
    (LitWord.cons b0 bHi, st2)

/-- Specification of `emitMaskWord`: `ValidStep`, `if flag then w else 0`, `+m` vars,
`≤ +3m` clauses. -/
theorem emitMaskWord_spec : ∀ {m : ℕ} {st : SatCnf}, st.WellFormed →
    ∀ {flag : Literal ℕ} {w : LitWord m},
    flag.1 < st.numVars → w.WellFormed st.numVars →
    let res := emitMaskWord st flag w
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = if flag.eval σ then w.evalBitVec σ else 0) ∧
      res.2.numVars = st.numVars + m ∧
      res.2.clauses.length ≤ st.clauses.length + 3 * m
  | 0, st, _, _, _, _, _ => by
    refine ⟨id, ValidStep.refl st, LitWord.WellFormed.elim0 st.numVars, fun σ => ?_,
      by simp [emitMaskWord], by simp [emitMaskWord]⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi; omega
  | k + 1, st, hwf, flag, w, hflag, hw => by
    obtain ⟨e1, h1, hb0_w, hb0_e, h1v, h1c⟩ := emitAnd_spec hwf hflag (hw.lit_lt 0)
    set r1 := emitAnd st flag (w 0)
    have hwf1 := h1.wellFormed hwf
    obtain ⟨e2, h2, hbHi_w, hbHi_e, h2v, h2c⟩ := emitMaskWord_spec hwf1
      (lt_of_lt_of_le hflag h1.numVars_le) (hw.tail.mono h1.numVars_le)
    set r2 := emitMaskWord r1.2 flag w.tail
    have hres_eq : emitMaskWord st flag w = (LitWord.cons r1.1 r2.1, r2.2) := rfl
    refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h1.trans h2
    · rw [hres_eq]
      exact LitWord.WellFormed.cons (lt_of_lt_of_le hb0_w h2.numVars_le) hbHi_w
    · intro σ
      rw [hres_eq]
      dsimp only
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [LitWord.getLsbD_evalBitVec _ (LitWord.cons r1.1 r2.1) ⟨i, hi⟩]
      have hflag1 : flag.eval (e1 σ) = flag.eval σ := by
        simp only [Literal.eval, h1.ext_agree _ flag.1 hflag]
      cases i with
      | zero =>
        have h0 : (⟨0, hi⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, LitWord.cons_zero]
        have hb0_eq : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
          simp only [Literal.eval, h2.ext_agree _ r1.1.1 hb0_w]
        rw [hb0_eq, hb0_e σ]
        cases flag.eval σ
        · simp
        · simp only [Bool.true_and, ↓reduceIte]
          exact (LitWord.getLsbD_evalBitVec σ w 0).symm
      | succ j =>
        have hs : (⟨j + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨j, by omega⟩ := rfl
        rw [hs, LitWord.cons_succ]
        have hstep := congrArg (fun bv : BitVec k => bv.getLsbD j) (hbHi_e (e1 σ))
        rw [LitWord.getLsbD_evalBitVec (e2 (e1 σ)) r2.1 ⟨j, by omega⟩, hflag1] at hstep
        rw [hstep]
        have hw1 := LitWord.evalBitVec_congr hw.tail (fun v hv => h1.ext_agree σ v hv)
        rw [hw1]
        cases flag.eval σ
        · simp
        · simp only [↓reduceIte]
          rw [LitWord.getLsbD_evalBitVec σ w.tail ⟨j, by omega⟩, LitWord.tail_apply,
            LitWord.getLsbD_evalBitVec σ w ⟨j + 1, hi⟩]
          rfl
    · rw [hres_eq]; dsimp only; omega
    · rw [hres_eq]; dsimp only; omega

/-- Zero-extend an `m`-bit word to width `m'` using a single shared `false` constant literal. -/
def emitZeroExtend {m : ℕ} (st : SatCnf) (w : LitWord m) (m' : ℕ) : LitWord m' × SatCnf :=
  let (z0, st1) := emitConst st false
  (fun i => if h : i.val < m then w ⟨i.val, h⟩ else z0, st1)

/-- Specification of `emitZeroExtend`: `ValidStep`, exact `BitVec.setWidth m'`, `+1` var,
`≤ +1` clause. -/
theorem emitZeroExtend_spec {m : ℕ} {st : SatCnf} (hwf : st.WellFormed) {w : LitWord m}
    (hw : w.WellFormed st.numVars) (m' : ℕ) :
    let res := emitZeroExtend st w m'
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = (w.evalBitVec σ).setWidth m') ∧
      res.2.numVars = st.numVars + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 1 := by
  obtain ⟨e1, h1, hz_w, hz_e, h1v, h1c⟩ := emitConst_spec hwf false
  set r1 := emitConst st false
  refine ⟨e1, h1, ?_, ?_, h1v, h1c⟩
  · apply LitWord.WellFormed.mk
    intro i
    dsimp only [emitZeroExtend]
    split
    · exact lt_of_lt_of_le (hw.lit_lt _) h1.numVars_le
    · exact hz_w
  · intro σ
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec (e1 σ) (emitZeroExtend st w m').1 ⟨i, hi⟩,
      BitVec.getLsbD_setWidth]
    simp only [emitZeroExtend, hi, decide_true, Bool.true_and]
    split
    · rename_i hlt
      rw [← LitWord.getLsbD_evalBitVec (e1 σ) w ⟨i, hlt⟩,
        LitWord.evalBitVec_congr hw (fun v hv => h1.ext_agree σ v hv)]
    · rename_i hge
      rw [hz_e σ]
      exact (BitVec.getLsbD_of_ge (w.evalBitVec σ) i (by omega)).symm

/-- Shift an `m`-bit word left by `k` bits using a single shared `false` constant literal. -/
def emitShiftLeft {m : ℕ} (st : SatCnf) (w : LitWord m) (k : ℕ) : LitWord m × SatCnf :=
  let (z0, st1) := emitConst st false
  (fun i => if h : k ≤ i.val then w ⟨i.val - k, by omega⟩ else z0, st1)

/-- Specification of `emitShiftLeft`: `ValidStep`, exact `<<< k`, `+1` var, `≤ +1` clause. -/
theorem emitShiftLeft_spec {m : ℕ} {st : SatCnf} (hwf : st.WellFormed) {w : LitWord m}
    (hw : w.WellFormed st.numVars) (k : ℕ) :
    let res := emitShiftLeft st w k
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) = w.evalBitVec σ <<< k) ∧
      res.2.numVars = st.numVars + 1 ∧
      res.2.clauses.length ≤ st.clauses.length + 1 := by
  obtain ⟨e1, h1, hz_w, hz_e, h1v, h1c⟩ := emitConst_spec hwf false
  set r1 := emitConst st false
  refine ⟨e1, h1, ?_, ?_, h1v, h1c⟩
  · apply LitWord.WellFormed.mk
    intro i
    dsimp only [emitShiftLeft]
    split
    · exact lt_of_lt_of_le (hw.lit_lt _) h1.numVars_le
    · exact hz_w
  · intro σ
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec (e1 σ) (emitShiftLeft st w k).1 ⟨i, hi⟩,
      BitVec.getLsbD_shiftLeft]
    simp only [emitShiftLeft, hi, decide_true, Bool.true_and]
    split
    · rename_i hge
      have hnotlt : ¬ (i < k) := by omega
      simp only [hnotlt, decide_false, Bool.not_false, Bool.true_and]
      rw [← LitWord.getLsbD_evalBitVec (e1 σ) w ⟨i - k, by omega⟩,
        LitWord.evalBitVec_congr hw (fun v hv => h1.ext_agree σ v hv)]
    · rename_i hlt
      have hlt' : i < k := by omega
      simp only [hlt', decide_true, Bool.not_true, Bool.false_and]
      exact hz_e σ

/-! ### Recursive `2^k`-Bit Karatsuba Multiplier (`main.tex:235-247, 266-272`) -/

/-- `pow2 k = 2^k` defined via doubling so `pow2 (k + 1) = pow2 k + pow2 k` definitionally. -/
def pow2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => pow2 k + pow2 k

/-- `pow2 k` equals `2 ^ k`. -/
@[simp]
theorem pow2_eq (k : ℕ) : pow2 k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow2, ih, pow_succ]
    omega

/-- `pow2 k` is always at least `1`. -/
theorem one_le_pow2 (k : ℕ) : 1 ≤ pow2 k := by
  rw [pow2_eq]
  exact Nat.one_le_two_pow

/-- Low `n` bits of a `2n`-bit literal word (zero variables added). -/
def LitWord.loHalf {n : ℕ} (w : LitWord (n + n)) : LitWord n :=
  fun i => w ⟨i.val, by omega⟩

/-- High `n` bits of a `2n`-bit literal word (zero variables added). -/
def LitWord.hiHalf {n : ℕ} (w : LitWord (n + n)) : LitWord n :=
  fun i => w ⟨n + i.val, by omega⟩

/-- `loHalf` preserves well-formedness. -/
theorem LitWord.wellFormed_loHalf {n m : ℕ} {w : LitWord (n + n)} (hw : w.WellFormed m) :
    w.loHalf.WellFormed m :=
  LitWord.WellFormed.mk fun i => hw.lit_lt ⟨i.val, by omega⟩

/-- `hiHalf` preserves well-formedness. -/
theorem LitWord.wellFormed_hiHalf {n m : ℕ} {w : LitWord (n + n)} (hw : w.WellFormed m) :
    w.hiHalf.WellFormed m :=
  LitWord.WellFormed.mk fun i => hw.lit_lt ⟨n + i.val, by omega⟩

/-- `loHalf` evaluates to `setWidth n`. -/
theorem LitWord.evalBitVec_loHalf {n : ℕ} (σ : ℕ → Bool) (w : LitWord (n + n)) :
    w.loHalf.evalBitVec σ = (w.evalBitVec σ).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [LitWord.getLsbD_evalBitVec σ w.loHalf ⟨i, hi⟩, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, LitWord.loHalf]
  exact (LitWord.getLsbD_evalBitVec σ w ⟨i, by omega⟩).symm

/-- `hiHalf` evaluates to `(w >>> n).setWidth n`. -/
theorem LitWord.evalBitVec_hiHalf {n : ℕ} (σ : ℕ → Bool) (w : LitWord (n + n)) :
    w.hiHalf.evalBitVec σ = ((w.evalBitVec σ) >>> n).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [LitWord.getLsbD_evalBitVec σ w.hiHalf ⟨i, hi⟩, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, LitWord.hiHalf]
  exact (LitWord.getLsbD_evalBitVec σ w ⟨n + i, by omega⟩).symm

/-- Compute the sign bit `s = (a < b)` and unsigned magnitude `|a - b|` of two `n`-bit words via
`sum_with`, `negation`, and `mux` (`main.tex:269-270`). -/
def emitAbsDiffSign {n : ℕ} (st : SatCnf) (a b : LitWord n) :
    (Literal ℕ × LitWord n) × SatCnf :=
  let (aExt, st1) := emitZeroExtend st a (n + 1)
  let (bExt, st2) := emitZeroExtend st1 b (n + 1)
  let (diffExt, st3) := emitSubWith st2 aExt bExt
  let s := diffExt ⟨n, by omega⟩
  let (d, st4) := emitSubWith st3 a b
  let (negD, st5) := emitNegation st4 d
  let (absD, st6) := emitMuxWord st5 s negD d
  ((s, absD), st6)

/-- Specification of `emitAbsDiffSign`: returns sign bit
`s = (a.setWidth (n + 1) - b.setWidth (n + 1)).msb` and magnitude
`if s then -(a - b) else (a - b)`, adding `≤ 37n + 20` vars and `≤ 111n + 50` clauses. -/
theorem emitAbsDiffSign_spec {n : ℕ} {st : SatCnf} (hwf : st.WellFormed)
    {a b : LitWord n} (ha : a.WellFormed st.numVars) (hb : b.WellFormed st.numVars) :
    let res := emitAbsDiffSign st a b
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.1.1 < res.2.numVars ∧ res.1.2.WellFormed res.2.numVars ∧
      (∀ σ,
        let s := ((a.evalBitVec σ).setWidth (n + 1) - (b.evalBitVec σ).setWidth (n + 1)).msb
        res.1.1.eval (ext σ) = s ∧
        res.1.2.evalBitVec (ext σ) =
          if s then -(a.evalBitVec σ - b.evalBitVec σ) else a.evalBitVec σ - b.evalBitVec σ) ∧
      res.2.numVars ≤ st.numVars + 37 * n + 20 ∧
      res.2.clauses.length ≤ st.clauses.length + 111 * n + 50 := by
  obtain ⟨e1, h1, hw1, he1, hv1, hc1⟩ := emitZeroExtend_spec hwf ha (n + 1)
  set r1 := emitZeroExtend st a (n + 1)
  obtain ⟨e2, h2, hw2, he2, hv2, hc2⟩ :=
    emitZeroExtend_spec (h1.wellFormed hwf) (hb.mono h1.numVars_le) (n + 1)
  set r2 := emitZeroExtend r1.2 b (n + 1)
  have h12 := h1.trans h2
  obtain ⟨e3, h3, hw3, he3, hv3, hc3⟩ :=
    emitSubWith_spec (h12.wellFormed hwf) (hw1.mono h2.numVars_le) hw2
  set r3 := emitSubWith r2.2 r1.1 r2.1
  have h13 := h12.trans h3
  let sLit := r3.1 ⟨n, by omega⟩
  have hs_w : sLit.1 < r3.2.numVars := hw3.lit_lt ⟨n, by omega⟩
  obtain ⟨e4, h4, hw4, he4, hv4, hc4⟩ :=
    emitSubWith_spec (h13.wellFormed hwf) (ha.mono h13.numVars_le) (hb.mono h13.numVars_le)
  set r4 := emitSubWith r3.2 a b
  have h14 := h13.trans h4
  obtain ⟨e5, h5, hw5, he5, hv5, hc5⟩ := emitNegation_spec (h14.wellFormed hwf) hw4
  set r5 := emitNegation r4.2 r4.1
  have h15 := h14.trans h5
  obtain ⟨e6, h6, hw6, he6, hv6, hc6⟩ := emitMuxWord_spec (h15.wellFormed hwf)
    (lt_of_lt_of_le hs_w (h4.trans h5).numVars_le) hw5 (hw4.mono h5.numVars_le)
  set r6 := emitMuxWord r5.2 sLit r5.1 r4.1
  have h16 := h15.trans h6
  have hres_eq : emitAbsDiffSign st a b = ((sLit, r6.1), r6.2) := rfl
  refine ⟨fun σ => e6 (e5 (e4 (e3 (e2 (e1 σ))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h16
  · rw [hres_eq]; exact lt_of_lt_of_le hs_w ((h4.trans h5).trans h6).numVars_le
  · rw [hres_eq]; exact hw6
  · intro σ
    rw [hres_eq]
    dsimp only
    let σ1 := e1 σ; let σ2 := e2 σ1; let σ3 := e3 σ2; let σ4 := e4 σ3; let σ5 := e5 σ4
    have hv_r1 : r1.1.evalBitVec σ1 = (a.evalBitVec σ).setWidth (n + 1) := he1 σ
    have hv_r2 : r2.1.evalBitVec σ2 = (b.evalBitVec σ).setWidth (n + 1) := by
      rw [he2 σ1, LitWord.evalBitVec_congr hb (fun x hx => h1.ext_agree σ x hx)]
    have hv_r3 : r3.1.evalBitVec σ3 =
        (a.evalBitVec σ).setWidth (n + 1) - (b.evalBitVec σ).setWidth (n + 1) := by
      rw [he3 σ2, LitWord.evalBitVec_congr hw1 (fun x hx => h2.ext_agree σ1 x hx), hv_r1, hv_r2]
    have hv_s3 : sLit.eval σ3 =
        ((a.evalBitVec σ).setWidth (n + 1) - (b.evalBitVec σ).setWidth (n + 1)).msb := by
      have hmsb := LitWord.msb_evalBitVec (by omega : 1 ≤ n + 1) σ3 r3.1
      rw [hv_r3] at hmsb
      simpa [sLit] using hmsb.symm
    have hs_5 : sLit.eval σ5 = sLit.eval σ3 :=
      eval_lit_of_agree ((h4.trans h5).ext_agree σ3 sLit.1 hs_w)
    have hs_6 : sLit.eval (e6 σ5) = sLit.eval σ3 :=
      eval_lit_of_agree (((h4.trans h5).trans h6).ext_agree σ3 sLit.1 hs_w)
    have hv_r4 : r4.1.evalBitVec σ4 = a.evalBitVec σ - b.evalBitVec σ := by
      rw [he4 σ3, LitWord.evalBitVec_congr ha (fun x hx => h13.ext_agree σ x hx),
        LitWord.evalBitVec_congr hb (fun x hx => h13.ext_agree σ x hx)]
    have hv_r5 : r5.1.evalBitVec σ5 = -(a.evalBitVec σ - b.evalBitVec σ) := by
      rw [he5 σ4, hv_r4]
    constructor
    · rw [hs_6, hv_s3]
    · rw [he6 σ5, hs_5, hv_s3, hv_r5,
        LitWord.evalBitVec_congr hw4 (fun x hx => h5.ext_agree σ4 x hx), hv_r4]
  · rw [hres_eq]; dsimp only; omega
  · rw [hres_eq]; dsimp only; omega

/-- Recombine the three `2n`-bit Karatsuba subproducts `(p1, p0, pm)` and inner-product sign
`signMid` into the `4n`-bit sum of repaired Equation (1) (`main.tex:245, 266-272`). -/
def emitKaratsubaCombine (n : ℕ) (st : SatCnf)
    (p1 p0 pm : LitWord (n + n)) (signMid : Literal ℕ) :
    LitWord ((n + n) + (n + n)) × SatCnf :=
  let W := (n + n) + (n + n)
  let (p1W, st1) := emitZeroExtend st p1 W
  let (p0W, st2) := emitZeroExtend st1 p0 W
  let (pmW, st3) := emitZeroExtend st2 pm W
  let (negPmW, st4) := emitNegation st3 pmW
  let (mid, st5) := emitMuxWord st4 signMid negPmW pmW
  let (t1, st6) := emitShiftLeft st5 p1W (n + n)
  let (t2, st7) := emitShiftLeft st6 p1W n
  let (t3, st8) := emitShiftLeft st7 mid n
  let (t4, st9) := emitShiftLeft st8 p0W n
  let (s1, st10) := emitSumWith st9 t1 t2
  let (s2, st11) := emitSumWith st10 s1 t3
  let (s3, st12) := emitSumWith st11 s2 t4
  emitSumWith st12 s3 p0W

/-- Specification of `emitKaratsubaCombine`: evaluates the exact `4n`-bit repaired Karatsuba
recombination, adding `≤ 204n + 8` vars and `≤ 612n + 8` clauses. -/
theorem emitKaratsubaCombine_spec (n : ℕ) {st : SatCnf} (hwf : st.WellFormed)
    {p1 p0 pm : LitWord (n + n)} {signMid : Literal ℕ}
    (hp1 : p1.WellFormed st.numVars) (hp0 : p0.WellFormed st.numVars)
    (hpm : pm.WellFormed st.numVars) (hsign : signMid.1 < st.numVars) :
    let res := emitKaratsubaCombine n st p1 p0 pm signMid
    let W := (n + n) + (n + n)
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ,
        let mid : BitVec W :=
          if signMid.eval σ then -((pm.evalBitVec σ).setWidth W) else (pm.evalBitVec σ).setWidth W
        res.1.evalBitVec (ext σ) =
          ((p1.evalBitVec σ).setWidth W <<< (n + n)) +
          ((p1.evalBitVec σ).setWidth W <<< n) +
          (mid <<< n) +
          ((p0.evalBitVec σ).setWidth W <<< n) +
          (p0.evalBitVec σ).setWidth W) ∧
      res.2.numVars ≤ st.numVars + 204 * n + 8 ∧
      res.2.clauses.length ≤ st.clauses.length + 612 * n + 8 := by
  let W := (n + n) + (n + n)
  obtain ⟨e1, h1, hw1, he1, hv1, hc1⟩ := emitZeroExtend_spec hwf hp1 W
  set r1 := emitZeroExtend st p1 W
  obtain ⟨e2, h2, hw2, he2, hv2, hc2⟩ :=
    emitZeroExtend_spec (h1.wellFormed hwf) (hp0.mono h1.numVars_le) W
  set r2 := emitZeroExtend r1.2 p0 W
  have h12 := h1.trans h2
  obtain ⟨e3, h3, hw3, he3, hv3, hc3⟩ :=
    emitZeroExtend_spec (h12.wellFormed hwf) (hpm.mono h12.numVars_le) W
  set r3 := emitZeroExtend r2.2 pm W
  have h13 := h12.trans h3
  obtain ⟨e4, h4, hw4, he4, hv4, hc4⟩ := emitNegation_spec (h13.wellFormed hwf) hw3
  set r4 := emitNegation r3.2 r3.1
  have h14 := h13.trans h4
  obtain ⟨e5, h5, hw5, he5, hv5, hc5⟩ := emitMuxWord_spec (h14.wellFormed hwf)
    (lt_of_lt_of_le hsign h14.numVars_le) hw4 (hw3.mono h4.numVars_le)
  set r5 := emitMuxWord r4.2 signMid r4.1 r3.1
  have h15 := h14.trans h5
  obtain ⟨e6, h6, hw6, he6, hv6, hc6⟩ := emitShiftLeft_spec (h15.wellFormed hwf)
    (hw1.mono (((h2.trans h3).trans h4).trans h5).numVars_le) (n + n)
  set r6 := emitShiftLeft r5.2 r1.1 (n + n)
  have h16 := h15.trans h6
  obtain ⟨e7, h7, hw7, he7, hv7, hc7⟩ := emitShiftLeft_spec (h16.wellFormed hwf)
    (hw1.mono ((((h2.trans h3).trans h4).trans h5).trans h6).numVars_le) n
  set r7 := emitShiftLeft r6.2 r1.1 n
  have h17 := h16.trans h7
  obtain ⟨e8, h8, hw8, he8, hv8, hc8⟩ := emitShiftLeft_spec (h17.wellFormed hwf)
    (hw5.mono (h6.trans h7).numVars_le) n
  set r8 := emitShiftLeft r7.2 r5.1 n
  have h18 := h17.trans h8
  obtain ⟨e9, h9, hw9, he9, hv9, hc9⟩ := emitShiftLeft_spec (h18.wellFormed hwf)
    (hw2.mono (((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).numVars_le) n
  set r9 := emitShiftLeft r8.2 r2.1 n
  have h19 := h18.trans h9
  obtain ⟨e10, h10, hw10, he10, hv10, hc10⟩ := emitSumWith_spec (h19.wellFormed hwf)
    (hw6.mono ((h7.trans h8).trans h9).numVars_le) (hw7.mono (h8.trans h9).numVars_le)
  set r10 := emitSumWith r9.2 r6.1 r7.1
  have h110 := h19.trans h10
  obtain ⟨e11, h11, hw11, he11, hv11, hc11⟩ := emitSumWith_spec (h110.wellFormed hwf)
    hw10 (hw8.mono (h9.trans h10).numVars_le)
  set r11 := emitSumWith r10.2 r10.1 r8.1
  have h111 := h110.trans h11
  obtain ⟨e12, h12s, hw12, he12, hv12, hc12⟩ := emitSumWith_spec (h111.wellFormed hwf)
    hw11 (hw9.mono (h10.trans h11).numVars_le)
  set r12 := emitSumWith r11.2 r11.1 r9.1
  have h112 := h111.trans h12s
  obtain ⟨e13, h13s, hw13, he13, hv13, hc13⟩ := emitSumWith_spec (h112.wellFormed hwf)
    hw12 (hw2.mono
      ((((((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans
        h10).trans (h11.trans h12s)).numVars_le)
  set r13 := emitSumWith r12.2 r12.1 r2.1
  have h113 := h112.trans h13s
  have hres_eq : emitKaratsubaCombine n st p1 p0 pm signMid = r13 := rfl
  let ext : (ℕ → Bool) → (ℕ → Bool) := fun σ =>
    e13 (e12 (e11 (e10 (e9 (e8 (e7 (e6 (e5 (e4 (e3 (e2 (e1 σ))))))))))))
  refine ⟨ext, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h113
  · rw [hres_eq]; exact hw13
  · intro σ
    rw [hres_eq]
    let σ1 := e1 σ; let σ2 := e2 σ1; let σ3 := e3 σ2; let σ4 := e4 σ3
    let σ5 := e5 σ4; let σ6 := e6 σ5; let σ7 := e7 σ6; let σ8 := e8 σ7
    let σ9 := e9 σ8; let σ10 := e10 σ9; let σ11 := e11 σ10; let σ12 := e12 σ11
    have hv_r1 : r1.1.evalBitVec σ1 = (p1.evalBitVec σ).setWidth W := he1 σ
    have hv_r2 : r2.1.evalBitVec σ2 = (p0.evalBitVec σ).setWidth W := by
      rw [he2 σ1, LitWord.evalBitVec_congr hp0 (fun x hx => h1.ext_agree σ x hx)]
    have hv_r3 : r3.1.evalBitVec σ3 = (pm.evalBitVec σ).setWidth W := by
      rw [he3 σ2, LitWord.evalBitVec_congr hpm (fun x hx => h12.ext_agree σ x hx)]
    have hv_r4 : r4.1.evalBitVec σ4 = -((pm.evalBitVec σ).setWidth W) := by
      rw [he4 σ3, hv_r3]
    have hsign_4 : signMid.eval σ4 = signMid.eval σ :=
      eval_lit_of_agree (h14.ext_agree σ signMid.1 hsign)
    have hv_r5 : r5.1.evalBitVec σ5 =
        if signMid.eval σ then -((pm.evalBitVec σ).setWidth W)
        else (pm.evalBitVec σ).setWidth W := by
      rw [he5 σ4, hsign_4, hv_r4,
        LitWord.evalBitVec_congr hw3 (fun x hx => h4.ext_agree σ3 x hx), hv_r3]
    have hv_r6 : r6.1.evalBitVec σ6 = (p1.evalBitVec σ).setWidth W <<< (n + n) := by
      rw [he6 σ5,
        LitWord.evalBitVec_congr hw1 (fun x hx =>
          (((h2.trans h3).trans h4).trans h5).ext_agree σ1 x hx), hv_r1]
    have hv_r7 : r7.1.evalBitVec σ7 = (p1.evalBitVec σ).setWidth W <<< n := by
      rw [he7 σ6,
        LitWord.evalBitVec_congr hw1 (fun x hx =>
          ((((h2.trans h3).trans h4).trans h5).trans h6).ext_agree σ1 x hx), hv_r1]
    have hv_r8 : r8.1.evalBitVec σ8 = r5.1.evalBitVec σ5 <<< n := by
      rw [he8 σ7, LitWord.evalBitVec_congr hw5 (fun x hx => (h6.trans h7).ext_agree σ5 x hx)]
    have hv_r9 : r9.1.evalBitVec σ9 = (p0.evalBitVec σ).setWidth W <<< n := by
      rw [he9 σ8,
        LitWord.evalBitVec_congr hw2 (fun x hx =>
          (((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).ext_agree σ2 x hx), hv_r2]
    have hv_r10 : r10.1.evalBitVec σ10 = r6.1.evalBitVec σ6 + r7.1.evalBitVec σ7 := by
      rw [he10 σ9,
        LitWord.evalBitVec_congr hw6 (fun x hx => ((h7.trans h8).trans h9).ext_agree σ6 x hx),
        LitWord.evalBitVec_congr hw7 (fun x hx => (h8.trans h9).ext_agree σ7 x hx)]
    have hv_r11 : r11.1.evalBitVec σ11 = r10.1.evalBitVec σ10 + r8.1.evalBitVec σ8 := by
      rw [he11 σ10, LitWord.evalBitVec_congr hw8 (fun x hx => (h9.trans h10).ext_agree σ8 x hx)]
    have hv_r12 : r12.1.evalBitVec σ12 = r11.1.evalBitVec σ11 + r9.1.evalBitVec σ9 := by
      rw [he12 σ11, LitWord.evalBitVec_congr hw9 (fun x hx => (h10.trans h11).ext_agree σ9 x hx)]
    have hv_r13 : r13.1.evalBitVec (ext σ) = r12.1.evalBitVec σ12 + r2.1.evalBitVec σ2 := by
      rw [he13 σ12,
        LitWord.evalBitVec_congr hw2 (fun x hx =>
          ((((((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans
            h10).trans (h11.trans h12s)).ext_agree σ2 x hx)]
    rw [hv_r13, hv_r12, hv_r11, hv_r10, hv_r6, hv_r7, hv_r8, hv_r9, hv_r5, hv_r2]
  · rw [hres_eq]; have hW_eq : W = 4 * n := by omega
    omega
  · rw [hres_eq]; have hW_eq : W = 4 * n := by omega
    omega

/-- Recursive unsigned `2^k`-bit Karatsuba multiplier emitting 3-CNF clauses into `SatCnf`
according to the repaired Equation (1) (`main.tex:245, 266-272`). -/
def emitUnsignedKaratsuba : ∀ (k : ℕ), SatCnf → LitWord (pow2 k) → LitWord (pow2 k) →
    LitWord (pow2 (k + 1)) × SatCnf
  | 0, st, u, v =>
    let (p0, st1) := emitAnd st (u ⟨0, one_le_pow2 0⟩) (v ⟨0, one_le_pow2 0⟩)
    let (z0, st2) := emitConst st1 false
    (fun i => if i.val = 0 then p0 else z0, st2)
  | k + 1, st, u, v =>
    let n := pow2 k
    let u0 := u.loHalf
    let u1 := u.hiHalf
    let v0 := v.loHalf
    let v1 := v.hiHalf
    let ((sU, absU), st1) := emitAbsDiffSign st u1 u0
    let ((sV, absV), st2) := emitAbsDiffSign st1 v0 v1
    let (signMid, st3) := emitXor st2 sU sV
    let (p1, st4) := emitUnsignedKaratsuba k st3 u1 v1
    let (p0, st5) := emitUnsignedKaratsuba k st4 u0 v0
    let (pm, st6) := emitUnsignedKaratsuba k st5 absU absV
    emitKaratsubaCombine n st6 p1 p0 pm signMid

private theorem emitUnsignedKaratsuba_base {st : SatCnf} (hwf : st.WellFormed)
    {u v : LitWord (pow2 0)} (hu : u.WellFormed st.numVars) (hv : v.WellFormed st.numVars) :
    let res := emitUnsignedKaratsuba 0 st u v
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) =
        (u.evalBitVec σ).setWidth (pow2 1) * (v.evalBitVec σ).setWidth (pow2 1)) ∧
      res.2.numVars + 330 * pow2 0 ≤ st.numVars + 332 * 3 ^ 0 ∧
      res.2.clauses.length + 990 * pow2 0 ≤ st.clauses.length + 994 * 3 ^ 0 := by
  let idx0 : Fin (pow2 0) := ⟨0, one_le_pow2 0⟩
  obtain ⟨e1, h1, hp0_w, hp0_e, h1v, h1c⟩ := emitAnd_spec hwf (hu.lit_lt idx0) (hv.lit_lt idx0)
  set r1 := emitAnd st (u idx0) (v idx0)
  have hwf1 := h1.wellFormed hwf
  obtain ⟨e2, h2, hz_w, hz_e, h2v, h2c⟩ := emitConst_spec hwf1 false
  set r2 := emitConst r1.2 false
  have hres_eq : emitUnsignedKaratsuba 0 st u v =
      (fun i : Fin (pow2 1) => if i.val = 0 then r1.1 else r2.1, r2.2) := rfl
  refine ⟨fun σ => e2 (e1 σ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h1.trans h2
  · rw [hres_eq]
    apply LitWord.WellFormed.mk
    intro i
    dsimp only
    split
    · exact lt_of_lt_of_le hp0_w h2.numVars_le
    · exact hz_w
  · intro σ
    rw [hres_eq]
    dsimp only
    have hp0_eq : r1.1.eval (e2 (e1 σ)) = ((u idx0).eval σ && (v idx0).eval σ) := by
      have hagree : r1.1.eval (e2 (e1 σ)) = r1.1.eval (e1 σ) := by
        simp only [Literal.eval, h2.ext_agree _ r1.1.1 hp0_w]
      rw [hagree, hp0_e σ]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LitWord.getLsbD_evalBitVec _ _ ⟨i, hi⟩]
    have hu_eq : u.evalBitVec σ = BitVec.ofBool ((u idx0).eval σ) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      rw [LitWord.getLsbD_evalBitVec σ u idx0]
      cases (u idx0).eval σ <;> decide
    have hv_eq : v.evalBitVec σ = BitVec.ofBool ((v idx0).eval σ) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst hj0
      rw [LitWord.getLsbD_evalBitVec σ v idx0]
      cases (v idx0).eval σ <;> decide
    rw [hu_eq, hv_eq]
    have hi_cases : i = 0 ∨ i = 1 := by
      change i < 2 at hi; omega
    rcases hi_cases with rfl | rfl
    · simp only [↓reduceIte, hp0_eq]
      cases (u idx0).eval σ <;> cases (v idx0).eval σ <;> decide
    · simp only [one_ne_zero, ↓reduceIte, hz_e (e1 σ)]
      cases (u idx0).eval σ <;> cases (v idx0).eval σ <;> decide
  · rw [hres_eq]; dsimp only [pow2]; omega
  · rw [hres_eq]; dsimp only [pow2]; omega

/-- **Correctness, uniqueness, and `O(3^k)` size bound for `emitUnsignedKaratsuba`**
(`main.tex:236, 245, 266-272`): computes the exact `2^(k+1)`-bit unsigned product, preserves
`ValidStep` (all auxiliary variables uniquely determined, all gate clauses 3-CNF), and adds at
most `332 * 3^k` variables and `994 * 3^k` clauses. -/
theorem emitUnsignedKaratsuba_spec : ∀ (k : ℕ) {st : SatCnf}, st.WellFormed →
    ∀ {u v : LitWord (pow2 k)}, u.WellFormed st.numVars → v.WellFormed st.numVars →
    let res := emitUnsignedKaratsuba k st u v
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) =
        (u.evalBitVec σ).setWidth (pow2 (k + 1)) * (v.evalBitVec σ).setWidth (pow2 (k + 1))) ∧
      res.2.numVars + 330 * pow2 k ≤ st.numVars + 332 * 3 ^ k ∧
      res.2.clauses.length + 990 * pow2 k ≤ st.clauses.length + 994 * 3 ^ k
  | 0, st, hwf, u, v, hu, hv => emitUnsignedKaratsuba_base hwf hu hv
  | k + 1, st, hwf, u, v, hu, hv => by
    let n := pow2 k
    let u0 := u.loHalf
    let u1 := u.hiHalf
    let v0 := v.loHalf
    let v1 := v.hiHalf
    have hu0 : u0.WellFormed st.numVars := LitWord.wellFormed_loHalf hu
    have hu1 : u1.WellFormed st.numVars := LitWord.wellFormed_hiHalf hu
    have hv0 : v0.WellFormed st.numVars := LitWord.wellFormed_loHalf hv
    have hv1 : v1.WellFormed st.numVars := LitWord.wellFormed_hiHalf hv
    obtain ⟨e1, h1, hsU_w, habsU_w, he1, hv1_n, hc1_n⟩ := emitAbsDiffSign_spec hwf hu1 hu0
    set r1 := emitAbsDiffSign st u1 u0
    obtain ⟨e2, h2, hsV_w, habsV_w, he2, hv2_n, hc2_n⟩ :=
      emitAbsDiffSign_spec (h1.wellFormed hwf) (hv0.mono h1.numVars_le) (hv1.mono h1.numVars_le)
    set r2 := emitAbsDiffSign r1.2 v0 v1
    have h12 := h1.trans h2
    obtain ⟨e3, h3, hsign_w, he3, hv3_n, hc3_n⟩ :=
      emitXor_spec (h12.wellFormed hwf) (lt_of_lt_of_le hsU_w h2.numVars_le) hsV_w
    set r3 := emitXor r2.2 r1.1.1 r2.1.1
    have h13 := h12.trans h3
    obtain ⟨e4, h4, hp1_w, he4, hv4_n, hc4_n⟩ :=
      emitUnsignedKaratsuba_spec k (h13.wellFormed hwf)
        (hu1.mono h13.numVars_le) (hv1.mono h13.numVars_le)
    set r4 := emitUnsignedKaratsuba k r3.2 u1 v1
    have h14 := h13.trans h4
    obtain ⟨e5, h5, hp0_w, he5, hv5_n, hc5_n⟩ :=
      emitUnsignedKaratsuba_spec k (h14.wellFormed hwf)
        (hu0.mono h14.numVars_le) (hv0.mono h14.numVars_le)
    set r5 := emitUnsignedKaratsuba k r4.2 u0 v0
    have h15 := h14.trans h5
    obtain ⟨e6, h6, hpm_w, he6, hv6_n, hc6_n⟩ :=
      emitUnsignedKaratsuba_spec k (h15.wellFormed hwf)
        (habsU_w.mono (((h2.trans h3).trans h4).trans h5).numVars_le)
        (habsV_w.mono ((h3.trans h4).trans h5).numVars_le)
    set r6 := emitUnsignedKaratsuba k r5.2 r1.1.2 r2.1.2
    have h16 := h15.trans h6
    obtain ⟨e7, h7, hout_w, he7, hv7_n, hc7_n⟩ :=
      emitKaratsubaCombine_spec n (h16.wellFormed hwf)
        (hp1_w.mono (h5.trans h6).numVars_le) (hp0_w.mono h6.numVars_le) hpm_w
        (lt_of_lt_of_le hsign_w ((h4.trans h5).trans h6).numVars_le)
    set r7 := emitKaratsubaCombine n r6.2 r4.1 r5.1 r6.1 r3.1
    have h17 := h16.trans h7
    have hres_eq : emitUnsignedKaratsuba (k + 1) st u v = r7 := rfl
    refine ⟨fun σ => e7 (e6 (e5 (e4 (e3 (e2 (e1 σ)))))), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq]; exact h17
    · rw [hres_eq]; exact hout_w
    · intro σ
      rw [hres_eq]
      let σ1 := e1 σ; let σ2 := e2 σ1; let σ3 := e3 σ2
      let σ4 := e4 σ3; let σ5 := e5 σ4; let σ6 := e6 σ5
      have hU0 : u0.evalBitVec σ = (u.evalBitVec σ).setWidth n := LitWord.evalBitVec_loHalf σ u
      have hU1 : u1.evalBitVec σ = ((u.evalBitVec σ) >>> n).setWidth n :=
        LitWord.evalBitVec_hiHalf σ u
      have hV0 : v0.evalBitVec σ = (v.evalBitVec σ).setWidth n := LitWord.evalBitVec_loHalf σ v
      have hV1 : v1.evalBitVec σ = ((v.evalBitVec σ) >>> n).setWidth n :=
        LitWord.evalBitVec_hiHalf σ v
      obtain ⟨hsU_e, habsU_e⟩ := he1 σ
      obtain ⟨hsV_e', habsV_e'⟩ := he2 σ1
      have hv0_1 : v0.evalBitVec σ1 = v0.evalBitVec σ :=
        LitWord.evalBitVec_congr hv0 (fun x hx => h1.ext_agree σ x hx)
      have hv1_1 : v1.evalBitVec σ1 = v1.evalBitVec σ :=
        LitWord.evalBitVec_congr hv1 (fun x hx => h1.ext_agree σ x hx)
      rw [hv0_1, hv1_1] at hsV_e' habsV_e'
      have hsU_2 : r1.1.1.eval σ2 = r1.1.1.eval σ1 :=
        eval_lit_of_agree (h2.ext_agree σ1 r1.1.1.1 hsU_w)
      have hsign_3 : r3.1.eval σ3 = (r1.1.1.eval σ1 ^^ r2.1.1.eval σ2) := by
        rw [he3 σ2, hsU_2]
      have hp1_4 : LitWord.evalBitVec (m := n + n) σ4 r4.1 =
          (u1.evalBitVec σ).setWidth (n + n) * (v1.evalBitVec σ).setWidth (n + n) := by
        have h0 := he4 σ3
        rw [LitWord.evalBitVec_congr hu1 (fun x hx => h13.ext_agree σ x hx),
          LitWord.evalBitVec_congr hv1 (fun x hx => h13.ext_agree σ x hx)] at h0
        exact h0
      have hp0_5 : LitWord.evalBitVec (m := n + n) σ5 r5.1 =
          (u0.evalBitVec σ).setWidth (n + n) * (v0.evalBitVec σ).setWidth (n + n) := by
        have h0 := he5 σ4
        rw [LitWord.evalBitVec_congr hu0 (fun x hx => h14.ext_agree σ x hx),
          LitWord.evalBitVec_congr hv0 (fun x hx => h14.ext_agree σ x hx)] at h0
        exact h0
      have hpm_6 : LitWord.evalBitVec (m := n + n) σ6 r6.1 =
          (r1.1.2.evalBitVec σ1).setWidth (n + n) * (r2.1.2.evalBitVec σ2).setWidth (n + n) := by
        have h0 := he6 σ5
        rw [LitWord.evalBitVec_congr habsU_w (fun x hx =>
            (((h2.trans h3).trans h4).trans h5).ext_agree σ1 x hx),
          LitWord.evalBitVec_congr habsV_w (fun x hx =>
            ((h3.trans h4).trans h5).ext_agree σ2 x hx)] at h0
        exact h0
      have hp1_6 : LitWord.evalBitVec (m := n + n) σ6 r4.1 =
          LitWord.evalBitVec (m := n + n) σ4 r4.1 :=
        LitWord.evalBitVec_congr (m := n + n) hp1_w
          (fun x hx => (h5.trans h6).ext_agree σ4 x hx)
      have hp0_6 : LitWord.evalBitVec (m := n + n) σ6 r5.1 =
          LitWord.evalBitVec (m := n + n) σ5 r5.1 :=
        LitWord.evalBitVec_congr (m := n + n) hp0_w (fun x hx => h6.ext_agree σ5 x hx)
      have hsign_6 : r3.1.eval σ6 = r3.1.eval σ3 :=
        eval_lit_of_agree (((h4.trans h5).trans h6).ext_agree σ3 r3.1.1 hsign_w)
      have hout := he7 σ6
      dsimp only at hsU_e hsV_e' habsU_e habsV_e' hout
      rw [hp1_6, hp0_6, hsign_6, hp1_4, hp0_5, hpm_6, hsign_3, hsU_e, hsV_e',
        habsU_e, habsV_e', hU0, hU1, hV0, hV1] at hout
      exact hout.trans (bitvec_karatsuba_unsigned (u.evalBitVec σ) (v.evalBitVec σ)).symm
    · rw [hres_eq]
      have hn : 1 ≤ n := one_le_pow2 k
      have hpow_step : pow2 (k + 1) = n + n := rfl
      have h3_step : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
      omega
    · rw [hres_eq]
      have hn : 1 ≤ n := one_le_pow2 k
      have hpow_step : pow2 (k + 1) = n + n := rfl
      have h3_step : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
      omega

/-- **`L₁.product_with(L₂)` (`main.tex:266-272`)**: computes the `2^(k+1)`-bit two's-complement
product of two `2^k`-bit two's-complement integers via `emitUnsignedKaratsuba` and exact MSB sign
corrections. -/
def emitProductWith (k : ℕ) (st : SatCnf) (u v : LitWord (pow2 k)) :
    LitWord (pow2 (k + 1)) × SatCnf :=
  let m := pow2 k
  let W := pow2 (k + 1)
  have hm : 1 ≤ m := one_le_pow2 k
  let (pU, st1) := emitUnsignedKaratsuba k st u v
  let (vExt, st2) := emitZeroExtend st1 v W
  let (vShift, st3) := emitShiftLeft st2 vExt m
  let (corrU, st4) := emitMaskWord st3 (u ⟨m - 1, by omega⟩) vShift
  let (uExt, st5) := emitZeroExtend st4 u W
  let (uShift, st6) := emitShiftLeft st5 uExt m
  let (corrV, st7) := emitMaskWord st6 (v ⟨m - 1, by omega⟩) uShift
  let (p1, st8) := emitSubWith st7 pU corrU
  emitSubWith st8 p1 corrV

/-- **Specification of `emitProductWith` (`main.tex:236, 266-272`)**: computes the exact
`2^(k+1)`-bit signed two's-complement product (`toInt = u.toInt * v.toInt`), preserves `ValidStep`
(unique auxiliary-variable extension, 3-CNF clauses), and adds at most `402 * 3^k` variables and
`1192 * 3^k` clauses. -/
theorem emitProductWith_spec (k : ℕ) {st : SatCnf} (hwf : st.WellFormed)
    {u v : LitWord (pow2 k)} (hu : u.WellFormed st.numVars) (hv : v.WellFormed st.numVars) :
    let res := emitProductWith k st u v
    ∃ ext, ValidStep st res.2 ext ∧
      res.1.WellFormed res.2.numVars ∧
      (∀ σ, res.1.evalBitVec (ext σ) =
        (u.evalBitVec σ).signExtend (pow2 (k + 1)) * (v.evalBitVec σ).signExtend (pow2 (k + 1)) ∧
        (res.1.evalBitVec (ext σ)).toInt = (u.evalBitVec σ).toInt * (v.evalBitVec σ).toInt) ∧
      res.2.numVars ≤ st.numVars + 402 * 3 ^ k ∧
      res.2.clauses.length ≤ st.clauses.length + 1192 * 3 ^ k := by
  let m := pow2 k
  let W := pow2 (k + 1)
  have hm : 1 ≤ m := one_le_pow2 k
  let msbU := u ⟨m - 1, by omega⟩
  let msbV := v ⟨m - 1, by omega⟩
  have hmsbU : msbU.1 < st.numVars := hu.lit_lt ⟨m - 1, by omega⟩
  have hmsbV : msbV.1 < st.numVars := hv.lit_lt ⟨m - 1, by omega⟩
  obtain ⟨e1, h1, hw1, he1, hv1_n, hc1_n⟩ := emitUnsignedKaratsuba_spec k hwf hu hv
  set r1 := emitUnsignedKaratsuba k st u v
  obtain ⟨e2, h2, hw2, he2, hv2_n, hc2_n⟩ :=
    emitZeroExtend_spec (h1.wellFormed hwf) (hv.mono h1.numVars_le) W
  set r2 := emitZeroExtend r1.2 v W
  have h12 := h1.trans h2
  obtain ⟨e3, h3, hw3, he3, hv3_n, hc3_n⟩ := emitShiftLeft_spec (h12.wellFormed hwf) hw2 m
  set r3 := emitShiftLeft r2.2 r2.1 m
  have h13 := h12.trans h3
  obtain ⟨e4, h4, hw4, he4, hv4_n, hc4_n⟩ :=
    emitMaskWord_spec (h13.wellFormed hwf) (lt_of_lt_of_le hmsbU h13.numVars_le) hw3
  set r4 := emitMaskWord r3.2 msbU r3.1
  have h14 := h13.trans h4
  obtain ⟨e5, h5, hw5, he5, hv5_n, hc5_n⟩ :=
    emitZeroExtend_spec (h14.wellFormed hwf) (hu.mono h14.numVars_le) W
  set r5 := emitZeroExtend r4.2 u W
  have h15 := h14.trans h5
  obtain ⟨e6, h6, hw6, he6, hv6_n, hc6_n⟩ := emitShiftLeft_spec (h15.wellFormed hwf) hw5 m
  set r6 := emitShiftLeft r5.2 r5.1 m
  have h16 := h15.trans h6
  obtain ⟨e7, h7, hw7, he7, hv7_n, hc7_n⟩ :=
    emitMaskWord_spec (h16.wellFormed hwf) (lt_of_lt_of_le hmsbV h16.numVars_le) hw6
  set r7 := emitMaskWord r6.2 msbV r6.1
  have h17 := h16.trans h7
  obtain ⟨e8, h8, hw8, he8, hv8_n, hc8_n⟩ := emitSubWith_spec (h17.wellFormed hwf)
    (hw1.mono (((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).numVars_le)
    (hw4.mono ((h5.trans h6).trans h7).numVars_le)
  set r8 := emitSubWith r7.2 r1.1 r4.1
  have h18 := h17.trans h8
  obtain ⟨e9, h9, hw9, he9, hv9_n, hc9_n⟩ := emitSubWith_spec (h18.wellFormed hwf)
    hw8 (hw7.mono h8.numVars_le)
  set r9 := emitSubWith r8.2 r8.1 r7.1
  have h19 := h18.trans h9
  have hres_eq : emitProductWith k st u v = r9 := rfl
  let ext : (ℕ → Bool) → (ℕ → Bool) := fun σ =>
    e9 (e8 (e7 (e6 (e5 (e4 (e3 (e2 (e1 σ))))))))
  refine ⟨ext, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact h19
  · rw [hres_eq]; exact hw9
  · intro σ
    rw [hres_eq]
    let σ1 := e1 σ; let σ2 := e2 σ1; let σ3 := e3 σ2; let σ4 := e4 σ3
    let σ5 := e5 σ4; let σ6 := e6 σ5; let σ7 := e7 σ6; let σ8 := e8 σ7
    have hv_r1 : r1.1.evalBitVec σ1 =
        (u.evalBitVec σ).setWidth W * (v.evalBitVec σ).setWidth W := he1 σ
    have hv_r2 : r2.1.evalBitVec σ2 = (v.evalBitVec σ).setWidth W := by
      rw [he2 σ1, LitWord.evalBitVec_congr hv (fun x hx => h1.ext_agree σ x hx)]
    have hv_r3 : r3.1.evalBitVec σ3 = (v.evalBitVec σ).setWidth W <<< m := by
      rw [he3 σ2, hv_r2]
    have hmsbU_3 : msbU.eval σ3 = (u.evalBitVec σ).msb := by
      rw [LitWord.msb_evalBitVec hm σ u]
      exact eval_lit_of_agree (h13.ext_agree σ msbU.1 hmsbU)
    have hv_r4 : r4.1.evalBitVec σ4 =
        if (u.evalBitVec σ).msb then (v.evalBitVec σ).setWidth W <<< m else 0 := by
      rw [he4 σ3, hmsbU_3, hv_r3]
    have hv_r5 : r5.1.evalBitVec σ5 = (u.evalBitVec σ).setWidth W := by
      rw [he5 σ4, LitWord.evalBitVec_congr hu (fun x hx => h14.ext_agree σ x hx)]
    have hv_r6 : r6.1.evalBitVec σ6 = (u.evalBitVec σ).setWidth W <<< m := by
      rw [he6 σ5, hv_r5]
    have hmsbV_6 : msbV.eval σ6 = (v.evalBitVec σ).msb := by
      rw [LitWord.msb_evalBitVec hm σ v]
      exact eval_lit_of_agree (h16.ext_agree σ msbV.1 hmsbV)
    have hv_r7 : r7.1.evalBitVec σ7 =
        if (v.evalBitVec σ).msb then (u.evalBitVec σ).setWidth W <<< m else 0 := by
      rw [he7 σ6, hmsbV_6, hv_r6]
    have hv_r8 : r8.1.evalBitVec σ8 = r1.1.evalBitVec σ1 - r4.1.evalBitVec σ4 := by
      rw [he8 σ7,
        LitWord.evalBitVec_congr hw1 (fun x hx =>
          (((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).ext_agree σ1 x hx),
        LitWord.evalBitVec_congr hw4 (fun x hx => ((h5.trans h6).trans h7).ext_agree σ4 x hx)]
    have hv_r9 : r9.1.evalBitVec (ext σ) = r8.1.evalBitVec σ8 - r7.1.evalBitVec σ7 := by
      rw [he9 σ8, LitWord.evalBitVec_congr hw7 (fun x hx => h8.ext_agree σ7 x hx)]
    have hbv : r9.1.evalBitVec (ext σ) =
        (u.evalBitVec σ).signExtend (m + m) * (v.evalBitVec σ).signExtend (m + m) := by
      rw [hv_r9, hv_r8, hv_r1, hv_r4, hv_r7]
      exact (bitvec_signed_mul_from_unsigned (u.evalBitVec σ) (v.evalBitVec σ)).symm
    exact ⟨hbv, by rw [hbv]; exact toInt_signed_mul hm (u.evalBitVec σ) (v.evalBitVec σ)⟩
  · rw [hres_eq]
    have hpow_le : pow2 k ≤ 3 ^ k := by
      rw [pow2_eq]
      exact Nat.pow_le_pow_left (by omega : 2 ≤ 3) k
    have h3_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hW_eq : W = m + m := rfl
    omega
  · rw [hres_eq]
    have hpow_le : pow2 k ≤ 3 ^ k := by
      rw [pow2_eq]
      exact Nat.pow_le_pow_left (by omega : 2 ≤ 3) k
    have h3_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hW_eq : W = m + m := rfl
    omega

end Papers.arxiv_2302_00635

end

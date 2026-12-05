module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.FOeqBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable encodings for parametrised vector games and `FO[~]` evaluation

Provides base-`b` digit codings for locations, configurations, monotone flows (`reachCodeBool`),
and flat finite `FO[~]` structures (`flatDom`, `evalTable`, `isWinCodeBool`), together with exact
equivalence theorems relating them to `Reach` and `(gameOfFormula aS aE φ).IsWinConf`.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Base-`b` digit encoding and decoding -/

/-- The `i`-th base-`b` digit of `c`. -/
def digitAt (b c i : ℕ) : ℕ := (c / b ^ i) % b

/-- Replace the `i`-th base-`b` digit of `c` by `v`. -/
def setDigit (b c i v : ℕ) : ℕ := c - digitAt b c i * b ^ i + v * b ^ i

theorem digitAt_eq (b c i : ℕ) : digitAt b c i = (c / b ^ i) % b := by rfl

theorem setDigit_eq (b c i v : ℕ) :
    setDigit b c i v = c - digitAt b c i * b ^ i + v * b ^ i := by rfl

/-- Encode a tuple `f : Fin len → ℕ` in base `b`. -/
def encodeDigits (b len : ℕ) (f : Fin len → ℕ) : ℕ :=
  ∑ i : Fin len, f i * b ^ i.val

private lemma encodeDigits_succ (b len : ℕ) (f : Fin (len + 1) → ℕ) :
    encodeDigits b (len + 1) f =
      f ⟨0, Nat.zero_lt_succ len⟩ + b * encodeDigits b len (fun i => f i.succ) := by
  unfold encodeDigits
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem encodeDigits_lt {b len : ℕ} {f : Fin len → ℕ} (h : ∀ i, f i < b) :
    encodeDigits b len f < b ^ len := by
  induction len with
  | zero => simp [encodeDigits]
  | succ len ih =>
    rw [encodeDigits_succ, pow_succ']
    have h0 := h ⟨0, Nat.zero_lt_succ len⟩
    have hrest := ih (f := fun i => f i.succ) (fun i => h i.succ)
    have hmul : b * encodeDigits b len (fun i => f i.succ) + b ≤ b * b ^ len := by
      have : encodeDigits b len (fun i => f i.succ) + 1 ≤ b ^ len := hrest
      calc
        b * encodeDigits b len (fun i => f i.succ) + b
            = b * (encodeDigits b len (fun i => f i.succ) + 1) := by ring
        _ ≤ b * b ^ len := Nat.mul_le_mul_left b this
    omega

theorem digitAt_encodeDigits {b len : ℕ} {f : Fin len → ℕ} (h : ∀ i, f i < b)
    (i : Fin len) : digitAt b (encodeDigits b len f) i.val = f i := by
  induction len with
  | zero => exact Fin.elim0 i
  | succ len ih =>
    rw [encodeDigits_succ]
    refine Fin.cases ?_ ?_ i
    · have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (h ⟨0, Nat.zero_lt_succ len⟩)
      simp only [digitAt, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (h ⟨0, Nat.zero_lt_succ len⟩)
    · intro j
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (h ⟨0, Nat.zero_lt_succ len⟩)
      have h0 : f ⟨0, Nat.zero_lt_succ len⟩ < b := h ⟨0, Nat.zero_lt_succ len⟩
      simp only [digitAt, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun k => h k.succ) j

theorem encodeDigits_digitAt {b len c : ℕ} (hc : c < b ^ len) :
    encodeDigits b len (fun i => digitAt b c i.val) = c := by
  induction len generalizing c with
  | zero => simp [encodeDigits] at hc ⊢; omega
  | succ len ih =>
    rw [encodeDigits_succ]
    have hdiv : c / b < b ^ len := by
      rw [pow_succ'] at hc
      exact Nat.div_lt_of_lt_mul hc
    have hih := ih hdiv
    have hstep : (fun i : Fin len => digitAt b c i.succ.val) =
        fun i : Fin len => digitAt b (c / b) i.val := by
      funext i
      simp only [digitAt, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep, hih]
    simp only [digitAt, pow_zero, Nat.div_one]
    exact Nat.mod_add_div c b

theorem eq_of_digitAt_eq {b len c₁ c₂ : ℕ} (h1 : c₁ < b ^ len)
    (h2 : c₂ < b ^ len) (hd : ∀ i < len, digitAt b c₁ i = digitAt b c₂ i) : c₁ = c₂ := by
  rw [← encodeDigits_digitAt h1, ← encodeDigits_digitAt h2]
  congr 1
  funext i
  exact hd i.val i.isLt

private lemma setDigit_eq_encodeDigits {b len c i v : ℕ} (hc : c < b ^ len)
    (hi : i < len) :
    setDigit b c i v =
      encodeDigits b len (Function.update (fun k : Fin len => digitAt b c k.val) ⟨i, hi⟩ v) := by
  have hc_eq := encodeDigits_digitAt hc
  let idx : Fin len := ⟨i, hi⟩
  set S := ∑ k ∈ Finset.univ.erase idx, digitAt b c k.val * b ^ k.val
  have hsum_enc : encodeDigits b len (fun k : Fin len => digitAt b c k.val) =
      digitAt b c i * b ^ i + S := by
    unfold encodeDigits
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin len => digitAt b c k.val * b ^ k.val)
      (Finset.mem_univ idx)]
  have hsum : c = digitAt b c i * b ^ i + S := hc_eq.symm.trans hsum_enc
  have hsum' :
      encodeDigits b len (Function.update (fun k : Fin len => digitAt b c k.val) idx v) =
      v * b ^ i + S := by
    unfold encodeDigits
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin len =>
        Function.update (fun m : Fin len => digitAt b c m.val) idx v k * b ^ k.val)
      (Finset.mem_univ idx)]
    simp only [Function.update_self, idx]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold setDigit
  rw [hsum']
  omega

theorem setDigit_lt {b len c i v : ℕ} (hc : c < b ^ len) (hi : i < len) (hv : v < b) :
    setDigit b c i v < b ^ len := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  rw [setDigit_eq_encodeDigits hc hi]
  refine encodeDigits_lt fun k => ?_
  by_cases hk : k = ⟨i, hi⟩
  · subst hk; simpa using hv
  · rw [Function.update_of_ne hk]; exact Nat.mod_lt _ hb

theorem digitAt_setDigit_self {b len c i v : ℕ} (hc : c < b ^ len) (hi : i < len)
    (hv : v < b) : digitAt b (setDigit b c i v) i = v := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  rw [setDigit_eq_encodeDigits hc hi]
  have hf : ∀ k : Fin len,
      Function.update (fun k : Fin len => digitAt b c k.val) ⟨i, hi⟩ v k < b := fun k => by
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simpa using hv
    · rw [Function.update_of_ne hk]; exact Nat.mod_lt _ hb
  simpa using digitAt_encodeDigits hf ⟨i, hi⟩

theorem digitAt_setDigit_ne {b len c i j v : ℕ} (hc : c < b ^ len) (hi : i < len)
    (hj : j < len) (hv : v < b) (hne : j ≠ i) :
    digitAt b (setDigit b c i v) j = digitAt b c j := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  rw [setDigit_eq_encodeDigits hc hi]
  have hf : ∀ k : Fin len,
      Function.update (fun k : Fin len => digitAt b c k.val) ⟨i, hi⟩ v k < b := fun k => by
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simpa using hv
    · rw [Function.update_of_ne hk]; exact Nat.mod_lt _ hb
  have hne' : (⟨j, hj⟩ : Fin len) ≠ ⟨i, hi⟩ := fun h => hne (congrArg Fin.val h)
  simpa [hne'] using digitAt_encodeDigits hf ⟨j, hj⟩

/-! ### Location, configuration, and reachability codes -/

/-- Decode a natural number into a location in `Loc d B`. -/
def locOfNat (d B idx : ℕ) : Loc d B :=
  fun a => ⟨digitAt (B + 1) idx a.val, Nat.mod_lt _ (Nat.succ_pos B)⟩

/-- Encode a location in `Loc d B` as a natural number `< (B + 1) ^ d`. -/
def natOfLoc {d B : ℕ} (l : Loc d B) : ℕ :=
  encodeDigits (B + 1) d fun a => (l a).val

theorem natOfLoc_lt {d B : ℕ} (l : Loc d B) : natOfLoc l < (B + 1) ^ d :=
  encodeDigits_lt fun a => (l a).isLt

theorem locOfNat_natOfLoc {d B : ℕ} (l : Loc d B) : locOfNat d B (natOfLoc l) = l := by
  funext a
  exact Fin.ext (digitAt_encodeDigits (fun k => (l k).isLt) a)

theorem natOfLoc_locOfNat {d B idx : ℕ} (h : idx < (B + 1) ^ d) :
    natOfLoc (locOfNat d B idx) = idx :=
  encodeDigits_digitAt h

private def locEquiv (d B : ℕ) : Fin ((B + 1) ^ d) ≃ Loc d B where
  toFun i := locOfNat d B i.val
  invFun l := ⟨natOfLoc l, natOfLoc_lt l⟩
  left_inv i := Fin.ext (natOfLoc_locOfNat i.isLt)
  right_inv l := locOfNat_natOfLoc l

theorem locOfNat_zero (d B : ℕ) : locOfNat d B 0 = initLoc d B := by
  funext a
  apply Fin.ext
  simp [locOfNat, digitAt]

theorem natOfLoc_initLoc (d B : ℕ) : natOfLoc (initLoc d B) = 0 := by
  rw [← locOfNat_zero, natOfLoc_locOfNat (Nat.one_le_pow _ _ (Nat.succ_pos B))]

/-- Boolean test for coordinatewise order on location codes. -/
def locLeBool (d B l₁ l₂ : ℕ) : Bool :=
  (List.range d).all fun a => decide (digitAt (B + 1) l₁ a ≤ digitAt (B + 1) l₂ a)

theorem locLeBool_eq (d B l₁ l₂ : ℕ) :
    locLeBool d B l₁ l₂ =
      (List.range d).all fun a => decide (digitAt (B + 1) l₁ a ≤ digitAt (B + 1) l₂ a) := by rfl

theorem locLeBool_eq_true_iff (d B l₁ l₂ : ℕ) :
    locLeBool d B l₁ l₂ = true ↔ locOfNat d B l₁ ≤ locOfNat d B l₂ := by
  simp only [locLeBool, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h a => h a.val a.isLt, fun h a ha => h ⟨a, ha⟩⟩

/-- Decode a natural number into a configuration `Conf d B` with counts in `{0, ..., n}`. -/
def confOfNat (d B n c : ℕ) : Conf d B :=
  fun l => digitAt (n + 1) c (natOfLoc l)

/-- Encode a configuration `Conf d B` with counts `≤ n` into `< (n + 1) ^ ((B + 1) ^ d)`. -/
def natOfConf {d B : ℕ} (n : ℕ) (C : Conf d B) : ℕ :=
  encodeDigits (n + 1) ((B + 1) ^ d) fun idx => C (locOfNat d B idx.val)

theorem confOfNat_apply (d B n c : ℕ) (l : Loc d B) :
    confOfNat d B n c l = digitAt (n + 1) c (natOfLoc l) := by rfl

theorem natOfConf_lt {d B n : ℕ} {C : Conf d B} (h : ∀ l, C l ≤ n) :
    natOfConf n C < (n + 1) ^ ((B + 1) ^ d) :=
  encodeDigits_lt fun idx => Nat.lt_succ_of_le (h (locOfNat d B idx.val))

theorem confOfNat_natOfConf {d B n : ℕ} {C : Conf d B} (h : ∀ l, C l ≤ n) :
    confOfNat d B n (natOfConf n C) = C := by
  funext l
  unfold confOfNat natOfConf
  have hd := digitAt_encodeDigits (f := fun idx : Fin ((B + 1) ^ d) => C (locOfNat d B idx.val))
    (fun idx => Nat.lt_succ_of_le (h (locOfNat d B idx.val))) ⟨natOfLoc l, natOfLoc_lt l⟩
  simpa [locOfNat_natOfLoc] using hd

theorem confOfNat_init (d B n : ℕ) : confOfNat d B n n = initConf d B n := by
  funext l
  unfold confOfNat
  by_cases hl : l = initLoc d B
  · subst hl
    rw [natOfLoc_initLoc, initConf_self]
    simp [digitAt, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [initConf_of_ne hl]
    have hpos : 0 < natOfLoc l := by
      by_contra hz
      have h0 : natOfLoc l = 0 := by omega
      apply hl
      rw [← locOfNat_natOfLoc l, h0, locOfNat_zero]
    have hpow : n + 1 ≤ (n + 1) ^ natOfLoc l := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos n) hpos
    simp only [digitAt, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hpow),
      Nat.zero_mod]

theorem init_code_lt (d B n : ℕ) : n < (n + 1) ^ ((B + 1) ^ d) := by
  have h1 : 1 ≤ (B + 1) ^ d := Nat.one_le_pow d (B + 1) (Nat.succ_pos B)
  have hpow : n + 1 ≤ (n + 1) ^ ((B + 1) ^ d) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hpow

/-- Boolean test checking whether configuration code `c` has total pebble count `n`. -/
def confTotalBool (d B n c : ℕ) : Bool :=
  decide (((List.range ((B + 1) ^ d)).map fun l => digitAt (n + 1) c l).sum = n)

theorem confTotalBool_eq (d B n c : ℕ) :
    confTotalBool d B n c =
      decide (((List.range ((B + 1) ^ d)).map fun l => digitAt (n + 1) c l).sum = n) := by rfl

private lemma list_sum_range_eq_finset_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  rw [Fin.sum_univ_def]
  have hr : (List.finRange m).map (fun i : Fin m => f i.val) = (List.range m).map f := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  exact congrArg List.sum hr.symm

theorem confTotalBool_eq_true_iff (d B n c : ℕ) :
    confTotalBool d B n c = true ↔ totalPebbles (confOfNat d B n c) = n := by
  unfold confTotalBool
  rw [decide_eq_true_eq, list_sum_range_eq_finset_sum, ← sum_eq_totalPebbles]
  rw [← (locEquiv d B).sum_comp]
  constructor <;> intro h <;> convert h using 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp [confOfNat, locEquiv, natOfLoc_locOfNat i.isLt]

/-- Boolean check whether `fl` encodes a valid monotone flow from `c₁` to `c₂`. -/
def flowValidBool (d B n c₁ c₂ fl : ℕ) : Bool :=
  let L := (B + 1) ^ d
  let f := fun l₁ l₂ => digitAt (n + 1) fl (l₁ * L + l₂)
  ((List.range L).all fun l₁ =>
      (List.range L).all fun l₂ => !(decide (0 < f l₁ l₂)) || locLeBool d B l₁ l₂) &&
  ((List.range L).all fun l₁ =>
      decide (((List.range L).map fun l₂ => f l₁ l₂).sum = digitAt (n + 1) c₁ l₁)) &&
  ((List.range L).all fun l₂ =>
      decide (((List.range L).map fun l₁ => f l₁ l₂).sum = digitAt (n + 1) c₂ l₂))

theorem flowValidBool_eq (d B n c₁ c₂ fl : ℕ) :
    flowValidBool d B n c₁ c₂ fl =
      let L := (B + 1) ^ d
      let f := fun l₁ l₂ => digitAt (n + 1) fl (l₁ * L + l₂)
      ((List.range L).all fun l₁ =>
          (List.range L).all fun l₂ => !(decide (0 < f l₁ l₂)) || locLeBool d B l₁ l₂) &&
      ((List.range L).all fun l₁ =>
          decide (((List.range L).map fun l₂ => f l₁ l₂).sum = digitAt (n + 1) c₁ l₁)) &&
      ((List.range L).all fun l₂ =>
          decide (((List.range L).map fun l₁ => f l₁ l₂).sum = digitAt (n + 1) c₂ l₂)) := by rfl

/-- Boolean test for `Reach` on configuration codes. -/
def reachCodeBool (d B n c₁ c₂ : ℕ) : Bool :=
  let L := (B + 1) ^ d
  (List.range ((n + 1) ^ (L * L))).any fun fl => flowValidBool d B n c₁ c₂ fl

theorem reachCodeBool_eq (d B n c₁ c₂ : ℕ) :
    reachCodeBool d B n c₁ c₂ =
      let L := (B + 1) ^ d
      (List.range ((n + 1) ^ (L * L))).any fun fl => flowValidBool d B n c₁ c₂ fl := by rfl

theorem reachCodeBool_eq_true_iff {d B n c₁ c₂ : ℕ}
    (htot : totalPebbles (confOfNat d B n c₁) = n) :
    reachCodeBool d B n c₁ c₂ = true ↔ Reach (confOfNat d B n c₁) (confOfNat d B n c₂) := by
  set L := (B + 1) ^ d
  rw [reach_iff_exists_flow]
  simp only [reachCodeBool, List.any_eq_true, List.mem_range, flowValidBool, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨fl, _, ⟨⟨hsupp, hsrc⟩, hdst⟩⟩
    refine ⟨fun l₁ l₂ => digitAt (n + 1) fl (natOfLoc l₁ * L + natOfLoc l₂), ?_, ?_, ?_⟩
    · intro l₁ l₂ hpos
      have h := hsupp (natOfLoc l₁) (natOfLoc_lt l₁) (natOfLoc l₂) (natOfLoc_lt l₂)
      rcases h with hle0 | hle
      · exact absurd hpos hle0
      · simpa [locOfNat_natOfLoc] using (locLeBool_eq_true_iff d B _ _).mp hle
    · intro l₁
      rw [← (locEquiv d B).sum_comp]
      have hs := hsrc (natOfLoc l₁) (natOfLoc_lt l₁)
      rw [list_sum_range_eq_finset_sum] at hs
      convert hs using 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [locEquiv, natOfLoc_locOfNat j.isLt, L]
      · rfl
    · intro l₂
      rw [← (locEquiv d B).sum_comp]
      have hd := hdst (natOfLoc l₂) (natOfLoc_lt l₂)
      rw [list_sum_range_eq_finset_sum] at hd
      convert hd using 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [locEquiv, natOfLoc_locOfNat i.isLt, L]
      · rfl
  · rintro ⟨f, hsupp, hsrc, hdst⟩
    have hf_le : ∀ l₁ l₂, f l₁ l₂ ≤ n := by
      intro l₁ l₂
      have h1 : f l₁ l₂ ≤ ∑ l', f l₁ l' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₂)
      have h2 : confOfNat d B n c₁ l₁ ≤ totalPebbles (confOfNat d B n c₁) := by
        rw [← sum_eq_totalPebbles]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₁)
      rw [hsrc l₁] at h1
      omega
    have hLpos : 0 < L := Nat.one_le_pow d (B + 1) (Nat.succ_pos B)
    let g : Fin (L * L) → ℕ := fun idx =>
      f (locOfNat d B (idx.val / L)) (locOfNat d B (idx.val % L))
    let fl := encodeDigits (n + 1) (L * L) g
    have hg_lt : ∀ idx, g idx < n + 1 := fun idx => Nat.lt_succ_of_le (hf_le _ _)
    have hfl_at : ∀ i < L, ∀ j < L,
        digitAt (n + 1) fl (i * L + j) = f (locOfNat d B i) (locOfNat d B j) := by
      intro i hi j hj
      have hlt : i * L + j < L * L := by
        calc
          i * L + j < i * L + L := Nat.add_lt_add_left hj _
          _ = (i + 1) * L := by ring
          _ ≤ L * L := Nat.mul_le_mul_right L hi
      have hd := digitAt_encodeDigits hg_lt ⟨i * L + j, hlt⟩
      dsimp only [g] at hd
      have hdiv : (i * L + j) / L = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hj, add_zero]
      have hmod : (i * L + j) % L = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simpa [hdiv, hmod] using hd
    refine ⟨fl, encodeDigits_lt hg_lt, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i hi j hj
      rw [hfl_at i hi j hj]
      by_cases hp : 0 < f (locOfNat d B i) (locOfNat d B j)
      · right; exact (locLeBool_eq_true_iff d B i j).mpr (hsupp _ _ hp)
      · left; exact hp
    · intro i hi
      rw [list_sum_range_eq_finset_sum]
      have hs := hsrc (locOfNat d B i)
      rw [← (locEquiv d B).sum_comp] at hs
      have heq : (∑ j : Fin L, digitAt (n + 1) fl (i * L + j.val)) =
          ∑ j : Fin L, f (locOfNat d B i) (locEquiv d B j) :=
        Finset.sum_congr rfl fun j _ => hfl_at i hi j.val j.isLt
      rw [heq, hs]
      simp [confOfNat, natOfLoc_locOfNat hi]
    · intro j hj
      rw [list_sum_range_eq_finset_sum]
      have hd := hdst (locOfNat d B j)
      rw [← (locEquiv d B).sum_comp] at hd
      have heq : (∑ i : Fin L, digitAt (n + 1) fl (i.val * L + j)) =
          ∑ i : Fin L, f (locEquiv d B i) (locOfNat d B j) :=
        Finset.sum_congr rfl fun i _ => hfl_at i.val i.isLt j hj
      rw [heq, hd]
      simp [confOfNat, natOfLoc_locOfNat hj]

/-! ### Flat canonical finite structure and `FO[~]` truth-table evaluation -/

/-- List of location codes realizing capped configuration `c` with cap `B`. -/
def procLocsCode (d B n c : ℕ) : List ℕ :=
  (List.range ((B + 1) ^ d)).flatMap fun l => List.replicate (min B (digitAt (n + 1) c l)) l

theorem procLocsCode_eq (d B n c : ℕ) :
    procLocsCode d B n c =
      (List.range ((B + 1) ^ d)).flatMap fun l =>
        List.replicate (min B (digitAt (n + 1) c l)) l := by rfl

/-- Flat representation `(unaryRelTag, procId)` of the canonical finite `FO[~]` structure for
`(cS, cE)`. -/
def flatDom (aS aE B nS nE cS cE : ℕ) : List (ℕ × ℕ) :=
  let pS := procLocsCode aS B nS cS
  let pE := procLocsCode aE B nE cE
  let mS := pS.length
  let mE := pE.length
  let posS := (List.range mS).flatMap fun p =>
    let l := pS[p]?.getD 0
    (List.range aS).flatMap fun a =>
      List.replicate (digitAt (B + 1) l a) (DataWord.relActS a, p)
  let posE := (List.range mE).flatMap fun p =>
    let l := pE[p]?.getD 0
    (List.range aE).flatMap fun a =>
      List.replicate (digitAt (B + 1) l a) (DataWord.relActE a, mS + p)
  let prS := (List.range mS).map fun p => (DataWord.relProcS, p)
  let prE := (List.range mE).map fun p => (DataWord.relProcE, mS + p)
  posS ++ posE ++ prS ++ prE

theorem flatDom_eq (aS aE B nS nE cS cE : ℕ) :
    flatDom aS aE B nS nE cS cE =
      let pS := procLocsCode aS B nS cS
      let pE := procLocsCode aE B nE cE
      let mS := pS.length
      let mE := pE.length
      ((List.range mS).flatMap fun p =>
          (List.range aS).flatMap fun a =>
            List.replicate (digitAt (B + 1) (pS[p]?.getD 0) a) (DataWord.relActS a, p)) ++
      ((List.range mE).flatMap fun p =>
          (List.range aE).flatMap fun a =>
            List.replicate (digitAt (B + 1) (pE[p]?.getD 0) a) (DataWord.relActE a, mS + p)) ++
      ((List.range mS).map fun p => (DataWord.relProcS, p)) ++
      ((List.range mE).map fun p => (DataWord.relProcE, mS + p)) := by rfl

/-- Boolean evaluation of an `FO[~]` atomic relation on `flatDom`. -/
def flatRelBool (dom : List (ℕ × ℕ)) (M enc r : ℕ) (args : List ℕ) : Bool :=
  let D := dom.length
  match args with
  | [x] =>
    if x < M then
      let v := digitAt (D + 1) enc x
      if v = 0 then false
      else match dom[v - 1]? with
        | some (tag, _) => decide (tag = r)
        | none => false
    else false
  | [x, y] =>
    if r = DataWord.relSim && x < M && y < M then
      let vx := digitAt (D + 1) enc x
      let vy := digitAt (D + 1) enc y
      if vx = 0 || vy = 0 then false
      else match dom[vx - 1]?, dom[vy - 1]? with
        | some (_, px), some (_, py) => decide (px = py)
        | _, _ => false
    else false
  | _ => false

theorem flatRelBool_eq (dom : List (ℕ × ℕ)) (M enc r : ℕ) (args : List ℕ) :
    flatRelBool dom M enc r args =
      let D := dom.length
      match args with
      | [x] =>
        if x < M then
          let v := digitAt (D + 1) enc x
          if v = 0 then false
          else match dom[v - 1]? with
            | some (tag, _) => decide (tag = r)
            | none => false
        else false
      | [x, y] =>
        if r = DataWord.relSim && x < M && y < M then
          let vx := digitAt (D + 1) enc x
          let vy := digitAt (D + 1) enc y
          if vx = 0 || vy = 0 then false
          else match dom[vx - 1]?, dom[vy - 1]? with
            | some (_, px), some (_, py) => decide (px = py)
            | _, _ => false
        else false
      | _ => false := by rfl

/-- Truth table of `φ` on flat `FO[~]` structure `dom` over all assignments to variables `< M`. -/
def evalTable (dom : List (ℕ × ℕ)) (M : ℕ) : RawFormula → List Bool
  | .falsum => List.replicate ((dom.length + 1) ^ M) false
  | .equal x y =>
    (List.range ((dom.length + 1) ^ M)).map fun enc =>
      if x < M && y < M then
        let vx := digitAt (dom.length + 1) enc x
        let vy := digitAt (dom.length + 1) enc y
        decide (0 < vx) && decide (vx = vy)
      else false
  | .rel r args =>
    (List.range ((dom.length + 1) ^ M)).map fun enc => flatRelBool dom M enc r args
  | .imp φ ψ =>
    let t1 := evalTable dom M φ
    let t2 := evalTable dom M ψ
    (List.range ((dom.length + 1) ^ M)).map fun enc =>
      !(t1[enc]?.getD false) || t2[enc]?.getD false
  | .all x φ =>
    let t := evalTable dom M φ
    let D := dom.length
    (List.range ((D + 1) ^ M)).map fun enc =>
      if x < M then
        (List.range D).all fun d => t[setDigit (D + 1) enc x (d + 1)]?.getD false
      else true

theorem evalTable_falsum (dom : List (ℕ × ℕ)) (M : ℕ) :
    evalTable dom M .falsum = List.replicate ((dom.length + 1) ^ M) false := by rfl

theorem evalTable_equal (dom : List (ℕ × ℕ)) (M x y : ℕ) :
    evalTable dom M (.equal x y) =
      (List.range ((dom.length + 1) ^ M)).map fun enc =>
        if x < M && y < M then
          let vx := digitAt (dom.length + 1) enc x
          let vy := digitAt (dom.length + 1) enc y
          decide (0 < vx) && decide (vx = vy)
        else false := by rfl

theorem evalTable_rel (dom : List (ℕ × ℕ)) (M r : ℕ) (args : List ℕ) :
    evalTable dom M (.rel r args) =
      (List.range ((dom.length + 1) ^ M)).map fun enc => flatRelBool dom M enc r args := by rfl

theorem evalTable_imp (dom : List (ℕ × ℕ)) (M : ℕ) (φ ψ : RawFormula) :
    evalTable dom M (.imp φ ψ) =
      (List.range ((dom.length + 1) ^ M)).map fun enc =>
        !((evalTable dom M φ)[enc]?.getD false) || (evalTable dom M ψ)[enc]?.getD false := by rfl

theorem evalTable_all (dom : List (ℕ × ℕ)) (M x : ℕ) (φ : RawFormula) :
    evalTable dom M (.all x φ) =
      (List.range ((dom.length + 1) ^ M)).map fun enc =>
        if x < M then
          (List.range dom.length).all fun d =>
            (evalTable dom M φ)[setDigit (dom.length + 1) enc x (d + 1)]?.getD false
        else true := by rfl

private lemma evalTable_length (dom : List (ℕ × ℕ)) (M : ℕ) (φ : RawFormula) :
    (evalTable dom M φ).length = (dom.length + 1) ^ M := by
  cases φ <;> simp [evalTable]

private def flatEvents (aS aE B nS nE cS cE : ℕ) :
    List (Event aS aE (procLocsCode aS B nS cS).length (procLocsCode aE B nE cE).length 0) :=
  let pS := procLocsCode aS B nS cS
  let pE := procLocsCode aE B nE cE
  let evS : List (Event aS aE pS.length pE.length 0) :=
    (List.finRange pS.length).flatMap fun p =>
      let l := pS[p.val]
      (List.finRange aS).flatMap fun a =>
        List.replicate (digitAt (B + 1) l a.val) (.inl (a, .inl p))
  let evE : List (Event aS aE pS.length pE.length 0) :=
    (List.finRange pE.length).flatMap fun p =>
      let l := pE[p.val]
      (List.finRange aE).flatMap fun a =>
        List.replicate (digitAt (B + 1) l a.val) (.inr (a, .inl p))
  evS ++ evE

private def flatWord (aS aE B nS nE cS cE : ℕ) :
    DataWord aS aE (procLocsCode aS B nS cS).length (procLocsCode aE B nE cE).length 0 :=
  .fin (flatEvents aS aE B nS nE cS cE)

private def flatDomPair {aS aE mS mE : ℕ} (w : DataWord aS aE mS mE 0) : w.Dom → ℕ × ℕ
  | .inl i =>
    match w.eventAt i with
    | .inl (a, .inl p) => (DataWord.relActS a.val, p.val)
    | .inl (_, .inr p) => Fin.elim0 p
    | .inr (a, .inl p) => (DataWord.relActE a.val, mS + p.val)
    | .inr (_, .inr p) => Fin.elim0 p
  | .inr (.inl p) => (DataWord.relProcS, p.val)
  | .inr (.inr (.inl p)) => (DataWord.relProcE, mS + p.val)
  | .inr (.inr (.inr p)) => Fin.elim0 p

private lemma flatDomPair_snd_eq_iff {aS aE mS mE : ℕ} (w : DataWord aS aE mS mE 0)
    (d₁ d₂ : w.Dom) :
    (flatDomPair w d₁).2 = (flatDomPair w d₂).2 ↔ w.domProc d₁ = w.domProc d₂ := by
  have hval : ∀ d : w.Dom,
      (∃ p : Fin mS, w.domProc d = .inl p ∧ (flatDomPair w d).2 = p.val) ∨
      (∃ p : Fin mE, w.domProc d = .inr (.inl p) ∧ (flatDomPair w d).2 = mS + p.val) := by
    intro d
    rcases d with i | (p | (p | p))
    · cases h : w.eventAt i with
      | inl s =>
        rcases s with ⟨a, p | p⟩
        · left; exact ⟨p, by simp [DataWord.domProc_inl, h], by simp [flatDomPair, h]⟩
        · exact Fin.elim0 p
      | inr e =>
        rcases e with ⟨a, p | p⟩
        · right; exact ⟨p, by simp [DataWord.domProc_inl, h], by simp [flatDomPair, h]⟩
        · exact Fin.elim0 p
    · left; exact ⟨p, DataWord.domProc_inr _, rfl⟩
    · right; exact ⟨p, DataWord.domProc_inr _, rfl⟩
    · exact Fin.elim0 p
  rcases hval d₁ with ⟨p₁, hp1, hv1⟩ | ⟨p₁, hp1, hv1⟩ <;>
    rcases hval d₂ with ⟨p₂, hp2, hv2⟩ | ⟨p₂, hp2, hv2⟩ <;>
    rw [hp1, hp2, hv1, hv2]
  · simp [Fin.ext_iff]
  · constructor <;> intro h
    · omega
    · cases h
  · constructor <;> intro h
    · omega
    · cases h
  · simp [Fin.ext_iff]

private lemma flatDomPair_fst_eq_iff {aS aE mS mE : ℕ} (w : DataWord aS aE mS mE 0)
    (d : w.Dom) {r : ℕ} (hr : (r, 1) ∈ vocabSet aS aE false false) :
    (flatDomPair w d).1 = r ↔ w.interp r [d] := by
  have hmem := mem_vocabSet_foeq_iff.mp hr
  rcases hmem with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨_, h6, hmod, _⟩ | ⟨_, h6, hmod, _⟩
  · omega
  · rw [DataWord.interp_procS]
    rcases d with i | (p | (p | p))
    · cases h : w.eventAt i with
      | inl s =>
        rcases s with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActS_eq, DataWord.relProcS_eq]
          constructor
          · intro h'; omega
          · rintro ⟨_, h'⟩; cases h'
        · exact Fin.elim0 p
      | inr e =>
        rcases e with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActE_eq, DataWord.relProcS_eq]
          constructor
          · intro h'; omega
          · rintro ⟨_, h'⟩; cases h'
        · exact Fin.elim0 p
    · simp [flatDomPair]
    · simp [flatDomPair, DataWord.relProcE_eq, DataWord.relProcS_eq]
    · exact Fin.elim0 p
  · rw [DataWord.interp_procE]
    rcases d with i | (p | (p | p))
    · cases h : w.eventAt i with
      | inl s =>
        rcases s with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActS_eq, DataWord.relProcE_eq]
          constructor
          · intro h'; omega
          · rintro ⟨_, h'⟩; cases h'
        · exact Fin.elim0 p
      | inr e =>
        rcases e with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActE_eq, DataWord.relProcE_eq]
          constructor
          · intro h'; omega
          · rintro ⟨_, h'⟩; cases h'
        · exact Fin.elim0 p
    · simp [flatDomPair, DataWord.relProcS_eq, DataWord.relProcE_eq]
    · simp [flatDomPair]
    · exact Fin.elim0 p
  · rw [DataWord.interp_procSE]
    constructor
    · intro h
      rcases d with i | (p | (p | p))
      · cases he : w.eventAt i with
        | inl s =>
          rcases s with ⟨a, p | p⟩
          · simp only [flatDomPair, he, DataWord.relActS_eq, DataWord.relProcSE_eq] at h; omega
          · exact Fin.elim0 p
        | inr e =>
          rcases e with ⟨a, p | p⟩
          · simp only [flatDomPair, he, DataWord.relActE_eq, DataWord.relProcSE_eq] at h; omega
          · exact Fin.elim0 p
      · simp [flatDomPair, DataWord.relProcS_eq, DataWord.relProcSE_eq] at h
      · simp [flatDomPair, DataWord.relProcE_eq, DataWord.relProcSE_eq] at h
      · exact Fin.elim0 p
    · rintro ⟨p, _⟩; exact Fin.elim0 p
  · generalize hact : (r - 6) / 2 = act
    have hreq : r = DataWord.relActS act := by rw [DataWord.relActS_eq]; omega
    subst hreq
    rw [DataWord.interp_actS]
    rcases d with i | (p | (p | p))
    · cases h : w.eventAt i with
      | inl s =>
        rcases s with ⟨a, p | p⟩
        · simp [flatDomPair, h, DataWord.relActS_eq]
        · exact Fin.elim0 p
      | inr e =>
        rcases e with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActE_eq, DataWord.relActS_eq]
          constructor
          · intro heq; omega
          · rintro ⟨_, h1, _, _, h2, _⟩; cases h1; rw [h] at h2; cases h2
        · exact Fin.elim0 p
    · simp only [flatDomPair, DataWord.relProcS_eq, DataWord.relActS_eq]
      constructor
      · intro heq; omega
      · rintro ⟨_, h1, _⟩; cases h1
    · simp only [flatDomPair, DataWord.relProcE_eq, DataWord.relActS_eq]
      constructor
      · intro heq; omega
      · rintro ⟨_, h1, _⟩; cases h1
    · exact Fin.elim0 p
  · generalize hact : (r - 6) / 2 = act
    have hreq : r = DataWord.relActE act := by rw [DataWord.relActE_eq]; omega
    subst hreq
    rw [DataWord.interp_actE]
    rcases d with i | (p | (p | p))
    · cases h : w.eventAt i with
      | inl s =>
        rcases s with ⟨a, p | p⟩
        · simp only [flatDomPair, h, DataWord.relActE_eq, DataWord.relActS_eq]
          constructor
          · intro heq; omega
          · rintro ⟨_, h1, _, _, h2, _⟩; cases h1; rw [h] at h2; cases h2
        · exact Fin.elim0 p
      | inr e =>
        rcases e with ⟨a, p | p⟩
        · simp [flatDomPair, h, DataWord.relActE_eq]
        · exact Fin.elim0 p
    · simp only [flatDomPair, DataWord.relProcS_eq, DataWord.relActE_eq]
      constructor
      · intro heq; omega
      · rintro ⟨_, h1, _⟩; cases h1
    · simp only [flatDomPair, DataWord.relProcE_eq, DataWord.relActE_eq]
      constructor
      · intro heq; omega
      · rintro ⟨_, h1, _⟩; cases h1
    · exact Fin.elim0 p

private lemma list_flatMap_finRange_eq {α : Type*} (m : ℕ) (f : ℕ → List α) :
    (List.finRange m).flatMap (fun i : Fin m => f i.val) = (List.range m).flatMap f := by
  have h1 : (List.finRange m).map Fin.val = List.range m := List.map_coe_finRange_eq_range
  rw [← h1, List.flatMap_map]

private lemma flatDom_eq_map_domList (aS aE B nS nE cS cE : ℕ) :
    ∃ domList : List (flatWord aS aE B nS nE cS cE).Dom,
      domList.Nodup ∧
      (∀ d : (flatWord aS aE B nS nE cS cE).Dom, d ∈ domList) ∧
      flatDom aS aE B nS nE cS cE = domList.map (flatDomPair (flatWord aS aE B nS nE cS cE)) := by
  set pS := procLocsCode aS B nS cS
  set pE := procLocsCode aE B nE cE
  let posList : List (flatWord aS aE B nS nE cS cE).Dom :=
    (List.finRange (flatEvents aS aE B nS nE cS cE).length).map fun i => .inl i
  let prSList : List (flatWord aS aE B nS nE cS cE).Dom :=
    (List.finRange pS.length).map fun p => .inr (.inl p)
  let prEList : List (flatWord aS aE B nS nE cS cE).Dom :=
    (List.finRange pE.length).map fun p => .inr (.inr (.inl p))
  let domList : List (flatWord aS aE B nS nE cS cE).Dom := posList ++ prSList ++ prEList
  refine ⟨domList, ?_, ?_, ?_⟩
  · have hnd1 : posList.Nodup :=
      (List.nodup_finRange _).map fun _ _ h => Sum.inl.inj h
    have hnd2 : prSList.Nodup :=
      (List.nodup_finRange _).map fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
    have hnd3 : prEList.Nodup :=
      (List.nodup_finRange _).map fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
    refine ((hnd1.append hnd2 ?_).append hnd3 ?_)
    · intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨_, _, h⟩ := List.mem_map.mp hx2
      cases h
    · intro x hx12 hx3
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx3
      rcases List.mem_append.mp hx12 with hx1 | hx2
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hx1; cases h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp hx2; cases h
  · intro d
    rcases d with i | (p | (p | p))
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
    · exact Fin.elim0 p
  · let g : Event aS aE pS.length pE.length 0 → ℕ × ℕ := fun e => match e with
      | .inl (a, .inl p) => (DataWord.relActS a.val, p.val)
      | .inl (_, .inr p) => Fin.elim0 p
      | .inr (a, .inl p) => (DataWord.relActE a.val, pS.length + p.val)
      | .inr (_, .inr p) => Fin.elim0 p
    have hmap_pos : posList.map (flatDomPair (flatWord aS aE B nS nE cS cE)) =
        (flatEvents aS aE B nS nE cS cE).map g := by
      let evs := flatEvents aS aE B nS nE cS cE
      have hofFn : (List.finRange evs.length).map (fun i : Fin evs.length => evs[i.val]) = evs := by
        rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
      have hpos : posList.map (flatDomPair (flatWord aS aE B nS nE cS cE)) =
          (List.finRange evs.length).map (fun i : Fin evs.length =>
            flatDomPair (flatWord aS aE B nS nE cS cE) (.inl i)) := by
        dsimp only [posList]
        exact List.map_map
          (f := fun i : Fin evs.length => (.inl i : (flatWord aS aE B nS nE cS cE).Dom))
          (g := flatDomPair (flatWord aS aE B nS nE cS cE))
      have hrhs : evs.map g =
          ((List.finRange evs.length).map fun i : Fin evs.length => g evs[i.val]) := by
        conv_lhs => rw [← hofFn]
        rw [List.map_map]; rfl
      rw [hpos, hrhs]
      refine List.map_congr_left fun i _ => ?_
      simp only [flatDomPair, flatWord, DataWord.eventAt_fin, g, evs]
      rcases (flatEvents aS aE B nS nE cS cE)[i.val] with ⟨_, _ | p⟩ | ⟨_, _ | p⟩
      · rfl
      · exact Fin.elim0 p
      · rfl
      · exact Fin.elim0 p
    have hmap_prS : prSList.map (flatDomPair (flatWord aS aE B nS nE cS cE)) =
        (List.range pS.length).map fun p => (DataWord.relProcS, p) := by
      dsimp only [prSList]
      rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    have hmap_prE : prEList.map (flatDomPair (flatWord aS aE B nS nE cS cE)) =
        (List.range pE.length).map fun p => (DataWord.relProcE, pS.length + p) := by
      dsimp only [prEList]
      rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    dsimp only [domList]
    rw [List.map_append, List.map_append, hmap_pos, hmap_prS, hmap_prE]
    unfold flatDom flatEvents
    simp only [List.map_append, List.map_flatMap, List.map_replicate, List.append_assoc]
    congr 1
    · rw [← list_flatMap_finRange_eq]
      refine List.flatMap_congr fun p _ => ?_
      have hget : pS[p.val]?.getD 0 = pS[p.val] := by
        rw [List.getElem?_eq_getElem p.isLt]; rfl
      rw [hget, ← list_flatMap_finRange_eq]
    · congr 1
      rw [← list_flatMap_finRange_eq]
      refine List.flatMap_congr fun p _ => ?_
      have hget : pE[p.val]?.getD 0 = pE[p.val] := by
        rw [List.getElem?_eq_getElem p.isLt]; rfl
      rw [hget, ← list_flatMap_finRange_eq]

private lemma evalTable_spec (aS aE B nS nE cS cE M : ℕ) :
    ∀ (φ : RawFormula),
      φ.varBound ≤ M →
      (∀ a ∈ φ.atoms, a ∈ vocabSet aS aE false false) →
      ∀ (domList : List (flatWord aS aE B nS nE cS cE).Dom),
        domList.Nodup →
        (∀ d, d ∈ domList) →
        (hdom : flatDom aS aE B nS nE cS cE =
          domList.map (flatDomPair (flatWord aS aE B nS nE cS cE))) →
        ∀ (enc : ℕ) (henc : enc < (domList.length + 1) ^ M),
          ((evalTable (flatDom aS aE B nS nE cS cE) M φ)[enc]'(by
              rw [evalTable_length, hdom, List.length_map]; exact henc) =
            true) ↔
          realizeOpt (flatWord aS aE B nS nE cS cE).interp φ (fun x =>
            if x < M then
              let v := digitAt (domList.length + 1) enc x
              if hv : 0 < v then domList[v - 1]? else none
            else none) := by
  set w := flatWord aS aE B nS nE cS cE
  set dom := flatDom aS aE B nS nE cS cE
  intro φ
  induction φ with
  | falsum =>
    intro _ _ domList _ _ hdom enc henc
    simp [evalTable, realizeOpt_falsum]
  | equal x y =>
    intro hvb _ domList hnd _ hdom enc henc
    have hD : dom.length = domList.length := by rw [hdom, List.length_map]
    have hx : x < M := by simp only [RawFormula.varBound] at hvb; omega
    have hy : y < M := by simp only [RawFormula.varBound] at hvb; omega
    have hlt_x : digitAt (domList.length + 1) enc x < domList.length + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    have hlt_y : digitAt (domList.length + 1) enc y < domList.length + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    simp only [evalTable, List.getElem_map, List.getElem_range, hD, hx, hy, decide_true,
      Bool.and_self, ite_true, Bool.and_eq_true, decide_eq_true_eq, realizeOpt_equal]
    constructor
    · rintro ⟨hpos, heq⟩
      have hx1 : digitAt (domList.length + 1) enc x - 1 < domList.length := by omega
      have hy1 : digitAt (domList.length + 1) enc y - 1 < domList.length := by omega
      refine ⟨domList[digitAt (domList.length + 1) enc x - 1],
        domList[digitAt (domList.length + 1) enc y - 1], ?_, ?_, ?_⟩
      · simp [hpos, List.getElem?_eq_getElem hx1]
      · simp [show 0 < digitAt (domList.length + 1) enc y by omega, List.getElem?_eq_getElem hy1]
      · simp [heq]
    · rintro ⟨d₁, d₂, h1, h2, rfl⟩
      by_cases hpx : 0 < digitAt (domList.length + 1) enc x
      · by_cases hpy : 0 < digitAt (domList.length + 1) enc y
        · have hx1 : digitAt (domList.length + 1) enc x - 1 < domList.length := by omega
          have hy1 : digitAt (domList.length + 1) enc y - 1 < domList.length := by omega
          simp only [dite_eq_left hpx, List.getElem?_eq_getElem hx1, Option.some.injEq] at h1
          simp only [dite_eq_left hpy, List.getElem?_eq_getElem hy1, Option.some.injEq] at h2
          have heq_sub : digitAt (domList.length + 1) enc x - 1 =
              digitAt (domList.length + 1) enc y - 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
          exact ⟨hpx, by omega⟩
        · simp [hpy] at h2
      · simp [hpx] at h1
  | rel r args =>
    intro hvb hat domList _ _ hdom enc henc
    have hD : dom.length = domList.length := by rw [hdom, List.length_map]
    simp only [evalTable, List.getElem_map, List.getElem_range, realizeOpt_rel]
    have hmem := mem_vocabSet_foeq_iff.mp (hat (r, args.length) (by simp [RawFormula.atoms]))
    have hat_r : (r, args.length) ∈ vocabSet aS aE false false :=
      hat (r, args.length) (by simp [RawFormula.atoms])
    cases args with
    | nil => rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    | cons x rest =>
      cases rest with
      | nil =>
        have hx : x < M := by
          simp only [RawFormula.varBound, List.map_cons, List.map_nil, List.foldr_cons,
            List.foldr_nil] at hvb
          omega
        have hlt_x : digitAt (domList.length + 1) enc x < domList.length + 1 :=
          Nat.mod_lt _ (Nat.succ_pos _)
        unfold flatRelBool
        simp only [hD, hx, ite_true, List.map_cons, List.map_nil]
        by_cases hpx : digitAt (domList.length + 1) enc x = 0
        · simp only [hpx, ite_true, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro ms hms
          rcases ms with _ | ⟨a, _ | _⟩ <;> simp at hms
        · have hx1 : digitAt (domList.length + 1) enc x - 1 < domList.length := by omega
          have hpos : 0 < digitAt (domList.length + 1) enc x := by omega
          have hdom_get : dom[digitAt (domList.length + 1) enc x - 1]? =
              some (flatDomPair w domList[digitAt (domList.length + 1) enc x - 1]) := by
            rw [hdom, List.getElem?_map, List.getElem?_eq_getElem hx1]; rfl
          simp only [hpx, ite_false, hdom_get, decide_eq_true_eq, dite_eq_left hpos,
            List.getElem?_eq_getElem hx1]
          rw [flatDomPair_fst_eq_iff w _ hat_r]
          constructor
          · intro hI; exact ⟨[domList[digitAt (domList.length + 1) enc x - 1]], rfl, hI⟩
          · rintro ⟨ms, hms, hI⟩
            rcases ms with _ | ⟨a, _ | _⟩ <;> simp only [List.map_nil, List.map_cons,
              List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
            subst hms; exact hI
      | cons y rest2 =>
        cases rest2 with
        | nil =>
          have hr_sim : r = DataWord.relSim := by
            rcases hmem with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rfl
            all_goals simp at h
          subst hr_sim
          have hx : x < M := by
            simp only [RawFormula.varBound, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_nil] at hvb
            omega
          have hy : y < M := by
            simp only [RawFormula.varBound, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_nil] at hvb
            omega
          have hlt_x : digitAt (domList.length + 1) enc x < domList.length + 1 :=
            Nat.mod_lt _ (Nat.succ_pos _)
          have hlt_y : digitAt (domList.length + 1) enc y < domList.length + 1 :=
            Nat.mod_lt _ (Nat.succ_pos _)
          unfold flatRelBool
          simp only [hD, hx, hy, decide_true, Bool.and_self, ite_true, List.map_cons, List.map_nil]
          by_cases hpx : digitAt (domList.length + 1) enc x = 0
          · simp only [hpx, decide_true, Bool.true_or, ite_true, Bool.false_eq_true, false_iff,
              not_exists, not_and]
            intro ms hms
            rcases ms with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hms
          · by_cases hpy : digitAt (domList.length + 1) enc y = 0
            · simp only [hpx, hpy, decide_false, decide_true, Bool.false_or, ite_true,
                Bool.false_eq_true, false_iff, not_exists, not_and]
              intro ms hms
              rcases ms with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hms
            · have hx1 : digitAt (domList.length + 1) enc x - 1 < domList.length := by omega
              have hy1 : digitAt (domList.length + 1) enc y - 1 < domList.length := by omega
              have hposx : 0 < digitAt (domList.length + 1) enc x := by omega
              have hposy : 0 < digitAt (domList.length + 1) enc y := by omega
              have hdom_x : dom[digitAt (domList.length + 1) enc x - 1]? =
                  some (flatDomPair w domList[digitAt (domList.length + 1) enc x - 1]) := by
                rw [hdom, List.getElem?_map, List.getElem?_eq_getElem hx1]; rfl
              have hdom_y : dom[digitAt (domList.length + 1) enc y - 1]? =
                  some (flatDomPair w domList[digitAt (domList.length + 1) enc y - 1]) := by
                rw [hdom, List.getElem?_map, List.getElem?_eq_getElem hy1]; rfl
              have hnotz : (decide (digitAt (domList.length + 1) enc x = 0) ||
                  decide (digitAt (domList.length + 1) enc y = 0)) = false := by
                simp [hpx, hpy]
              simp only [hnotz, Bool.false_eq_true, ite_false, hdom_x, hdom_y,
                decide_eq_true_eq, dite_eq_left hposx, dite_eq_left hposy,
                List.getElem?_eq_getElem hx1, List.getElem?_eq_getElem hy1]
              rw [flatDomPair_snd_eq_iff, ← DataWord.interp_sim]
              constructor
              · intro hI
                exact ⟨[domList[digitAt (domList.length + 1) enc x - 1],
                  domList[digitAt (domList.length + 1) enc y - 1]], rfl, hI⟩
              · rintro ⟨ms, hms, hI⟩
                rcases ms with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [List.map_nil, List.map_cons,
                  List.cons.injEq, Option.some.injEq, reduceCtorEq, and_true, and_false] at hms
                rcases hms with ⟨rfl, rfl⟩; exact hI
        | cons _ _ =>
          rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  | imp φ₁ φ₂ ih1 ih2 =>
    intro hvb hat domList hnd hmem hdom enc henc
    have hD : dom.length = domList.length := by rw [hdom, List.length_map]
    have hvb1 : φ₁.varBound ≤ M := by simp only [RawFormula.varBound] at hvb; omega
    have hvb2 : φ₂.varBound ≤ M := by simp only [RawFormula.varBound] at hvb; omega
    have hlen1 : enc < (evalTable dom M φ₁).length := by rw [evalTable_length, hD]; exact henc
    have hlen2 : enc < (evalTable dom M φ₂).length := by rw [evalTable_length, hD]; exact henc
    have h1 := ih1 hvb1 (fun a ha => hat a (List.mem_append_left _ ha)) domList hnd hmem hdom enc
      henc
    have h2 := ih2 hvb2 (fun a ha => hat a (List.mem_append_right _ ha)) domList hnd hmem hdom enc
      henc
    simp only [evalTable, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hlen1,
      List.getElem?_eq_getElem hlen2, Option.getD_some, Bool.or_eq_true, Bool.not_eq_true',
      realizeOpt_imp]
    rw [← h1, ← h2]
    cases (evalTable dom M φ₁)[enc] <;> cases (evalTable dom M φ₂)[enc] <;> simp
  | all x φ ih =>
    intro hvb hat domList hnd hmem hdom enc henc
    have hD : dom.length = domList.length := by rw [hdom, List.length_map]
    have hx : x < M := by simp only [RawFormula.varBound] at hvb; omega
    have hvb' : φ.varBound ≤ M := by simp only [RawFormula.varBound] at hvb; omega
    have hfun : ∀ idx (hidx : idx < domList.length),
        (fun y => if y < M then
          let v := digitAt (domList.length + 1) (setDigit (domList.length + 1) enc x (idx + 1)) y
          if hv : 0 < v then domList[v - 1]? else none else none) =
        Function.update (fun y => if y < M then
          let v := digitAt (domList.length + 1) enc y
          if hv : 0 < v then domList[v - 1]? else none else none) x (some domList[idx]) := by
      intro idx hidx
      funext y
      by_cases hyx : y = x
      · subst hyx
        simp only [hx, ite_true, Function.update_self,
          digitAt_setDigit_self henc hx (Nat.succ_lt_succ hidx)]
        simp [List.getElem?_eq_getElem hidx]
      · rw [Function.update_of_ne hyx]
        by_cases hy : y < M
        · simp only [hy, ite_true, digitAt_setDigit_ne henc hx hy (Nat.succ_lt_succ hidx) hyx]
        · simp only [hy, ite_false]
    simp only [evalTable, List.getElem_map, List.getElem_range, hx, ite_true, hD,
      List.all_eq_true, List.mem_range, realizeOpt_all]
    constructor
    · intro hall d
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem d)
      have hset_lt : setDigit (domList.length + 1) enc x (idx + 1) < (domList.length + 1) ^ M :=
        setDigit_lt henc hx (Nat.succ_lt_succ hidx)
      have hlen_t : setDigit (domList.length + 1) enc x (idx + 1) < (evalTable dom M φ).length := by
        rw [evalTable_length, hD]; exact hset_lt
      have hbd := hall idx hidx
      simp only [List.getElem?_eq_getElem hlen_t, Option.getD_some] at hbd
      have hreal := (ih hvb' hat domList hnd hmem hdom _ hset_lt).mp hbd
      rwa [hfun idx hidx] at hreal
    · intro hall idx hidx
      have hset_lt : setDigit (domList.length + 1) enc x (idx + 1) < (domList.length + 1) ^ M :=
        setDigit_lt henc hx (Nat.succ_lt_succ hidx)
      have hlen_t : setDigit (domList.length + 1) enc x (idx + 1) < (evalTable dom M φ).length := by
        rw [evalTable_length, hD]; exact hset_lt
      simp only [List.getElem?_eq_getElem hlen_t, Option.getD_some]
      rw [ih hvb' hat domList hnd hmem hdom _ hset_lt, hfun idx hidx]
      exact hall domList[idx]

private lemma card_fin_filter_eq_countP' {α : Type*} (L : List α) (P : α → Bool) :
    (Finset.univ.filter fun i : Fin L.length => P L[i.val] = true).card = L.countP P := by
  have h1 : (Finset.univ.filter fun i : Fin L.length => P L[i.val] = true).card =
      ((List.finRange L.length).filter fun i => P L[i.val]).length := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
    congr 1; ext i; simp
  rw [h1, List.countP_eq_length_filter]
  have h2 : (List.finRange L.length).map (fun i : Fin L.length => L[i.val]) = L := by
    rw [← List.ofFn_eq_map]; exact List.ofFn_getElem
  have h3 := List.filter_map (f := fun i : Fin L.length => L[i.val]) (p := P)
    (l := List.finRange L.length)
  calc
    ((List.finRange L.length).filter fun i => P L[i.val]).length
        = (((List.finRange L.length).filter fun i => P L[i.val]).map
            (fun i : Fin L.length => L[i.val])).length := (List.length_map _).symm
    _ = (((List.finRange L.length).map (fun i : Fin L.length => L[i.val])).filter P).length :=
          congrArg List.length h3.symm
    _ = (L.filter P).length := congrArg (fun l => (l.filter P).length) h2

private lemma flatWord_confEqMod (aS aE B nS nE cS cE : ℕ) :
    ConfEqMod B (wordConfS (flatWord aS aE B nS nE cS cE) B) (confOfNat aS B nS cS) ∧
    ConfEqMod B (wordConfE (flatWord aS aE B nS nE cS cE) B) (confOfNat aE B nE cE) := by
  classical
  set pS := procLocsCode aS B nS cS
  set pE := procLocsCode aE B nE cE
  have hS_proc : ∀ p : Fin pS.length, procLocS (flatWord aS aE B nS nE cS cE) B p =
      locOfNat aS B pS[p.val] := by
    intro p
    funext a
    apply Fin.ext
    rw [procLocS_apply, flatWord]
    dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
    have hc := card_fin_filter_eq_countP' (flatEvents aS aE B nS nE cS cE)
      (fun x => decide (x = Sum.inl (a, Sum.inl p)))
    simp only [decide_eq_true_eq] at hc
    rw [hc]
    have hcnt : (flatEvents aS aE B nS nE cS cE).countP
        (fun x => decide (x = Sum.inl (a, Sum.inl p))) = digitAt (B + 1) pS[p.val] a.val := by
      unfold flatEvents
      rw [List.countP_append]
      have hEz : List.countP (fun x : Event aS aE pS.length pE.length 0 =>
            decide (x = Sum.inl (a, Sum.inl p)))
          ((List.finRange pE.length).flatMap fun q => (List.finRange aE).flatMap fun b =>
            List.replicate (digitAt (B + 1) pE[q.val] b.val) (Sum.inr (b, Sum.inl q))) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [List.mem_flatMap, List.mem_replicate] at hx
        obtain ⟨_, _, _, _, _, rfl⟩ := hx; simp
      rw [hEz, add_zero, List.countP_flatMap]
      have hsum : ((List.finRange pS.length).map fun q =>
          ((List.finRange aS).flatMap fun b =>
            List.replicate (digitAt (B + 1) pS[q.val] b.val)
              (Sum.inl (b, Sum.inl q) : Event aS aE pS.length pE.length 0)).countP
              (fun x => decide (x = Sum.inl (a, Sum.inl p)))).sum =
          ∑ q : Fin pS.length, if q = p then digitAt (B + 1) pS[p.val] a.val else 0 := by
        rw [Fin.sum_univ_def]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        rw [List.countP_flatMap]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left rfl]
          have h2 : ((List.finRange aS).map fun b =>
              (List.replicate (digitAt (B + 1) pS[q.val] b.val)
                (Sum.inl (b, Sum.inl q) : Event aS aE pS.length pE.length 0)).countP
                (fun x => decide (x = Sum.inl (a, Sum.inl q)))).sum =
              ∑ b : Fin aS, if b = a then digitAt (B + 1) pS[q.val] b.val else 0 := by
            rw [Fin.sum_univ_def]
            congr 1
            refine List.map_congr_left fun b _ => ?_
            rw [List.countP_replicate]
            by_cases hba : b = a <;> simp [hba]
          simp only [Function.comp_def]
          rw [h2, Finset.sum_ite_eq' Finset.univ a]; simp
        · rw [ite_eq_right hqp]
          refine List.sum_eq_zero fun n hn => ?_
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
          simp only [Function.comp_def, List.countP_replicate, decide_eq_true_eq]
          simp [hqp]
      simp only [Function.comp_def]
      rw [hsum, Finset.sum_ite_eq' Finset.univ p]; simp
    rw [hcnt]
    exact Nat.min_eq_right (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B)))
  have hE_proc : ∀ p : Fin pE.length, procLocE (flatWord aS aE B nS nE cS cE) B p =
      locOfNat aE B pE[p.val] := by
    intro p
    funext a
    apply Fin.ext
    rw [procLocE_apply, flatWord]
    dsimp only [DataWord.pos_fin]; simp only [DataWord.eventAt_fin]
    rw [cappedCard_eq_min_card]
    have hc := card_fin_filter_eq_countP' (flatEvents aS aE B nS nE cS cE)
      (fun x => decide (x = Sum.inr (a, Sum.inl p)))
    simp only [decide_eq_true_eq] at hc
    rw [hc]
    have hcnt : (flatEvents aS aE B nS nE cS cE).countP
        (fun x => decide (x = Sum.inr (a, Sum.inl p))) = digitAt (B + 1) pE[p.val] a.val := by
      unfold flatEvents
      rw [List.countP_append]
      have hSz : List.countP (fun x : Event aS aE pS.length pE.length 0 =>
            decide (x = Sum.inr (a, Sum.inl p)))
          ((List.finRange pS.length).flatMap fun q => (List.finRange aS).flatMap fun b =>
            List.replicate (digitAt (B + 1) pS[q.val] b.val) (Sum.inl (b, Sum.inl q))) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [List.mem_flatMap, List.mem_replicate] at hx
        obtain ⟨_, _, _, _, _, rfl⟩ := hx; simp
      rw [hSz, zero_add, List.countP_flatMap]
      have hsum : ((List.finRange pE.length).map fun q =>
          ((List.finRange aE).flatMap fun b =>
            List.replicate (digitAt (B + 1) pE[q.val] b.val)
              (Sum.inr (b, Sum.inl q) : Event aS aE pS.length pE.length 0)).countP
              (fun x => decide (x = Sum.inr (a, Sum.inl p)))).sum =
          ∑ q : Fin pE.length, if q = p then digitAt (B + 1) pE[p.val] a.val else 0 := by
        rw [Fin.sum_univ_def]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        rw [List.countP_flatMap]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left rfl]
          have h2 : ((List.finRange aE).map fun b =>
              (List.replicate (digitAt (B + 1) pE[q.val] b.val)
                (Sum.inr (b, Sum.inl q) : Event aS aE pS.length pE.length 0)).countP
                (fun x => decide (x = Sum.inr (a, Sum.inl q)))).sum =
              ∑ b : Fin aE, if b = a then digitAt (B + 1) pE[q.val] b.val else 0 := by
            rw [Fin.sum_univ_def]
            congr 1
            refine List.map_congr_left fun b _ => ?_
            rw [List.countP_replicate]
            by_cases hba : b = a <;> simp [hba]
          simp only [Function.comp_def]
          rw [h2, Finset.sum_ite_eq' Finset.univ a]; simp
        · rw [ite_eq_right hqp]
          refine List.sum_eq_zero fun n hn => ?_
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
          simp only [Function.comp_def, List.countP_replicate, decide_eq_true_eq]
          simp [hqp]
      simp only [Function.comp_def]
      rw [hsum, Finset.sum_ite_eq' Finset.univ p]; simp
    rw [hcnt]
    exact Nat.min_eq_right (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B)))
  have hcount_proc : ∀ (d n c : ℕ) (l : Loc d B),
      (Finset.univ.filter fun p : Fin (procLocsCode d B n c).length =>
        locOfNat d B (procLocsCode d B n c)[p.val] = l).card =
        min B (confOfNat d B n c l) := by
    intro d n c l
    have hc := card_fin_filter_eq_countP' (procLocsCode d B n c)
      (fun idx => decide (locOfNat d B idx = l))
    simp only [decide_eq_true_eq] at hc
    rw [hc]
    unfold procLocsCode
    rw [List.countP_flatMap]
    simp only [Function.comp_def]
    rw [list_sum_range_eq_finset_sum]
    let target : Fin ((B + 1) ^ d) := ⟨natOfLoc l, natOfLoc_lt l⟩
    have hcongr : (∑ i : Fin ((B + 1) ^ d),
        (List.replicate (min B (digitAt (n + 1) c i.val)) i.val).countP
          (fun idx => decide (locOfNat d B idx = l))) =
        ∑ i : Fin ((B + 1) ^ d),
          if i = target then min B (digitAt (n + 1) c i.val) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.countP_replicate]
      have hiff : locOfNat d B i.val = l ↔ i = target := by
        constructor
        · intro heq
          have hv : i.val = natOfLoc l := (natOfLoc_locOfNat i.isLt).symm.trans
            (congrArg natOfLoc heq)
          exact Fin.ext hv
        · intro heq; rw [heq]; exact locOfNat_natOfLoc l
      by_cases hi : i = target
      · simp [hi, target, locOfNat_natOfLoc]
      · simp [hi, mt hiff.mp hi]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ target]
    simp [target, confOfNat]
  refine ⟨confEqMod_iff.mpr fun l => ?_, confEqMod_iff.mpr fun l => ?_⟩
  · rw [wordConfS_eq_hist, hist_apply]
    simp_rw [hS_proc]
    rw [hcount_proc aS nS cS l]
    exact Nat.min_eq_right (Nat.min_le_left _ _)
  · rw [wordConfE_eq_hist, hist_apply]
    simp_rw [hE_proc]
    rw [hcount_proc aE nE cE l]
    exact Nat.min_eq_right (Nat.min_le_left _ _)

/-- Decidable winning-configuration predicate for `gameOfFormula aS aE φ`. -/
def isWinCodeBool (aS aE : ℕ) (φ : RawFormula) (nS nE cS cE : ℕ) : Bool :=
  (evalTable (flatDom aS aE φ.quantifierDepth nS nE cS cE) φ.varBound φ)[0]?.getD false

theorem isWinCodeBool_eq (aS aE : ℕ) (φ : RawFormula) (nS nE cS cE : ℕ) :
    isWinCodeBool aS aE φ nS nE cS cE =
      (evalTable (flatDom aS aE φ.quantifierDepth nS nE cS cE) φ.varBound φ)[0]?.getD false := by
  rfl

theorem isWinCodeBool_eq_true_iff {aS aE nS nE cS cE : ℕ} {φ : RawFormula}
    (hφ : IsFOeq aS aE φ) :
    isWinCodeBool aS aE φ nS nE cS cE = true ↔
      (gameOfFormula aS aE φ).IsWinConf
        (confOfNat aS φ.quantifierDepth nS cS) (confOfNat aE φ.quantifierDepth nE cE) := by
  set B := φ.quantifierDepth
  obtain ⟨domList, hnd, hmem, hdom⟩ := flatDom_eq_map_domList aS aE B nS nE cS cE
  have h0_lt : 0 < (domList.length + 1) ^ φ.varBound := Nat.pos_of_ne_zero (by positivity)
  have hlen : 0 < (evalTable (flatDom aS aE B nS nE cS cE) φ.varBound φ).length := by
    rw [evalTable_length, hdom, List.length_map]; exact h0_lt
  unfold isWinCodeBool
  rw [List.getElem?_eq_getElem hlen, Option.getD_some,
    evalTable_spec aS aE B nS nE cS cE φ.varBound φ le_rfl hφ.atoms_subset domList hnd hmem hdom 0
      h0_lt]
  have hnone : (fun x => if x < φ.varBound then
      let v := digitAt (domList.length + 1) 0 x
      if hv : 0 < v then domList[v - 1]? else none else none) = fun _ => none := by
    funext x
    by_cases hx : x < φ.varBound <;> simp [hx, digitAt]
  rw [hnone, ← DataWord.models_iff]
  obtain ⟨hS, hE⟩ := flatWord_confEqMod aS aE B nS nE cS cE
  exact (gameOfFormula_isWinConf_iff_of_confEqMod (flatWord aS aE B nS nE cS cE) hφ _ _ hS hE).symm

end Papers.arxiv_2307_04499

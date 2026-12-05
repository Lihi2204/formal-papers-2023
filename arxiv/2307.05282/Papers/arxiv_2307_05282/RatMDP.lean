module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Gerlach, Oyendrila Dobe, Erika
   Ábrahám, Ezio Bartocci, Borzoo Bonakdarpour, "Introducing Asynchronicity to Probabilistic
   Hyperproperties", arXiv:2307.05282, https://arxiv.org/abs/2307.05282. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05282.HyperPCTLEmbed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
import Mathlib.Data.Rat.Cast.Defs

/-!
# Finite Rational MDPs and Computable Bipartite Double Cover

This module defines finite MDPs with rational transition probabilities (`RatMDP`), proves a
`Primcodable RatMDP` instance via reduced `RawRat` pairs (without orphan instances on
`Init`/`Mathlib` types), and implements the computable rational bipartite-cover translation
`RatMDP.bipartiteCover` + `RatMDP.translateRatHyperPCTL` bridging HyperPCTL and AHyperPCTL
model checking for Theorem 1 (`main.tex:1009-1014`) and Section 5 (`main.tex:1101-1315`).

## Main definitions

* `RatMDP`: finite MDP over `Fin nStates`, `AP = ℕ`, `Fin nActs` with rational transitions.
* `RatMDP.toMDP`: canonical coercion to `MDP (Fin M.nStates) ℕ (Fin M.nActs)`.
* `RatMDP.bipartiteCover`, `RatMDP.translateRatHyperPCTL`: computable rational double cover.
* `HyperPCTLModelChecking`, `AHyperPCTLModelChecking`: formal decision problems on
  `RatMDP × RatHyperPCTLFormula ℕ` and `RatMDP × RatAHyperPCTLFormula ℕ`.

## Main results

* `RatMDP.bipartiteCover_satisfies_iff`: exact preservation of HyperPCTL truth under
  `RatMDP.bipartiteCover` and `RatMDP.translateRatHyperPCTL`.
* `primrec_ratMDP_bipartiteCover`: `RatMDP.bipartiteCover` is primitive recursive.
-/

public section

namespace Papers.arxiv_2307_05282

open scoped BigOperators

/-! ### Raw Rational Representation (Zero Orphan Instances) -/

section RawRat

/-- Raw pair encoding of a rational number: `((neg, numNatAbs), den)`. -/
abbrev RawRat : Type := (Bool × ℕ) × ℕ

/-- Validity predicate for canonical reduced fractions in `RawRat`. -/
def validRawRat (r : RawRat) : Prop :=
  0 < r.2 ∧ (r.1.1 = true → 0 < r.1.2) ∧ Nat.Coprime r.1.2 r.2

theorem validRawRat_iff (r : RawRat) :
    validRawRat r ↔ 0 < r.2 ∧ (r.1.1 = true → 0 < r.1.2) ∧ Nat.Coprime r.1.2 r.2 := by
  unfold validRawRat; rfl

instance : DecidablePred validRawRat := fun r =>
  inferInstanceAs (Decidable (0 < r.2 ∧ (r.1.1 = true → 0 < r.1.2) ∧ Nat.Coprime r.1.2 r.2))

/-- Encode a rational number into its canonical `RawRat`. -/
def ratToRaw (q : ℚ) : RawRat :=
  ((decide (q.num < 0), q.num.natAbs), q.den)

@[simp]
theorem ratToRaw_zero : ratToRaw (0 : ℚ) = ((false, 0), 1) := by
  unfold ratToRaw; rfl

@[simp]
theorem ratToRaw_one : ratToRaw (1 : ℚ) = ((false, 1), 1) := by
  unfold ratToRaw; rfl

theorem validRawRat_ratToRaw (q : ℚ) : validRawRat (ratToRaw q) := by
  refine ⟨q.pos, fun h => ?_, q.reduced⟩
  simp only [ratToRaw, decide_eq_true_eq] at h
  exact Int.natAbs_pos.2 (by omega)

/-- Decode a valid `RawRat` back to `ℚ`. -/
def rawToRat (r : RawRat) (hr : validRawRat r) : ℚ :=
  ⟨if r.1.1 then -(r.1.2 : ℤ) else (r.1.2 : ℤ), r.2, Nat.ne_of_gt hr.1, by
    cases h : r.1.1 <;> simpa [h] using hr.2.2⟩

theorem rawToRat_ratToRaw (q : ℚ) : rawToRat (ratToRaw q) (validRawRat_ratToRaw q) = q := by
  apply Rat.ext
  · by_cases h : q.num < 0
    · simp only [rawToRat, ratToRaw, h, decide_true, ↓reduceIte]
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h), neg_neg]
    · simp only [rawToRat, ratToRaw, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Int.natAbs_of_nonneg (not_lt.1 h)
  · rfl

theorem ratToRaw_rawToRat (r : RawRat) (hr : validRawRat r) :
    ratToRaw (rawToRat r hr) = r := by
  rcases r with ⟨⟨neg, num⟩, den⟩
  have hpos := hr.2.1
  cases neg
  · simp only [ratToRaw, rawToRat, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
    have hnn : ¬ ((num : ℤ) < 0) := by omega
    simp [hnn]
  · have hnum : 0 < num := hpos rfl
    simp only [ratToRaw, rawToRat, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    simp [hnum]

theorem rawToRat_eq_div_of_nonneg (r : RawRat) (hr : validRawRat r) (hnn : r.1.1 = false) :
    rawToRat r hr = (r.1.2 : ℚ) / (r.2 : ℚ) := by
  have hden : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hr.1)
  have hnum : (rawToRat r hr).num = (r.1.2 : ℤ) := by simp [rawToRat, hnn]
  have hd : (rawToRat r hr).den = r.2 := rfl
  rw [← Rat.num_div_den (rawToRat r hr), hnum, hd]
  simp

private theorem nat_coprime_iff_bdd (a b : ℕ) :
    Nat.Coprime a b ↔
      (a = 0 ∧ b = 1) ∨ (0 < a ∧ ∀ d < a + 1, 2 ≤ d → ¬ (a % d = 0 ∧ b % d = 0)) := by
  constructor
  · intro hc
    by_cases ha : a = 0
    · left; refine ⟨ha, ?_⟩; subst ha; simpa using hc
    · right
      refine ⟨Nat.pos_of_ne_zero ha, fun d _ hd ⟨hda, hdb⟩ => ?_⟩
      have hd1 : d ∣ a := Nat.dvd_of_mod_eq_zero hda
      have hd2 : d ∣ b := Nat.dvd_of_mod_eq_zero hdb
      have hdg : d ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
      rw [hc.gcd_eq_one] at hdg
      have := Nat.le_of_dvd Nat.one_pos hdg
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hno⟩)
    · exact (Nat.coprime_zero_left 1).2 rfl
    · rw [Nat.Coprime]
      by_contra hne
      have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have hgle : Nat.gcd a b ≤ a := Nat.gcd_le_left b ha
      have hg2 : 2 ≤ Nat.gcd a b := by omega
      exact hno (Nat.gcd a b) (by omega) hg2
        ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
          Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

theorem primrecRel_coprime : PrimrecRel Nat.Coprime := by
  have hinner : PrimrecRel (fun (d : ℕ) (n : ℕ) =>
      2 ≤ d → ¬ (n.unpair.1 % d = 0 ∧ n.unpair.2 % d = 0)) := by
    have hle : PrimrecPred (fun q : ℕ × ℕ => 2 ≤ q.1) :=
      Primrec.nat_le.comp (Primrec.const 2) Primrec.fst
    have hunp : Primrec (fun q : ℕ × ℕ => q.2.unpair) :=
      Primrec.unpair.comp Primrec.snd
    have hmod1 : PrimrecPred (fun q : ℕ × ℕ => q.2.unpair.1 % q.1 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp hunp) Primrec.fst) (Primrec.const 0)
    have hmod2 : PrimrecPred (fun q : ℕ × ℕ => q.2.unpair.2 % q.1 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp hunp) Primrec.fst) (Primrec.const 0)
    exact (hle.not.or (hmod1.and hmod2).not).of_eq fun q => by
      simp only [not_and, imp_iff_not_or]
  have hfor : PrimrecRel (fun (k : ℕ) (n : ℕ) =>
      ∀ d < k, 2 ≤ d → ¬ (n.unpair.1 % d = 0 ∧ n.unpair.2 % d = 0)) :=
    PrimrecRel.forall_lt hinner
  have hbdd : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ d < p.1 + 1, 2 ≤ d → ¬ (p.1 % d = 0 ∧ p.2 % d = 0)) :=
    (hfor.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).of_eq fun p => by
        simp [Nat.unpair_pair]
  have h1 : PrimrecPred (fun p : ℕ × ℕ => p.1 = 0 ∧ p.2 = 1) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
      (Primrec.eq.comp Primrec.snd (Primrec.const 1))
  have h2 : PrimrecPred (fun p : ℕ × ℕ => 0 < p.1) :=
    Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst
  exact (h1.or (h2.and hbdd)).of_eq fun p => (nat_coprime_iff_bdd p.1 p.2).symm

theorem primrecPred_validRawRat : PrimrecPred validRawRat := by
  have h1 : PrimrecPred (fun r : RawRat => 0 < r.2) :=
    Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd
  have h2 : PrimrecPred (fun r : RawRat => r.1.1 = false ∨ 0 < r.1.2) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const false)).or
      (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.fst))
  have h3 : PrimrecPred (fun r : RawRat => Nat.Coprime r.1.2 r.2) :=
    primrecRel_coprime.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (h1.and (h2.and h3)).of_eq fun r => by
    simp only [validRawRat]
    cases r.1.1 <;> simp

/-- Pure-`ℕ` test checking whether a list of nonnegative `RawRat` fractions sums to `1`. -/
def rawListSumEqOne (probs : List RawRat) : Prop :=
  let D := probs.foldl (fun acc r => acc * r.2) 1
  probs.foldl (fun acc r => acc + r.1.2 * (D / r.2)) 0 = D

instance : DecidablePred rawListSumEqOne := fun probs =>
  inferInstanceAs (Decidable
    (probs.foldl (fun acc r => acc + r.1.2 * (probs.foldl (fun a q => a * q.2) 1 / r.2)) 0 =
      probs.foldl (fun acc r => acc * r.2) 1))

private theorem foldl_mul_pos (l : List RawRat) (hl : ∀ r ∈ l, 0 < r.2) :
    ∀ acc : ℕ, 0 < acc → 0 < l.foldl (fun a r => a * r.2) acc := by
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih (fun r hr => hl r (List.mem_cons_of_mem x hr)) (acc * x.2)
      (Nat.mul_pos h (hl x List.mem_cons_self))

private theorem dvd_foldl_mul_init (l : List RawRat) :
    ∀ acc : ℕ, acc ∣ l.foldl (fun a r => a * r.2) acc := by
  induction l with
  | nil => intro acc; exact dvd_refl acc
  | cons x xs ih =>
    intro acc
    exact dvd_trans (dvd_mul_right acc x.2) (ih (acc * x.2))

private theorem dvd_foldl_mul_mem (l : List RawRat) :
    ∀ r ∈ l, ∀ acc : ℕ, r.2 ∣ l.foldl (fun a x => a * x.2) acc := by
  induction l with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
    intro r hr acc
    rcases List.mem_cons.1 hr with hrx | hxs
    · subst hrx
      exact dvd_trans (dvd_mul_left r.2 acc) (dvd_foldl_mul_init xs (acc * r.2))
    · exact ih r hxs (acc * x.2)

private theorem foldl_scaled_sum (l : List RawRat) (D : ℕ) (hpos : ∀ r ∈ l, 0 < r.2)
    (hdvd : ∀ r ∈ l, r.2 ∣ D) :
    ∀ k : ℕ, ((l.foldl (fun acc r => acc + r.1.2 * (D / r.2)) k : ℕ) : ℚ) =
      (k : ℚ) + (D : ℚ) * (l.map fun r => (r.1.2 : ℚ) / (r.2 : ℚ)).sum := by
  induction l with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun r hr => hpos r (List.mem_cons_of_mem x hr))
      (fun r hr => hdvd r (List.mem_cons_of_mem x hr)) (k + x.1.2 * (D / x.2))]
    have hx_dvd : x.2 ∣ D := hdvd x List.mem_cons_self
    have hx_pos : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hpos x List.mem_cons_self))
    have hdiv : ((D / x.2 : ℕ) : ℚ) = (D : ℚ) / (x.2 : ℚ) := by
      rcases hx_dvd with ⟨c, hc⟩
      have hx0 : 0 < x.2 := hpos x List.mem_cons_self
      rw [hc, Nat.mul_div_cancel_left c hx0]
      push_cast
      field_simp [hx_pos]
    push_cast
    rw [hdiv]
    ring

theorem rawListSumEqOne_iff (probs : List RawRat) (hpos : ∀ r ∈ probs, 0 < r.2) :
    rawListSumEqOne probs ↔ (probs.map fun r => (r.1.2 : ℚ) / (r.2 : ℚ)).sum = 1 := by
  unfold rawListSumEqOne
  set D := probs.foldl (fun acc r => acc * r.2) 1
  have hDpos : 0 < D := foldl_mul_pos probs hpos 1 Nat.one_pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hDpos)
  have hscaled := foldl_scaled_sum probs D hpos (fun r hr => dvd_foldl_mul_mem probs r hr 1) 0
  simp only [Nat.cast_zero, zero_add] at hscaled
  constructor
  · intro heq
    have hq : (D : ℚ) * (probs.map fun r => (r.1.2 : ℚ) / (r.2 : ℚ)).sum = (D : ℚ) := by
      rw [← hscaled, heq]
    exact mul_left_cancel₀ hDne (by simpa using hq)
  · intro hsum
    have hq : ((probs.foldl (fun acc r => acc + r.1.2 * (D / r.2)) 0 : ℕ) : ℚ) = (D : ℚ) := by
      rw [hscaled, hsum, mul_one]
    exact Nat.cast_injective hq

theorem primrecPred_rawListSumEqOne : PrimrecPred rawListSumEqOne := by
  have hD : Primrec (fun probs : List RawRat => probs.foldl (fun acc r => acc * r.2) 1) :=
    Primrec.list_foldl Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hS : Primrec (fun p : List RawRat × ℕ =>
      p.1.foldl (fun acc r => acc + r.1.2 * (p.2 / r.2)) 0) :=
    Primrec.list_foldl Primrec.fst (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  exact Primrec.eq.comp (hS.comp (Primrec.pair Primrec.id hD)) hD

end RawRat

/-! ### Finite Rational MDPs (`RatMDP`) and `Primcodable RatMDP` -/

section RatMDPSec

/-- A finite MDP over `Fin nStates`, `AP = ℕ`, `Fin nActs` with rational transition
probabilities (`main.tex:602-615`, restricted to rational probabilities for computability). -/
@[ext]
structure RatMDP where
  /-- Number of states `|S| > 0`. -/
  nStates : ℕ
  /-- The state space is nonempty. -/
  nStates_pos : 0 < nStates
  /-- Number of actions `|Act| > 0`. -/
  nActs : ℕ
  /-- The action set is nonempty. -/
  nActs_pos : 0 < nActs
  /-- Finite list of atomic propositions holding at each state. -/
  labels : Fin nStates → List ℕ
  /-- Rational transition probability `P(s, α, s') ∈ ℚ`. -/
  trans : Fin nStates → Fin nActs → Fin nStates → ℚ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s α s', 0 ≤ trans s α s'
  /-- Every state has at least one enabled action (probabilities summing to `1`). -/
  enabled_nonempty : ∀ s, ∃ α, ∑ s', trans s α s' = 1
  /-- Every action either sums to `1` (enabled) or sums to `0` (disabled). -/
  sum_eq_one_or_zero : ∀ s α, ∑ s', trans s α s' = 1 ∨ ∑ s', trans s α s' = 0

namespace RatMDP

instance (M : RatMDP) : Nonempty (Fin M.nStates) := ⟨⟨0, M.nStates_pos⟩⟩
instance (M : RatMDP) : Nonempty (Fin M.nActs) := ⟨⟨0, M.nActs_pos⟩⟩

/-- Convert a `RatMDP` into a real-valued `MDP (Fin M.nStates) ℕ (Fin M.nActs)`. -/
def toMDP (M : RatMDP) : MDP (Fin M.nStates) ℕ (Fin M.nActs) where
  label s := {a | a ∈ M.labels s}
  trans s α s' := (M.trans s α s' : ℝ)
  trans_nonneg s α s' := Rat.cast_nonneg.2 (M.trans_nonneg s α s')
  enabled_nonempty s := by
    rcases M.enabled_nonempty s with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    rw [← Rat.cast_sum, hα, Rat.cast_one]
  sum_eq_one_or_zero s α := by
    rcases M.sum_eq_one_or_zero s α with h | h
    · left; rw [← Rat.cast_sum, h, Rat.cast_one]
    · right; rw [← Rat.cast_sum, h, Rat.cast_zero]

@[simp]
theorem toMDP_label (M : RatMDP) (s : Fin M.nStates) (a : ℕ) :
    a ∈ M.toMDP.label s ↔ a ∈ M.labels s := by
  unfold toMDP; rfl

@[simp]
theorem toMDP_trans (M : RatMDP) (s : Fin M.nStates) (α : Fin M.nActs) (s' : Fin M.nStates) :
    M.toMDP.trans s α s' = (M.trans s α s' : ℝ) := by
  unfold toMDP; rfl

end RatMDP

/-- Raw flat representation of `RatMDP` built from `Primcodable` types. -/
abbrev RawRatMDP : Type := ℕ × ℕ × List (List ℕ) × List (List (List RawRat))

/-- Validity predicate for a `RawRatMDP`. -/
def validRawRatMDP (r : RawRatMDP) : Prop :=
  let nS := r.1
  let nA := r.2.1
  let lbls := r.2.2.1
  let mat := r.2.2.2
  0 < nS ∧ 0 < nA ∧ lbls.length = nS ∧ mat.length = nS ∧
  (∀ row ∈ mat,
    row.length = nA ∧
    (∀ probs ∈ row,
      probs.length = nS ∧
      (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
      ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) ∧
    (∃ probs ∈ row, rawListSumEqOne probs))

instance : DecidablePred validRawRatMDP := fun r =>
  inferInstanceAs (Decidable
    (0 < r.1 ∧ 0 < r.2.1 ∧ r.2.2.1.length = r.1 ∧ r.2.2.2.length = r.1 ∧
    (∀ row ∈ r.2.2.2,
      row.length = r.2.1 ∧
      (∀ probs ∈ row,
        probs.length = r.1 ∧
        (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
        ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) ∧
      (∃ probs ∈ row, rawListSumEqOne probs))))

theorem primrecPred_validRawRatMDP : PrimrecPred validRawRatMDP := by
  have hq : PrimrecPred (fun q : RawRat => validRawRat q ∧ q.1.1 = false) :=
    primrecPred_validRawRat.and
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const false))
  have hq0 : PrimrecPred (fun q : RawRat => q.1.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
  have hprobs : PrimrecRel (fun (probs : List RawRat) (nS : ℕ) =>
      probs.length = nS ∧
      (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
      ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) := by
    have h1 : PrimrecPred (fun p : List RawRat × ℕ => p.1.length = p.2) :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
    have h2 : PrimrecPred (fun p : List RawRat × ℕ => ∀ q ∈ p.1, validRawRat q ∧ q.1.1 = false) :=
      (PrimrecPred.forall_mem_list hq).comp Primrec.fst
    have h3 : PrimrecPred (fun p : List RawRat × ℕ =>
        (∀ q ∈ p.1, q.1.2 = 0) ∨ rawListSumEqOne p.1) :=
      ((PrimrecPred.forall_mem_list hq0).comp Primrec.fst).or
        (primrecPred_rawListSumEqOne.comp Primrec.fst)
    exact h1.and (h2.and h3)
  have hrow : PrimrecRel (fun (row : List (List RawRat)) (dims : ℕ × ℕ) =>
      row.length = dims.2 ∧
      (∀ probs ∈ row,
        probs.length = dims.1 ∧
        (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
        ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) ∧
      (∃ probs ∈ row, rawListSumEqOne probs)) := by
    have h1 : PrimrecPred (fun p : List (List RawRat) × (ℕ × ℕ) => p.1.length = p.2.2) :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have h2 : PrimrecPred (fun p : List (List RawRat) × (ℕ × ℕ) =>
        ∀ probs ∈ p.1,
          probs.length = p.2.1 ∧
          (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
          ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) :=
      (PrimrecRel.forall_mem_list hprobs).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h3 : PrimrecPred (fun p : List (List RawRat) × (ℕ × ℕ) =>
        ∃ probs ∈ p.1, rawListSumEqOne probs) :=
      (PrimrecPred.exists_mem_list primrecPred_rawListSumEqOne).comp Primrec.fst
    exact h1.and (h2.and h3)
  have hmat : PrimrecPred (fun r : RawRatMDP =>
      ∀ row ∈ r.2.2.2,
        row.length = r.2.1 ∧
        (∀ probs ∈ row,
          probs.length = r.1 ∧
          (∀ q ∈ probs, validRawRat q ∧ q.1.1 = false) ∧
          ((∀ q ∈ probs, q.1.2 = 0) ∨ rawListSumEqOne probs)) ∧
        (∃ probs ∈ row, rawListSumEqOne probs)) :=
    (PrimrecRel.forall_mem_list hrow).comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h0 : PrimrecPred (fun r : RawRatMDP => 0 < r.1) :=
    Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst
  have h1 : PrimrecPred (fun r : RawRatMDP => 0 < r.2.1) :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)
  have h2 : PrimrecPred (fun r : RawRatMDP => r.2.2.1.length = r.1) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      Primrec.fst
  have h3 : PrimrecPred (fun r : RawRatMDP => r.2.2.2.length = r.1) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      Primrec.fst
  exact h0.and (h1.and (h2.and (h3.and hmat)))

private theorem list_ofFn_sum_rat {n : ℕ} (f : Fin n → ℚ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Flatten a `RatMDP` into a `RawRatMDP`. -/
def ratMDPToRaw (M : RatMDP) : RawRatMDP :=
  (M.nStates, M.nActs, List.ofFn M.labels,
    List.ofFn fun s => List.ofFn fun α => List.ofFn fun s' => ratToRaw (M.trans s α s'))

theorem ratMDPToRaw_eq (M : RatMDP) :
    ratMDPToRaw M = (M.nStates, M.nActs, List.ofFn M.labels,
      List.ofFn fun s => List.ofFn fun α => List.ofFn fun s' => ratToRaw (M.trans s α s')) := by
  unfold ratMDPToRaw; rfl

theorem validRawRatMDP_ratMDPToRaw (M : RatMDP) : validRawRatMDP (ratMDPToRaw M) := by
  refine ⟨M.nStates_pos, M.nActs_pos, List.length_ofFn, List.length_ofFn, ?_⟩
  intro row hrow
  rcases List.mem_ofFn.1 hrow with ⟨s, rfl⟩
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · intro probs hprobs
    rcases List.mem_ofFn.1 hprobs with ⟨α, rfl⟩
    have hq_ok : ∀ q ∈ List.ofFn (fun s' => ratToRaw (M.trans s α s')),
        validRawRat q ∧ q.1.1 = false := by
      intro q hq
      rcases List.mem_ofFn.1 hq with ⟨s', rfl⟩
      refine ⟨validRawRat_ratToRaw _, ?_⟩
      have hnn := M.trans_nonneg s α s'
      have hnum : ¬ ((M.trans s α s').num < 0) := by
        have := Rat.num_nonneg.2 hnn; omega
      simp [ratToRaw, hnum]
    refine ⟨List.length_ofFn, hq_ok, ?_⟩
    rcases M.sum_eq_one_or_zero s α with h1 | h0
    · right
      rw [rawListSumEqOne_iff _ (fun q hq => (hq_ok q hq).1.1)]
      have hmap : ((List.ofFn fun s' => ratToRaw (M.trans s α s')).map
          fun r => (r.1.2 : ℚ) / (r.2 : ℚ)) = List.ofFn (fun s' => M.trans s α s') := by
        rw [List.map_ofFn]
        congr 1; funext s'
        dsimp only [Function.comp_apply]
        have hok := hq_ok _ (List.mem_ofFn.2 ⟨s', rfl⟩)
        rw [← rawToRat_eq_div_of_nonneg _ hok.1 hok.2, rawToRat_ratToRaw]
      rw [hmap, list_ofFn_sum_rat, h1]
    · left
      intro q hq
      rcases List.mem_ofFn.1 hq with ⟨s', rfl⟩
      have hle : M.trans s α s' = 0 := by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => M.trans_nonneg s α j) |>.1 h0 s'
          (Finset.mem_univ s')
        exact this
      simp [ratToRaw, hle]
  · rcases M.enabled_nonempty s with ⟨α, hα⟩
    refine ⟨List.ofFn fun s' => ratToRaw (M.trans s α s'), List.mem_ofFn.2 ⟨α, rfl⟩, ?_⟩
    have hq_ok : ∀ q ∈ List.ofFn (fun s' => ratToRaw (M.trans s α s')),
        validRawRat q ∧ q.1.1 = false := by
      intro q hq
      rcases List.mem_ofFn.1 hq with ⟨s', rfl⟩
      refine ⟨validRawRat_ratToRaw _, ?_⟩
      have hnum : ¬ ((M.trans s α s').num < 0) := by
        have := Rat.num_nonneg.2 (M.trans_nonneg s α s'); omega
      simp [ratToRaw, hnum]
    rw [rawListSumEqOne_iff _ (fun q hq => (hq_ok q hq).1.1)]
    have hmap : ((List.ofFn fun s' => ratToRaw (M.trans s α s')).map
        fun r => (r.1.2 : ℚ) / (r.2 : ℚ)) = List.ofFn (fun s' => M.trans s α s') := by
      rw [List.map_ofFn]
      congr 1; funext s'
      dsimp only [Function.comp_apply]
      have hok := hq_ok _ (List.mem_ofFn.2 ⟨s', rfl⟩)
      rw [← rawToRat_eq_div_of_nonneg _ hok.1 hok.2, rawToRat_ratToRaw]
    rw [hmap, list_ofFn_sum_rat, hα]

/-- Reconstruct a `RatMDP` from a valid `RawRatMDP`. -/
def rawToRatMDP (r : RawRatMDP) (hr : validRawRatMDP r) : RatMDP where
  nStates := r.1
  nStates_pos := hr.1
  nActs := r.2.1
  nActs_pos := hr.2.1
  labels s := r.2.2.1[s.1]'(by rw [hr.2.2.1]; exact s.2)
  trans s α s' :=
    let row := r.2.2.2[s.1]'(by rw [hr.2.2.2.1]; exact s.2)
    have hrow := hr.2.2.2.2 row (List.getElem_mem _)
    let probs := row[α.1]'(by rw [hrow.1]; exact α.2)
    have hprobs := hrow.2.1 probs (List.getElem_mem _)
    let q := probs[s'.1]'(by rw [hprobs.1]; exact s'.2)
    rawToRat q (hprobs.2.1 q (List.getElem_mem _)).1
  trans_nonneg s α s' := by
    dsimp only
    let row := r.2.2.2[s.1]'(by rw [hr.2.2.2.1]; exact s.2)
    have hrow := hr.2.2.2.2 row (List.getElem_mem _)
    let probs := row[α.1]'(by rw [hrow.1]; exact α.2)
    have hprobs := hrow.2.1 probs (List.getElem_mem _)
    let q := probs[s'.1]'(by rw [hprobs.1]; exact s'.2)
    have hq := hprobs.2.1 q (List.getElem_mem _)
    rw [rawToRat_eq_div_of_nonneg q hq.1 hq.2]
    positivity
  enabled_nonempty s := by
    let row := r.2.2.2[s.1]'(by rw [hr.2.2.2.1]; exact s.2)
    have hrow := hr.2.2.2.2 row (List.getElem_mem _)
    rcases hrow.2.2 with ⟨probs, hmem, hsum1⟩
    rcases List.getElem_of_mem hmem with ⟨a, ha, rfl⟩
    refine ⟨⟨a, by rw [← hrow.1]; exact ha⟩, ?_⟩
    have hprobs := hrow.2.1 _ hmem
    have h1 := (rawListSumEqOne_iff _ (fun q hq => (hprobs.2.1 q hq).1.1)).1 hsum1
    rw [← list_ofFn_sum_rat]
    have hmap : List.ofFn (fun s' : Fin r.1 =>
        rawToRat (row[a][s'.1]'(by rw [hprobs.1]; exact s'.2))
          (hprobs.2.1 _ (List.getElem_mem _)).1) =
        row[a].map (fun q => (q.1.2 : ℚ) / (q.2 : ℚ)) := by
      refine List.ext_getElem (by simp [hprobs.1]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      have hq := hprobs.2.1 _ (List.getElem_mem (by simpa using hi2))
      exact rawToRat_eq_div_of_nonneg _ hq.1 hq.2
    rw [hmap, h1]
  sum_eq_one_or_zero s α := by
    let row := r.2.2.2[s.1]'(by rw [hr.2.2.2.1]; exact s.2)
    have hrow := hr.2.2.2.2 row (List.getElem_mem _)
    let probs := row[α.1]'(by rw [hrow.1]; exact α.2)
    have hprobs := hrow.2.1 probs (List.getElem_mem _)
    rcases hprobs.2.2 with h0 | h1
    · right
      refine Finset.sum_eq_zero fun s' _ => ?_
      dsimp only
      have hq := hprobs.2.1 (probs[s'.1]'(by rw [hprobs.1]; exact s'.2)) (List.getElem_mem _)
      rw [rawToRat_eq_div_of_nonneg _ hq.1 hq.2, h0 _ (List.getElem_mem _)]
      simp
    · left
      have h1' := (rawListSumEqOne_iff _ (fun q hq => (hprobs.2.1 q hq).1.1)).1 h1
      rw [← list_ofFn_sum_rat]
      have hmap : List.ofFn (fun s' : Fin r.1 =>
          rawToRat (probs[s'.1]'(by rw [hprobs.1]; exact s'.2))
            (hprobs.2.1 _ (List.getElem_mem _)).1) =
          probs.map (fun q => (q.1.2 : ℚ) / (q.2 : ℚ)) := by
        refine List.ext_getElem (by simp [hprobs.1]) fun i hi1 hi2 => ?_
        simp only [List.getElem_ofFn, List.getElem_map]
        have hq := hprobs.2.1 _ (List.getElem_mem (by simpa using hi2))
        exact rawToRat_eq_div_of_nonneg _ hq.1 hq.2
      rw [hmap, h1']

/-- Bijection between `RatMDP` and valid `RawRatMDP` values. -/
def ratMDPEquivRaw : RatMDP ≃ { r : RawRatMDP // validRawRatMDP r } where
  toFun M := ⟨ratMDPToRaw M, validRawRatMDP_ratMDPToRaw M⟩
  invFun r := rawToRatMDP r.1 r.2
  left_inv M := by
    cases M with
    | mk nS hS nA hA lbls tr hnn hen hsum =>
      dsimp only [rawToRatMDP, ratMDPToRaw]
      congr 1
      · funext s; simp
      · funext s α s'; simp [rawToRat_ratToRaw]
  right_inv r := by
    rcases r with ⟨⟨nS, nA, lbls, mat⟩, hr⟩
    apply Subtype.ext
    simp only [ratMDPToRaw, rawToRatMDP]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · refine List.ext_getElem (by simp [hr.2.2.1]) fun i hi1 hi2 => by simp
    · refine List.ext_getElem (by simp [hr.2.2.2.1]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]
      have hrow := hr.2.2.2.2 mat[i] (List.getElem_mem hi2)
      refine List.ext_getElem (by simp [hrow.1]) fun j hj1 hj2 => ?_
      simp only [List.getElem_ofFn]
      have hprobs := hrow.2.1 mat[i][j] (List.getElem_mem hj2)
      refine List.ext_getElem (by simp [hprobs.1]) fun k hk1 hk2 => ?_
      simp only [List.getElem_ofFn]
      exact ratToRaw_rawToRat _ (hprobs.2.1 _ (List.getElem_mem hk2)).1

instance : Primcodable RatMDP :=
  let _ : Primcodable { r : RawRatMDP // validRawRatMDP r } :=
    Primcodable.subtype primrecPred_validRawRatMDP
  Primcodable.ofEquiv { r : RawRatMDP // validRawRatMDP r } ratMDPEquivRaw

theorem primrec_ratMDP_iff {α : Type*} [Primcodable α] {f : α → RatMDP} :
    Primrec f ↔ Primrec (fun a => ratMDPToRaw (f a)) := by
  let _ : Primcodable { r : RawRatMDP // validRawRatMDP r } :=
    Primcodable.subtype primrecPred_validRawRatMDP
  have h1 : Primrec f ↔ Primrec (fun a => ratMDPEquivRaw (f a)) :=
    (Primrec.of_equiv_iff (α := { r : RawRatMDP // validRawRatMDP r }) ratMDPEquivRaw).symm
  have h2 : Primrec (fun a => ratMDPEquivRaw (f a)) ↔
      Primrec (fun a => (ratMDPEquivRaw (f a)).1) :=
    (Primrec.subtype_val_iff (hp := primrecPred_validRawRatMDP)).symm
  exact h1.trans h2

end RatMDPSec

/-! ### Formal Decision Problems and Computable Bipartite Cover on `RatMDP` -/

section DecisionProblems

/-- The HyperPCTL model checking decision problem on finite rational MDPs
(`main.tex:1009-1014`). -/
def HyperPCTLModelChecking (inst : RatMDP × RatHyperPCTLFormula ℕ) : Prop :=
  inst.1.toMDP.SatisfiesHyperPCTL inst.2.toHyperPCTL

theorem hyperPCTLModelChecking_iff (inst : RatMDP × RatHyperPCTLFormula ℕ) :
    HyperPCTLModelChecking inst ↔ inst.1.toMDP.SatisfiesHyperPCTL inst.2.toHyperPCTL := by
  unfold HyperPCTLModelChecking; rfl

/-- The AHyperPCTL model checking decision problem on finite rational MDPs
(`main.tex:1009-1014`). -/
def AHyperPCTLModelChecking (inst : RatMDP × RatAHyperPCTLFormula ℕ) : Prop :=
  inst.1.toMDP.Satisfies inst.2.toAHyperPCTL

theorem aHyperPCTLModelChecking_iff (inst : RatMDP × RatAHyperPCTLFormula ℕ) :
    AHyperPCTLModelChecking inst ↔ inst.1.toMDP.Satisfies inst.2.toAHyperPCTL := by
  unfold AHyperPCTLModelChecking; rfl

/-- Injective encoding of `BipartiteAP (Fin nS) ℕ` into `ℕ`:
* `orig a ↦ 2 * a + 1`
* `stateTag (s, b) ↦ 2 * (2 * s.1 + (if b then 1 else 0)) + 2`
* `parity ↦ 0` -/
def encBipartiteAP (nS : ℕ) : BipartiteAP (Fin nS) ℕ → ℕ
  | .inl a => 2 * a + 1
  | .inr (.inl (s, b)) => 2 * (2 * s.1 + if b then 1 else 0) + 2
  | .inr (.inr ()) => 0

@[simp]
theorem encBipartiteAP_inl (nS a : ℕ) :
    encBipartiteAP nS (.inl a) = 2 * a + 1 := by
  unfold encBipartiteAP; rfl

@[simp]
theorem encBipartiteAP_inr_inl (nS : ℕ) (s : Fin nS) (b : Bool) :
    encBipartiteAP nS (.inr (.inl (s, b))) = 2 * (2 * s.1 + if b then 1 else 0) + 2 := by
  unfold encBipartiteAP; rfl

@[simp]
theorem encBipartiteAP_inr_inr (nS : ℕ) :
    encBipartiteAP nS (.inr (.inr ())) = 0 := by
  unfold encBipartiteAP; rfl

theorem encBipartiteAP_injective (nS : ℕ) : Function.Injective (encBipartiteAP nS) := by
  rintro (a₁ | ⟨s₁, b₁⟩ | ⟨⟩) (a₂ | ⟨s₂, b₂⟩ | ⟨⟩) h
  · simp only [encBipartiteAP] at h; congr 1; omega
  · simp only [encBipartiteAP] at h; cases b₂ <;> simp at h <;> omega
  · simp only [encBipartiteAP] at h; omega
  · simp only [encBipartiteAP] at h; cases b₁ <;> simp at h <;> omega
  · simp only [encBipartiteAP] at h
    cases b₁ <;> cases b₂ <;> simp at h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by omega)) rfl)
    · omega
    · omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by omega)) rfl)
  · simp only [encBipartiteAP] at h; cases b₁ <;> simp at h
  · simp only [encBipartiteAP] at h; omega
  · simp only [encBipartiteAP] at h; cases b₂ <;> simp at h
  · rfl

/-- Bijection between `Fin (2 * nS)` and `Fin nS × Bool` (`i ↦ (i / 2, i % 2 == 1)`). -/
def finTwoMulEquiv (nS : ℕ) : Fin (2 * nS) ≃ Fin nS × Bool where
  toFun i := (⟨i.1 / 2, by omega⟩, i.1 % 2 == 1)
  invFun sb := ⟨2 * sb.1.1 + if sb.2 then 1 else 0, by
    rcases sb with ⟨s, b⟩; cases b <;> dsimp <;> omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega
  right_inv sb := by
    rcases sb with ⟨s, b⟩
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · exact beq_eq_false_iff_ne.2 (by dsimp; omega)
    · refine Prod.ext (Fin.ext ?_) ?_
      · dsimp; omega
      · exact beq_iff_eq.2 (by dsimp; omega)

/-- Computable rational bipartite double cover of `M : RatMDP` with `2 * M.nStates` states and
atomic propositions encoded in `ℕ` via `encBipartiteAP M.nStates`. -/
def RatMDP.bipartiteCover (M : RatMDP) : RatMDP where
  nStates := 2 * M.nStates
  nStates_pos := by have := M.nStates_pos; omega
  nActs := M.nActs
  nActs_pos := M.nActs_pos
  labels i :=
    let sb := finTwoMulEquiv M.nStates i
    (M.labels sb.1).map (fun a => 2 * a + 1) ++
      [2 * (2 * sb.1.1 + if sb.2 then 1 else 0) + 2] ++
      if sb.2 = false then [0] else []
  trans i α j :=
    let sb := finTwoMulEquiv M.nStates i
    let sb' := finTwoMulEquiv M.nStates j
    if sb'.2 = !sb.2 then M.trans sb.1 α sb'.1 else 0
  trans_nonneg i α j := by
    dsimp only; split_ifs
    · exact M.trans_nonneg _ _ _
    · exact le_refl 0
  enabled_nonempty i := by
    let sb := finTwoMulEquiv M.nStates i
    rcases M.enabled_nonempty sb.1 with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    rw [← Equiv.sum_comp (finTwoMulEquiv M.nStates).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hsum : ∑ x : Fin M.nStates, ∑ b : Bool,
        (if b = !sb.2 then M.trans sb.1 α x else 0) = ∑ x : Fin M.nStates, M.trans sb.1 α x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      cases sb.2 <;> simp
    exact hsum.trans hα
  sum_eq_one_or_zero i α := by
    let sb := finTwoMulEquiv M.nStates i
    rw [← Equiv.sum_comp (finTwoMulEquiv M.nStates).symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hsum : ∑ x : Fin M.nStates, ∑ b : Bool,
        (if b = !sb.2 then M.trans sb.1 α x else 0) = ∑ x : Fin M.nStates, M.trans sb.1 α x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      cases sb.2 <;> simp
    rw [hsum]
    exact M.sum_eq_one_or_zero sb.1 α

/-- Explicit list of all `2 * nS` states of `Fin nS × Bool` used in `translateRatHyperPCTLWith`. -/
def bipartiteStatesList (nS : ℕ) : List (Fin nS × Bool) :=
  (List.finRange nS).flatMap fun s => [(s, false), (s, true)]

theorem bipartiteStatesList_eq (nS : ℕ) :
    bipartiteStatesList nS = (List.finRange nS).flatMap fun s => [(s, false), (s, true)] := by
  unfold bipartiteStatesList; rfl

theorem mem_bipartiteStatesList (nS : ℕ) (sb : Fin nS × Bool) :
    sb ∈ bipartiteStatesList nS := by
  simp only [bipartiteStatesList, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  rcases sb with ⟨s, b⟩
  exact ⟨s, by cases b <;> simp⟩

/-- Translate a `RatHyperPCTLFormula ℕ` into an equivalent `RatAHyperPCTLFormula ℕ` over
`M.bipartiteCover`. -/
def RatMDP.translateRatHyperPCTL (M : RatMDP) (φ : RatHyperPCTLFormula ℕ) :
    RatAHyperPCTLFormula ℕ :=
  (translateRatHyperPCTLWith (bipartiteStatesList M.nStates) φ).mapAP (encBipartiteAP M.nStates)

theorem RatMDP.translateRatHyperPCTL_eq (M : RatMDP) (φ : RatHyperPCTLFormula ℕ) :
    M.translateRatHyperPCTL φ =
      (translateRatHyperPCTLWith (bipartiteStatesList M.nStates) φ).mapAP
        (encBipartiteAP M.nStates) := by
  unfold translateRatHyperPCTL; rfl

/-- State-isomorphism invariance of AHyperPCTL satisfaction. -/
theorem MDP.satisfies_of_equiv {S₁ S₂ AP Act : Type*}
    [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] [Fintype Act] [Nonempty Act]
    (M₁ : MDP S₁ AP Act) (M₂ : MDP S₂ AP Act) (e : S₂ ≃ S₁)
    (hlbl : ∀ i : S₂, M₂.label i = M₁.label (e i))
    (htr : ∀ i α j, M₂.trans i α j = M₁.trans (e i) α (e j))
    (φ : AHyperPCTLFormula AP) :
    M₁.Satisfies φ ↔ M₂.Satisfies φ := by
  let liftS (σ : Scheduler.{0} M₁) : Scheduler.{0} M₂ :=
    { Mode := σ.Mode
      mode_nonempty := σ.mode_nonempty
      modef := fun q i => σ.modef q (e i)
      init := fun i => σ.init (e i)
      act := fun q i α => σ.act q (e i) α
      act_nonneg := fun q i α => σ.act_nonneg q (e i) α
      act_eq_zero_of_not_enabled := fun q i α h => σ.act_eq_zero_of_not_enabled q (e i) α (by
        intro hen
        apply h
        rw [MDP.mem_enabledActions_iff] at hen ⊢
        rw [← Equiv.sum_comp e] at hen
        simpa [htr] using hen)
      sum_act_eq_one := fun q i => σ.sum_act_eq_one q (e i) }
  let dropS (σ : Scheduler.{0} M₂) : Scheduler.{0} M₁ :=
    { Mode := σ.Mode
      mode_nonempty := σ.mode_nonempty
      modef := fun q x => σ.modef q (e.symm x)
      init := fun x => σ.init (e.symm x)
      act := fun q x α => σ.act q (e.symm x) α
      act_nonneg := fun q x α => σ.act_nonneg q (e.symm x) α
      act_eq_zero_of_not_enabled := fun q x α h => σ.act_eq_zero_of_not_enabled q (e.symm x) α (by
        intro hen
        apply h
        rw [MDP.mem_enabledActions_iff] at hen ⊢
        rw [← Equiv.sum_comp e]
        exact (Finset.sum_congr rfl fun j _ => by
          simpa [e.apply_symm_apply] using (htr (e.symm x) α j).symm).trans hen)
      sum_act_eq_one := fun q x => σ.sum_act_eq_one q (e.symm x) }
  let liftT (τ : StutterScheduler.{0} M₁) : StutterScheduler.{0} M₂ :=
    { Mode := τ.Mode
      mode_nonempty := τ.mode_nonempty
      modef := fun q i α => τ.modef q (e i) α
      init := fun i => τ.init (e i)
      act := fun q i α d => τ.act q (e i) α d
      act_nonneg := fun q i α d => τ.act_nonneg q (e i) α d
      act_stutter_add_proceed := fun q i α => τ.act_stutter_add_proceed q (e i) α }
  let dropT (τ : StutterScheduler.{0} M₂) : StutterScheduler.{0} M₁ :=
    { Mode := τ.Mode
      mode_nonempty := τ.mode_nonempty
      modef := fun q x α => τ.modef q (e.symm x) α
      init := fun x => τ.init (e.symm x)
      act := fun q x α d => τ.act q (e.symm x) α d
      act_nonneg := fun q x α d => τ.act_nonneg q (e.symm x) α d
      act_stutter_add_proceed := fun q x α => τ.act_stutter_add_proceed q (e.symm x) α }
  have hlift_drop_S : ∀ σ : Scheduler.{0} M₂, liftS (dropS σ) = σ := by
    intro σ
    cases σ with
    | mk Mode modef init act _ _ _ =>
      dsimp only [liftS, dropS]; congr 1
      · funext q i; exact congrArg (modef q) (e.symm_apply_apply i)
      · funext i; exact congrArg init (e.symm_apply_apply i)
      · funext q i α; exact congrArg (fun x => act q x α) (e.symm_apply_apply i)
  have hlift_drop_T : ∀ τ : StutterScheduler.{0} M₂, liftT (dropT τ) = τ := by
    intro τ
    cases τ with
    | mk Mode modef init act _ _ =>
      dsimp only [liftT, dropT]; congr 1
      · funext q i α; exact congrArg (fun x => modef q x α) (e.symm_apply_apply i)
      · funext i; exact congrArg init (e.symm_apply_apply i)
      · funext q i α d; exact congrArg (fun x => act q x α d) (e.symm_apply_apply i)
  have hstep_map : ∀ (σ : Scheduler.{0} M₁) (τ : StutterScheduler.{0} M₁)
      (z : σ.Mode × τ.Mode × S₂ × StutterDecision),
      ((M₂.stutterStepDTMC (liftS σ) (liftT τ)).chain z).map
          (fun w => (w.1, w.2.1, e w.2.2.1, w.2.2.2)) =
        (M₁.stutterStepDTMC σ τ).chain (z.1, z.2.1, e z.2.2.1, z.2.2.2) := fun σ τ z =>
    MDP.stutterStepDTMC_chain_map_of_equiv M₂ M₁ e htr (liftS σ) σ (liftT τ) τ id id
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) z
  have hfair : ∀ (σ : Scheduler.{0} M₁) (τ : StutterScheduler.{0} M₁),
      M₂.isFairStutter (liftS σ) (liftT τ) ↔ M₁.isFairStutter σ τ := by
    intro σ τ
    rw [MDP.isFairStutter_iff, MDP.isFairStutter_iff]
    let f : σ.Mode × τ.Mode × S₂ × StutterDecision →
        σ.Mode × τ.Mode × S₁ × StutterDecision :=
      fun w => (w.1, w.2.1, e w.2.2.1, w.2.2.2)
    have hpm : ∀ i : S₂,
        (M₁.stutterStepDTMC σ τ).pathMeasure (σ.init (e i), τ.init (e i), e i, .proceed)
          {π | ∃ k, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter} =
        (M₂.stutterStepDTMC (liftS σ) (liftT τ)).pathMeasure
          ((liftS σ).init i, (liftT τ).init i, i, .proceed)
          {π | ∃ k, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter} := by
      intro i
      let _ : MeasurableSpace (σ.Mode × τ.Mode × S₂ × StutterDecision) := ⊤
      let _ : MeasurableSpace (σ.Mode × τ.Mode × S₁ × StutterDecision) := ⊤
      let E : Set (ℕ → σ.Mode × τ.Mode × S₁ × StutterDecision) :=
        {π | ∃ k, ∀ t ≥ k, (π (t + 1)).2.2.2 = .stutter}
      have hm : Measurable (fun (π : ℕ → σ.Mode × τ.Mode × S₂ × StutterDecision)
          (n : ℕ) => f (π n)) :=
        measurable_pi_iff.2 fun n => (Measurable.of_discrete (f := f)).comp (measurable_pi_apply n)
      have hms : MeasurableSet E := by
        have heq : E = ⋃ k : ℕ, ⋂ t : ℕ, ⋂ (_ : t ≥ k),
            (fun π : ℕ → σ.Mode × τ.Mode × S₁ × StutterDecision => π (t + 1)) ⁻¹'
              {w | w.2.2.2 = .stutter} := by ext π; simp [E]
        rw [heq]
        exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
          MeasurableSet.iInter fun _ => MeasurableSet.preimage trivial (measurable_pi_apply (t + 1))
      have hmap := DTMC.pathMeasure_map_comp
        (M₂.stutterStepDTMC (liftS σ) (liftT τ)) (M₁.stutterStepDTMC σ τ) f
        (hstep_map σ τ) ((liftS σ).init i, (liftT τ).init i, i, .proceed)
      have hval := congrArg (fun μ => μ E) hmap
      rw [MeasureTheory.Measure.map_apply hm hms] at hval
      exact hval.symm
    constructor
    · intro h x
      have hx := hpm (e.symm x)
      rw [e.apply_symm_apply] at hx
      rw [hx]
      exact h (e.symm x)
    · intro h i; rw [← hpm i]; exact h (e i)
  let liftExp (e₁ : M₁.Experiment) : M₂.Experiment :=
    ⟨liftS e₁.sched, liftT e₁.stut, (e₁.state.1, e₁.state.2.1, e.symm e₁.state.2.2)⟩
  have hstut : ∀ {nSt nSu : ℕ} (stEnv : Fin nSt → Scheduler.{0} M₁ × S₁)
      (exps : Fin nSu → M₁.Experiment) (ψ : StutterFormula AP nSt nSu),
      M₁.satStutter stEnv exps ψ ↔
        M₂.satStutter (fun i => (liftS (stEnv i).1, e.symm (stEnv i).2))
          (fun i => liftExp (exps i)) ψ := by
    intro nSt nSu stEnv exps ψ
    have hsnoc : ∀ {nSu' : ℕ} (exps' : Fin nSu' → M₁.Experiment) (x : M₁.Experiment),
        (fun i => liftExp (@Fin.snoc _ (fun _ => M₁.Experiment) exps' x i)) =
          @Fin.snoc _ (fun _ => M₂.Experiment) (fun i => liftExp (exps' i)) (liftExp x) := by
      intro nSu' exps' x
      funext i; refine Fin.lastCases ?_ ?_ i <;> simp
    have hdropExp : ∀ (v : Fin nSt) (τ₂ : StutterScheduler.{0} M₂),
        liftExp ⟨(stEnv v).1, dropT τ₂,
          ((stEnv v).1.init (stEnv v).2, (dropT τ₂).init (stEnv v).2, (stEnv v).2)⟩ =
        ⟨liftS (stEnv v).1, τ₂,
          ((liftS (stEnv v).1).init (e.symm (stEnv v).2), τ₂.init (e.symm (stEnv v).2),
            e.symm (stEnv v).2)⟩ := by
      intro v τ₂
      have ht := hlift_drop_T τ₂
      cases τ₂ with
      | mk Mode modef init act _ _ =>
        dsimp only [liftExp, liftS, liftT, dropT]
        congr 1
        simp [e.apply_symm_apply]
    have hliftExp : ∀ (v : Fin nSt) (τ₁ : StutterScheduler.{0} M₁),
        liftExp ⟨(stEnv v).1, τ₁,
          ((stEnv v).1.init (stEnv v).2, τ₁.init (stEnv v).2, (stEnv v).2)⟩ =
        ⟨liftS (stEnv v).1, liftT τ₁,
          ((liftS (stEnv v).1).init (e.symm (stEnv v).2), (liftT τ₁).init (e.symm (stEnv v).2),
            e.symm (stEnv v).2)⟩ := by
      intro v τ₁
      dsimp only [liftExp, liftS, liftT]
      simp [e.apply_symm_apply]
    induction ψ with
    | forallStut v ψ ih =>
      rw [MDP.satStutter_forallStut, MDP.satStutter_forallStut]
      constructor
      · intro h τ₂ hfair₂
        have h1 := h (dropT τ₂) ((hfair _ _).1 (by rwa [hlift_drop_T]))
        have hih := (ih _).1 h1
        rwa [hsnoc, hdropExp] at hih
      · intro h τ₁ hfair₁
        have h2 := h (liftT τ₁) ((hfair _ _).2 hfair₁)
        refine (ih _).2 ?_
        rwa [hsnoc, hliftExp]
    | existsStut v ψ ih =>
      rw [MDP.satStutter_existsStut, MDP.satStutter_existsStut]
      constructor
      · rintro ⟨τ₁, hfair₁, h1⟩
        refine ⟨liftT τ₁, (hfair _ _).2 hfair₁, ?_⟩
        have hih := (ih _).1 h1
        rwa [hsnoc, hliftExp] at hih
      · rintro ⟨τ₂, hfair₂, h2⟩
        refine ⟨dropT τ₂, (hfair _ _).1 (by rwa [hlift_drop_T]), (ih _).2 ?_⟩
        rwa [hsnoc, hdropExp]
    | @ofNQ m ψ =>
      rw [MDP.satStutter_ofNQ, MDP.satStutter_ofNQ]
      let D₂ := M₂.inducedProductDTMC (fun i => liftS (exps i).sched) (fun i => liftT (exps i).stut)
      let D₁ := M₁.inducedProductDTMC (fun i => (exps i).sched) (fun i => (exps i).stut)
      let F : (∀ i : Fin m, (liftS (exps i).sched).Mode × (liftT (exps i).stut).Mode × S₂) →
          (∀ i : Fin m, (exps i).sched.Mode × (exps i).stut.Mode × S₁) :=
        fun y i => ((y i).1, (y i).2.1, e (y i).2.2)
      have hbisim := DTMC.satNQ_of_map_comp D₂ D₁ F
        (fun y => by
          ext ⟨i, a⟩
          change (⟨i, a⟩ : Σ _ : Fin m, AP) ∈ D₂.label y ↔
            (⟨i, a⟩ : Σ _ : Fin m, AP) ∈ D₁.label (F y)
          rw [MDP.inducedProductDTMC_label_iff, MDP.inducedProductDTMC_label_iff, hlbl])
        (fun y => by
          change (D₂.chain y).map F = D₁.chain (F y)
          rw [MDP.inducedProductDTMC_chain_step, MDP.inducedProductDTMC_chain_step]
          refine (pmfPi_map_comp _ (fun i (w : (liftS (exps i).sched).Mode ×
              (liftT (exps i).stut).Mode × S₂) => (w.1, w.2.1, e w.2.2))).trans ?_
          congr 1; funext i
          have hs := hstep_map (exps i).sched (exps i).stut
            ((y i).1, (y i).2.1, (y i).2.2, .proceed)
          have h1 := M₂.stutterStepDTMC_chain_map_proj (liftS (exps i).sched) (liftT (exps i).stut)
            ((y i).1, (y i).2.1, (y i).2.2, .proceed)
          have h2 := M₁.stutterStepDTMC_chain_map_proj (exps i).sched (exps i).stut
            ((y i).1, (y i).2.1, e (y i).2.2, .proceed)
          rw [← h1, PMF.map_comp, ← h2]
          have hcomm :
              ((fun (w : (exps i).sched.Mode × (exps i).stut.Mode × S₂) =>
                  (w.1, w.2.1, e w.2.2)) ∘
                fun (w : (exps i).sched.Mode × (exps i).stut.Mode × S₂ × StutterDecision) =>
                  (w.1, w.2.1, w.2.2.1)) =
              ((fun (w : (exps i).sched.Mode × (exps i).stut.Mode × S₁ × StutterDecision) =>
                  (w.1, w.2.1, w.2.2.1)) ∘
                fun (w : (exps i).sched.Mode × (exps i).stut.Mode × S₂ × StutterDecision) =>
                  (w.1, w.2.1, e w.2.2.1, w.2.2.2)) := rfl
          rw [hcomm, ← PMF.map_comp, hs])
        ψ (fun i => ((exps i).state.1, (exps i).state.2.1, e.symm (exps i).state.2.2))
      have hFx : F (fun i => ((exps i).state.1, (exps i).state.2.1, e.symm (exps i).state.2.2)) =
          fun i => (exps i).state := by
        funext i; simp [F]
      rw [hFx] at hbisim
      exact hbisim.symm
  have hstate : ∀ {nSc nSt : ℕ} (σEnv : Fin nSc → Scheduler.{0} M₁)
      (stEnv : Fin nSt → Scheduler.{0} M₁ × S₁) (ψ : StateFormula AP nSc nSt),
      M₁.satState σEnv stEnv ψ ↔
        M₂.satState (fun i => liftS (σEnv i))
          (fun i => (liftS (stEnv i).1, e.symm (stEnv i).2)) ψ := by
    intro nSc nSt σEnv stEnv ψ
    induction ψ with
    | forallState v ψ ih =>
      rw [MDP.satState_forallState, MDP.satState_forallState]
      constructor
      · intro h i
        have hih := (ih _).1 (h (e i))
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      · intro h x
        have hih := h (e.symm x)
        refine (ih _).2 ?_
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    | existsState v ψ ih =>
      rw [MDP.satState_existsState, MDP.satState_existsState]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨e.symm x, ?_⟩
        have hih := (ih _).1 hx
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      · rintro ⟨i, hi⟩
        refine ⟨e i, (ih _).2 ?_⟩
        convert hi using 1
        funext j; refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro k; simp [Fin.snoc_castSucc]
    | ofStut ψ =>
      rw [MDP.satState_ofStut, MDP.satState_ofStut]
      have hres := hstut stEnv Fin.elim0 ψ
      convert hres using 2
  have hsched : ∀ {nSc : ℕ} (σEnv : Fin nSc → Scheduler.{0} M₁) (ψ : SchedFormula AP nSc),
      M₁.satSched σEnv ψ ↔ M₂.satSched (fun i => liftS (σEnv i)) ψ := by
    intro nSc σEnv ψ
    induction ψ with
    | forallSched ψ ih =>
      rw [MDP.satSched_forallSched, MDP.satSched_forallSched]
      constructor
      · intro h σ₂
        have hih := (ih _).1 (h (dropS σ₂))
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc, hlift_drop_S]
      · intro h σ₁
        have hih := h (liftS σ₁)
        refine (ih _).2 ?_
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    | existsSched ψ ih =>
      rw [MDP.satSched_existsSched, MDP.satSched_existsSched]
      constructor
      · rintro ⟨σ₁, h1⟩
        refine ⟨liftS σ₁, ?_⟩
        have hih := (ih _).1 h1
        convert hih using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      · rintro ⟨σ₂, h2⟩
        refine ⟨dropS σ₂, (ih _).2 ?_⟩
        convert h2 using 1
        funext j; refine Fin.lastCases ?_ ?_ j <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc, hlift_drop_S]
    | ofState ψ =>
      rw [MDP.satSched_ofState, MDP.satSched_ofState]
      have hres := hstate σEnv Fin.elim0 ψ
      convert hres using 2
  rw [MDP.satisfies_iff, MDP.satisfies_iff]
  have hres := hsched Fin.elim0 φ
  convert hres using 2

/-- Exact faithfulness of `RatMDP.bipartiteCover` + `RatMDP.translateRatHyperPCTL` on `RatMDP`. -/
theorem RatMDP.bipartiteCover_satisfies_iff (M : RatMDP) (φ : RatHyperPCTLFormula ℕ) :
    HyperPCTLModelChecking (M, φ) ↔
      AHyperPCTLModelChecking (M.bipartiteCover, M.translateRatHyperPCTL φ) := by
  unfold HyperPCTLModelChecking AHyperPCTLModelChecking
  dsimp only
  rw [ratHyperPCTL_iff_translate_ratAHyperPCTLWith M.toMDP (bipartiteStatesList M.nStates)
    (mem_bipartiteStatesList M.nStates) φ]
  simp only [RatMDP.translateRatHyperPCTL, RatSchedFormula.toSched_mapAP]
  rw [← MDP.satisfies_mapAP_iff M.toMDP.bipartiteCover (encBipartiteAP M.nStates)
      (encBipartiteAP_injective M.nStates)]
  refine MDP.satisfies_of_equiv
    (M.toMDP.bipartiteCover.mapAP (encBipartiteAP M.nStates))
    M.bipartiteCover.toMDP (finTwoMulEquiv M.nStates) ?_ ?_ _
  · intro i
    let i' : Fin (2 * M.nStates) := i
    ext a
    simp only [RatMDP.toMDP_label, MDP.mapAP_label, MDP.bipartiteCover_label, Set.mem_image]
    change a ∈ (M.labels (finTwoMulEquiv M.nStates i').1).map (fun a => 2 * a + 1) ++
        [2 * (2 * (finTwoMulEquiv M.nStates i').1.1 +
          if (finTwoMulEquiv M.nStates i').2 then 1 else 0) + 2] ++
        (if (finTwoMulEquiv M.nStates i').2 = false then [0] else []) ↔
      ∃ x ∈ (Sum.inl '' M.toMDP.label (finTwoMulEquiv M.nStates i').1 ∪
          {Sum.inr (Sum.inl (finTwoMulEquiv M.nStates i'))}) ∪
          (if (finTwoMulEquiv M.nStates i').2 = false then {Sum.inr (Sum.inr ())} else ∅),
        encBipartiteAP M.nStates x = a
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro ((⟨a₀, ha₀, rfl⟩ | rfl) | h0)
      · exact ⟨.inl a₀, Or.inl (Or.inl ⟨a₀, ha₀, rfl⟩), rfl⟩
      · exact ⟨.inr (.inl (finTwoMulEquiv M.nStates i')), Or.inl (Or.inr rfl), rfl⟩
      · cases hb : (finTwoMulEquiv M.nStates i').2
        · simp only [hb, ↓reduceIte, List.mem_singleton] at h0; subst h0
          exact ⟨.inr (.inr ()), Or.inr (by simp), rfl⟩
        · simp [hb] at h0
    · rintro ⟨x, hx, rfl⟩
      rcases hx with (⟨a₀, ha₀, rfl⟩ | rfl) | h0
      · exact Or.inl (Or.inl ⟨a₀, ha₀, rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · cases hb : (finTwoMulEquiv M.nStates i').2
        · simp only [hb, ↓reduceIte, Set.mem_singleton_iff] at h0; subst h0
          exact Or.inr (by simp [encBipartiteAP])
        · simp [hb] at h0
  · intro i α j
    change ((if (finTwoMulEquiv M.nStates j).2 = !(finTwoMulEquiv M.nStates i).2 then
        M.trans (finTwoMulEquiv M.nStates i).1 α (finTwoMulEquiv M.nStates j).1 else 0 : ℚ) : ℝ) =
      (M.toMDP.bipartiteCover.mapAP (encBipartiteAP M.nStates)).trans
        (finTwoMulEquiv M.nStates i) α (finTwoMulEquiv M.nStates j)
    rw [MDP.mapAP_trans, MDP.bipartiteCover_trans, RatMDP.toMDP_trans]
    split_ifs <;> simp

/-- Primitive recursiveness of `RatMDP.bipartiteCover`. -/
theorem primrec_ratMDP_bipartiteCover : Primrec RatMDP.bipartiteCover := by
  rw [primrec_ratMDP_iff]
  have hraw : Primrec (fun M : RatMDP => ratMDPToRaw M) := primrec_ratMDP_iff.1 Primrec.id
  -- Express `ratMDPToRaw M.bipartiteCover` purely in terms of `ratMDPToRaw M`!
  let bipRaw (r : RawRatMDP) : RawRatMDP :=
    let nS := r.1
    let nA := r.2.1
    let lbls := r.2.2.1
    let mat := r.2.2.2
    let newLbls := (List.range (2 * nS)).map fun i =>
      (lbls.getD (i / 2) []).map (fun a => 2 * a + 1) ++
        [2 * (2 * (i / 2) + if i % 2 = 1 then 1 else 0) + 2] ++
        if i % 2 = 0 then [0] else []
    let newMat := (List.range (2 * nS)).map fun i =>
      let row := mat.getD (i / 2) []
      (List.range nA).map fun α =>
        let probs := row.getD α []
        (List.range (2 * nS)).map fun j =>
          if (j % 2 = 1) ↔ (i % 2 ≠ 1) then probs.getD (j / 2) ((false, 0), 1)
          else ((false, 0), 1)
    (2 * nS, nA, newLbls, newMat)
  have heq : ∀ M : RatMDP, bipRaw (ratMDPToRaw M) = ratMDPToRaw M.bipartiteCover := by
    intro M
    simp only [bipRaw, ratMDPToRaw, RatMDP.bipartiteCover]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, finTwoMulEquiv]
      have hi : i / 2 < M.nStates := by simp at hi2; omega
      have hget : (List.ofFn M.labels).getD (i / 2) [] = M.labels ⟨i / 2, hi⟩ := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget]
      by_cases hmod : i % 2 = 1
      · simp [hmod]
      · have heq0 : i % 2 = 0 := by omega
        simp [heq0]
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hi : i / 2 < M.nStates := by simp at hi2; omega
      refine List.ext_getElem (by simp) fun a ha1 ha2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have ha : a < M.nActs := by simpa only [List.length_ofFn] using ha2
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, finTwoMulEquiv]
      have hj : j / 2 < M.nStates := by simp at hj2; omega
      have hget1 : (List.ofFn fun s => List.ofFn fun α => List.ofFn fun s' =>
          ratToRaw (M.trans s α s')).getD (i / 2) [] =
          List.ofFn fun α => List.ofFn fun s' => ratToRaw (M.trans ⟨i / 2, hi⟩ α s') := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hget2 : (List.ofFn fun α => List.ofFn fun s' =>
          ratToRaw (M.trans ⟨i / 2, hi⟩ α s')).getD a [] =
          List.ofFn fun s' => ratToRaw (M.trans ⟨i / 2, hi⟩ ⟨a, ha⟩ s') := by
        simp [List.getD_eq_getElem?_getD, ha]
      have hget3 : (List.ofFn fun s' => ratToRaw (M.trans ⟨i / 2, hi⟩ ⟨a, ha⟩ s')).getD (j / 2)
          ((false, 0), 1) = ratToRaw (M.trans ⟨i / 2, hi⟩ ⟨a, ha⟩ ⟨j / 2, hj⟩) := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hget1, hget2, hget3]
      have hzero : ratToRaw (0 : ℚ) = ((false, 0), 1) := rfl
      cases hi1 : (i % 2 == 1) <;> cases hj1 : (j % 2 == 1)
      · have h1 : ¬ (i % 2 = 1) := beq_eq_false_iff_ne.1 hi1
        have h2 : ¬ (j % 2 = 1) := beq_eq_false_iff_ne.1 hj1
        simp [h1, h2, hi1, hj1, hzero]
      · have h1 : ¬ (i % 2 = 1) := beq_eq_false_iff_ne.1 hi1
        have h2 : j % 2 = 1 := beq_iff_eq.1 hj1
        simp [h1, h2, hi1]
      · have h1 : i % 2 = 1 := beq_iff_eq.1 hi1
        have h2 : ¬ (j % 2 = 1) := beq_eq_false_iff_ne.1 hj1
        simp [h1, h2, hj1]
      · have h1 : i % 2 = 1 := beq_iff_eq.1 hi1
        have h2 : j % 2 = 1 := beq_iff_eq.1 hj1
        simp [h1, h2, hzero]
  have hbip : Primrec bipRaw := by
    have hnS : Primrec (fun r : RawRatMDP => r.1) := Primrec.fst
    have h2nS : Primrec (fun r : RawRatMDP => 2 * r.1) :=
      Primrec.nat_mul.comp (Primrec.const 2) hnS
    have hnA : Primrec (fun r : RawRatMDP => r.2.1) := Primrec.fst.comp Primrec.snd
    have hlbls : Primrec (fun r : RawRatMDP => r.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hmat : Primrec (fun r : RawRatMDP => r.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hnewLbls : Primrec (fun r : RawRatMDP =>
        (List.range (2 * r.1)).map fun i =>
          (r.2.2.1.getD (i / 2) []).map (fun a => 2 * a + 1) ++
            [2 * (2 * (i / 2) + if i % 2 = 1 then 1 else 0) + 2] ++
            if i % 2 = 0 then [0] else []) := by
      refine Primrec.list_map (Primrec.list_range.comp h2nS) ?_
      have hi : Primrec (fun p : RawRatMDP × ℕ => p.2) := Primrec.snd
      have hidiv : Primrec (fun p : RawRatMDP × ℕ => p.2 / 2) :=
        Primrec.nat_div.comp hi (Primrec.const 2)
      have himod : PrimrecPred (fun p : RawRatMDP × ℕ => p.2 % 2 = 1) :=
        Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2)) (Primrec.const 1)
      have himod0 : PrimrecPred (fun p : RawRatMDP × ℕ => p.2 % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2)) (Primrec.const 0)
      have hp1 : Primrec (fun p : RawRatMDP × ℕ =>
          (p.1.2.2.1.getD (p.2 / 2) []).map (fun a => 2 * a + 1)) :=
        Primrec.list_map ((Primrec.list_getD []).comp (hlbls.comp Primrec.fst) hidiv)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
            (Primrec.const 1)).to₂
      have hp2 : Primrec (fun p : RawRatMDP × ℕ =>
          [2 * (2 * (p.2 / 2) + if p.2 % 2 = 1 then 1 else 0) + 2]) :=
        Primrec.list_cons.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hidiv)
                (Primrec.ite himod (Primrec.const 1) (Primrec.const 0))))
            (Primrec.const 2))
          (Primrec.const [])
      have hp3 : Primrec (fun p : RawRatMDP × ℕ => if p.2 % 2 = 0 then [0] else []) :=
        Primrec.ite himod0 (Primrec.const [0]) (Primrec.const [])
      exact (Primrec.list_append.comp (Primrec.list_append.comp hp1 hp2) hp3).to₂
    have hnewMat : Primrec (fun r : RawRatMDP =>
        (List.range (2 * r.1)).map fun i =>
          (List.range r.2.1).map fun α =>
            (List.range (2 * r.1)).map fun j =>
              if (j % 2 = 1) ↔ (i % 2 ≠ 1) then
                ((r.2.2.2.getD (i / 2) []).getD α []).getD (j / 2) ((false, 0), 1)
              else ((false, 0), 1)) := by
      have hentry_fn : Primrec (fun p : (List RawRat × ℕ) × ℕ =>
          if (p.2 % 2 = 1) ↔ (p.1.2 % 2 ≠ 1) then p.1.1.getD (p.2 / 2) ((false, 0), 1)
          else ((false, 0), 1)) := by
        have p1 : PrimrecPred (fun p : (List RawRat × ℕ) × ℕ => p.2 % 2 = 1) :=
          Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)
        have p2 : PrimrecPred (fun p : (List RawRat × ℕ) × ℕ => p.1.2 % 2 ≠ 1) :=
          (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2))
            (Primrec.const 1)).not
        have hcond : PrimrecPred (fun p : (List RawRat × ℕ) × ℕ =>
            (p.2 % 2 = 1) ↔ (p.1.2 % 2 ≠ 1)) :=
          ((p1.and p2).or (p1.not.and p2.not)).of_eq fun _ => by tauto
        have hget : Primrec (fun p : (List RawRat × ℕ) × ℕ =>
            p.1.1.getD (p.2 / 2) ((false, 0), 1)) :=
          (Primrec.list_getD ((false, 0), 1)).comp (Primrec.fst.comp Primrec.fst)
            (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))
        exact Primrec.ite hcond hget (Primrec.const ((false, 0), 1))
      have hmap_j : Primrec (fun q : (ℕ × List RawRat) × ℕ =>
          (List.range q.1.1).map fun j =>
            if (j % 2 = 1) ↔ (q.2 % 2 ≠ 1) then q.1.2.getD (j / 2) ((false, 0), 1)
            else ((false, 0), 1)) :=
        Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
          (hentry_fn.comp (Primrec.pair
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)).to₂
      have hmap_a : Primrec (fun p : RawRatMDP × ℕ =>
          (List.range p.1.2.1).map fun α =>
            (List.range (2 * p.1.1)).map fun j =>
              if (j % 2 = 1) ↔ (p.2 % 2 ≠ 1) then
                ((p.1.2.2.2.getD (p.2 / 2) []).getD α []).getD (j / 2) ((false, 0), 1)
              else ((false, 0), 1)) := by
        refine Primrec.list_map (Primrec.list_range.comp (hnA.comp Primrec.fst)) ?_
        have hprobs : Primrec (fun z : (RawRatMDP × ℕ) × ℕ =>
            (z.1.1.2.2.2.getD (z.1.2 / 2) []).getD z.2 []) :=
          (Primrec.list_getD []).comp
            ((Primrec.list_getD []).comp (hmat.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)))
            Primrec.snd
        exact (hmap_j.comp (Primrec.pair
          (Primrec.pair (h2nS.comp (Primrec.fst.comp Primrec.fst)) hprobs)
          (Primrec.snd.comp Primrec.fst))).to₂
      exact Primrec.list_map (Primrec.list_range.comp h2nS) hmap_a.to₂
    exact Primrec.pair h2nS (Primrec.pair hnA (Primrec.pair hnewLbls hnewMat))
  exact (hbip.comp hraw).of_eq heq

end DecisionProblems

end Papers.arxiv_2307_05282

end

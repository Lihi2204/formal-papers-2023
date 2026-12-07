module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v2), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Data.ENat.Lattice

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import TauCeti.Computability.Primrec.List

/-!
# Section 1: Resource-Bounded Complexity and Computational Depth

Formalization of the time-bounded plain complexity and computational depth part of Section 1
(*Сложность с ограничениями на ресурсы*, compiled lines 94–198) of Alexey Semenov, Alexander
Shen, and Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov and algorithmic
statistics)* (`arXiv:2303.13185v2`), under standard Lean axioms:

- Bounded-step evaluation (`Papers.«arxiv-2303.13185».univPlainStep`) on
  `Computability.univPlainMachine` and `ℕ∞`-valued time-bounded plain complexity $C^t(x)$
  (`Papers.«arxiv-2303.13185».plainComplexityBounded`), with antitonicity, stabilization, and
  $\inf_t C^t(x) = C(x)$.
- Arbitrarily slow decompression (`Papers.«arxiv-2303.13185».exists_computable_slow_decompression`)
  separating $C^{t(n)}(w_n) \ge n$ from $C(w_n) \le \lfloor \log_2 n \rfloor + O(1)$ and
  $K(w_n) \le 2\lfloor \log_2 n \rfloor + O(1)$ for every computable bound $t$.
- Time-$t$ computational depth $D^t(x) = C^t(x) - C(x)$ (`Papers.«arxiv-2303.13185».plainDepth`)
  and Bennett's significance-$s$ depth (`Papers.«arxiv-2303.13185».bennettDepth`).

## Main declarations

- `Papers.«arxiv-2303.13185».univPlainStep`, `Papers.«arxiv-2303.13185».primrec_univPlainStep`,
  `Papers.«arxiv-2303.13185».univPlainStep_mono`,
  `Papers.«arxiv-2303.13185».mem_univPlainMachine_iff_exists_univPlainStep`,
  `Papers.«arxiv-2303.13185».univPlainStep_encodeWithIndex`.
- `Papers.«arxiv-2303.13185».plainComplexityBounded`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded_zero`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded_le_natCast_iff`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_eq_plainComplexity`,
  `Papers.«arxiv-2303.13185».iInf_plainComplexityBounded`.
- `Papers.«arxiv-2303.13185».exists_computable_slow_decompression`,
  `Papers.«arxiv-2303.13185».plainDepth`,
  `Papers.«arxiv-2303.13185».exists_length_eq_and_le_plainDepth`,
  `Papers.«arxiv-2303.13185».bennettDepth`, `Papers.«arxiv-2303.13185».bennettDepth_spec`,
  `Papers.«arxiv-2303.13185».lt_bennettDepth_iff`,
  `Papers.«arxiv-2303.13185».antitone_bennettDepth`.

## Source correspondence

Corresponds to `kolmogorov-algorithmic-statistics.tex`
(Section 1, `\section{Сложность с ограничениями на ресурсы}`, lines 94–198; no `\label` macros
appear in Section 1):
- Lines 98–102: `Papers.«arxiv-2303.13185».univPlainStep`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded_zero`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded_le_natCast_iff`,
  `Papers.«arxiv-2303.13185».plainComplexityBounded_lt_top_iff`,
  `Papers.«arxiv-2303.13185».antitone_plainComplexityBounded`,
  `Papers.«arxiv-2303.13185».plainComplexity_le_plainComplexityBounded`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_eq_plainComplexity`,
  `Papers.«arxiv-2303.13185».iInf_plainComplexityBounded`.
- Line 103: `Papers.«arxiv-2303.13185».exists_computable_slow_decompression`.
- Lines 180–198: `Papers.«arxiv-2303.13185».plainDepth`,
  `Papers.«arxiv-2303.13185».antitone_plainDepth`,
  `Papers.«arxiv-2303.13185».exists_plainDepth_eq_zero`,
  `Papers.«arxiv-2303.13185».exists_length_eq_and_le_plainDepth`,
  `Papers.«arxiv-2303.13185».bennettDepth`, `Papers.«arxiv-2303.13185».bennettDepth_spec`,
  `Papers.«arxiv-2303.13185».lt_bennettDepth_iff`,
  `Papers.«arxiv-2303.13185».antitone_bennettDepth`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability Encodable Denumerable

/-! ### 1. Concrete Bounded-Step Universal Plain Evaluation -/

section UnivPlainStep

lemma evalPlainStep_mono {c : Nat.Partrec.Code} {p y x : List Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hx : x ∈ evalPlainStep c p y k₁) : x ∈ evalPlainStep c p y k₂ := by
  rcases mem_evalPlainStep_iff.mp hx with ⟨n, hn, rfl⟩
  exact mem_evalPlainStep_iff.mpr ⟨n, Nat.Partrec.Code.evaln_mono hk hn, rfl⟩

/-- Concrete `t`-step bounded evaluator for `Computability.univPlainMachine`: returns `none` at
`t = 0` or `p = []`, and at `t' + 1` parses `q` via `Computability.decodeWithIndex` and evaluates
`Computability.evalPlainStep` for `t'` steps (mapping `x` to `natAsString x.length` on `false :: q`
and returning `x` directly on `true :: q`). -/
def univPlainStep (p y : List Bool) (t : ℕ) : Option (List Bool) :=
  match t with
  | 0 => none
  | t' + 1 =>
    match p with
    | [] => none
    | false :: q =>
      (decodeWithIndex q).bind fun ep ↦
        (evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t').map
          fun x ↦ natAsString x.length
    | true :: q =>
      (decodeWithIndex q).bind fun ep ↦
        evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t'

lemma univPlainStep_def (p y : List Bool) (t : ℕ) :
    univPlainStep p y t =
      match t with
      | 0 => none
      | t' + 1 =>
        match p with
        | [] => none
        | false :: q =>
          (decodeWithIndex q).bind fun ep ↦
            (evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t').map
              fun x ↦ natAsString x.length
        | true :: q =>
          (decodeWithIndex q).bind fun ep ↦
            evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t' := by rfl

@[simp, grind =] lemma univPlainStep_zero (p y : List Bool) : univPlainStep p y 0 = none := by rfl

@[simp, grind =]
lemma univPlainStep_succ_nil (y : List Bool) (t : ℕ) : univPlainStep [] y (t + 1) = none := by rfl

lemma univPlainStep_nil (y : List Bool) (t : ℕ) : univPlainStep [] y t = none := by
  cases t <;> rfl

@[simp, grind =] lemma univPlainStep_succ_false_cons (q y : List Bool) (t : ℕ) :
    univPlainStep (false :: q) y (t + 1) =
      (decodeWithIndex q).bind fun ep ↦
        (evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t).map
          fun x ↦ natAsString x.length := by rfl

@[simp, grind =] lemma univPlainStep_succ_true_cons (q y : List Bool) (t : ℕ) :
    univPlainStep (true :: q) y (t + 1) =
      (decodeWithIndex q).bind fun ep ↦
        evalPlainStep (Denumerable.ofNat Nat.Partrec.Code ep.1) ep.2 y t := by rfl

/-- Evaluating `univPlainStep` on `true :: encodeWithIndex (encode c) r` at `t + 1` steps coincides
with `evalPlainStep c r y t`. -/
@[grind =]
theorem univPlainStep_encodeWithIndex (c : Nat.Partrec.Code) (r y : List Bool) (t : ℕ) :
    univPlainStep (true :: encodeWithIndex (Encodable.encode c) r) y (t + 1) =
      evalPlainStep c r y t := by simp

/-- `Papers.«arxiv-2303.13185».univPlainStep` is primitive recursive jointly in `((p, y), t)`. -/
theorem primrec_univPlainStep :
    Primrec (fun a : (List Bool × List Bool) × ℕ ↦ univPlainStep a.1.1 a.1.2 a.2) := by
  have hp : Primrec (fun a : (List Bool × List Bool) × ℕ ↦ a.1.1) := Primrec.fst.comp Primrec.fst
  have hy : Primrec (fun a : (List Bool × List Bool) × ℕ ↦ a.1.2) := Primrec.snd.comp Primrec.fst
  have hdec : Primrec (fun a : (List Bool × List Bool) × ℕ ↦ decodeWithIndex a.1.1.tail) :=
    primrec_decodeWithIndex.comp (Primrec.list_tail.comp hp)
  have hev : Primrec₂ (fun (a : (List Bool × List Bool) × ℕ) (ep : ℕ × List Bool) ↦
      evalPlainStep (ofNat Nat.Partrec.Code ep.1) ep.2 a.1.2 (a.2 - 1)) :=
    (primrec_evalPlainStep.comp
      ((((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.snd.comp Primrec.snd).pair (hy.comp Primrec.fst))).pair
        (Primrec.pred.comp (Primrec.snd.comp Primrec.fst)))).to₂
  have hlenMap : Primrec (Option.map (fun x : List Bool ↦ natAsString x.length)) :=
    Primrec.option_map Primrec.id
      (primrec_natAsString.comp (Primrec.list_length.comp Primrec.snd)).to₂
  have hbody : Primrec₂ (fun (a : (List Bool × List Bool) × ℕ) (ep : ℕ × List Bool) ↦
      cond a.1.1.headI (evalPlainStep (ofNat Nat.Partrec.Code ep.1) ep.2 a.1.2 (a.2 - 1))
        ((evalPlainStep (ofNat Nat.Partrec.Code ep.1) ep.2 a.1.2 (a.2 - 1)).map
          fun x ↦ natAsString x.length)) :=
    (Primrec.cond (Primrec.list_headI.comp (hp.comp Primrec.fst)) hev (hlenMap.comp hev)).to₂
  have hguard : PrimrecPred (fun a : (List Bool × List Bool) × ℕ ↦ a.2 = 0 ∨ a.1.1 = []) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or (Primrec.eq.comp hp (Primrec.const []))
  refine (Primrec.ite hguard (Primrec.const none) (Primrec.option_bind hdec hbody)).of_eq
    fun ⟨⟨p, y⟩, t⟩ ↦ ?_
  cases t with
  | zero => simp
  | succ t' => cases p with | nil => simp | cons b q => cases b <;> simp

/-- Step monotonicity of `Papers.«arxiv-2303.13185».univPlainStep`. -/
theorem univPlainStep_mono {p y x : List Bool} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (hx : x ∈ univPlainStep p y t₁) : x ∈ univPlainStep p y t₂ := by
  cases t₁ with
  | zero => simp at hx
  | succ t₁' =>
    cases t₂ with
    | zero => omega
    | succ t₂' =>
      have ht' : t₁' ≤ t₂' := Nat.le_of_succ_le_succ ht
      cases p with
      | nil => simp at hx
      | cons b q =>
        cases b
        · simp only [univPlainStep_succ_false_cons, Option.mem_def, Option.bind_eq_some_iff,
            Option.map_eq_some_iff] at hx ⊢
          rcases hx with ⟨ep, hdec, z, hz, rfl⟩
          exact ⟨ep, hdec, z, evalPlainStep_mono ht' hz, rfl⟩
        · simp only [univPlainStep_succ_true_cons, Option.mem_def, Option.bind_eq_some_iff] at hx ⊢
          rcases hx with ⟨ep, hdec, hz⟩
          exact ⟨ep, hdec, evalPlainStep_mono ht' hz⟩

private lemma mem_rawUnivPlain_iff_exists_step {q y z : List Bool} :
    z ∈ rawUnivPlain q y ↔ ∃ t' : ℕ, ∃ ep ∈ decodeWithIndex q,
      z ∈ evalPlainStep (ofNat Nat.Partrec.Code ep.1) ep.2 y t' := by
  rw [rawUnivPlain_def]
  simp only [Part.mem_bind_iff, Part.mem_ofOption]
  refine ⟨fun ⟨ep, hdec, hz⟩ ↦ ?_, fun ⟨t', ep, hdec, hz⟩ ↦
    ⟨ep, hdec, mem_evalPlainCode_of_mem_evalPlainStep hz⟩⟩
  obtain ⟨t', ht'⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hz
  exact ⟨t', ep, hdec, ht'⟩

/-- Soundness and completeness of `univPlainStep` for `univPlainMachine`: `x ∈ univPlainMachine p y`
holds if and only if `x ∈ univPlainStep p y t` for some `t : ℕ`. -/
theorem mem_univPlainMachine_iff_exists_univPlainStep {p y x : List Bool} :
    x ∈ univPlainMachine p y ↔ ∃ t : ℕ, x ∈ univPlainStep p y t := by
  cases p with
  | nil => simp [univPlainStep_nil]
  | cons b q =>
    cases b
    · rw [univPlainMachine_false_cons]
      simp only [Part.mem_map_iff, mem_rawUnivPlain_iff_exists_step]
      refine ⟨fun ⟨z, ⟨t', ep, hdec, hz⟩, hlen⟩ ↦ ⟨t' + 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      · simp only [univPlainStep_succ_false_cons, Option.mem_def, Option.bind_eq_some_iff,
          Option.map_eq_some_iff]
        exact ⟨ep, hdec, z, hz, hlen⟩
      · cases t with
        | zero => simp at ht
        | succ t' =>
          simp only [univPlainStep_succ_false_cons, Option.mem_def, Option.bind_eq_some_iff,
            Option.map_eq_some_iff] at ht
          rcases ht with ⟨ep, hdec, z, hz, rfl⟩
          exact ⟨z, ⟨t', ep, hdec, hz⟩, rfl⟩
    · rw [univPlainMachine_true_cons, mem_rawUnivPlain_iff_exists_step]
      refine ⟨fun ⟨t', ep, hdec, hx⟩ ↦ ⟨t' + 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      · simp only [univPlainStep_succ_true_cons, Option.mem_def, Option.bind_eq_some_iff]
        exact ⟨ep, hdec, hx⟩
      · cases t with
        | zero => simp at ht
        | succ t' =>
          simp only [univPlainStep_succ_true_cons, Option.mem_def, Option.bind_eq_some_iff] at ht
          rcases ht with ⟨ep, hdec, hx⟩
          exact ⟨t', ep, hdec, hx⟩

end UnivPlainStep

/-! ### 2. Time-Bounded Plain Kolmogorov Complexity -/

section PlainComplexityBounded

private lemma iInf_subtype_length_le_iff {P : List Bool → Prop} {m : ℕ} :
    (⨅ p : {p : List Bool // P p}, (p.1.length : ℕ∞)) ≤ (m : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ m ∧ P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦
    (iInf_le (fun q : {q : List Bool // P q} ↦ (q.1.length : ℕ∞)) ⟨p, hp⟩).trans
      (Nat.cast_le.mpr hlen)⟩
  by_contra hno
  push Not at hno
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ p : {p : List Bool // P p}, (p.1.length : ℕ∞) :=
    le_iInf fun ⟨p, hp⟩ ↦ Nat.cast_le.mpr (Nat.lt_of_not_ge fun hle ↦ hno p hle hp)
  exact absurd (Nat.cast_le.mp (hge.trans h)) (by omega)

/-- Time-bounded plain Kolmogorov complexity $C^t(x)$ in `ℕ∞` (`⊤` when unfulfilled). -/
noncomputable def plainComplexityBounded (t : ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ p : {p : List Bool // x ∈ univPlainStep p [] t}, (p.1.length : ℕ∞)

lemma plainComplexityBounded_def (t : ℕ) (x : List Bool) :
    plainComplexityBounded t x =
      ⨅ p : {p : List Bool // x ∈ univPlainStep p [] t}, (p.1.length : ℕ∞) := by rfl

/-- At `t = 0`, no program halts in `0` steps, so `plainComplexityBounded 0 x = ⊤`. -/
@[simp, grind =]
theorem plainComplexityBounded_zero (x : List Bool) : plainComplexityBounded 0 x = ⊤ := by
  have : IsEmpty {p : List Bool // x ∈ univPlainStep p [] 0} := ⟨fun ⟨_, hp⟩ ↦ by simp at hp⟩
  exact iInf_of_empty _

lemma plainComplexityBounded_le_of_mem {t : ℕ} {p x : List Bool} (hx : x ∈ univPlainStep p [] t) :
    plainComplexityBounded t x ≤ (p.length : ℕ∞) :=
  iInf_le (fun q : {q : List Bool // x ∈ univPlainStep q [] t} ↦ (q.1.length : ℕ∞)) ⟨p, hx⟩

/-- Finite-threshold characterization of `Papers.«arxiv-2303.13185».plainComplexityBounded`. -/
theorem plainComplexityBounded_le_natCast_iff {t m : ℕ} {x : List Bool} :
    plainComplexityBounded t x ≤ (m : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ m ∧ x ∈ univPlainStep p [] t :=
  iInf_subtype_length_le_iff

/-- `plainComplexityBounded t x < ⊤` holds iff some program produces `x` within `t` steps. -/
theorem plainComplexityBounded_lt_top_iff {t : ℕ} {x : List Bool} :
    plainComplexityBounded t x < ⊤ ↔ ∃ p : List Bool, x ∈ univPlainStep p [] t := by
  refine ⟨fun hlt ↦ ?_, fun ⟨p, hp⟩ ↦
    (plainComplexityBounded_le_of_mem hp).trans_lt (WithTop.coe_lt_top p.length)⟩
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  obtain ⟨p, _, hp⟩ := plainComplexityBounded_le_natCast_iff.mp hm.symm.le
  exact ⟨p, hp⟩

/-- For every binary word `x`, `t ↦ plainComplexityBounded t x` is antitone in `t`. -/
theorem antitone_plainComplexityBounded (x : List Bool) :
    Antitone (fun t ↦ plainComplexityBounded t x) :=
  fun _ _ ht ↦ le_iInf fun ⟨_, hp⟩ ↦ plainComplexityBounded_le_of_mem (univPlainStep_mono ht hp)

/-- Unbounded `plainComplexity x` bounds `plainComplexityBounded t x` from below for all `t`. -/
theorem plainComplexity_le_plainComplexityBounded (t : ℕ) (x : List Bool) :
    (plainComplexity x : ℕ∞) ≤ plainComplexityBounded t x :=
  le_iInf fun ⟨_, hp⟩ ↦
    Nat.cast_le.mpr (plainComplexity_le (mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨t, hp⟩))

/-- Eventual stabilization of `plainComplexityBounded t x` to `(plainComplexity x : ℕ∞)`. -/
theorem exists_plainComplexityBounded_eq_plainComplexity (x : List Bool) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, plainComplexityBounded t x = (plainComplexity x : ℕ∞) := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexity x
  obtain ⟨t₀, ht₀⟩ := mem_univPlainMachine_iff_exists_univPlainStep.mp hp
  refine ⟨t₀, fun t ht ↦ le_antisymm ?_ (plainComplexity_le_plainComplexityBounded t x)⟩
  exact (antitone_plainComplexityBounded x ht).trans
    ((plainComplexityBounded_le_of_mem ht₀).trans_eq (by rw [hlen]))

/-- Infimum characterization `(⨅ t, plainComplexityBounded t x) = (plainComplexity x : ℕ∞)`. -/
theorem iInf_plainComplexityBounded (x : List Bool) :
    (⨅ t : ℕ, plainComplexityBounded t x) = (plainComplexity x : ℕ∞) := by
  obtain ⟨t₀, ht₀⟩ := exists_plainComplexityBounded_eq_plainComplexity x
  exact le_antisymm ((iInf_le _ t₀).trans_eq (ht₀ t₀ le_rfl))
    (le_iInf fun t ↦ plainComplexity_le_plainComplexityBounded t x)

end PlainComplexityBounded

/-! ### 3. Arbitrarily Slow Decompression -/

section SlowDecompression

private def wordsLengthLt : ℕ → List (List Bool)
  | 0 => []
  | n + 1 => wordsLengthLt n ++ wordsOfLength n

private lemma mem_wordsLengthLt {n : ℕ} {p : List Bool} : p ∈ wordsLengthLt n ↔ p.length < n := by
  induction n with
  | zero => simp [wordsLengthLt]
  | succ n ih => simp only [wordsLengthLt, List.mem_append, ih, mem_wordsOfLength]; omega

private lemma primrec_wordsLengthLt : Primrec wordsLengthLt := by
  refine (Primrec.nat_rec₁ ([] : List (List Bool))
    (Primrec.list_append.comp Primrec.snd (primrec_wordsOfLength.comp Primrec.fst)).to₂).of_eq
    fun n ↦ ?_
  induction n with | zero => rfl | succ n ih => simp [wordsLengthLt, ih]

private def slowWordCheck (n B : ℕ) (x : List Bool) : Bool :=
  (wordsLengthLt n).all fun p ↦ univPlainStep p [] B != some x

private lemma slowWordCheck_eq_true_iff {n B : ℕ} {x : List Bool} :
    slowWordCheck n B x = true ↔ (n : ℕ∞) ≤ plainComplexityBounded B x := by
  simp only [slowWordCheck, List.all_eq_true, bne_iff_ne, ne_eq, mem_wordsLengthLt]
  cases n with
  | zero => simp
  | succ m =>
    refine ⟨fun hall ↦ ?_, fun hle p hlt hmem ↦ ?_⟩
    · by_contra hnot
      have hlt : plainComplexityBounded B x < ((m + 1 : ℕ) : ℕ∞) := lt_of_not_ge hnot
      have hle_m : plainComplexityBounded B x ≤ (m : ℕ∞) := by
        cases hval : plainComplexityBounded B x with
        | top => simp [hval] at hlt
        | coe k =>
          rw [hval] at hlt
          exact Nat.cast_le.mpr (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp hlt))
      obtain ⟨p, hplen, hp⟩ := plainComplexityBounded_le_natCast_iff.mp hle_m
      exact hall p (Nat.lt_succ_of_le hplen) hp
    · have hcontra : m + 1 ≤ p.length :=
        Nat.cast_le.mp (hle.trans (plainComplexityBounded_le_of_mem hmem))
      omega

private lemma primrec₂_slowWordCheck :
    Primrec₂ (fun (nb : ℕ × ℕ) (x : List Bool) ↦ slowWordCheck nb.1 nb.2 x) := by
  have hstep : Primrec (fun a : List Bool × ((ℕ × ℕ) × List Bool) ↦ univPlainStep a.1 [] a.2.1.2) :=
    primrec_univPlainStep.comp ((Primrec.fst.pair (Primrec.const ([] : List Bool))).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hR : PrimrecRel (fun (p : List Bool) (q : (ℕ × ℕ) × List Bool) ↦
      univPlainStep p [] q.1.2 ≠ some q.2) :=
    (Primrec.eq.comp hstep (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).not
  have hpred : PrimrecPred (fun q : (ℕ × ℕ) × List Bool ↦
      ∀ p ∈ wordsLengthLt q.1.1, univPlainStep p [] q.1.2 ≠ some q.2) :=
    ((PrimrecRel.forall_mem_list hR).comp
      (primrec_wordsLengthLt.comp (Primrec.fst.comp Primrec.fst)) Primrec.id).of_eq fun _ ↦ Iff.rfl
  refine Primrec₂.mk (hpred.decide.of_eq fun ⟨⟨n, B⟩, x⟩ ↦ ?_)
  rw [Bool.eq_iff_iff]; simp [slowWordCheck]

private def slowWordAt (n B : ℕ) : List Bool :=
  ((wordsOfLength n).find? (slowWordCheck n B)).getD (natAsString n)

private lemma primrec₂_slowWordAt : Primrec₂ slowWordAt :=
  (Primrec.option_getD.comp
    (Primrec.list_find? (primrec_wordsOfLength.comp Primrec.fst) primrec₂_slowWordCheck)
    (primrec_natAsString.comp Primrec.fst)).to₂

private lemma slowWordAt_spec (n B : ℕ) :
    (slowWordAt n B).length = n ∧ (n : ℕ∞) ≤ plainComplexityBounded B (slowWordAt n B) := by
  obtain ⟨x₀, hx₀_len, hx₀_comp⟩ := exists_length_eq_and_le_plainComplexity n
  have hx₀_mem : x₀ ∈ wordsOfLength n := mem_wordsOfLength.mpr hx₀_len
  have hx₀_check : slowWordCheck n B x₀ = true := slowWordCheck_eq_true_iff.mpr
    ((Nat.cast_le.mpr hx₀_comp).trans (plainComplexity_le_plainComplexityBounded B x₀))
  cases hfind : (wordsOfLength n).find? (slowWordCheck n B) with
  | none => exact absurd hx₀_check (by simp [List.find?_eq_none.mp hfind x₀ hx₀_mem])
  | some w =>
    simp only [slowWordAt, hfind, Option.getD_some]
    exact ⟨mem_wordsOfLength.mp (List.mem_of_find?_eq_some hfind),
      slowWordCheck_eq_true_iff.mp (List.find?_some hfind)⟩

/-- Arbitrarily slow decompression: for every total computable bound `t : ℕ → ℕ`, there exist a
computable sequence `w : ℕ → List Bool` and constants `c c' : ℕ` (with `Nat.log2 0 = 0`) such that
for all `n : ℕ`, `(w n).length = n`, `(n : ℕ∞) ≤ plainComplexityBounded (t n) (w n)`,
`plainComplexity (w n) ≤ Nat.log2 n + c`, and `prefixComplexity (w n) ≤ 2 * Nat.log2 n + c'`. -/
theorem exists_computable_slow_decompression {t : ℕ → ℕ} (ht : Computable t) :
    ∃ (w : ℕ → List Bool) (c : ℕ),
      Computable w ∧
      (∀ n : ℕ, (w n).length = n ∧ (n : ℕ∞) ≤ plainComplexityBounded (t n) (w n) ∧
        plainComplexity (w n) ≤ Nat.log2 n + c) ∧
      ∃ c' : ℕ, ∀ n : ℕ, prefixComplexity (w n) ≤ 2 * Nat.log2 n + c' := by
  let w : ℕ → List Bool := fun n ↦ slowWordAt n (t n)
  have hw : Computable w := primrec₂_slowWordAt.to_comp.comp Computable.id ht
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le (hw.comp primrec_ofBits.to_comp)
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  obtain ⟨c₃, hc₃⟩ := prefixComplexity_map_le (hw.comp Primrec.list_length.to_comp)
  obtain ⟨c₄, hc₄⟩ := prefixComplexityNat_le_two_log
  refine ⟨w, 1 + c₂ + c₁, hw, fun n ↦ ?_, c₄ + c₃, fun n ↦ ?_⟩
  · obtain ⟨hlen, hslow⟩ := slowWordAt_spec n (t n)
    have hmap : plainComplexity (w n) ≤ plainComplexity n.bits + c₁ := by simpa using hc₁ n.bits
    have hbits := hc₂ n.bits
    have hlog := length_bits_le_log2_add_one n
    exact ⟨hlen, hslow, by omega⟩
  · have hmap : prefixComplexity (w n) ≤ prefixComplexityNat n + c₃ := by
      rw [prefixComplexityNat_def]; simpa using hc₃ (natAsString n)
    have hlog := hc₄ n
    omega

end SlowDecompression

/-! ### 4. Computational Depth and Bennett's Significance Depth -/

section ComputationalDepth

/-- Time-`t` plain computational depth $D^t(x) := C^t(x) - C(x)$ in `ℕ∞` (`⊤` when unfulfilled). -/
noncomputable def plainDepth (t : ℕ) (x : List Bool) : ℕ∞ :=
  plainComplexityBounded t x - (plainComplexity x : ℕ∞)

lemma plainDepth_def (t : ℕ) (x : List Bool) :
    plainDepth t x = plainComplexityBounded t x - (plainComplexity x : ℕ∞) := by rfl

@[simp, grind =] lemma plainDepth_zero (x : List Bool) : plainDepth 0 x = ⊤ := by
  rw [plainDepth_def, plainComplexityBounded_zero]; exact WithTop.top_sub_coe

@[simp, grind =] lemma add_plainDepth (t : ℕ) (x : List Bool) :
    (plainComplexity x : ℕ∞) + plainDepth t x = plainComplexityBounded t x :=
  add_tsub_cancel_of_le (plainComplexity_le_plainComplexityBounded t x)

/-- For every binary word `x`, `t ↦ plainDepth t x` is antitone in `t`. -/
theorem antitone_plainDepth (x : List Bool) : Antitone (fun t ↦ plainDepth t x) :=
  fun _ _ ht ↦ tsub_le_tsub_right (antitone_plainComplexityBounded x ht) _

/-- `plainDepth t x = 0` holds iff `plainComplexityBounded t x = (plainComplexity x : ℕ∞)`. -/
theorem plainDepth_eq_zero_iff {t : ℕ} {x : List Bool} :
    plainDepth t x = 0 ↔ plainComplexityBounded t x = (plainComplexity x : ℕ∞) := by
  rw [plainDepth_def, tsub_eq_zero_iff_le]
  exact ⟨fun h ↦ le_antisymm h (plainComplexity_le_plainComplexityBounded t x), le_of_eq⟩

/-- For every binary word `x`, `plainDepth t x` stabilizes to `0` for all sufficiently large `t`. -/
theorem exists_plainDepth_eq_zero (x : List Bool) : ∃ t₀ : ℕ, ∀ t ≥ t₀, plainDepth t x = 0 := by
  obtain ⟨t₀, ht₀⟩ := exists_plainComplexityBounded_eq_plainComplexity x
  exact ⟨t₀, fun t ht ↦ plainDepth_eq_zero_iff.mpr (ht₀ t ht)⟩

/-- Arbitrary computable-time depth separation: for every computable `t : ℕ → ℕ`, some `c : ℕ`
(with `Nat.log2 0 = 0` and truncating subtraction) ensures that every length `n` admits an `n`-bit
word `x` with `((n - (Nat.log2 n + c) : ℕ) : ℕ∞) ≤ plainDepth (t n) x`. -/
theorem exists_length_eq_and_le_plainDepth {t : ℕ → ℕ} (ht : Computable t) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ x : List Bool,
      x.length = n ∧ ((n - (Nat.log2 n + c) : ℕ) : ℕ∞) ≤ plainDepth (t n) x := by
  obtain ⟨w, c, _, hw, _⟩ := exists_computable_slow_decompression ht
  refine ⟨c, fun n ↦ ⟨w n, (hw n).1, ?_⟩⟩
  rw [plainDepth_def, ENat.natCast_sub]
  exact tsub_le_tsub (hw n).2.1 (Nat.cast_le.mpr (hw n).2.2)

lemma exists_time_plainComplexityBounded_le (s : ℕ) (x : List Bool) :
    ∃ t : ℕ, plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞) := by
  obtain ⟨t₀, ht₀⟩ := exists_plainComplexityBounded_eq_plainComplexity x
  exact ⟨t₀, (ht₀ t₀ le_rfl).trans_le (Nat.cast_le.mpr (Nat.le_add_right _ s))⟩

/-- Bennett's logical depth at significance level `s : ℕ`: the least step budget `t : ℕ` such that
`plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞)`. -/
noncomputable def bennettDepth (s : ℕ) (x : List Bool) : ℕ :=
  @Nat.find (fun t ↦ plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞))
    (Classical.decPred _) (exists_time_plainComplexityBounded_le s x)

lemma bennettDepth_def (s : ℕ) (x : List Bool) :
    bennettDepth s x =
      @Nat.find (fun t ↦ plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞))
        (Classical.decPred _) (exists_time_plainComplexityBounded_le s x) := by rfl

/-- Attainment at `Papers.«arxiv-2303.13185».bennettDepth s x`. -/
theorem bennettDepth_spec (s : ℕ) (x : List Bool) :
    plainComplexityBounded (bennettDepth s x) x ≤ ((plainComplexity x + s : ℕ) : ℕ∞) :=
  @Nat.find_spec (fun t ↦ plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞))
    (Classical.decPred _) (exists_time_plainComplexityBounded_le s x)

/-- Sublevel characterization of `Papers.«arxiv-2303.13185».bennettDepth`. -/
theorem bennettDepth_le_iff {s t : ℕ} {x : List Bool} :
    bennettDepth s x ≤ t ↔
      plainComplexityBounded t x ≤ ((plainComplexity x + s : ℕ) : ℕ∞) := by
  refine ⟨fun h ↦ (antitone_plainComplexityBounded x h).trans (bennettDepth_spec s x), fun h ↦ ?_⟩
  exact @Nat.find_min' (fun t' ↦ plainComplexityBounded t' x ≤ ((plainComplexity x + s : ℕ) : ℕ∞))
    (Classical.decPred _) (exists_time_plainComplexityBounded_le s x) t h

/-- Minimality characterization `t < bennettDepth s x`. -/
theorem lt_bennettDepth_iff {s t : ℕ} {x : List Bool} :
    t < bennettDepth s x ↔
      ((plainComplexity x + s : ℕ) : ℕ∞) < plainComplexityBounded t x := by
  rw [← not_le, bennettDepth_le_iff, not_le]

/-- `Papers.«arxiv-2303.13185».bennettDepth s x` is strictly positive for all `s` and `x`. -/
theorem bennettDepth_pos (s : ℕ) (x : List Bool) : 0 < bennettDepth s x := by
  rw [lt_bennettDepth_iff, plainComplexityBounded_zero]
  exact WithTop.coe_lt_top (plainComplexity x + s)

/-- `s ↦ bennettDepth s x` is antitone in the significance slack `s`. -/
theorem antitone_bennettDepth (x : List Bool) : Antitone (fun s ↦ bennettDepth s x) :=
  fun _ _ hs ↦ bennettDepth_le_iff.mpr
    ((bennettDepth_spec _ x).trans (Nat.cast_le.mpr (Nat.add_le_add_left hs _)))

end ComputationalDepth

end Papers.arxiv_2303_13185

end

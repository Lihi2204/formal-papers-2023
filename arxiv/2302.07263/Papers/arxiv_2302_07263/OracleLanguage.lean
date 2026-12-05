module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RecursiveIn
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Data.Nat.Size
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Prefix-Free Universal Oracle Programming Language

Defines a prefix-free universal oracle programming language on `List Bool` over oracle
`x : ℕ → Bool`, with prefix-bounded evaluation, cylinder-set measurability, linear-overhead XOR
composition, oracle-computability bridges, and the measurable MDL program selector.

## Main declarations

- `prefixBinNat`, `decodePrefixBinNat`, `isPrefixFree_range_prefixBinNat`,
  `length_prefixBinNat_le`: canonical prefix-free binary natural number coding.
- `parseOracleProg`, `ValidOracleProg`, `encodeGeneralProg`, `encodeCompactProg`,
  `isPrefixFree_validOracleProg`: two-mode prefix-free universal oracle programs.
- `prefixBits`, `padZeros`, `evalOracleStep`, `evalOracleProg`, `evalProgBool`, `IsTotalProg`,
  `evalTotalProg`, `measurableSet_evalOracleProg_eq`, `measurable_evalProgBool`: semantics & Borel.
- `ofComputablePrefixFn`, `defaultProg`, `xorProg`, `xorProgOverhead`, `oracleOfBits`,
  `exists_totalProg_of_computablePrefix`, `exists_prog_of_singleOracleCode`,
  `exists_totalProg_of_singleOracleCode`, `recursiveIn_evalGeneralProg`,
  `computableIn_evalGeneralProg_of_dom`: combinators and oracle-computability bridges.
- `wordOfNat`, `mdlProgram`, `mdlLength`, `mdlProgram_length_le`, `measurable_mdlProgram`,
  `measurable_mdlLength`: canonical shortest interpolating program selector.

## Source correspondence

`paper_results.tex` (, `arXiv:2302.07263v1`) and
`paper_interpolation.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory

section PrefixBinNat

private lemma primrec_nat_bits : Primrec Nat.bits := by
  have hg : Primrec₂ fun (_ : Unit) (L : List (List Bool)) ↦
      if L.length = 0 then some ([] : List Bool)
      else some (L.length.bodd :: (L[L.length.div2]?).getD []) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const (some [])) (Primrec.option_some.comp (Primrec.list_cons.comp
        (Primrec.nat_bodd.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_div2.comp (Primrec.list_length.comp Primrec.snd)))
          (Primrec.const []))))).to₂
  refine (Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ n.bits) hg fun _ n ↦ ?_).comp
    (Primrec.const ()) Primrec.id
  cases n with
  | zero => simp
  | succ m =>
    have hdiv : (m + 1).div2 < m + 1 := by
      rw [Nat.div2_val]; exact Nat.div_lt_self (Nat.succ_pos m) one_lt_two
    have h0 : (m + 1).div2 = 0 → (m + 1).bodd = true := fun h ↦ by
      rw [Nat.div2_val] at h; have hm : m = 0 := by omega
      subst hm; rfl
    have hbits := Nat.bits_append_bit (m + 1).div2 (m + 1).bodd h0
    rw [Nat.bit_bodd_div2 (m + 1)] at hbits
    simp only [List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, List.getElem?_map, List.getElem?_range hdiv, Option.map_some, Option.getD_some,
      Option.some.injEq]
    exact hbits.symm

private lemma bits_ofBits_eq_of_length_eq {s : List Bool}
    (h : (ofBits s).bits.length = s.length) : (ofBits s).bits = s := by
  induction s with
  | nil => simp
  | cons b t ih =>
    rw [ofBits_cons, List.length_cons] at h; rw [ofBits_cons]
    by_cases h0 : ofBits t = 0 ∧ b = false
    · rcases h0 with ⟨ht, rfl⟩; simp [ht] at h
    · have hcond : ofBits t = 0 → b = true := fun ht ↦ by
        cases b <;> [exact False.elim (h0 ⟨ht, rfl⟩); rfl]
      rw [Nat.bits_append_bit (ofBits t) b hcond] at h ⊢
      rw [List.length_cons, Nat.add_right_cancel_iff] at h; rw [ih h]

/-- Canonical prefix-free binary representation `selfDelim n.bits.length.bits ++ n.bits`. -/
def prefixBinNat (n : ℕ) : List Bool := selfDelim n.bits.length.bits ++ n.bits

lemma prefixBinNat_def (n : ℕ) : prefixBinNat n = selfDelim n.bits.length.bits ++ n.bits := by rfl

lemma primrec_prefixBinNat : Primrec prefixBinNat :=
  Primrec.list_append.comp
    (primrec_selfDelim.comp (primrec_nat_bits.comp (Primrec.list_length.comp primrec_nat_bits)))
    primrec_nat_bits

/-- Prefix parser for `prefixBinNat`, returning `some (n, rest)` iff a valid code precedes
`rest`. -/
def decodePrefixBinNat (u : List Bool) : Option (ℕ × List Bool) :=
  (decodeWithIndex u).bind fun (k, r0) ↦
    let len := ofBits (r0.take k); let r1 := r0.drop k; let n := ofBits (r1.take len)
    if k ≤ r0.length ∧ len.bits.length = k ∧ len ≤ r1.length ∧ n.bits.length = len then
      some (n, r1.drop len) else none

lemma decodePrefixBinNat_def (u : List Bool) :
    decodePrefixBinNat u = (decodeWithIndex u).bind fun (k, r0) ↦
      let len := ofBits (r0.take k); let r1 := r0.drop k; let n := ofBits (r1.take len)
      if k ≤ r0.length ∧ len.bits.length = k ∧ len ≤ r1.length ∧ n.bits.length = len then
        some (n, r1.drop len) else none := by rfl

lemma primrec_decodePrefixBinNat : Primrec decodePrefixBinNat := by
  let r1 (p : ℕ × List Bool) := p.2.drop p.1; let len (p : ℕ × List Bool) := ofBits (p.2.take p.1)
  let nVal (p : ℕ × List Bool) := ofBits ((r1 p).take (len p))
  have hr1 : Primrec r1 := Primrec.list_drop.comp Primrec.fst Primrec.snd
  have hlen : Primrec len := primrec_ofBits.comp (Primrec.list_take.comp Primrec.fst Primrec.snd)
  have hnVal : Primrec nVal := primrec_ofBits.comp (Primrec.list_take.comp hlen hr1)
  have hcond : PrimrecPred fun p : ℕ × List Bool ↦
      p.1 ≤ p.2.length ∧ (len p).bits.length = p.1 ∧ len p ≤ (r1 p).length ∧
        (nVal p).bits.length = len p :=
    (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)).and
      ((Primrec.eq.comp (Primrec.list_length.comp (primrec_nat_bits.comp hlen)) Primrec.fst).and
        ((Primrec.nat_le.comp hlen (Primrec.list_length.comp hr1)).and
          (Primrec.eq.comp (Primrec.list_length.comp (primrec_nat_bits.comp hnVal)) hlen)))
  exact Primrec.option_bind primrec_decodeWithIndex
    ((Primrec.ite hcond (Primrec.option_some.comp (hnVal.pair (Primrec.list_drop.comp hlen hr1)))
      (Primrec.const none)).comp Primrec.snd).to₂

@[simp] theorem decodePrefixBinNat_prefixBinNat_append (n : ℕ) (rest : List Bool) :
    decodePrefixBinNat (prefixBinNat n ++ rest) = some (n, rest) := by
  have henc : prefixBinNat n ++ rest =
      encodeWithIndex n.bits.length.bits.length (n.bits.length.bits ++ (n.bits ++ rest)) := by
    simp [prefixBinNat_def, selfDelim_def, encodeWithIndex_def, List.append_assoc]
  rw [decodePrefixBinNat_def, henc, decodeWithIndex_encodeWithIndex]; simp [ofBits_bits]

theorem decodePrefixBinNat_eq_some_iff {u : List Bool} {n : ℕ} {rest : List Bool} :
    decodePrefixBinNat u = some (n, rest) ↔ u = prefixBinNat n ++ rest := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact decodePrefixBinNat_prefixBinNat_append n rest⟩
  rw [decodePrefixBinNat_def] at h
  rcases hd : decodeWithIndex u with _ | ⟨k, r0⟩
  · simp [hd] at h
  · rw [hd, Option.bind_some] at h; dsimp only at h
    split_ifs at h with hcond; rcases hcond with ⟨h1, h2, h3, h4⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hlb := bits_ofBits_eq_of_length_eq (by rw [List.length_take_of_le h1]; exact h2)
    have hnb := bits_ofBits_eq_of_length_eq (by rw [List.length_take_of_le h3]; exact h4)
    calc u = encodeWithIndex k r0 := decodeWithIndex_eq_some_iff.mp hd
      _ = encodeWithIndex (ofBits (r0.take k)).bits.length ((ofBits (r0.take k)).bits ++
            ((ofBits ((r0.drop k).take (ofBits (r0.take k)))).bits ++
              (r0.drop k).drop (ofBits (r0.take k)))) := by
          rw [h2, hlb, hnb, List.take_append_drop, List.take_append_drop]
      _ = prefixBinNat (ofBits ((r0.drop k).take (ofBits (r0.take k)))) ++
            (r0.drop k).drop (ofBits (r0.take k)) := by
          simp [prefixBinNat_def, selfDelim_def, encodeWithIndex_def, List.append_assoc, h4]

/-- The range of `prefixBinNat` is prefix-free. -/
theorem isPrefixFree_range_prefixBinNat : IsPrefixFree (Set.range prefixBinNat) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨r, hr⟩
  have hd : decodePrefixBinNat (prefixBinNat m ++ r) =
      decodePrefixBinNat (prefixBinNat n ++ []) := by rw [hr, List.append_nil]
  simp only [decodePrefixBinNat_prefixBinNat_append, Option.some.injEq, Prod.mk.injEq] at hd
  rw [hd.1]

/-- Bit length of `prefixBinNat n` is bounded by `log2 n + 2 * log2 (log2 n + 1) + 4`. -/
theorem length_prefixBinNat_le (n : ℕ) :
    (prefixBinNat n).length ≤ Nat.log2 n + 2 * Nat.log2 (Nat.log2 n + 1) + 4 := by
  have h1 := Computability.length_bits_le_log2_add_one n
  have h2 := Computability.length_bits_le_log2_add_one n.bits.length
  have h3 : Nat.log2 n.bits.length ≤ Nat.log2 (Nat.log2 n + 1) := by
    rcases eq_or_ne n.bits.length 0 with h0 | hn
    · simp [h0]
    · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hn).trans h1)
  simp only [prefixBinNat_def, List.length_append, length_selfDelim]; omega

private lemma length_prefixBinNat_le_add_nine (n : ℕ) : (prefixBinNat n).length ≤ n + 9 := by
  have h1 := four_mul_length_bits_le n; have h4 := four_mul_length_bits_le n.bits.length
  have h2 : n.bits.length.bits.length ≤ n.bits.length := by
    rcases hk : n.bits.length with _ | _ | _ | m
    · simp
    · decide
    · decide
    · rw [hk] at h4; omega
  simp only [prefixBinNat_def, List.length_append, length_selfDelim]; omega

private lemma length_prefixBinNat_mono {a b : ℕ} (hab : a ≤ b) :
    (prefixBinNat a).length ≤ (prefixBinNat b).length := by
  simp only [prefixBinNat_def, List.length_append, length_selfDelim, Nat.size_eq_bits_len]
  have h1 := Nat.size_le_size hab; have h2 := Nat.size_le_size h1; omega

private lemma length_prefixBinNat_linear_shift (m : ℕ) :
    (prefixBinNat (7 * m + 29)).length ≤ (prefixBinNat m).length + 12 := by
  rcases eq_or_ne m 0 with rfl | hm
  · decide
  · have hm0 : m.size ≠ 0 := mt Nat.size_eq_zero.mp hm
    have h1 : (7 * m + 29).size ≤ m.size + 6 := by
      rw [← Nat.size_shiftLeft hm 6, Nat.shiftLeft_eq_mul_pow]; exact Nat.size_le_size (by omega)
    have h2 : (7 * m + 29).size.size ≤ m.size.size + 3 := by
      rw [← Nat.size_shiftLeft hm0 3, Nat.shiftLeft_eq_mul_pow]
      exact Nat.size_le_size (h1.trans (by omega))
    simp only [prefixBinNat_def, List.length_append, length_selfDelim, Nat.size_eq_bits_len]; omega

end PrefixBinNat

section OraclePrograms

/-- Two-mode prefix-free parser for universal oracle programs (`true` for `selfDelim` argument,
`false` for `prefixBinNat`-length-prefixed data). -/
def parseOracleProg : List Bool → Option (Bool × Nat.Partrec.Code × List Bool)
  | [] => none
  | tag :: rest =>
    (decodePrefixBinNat rest).bind fun (lenC, r1) ↦
      let codeNat := ofBits (r1.take lenC)
      if lenC ≤ r1.length ∧ codeNat.bits.length = lenC then
        let c := Denumerable.ofNat Nat.Partrec.Code codeNat
        if tag then (decodeSelfDelim (r1.drop lenC)).map fun arg ↦ (true, c, arg)
        else (decodePrefixBinNat (r1.drop lenC)).bind fun (lenData, r2) ↦
          if r2.length = lenData then some (false, c, r2) else none
      else none

lemma parseOracleProg_def (p : List Bool) :
    parseOracleProg p = match p with
      | [] => none
      | tag :: rest => (decodePrefixBinNat rest).bind fun (lenC, r1) ↦
        let codeNat := ofBits (r1.take lenC)
        if lenC ≤ r1.length ∧ codeNat.bits.length = lenC then
          let c := Denumerable.ofNat Nat.Partrec.Code codeNat
          if tag then (decodeSelfDelim (r1.drop lenC)).map fun arg ↦ (true, c, arg)
          else (decodePrefixBinNat (r1.drop lenC)).bind fun (lenData, r2) ↦
            if r2.length = lenData then some (false, c, r2) else none
        else none := by cases p <;> rfl

/-- The set of syntactically valid universal oracle programs. -/
def ValidOracleProg : Set (List Bool) := {p | (parseOracleProg p).isSome}

lemma validOracleProg_def : ValidOracleProg = {p | (parseOracleProg p).isSome} := by rfl

lemma mem_validOracleProg_iff {p : List Bool} :
    p ∈ ValidOracleProg ↔ (parseOracleProg p).isSome := by rw [validOracleProg_def]; rfl

@[simp] lemma nil_notMem_validOracleProg : [] ∉ ValidOracleProg := by
  simp [validOracleProg_def, parseOracleProg_def]

/-- General-mode prefix-free program encoding using a `selfDelim` argument word. -/
def encodeGeneralProg (c : Nat.Partrec.Code) (arg : List Bool) : List Bool :=
  true :: prefixBinNat (Encodable.encode c).bits.length ++
    (Encodable.encode c).bits ++ selfDelim arg

lemma encodeGeneralProg_def (c : Nat.Partrec.Code) (arg : List Bool) :
    encodeGeneralProg c arg = true :: prefixBinNat (Encodable.encode c).bits.length ++
      (Encodable.encode c).bits ++ selfDelim arg := by rfl

/-- Compact-mode prefix-free program encoding using a `prefixBinNat`-length-delimited data word. -/
def encodeCompactProg (c : Nat.Partrec.Code) (data : List Bool) : List Bool :=
  false :: prefixBinNat (Encodable.encode c).bits.length ++
    (Encodable.encode c).bits ++ prefixBinNat data.length ++ data

lemma encodeCompactProg_def (c : Nat.Partrec.Code) (data : List Bool) :
    encodeCompactProg c data = false :: prefixBinNat (Encodable.encode c).bits.length ++
      (Encodable.encode c).bits ++ prefixBinNat data.length ++ data := by rfl

@[simp] theorem parseOracleProg_encodeGeneralProg (c : Nat.Partrec.Code) (arg : List Bool) :
    parseOracleProg (encodeGeneralProg c arg) = some (true, c, arg) := by
  rw [encodeGeneralProg_def, parseOracleProg_def]
  simp [List.append_assoc, ofBits_bits, Denumerable.ofNat_encode]

@[simp] lemma encodeGeneralProg_mem_validOracleProg (c : Nat.Partrec.Code) (arg : List Bool) :
    encodeGeneralProg c arg ∈ ValidOracleProg := by simp [validOracleProg_def]

/-- Exact bit length of `encodeGeneralProg c arg`. -/
theorem length_encodeGeneralProg (c : Nat.Partrec.Code) (arg : List Bool) :
    (encodeGeneralProg c arg).length =
      (prefixBinNat (Encodable.encode c).bits.length).length +
        (Encodable.encode c).bits.length + 2 * arg.length + 2 := by
  simp only [encodeGeneralProg_def, List.length_cons, List.length_append, length_selfDelim]; omega

@[simp] theorem parseOracleProg_encodeCompactProg (c : Nat.Partrec.Code) (data : List Bool) :
    parseOracleProg (encodeCompactProg c data) = some (false, c, data) := by
  rw [encodeCompactProg_def, parseOracleProg_def]
  simp [List.append_assoc, ofBits_bits, Denumerable.ofNat_encode]

@[simp] lemma encodeCompactProg_mem_validOracleProg (c : Nat.Partrec.Code) (data : List Bool) :
    encodeCompactProg c data ∈ ValidOracleProg := by simp [validOracleProg_def]

/-- Exact bit length of `encodeCompactProg c data`. -/
theorem length_encodeCompactProg (c : Nat.Partrec.Code) (data : List Bool) :
    (encodeCompactProg c data).length =
      1 + (prefixBinNat (Encodable.encode c).bits.length).length +
        (Encodable.encode c).bits.length + (prefixBinNat data.length).length + data.length := by
  simp only [encodeCompactProg_def, List.length_cons, List.length_append]; omega

theorem parseOracleProg_eq_some_iff {p : List Bool} {tag : Bool} {c : Nat.Partrec.Code}
    {arg : List Bool} :
    parseOracleProg p = some (tag, c, arg) ↔
      p = cond tag (encodeGeneralProg c arg) (encodeCompactProg c arg) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; cases tag <;> simp⟩
  cases p with
  | nil => simp [parseOracleProg_def] at h
  | cons b rest =>
    rw [parseOracleProg_def] at h
    rcases hd1 : decodePrefixBinNat rest with _ | ⟨lenC, r1⟩
    · simp [hd1] at h
    · simp only [hd1, Option.bind_some] at h
      split_ifs at h with hcond hb
      · have hcBits := bits_ofBits_eq_of_length_eq (s := r1.take lenC)
          (by rw [List.length_take_of_le hcond.1]; exact hcond.2)
        rcases Option.map_eq_some_iff.mp h with ⟨arg', hd2, heq⟩
        obtain ⟨rfl, hc, rfl⟩ := by simpa only [Prod.mk.injEq] using heq
        have henc : (Encodable.encode c).bits = r1.take lenC := by
          rw [← hc, Denumerable.encode_ofNat]; exact hcBits
        have hlenC : (Encodable.encode c).bits.length = lenC := by
          rw [henc, List.length_take_of_le hcond.1]
        rw [decodePrefixBinNat_eq_some_iff.mp hd1, ← List.take_append_drop lenC r1,
          decodeSelfDelim_eq_some_iff.mp hd2, ← henc, ← hlenC, hb]
        simp [encodeGeneralProg_def, List.append_assoc]
      · have hcBits := bits_ofBits_eq_of_length_eq (s := r1.take lenC)
          (by rw [List.length_take_of_le hcond.1]; exact hcond.2)
        rcases Option.bind_eq_some_iff.mp h with ⟨⟨lenD, r2⟩, hd2, hfin⟩
        split_ifs at hfin with hr2; dsimp only at hr2
        obtain ⟨rfl, hc, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using hfin
        have henc : (Encodable.encode c).bits = r1.take lenC := by
          rw [← hc, Denumerable.encode_ofNat]; exact hcBits
        have hlenC : (Encodable.encode c).bits.length = lenC := by
          rw [henc, List.length_take_of_le hcond.1]
        rw [decodePrefixBinNat_eq_some_iff.mp hd1, ← List.take_append_drop lenC r1,
          decodePrefixBinNat_eq_some_iff.mp hd2, ← hr2, ← henc, ← hlenC, Bool.eq_false_iff.mpr hb]
        simp [encodeCompactProg_def, List.append_assoc]

/-- `ValidOracleProg` is prefix-free. -/
theorem isPrefixFree_validOracleProg : IsPrefixFree ValidOracleProg := by
  intro p₁ hp₁ p₂ hp₂ ⟨t, ht⟩
  rcases Option.isSome_iff_exists.mp hp₁ with ⟨⟨tag₁, c₁, arg₁⟩, h₁⟩
  rcases Option.isSome_iff_exists.mp hp₂ with ⟨⟨tag₂, c₂, arg₂⟩, h₂⟩
  rw [parseOracleProg_eq_some_iff] at h₁ h₂; subst h₁; subst h₂
  have hsplit : ∀ {a b : Nat.Partrec.Code} {u₁ u₂ : List Bool},
      prefixBinNat (Encodable.encode a).bits.length ++ ((Encodable.encode a).bits ++ u₁) =
        prefixBinNat (Encodable.encode b).bits.length ++ ((Encodable.encode b).bits ++ u₂) →
      a = b ∧ u₁ = u₂ := by
    intro a b u₁ u₂ heq
    have hd := congr_arg decodePrefixBinNat heq
    simp only [decodePrefixBinNat_prefixBinNat_append, Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨hlen, htail⟩
    have hbits : (Encodable.encode a).bits = (Encodable.encode b).bits := by
      have ht2 := congr_arg (List.take (Encodable.encode a).bits.length) htail
      rw [List.take_left] at ht2; rwa [hlen, List.take_left] at ht2
    have ha : a = b :=
      Encodable.encode_injective (by simpa [ofBits_bits] using congr_arg ofBits hbits)
    subst ha
    exact ⟨rfl, by simpa using congr_arg (List.drop (Encodable.encode a).bits.length) htail⟩
  cases tag₁ <;> cases tag₂
  · simp only [Bool.cond_false, encodeCompactProg_def, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and] at ht
    rcases hsplit (by simpa [List.append_assoc] using ht) with ⟨rfl, htail⟩
    have hd := congr_arg decodePrefixBinNat htail
    simp only [decodePrefixBinNat_prefixBinNat_append, Option.some.injEq, Prod.mk.injEq] at hd
    have ht_nil : t = [] := by have := congr_arg List.length hd.2; simpa [hd.1] using this
    subst ht_nil; have harg : arg₁ = arg₂ := by simpa using hd.2
    subst harg; rfl
  · simp [encodeCompactProg_def, encodeGeneralProg_def] at ht
  · simp [encodeCompactProg_def, encodeGeneralProg_def] at ht
  · simp only [Bool.cond_true, encodeGeneralProg_def, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and] at ht
    rcases hsplit (by simpa [List.append_assoc] using ht) with ⟨rfl, htail⟩
    have heq := isPrefixFree_range_selfDelim (selfDelim arg₁) ⟨arg₁, rfl⟩
      (selfDelim arg₂) ⟨arg₂, rfl⟩ ⟨t, htail⟩
    have ht_nil : t = [] := by
      have := congr_arg List.length htail; rw [heq] at this; simpa using this
    subst ht_nil
    have harg : arg₁ = arg₂ := by
      have := congr_arg decodeSelfDelim (by simpa using htail)
      simpa [decodeSelfDelim_selfDelim] using this
    subst harg; rfl

/-- The length-`b` binary prefix of an infinite oracle `x : ℕ → Bool`. -/
def prefixBits (b : ℕ) (x : ℕ → Bool) : List Bool := List.ofFn fun i : Fin b ↦ x i

lemma prefixBits_def (b : ℕ) (x : ℕ → Bool) :
    prefixBits b x = List.ofFn fun i : Fin b ↦ x i := by rfl

@[simp] lemma length_prefixBits (b : ℕ) (x : ℕ → Bool) : (prefixBits b x).length = b :=
  List.length_ofFn

private lemma take_prefixBits {a b : ℕ} (hab : a ≤ b) (x : ℕ → Bool) :
    (prefixBits b x).take a = prefixBits a x :=
  List.ext_getElem (by simp [hab]) fun i _ _ ↦ by simp [prefixBits_def]

/-- Pads a finite bit vector `w : Fin b → Bool` with trailing `false` bits. -/
def padZeros {b : ℕ} (w : Fin b → Bool) : ℕ → Bool :=
  fun i ↦ if h : i < b then w ⟨i, h⟩ else false

lemma padZeros_def {b : ℕ} (w : Fin b → Bool) :
    padZeros w = fun i ↦ if h : i < b then w ⟨i, h⟩ else false := by rfl

@[simp] theorem prefixBits_padZeros {b : ℕ} (w : Fin b → Bool) :
    prefixBits b (padZeros w) = List.ofFn w := by simp [prefixBits_def, padZeros_def]

/-- Single-stage evaluation of `Nat.Partrec.Code` `c` with `arg` on `x` at `s = Nat.pair b k`. -/
def evalOracleStep (c : Nat.Partrec.Code) (arg : List Bool) (x : ℕ → Bool) (s : ℕ) :
    Option Bool :=
  match c.evaln s.unpair.2 (Encodable.encode (arg, prefixBits s.unpair.1 x)) with
  | none => none
  | some n => match Encodable.decode (α := Option Bool) n with
    | some (some ans) => some ans | _ => none

lemma evalOracleStep_def (c : Nat.Partrec.Code) (arg : List Bool) (x : ℕ → Bool) (s : ℕ) :
    evalOracleStep c arg x s =
      match c.evaln s.unpair.2 (Encodable.encode (arg, prefixBits s.unpair.1 x)) with
      | none => none
      | some n => match Encodable.decode (α := Option Bool) n with
        | some (some ans) => some ans | _ => none := by rfl

/-- Partial evaluation of universal oracle program `p : List Bool` on oracle `x : ℕ → Bool`. -/
def evalOracleProg (p : List Bool) (x : ℕ → Bool) : Part Bool :=
  match parseOracleProg p with
  | none => Part.none | some (_, c, arg) => Nat.rfindOpt (evalOracleStep c arg x)

lemma evalOracleProg_def (p : List Bool) (x : ℕ → Bool) :
    evalOracleProg p x = match parseOracleProg p with
      | none => Part.none | some (_, c, arg) => Nat.rfindOpt (evalOracleStep c arg x) := by rfl

@[simp] lemma evalOracleProg_of_notMem {p : List Bool} (hp : p ∉ ValidOracleProg)
    (x : ℕ → Bool) : evalOracleProg p x = Part.none := by
  rw [mem_validOracleProg_iff, Option.not_isSome_iff_eq_none] at hp; rw [evalOracleProg_def, hp]

@[simp] lemma evalOracleProg_encodeGeneralProg (c : Nat.Partrec.Code) (arg : List Bool)
    (x : ℕ → Bool) :
    evalOracleProg (encodeGeneralProg c arg) x = Nat.rfindOpt (evalOracleStep c arg x) := by
  rw [evalOracleProg_def, parseOracleProg_encodeGeneralProg]

@[simp] lemma evalOracleProg_encodeCompactProg (c : Nat.Partrec.Code) (data : List Bool)
    (x : ℕ → Bool) :
    evalOracleProg (encodeCompactProg c data) x = Nat.rfindOpt (evalOracleStep c data x) := by
  rw [evalOracleProg_def, parseOracleProg_encodeCompactProg]

/-- Totalized Boolean evaluation of `p` on `x`, defaulting to `false` on divergence. -/
noncomputable def evalProgBool (p : List Bool) (x : ℕ → Bool) : Bool :=
  @Part.getOrElse Bool (evalOracleProg p x) (Classical.propDecidable _) false

lemma evalProgBool_def (p : List Bool) (x : ℕ → Bool) :
    evalProgBool p x =
      @Part.getOrElse Bool (evalOracleProg p x) (Classical.propDecidable _) false := by rfl

lemma evalProgBool_eq_of_mem {p : List Bool} {x : ℕ → Bool} {b : Bool}
    (h : b ∈ evalOracleProg p x) : evalProgBool p x = b := by
  rw [evalProgBool_def]; have hdom : (evalOracleProg p x).Dom := Part.dom_iff_mem.mpr ⟨b, h⟩
  rw [@Part.getOrElse_of_dom _ _ hdom (Classical.propDecidable _) false]
  exact Part.get_eq_of_mem h hdom

lemma evalProgBool_eq_some {p : List Bool} {x : ℕ → Bool} {b : Bool}
    (h : evalOracleProg p x = Part.some b) : evalProgBool p x = b :=
  evalProgBool_eq_of_mem (Part.eq_some_iff.mp h)

lemma evalProgBool_eq_true_iff {p : List Bool} {x : ℕ → Bool} :
    evalProgBool p x = true ↔ evalOracleProg p x = Part.some true := by
  refine ⟨fun h ↦ ?_, evalProgBool_eq_some⟩; rw [evalProgBool_def] at h
  by_cases hdom : (evalOracleProg p x).Dom
  · rw [@Part.getOrElse_of_dom _ _ hdom (Classical.propDecidable _) false] at h
    exact Part.eq_some_iff.mpr ⟨hdom, h⟩
  · rw [@Part.getOrElse_of_not_dom _ _ hdom (Classical.propDecidable _) false] at h; simp at h

/-- Predicate asserting that `p` is a valid oracle program halting on every oracle `x`. -/
@[ext] structure IsTotalProg (p : List Bool) : Prop where
  /-- The program `p` is syntactically valid. -/
  mem_valid : p ∈ ValidOracleProg
  /-- The program `p` halts on every infinite oracle input `x`. -/
  dom : ∀ x : ℕ → Bool, (evalOracleProg p x).Dom

lemma isTotalProg_iff {p : List Bool} :
    IsTotalProg p ↔ p ∈ ValidOracleProg ∧ ∀ x : ℕ → Bool, (evalOracleProg p x).Dom :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Certified total evaluation of a total oracle program `p` on `x`. -/
noncomputable def evalTotalProg (p : List Bool) (hp : IsTotalProg p) (x : ℕ → Bool) : Bool :=
  (evalOracleProg p x).get (hp.dom x)

lemma evalTotalProg_def (p : List Bool) (hp : IsTotalProg p) (x : ℕ → Bool) :
    evalTotalProg p hp x = (evalOracleProg p x).get (hp.dom x) := by rfl

lemma evalTotalProg_eq_evalProgBool (p : List Bool) (hp : IsTotalProg p) (x : ℕ → Bool) :
    evalTotalProg p hp x = evalProgBool p x := by
  rw [evalTotalProg_def, evalProgBool_def,
    @Part.getOrElse_of_dom _ _ (hp.dom x) (Classical.propDecidable _) false]

lemma evalOracleProg_eq_some_evalTotalProg (p : List Bool) (hp : IsTotalProg p) (x : ℕ → Bool) :
    evalOracleProg p x = Part.some (evalTotalProg p hp x) := (Part.some_get (hp.dom x)).symm

end OraclePrograms

section Measurability

/-- Stage evaluation `evalOracleStep c arg x s` depends only on `prefixBits s.unpair.1 x`. -/
theorem evalOracleStep_eq_of_prefix_eq {c : Nat.Partrec.Code} {arg : List Bool}
    {x₁ x₂ : ℕ → Bool} {s : ℕ} (h : prefixBits s.unpair.1 x₁ = prefixBits s.unpair.1 x₂) :
    evalOracleStep c arg x₁ s = evalOracleStep c arg x₂ s := by simp [evalOracleStep_def, h]

private lemma measurableSet_preimage_prefixBits (b : ℕ) (P : List Bool → Prop) :
    MeasurableSet {x : ℕ → Bool | P (prefixBits b x)} := by
  have heq : {x : ℕ → Bool | P (prefixBits b x)} = ⋃ (v : Fin b → Bool) (_ : P (List.ofFn v)),
      ⋂ i : Fin b, (fun x : ℕ → Bool ↦ x i) ⁻¹' {v i} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    refine ⟨fun h ↦ ⟨fun i ↦ x i, h, fun _ ↦ rfl⟩, fun ⟨v, hv, hxv⟩ ↦ ?_⟩
    rwa [show prefixBits b x = List.ofFn v by rw [prefixBits_def]; exact congr_arg _ (funext hxv)]
  rw [heq]; exact MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ measurable_pi_apply (i : ℕ) (measurableSet_singleton (v i))

private lemma mem_rfindOpt_iff_exists {α : Type*} {f : ℕ → Option α} {a : α} :
    a ∈ Nat.rfindOpt f ↔ ∃ s : ℕ, f s = some a ∧ ∀ t < s, f t = none := by
  simp only [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
  refine ⟨fun ⟨s, hs, hs3⟩ ↦ ⟨s, hs3, fun t ht ↦ ?_⟩, fun ⟨s, hs1, hs2⟩ ↦ ⟨s, ?_, hs1⟩⟩
  · have hf : false ∈ (Part.some (f t).isSome : Part Bool) := Nat.rfind_min hs ht
    rw [Part.mem_some_iff] at hf; cases hft : f t <;> simp_all
  · exact Nat.mem_rfind.mpr ⟨by simp [hs1], fun {t} ht ↦ by simp [hs2 t ht]⟩

/-- For every program `p` and bit `b`, `{x | evalOracleProg p x = Part.some b}` is measurable. -/
theorem measurableSet_evalOracleProg_eq_some (p : List Bool) (b : Bool) :
    MeasurableSet {x : ℕ → Bool | evalOracleProg p x = Part.some b} := by
  rcases hparse : parseOracleProg p with _ | ⟨tag, c, arg⟩
  · have heq : {x : ℕ → Bool | evalOracleProg p x = Part.some b} = ∅ := by
      ext x; simp [evalOracleProg_def, hparse]
    rw [heq]; exact MeasurableSet.empty
  · let step (k : ℕ) (w : List Bool) : Option Bool :=
      match c.evaln k (Encodable.encode (arg, w)) with
      | none => none
      | some n => match Encodable.decode (α := Option Bool) n with
        | some (some ans) => some ans | _ => none
    have heq : {x : ℕ → Bool | evalOracleProg p x = Part.some b} =
        ⋃ s : ℕ, {x : ℕ → Bool | evalOracleStep c arg x s = some b} ∩
          ⋂ t : {t : ℕ // t < s}, {x : ℕ → Bool | evalOracleStep c arg x t.1 = none} := by
      ext x; simp only [Set.mem_ofPred_eq, evalOracleProg_def, hparse, Part.eq_some_iff,
        mem_rfindOpt_iff_exists, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    rw [heq]; exact MeasurableSet.iUnion fun s ↦ MeasurableSet.inter
      (measurableSet_preimage_prefixBits s.unpair.1 fun w ↦ step s.unpair.2 w = some b)
      (MeasurableSet.iInter fun t ↦
        measurableSet_preimage_prefixBits t.1.unpair.1 fun w ↦ step t.1.unpair.2 w = none)

/-- For every program `p`, `{x | (evalOracleProg p x).Dom}` is measurable. -/
theorem measurableSet_evalOracleProg_dom (p : List Bool) :
    MeasurableSet {x : ℕ → Bool | (evalOracleProg p x).Dom} := by
  have heq : {x : ℕ → Bool | (evalOracleProg p x).Dom} =
      {x : ℕ → Bool | evalOracleProg p x = Part.some true} ∪
        {x : ℕ → Bool | evalOracleProg p x = Part.some false} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Part.dom_iff_mem, Part.eq_some_iff,
      Bool.exists_bool]; tauto
  rw [heq]; exact (measurableSet_evalOracleProg_eq_some p true).union
    (measurableSet_evalOracleProg_eq_some p false)

/-- For every program `p`, `{x | evalOracleProg p x = Part.none}` is measurable. -/
theorem measurableSet_evalOracleProg_eq_none (p : List Bool) :
    MeasurableSet {x : ℕ → Bool | evalOracleProg p x = Part.none} := by
  have heq : {x : ℕ → Bool | evalOracleProg p x = Part.none} =
      {x : ℕ → Bool | (evalOracleProg p x).Dom}ᶜ := by ext x; simp [Part.eq_none_iff']
  rw [heq]; exact (measurableSet_evalOracleProg_dom p).compl

/-- For every program `p` and `y : Option Bool`, the fiber `{x | evalOracleProg p x = ...}` is
measurable. -/
theorem measurableSet_evalOracleProg_eq (p : List Bool) (y : Option Bool) :
    MeasurableSet {x : ℕ → Bool | evalOracleProg p x = y.elim Part.none Part.some} := by
  cases y with
  | none => exact measurableSet_evalOracleProg_eq_none p
  | some b => exact measurableSet_evalOracleProg_eq_some p b

/-- Totalized evaluation `evalProgBool p` is measurable for every `p`. -/
theorem measurable_evalProgBool (p : List Bool) : Measurable (evalProgBool p) := by
  refine measurable_to_bool ?_
  have heq : evalProgBool p ⁻¹' {true} = {x : ℕ → Bool | evalOracleProg p x = Part.some true} := by
    ext x; simp [evalProgBool_eq_true_iff]
  rw [heq]; exact measurableSet_evalOracleProg_eq_some p true

/-- Uncurried totalized evaluation `(p, x) ↦ evalProgBool p x` is jointly measurable. -/
theorem measurable_uncurry_evalProgBool :
    Measurable (fun px : List Bool × (ℕ → Bool) ↦ evalProgBool px.1 px.2) := by
  refine measurable_to_bool ?_
  have heq : (fun px : List Bool × (ℕ → Bool) ↦ evalProgBool px.1 px.2) ⁻¹' {true} =
      ⋃ p : List Bool, ({p} : Set (List Bool)) ×ˢ {x : ℕ → Bool | evalProgBool p x = true} := by
    ext ⟨p, x⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun p ↦ (measurableSet_singleton p).prod
    ((measurable_evalProgBool p) (measurableSet_singleton true))

end Measurability

section CombinatorsAndCompleteness

private def firstSome (g : ℕ → Option Bool) : ℕ → Option Bool
  | 0 => none | m + 1 => firstSome g m <|> g m

private lemma firstSome_eq_none_iff {g : ℕ → Option Bool} {m : ℕ} :
    firstSome g m = none ↔ ∀ s < m, g s = none := by
  induction m with
  | zero => simp [firstSome]
  | succ m ih =>
    simp only [firstSome]; rcases hprev : firstSome g m with _ | a
    · refine ⟨fun hm s hs ↦ ?_, fun h ↦ h m (Nat.lt_succ_self m)⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
      · exact ih.mp hprev s hlt
      · exact hm
    · refine ⟨by simp, fun h ↦ ?_⟩
      have := ih.mpr fun s hs ↦ h s (Nat.lt_succ_of_lt hs); rw [this] at hprev; simp at hprev

private lemma firstSome_eq_some_iff {g : ℕ → Option Bool} {m : ℕ} {ans : Bool} :
    firstSome g m = some ans ↔ ∃ s < m, g s = some ans ∧ ∀ t < s, g t = none := by
  induction m generalizing ans with
  | zero => simp [firstSome]
  | succ m ih =>
    simp only [firstSome]; rcases hprev : firstSome g m with _ | a
    · have hall := firstSome_eq_none_iff.mp hprev
      refine ⟨fun h ↦ ⟨m, Nat.lt_succ_self m, h, hall⟩, fun ⟨s, hs, hs1, _⟩ ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
      · have := hall s hlt; simp_all
      · exact hs1
    · rcases (ih (ans := a)).mp hprev with ⟨s', hs', hs1', hs2'⟩
      refine ⟨fun h ↦ ⟨s', Nat.lt_succ_of_lt hs', (Option.some.inj h) ▸ hs1', hs2'⟩,
        fun ⟨s, hs, hs1, hs2⟩ ↦ ?_⟩
      rcases lt_trichotomy s s' with hlt | rfl | hgt
      · have := hs2' s hlt; simp_all
      · simp_all
      · have := hs2 s' hgt; simp_all

private lemma computable_firstSome {α : Type*} [Primcodable α] {g : α → ℕ → Option Bool}
    (hg : Computable₂ g) {m : α → ℕ} (hm : Computable m) :
    Computable fun a ↦ firstSome (g a) (m a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × Option Bool) ↦ q.2 <|> g a q.1 :=
    (Primrec.option_orElse.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hm (Computable.const none) hstep).of_eq fun a ↦ ?_
  dsimp only; generalize m a = k
  induction k with | zero => rfl | succ k ih => simp only [firstSome, ih]

private lemma primrec_firstSome {α : Type*} [Primcodable α] {g : α → ℕ → Option Bool}
    (hg : Primrec₂ g) {m : α → ℕ} (hm : Primrec m) :
    Primrec fun a ↦ firstSome (g a) (m a) := by
  have hstep : Primrec₂ fun (a : α) (q : ℕ × Option Bool) ↦ q.2 <|> g a q.1 :=
    (Primrec.option_orElse.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine (Primrec.nat_rec' hm (Primrec.const none) hstep).of_eq fun a ↦ ?_
  dsimp only; generalize m a = k
  induction k with | zero => rfl | succ k ih => simp only [firstSome, ih]

private lemma computable_prefixScan {f : List Bool × List Bool → Option Bool} (hf : Computable f) :
    Computable fun p : List Bool × List Bool ↦
      firstSome (fun i ↦ f (p.1, p.2.take i)) (p.2.length + 1) :=
  computable_firstSome
    (hf.comp ((Computable.fst.comp Computable.fst).pair
      (Primrec.list_take.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)))).to₂
    (Computable.succ.comp (Computable.list_length.comp Computable.snd))

/-- Compiles a computable prefix evaluator `f : List Bool × List Bool → Option Bool` into a
`Nat.Partrec.Code` computing `Nat.rfindOpt (fun s ↦ f (data, prefixBits s x))`. -/
noncomputable def ofComputablePrefixFn {f : List Bool × List Bool → Option Bool}
    (hf : Computable f) : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp (computable_prefixScan hf)).choose

private lemma eval_ofComputablePrefixFn {f : List Bool × List Bool → Option Bool}
    (hf : Computable f) (data w : List Bool) :
    (ofComputablePrefixFn hf).eval (Encodable.encode (data, w)) =
      Part.some (Encodable.encode (firstSome (fun i ↦ f (data, w.take i)) (w.length + 1))) := by
  have hspec := (Nat.Partrec.Code.exists_code.mp (computable_prefixScan hf)).choose_spec
  change (ofComputablePrefixFn hf).eval _ = _; rw [ofComputablePrefixFn, hspec]; simp

private lemma rfindOpt_evalOracleStep_ofComputablePrefixFn
    {f : List Bool × List Bool → Option Bool} (hf : Computable f) (arg : List Bool)
    (x : ℕ → Bool) :
    Nat.rfindOpt (evalOracleStep (ofComputablePrefixFn hf) arg x) =
      Nat.rfindOpt (fun b ↦ f (arg, prefixBits b x)) := by
  have hfwd : ∀ {ans : Bool}, ans ∈ Nat.rfindOpt (evalOracleStep (ofComputablePrefixFn hf) arg x) →
      ans ∈ Nat.rfindOpt (fun b ↦ f (arg, prefixBits b x)) := by
    intro ans hans; rcases mem_rfindOpt_iff_exists.mp hans with ⟨s, hs, _⟩
    rw [evalOracleStep_def] at hs
    rcases heval : (ofComputablePrefixFn hf).evaln s.unpair.2
        (Encodable.encode (arg, prefixBits s.unpair.1 x)) with _ | n
    · rw [heval] at hs; simp at hs
    · have hmem := Nat.Partrec.Code.evaln_sound heval
      rw [eval_ofComputablePrefixFn] at hmem
      simp only [Part.mem_some_iff, length_prefixBits] at hmem
      rw [heval] at hs; dsimp only at hs; rw [hmem, Encodable.encodek] at hs
      rcases hfs : firstSome (fun i ↦ f (arg, (prefixBits s.unpair.1 x).take i))
          (s.unpair.1 + 1) with _ | ans'
      · simp [hfs] at hs
      · rw [hfs] at hs; simp only [Option.some.injEq] at hs; subst hs
        rcases firstSome_eq_some_iff.mp hfs with ⟨i, hi, hi1, hi2⟩
        rw [take_prefixBits (Nat.lt_succ_iff.mp hi)] at hi1
        refine mem_rfindOpt_iff_exists.mpr ⟨i, hi1, fun t ht ↦ ?_⟩
        simpa [take_prefixBits (lt_of_lt_of_le ht (Nat.lt_succ_iff.mp hi)).le] using hi2 t ht
  refine Part.ext fun ans ↦ ⟨hfwd, fun hans ↦ ?_⟩
  rcases mem_rfindOpt_iff_exists.mp hans with ⟨b, hb1, hb2⟩
  have hscan : firstSome (fun i ↦ f (arg, (prefixBits b x).take i)) (b + 1) = some ans :=
    firstSome_eq_some_iff.mpr ⟨b, Nat.lt_succ_self b, by simpa [take_prefixBits le_rfl] using hb1,
      fun j hj ↦ by simpa [take_prefixBits hj.le] using hb2 j hj⟩
  have hmem : Encodable.encode (some ans : Option Bool) ∈
      (ofComputablePrefixFn hf).eval (Encodable.encode (arg, prefixBits b x)) := by
    rw [eval_ofComputablePrefixFn, length_prefixBits, hscan, Part.mem_some_iff]
  rcases Nat.Partrec.Code.evaln_complete.mp hmem with ⟨k, hk⟩
  have hstep : evalOracleStep (ofComputablePrefixFn hf) arg x (Nat.pair b k) = some ans := by
    rw [evalOracleStep_def, Nat.unpair_pair, Option.mem_def.mp hk]; simp [Encodable.encodek]
  have hdom := Nat.rfindOpt_dom.mpr ⟨Nat.pair b k, ans, hstep⟩
  have hget := Part.get_mem hdom
  rwa [Part.mem_unique (hfwd hget) hans] at hget

/-- Evaluating `encodeCompactProg (ofComputablePrefixFn hf) data` computes
`Nat.rfindOpt (fun s ↦ f (data, prefixBits s x))`. -/
theorem evalOracleProg_encodeCompactProg_ofComputablePrefixFn
    {f : List Bool × List Bool → Option Bool} (hf : Computable f) (data : List Bool)
    (x : ℕ → Bool) :
    evalOracleProg (encodeCompactProg (ofComputablePrefixFn hf) data) x =
      Nat.rfindOpt (fun s ↦ f (data, prefixBits s x)) := by
  rw [evalOracleProg_encodeCompactProg, rfindOpt_evalOracleStep_ofComputablePrefixFn]

/-- Evaluating `encodeGeneralProg (ofComputablePrefixFn hf) arg` computes
`Nat.rfindOpt (fun s ↦ f (arg, prefixBits s x))`. -/
theorem evalOracleProg_encodeGeneralProg_ofComputablePrefixFn
    {f : List Bool × List Bool → Option Bool} (hf : Computable f) (arg : List Bool)
    (x : ℕ → Bool) :
    evalOracleProg (encodeGeneralProg (ofComputablePrefixFn hf) arg) x =
      Nat.rfindOpt (fun s ↦ f (arg, prefixBits s x)) := by
  rw [evalOracleProg_encodeGeneralProg, rfindOpt_evalOracleStep_ofComputablePrefixFn]

/-- A fixed total default oracle program outputting `false` on every oracle `x`. -/
noncomputable def defaultProg : List Bool :=
  encodeCompactProg (ofComputablePrefixFn (Computable.const (some false : Option Bool))) []

lemma defaultProg_def : defaultProg = encodeCompactProg
    (ofComputablePrefixFn (Computable.const (some false : Option Bool))) [] := by rfl

@[simp] lemma defaultProg_mem_validOracleProg : defaultProg ∈ ValidOracleProg := by
  rw [defaultProg_def]; exact encodeCompactProg_mem_validOracleProg _ _

@[simp] theorem evalOracleProg_defaultProg (x : ℕ → Bool) :
    evalOracleProg defaultProg x = Part.some false := by
  rw [defaultProg_def, evalOracleProg_encodeCompactProg_ofComputablePrefixFn, Part.eq_some_iff]
  have hdom : (Nat.rfindOpt (fun (_ : ℕ) ↦ some false)).Dom := Nat.rfindOpt_dom.mpr ⟨0, false, rfl⟩
  refine ⟨hdom, ?_⟩
  rcases mem_rfindOpt_iff_exists.mp (Part.get_mem hdom) with ⟨_, hs, _⟩
  exact (Option.some.inj hs).symm

lemma isTotalProg_defaultProg : IsTotalProg defaultProg :=
  ⟨defaultProg_mem_validOracleProg, fun x ↦ by simp⟩

@[simp] lemma evalProgBool_defaultProg (x : ℕ → Bool) : evalProgBool defaultProg x = false :=
  evalProgBool_eq_some (evalOracleProg_defaultProg x)

private def encode4WithMaxLast (w₀ w₁ w₂ w₃ : List Bool) : List Bool :=
  let m := max (max w₀.length w₁.length) (max w₂.length w₃.length)
  let enc (w : List Bool) := prefixBinNat w.length ++ w
  if w₀.length = m then [false, false] ++ enc w₁ ++ enc w₂ ++ enc w₃ ++ w₀
  else if w₁.length = m then [false, true] ++ enc w₀ ++ enc w₂ ++ enc w₃ ++ w₁
  else if w₂.length = m then [true, false] ++ enc w₀ ++ enc w₁ ++ enc w₃ ++ w₂
  else [true, true] ++ enc w₀ ++ enc w₁ ++ enc w₂ ++ w₃

private def popBlock (r : List Bool) : Option (List Bool × List Bool) :=
  (decodePrefixBinNat r).bind fun (len, r1) ↦
    if len ≤ r1.length then some (r1.take len, r1.drop len) else none

private lemma primrec_popBlock : Primrec popBlock :=
  Primrec.option_bind primrec_decodePrefixBinNat
    ((Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
      (Primrec.option_some.comp ((Primrec.list_take.comp Primrec.fst Primrec.snd).pair
        (Primrec.list_drop.comp Primrec.fst Primrec.snd))) (Primrec.const none)).comp
      Primrec.snd).to₂

@[simp] private lemma popBlock_append (w rest : List Bool) :
    popBlock (prefixBinNat w.length ++ (w ++ rest)) = some (w, rest) := by
  rw [popBlock, decodePrefixBinNat_prefixBinNat_append]; simp

private def pop3Blocks (r : List Bool) : Option (List Bool × List Bool × List Bool × List Bool) :=
  (popBlock r).bind fun (a, r1) ↦ (popBlock r1).bind fun (b, r2) ↦
    (popBlock r2).map fun (c, d) ↦ (a, b, c, d)

private lemma primrec_pop3Blocks : Primrec pop3Blocks :=
  Primrec.option_bind primrec_popBlock
    (Primrec.option_bind (primrec_popBlock.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.option_map (primrec_popBlock.comp (Primrec.snd.comp Primrec.snd))
        (((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd))))).to₂).to₂).to₂

private def decode4WithMaxLast (r : List Bool) :
    Option (List Bool × List Bool × List Bool × List Bool) :=
  (r[0]?).bind fun b₀ ↦ (r[1]?).bind fun b₁ ↦ (pop3Blocks (r.drop 2)).map fun (a, b, c, d) ↦
    cond b₀ (cond b₁ (a, b, c, d) (a, b, d, c)) (cond b₁ (a, d, b, c) (d, a, b, c))

private lemma primrec_decode4WithMaxLast : Primrec decode4WithMaxLast := by
  let Q := ((List Bool × Bool) × Bool) × (List Bool × List Bool × List Bool × List Bool)
  have hrot : Primrec fun p : Q ↦
      let a := p.2.1; let b := p.2.2.1; let c := p.2.2.2.1; let d := p.2.2.2.2
      cond p.1.1.2 (cond p.1.2 (a, b, c, d) (a, b, d, c))
        (cond p.1.2 (a, d, b, c) (d, a, b, c)) := by
    have ha : Primrec fun p : Q ↦ p.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun p : Q ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun p : Q ↦ p.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hd : Primrec fun p : Q ↦ p.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.cond (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.cond (Primrec.snd.comp Primrec.fst)
        (ha.pair (hb.pair (hc.pair hd))) (ha.pair (hb.pair (hd.pair hc))))
      (Primrec.cond (Primrec.snd.comp Primrec.fst)
        (ha.pair (hd.pair (hb.pair hc))) (hd.pair (ha.pair (hb.pair hc))))
  exact Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 1))
      (Primrec.option_map (primrec_pop3Blocks.comp
        (Primrec.list_drop.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
        hrot.to₂).to₂).to₂

@[simp] private lemma decode4WithMaxLast_encode4WithMaxLast (w₀ w₁ w₂ w₃ : List Bool) :
    decode4WithMaxLast (encode4WithMaxLast w₀ w₁ w₂ w₃) = some (w₀, w₁, w₂, w₃) := by
  simp only [encode4WithMaxLast]
  split_ifs <;> simp [decode4WithMaxLast, pop3Blocks, List.append_assoc]

private lemma length_encode4WithMaxLast_bounds (w₀ w₁ w₂ w₃ : List Bool) :
    let m := max (max w₀.length w₁.length) (max w₂.length w₃.length)
    (encode4WithMaxLast w₀ w₁ w₂ w₃).length ≤ 7 * m + 29 ∧
      (encode4WithMaxLast w₀ w₁ w₂ w₃).length + (prefixBinNat m).length =
        2 + (prefixBinNat w₀.length).length + (prefixBinNat w₁.length).length +
          (prefixBinNat w₂.length).length + (prefixBinNat w₃.length).length +
          w₀.length + w₁.length + w₂.length + w₃.length := by
  intro m
  have hm0 : w₀.length ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm1 : w₁.length ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm2 : w₂.length ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : w₃.length ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp0 := length_prefixBinNat_le_add_nine w₀.length
  have hp1 := length_prefixBinNat_le_add_nine w₁.length
  have hp2 := length_prefixBinNat_le_add_nine w₂.length
  have hp3 := length_prefixBinNat_le_add_nine w₃.length
  simp only [encode4WithMaxLast]; split_ifs with h0 h1 h2
  · have hm : m = w₀.length := h0.symm
    rw [hm]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have hm : m = w₁.length := h1.symm
    rw [hm]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have hm : m = w₂.length := h2.symm
    rw [hm]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have hm : m = w₃.length := by omega
    rw [hm]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

private def simPrefixStep (c : Nat.Partrec.Code) (arg w : List Bool) (s : ℕ) : Option Bool :=
  match c.evaln s.unpair.2 (Encodable.encode (arg, w.take s.unpair.1)) with
  | none => none
  | some n => match Encodable.decode (α := Option Bool) n with
    | some (some ans) => some ans | _ => none

private lemma primrec_simPrefixStep :
    Primrec₂ fun (p : Nat.Partrec.Code × List Bool × List Bool) (s : ℕ) ↦
      simPrefixStep p.1 p.2.1 p.2.2 s := by
  have heval : Primrec fun q : (Nat.Partrec.Code × List Bool × List Bool) × ℕ ↦
      q.1.1.evaln q.2.unpair.2 (Encodable.encode (q.1.2.1, q.1.2.2.take q.2.unpair.1)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.encode_iff.2 ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.list_take.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
  have hdec : Primrec fun n : ℕ ↦
      match Encodable.decode (α := Option Bool) n with
      | some (some ans) => some ans | _ => none :=
    (Primrec.option_casesOn (Primrec.decode (α := Option Bool)) (Primrec.const none)
      Primrec₂.right).of_eq fun n ↦ by
      rcases Encodable.decode (α := Option Bool) n with _ | (_ | _) <;> rfl
  refine (Primrec.option_bind heval (hdec.comp Primrec.snd).to₂).to₂.of_eq fun p s ↦ ?_
  dsimp only [simPrefixStep]
  rcases p.1.evaln s.unpair.2 (Encodable.encode (p.2.1, p.2.2.take s.unpair.1)) with _ | n <;> rfl

private def simPrefixProg (c : Nat.Partrec.Code) (arg w : List Bool) : Option Bool :=
  firstSome (simPrefixStep c arg w) (w.length + 1)

private lemma simPrefixProg_prefixBits_eq_some_iff {c : Nat.Partrec.Code} {arg : List Bool}
    {m : ℕ} {x : ℕ → Bool} {ans : Bool} :
    simPrefixProg c arg (prefixBits m x) = some ans ↔
      ∃ s ≤ m, evalOracleStep c arg x s = some ans ∧ ∀ t < s, evalOracleStep c arg x t = none := by
  have hstep : ∀ s ≤ m, simPrefixStep c arg (prefixBits m x) s = evalOracleStep c arg x s :=
    fun s hs ↦ by
      simp only [simPrefixStep, evalOracleStep_def,
        take_prefixBits ((Nat.unpair_left_le s).trans hs)]; rfl
  rw [simPrefixProg, length_prefixBits, firstSome_eq_some_iff]
  refine ⟨fun ⟨s, hs, hs1, hs2⟩ ↦ ⟨s, Nat.lt_succ_iff.mp hs, ?_, fun t ht ↦ ?_⟩,
      fun ⟨s, hs, hs1, hs2⟩ ↦ ⟨s, Nat.lt_succ_of_le hs, ?_, fun t ht ↦ ?_⟩⟩
  · rwa [← hstep s (Nat.lt_succ_iff.mp hs)]
  · rw [← hstep t (ht.le.trans (Nat.lt_succ_iff.mp hs))]; exact hs2 t ht
  · rwa [hstep s hs]
  · rw [hstep t (ht.le.trans hs)]; exact hs2 t ht

private def xorPrefixFn (q : List Bool × List Bool) : Option Bool :=
  (decode4WithMaxLast q.1).bind fun (c₁Bits, arg₁, c₂Bits, arg₂) ↦
    let c₁ := Denumerable.ofNat Nat.Partrec.Code (ofBits c₁Bits)
    let c₂ := Denumerable.ofNat Nat.Partrec.Code (ofBits c₂Bits)
    (simPrefixProg c₁ arg₁ q.2).bind fun b₁ ↦ (simPrefixProg c₂ arg₂ q.2).map fun b₂ ↦ xor b₁ b₂

private lemma primrec_xorPrefixFn : Primrec xorPrefixFn := by
  have hsim : Primrec fun r : (Nat.Partrec.Code × List Bool) × List Bool ↦
      simPrefixProg r.1.1 r.1.2 r.2 :=
    primrec_firstSome (primrec_simPrefixStep.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst))) Primrec.snd).to₂
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  let T := (List Bool × List Bool) × (List Bool × List Bool × List Bool × List Bool)
  have hc₁ : Primrec fun r : T ↦
      ((Denumerable.ofNat Nat.Partrec.Code (ofBits r.2.1), r.2.2.1), r.1.2) :=
    (((Primrec.ofNat Nat.Partrec.Code).comp
      (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd))).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)
  have hc₂ : Primrec fun r : T × Bool ↦
      ((Denumerable.ofNat Nat.Partrec.Code (ofBits r.1.2.2.2.1), r.1.2.2.2.2), r.1.1.2) :=
    (((Primrec.ofNat Nat.Partrec.Code).comp (primrec_ofBits.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hxor : Primrec fun p : (T × Bool) × Bool ↦ xor p.1.2 p.2 :=
    (Primrec.cond (Primrec.snd.comp Primrec.fst) (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq
      fun p ↦ by cases p.1.2 <;> cases p.2 <;> rfl
  exact Primrec.option_bind (primrec_decode4WithMaxLast.comp Primrec.fst)
    (Primrec.option_bind (hsim.comp hc₁).to₂
      (Primrec.option_map (hsim.comp hc₂).to₂ hxor.to₂).to₂).to₂

private noncomputable def xorCode : Nat.Partrec.Code :=
  ofComputablePrefixFn primrec_xorPrefixFn.to_comp

/-- Constant additive overhead of `xorProg` over `p₁.length + p₂.length`. -/
noncomputable def xorProgOverhead : ℕ :=
  1 + (prefixBinNat (Encodable.encode xorCode).bits.length).length +
    (Encodable.encode xorCode).bits.length + 28

/-- Composes valid oracle programs `p₁, p₂` into a valid oracle program computing their
pointwise XOR, with additive length overhead bounded by `xorProgOverhead`. -/
noncomputable def xorProg (p₁ p₂ : List Bool) : List Bool :=
  match parseOracleProg p₁, parseOracleProg p₂ with
  | some (_, c₁, arg₁), some (_, c₂, arg₂) => encodeCompactProg xorCode
      (encode4WithMaxLast (Encodable.encode c₁).bits arg₁ (Encodable.encode c₂).bits arg₂)
  | _, _ => defaultProg

@[simp] lemma xorProg_mem_validOracleProg (p₁ p₂ : List Bool) :
    xorProg p₁ p₂ ∈ ValidOracleProg := by
  rw [xorProg]
  rcases parseOracleProg p₁ with _ | ⟨_, c₁, arg₁⟩ <;>
    rcases parseOracleProg p₂ with _ | ⟨_, c₂, arg₂⟩ <;>
    first | exact defaultProg_mem_validOracleProg | exact encodeCompactProg_mem_validOracleProg _ _

/-- Length of `xorProg p₁ p₂` is bounded by `p₁.length + p₂.length + xorProgOverhead`. -/
theorem length_xorProg_le {p₁ p₂ : List Bool} (hp₁ : p₁ ∈ ValidOracleProg)
    (hp₂ : p₂ ∈ ValidOracleProg) :
    (xorProg p₁ p₂).length ≤ p₁.length + p₂.length + xorProgOverhead := by
  rcases Option.isSome_iff_exists.mp hp₁ with ⟨⟨tag₁, c₁, arg₁⟩, h₁⟩
  rcases Option.isSome_iff_exists.mp hp₂ with ⟨⟨tag₂, c₂, arg₂⟩, h₂⟩
  have hlen : ∀ {p tag c arg}, parseOracleProg p = some (tag, c, arg) →
      1 + (prefixBinNat (Encodable.encode c).bits.length).length +
        (Encodable.encode c).bits.length + (prefixBinNat arg.length).length + arg.length ≤
        p.length + 8 := by
    intro p tag c arg hp; rw [parseOracleProg_eq_some_iff.mp hp]; cases tag
    · simp only [Bool.cond_false, length_encodeCompactProg]; omega
    · simp only [Bool.cond_true, length_encodeGeneralProg]
      have := length_prefixBinNat_le_add_nine arg.length; omega
  have hlen₁ := hlen h₁; have hlen₂ := hlen h₂
  let w₀ := (Encodable.encode c₁).bits; let w₂ := (Encodable.encode c₂).bits
  let data := encode4WithMaxLast w₀ arg₁ w₂ arg₂
  let m := max (max w₀.length arg₁.length) (max w₂.length arg₂.length)
  have hbd := length_encode4WithMaxLast_bounds w₀ arg₁ w₂ arg₂
  have hpdata := (length_prefixBinNat_mono hbd.1).trans (length_prefixBinNat_linear_shift m)
  dsimp only [w₀, w₂, m, data] at hbd hpdata
  rw [xorProg, h₁, h₂]; change (encodeCompactProg xorCode data).length ≤ _
  dsimp only [w₀, w₂, data]; rw [length_encodeCompactProg]; unfold xorProgOverhead; omega

/-- Evaluating `xorProg p₁ p₂` computes the partial monadic XOR of `evalOracleProg p₁` and
`evalOracleProg p₂`. -/
theorem evalOracleProg_xorProg {p₁ p₂ : List Bool} (hp₁ : p₁ ∈ ValidOracleProg)
    (hp₂ : p₂ ∈ ValidOracleProg) (x : ℕ → Bool) :
    evalOracleProg (xorProg p₁ p₂) x =
      (evalOracleProg p₁ x).bind fun b₁ ↦ (evalOracleProg p₂ x).map (xor b₁) := by
  rcases Option.isSome_iff_exists.mp hp₁ with ⟨⟨_, c₁, arg₁⟩, h₁⟩
  rcases Option.isSome_iff_exists.mp hp₂ with ⟨⟨_, c₂, arg₂⟩, h₂⟩
  rw [xorProg, h₁, h₂, xorCode, evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
  have hfn : ∀ m : ℕ, xorPrefixFn (encode4WithMaxLast (Encodable.encode c₁).bits arg₁
      (Encodable.encode c₂).bits arg₂, prefixBits m x) =
      (simPrefixProg c₁ arg₁ (prefixBits m x)).bind fun b₁ ↦
        (simPrefixProg c₂ arg₂ (prefixBits m x)).map (xor b₁) := fun m ↦ by
    simp [xorPrefixFn, ofBits_bits, Denumerable.ofNat_encode]
  rw [show evalOracleProg p₁ x = Nat.rfindOpt (evalOracleStep c₁ arg₁ x) by
      rw [evalOracleProg_def, h₁],
    show evalOracleProg p₂ x = Nat.rfindOpt (evalOracleStep c₂ arg₂ x) by
      rw [evalOracleProg_def, h₂]]
  refine Part.ext fun b ↦ ?_
  simp only [mem_rfindOpt_iff_exists, hfn, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    simPrefixProg_prefixBits_eq_some_iff, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨m, ⟨b₁, ⟨s₁, _, hs₁, hs₁'⟩, b₂, ⟨s₂, _, hs₂, hs₂'⟩, rfl⟩, _⟩
    exact ⟨b₁, ⟨s₁, hs₁, hs₁'⟩, b₂, ⟨s₂, hs₂, hs₂'⟩, rfl⟩
  · rintro ⟨b₁, ⟨s₁, hs₁, hs₁'⟩, b₂, ⟨s₂, hs₂, hs₂'⟩, rfl⟩
    let P (m : ℕ) : Prop :=
      ∃ b₁' b₂', (∃ s₁' ≤ m, evalOracleStep c₁ arg₁ x s₁' = some b₁' ∧
          ∀ t < s₁', evalOracleStep c₁ arg₁ x t = none) ∧
        (∃ s₂' ≤ m, evalOracleStep c₂ arg₂ x s₂' = some b₂' ∧
          ∀ t < s₂', evalOracleStep c₂ arg₂ x t = none)
    have hex : ∃ m, P m := ⟨max s₁ s₂, b₁, b₂, ⟨s₁, le_max_left _ _, hs₁, hs₁'⟩,
      ⟨s₂, le_max_right _ _, hs₂, hs₂'⟩⟩
    classical
    rcases Nat.find_spec hex with ⟨b₁', b₂', hb₁', hb₂'⟩
    have hb₁_eq : b₁' = b₁ := Part.mem_unique
      (mem_rfindOpt_iff_exists.mpr ⟨hb₁'.choose, hb₁'.choose_spec.2⟩)
      (mem_rfindOpt_iff_exists.mpr ⟨s₁, hs₁, hs₁'⟩)
    have hb₂_eq : b₂' = b₂ := Part.mem_unique
      (mem_rfindOpt_iff_exists.mpr ⟨hb₂'.choose, hb₂'.choose_spec.2⟩)
      (mem_rfindOpt_iff_exists.mpr ⟨s₂, hs₂, hs₂'⟩)
    refine ⟨Nat.find hex, ⟨b₁', hb₁', b₂', hb₂', by rw [hb₁_eq, hb₂_eq]⟩, fun t ht ↦ ?_⟩
    have hnot : ¬ P t := Nat.find_min hex ht
    rcases o₁ : simPrefixProg c₁ arg₁ (prefixBits t x) with _ | u₁
    · rfl
    · rcases o₂ : simPrefixProg c₂ arg₂ (prefixBits t x) with _ | u₂
      · simp
      · exact False.elim (hnot ⟨u₁, u₂, simPrefixProg_prefixBits_eq_some_iff.mp o₁,
          simPrefixProg_prefixBits_eq_some_iff.mp o₂⟩)

lemma isTotalProg_xorProg {p₁ p₂ : List Bool} (hp₁ : IsTotalProg p₁) (hp₂ : IsTotalProg p₂) :
    IsTotalProg (xorProg p₁ p₂) := by
  refine ⟨xorProg_mem_validOracleProg p₁ p₂, fun x ↦ ?_⟩
  rw [evalOracleProg_xorProg hp₁.mem_valid hp₂.mem_valid]
  exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind (Part.get_mem (hp₁.dom x))
    (Part.mem_map _ (Part.get_mem (hp₂.dom x)))⟩

@[simp] theorem evalProgBool_xorProg {p₁ p₂ : List Bool} (hp₁ : IsTotalProg p₁)
    (hp₂ : IsTotalProg p₂) (x : ℕ → Bool) :
    evalProgBool (xorProg p₁ p₂) x = xor (evalProgBool p₁ x) (evalProgBool p₂ x) := by
  apply evalProgBool_eq_some
  rw [evalOracleProg_xorProg hp₁.mem_valid hp₂.mem_valid,
    evalOracleProg_eq_some_evalTotalProg p₁ hp₁ x,
    evalOracleProg_eq_some_evalTotalProg p₂ hp₂ x,
    evalTotalProg_eq_evalProgBool, evalTotalProg_eq_evalProgBool]
  simp

/-- Canonical `ℕ →. ℕ` oracle encoding an infinite Boolean sequence `x : ℕ → Bool`. -/
def oracleOfBits (x : ℕ → Bool) : ℕ →. ℕ := fun i ↦ Part.some (x i).toNat

lemma oracleOfBits_def (x : ℕ → Bool) (i : ℕ) : oracleOfBits x i = Part.some (x i).toNat := by rfl

/-- Any function `f : (ℕ → Bool) → Bool` computed by a computable prefix evaluator is computed by
a total valid oracle program. -/
theorem exists_totalProg_of_computablePrefix {f : (ℕ → Bool) → Bool} {g : List Bool → Option Bool}
    (hg : Computable g)
    (hf : ∀ x : ℕ → Bool, Nat.rfindOpt (fun b ↦ g (prefixBits b x)) = Part.some (f x)) :
    ∃ p, IsTotalProg p ∧ ∀ x : ℕ → Bool, evalOracleProg p x = Part.some (f x) := by
  let p := encodeCompactProg (ofComputablePrefixFn (hg.comp Computable.snd)) []
  have hev : ∀ x, evalOracleProg p x = Part.some (f x) := fun x ↦ by
    rw [evalOracleProg_encodeCompactProg_ofComputablePrefixFn]; exact hf x
  exact ⟨p, ⟨encodeCompactProg_mem_validOracleProg _ _, fun x ↦ by rw [hev x]; trivial⟩, hev⟩

private lemma primrec_singleOraclePrefixFn :
    Primrec fun q : List Bool × List Bool ↦
      (Encodable.decode (α := TauCeti.Oracle.Single.Code × ℕ) (ofBits q.1)).bind fun (c, n) ↦
        (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (q.2.map Bool.toNat)[z]?)
          q.2.length c n).map fun d ↦ decide (d.output ≠ 0) := by
  have hdec : Primrec fun q : List Bool × List Bool ↦
      Encodable.decode (α := TauCeti.Oracle.Single.Code × ℕ) (ofBits q.1) :=
    (Primrec.decode (α := TauCeti.Oracle.Single.Code × ℕ)).comp (primrec_ofBits.comp Primrec.fst)
  have hbool : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl
  have hev : Primrec fun p : (List Bool × List Bool) × (TauCeti.Oracle.Single.Code × ℕ) ↦
      TauCeti.Oracle.Single.Code.evaln (fun z ↦ (p.1.2.map Bool.toNat)[z]?)
        p.1.2.length p.2.1 p.2.2 :=
    TauCeti.Oracle.Single.Code.primrec_evaln_list.comp
      ((Primrec.list_map (Primrec.snd.comp Primrec.fst) (hbool.comp Primrec.snd).to₂).pair
        ((Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd))))
  have hout : Primrec₂ fun (_ : (List Bool × List Bool) × (TauCeti.Oracle.Single.Code × ℕ))
      (d : TauCeti.Oracle.Single.Code.Halt) ↦ decide (d.output ≠ 0) :=
    (Primrec.ite (Primrec.eq.comp (TauCeti.Oracle.Single.Code.Halt.primrec_output.comp Primrec.snd)
      (Primrec.const 0)) (Primrec.const false) (Primrec.const true)).to₂.of_eq fun _ d ↦ by simp
  exact Primrec.option_bind hdec (Primrec.option_map hev hout).to₂

/-- Every `TauCeti.Oracle.Single.Code` program `c` on input `n` is simulated across all oracles
`x : ℕ → Bool` by a single program `p ∈ ValidOracleProg`. -/
theorem exists_prog_of_singleOracleCode (c : TauCeti.Oracle.Single.Code) (n : ℕ) :
    ∃ p ∈ ValidOracleProg, ∀ x : ℕ → Bool,
      evalOracleProg p x = (c.eval (oracleOfBits x) n).map (· != 0) := by
  let data := (Encodable.encode (c, n)).bits
  let p := encodeCompactProg (ofComputablePrefixFn primrec_singleOraclePrefixFn.to_comp) data
  refine ⟨p, encodeCompactProg_mem_validOracleProg _ _, fun x ↦ ?_⟩
  rw [evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
  have hstep : ∀ k, (Encodable.decode (α := TauCeti.Oracle.Single.Code × ℕ) (ofBits data)).bind
      (fun cn ↦ (TauCeti.Oracle.Single.Code.evaln (fun z ↦ ((prefixBits k x).map Bool.toNat)[z]?)
        (prefixBits k x).length cn.1 cn.2).map fun d ↦ decide (d.output ≠ 0)) =
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ ((List.range k).map (fun i ↦ (x i).toNat))[z]?)
        k c n).map fun d ↦ (d.output != 0) := fun k ↦ by
    have hmap : (prefixBits k x).map Bool.toNat = (List.range k).map (fun i ↦ (x i).toNat) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [prefixBits_def]
    have hbne : ∀ d : TauCeti.Oracle.Single.Code.Halt,
        (!decide (d.output = 0)) = (d.output != 0) := fun d ↦ by cases d.output <;> rfl
    simp [data, ofBits_bits, hmap, hbne]
  have hor : oracleOfBits x = ((fun i ↦ (x i).toNat) : ℕ → ℕ) := rfl
  refine Part.ext fun b ↦ ?_
  rw [hor]; simp only [mem_rfindOpt_iff_exists, hstep, Option.map_eq_some_iff,
    Option.map_eq_none_iff, Part.mem_map_iff,
    TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map]
  constructor
  · rintro ⟨k, ⟨d, hd, rfl⟩, _⟩; exact ⟨d.output, ⟨k, d, hd, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨k, d, hd, rfl⟩, rfl⟩
    let P (k : ℕ) : Prop := (TauCeti.Oracle.Single.Code.evaln
      (fun z ↦ ((List.range k).map (fun i ↦ (x i).toNat))[z]?) k c n).isSome
    have hex : ∃ k, P k := ⟨k, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩
    classical
    rcases Option.isSome_iff_exists.mp (Nat.find_spec hex) with ⟨d₀, hd₀⟩
    have h1 := (TauCeti.Oracle.Single.Code.evaln_range_map (fun i ↦ (x i).toNat) k c n).symm ▸ hd
    have h2 := (TauCeti.Oracle.Single.Code.evaln_range_map
      (fun i ↦ (x i).toNat) (Nat.find hex) c n).symm ▸ hd₀
    have hd_eq : d₀ = d := TauCeti.Oracle.Single.Code.evaln_unique h2 h1
    refine ⟨Nat.find hex, ⟨d₀, hd₀, by subst hd_eq; simp⟩, fun t ht ↦ ?_⟩
    rcases h : TauCeti.Oracle.Single.Code.evaln
        (fun z ↦ ((List.range t).map (fun i ↦ (x i).toNat))[z]?) t c n with _ | d'
    · rfl
    · exact absurd (Option.isSome_iff_exists.mpr ⟨d', h⟩) (Nat.find_min hex ht)

/-- Total specialization of `exists_prog_of_singleOracleCode` when `c.eval (oracleOfBits x) n`
halts for every oracle `x`. -/
theorem exists_totalProg_of_singleOracleCode (c : TauCeti.Oracle.Single.Code) (n : ℕ)
    (hdom : ∀ x : ℕ → Bool, (c.eval (oracleOfBits x) n).Dom) :
    ∃ p, ∃ hp : IsTotalProg p, ∀ x : ℕ → Bool,
      evalTotalProg p hp x = (((c.eval (oracleOfBits x) n).get (hdom x)) != 0) := by
  rcases exists_prog_of_singleOracleCode c n with ⟨p, hp, hev⟩
  have htot : IsTotalProg p := ⟨hp, fun x ↦ by
    rw [hev x]; exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ (Part.get_mem (hdom x))⟩⟩
  refine ⟨p, htot, fun x ↦ ?_⟩
  rw [evalTotalProg_def]
  exact Part.get_eq_of_mem (by rw [hev x]; exact Part.mem_map _ (Part.get_mem (hdom x))) _

private lemma recursiveIn_rfindOpt {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α → ℕ → Option σ} (hf : ComputableIn₂ O f) :
    RecursiveIn O fun a ↦ Nat.rfindOpt (f a) := by
  have hencArgPair : Nat.RecursiveIn O fun p : ℕ ↦
      ((Encodable.decode (α := α) p.unpair.1).map fun a ↦
        Encodable.encode (a, p.unpair.2) : Part ℕ) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 (Computable.ofOption (Primrec.option_map
      (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.encode_iff.2 (Primrec.snd.pair (Primrec.snd.comp
        (Primrec.unpair.comp Primrec.fst)))).to₂).to_comp))
  have hrfind : Nat.RecursiveIn O fun n : ℕ ↦
      (Encodable.decode (α := α) n : Part α).bind fun a ↦
        Nat.rfind fun s ↦ Part.some (f a s).isSome := by
    have hg : ComputableIn₂ O fun (a : α) (s : ℕ) ↦ if (f a s).isSome then 0 else 1 :=
      ((Primrec.cond (Primrec.option_isSome.comp Primrec.id) (Primrec.const 0)
        (Primrec.const 1)).computableIn.comp hf).of_eq fun q ↦ by cases f q.1 q.2 <;> simp
    refine (Nat.RecursiveIn.rfind (Nat.RecursiveIn.comp hg hencArgPair)).of_eq fun n ↦ ?_
    rcases hd : Encodable.decode (α := α) n with _ | a
    · simp only [Part.coe_none, Part.bind_none]
      exact Nat.rfind_zero_none _ (by simp [Nat.unpair_pair, hd])
    · simp only [Part.coe_some, Part.bind_some]; congr 1; funext s
      simp [Nat.unpair_pair, hd, Encodable.encodek]; cases f a s <;> simp
  have hopt : ComputableIn₂ O fun (a : α) (s : ℕ) ↦ (f a s).map Encodable.encode :=
    (Primrec.option_map₁ (Primrec.encode (α := σ))).computableIn.comp hf
  have hfromOpt : Nat.RecursiveIn O fun k : ℕ ↦
      (Encodable.decode (α := Option ℕ) k : Part (Option ℕ)).bind fun o ↦ (o : Part ℕ) :=
    Nat.RecursiveIn.of_eq
      (Partrec.recursiveIn (Computable.ofOption (Computable.id (α := Option ℕ))))
      fun k ↦ by rcases Encodable.decode (α := Option ℕ) k with _ | o <;> simp [Part.map_id']
  have hpair : Nat.RecursiveIn O fun n : ℕ ↦
      (Encodable.decode (α := α) n : Part α).bind fun a ↦
        (Nat.rfind fun s ↦ Part.some (f a s).isSome).map (Nat.pair n) := by
    refine ((Nat.Primrec.id.recursiveIn (O := O)).pair hrfind).of_eq fun n ↦ ?_
    rcases Encodable.decode (α := α) n with _ | a <;>
      simp [Seq.seq, Part.map_eq_map, Part.map_some]
  refine ((hfromOpt.comp (Nat.RecursiveIn.comp hopt hencArgPair)).comp hpair).of_eq fun n ↦ ?_
  rcases hd : Encodable.decode (α := α) n with _ | a
  · simp
  · simp only [Part.coe_some, Part.bind_some, Part.bind_eq_bind]
    refine Part.ext fun k ↦ ?_
    rw [Part.mem_map_iff, Part.mem_bind_iff]
    constructor
    · rintro ⟨p, hp, hk⟩
      rw [Part.mem_map_iff] at hp; rcases hp with ⟨s, hs, rfl⟩
      simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff,
        Part.mem_some_iff, Nat.unpair_pair, hd, Option.map_some] at hk
      rcases hk with ⟨w₁, ⟨w, hw, _, hw2, _, rfl, rfl⟩, o, ho, rfl⟩
      rw [Option.some.injEq] at hw; subst hw
      rw [Encodable.encodek, Option.some.injEq] at hw2; subst hw2
      rw [Encodable.encodek, Option.some.injEq] at ho
      rcases Option.map_eq_some_iff.mp ho with ⟨b, hb, rfl⟩
      exact ⟨b, Part.mem_bind hs (Part.mem_coe.mpr hb), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [Nat.rfindOpt] at hb
      rcases Part.mem_bind_iff.mp hb with ⟨s, hs, hbs⟩
      rw [Part.mem_coe, Option.mem_def] at hbs
      refine ⟨Nat.pair n s, Part.mem_map (Nat.pair n) hs, ?_⟩
      simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff,
        Part.mem_some_iff, Nat.unpair_pair, hd, Option.map_some]
      exact ⟨_, ⟨_, rfl, _, Encodable.encodek _, _, rfl, rfl⟩, _, Encodable.encodek _,
        by simp [hbs]⟩

private lemma computableIn_evalOracleStep (c : Nat.Partrec.Code) (x : ℕ → Bool) :
    ComputableIn₂ {oracleOfBits x} (fun (arg : List Bool) (s : ℕ) ↦
      evalOracleStep c arg x s) := by
  have horacle : ComputableIn {oracleOfBits x} (fun i : ℕ ↦ (x i).toNat) :=
    RecursiveIn.oracle (oracleOfBits x) rfl
  have hlist : ComputableIn {oracleOfBits x} (fun b : ℕ ↦ prefixBits b x) := by
    have h1 := ComputableIn₂.list_range_map (α := Unit) (β := ℕ)
      (show ComputableIn₂ {oracleOfBits x} (fun (_ : Unit) (i : ℕ) ↦ (x i).toNat) from
        horacle.comp ComputableIn.snd)
    have htoBool : Primrec (fun l : List ℕ ↦ l.map (· != 0)) := Primrec.list_map Primrec.id
      ((Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.const false) (Primrec.const true)).to₂.of_eq fun _ k ↦ by cases k <;> rfl)
    refine RecursiveIn.of_eq (htoBool.computableIn.comp
      (h1.comp ((ComputableIn.const ()).pair ComputableIn.id))) fun b ↦
      congr_arg Part.some (List.ext_getElem (by simp) fun i _ _ ↦ by simp [prefixBits_def])
  have hdec : Primrec fun n : ℕ ↦ match Encodable.decode (α := Option Bool) n with
      | some (some ans) => some ans | _ => none :=
    (Primrec.option_casesOn (Primrec.decode (α := Option Bool)) (Primrec.const none)
      Primrec₂.right).of_eq fun n ↦ by
      rcases Encodable.decode (α := Option Bool) n with _ | (_ | _) <;> rfl
  have hprim : Primrec fun p : List Bool × List Bool × ℕ ↦
      (c.evaln p.2.2 (Encodable.encode (p.1, p.2.1))).bind fun n ↦
        match Encodable.decode (α := Option Bool) n with
        | some (some ans) => some ans | _ => none :=
    Primrec.option_bind (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.snd.comp Primrec.id)).pair (Primrec.const c)).pair
        (Primrec.encode_iff.2 (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))))
      (hdec.comp Primrec.snd).to₂
  exact (hprim.computableIn.comp (ComputableIn.fst.pair ((hlist.comp (ComputableIn.fst.comp
    (ComputableIn.unpair.comp ComputableIn.snd))).pair
    (ComputableIn.snd.comp (ComputableIn.unpair.comp ComputableIn.snd))))).of_eq
    fun q ↦ by simp only [evalOracleStep_def]; rcases c.evaln _ _ with _ | _ <;> rfl

/-- Forward computability bridge to Mathlib's `RecursiveIn`. -/
theorem recursiveIn_evalGeneralProg (c : Nat.Partrec.Code) (x : ℕ → Bool) :
    RecursiveIn {oracleOfBits x}
      (fun arg : List Bool ↦ evalOracleProg (encodeGeneralProg c arg) x) :=
  (recursiveIn_rfindOpt (computableIn_evalOracleStep c x)).of_eq fun arg ↦
    (evalOracleProg_encodeGeneralProg c arg x).symm

private lemma rfindOpt_eq_some_comp {φ : List Bool → Bool} {ψ : List Bool → List Bool}
    {arg : List Bool} {x : ℕ → Bool} {f : ℕ → Option Bool}
    (hφ : φ = fun q ↦ evalProgBool (ψ q) x)
    (hp : evalOracleProg (ψ arg) x = Nat.rfindOpt f)
    (h : ∃ b : Bool, evalOracleProg (ψ arg) x = Part.some b) :
    Nat.rfindOpt f = Part.some (φ arg) := by
  subst hφ; dsimp only; rcases h with ⟨b, hb⟩; rw [evalProgBool_eq_some hb, ← hp, hb]

/-- When `encodeGeneralProg c` halts for all `arg` on `x`, `evalProgBool (encodeGeneralProg c ·) x`
is `ComputableIn {oracleOfBits x}`. -/
theorem computableIn_evalGeneralProg_of_dom (c : Nat.Partrec.Code) (x : ℕ → Bool)
    (hdom : ∀ arg : List Bool,
      ∃ b : Bool, evalOracleProg (encodeGeneralProg c arg) x = Part.some b) :
    ComputableIn {oracleOfBits x}
      (fun arg : List Bool ↦ evalProgBool (encodeGeneralProg c arg) x) :=
  (recursiveIn_rfindOpt (computableIn_evalOracleStep c x)).of_eq fun arg ↦
    rfindOpt_eq_some_comp (φ := fun arg : List Bool ↦ evalProgBool (encodeGeneralProg c arg) x)
      (ψ := encodeGeneralProg c) rfl (evalOracleProg_encodeGeneralProg c arg x) (hdom arg)

end CombinatorsAndCompleteness

section MDLProgram

/-- Bijective length-monotone enumeration of binary words `ℕ → List Bool`. -/
def wordOfNat : ℕ → List Bool
  | 0 => [] | n + 1 => decide (n % 2 = 1) :: wordOfNat (n / 2)

private lemma length_wordOfNat_mono {a b : ℕ} (h : a ≤ b) :
    (wordOfNat a).length ≤ (wordOfNat b).length := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    cases a with
    | zero => simp [wordOfNat]
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [wordOfNat, List.length_cons]
        have hsub : b' / 2 < b' + 1 := (Nat.div_le_self b' 2).trans_lt (Nat.lt_succ_self b')
        exact Nat.add_le_add_right (ih (b' / 2) hsub (Nat.div_le_div_right (by omega))) 1

private lemma wordOfNat_surjective (w : List Bool) : ∃ n : ℕ, wordOfNat n = w := by
  induction w with
  | nil => exact ⟨0, by simp [wordOfNat]⟩
  | cons b t ih =>
    rcases ih with ⟨k, rfl⟩
    refine ⟨2 * k + (if b then 1 else 0) + 1, ?_⟩
    cases b <;> simp [wordOfNat, Nat.mul_add_div, Nat.add_mod]

/-- Canonical shortest valid oracle program interpolating `S`, defaulting to `defaultProg`. -/
noncomputable def mdlProgram {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) : List Bool :=
  @dite _ (∃ n : ℕ, wordOfNat n ∈ ValidOracleProg ∧
      ∀ i : Fin m, evalOracleProg (wordOfNat n) (S i).1 = Part.some (S i).2)
    (Classical.propDecidable _)
    (fun h ↦ wordOfNat (@Nat.find _ (Classical.decPred _) h))
    (fun _ ↦ defaultProg)

lemma mdlProgram_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) :
    mdlProgram S = @dite _ (∃ n : ℕ, wordOfNat n ∈ ValidOracleProg ∧
        ∀ i : Fin m, evalOracleProg (wordOfNat n) (S i).1 = Part.some (S i).2)
      (Classical.propDecidable _)
      (fun h ↦ wordOfNat (@Nat.find _ (Classical.decPred _) h))
      (fun _ ↦ defaultProg) := by rfl

@[simp] lemma mdlProgram_mem_validOracleProg {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) :
    mdlProgram S ∈ ValidOracleProg := by
  by_cases h : ∃ n : ℕ, wordOfNat n ∈ ValidOracleProg ∧
      ∀ i : Fin m, evalOracleProg (wordOfNat n) (S i).1 = Part.some (S i).2
  · rw [mdlProgram_def, dite_eq_left_of_eq_true (eq_true h)]
    exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · rw [mdlProgram_def, dite_eq_right_of_eq_false (eq_false h)]
    exact defaultProg_mem_validOracleProg

/-- Whenever some valid program interpolates `S`, `mdlProgram S` interpolates `S`. -/
theorem mdlProgram_interpolates {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool}
    (hex : ∃ p ∈ ValidOracleProg, ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2) :
    ∀ i : Fin m, evalOracleProg (mdlProgram S) (S i).1 = Part.some (S i).2 := by
  rcases hex with ⟨p, hp, hinterp⟩; rcases wordOfNat_surjective p with ⟨n, rfl⟩
  have h : ∃ k : ℕ, wordOfNat k ∈ ValidOracleProg ∧
      ∀ i : Fin m, evalOracleProg (wordOfNat k) (S i).1 = Part.some (S i).2 := ⟨n, hp, hinterp⟩
  rw [mdlProgram_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (@Nat.find_spec _ (Classical.decPred _) h).2

lemma mdlProgram_evalProgBool {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool}
    (hex : ∃ p ∈ ValidOracleProg, ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2)
    (i : Fin m) : evalProgBool (mdlProgram S) (S i).1 = (S i).2 :=
  evalProgBool_eq_some (mdlProgram_interpolates hex i)

/-- Minimality of `mdlProgram S`: any valid program interpolating `S` has length at least
`(mdlProgram S).length`. -/
theorem mdlProgram_length_le {m : ℕ} {S : Fin m → (ℕ → Bool) × Bool} {p : List Bool}
    (hp : p ∈ ValidOracleProg)
    (hinterp : ∀ i : Fin m, evalOracleProg p (S i).1 = Part.some (S i).2) :
    (mdlProgram S).length ≤ p.length := by
  rcases wordOfNat_surjective p with ⟨n, rfl⟩
  have h : ∃ k : ℕ, wordOfNat k ∈ ValidOracleProg ∧
      ∀ i : Fin m, evalOracleProg (wordOfNat k) (S i).1 = Part.some (S i).2 := ⟨n, hp, hinterp⟩
  rw [mdlProgram_def, dite_eq_left_of_eq_true (eq_true h)]
  exact length_wordOfNat_mono (@Nat.find_min' _ (Classical.decPred _) h n ⟨hp, hinterp⟩)

/-- `mdlProgram` is measurable as a map from `(Fin m → (ℕ → Bool) × Bool)` to `List Bool`. -/
theorem measurable_mdlProgram {m : ℕ} : Measurable (mdlProgram (m := m)) := by
  refine measurable_to_countable' fun q ↦ ?_
  let A (n : ℕ) : Set (Fin m → (ℕ → Bool) × Bool) := {S | wordOfNat n ∈ ValidOracleProg ∧
    ∀ i : Fin m, evalOracleProg (wordOfNat n) (S i).1 = Part.some (S i).2}
  have hA : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    by_cases hv : wordOfNat n ∈ ValidOracleProg
    · have heq : A n = ⋂ i : Fin m, ⋃ b : Bool,
          ((fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).1) ⁻¹'
            {x : ℕ → Bool | evalOracleProg (wordOfNat n) x = Part.some b}) ∩
          ((fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).2) ⁻¹' {b}) := by
        ext S; simp only [A, Set.mem_ofPred_eq, hv, true_and, Set.mem_iInter, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h i ↦ ⟨(S i).2, h i, rfl⟩, fun h i ↦ by rcases h i with ⟨b, hb, rfl⟩; exact hb⟩
      rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.inter
        ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_evalOracleProg_eq_some _ b))
        ((measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton b))
    · have heq : A n = ∅ := by
        ext S; simp only [A, Set.mem_ofPred_eq, hv, false_and, Set.mem_empty_iff_false]
      rw [heq]; exact MeasurableSet.empty
  have hpre : mdlProgram ⁻¹' {q} =
      (⋃ (n : ℕ) (_ : wordOfNat n = q), A n ∩ ⋂ k : {k : ℕ // k < n}, (A k)ᶜ) ∪
        (if q = defaultProg then (⋃ n : ℕ, A n)ᶜ else ∅) := by
    ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, exists_prop]
    by_cases h : ∃ n : ℕ, wordOfNat n ∈ ValidOracleProg ∧
        ∀ i : Fin m, evalOracleProg (wordOfNat n) (S i).1 = Part.some (S i).2
    · rw [mdlProgram_def, dite_eq_left_of_eq_true (eq_true h)]
      constructor
      · intro hf; exact Or.inl ⟨_, hf, @Nat.find_spec _ (Classical.decPred _) h,
          fun k hk ↦ @Nat.find_min _ (Classical.decPred _) h k hk⟩
      · rintro (⟨n, rfl, hn, hk⟩ | hnone)
        · exact congr_arg wordOfNat (le_antisymm (@Nat.find_min' _ (Classical.decPred _) h n hn)
            (Nat.le_of_not_lt fun hlt ↦ hk _ hlt (@Nat.find_spec _ (Classical.decPred _) h)))
        · by_cases hq : q = defaultProg
          · simp only [hq, ↓reduceIte, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hnone
            rcases h with ⟨n, hn⟩; exact False.elim (hnone n hn)
          · simp [hq] at hnone
    · rw [mdlProgram_def, dite_eq_right_of_eq_false (eq_false h)]
      have hnot : ∀ n, S ∉ A n := fun n hn ↦ h ⟨n, hn⟩
      by_cases hq : q = defaultProg
      · simp [hq, hnot]
      · simp [hq, hnot, Ne.symm hq]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (hA n).inter (MeasurableSet.iInter fun k ↦ (hA k.1).compl)) ?_
  split_ifs
  · exact (MeasurableSet.iUnion hA).compl
  · exact MeasurableSet.empty

/-- Description length `(mdlProgram S).length` in bits of the MDL program for sample `S`. -/
noncomputable def mdlLength {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) : ℕ := (mdlProgram S).length

lemma mdlLength_def {m : ℕ} (S : Fin m → (ℕ → Bool) × Bool) :
    mdlLength S = (mdlProgram S).length := by rfl

/-- `mdlLength` is measurable on `(Fin m → (ℕ → Bool) × Bool)`. -/
theorem measurable_mdlLength {m : ℕ} : Measurable (mdlLength (m := m)) :=
  TauCeti.measurable_list_length.comp (measurable_mdlProgram (m := m))

end MDLProgram

end Papers.arxiv_2302_07263

end

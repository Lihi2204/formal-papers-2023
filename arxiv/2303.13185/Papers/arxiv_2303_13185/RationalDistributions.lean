module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v1), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.FiniteSetModels

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import TauCeti.Computability.Primrec.Bitwise

/-!
# Rational Probability Distributions and Dyadic Level-Set Conversion

This module formalizes the rational probability mass models and dyadic level-set conversion from
Section 2 (*Двухчастные описания и структурная функция Колмогорова*, `\label{sec:structure}`,
compiled line 346) and Section 3 of Semenov, Shen, and Vereshchagin, *Kolmogorov's Last Discovery?
(Kolmogorov and algorithmic statistics)* (`arXiv:2303.13185v1`):

- **Rational probability mass functions**: `Papers.«arxiv-2303.13185».IsRatPMF` on
  `List Bool →₀ ℚ`, canonical binary encoding `Papers.«arxiv-2303.13185».encodeRatDist`, partial
  inverse `Papers.«arxiv-2303.13185».decodeRatDist`, and plain distribution complexity
  `Papers.«arxiv-2303.13185».plainComplexityDist`.
- **Uniform distributions on finite sets**: `Papers.«arxiv-2303.13185».uniformRatDist` and
  `Papers.«arxiv-2303.13185».plainComplexityDist_uniformRatDist_le`.
- **Dyadic level-set conversion and plain complexity bound**:
  `Papers.«arxiv-2303.13185».exists_finset_of_isRatPMF` and
  `Papers.«arxiv-2303.13185».plainComplexity_le_plainComplexityDist_add_log`.

## Main declarations & source correspondence (`arXiv:2303.13185v1`, Sections 2–3)

- `Papers.«arxiv-2303.13185».IsRatPMF`, `Papers.«arxiv-2303.13185».encodeRatDist`,
  `Papers.«arxiv-2303.13185».decodeRatDist`, `Papers.«arxiv-2303.13185».plainComplexityDist`,
  `Papers.«arxiv-2303.13185».uniformRatDist`,
  `Papers.«arxiv-2303.13185».plainComplexityDist_uniformRatDist_le`,
  `Papers.«arxiv-2303.13185».logb_inv_uniformRatDist_eq`,
  `Papers.«arxiv-2303.13185».exists_finset_of_isRatPMF`,
  `Papers.«arxiv-2303.13185».plainComplexity_le_plainComplexityDist_add_log`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability
open scoped BigOperators Papers.arxiv_2303_13185

section RationalDistributions

private lemma primrec_nat_bits : Primrec Nat.bits := by
  let step (prev : List (List Bool)) : List Bool :=
    if prev.length = 0 then []
    else decide (prev.length % 2 = 1) :: prev.getD (prev.length / 2) []
  have hlen : Primrec (List.length : List (List Bool) → ℕ) := Primrec.list_length
  have hmod : Primrec (fun prev : List (List Bool) ↦ decide (prev.length % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1)).decide
  have hstep : Primrec step :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp hmod ((Primrec.list_getD ([] : List Bool)).comp Primrec.id
        (Primrec.nat_div.comp hlen (Primrec.const 2))))
  have hf : Primrec₂ (fun (_ : Unit) (n : ℕ) ↦ n.bits) := by
    refine Primrec.nat_strong_rec (fun _ n ↦ n.bits)
      ((Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂) fun _ n ↦ ?_
    rw [Option.some.injEq]; dsimp only [step]; rw [List.length_map, List.length_range]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdiv]
      dsimp only [Option.map_some, Option.getD_some]
      have hbit_eq : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
        cases hd : decide (n % 2 = 1)
        · simp only [decide_eq_false_iff_not] at hd; simp only [Nat.bit, Bool.cond_false]; omega
        · simp only [decide_eq_true_eq] at hd; simp only [Nat.bit, Bool.cond_true]; omega
      have hzero : n / 2 = 0 → decide (n % 2 = 1) = true := fun _ ↦ by
        simp only [decide_eq_true_eq]; omega
      conv_rhs => rw [← hbit_eq, Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) hzero]
  exact hf.comp (Primrec.const ()) Primrec.id

private lemma primrec_decode_bits_guard {α : Type*} [Primcodable α] (P : List Bool → α → Prop)
    [∀ u a, Decidable (P u a)] (hP : PrimrecPred (fun ua : List Bool × α ↦ P ua.1 ua.2)) :
    Primrec (fun u : List Bool ↦
      match Encodable.decode (α := α) (ofBits u) with
      | none => none
      | some a => if P u a then some a else none) := by
  have hbind : Primrec (fun u : List Bool ↦
      (Encodable.decode (α := α) (ofBits u)).bind fun a ↦ if P u a then some a else none) :=
    Primrec.option_bind (Primrec.decode.comp primrec_ofBits)
      (Primrec.ite hP (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact hbind.of_eq fun u ↦ by rcases Encodable.decode (α := α) (ofBits u) with _ | a <;> rfl

private lemma pairwise_lt_wordsOfLength (n : ℕ) : (wordsOfLength n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h),
      List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h), fun u hu v hv ↦ ?_⟩
    rw [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    exact List.Lex.rel (by decide)

private lemma encodeFinset_toFinset_of_pairwise {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeFinset L.toFinset = encodeSortedList L := by
  rw [encodeFinset_def, finsetSortedList_def]
  exact congr_arg encodeSortedList ((List.toFinset_sort (· ≤
    ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt))

private lemma plainComplexity_le_of_post_univPlain {α : Type*} [Primcodable α]
    {parse : List Bool → α × List Bool} (hparse : Primrec parse)
    {combine : α × List Bool → Option (List Bool)} (hcomb : Primrec combine) :
    ∃ c : ℕ, ∀ (p u x : List Bool),
      u ∈ univPlainMachine (parse p).2 [] → combine ((parse p).1, u) = some x →
      plainComplexity x ≤ p.length + c := by
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (univPlainMachine (parse p).2 []).bind fun u ↦ Part.ofOption (combine ((parse p).1, u))
  have hM : IsPlainMachine M := by
    have hu : Partrec (fun py : List Bool × List Bool ↦ univPlainMachine (parse py.1).2 []) :=
      Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        ((Primrec.snd.comp (hparse.comp Primrec.fst)).to_comp) (Computable.const [])
    have hc : Primrec (fun b : (List Bool × List Bool) × List Bool ↦
        combine ((parse b.1.1).1, b.2)) :=
      hcomb.comp ((Primrec.fst.comp (hparse.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
    exact isPlainMachine_iff.mpr (Partrec.bind hu hc.to_comp.ofOption.to₂)
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  exact ⟨c, fun p u x hu hcx ↦ hc p x
    (by simp only [M, Part.mem_bind_iff, Part.mem_ofOption]; exact ⟨u, hu, hcx⟩)⟩

private lemma length_bits_le_log2_add_two_succ {k n : ℕ} (hkn : k ≤ n) :
    k.bits.length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := length_bits_le_log2_add_one k
  have h2 : Nat.log2 k ≤ Nat.log2 (n + 2) := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  omega

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

/-- A finitely supported rational weight function `P : List Bool →₀ ℚ` is a rational probability
mass function if all weights are nonnegative and sum to `1`. -/
def IsRatPMF (P : List Bool →₀ ℚ) : Prop :=
  (∀ x : List Bool, 0 ≤ P x) ∧ ∑ x ∈ P.support, P x = 1
lemma isRatPMF_def (P : List Bool →₀ ℚ) :
    IsRatPMF P = ((∀ x : List Bool, 0 ≤ P x) ∧ ∑ x ∈ P.support, P x = 1) := by rfl
@[simp, grind =] lemma isRatPMF_iff {P : List Bool →₀ ℚ} :
    IsRatPMF P ↔ (∀ x : List Bool, 0 ≤ P x) ∧ ∑ x ∈ P.support, P x = 1 := Iff.rfl
lemma IsRatPMF.nonneg {P : List Bool →₀ ℚ} (hP : IsRatPMF P) (x : List Bool) : 0 ≤ P x := hP.1 x
lemma IsRatPMF.sum_support {P : List Bool →₀ ℚ} (hP : IsRatPMF P) : ∑ x ∈ P.support, P x = 1 :=
  hP.2

lemma IsRatPMF.le_one {P : List Bool →₀ ℚ} (hP : IsRatPMF P) (x : List Bool) : P x ≤ 1 := by
  by_cases hx : x ∈ P.support
  · rw [← hP.sum_support]; exact Finset.single_le_sum (fun y _ ↦ hP.nonneg y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]; exact zero_le_one

private abbrev RatEntry := Bool × ℕ × ℕ
private def ratToEntry (q : ℚ) : RatEntry := (decide (0 ≤ q.num), q.num.natAbs, q.den)
private def entryToRat (e : RatEntry) : ℚ :=
  if e.1 then (e.2.1 : ℚ) / (e.2.2 : ℚ) else -((e.2.1 : ℚ) / (e.2.2 : ℚ))

private lemma entryToRat_ratToEntry (q : ℚ) : entryToRat (ratToEntry q) = q := by
  dsimp only [ratToEntry, entryToRat]
  by_cases h : 0 ≤ q.num
  · simp only [h, decide_true, ↓reduceIte]
    have hnum : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      simpa using congr_arg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg h)
    rw [hnum, Rat.num_div_den]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hi : -((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
    have hnum : -((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      simpa using congr_arg (Int.cast : ℤ → ℚ) hi
    rw [← neg_div, hnum, Rat.num_div_den]

private def ratDistEntries (P : List Bool →₀ ℚ) : List (List Bool × RatEntry) :=
  (finsetSortedList P.support).map fun x ↦ (x, ratToEntry (P x))

private noncomputable def entriesToRatDist (L : List (List Bool × RatEntry)) : List Bool →₀ ℚ :=
  Finsupp.onFinset ((L.map Prod.fst).toFinset)
    (fun x ↦ ((L.lookup x).map entryToRat).getD 0) fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_map]
      induction L with
      | nil => simp at hx
      | cons p Ls ih =>
        rw [List.lookup_cons] at hx
        cases hxp : (x == p.1)
        · rw [hxp] at hx
          obtain ⟨q, hq, hfst⟩ := ih hx
          exact ⟨q, List.mem_cons_of_mem p hq, hfst⟩
        · exact ⟨p, List.mem_cons_self, (beq_iff_eq.mp hxp).symm⟩
private lemma entriesToRatDist_ratDistEntries (P : List Bool →₀ ℚ) :
    entriesToRatDist (ratDistEntries P) = P := by
  ext x; dsimp only [entriesToRatDist, Finsupp.onFinset_apply]; rw [ratDistEntries]
  by_cases hx : x ∈ P.support
  · rw [List.lookup_graph (fun z ↦ ratToEntry (P z)) (mem_finsetSortedList.mpr hx)]
    simp [entryToRat_ratToEntry]
  · have hnone : ((finsetSortedList P.support).map
        (fun z ↦ (z, ratToEntry (P z)))).lookup x = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      rcases List.mem_map.mp hp with ⟨z, hz, rfl⟩
      exact bne_iff_ne.mpr fun hxz ↦ hx (hxz ▸ mem_finsetSortedList.mp hz)
    rw [hnone]; simp [Finsupp.notMem_support_iff.mp hx]

/-- Canonical binary encoding of `P : List Bool →₀ ℚ` via its sorted support and reduced triples. -/
def encodeRatDist (P : List Bool →₀ ℚ) : List Bool := (Encodable.encode (ratDistEntries P)).bits
lemma encodeRatDist_def (P : List Bool →₀ ℚ) :
    encodeRatDist P =
      (Encodable.encode ((finsetSortedList P.support).map fun x ↦
        (x, (decide (0 ≤ (P x).num), (P x).num.natAbs, (P x).den)))).bits := by rfl

private def decodeRatDistEntries (u : List Bool) : Option (List (List Bool × RatEntry)) :=
  match Encodable.decode (α := List (List Bool × RatEntry)) (ofBits u) with
  | none => none
  | some L => if (Encodable.encode L).bits = u then some L else none
private lemma decodeRatDistEntries_encodeRatDist (P : List Bool →₀ ℚ) :
    decodeRatDistEntries (encodeRatDist P) = some (ratDistEntries P) := by
  simp [decodeRatDistEntries, encodeRatDist]
private lemma primrec_decodeRatDistEntries : Primrec decodeRatDistEntries :=
  (primrec_decode_bits_guard
    (fun u (L : List (List Bool × RatEntry)) ↦ (Encodable.encode L).bits = u)
    (Primrec.eq.comp (primrec_nat_bits.comp (Primrec.encode.comp
      (Primrec.snd (α := List Bool) (β := List (List Bool × RatEntry))))) Primrec.fst)).of_eq
    fun u ↦ by
      dsimp only [decodeRatDistEntries]
      rcases Encodable.decode (α := List (List Bool × RatEntry)) (ofBits u) with _ | L <;> rfl

/-- Partial inverse decoder for `Papers.«arxiv-2303.13185».encodeRatDist`. -/
noncomputable def decodeRatDist (u : List Bool) : Option (List Bool →₀ ℚ) :=
  (decodeRatDistEntries u).map entriesToRatDist

/-- Decoding `Papers.«arxiv-2303.13185».encodeRatDist P` via
`Papers.«arxiv-2303.13185».decodeRatDist` recovers `some P`. -/
@[simp, grind =] theorem decodeRatDist_encodeRatDist (P : List Bool →₀ ℚ) :
    decodeRatDist (encodeRatDist P) = some P := by
  simp [decodeRatDist, decodeRatDistEntries_encodeRatDist, entriesToRatDist_ratDistEntries]

/-- The rational-distribution encoder `Papers.«arxiv-2303.13185».encodeRatDist` is injective. -/
theorem encodeRatDist_injective : Function.Injective encodeRatDist :=
  fun _ _ h ↦ by simpa using congr_arg decodeRatDist h

/-- Plain Kolmogorov complexity $C(P) := C(\mathrm{encodeRatDist}(P))$ of `P : List Bool →₀ ℚ`. -/
noncomputable def plainComplexityDist (P : List Bool →₀ ℚ) : ℕ :=
  plainComplexity (encodeRatDist P)
lemma plainComplexityDist_def (P : List Bool →₀ ℚ) :
    plainComplexityDist P = plainComplexity (encodeRatDist P) := by rfl

/-- Uniform rational distribution $U_A$ on a finite set `A : Finset (List Bool)`. -/
noncomputable def uniformRatDist (A : Finset (List Bool)) : List Bool →₀ ℚ :=
  Finsupp.onFinset A (fun x ↦ if x ∈ A then (A.card : ℚ)⁻¹ else 0) fun _ hx ↦ by
    split_ifs at hx with h; · exact h
    exact absurd rfl hx
lemma uniformRatDist_def (A : Finset (List Bool)) :
    uniformRatDist A = Finsupp.onFinset A (fun x ↦ if x ∈ A then (A.card : ℚ)⁻¹ else 0)
      (fun _ hx ↦ by split_ifs at hx with h; · exact h
                     exact absurd rfl hx) := by rfl
@[simp, grind =] lemma uniformRatDist_apply (A : Finset (List Bool)) (x : List Bool) :
    uniformRatDist A x = if x ∈ A then (A.card : ℚ)⁻¹ else 0 := by rfl

private lemma support_uniformRatDist {A : Finset (List Bool)} (hA : A.Nonempty) :
    (uniformRatDist A).support = A := by
  have hinv : ((A.card : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne')
  ext x; simp [Finsupp.mem_support_iff, hinv]

/-- For nonempty `A`, `uniformRatDist A` is a valid rational probability mass function. -/
theorem isRatPMF_uniformRatDist {A : Finset (List Bool)} (hA : A.Nonempty) :
    IsRatPMF (uniformRatDist A) := by
  have hcard_pos : 0 < A.card := Finset.card_pos.mpr hA
  refine isRatPMF_iff.mpr ⟨fun x ↦ by rw [uniformRatDist_apply]; split_ifs <;> positivity, ?_⟩
  have hsum : ∑ x ∈ A, uniformRatDist A x = ∑ _x ∈ A, (A.card : ℚ)⁻¹ :=
    Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  rw [support_uniformRatDist hA, hsum, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')]

/-- For `x ∈ A`, $\log_2(1 / U_A(x)) = \log_2 |A|$. -/
theorem logb_inv_uniformRatDist_eq {A : Finset (List Bool)} {x : List Bool} (hx : x ∈ A) :
    Real.logb 2 (1 / (uniformRatDist A x : ℝ)) = Real.logb 2 A.card := by simp [hx]

/-- Every nonempty finite set `A` induces a uniform rational distribution `uniformRatDist A` with
`plainComplexityDist (uniformRatDist A) ≤ plainComplexitySet A + c`. -/
theorem plainComplexityDist_uniformRatDist_le :
    ∃ c : ℕ, ∀ A : Finset (List Bool), A.Nonempty →
      plainComplexityDist (uniformRatDist A) ≤ plainComplexitySet A + c := by
  have hL : Primrec (fun u : List Bool ↦ (decodeSortedList u).getD []) :=
    Primrec.option_getD.comp primrec_decodeSortedList (Primrec.const ([] : List (List Bool)))
  have hmap : Primrec (fun L : List (List Bool) ↦ L.map fun x ↦ (x, (true, (1 : ℕ), L.length))) :=
    Primrec.list_map Primrec.id (Primrec.snd.pair ((Primrec.const true).pair
      ((Primrec.const (1 : ℕ)).pair (Primrec.list_length.comp Primrec.fst)))).to₂
  obtain ⟨c, hc⟩ := plainComplexity_map_le
    (primrec_nat_bits.comp (Primrec.encode.comp (hmap.comp hL))).to_comp
  refine ⟨c, fun A hA ↦ ?_⟩
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  have hentries : ratDistEntries (uniformRatDist A) =
      (finsetSortedList A).map fun x ↦ (x, (true, 1, (finsetSortedList A).length)) := by
    simp only [ratDistEntries, support_uniformRatDist hA, length_finsetSortedList]
    refine List.map_congr_left fun x hx ↦ ?_
    simp only [uniformRatDist_apply, mem_finsetSortedList.mp hx, ↓reduceIte, ratToEntry,
      Rat.inv_natCast_num_of_pos hpos, Rat.inv_natCast_den_of_pos hpos]; rfl
  have hle := hc (encodeFinset A)
  have heq : encodeRatDist (uniformRatDist A) =
      (Encodable.encode (((decodeSortedList (encodeFinset A)).getD []).map
        fun x ↦ (x, (true, 1, ((decodeSortedList (encodeFinset A)).getD []).length)))).bits := by
    rw [encodeRatDist, hentries, encodeFinset_def,
      decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList A), Option.getD_some]
  rwa [← heq, ← plainComplexityDist_def, ← plainComplexitySet_def] at hle

private def entryGtDyadic (j : ℕ) (o : Option RatEntry) : Bool :=
  match o with
  | none => false
  | some (s, a, d) => s && decide (d < a * 2 ^ (j + 1))
private lemma entryGtDyadic_ratDistEntries_iff (P : List Bool →₀ ℚ) (j : ℕ) (z : List Bool) :
    entryGtDyadic j ((ratDistEntries P).lookup z) = true ↔
      (1 : ℚ) / (2 ^ (j + 1) : ℚ) < P z := by
  by_cases hz : z ∈ P.support
  · rw [ratDistEntries, List.lookup_graph (fun w ↦ ratToEntry (P w)) (mem_finsetSortedList.mpr hz)]
    dsimp only [entryGtDyadic, ratToEntry]
    have hden_pos : (0 : ℚ) < (P z).den := Nat.cast_pos.mpr (P z).den_pos
    have hpow_pos : (0 : ℚ) < (2 ^ (j + 1) : ℚ) := by positivity
    by_cases hnum : 0 ≤ (P z).num
    · simp only [hnum, decide_true, Bool.true_and, decide_eq_true_eq]
      have hPz_eq : P z = (((P z).num.natAbs : ℕ) : ℚ) / ((P z).den : ℚ) := by
        have hcast : (((P z).num.natAbs : ℕ) : ℚ) = ((P z).num : ℚ) := by
          simpa using congr_arg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hnum)
        rw [hcast, Rat.num_div_den]
      conv_rhs => rw [hPz_eq]; rw [div_lt_div_iff₀ hpow_pos hden_pos, one_mul]
      have hcast_rhs : (((P z).num.natAbs * 2 ^ (j + 1) : ℕ) : ℚ) =
          (((P z).num.natAbs : ℕ) : ℚ) * (2 ^ (j + 1) : ℚ) := by push_cast; ring
      rw [← hcast_rhs]; exact_mod_cast Iff.rfl
    · simp only [hnum, decide_false, Bool.false_and, Bool.false_eq_true, false_iff, not_lt]
      have hPz_nonpos : P z ≤ 0 := by
        rw [← Rat.num_div_den (P z)]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hnum) hden_pos.le
      exact hPz_nonpos.trans (by positivity)
  · have hnone : (ratDistEntries P).lookup z = none := by
      rw [ratDistEntries, List.lookup_eq_none_iff]; intro p hp
      rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
      exact bne_iff_ne.mpr fun hzw ↦ hz (hzw ▸ mem_finsetSortedList.mp hw)
    rw [hnone, Finsupp.notMem_support_iff.mp hz]
    simp only [entryGtDyadic, Bool.false_eq_true, false_iff, not_lt]; positivity
private lemma lookup_decEq_eq_lookup (z : List Bool) (L : List (List Bool × RatEntry)) :
    @List.lookup (List Bool) RatEntry instBEqOfDecidableEq z L = L.lookup z := by
  induction L with
  | nil => rfl
  | cons p Ls ih =>
    rcases p with ⟨w, e⟩; dsimp only [List.lookup]
    have hbeq : (@BEq.beq (List Bool) instBEqOfDecidableEq z w) = (z == w) := by
      by_cases h : z = w
      · subst h; change decide (z = z) = (z == z); simp
      · change decide (z = w) = (z == w); simp [h, beq_false_of_ne h]
    rw [hbeq, ih]
private lemma plainComplexitySet_dyadicLevel_le :
    ∃ c : ℕ, ∀ (P : List Bool →₀ ℚ) (n j : ℕ), j ≤ n →
      plainComplexitySet
        ((stringsOfLength n).filter fun z ↦ (1 : ℚ) / (2 ^ (j + 1) : ℚ) < P z) ≤
        plainComplexityDist P + 4 * Nat.log2 (n + 2) + c := by
  have hentryGt : Primrec₂ entryGtDyadic := by
    have his : PrimrecPred (fun p : ℕ × Option RatEntry ↦ p.2.isSome = true) :=
      Primrec.eq.comp (Primrec.option_isSome.comp Primrec.snd) (Primrec.const true)
    have hval := Primrec.option_getD.comp (Primrec.snd (α := ℕ) (β := Option RatEntry))
      (Primrec.const (false, 0, 0))
    have hpow := Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.fst (α := ℕ) (β := Option RatEntry)))
    have hlt := (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp hval))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hval)) hpow)).decide
    exact (Primrec.ite his (Primrec.and.comp (Primrec.fst.comp hval) hlt)
      (Primrec.const false)).to₂.of_eq fun j o ↦ by
      rcases o with _ | ⟨s, a, d⟩ <;> simp [entryGtDyadic]
  let parse (p : List Bool) : (ℕ × ℕ) × List Bool :=
    let nr := (unpairStrings p).getD ([], [])
    let jq := (unpairStrings nr.2).getD ([], [])
    ((ofBits nr.1, ofBits jq.1), jq.2)
  have hnr : Primrec (fun p : List Bool ↦ (unpairStrings p).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hjq := hnr.comp (Primrec.snd.comp hnr)
  have hparse : Primrec parse :=
    ((primrec_ofBits.comp (Primrec.fst.comp hnr)).pair
      (primrec_ofBits.comp (Primrec.fst.comp hjq))).pair (Primrec.snd.comp hjq)
  have hlookup : Primrec₂ (List.lookup : List Bool → List (List Bool × RatEntry) →
      Option RatEntry) := Primrec.listLookup.of_eq lookup_decEq_eq_lookup
  have hrel : PrimrecRel (fun (z : List Bool) (a : (ℕ × ℕ) × List (List Bool × RatEntry)) ↦
      entryGtDyadic a.1.2 (a.2.lookup z) = true) :=
    Primrec.eq.comp (hentryGt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (hlookup.comp Primrec.fst (Primrec.snd.comp Primrec.snd))) (Primrec.const true)
  have hbuild : Primrec (fun a : (ℕ × ℕ) × List (List Bool × RatEntry) ↦
      encodeSortedList ((wordsOfLength a.1.1).filter
        (fun z ↦ entryGtDyadic a.1.2 (a.2.lookup z)))) :=
    primrec_encodeSortedList.comp
      ((hrel.listFilter.comp (primrec_wordsOfLength.comp (Primrec.fst.comp Primrec.fst))
        Primrec.id).of_eq fun _ ↦ rfl)
  have hcomb : Primrec (fun nu : (ℕ × ℕ) × List Bool ↦
      (decodeRatDistEntries nu.2).map fun L ↦
        encodeSortedList ((wordsOfLength nu.1.1).filter
          (fun z ↦ entryGtDyadic nu.1.2 (L.lookup z)))) :=
    Primrec.option_map (primrec_decodeRatDistEntries.comp Primrec.snd)
      (hbuild.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_post_univPlain hparse hcomb
  refine ⟨cM + 6, fun P n j hjn ↦ ?_⟩
  set A := (stringsOfLength n).filter fun z ↦ (1 : ℚ) / (2 ^ (j + 1) : ℚ) < P z
  set q := minPlainProg (encodeRatDist P) []
  set p := pairStrings n.bits (pairStrings j.bits q)
  have hp_parse : parse p = ((n, j), q) := by simp [parse, p]
  have htoFin : ((wordsOfLength n).filter
      (fun z ↦ entryGtDyadic j ((ratDistEntries P).lookup z))).toFinset = A := by
    ext z; simp [A, entryGtDyadic_ratDistEntries_iff]
  have henc : encodeSortedList ((wordsOfLength n).filter
      (fun z ↦ entryGtDyadic j ((ratDistEntries P).lookup z))) = encodeFinset A := by
    rw [← htoFin, encodeFinset_toFinset_of_pairwise
      ((pairwise_lt_wordsOfLength n).sublist List.filter_sublist)]
  have hle := hcM p (encodeRatDist P) (encodeFinset A)
    (by rw [hp_parse]; exact mem_univPlainMachine_minPlainProg (encodeRatDist P) [])
    (by rw [hp_parse, decodeRatDistEntries_encodeRatDist, Option.map_some, henc])
  rw [← plainComplexitySet_def] at hle
  have hp_len : p.length = 2 * n.bits.length + 2 * j.bits.length + plainComplexityDist P + 2 := by
    simp only [p, length_pairStrings, q, length_minPlainProg, plainComplexityCond_nil,
      plainComplexityDist_def]; omega
  have := length_bits_le_log2_add_two_succ (le_refl n)
  have := length_bits_le_log2_add_two_succ hjn; omega

/-- Dyadic level-set conversion from rational probability distributions to finite-set models: there
exist uniform constants `c₁ c₀ : ℕ` such that for every `n : ℕ`, every valid rational distribution
`P` (`IsRatPMF P`), and every `x ∈ stringsOfLength n` with `0 < P x`, some finite set
`A ⊆ stringsOfLength n` containing `x` satisfies
$C(A) \le C(P) + c_1 \log_2(n + 2) + c_0$ and $\log_2 |A| \le \log_2(1 / P(x)) + 1$. -/
theorem exists_finset_of_isRatPMF :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (P : List Bool →₀ ℚ), IsRatPMF P →
      ∀ x ∈ stringsOfLength n, 0 < P x →
        ∃ A : Finset (List Bool),
          x ∈ A ∧ A ⊆ stringsOfLength n ∧
          (plainComplexitySet A : ℝ) ≤
            (plainComplexityDist P : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) ∧
          Real.logb 2 A.card ≤ Real.logb 2 (1 / (P x : ℝ)) + 1 := by
  obtain ⟨c_lvl, hc_lvl⟩ := plainComplexitySet_stringsOfLength_le
  obtain ⟨c_dya, hc_dya⟩ := plainComplexitySet_dyadicLevel_le
  refine ⟨4, max c_lvl c_dya, fun n P hP x hx hxP ↦ ?_⟩
  have hxP_real : 0 < (P x : ℝ) := by exact_mod_cast hxP
  have hxP_le_one : (P x : ℝ) ≤ 1 := by exact_mod_cast hP.le_one x
  have hinv_pos : 0 < 1 / (P x : ℝ) := one_div_pos.mpr hxP_real
  have hcomp_real : ∀ {B : Finset (List Bool)},
      plainComplexitySet B ≤ plainComplexityDist P + 4 * Nat.log2 (n + 2) + max c_lvl c_dya →
      (plainComplexitySet B : ℝ) ≤ (plainComplexityDist P : ℝ) +
        ((4 : ℕ) : ℝ) * Real.logb 2 (n + 2) + ((max c_lvl c_dya : ℕ) : ℝ) := fun {B} hnat ↦ by
    have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
    have hcast : ((plainComplexitySet B : ℕ) : ℝ) ≤
        ((plainComplexityDist P + 4 * Nat.log2 (n + 2) + max c_lvl c_dya : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hreal : (plainComplexitySet B : ℝ) ≤ (plainComplexityDist P : ℝ) +
        4 * (Nat.log2 (n + 2) : ℝ) + ((max c_lvl c_dya : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hc4 : ((4 : ℕ) : ℝ) * Real.logb 2 (n + 2) = 4 * Real.logb 2 ((n : ℝ) + 2) := by
      push_cast; ring
    rw [hc4]; linarith
  by_cases hsmall : (P x : ℝ) ≤ 1 / (2 : ℝ) ^ n
  · refine ⟨stringsOfLength n, hx, Finset.Subset.rfl, hcomp_real ?_, ?_⟩
    · have h1 := hc_lvl n
      have hlog_mono : Nat.log2 n ≤ Nat.log2 (n + 2) := by
        simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
      have := le_max_left c_lvl c_dya; omega
    · have hpow_le : (2 : ℝ) ^ n ≤ 1 / (P x : ℝ) :=
        (le_div_iff₀ hxP_real).mpr (mul_comm (P x : ℝ) ((2 : ℝ) ^ n) ▸
          (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hsmall)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      rw [card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]; linarith
  · push Not at hsmall
    set r := Real.logb 2 (1 / (P x : ℝ))
    have hr_nonneg : 0 ≤ r := Real.logb_nonneg one_lt_two (one_le_one_div hxP_real hxP_le_one)
    have hr_lt_n : r < (n : ℝ) := by
      have hinv_lt : 1 / (P x : ℝ) < (2 : ℝ) ^ n :=
        (div_lt_iff₀ hxP_real).mpr (mul_comm ((2 : ℝ) ^ n) (P x : ℝ) ▸
          (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hsmall)
      have hlog := Real.logb_lt_logb one_lt_two hinv_pos hinv_lt
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    set j := Nat.floor r
    have hj_le_r : (j : ℝ) ≤ r := Nat.floor_le hr_nonneg
    have hr_lt_j1 : r < (j : ℝ) + 1 := Nat.lt_floor_add_one r
    have hjn : j ≤ n := (Nat.cast_lt.mp (hj_le_r.trans_lt hr_lt_n)).le
    set A := (stringsOfLength n).filter fun z ↦ (1 : ℚ) / (2 ^ (j + 1) : ℚ) < P z
    have hxA : x ∈ A := by
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hrpow : 1 / (P x : ℝ) < (2 : ℝ) ^ (j + 1) := by
        have h1 := (Real.logb_lt_iff_lt_rpow one_lt_two hinv_pos).mp hr_lt_j1
        have hexp : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rwa [hexp, Real.rpow_natCast] at h1
      have hreal_gt : (1 : ℝ) / (2 : ℝ) ^ (j + 1) < (P x : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (mul_comm (P x : ℝ) ((2 : ℝ) ^ (j + 1)) ▸
          (div_lt_iff₀ hxP_real).mp hrpow)
      have hcast_eq : (((1 : ℚ) / (2 ^ (j + 1) : ℚ) : ℚ) : ℝ) = (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
        push_cast; rfl
      rw [← hcast_eq] at hreal_gt; exact_mod_cast hreal_gt
    refine ⟨A, hxA, Finset.filter_subset _ _, hcomp_real
      ((hc_dya P n j hjn).trans (Nat.add_le_add_left (le_max_right c_lvl c_dya) _)), ?_⟩
    have hA_sub_supp : A ⊆ P.support := fun z hz ↦
      Finsupp.mem_support_iff.mpr
        ((by positivity : (0 : ℚ) < 1 / 2 ^ (j + 1)).trans (Finset.mem_filter.mp hz).2).ne'
    have hsum_le : ∑ z ∈ A, P z ≤ 1 :=
      hP.sum_support ▸ Finset.sum_le_sum_of_subset_of_nonneg hA_sub_supp fun z _ _ ↦ hP.nonneg z
    have hsum_gt : (A.card : ℚ) * ((1 : ℚ) / (2 ^ (j + 1) : ℚ)) < ∑ z ∈ A, P z := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty ⟨x, hxA⟩ fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hcard_lt : (A.card : ℚ) < (2 : ℚ) ^ (j + 1) := by
      have h1 : (A.card : ℚ) / (2 : ℚ) ^ (j + 1) < 1 := by
        calc (A.card : ℚ) / (2 : ℚ) ^ (j + 1)
            = (A.card : ℚ) * ((1 : ℚ) / (2 ^ (j + 1) : ℚ)) := by ring
          _ < 1 := hsum_gt.trans_le hsum_le
      exact (div_lt_one (by positivity)).mp h1
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxA⟩)
    have hcard_le_real : (A.card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      have hlt_nat : A.card < 2 ^ (j + 1) := by exact_mod_cast hcard_lt
      exact_mod_cast hlt_nat.le
    have hlog := Real.logb_le_logb_of_le one_lt_two hcard_pos hcard_le_real
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
      Nat.cast_one] at hlog
    linarith

/-- Plain Kolmogorov complexity upper bound from a rational probability distribution: there exist
uniform constants `c₁ c₀ : ℕ` such that for every `n : ℕ`, every valid rational distribution `P`
(`IsRatPMF P`), and every `x ∈ stringsOfLength n` with `0 < P x`,
$C(x) \le C(P) + \log_2(1 / P(x)) + c_1 \log_2(n + 2) + c_0$. -/
theorem plainComplexity_le_plainComplexityDist_add_log :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (P : List Bool →₀ ℚ), IsRatPMF P →
      ∀ x ∈ stringsOfLength n, 0 < P x →
        (plainComplexity x : ℝ) ≤
          (plainComplexityDist P : ℝ) + Real.logb 2 (1 / (P x : ℝ)) +
            (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨d₁, d₀, hfin⟩ := exists_finset_of_isRatPMF
  obtain ⟨e₁, e₀, hopt⟩ := exists_neg_le_optDeficiency
  refine ⟨d₁ + e₁, d₀ + e₀ + 1, fun n P hP x hx hxP ↦ ?_⟩
  obtain ⟨A, hxA, hAsub, hCA, hcardA⟩ := hfin n P hP x hx hxP
  have hdef := hopt n A x hxA hAsub
  rw [optDeficiency_def] at hdef
  push_cast
  linarith

end RationalDistributions

end Papers.arxiv_2303_13185

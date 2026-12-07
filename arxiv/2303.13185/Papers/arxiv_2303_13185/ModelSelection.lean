module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v2), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.StructureFunction

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import Papers.arxiv_2303_13185.ResourceBounded
import TauCeti.Computability.Primrec.Bitwise

/-!
# Vereshchagin–Vitányi Model Selection and Equivalence of Structure Function and Stochasticity

Formalization of the Vereshchagin–Vitányi (2004) positive solution to the Gács–Tromp–Vitányi
model-selection problem and the logarithmic-precision equivalence between Kolmogorov's
structure-function curve and Kolmogorov's $(\alpha, \beta)$-stochasticity curve from the end of
Section 3 (lines 575–576) and Section 4 (*Равносильность трёх подходов*, lines 577–615) of
Alexey Semenov, Alexander Shen, and Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov
and algorithmic statistics)* (`arXiv:2303.13185v2`), under standard Lean axioms:

- **Level-restricted and general model selection**
  (`Papers.«arxiv-2303.13185».vereshchagin_vitanyi_level_model_selection`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_of_le`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_nat`):
  stage-enumerating the finite family $\mathcal{F}(n, a, b)$ of models $T \subseteq \{0, 1\}^n$
  with $|T| \le 2^b$ and $C(T) \le a$, bounding $C(S_0 \mid x)$ via multiplicity
  $m(x) \in [2^u, 2^{u+1})$, applying Kolmogorov–Levin decomposition, and slicing the
  stage-enumerated heavy set into blocks of width $2^{b \mathbin{\dot{-}} u}$ (full blocks and
  an incomplete trailing block) yields $S' \subseteq \{0, 1\}^n$ with $x \in S'$,
  $C(S') \le C(S) + O(\log_2(n + 2))$, and $\delta(x \mid S') \le d(x \mid S) + O(\log_2(n + 2))$.
- **Converse bound and monotone-hull epigraph correspondence**
  (`Papers.«arxiv-2303.13185».vereshchagin_vitanyi_converse`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_epigraph_equiv`): every model $S \ni x$
  satisfies $d(x \mid S) \le \delta(x \mid S) + O(\log_2(n + 2))$ and refines to
  $S' \subseteq \{0, 1\}^n$, yielding the two-way monotone-hull ($k_0 \le k + O(\log_2(n + 2))$)
  correspondence between Kolmogorov's structure function and stochasticity (while full mutual
  $\ell_\infty$ neighborhood equivalence holds for `optCurve`, proved in `Equivalence.lean`).

## Main declarations

- `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_level_model_selection`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection`: model selection on
  $\{0, 1\}^n$ and on arbitrary finite sets $S \subseteq \{0, 1\}^*$.
- `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_of_le`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_nat`: $(k, \Delta)$ and
  $(k, \ell)$ parameter corollaries.
- `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_converse`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_epigraph_equiv`:
  converse optimality-to-randomness bound and monotone-hull ($k_0 \le k + O(\log_2(n + 2))$)
  epigraph correspondence between structure function and stochasticity.

## Source correspondence

Corresponds to `kolmogorov-algorithmic-statistics.tex`
(Section 3, lines 575–576, and Section 4, `\section{Равносильность трёх подходов}`,
lines 577–615; no `\label` macros appear in lines 575–615):
- Lines 575–576: `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_level_model_selection`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_of_le`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection_nat`.
- Lines 591–615: `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_converse`,
  `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_epigraph_equiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability Encodable Denumerable Computable
open scoped BigOperators

section TuplePackingAndLogBounds

private lemma log2_le_of_le_linear {k n A B : ℕ} (h : k ≤ A * n + B) :
    Nat.log2 k ≤ Nat.log2 (n + 2) + A + B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h₁ : n + 3 ≤ 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
    have h₂ : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    have h₃ : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
    have hlt : k < (n + 3) * (A + 1) * (B + 1) := calc
      k ≤ A * n + B := h
      _ < A * n + B + 1 + A * n * B := by omega
      _ = (A * n + 1) * (B + 1) := by ring
      _ ≤ (A * n + n + 3 * A + 3) * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
      _ = (n + 3) * (A + 1) * (B + 1) := by ring
    have hpow : (n + 3) * (A + 1) * (B + 1) ≤ 2 ^ (Nat.log2 (n + 2) + A + B + 1) := by
      have hexp : Nat.log2 (n + 2) + A + B + 1 = (Nat.log2 (n + 2) + 1) + A + B := by omega
      rw [hexp, Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    exact Nat.le_of_lt_succ ((Nat.log2_lt hk).mpr (hlt.trans_le hpow))

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma logb_add_two_nonneg (n : ℕ) : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
    have hnat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hcast : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

private lemma cast_le_add_logb {x y c₁ c₀ n : ℕ}
    (h : x ≤ y + c₁ * Nat.log2 (n + 2) + c₀) :
    (x : ℝ) ≤ (y : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  have hcast : (x : ℝ) ≤ (y : ℝ) + (c₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (c₀ : ℝ) := by
    exact_mod_cast h
  have hlog : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg c₁)
  linarith

private def unpairD (u : List Bool) : List Bool × List Bool := (unpairStrings u).getD ([], [])
@[simp] private lemma unpairD_pairStrings (x y : List Bool) : unpairD (pairStrings x y) = (x, y) :=
  by simp [unpairD]
private lemma primrec_unpairD : Primrec unpairD :=
  Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
private def packNat (k : ℕ) (r : List Bool) : List Bool := pairStrings k.bits r
private def unpackNat (u : List Bool) : ℕ × List Bool := (ofBits (unpairD u).1, (unpairD u).2)
@[simp] private lemma unpackNat_packNat (k : ℕ) (r : List Bool) :
    unpackNat (packNat k r) = (k, r) := by simp [packNat, unpackNat]
private lemma primrec_unpackNat : Primrec unpackNat :=
  (primrec_ofBits.comp (Primrec.fst.comp primrec_unpairD)).pair (Primrec.snd.comp primrec_unpairD)
private lemma length_packNat_le {k n A B : ℕ} (hk : k ≤ A * n + B) (r : List Bool) :
    (packNat k r).length ≤ r.length + 2 * Nat.log2 (n + 2) + (2 * A + 2 * B + 3) := by
  have hbits := length_bits_le_log2_add_one k
  have hlog := log2_le_of_le_linear hk
  simp only [packNat, length_pairStrings]; omega
private def pack4 (k₁ k₂ k₃ k₄ : ℕ) (r : List Bool) : List Bool :=
  packNat k₁ (packNat k₂ (packNat k₃ (packNat k₄ r)))
private def unpack4 (u : List Bool) : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool :=
  let a₁ := unpackNat u; let a₂ := unpackNat a₁.2
  let a₃ := unpackNat a₂.2; let a₄ := unpackNat a₃.2
  (((a₁.1, a₂.1), (a₃.1, a₄.1)), a₄.2)
@[simp] private lemma unpack4_pack4 (k₁ k₂ k₃ k₄ : ℕ) (r : List Bool) :
    unpack4 (pack4 k₁ k₂ k₃ k₄ r) = (((k₁, k₂), (k₃, k₄)), r) := by simp [pack4, unpack4]
private lemma primrec_unpack4 : Primrec unpack4 := by
  have h₁ := primrec_unpackNat
  have h₂ := primrec_unpackNat.comp (Primrec.snd.comp h₁)
  have h₃ := primrec_unpackNat.comp (Primrec.snd.comp h₂)
  have h₄ := primrec_unpackNat.comp (Primrec.snd.comp h₃)
  exact (((Primrec.fst.comp h₁).pair (Primrec.fst.comp h₂)).pair
    ((Primrec.fst.comp h₃).pair (Primrec.fst.comp h₄))).pair (Primrec.snd.comp h₄)
private lemma length_pack4_le {n C k₁ k₂ k₃ k₄ : ℕ}
    (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n + C) (h₃ : k₃ ≤ n) (h₄ : k₄ ≤ n + C) (r : List Bool) :
    (pack4 k₁ k₂ k₃ k₄ r).length ≤ r.length + 8 * Nat.log2 (n + 2) + (4 * C + 20) := by
  have l₄ := length_packNat_le (A := 1) (B := C) (by omega : k₄ ≤ 1 * n + C) r
  have l₃ := length_packNat_le (A := 1) (B := 0) (by omega : k₃ ≤ 1 * n + 0) (packNat k₄ r)
  have l₂ := length_packNat_le (A := 1) (B := C) (by omega : k₂ ≤ 1 * n + C)
    (packNat k₃ (packNat k₄ r))
  have l₁ := length_packNat_le (A := 1) (B := 0) (by omega : k₁ ≤ 1 * n + 0)
    (packNat k₂ (packNat k₃ (packNat k₄ r)))
  dsimp only [pack4]; omega
end TuplePackingAndLogBounds

section LevelIntersection

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (f a).filter (p a)) := by
  refine (Primrec.listFilterMap hf
    (Primrec.cond (hp.comp Primrec.fst Primrec.snd) (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)).to₂).of_eq fun a ↦ ?_
  dsimp only
  induction f a with
  | nil => rfl
  | cons b L ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hpb : p a b
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [Bool.cond_true, ↓reduceIte, List.cons.injEq, true_and]; exact ih

private def memWordList (z : List Bool) (L : List (List Bool)) : Bool := decide (z ∈ L)
@[simp] private lemma memWordList_eq_true_iff {z : List Bool} {L : List (List Bool)} :
    memWordList z L = true ↔ z ∈ L := decide_eq_true_iff
@[simp] private lemma memWordList_eq_false_iff {z : List Bool} {L : List (List Bool)} :
    memWordList z L = false ↔ z ∉ L := decide_eq_false_iff_not
private lemma primrec_memWordList : Primrec₂ memWordList := by
  have h : Primrec (fun p : List Bool × List (List Bool) ↦ memWordList p.1 p.2) :=
    ((Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)).decide).of_eq fun p ↦ by
        rw [Bool.eq_iff_iff]
        simp only [memWordList_eq_true_iff, decide_eq_true_eq, List.idxOf_lt_length_iff]
  exact h.to₂.of_eq fun _ _ ↦ rfl
private lemma pairwise_lt_wordsOfLength (n : ℕ) : (wordsOfLength n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h),
      List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h), fun u hu v hv ↦ ?_⟩
    rw [List.mem_map] at hu hv; rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    exact List.Lex.rel (by decide)
private lemma encodeSortedList_eq_encodeFinset {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeSortedList L = encodeFinset L.toFinset := by
  rw [← decodeFinset_eq_some_iff, decodeFinset_def, decodeSortedList_encodeSortedList hL,
    Option.map_some]
private lemma finsetSortedList_toFinset_of_pairwise {L : List (List Bool)}
    (hL : L.Pairwise (· < ·)) : finsetSortedList L.toFinset = L := by
  apply encodeSortedList_injective
  rw [← encodeFinset_def, encodeSortedList_eq_encodeFinset hL]
private def encodeWordSetOfLen (n : ℕ) (B : List (List Bool)) : List Bool :=
  encodeSortedList ((wordsOfLength n).filter fun z ↦ memWordList z B)
private lemma primrec_encodeWordSetOfLen : Primrec₂ encodeWordSetOfLen :=
  (primrec_encodeSortedList.comp
    (primrec_list_filter (primrec_wordsOfLength.comp Primrec.fst)
      (primrec_memWordList.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)).to₂.of_eq
    fun _ _ ↦ rfl

private lemma encodeWordSetOfLen_eq_encodeFinset {n : ℕ} {B : List (List Bool)}
    (hB : ∀ z ∈ B, z.length = n) :
    encodeWordSetOfLen n B = encodeFinset B.toFinset := by
  have hpair : ((wordsOfLength n).filter fun z ↦ memWordList z B).Pairwise (· < ·) :=
    (pairwise_lt_wordsOfLength n).sublist List.filter_sublist
  have htoFin : ((wordsOfLength n).filter fun z ↦ memWordList z B).toFinset = B.toFinset := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, mem_wordsOfLength, memWordList_eq_true_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB z h, h⟩⟩
  rw [encodeWordSetOfLen, encodeSortedList_eq_encodeFinset hpair, htoFin]

private def interLevelEncode (n : ℕ) (u : List Bool) : List Bool :=
  encodeSortedList (((decodeSortedList u).getD []).filter fun z ↦ decide (z.length = n))

private lemma primrec_interLevelEncode : Primrec₂ interLevelEncode := by
  have hdec : Primrec (fun nu : ℕ × List Bool ↦ (decodeSortedList nu.2).getD []) :=
    Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.const ([] : List (List Bool)))
  have hp : Primrec₂ (fun (nu : ℕ × List Bool) (z : List Bool) ↦ decide (z.length = nu.1)) :=
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide).to₂
  exact (primrec_encodeSortedList.comp (primrec_list_filter hdec hp)).to₂.of_eq fun _ _ ↦ rfl

private lemma interLevelEncode_encodeFinset (n : ℕ) (S : Finset (List Bool)) :
    interLevelEncode n (encodeFinset S) = encodeFinset (S ∩ stringsOfLength n) := by
  have hdec : (decodeSortedList (encodeFinset S)).getD [] = finsetSortedList S := by
    rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S),
      Option.getD_some]
  have hpair : ((finsetSortedList S).filter fun z ↦ decide (z.length = n)).Pairwise (· < ·) :=
    (pairwise_lt_finsetSortedList S).sublist List.filter_sublist
  have htoFin : ((finsetSortedList S).filter fun z ↦ decide (z.length = n)).toFinset =
      S ∩ stringsOfLength n := by ext z; simp
  rw [interLevelEncode, hdec, encodeSortedList_eq_encodeFinset hpair, htoFin]

private lemma plainComplexitySet_inter_stringsOfLength_le :
    ∃ c : ℕ, ∀ (n : ℕ) (S : Finset (List Bool)),
      plainComplexitySet (S ∩ stringsOfLength n) ≤
        plainComplexitySet S + 2 * Nat.log2 (n + 2) + c := by
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (univPlainMachine (unpackNat p).2 []).map fun u ↦ interLevelEncode (unpackNat p).1 u
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hev : Partrec (fun py : List Bool × List Bool ↦ univPlainMachine (unpackNat py.1).2 []) :=
    Partrec₂.comp hU ((Primrec.snd.comp (primrec_unpackNat.comp Primrec.fst)).to_comp)
      (Computable.const [])
  have hmap : Primrec (fun b : (List Bool × List Bool) × List Bool ↦
      interLevelEncode (unpackNat b.1.1).1 b.2) :=
    primrec_interLevelEncode.comp
      (Primrec.fst.comp (primrec_unpackNat.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine (M := M)
    (isPlainMachine_iff.mpr (Partrec.map hev hmap.to_comp.to₂))
  refine ⟨cM + 5, fun n S ↦ ?_⟩
  let q := minPlainProg (encodeFinset S) []
  have hmem : encodeFinset (S ∩ stringsOfLength n) ∈ M (packNat n q) [] := by
    simp only [M, unpackNat_packNat, Part.mem_map_iff]
    exact ⟨encodeFinset S, mem_univPlainMachine_minPlainProg (encodeFinset S) [],
      interLevelEncode_encodeFinset n S⟩
  have hle := hcM (packNat n q) (encodeFinset (S ∩ stringsOfLength n)) hmem
  rw [← plainComplexitySet_def] at hle
  have hplen := length_packNat_le (A := 1) (B := 0) (by omega : n ≤ 1 * n + 0) q
  have hqlen : q.length = plainComplexitySet S := by
    rw [length_minPlainProg, plainComplexityCond_nil, ← plainComplexitySet_def]
  omega

private lemma plainComplexityCond_le_inter_stringsOfLength :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool) (S : Finset (List Bool)),
      plainComplexityCond x (encodeFinset S) ≤
        plainComplexityCond x (encodeFinset (S ∩ stringsOfLength n)) +
          2 * Nat.log2 (n + 2) + c := by
  let M : List Bool → List Bool →. List Bool := fun p u ↦
    univPlainMachine (unpackNat p).2 (interLevelEncode (unpackNat p).1 u)
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hev : Partrec (fun pu : List Bool × List Bool ↦
      univPlainMachine (unpackNat pu.1).2 (interLevelEncode (unpackNat pu.1).1 pu.2)) :=
    Partrec₂.comp hU ((Primrec.snd.comp (primrec_unpackNat.comp Primrec.fst)).to_comp)
      (primrec_interLevelEncode.comp
        (Primrec.fst.comp (primrec_unpackNat.comp Primrec.fst)) Primrec.snd).to_comp
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine (M := M) (isPlainMachine_iff.mpr hev)
  refine ⟨cM + 5, fun n x S ↦ ?_⟩
  let q := minPlainProg x (encodeFinset (S ∩ stringsOfLength n))
  have hmem : x ∈ M (packNat n q) (encodeFinset S) := by
    simp only [M, unpackNat_packNat, interLevelEncode_encodeFinset]
    exact mem_univPlainMachine_minPlainProg x (encodeFinset (S ∩ stringsOfLength n))
  have hle := hcM (packNat n q) x (encodeFinset S) hmem
  have hplen := length_packNat_le (A := 1) (B := 0) (by omega : n ≤ 1 * n + 0) q
  have hqlen : q.length = plainComplexityCond x (encodeFinset (S ∩ stringsOfLength n)) :=
    length_minPlainProg x _
  omega

private lemma randDeficiency_inter_stringsOfLength_le :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        randDeficiency x (S ∩ stringsOfLength n) ≤
          randDeficiency x S + 2 * Real.logb 2 (n + 2) + (c : ℝ) := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_inter_stringsOfLength
  refine ⟨c, fun n x hxlen S hxS ↦ ?_⟩
  set S₀ := S ∩ stringsOfLength n
  have hxS₀ : x ∈ S₀ := Finset.mem_inter.mpr ⟨hxS, mem_stringsOfLength.mpr hxlen⟩
  have hpos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS₀⟩)
  have hcard : (S₀.card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hlog_card := Real.logb_le_logb_of_le one_lt_two hpos hcard
  have hcond := cast_le_add_logb (hc n x S)
  rw [randDeficiency_def, randDeficiency_def]
  push_cast at hcond; linarith

end LevelIntersection

section FiniteModelFamilyAndMultiplicity

private noncomputable def modelFamily (n a b : ℕ) : Finset (Finset (List Bool)) := by
  classical
  exact (stringsOfLength n).powerset.filter fun T ↦ T.card ≤ 2 ^ b ∧ plainComplexitySet T ≤ a

private lemma mem_modelFamily {n a b : ℕ} {T : Finset (List Bool)} :
    T ∈ modelFamily n a b ↔
      T ⊆ stringsOfLength n ∧ T.card ≤ 2 ^ b ∧ plainComplexitySet T ≤ a := by
  classical
  change T ∈ (stringsOfLength n).powerset.filter
    (fun T ↦ T.card ≤ 2 ^ b ∧ plainComplexitySet T ≤ a) ↔ _
  simp only [Finset.mem_filter, Finset.mem_powerset]

private lemma card_modelFamily_lt (n a b : ℕ) : (modelFamily n a b).card < 2 ^ (a + 1) := by
  have : Finite {S : Finset (List Bool) | plainComplexitySet S ≤ a} :=
    (finite_plainComplexitySet_le a).to_subtype
  let f : {T : Finset (List Bool) // T ∈ modelFamily n a b} →
      {S : Finset (List Bool) | plainComplexitySet S ≤ a} :=
    fun T ↦ ⟨T.1, (mem_modelFamily.mp T.2).2.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨T₁, _⟩ ⟨T₂, _⟩ h; injection h with h'; exact Subtype.ext h'
  have hle : Nat.card {T : Finset (List Bool) // T ∈ modelFamily n a b} ≤ 2 ^ (a + 1) - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexitySet_le a)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hpos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  omega

private noncomputable def elemMult (n a b : ℕ) (z : List Bool) : ℕ :=
  ((modelFamily n a b).filter fun T ↦ z ∈ T).card

private noncomputable def heavyWords (n a b u : ℕ) : Finset (List Bool) :=
  (stringsOfLength n).filter fun z ↦ 2 ^ u ≤ elemMult n a b z

private lemma mem_heavyWords {n a b u : ℕ} {z : List Bool} :
    z ∈ heavyWords n a b u ↔ z.length = n ∧ 2 ^ u ≤ elemMult n a b z := by simp [heavyWords]

private lemma length_eq_of_two_pow_le_elemMult {n a b u : ℕ} {z : List Bool}
    (h : 2 ^ u ≤ elemMult n a b z) : z.length = n := by
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos u) h)
  rw [Finset.mem_filter] at hT
  exact mem_stringsOfLength.mp ((mem_modelFamily.mp hT.1).1 hT.2)

private lemma sum_elemMult_lt (n a b : ℕ) :
    ∑ z ∈ stringsOfLength n, elemMult n a b z < 2 ^ (a + b + 1) := by
  classical
  calc ∑ z ∈ stringsOfLength n, elemMult n a b z
      = ∑ z ∈ stringsOfLength n, ∑ T ∈ modelFamily n a b, (if z ∈ T then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ T ∈ modelFamily n a b, ∑ z ∈ stringsOfLength n, (if z ∈ T then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ T ∈ modelFamily n a b, T.card := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hsub := (mem_modelFamily.mp hT).1
          have hfilt : (stringsOfLength n).filter (fun z ↦ z ∈ T) = T := by
            ext z; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
          rw [← Finset.card_filter, hfilt]
    _ ≤ ∑ _T ∈ modelFamily n a b, 2 ^ b :=
          Finset.sum_le_sum fun _ hT ↦ (mem_modelFamily.mp hT).2.1
    _ = (modelFamily n a b).card * 2 ^ b := by rw [Finset.sum_const, smul_eq_mul]
    _ < 2 ^ (a + 1) * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_right (card_modelFamily_lt n a b) (Nat.two_pow_pos b)
    _ = 2 ^ (a + b + 1) := by rw [← Nat.pow_add]; congr 1; omega

private lemma card_heavyWords_lt {n a b u : ℕ} (hu : u ≤ a) :
    (heavyWords n a b u).card < 2 ^ (a + b + 1 - u) := by
  let H := heavyWords n a b u
  have hmul_le : H.card * 2 ^ u ≤ ∑ z ∈ stringsOfLength n, elemMult n a b z := by
    calc H.card * 2 ^ u
        = ∑ _z ∈ H, 2 ^ u := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ H, elemMult n a b z := Finset.sum_le_sum fun _ hz ↦ (mem_heavyWords.mp hz).2
      _ ≤ ∑ z ∈ stringsOfLength n, elemMult n a b z :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpow : 2 ^ (a + b + 1) = 2 ^ (a + b + 1 - u) * 2 ^ u := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  exact Nat.lt_of_mul_lt_mul_right (hpow ▸ hmul_le.trans_lt (sum_elemMult_lt n a b))

end FiniteModelFamilyAndMultiplicity

section StageEnumerationAndHeavyBlocks

private lemma eq_of_isPrefix_of_length_eq {α : Type*} {L₁ L₂ : List α}
    (h : L₁ <+: L₂) (hlen : L₁.length = L₂.length) : L₁ = L₂ := by
  rcases h with ⟨R, rfl⟩
  have hR : R.length = 0 := by rw [List.length_append] at hlen; omega
  rw [List.eq_nil_of_length_eq_zero hR, List.append_nil]

private lemma getElem?_eq_of_isPrefix {α : Type*} {L₁ L₂ : List α} {j : ℕ} {a : α}
    (hpref : L₁ <+: L₂) (hj : L₁[j]? = some a) : L₂[j]? = some a := by
  rcases hpref with ⟨R, rfl⟩
  rcases List.getElem?_eq_some_iff.mp hj with ⟨hlt, rfl⟩
  rwa [List.getElem?_append_left hlt]

private lemma mem_rfindOpt_of_unique {α : Type*} {f : ℕ → Option α} {N₀ : ℕ} {a : α}
    (h₀ : f N₀ = some a) (huniq : ∀ {N : ℕ} {b : α}, f N = some b → b = a) :
    a ∈ Nat.rfindOpt f := by
  have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨N₀, a, h₀⟩
  have hmem := Part.get_mem hdom
  obtain ⟨N₁, hN₁⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def] at hN₁
  exact huniq hN₁ ▸ hmem

private def accumList (step : ℕ → List (List Bool)) : ℕ → List (List Bool)
  | 0 => []
  | N + 1 =>
    let acc := accumList step N
    acc ++ ((step N).filter fun z ↦ !memWordList z acc)

private lemma primrec_accumList {α : Type*} [Primcodable α]
    {g : α → ℕ → List (List Bool)} (hg : Primrec₂ g) {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a ↦ accumList (g a) (f a)) := by
  let S := α × (ℕ × List (List Bool))
  have hacc : Primrec (fun s : S ↦ s.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec (fun s : S ↦ g s.1 s.2.1) :=
    hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hp : Primrec₂ (fun (s : S) (z : List Bool) ↦ !memWordList z s.2.2) :=
    (Primrec.not.comp (primrec_memWordList.comp Primrec.snd (hacc.comp Primrec.fst))).to₂.of_eq
      fun _ _ ↦ rfl
  refine (Primrec.nat_rec' hf (Primrec.const ([] : List (List Bool)))
    (Primrec.list_append.comp hacc (primrec_list_filter hstep hp)).to₂).of_eq fun a ↦ ?_
  induction f a with
  | zero => rfl
  | succ N ih =>
    change Nat.rec [] _ N ++ _ = accumList (g a) (N + 1)
    rw [ih]; rfl

private lemma isPrefix_accumList (step : ℕ → List (List Bool)) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    accumList step N₁ <+: accumList step N₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step _ _ ih => exact ih.trans (List.prefix_append _ _)

private lemma nodup_accumList {step : ℕ → List (List Bool)} (hstep : ∀ σ, (step σ).Nodup)
    (N : ℕ) : (accumList step N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    refine List.nodup_append.mpr ⟨ih, (hstep N).filter _, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    simp only [List.mem_filter, Bool.not_eq_true', memWordList_eq_false_iff] at hy
    exact hy.2 hx

private lemma mem_accumList_iff {step : ℕ → List (List Bool)} {N : ℕ} {z : List Bool} :
    z ∈ accumList step N ↔ ∃ σ < N, z ∈ step σ := by
  induction N with
  | zero => simp [accumList]
  | succ N ih =>
    simp only [accumList, List.mem_append, List.mem_filter, Bool.not_eq_true',
      memWordList_eq_false_iff, ih]
    constructor
    · rintro (⟨σ, hσ, hz⟩ | ⟨hz, -⟩)
      · exact ⟨σ, Nat.lt_succ_of_lt hσ, hz⟩
      · exact ⟨N, Nat.lt_succ_self N, hz⟩
    · rintro ⟨σ, hσ, hz⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hσ) with rfl | hlt
      · by_cases hprev : ∃ τ < σ, z ∈ step τ
        · exact Or.inl hprev
        · exact Or.inr ⟨hz, hprev⟩
      · exact Or.inl ⟨σ, hlt, hz⟩

private def isModelCode (n b : ℕ) (w : List Bool) : Bool :=
  match decodeSortedList w with
  | none => false
  | some L =>
    decide ((L.filter fun z ↦ decide (z.length = n)).length = L.length) && decide (L.length ≤ 2 ^ b)

private lemma isModelCode_eq_true_iff {n b : ℕ} {w : List Bool} :
    isModelCode n b w = true ↔
      ∃ L : List (List Bool), decodeSortedList w = some L ∧
        (∀ z ∈ L, z.length = n) ∧ L.length ≤ 2 ^ b := by
  dsimp only [isModelCode]
  rcases decodeSortedList w with _ | L
  · simp
  · simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, decide_eq_true_eq,
      List.length_filter_eq_length_iff]

private lemma primrec_isModelCode :
    Primrec (fun q : (ℕ × ℕ) × List Bool ↦ isModelCode q.1.1 q.1.2 q.2) := by
  let R := ((ℕ × ℕ) × List Bool) × List (List Bool)
  have hdec := primrec_decodeSortedList.comp (Primrec.snd (α := ℕ × ℕ) (β := List Bool))
  have hL : Primrec (fun r : R ↦ r.2) := Primrec.snd
  have hp : Primrec₂ (fun (r : R) (z : List Bool) ↦ decide (z.length = r.1.1.1)) :=
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide).to₂
  have hall := (Primrec.eq.comp (Primrec.list_length.comp (primrec_list_filter hL hp))
    (Primrec.list_length.comp hL)).decide
  have hlen := (Primrec.nat_le.comp (Primrec.list_length.comp hL)
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).decide
  refine (Primrec.option_casesOn hdec (Primrec.const false)
    (Primrec.and.comp hall hlen).to₂).of_eq fun ⟨⟨n, b⟩, w⟩ ↦ ?_
  dsimp only [isModelCode]; rcases decodeSortedList w <;> rfl

private def stageModelAt (n a b σ : ℕ) : Option (List Bool) :=
  if (stageProg σ).length ≤ a then
    (univPlainStep (stageProg σ) [] σ.unpair.1).bind fun w ↦
      if isModelCode n b w then some w else none
  else none

private lemma primrec_stageModelAt :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ stageModelAt q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hprog : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ stageProg q.2) :=
    primrec_stageProg.comp Primrec.snd
  have hcond : PrimrecPred (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (stageProg q.2).length ≤ q.1.1.2) :=
    Primrec.nat_le.comp (Primrec.list_length.comp hprog)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hstep : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      univPlainStep (stageProg q.2) [] q.2.unpair.1) :=
    primrec_univPlainStep.comp ((hprog.pair (Primrec.const ([] : List Bool))).pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hchk : Primrec (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦
      isModelCode r.1.1.1.1 r.1.1.2 r.2) :=
    primrec_isModelCode.comp
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
  refine (Primrec.ite hcond (Primrec.option_bind hstep
    (Primrec.cond hchk (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂)
    (Primrec.const none)).of_eq fun ⟨⟨⟨n, a⟩, b⟩, σ⟩ ↦ ?_
  simp only [stageModelAt]; split_ifs
  · rcases univPlainStep (stageProg σ) [] σ.unpair.1 with _ | w; · rfl
    dsimp only [Option.bind_some]; cases isModelCode n b w <;> rfl
  · rfl

private lemma stageModelAt_eq_some_imp {n a b σ : ℕ} {w : List Bool}
    (h : stageModelAt n a b σ = some w) :
    ∃ T ∈ modelFamily n a b, w = encodeFinset T := by
  simp only [stageModelAt] at h; split_ifs at h with hplen
  rcases Option.bind_eq_some_iff.mp h with ⟨w', hw, hif⟩
  split_ifs at hif with hval; simp only [Option.some.injEq] at hif; subst w'
  obtain ⟨L, hdec, hlen_n, hlen_b⟩ := isModelCode_eq_true_iff.mp hval
  obtain ⟨rfl, hpair⟩ := decodeSortedList_eq_some_iff.mp hdec
  have henc := encodeSortedList_eq_encodeFinset hpair
  have hsort := finsetSortedList_toFinset_of_pairwise hpair
  have hmemU : encodeFinset L.toFinset ∈ univPlainMachine (stageProg σ) [] :=
    mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨σ.unpair.1, henc ▸ hw⟩
  have hcomp : plainComplexitySet L.toFinset ≤ a := by
    rw [plainComplexitySet_def]; exact (plainComplexity_le hmemU).trans hplen
  have hsub : L.toFinset ⊆ stringsOfLength n := fun z hz ↦
    mem_stringsOfLength.mpr (hlen_n z (List.mem_toFinset.mp hz))
  have hcard : L.toFinset.card ≤ 2 ^ b := by rwa [← length_finsetSortedList, hsort]
  exact ⟨L.toFinset, mem_modelFamily.mpr ⟨hsub, hcard, hcomp⟩, henc⟩

private lemma exists_stageModelAt_of_mem_modelFamily {n a b : ℕ} {T : Finset (List Bool)}
    (hT : T ∈ modelFamily n a b) :
    ∃ σ : ℕ, stageModelAt n a b σ = some (encodeFinset T) := by
  obtain ⟨hsub, hcard, hcomp⟩ := mem_modelFamily.mp hT
  rw [plainComplexitySet_def, plainComplexity_le_iff] at hcomp
  obtain ⟨p, hp_len, hp_mem⟩ := hcomp
  obtain ⟨t, ht⟩ := mem_univPlainMachine_iff_exists_univPlainStep.mp hp_mem
  rw [Option.mem_def] at ht
  have hval : isModelCode n b (encodeFinset T) = true :=
    isModelCode_eq_true_iff.mpr ⟨finsetSortedList T,
      by rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList T)],
      fun z hz ↦ mem_stringsOfLength.mp (hsub (mem_finsetSortedList.mp hz)),
      by rwa [length_finsetSortedList]⟩
  refine ⟨Nat.pair t (encode p), ?_⟩
  simp only [stageModelAt, stageProg_pair_encode, Nat.unpair_pair, hp_len, ↓reduceIte, ht,
    Option.bind_some, hval]

private def enumFamilyAt (n a b N : ℕ) : List (List Bool) :=
  accumList (fun σ ↦ (stageModelAt n a b σ).toList) N

private lemma primrec_option_toList :
    Primrec (Option.toList : Option (List Bool) → List (List Bool)) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const ([] : List (List Bool)))
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List (List Bool)))).to₂).of_eq
    fun o ↦ by cases o <;> rfl

private lemma primrec_enumFamilyAt :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ enumFamilyAt q.1.1.1 q.1.1.2 q.1.2 q.2) :=
  primrec_accumList
    (primrec_option_toList.comp
      (primrec_stageModelAt.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).to₂
    Primrec.snd

private lemma isPrefix_enumFamilyAt {n a b N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    enumFamilyAt n a b N₁ <+: enumFamilyAt n a b N₂ := isPrefix_accumList _ h

private lemma nodup_enumFamilyAt (n a b N : ℕ) : (enumFamilyAt n a b N).Nodup :=
  nodup_accumList (fun σ ↦ by cases stageModelAt n a b σ <;> simp) N

private lemma mem_enumFamilyAt_iff {n a b N : ℕ} {w : List Bool} :
    w ∈ enumFamilyAt n a b N ↔ ∃ σ < N, stageModelAt n a b σ = some w := by
  simp [enumFamilyAt, mem_accumList_iff]

private lemma toFinset_enumFamilyAt_subset (n a b N : ℕ) :
    (enumFamilyAt n a b N).toFinset ⊆
      (modelFamily n a b).map ⟨encodeFinset, encodeFinset_injective⟩ := by
  intro w hw
  rcases mem_enumFamilyAt_iff.mp (List.mem_toFinset.mp hw) with ⟨σ, -, hσ⟩
  obtain ⟨T, hT, rfl⟩ := stageModelAt_eq_some_imp hσ
  exact Finset.mem_map.mpr ⟨T, hT, rfl⟩

private lemma length_enumFamilyAt_le (n a b N : ℕ) :
    (enumFamilyAt n a b N).length ≤ (modelFamily n a b).card := by
  rw [← List.toFinset_card_of_nodup (nodup_enumFamilyAt n a b N)]
  exact (Finset.card_le_card (toFinset_enumFamilyAt_subset n a b N)).trans_eq (Finset.card_map _)

private lemma toFinset_enumFamilyAt_eq_of_length_eq {n a b N : ℕ}
    (hlen : (enumFamilyAt n a b N).length = (modelFamily n a b).card) :
    (enumFamilyAt n a b N).toFinset =
      (modelFamily n a b).map ⟨encodeFinset, encodeFinset_injective⟩ := by
  apply Finset.eq_of_subset_of_card_le (toFinset_enumFamilyAt_subset n a b N)
  rw [Finset.card_map, List.toFinset_card_of_nodup (nodup_enumFamilyAt n a b N), hlen]

private lemma exists_stabilize_enumFamilyAt (n a b : ℕ) :
    ∃ N_max : ℕ, (enumFamilyAt n a b N_max).length = (modelFamily n a b).card := by
  classical
  let F := modelFamily n a b
  let stageOf (T : Finset (List Bool)) : ℕ :=
    if hT : T ∈ F then Classical.choose (exists_stageModelAt_of_mem_modelFamily hT) + 1 else 0
  let N_max := F.sup stageOf
  refine ⟨N_max, le_antisymm (length_enumFamilyAt_le n a b N_max) ?_⟩
  have hsub : F.map ⟨encodeFinset, encodeFinset_injective⟩ ⊆
      (enumFamilyAt n a b N_max).toFinset := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨T, hT, rfl⟩
    have hle : stageOf T ≤ N_max := Finset.le_sup hT
    simp only [stageOf, hT, ↓reduceDIte] at hle
    exact List.mem_toFinset.mpr (mem_enumFamilyAt_iff.mpr
      ⟨_, by omega, Classical.choose_spec (exists_stageModelAt_of_mem_modelFamily hT)⟩)
  calc F.card
      = (F.map ⟨encodeFinset, encodeFinset_injective⟩).card := (Finset.card_map _).symm
    _ ≤ (enumFamilyAt n a b N_max).toFinset.card := Finset.card_le_card hsub
    _ = (enumFamilyAt n a b N_max).length :=
          List.toFinset_card_of_nodup (nodup_enumFamilyAt n a b N_max)

private def codeMem (x w : List Bool) : Bool := memWordList x ((decodeSortedList w).getD [])

private lemma primrec_codeMem : Primrec₂ codeMem :=
  (primrec_memWordList.comp Primrec.fst
    (Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.const ([] : List (List Bool))))).to₂.of_eq fun _ _ ↦ rfl

private lemma codeMem_encodeFinset (x : List Bool) (T : Finset (List Bool)) :
    codeMem x (encodeFinset T) = decide (x ∈ T) := by
  rw [Bool.eq_iff_iff]
  simp [codeMem, encodeFinset_def, pairwise_lt_finsetSortedList]

private def enumContainingAt (n a b : ℕ) (x : List Bool) (N : ℕ) : List (List Bool) :=
  (enumFamilyAt n a b N).filter fun w ↦ codeMem x w

private lemma primrec_enumContainingAt :
    Primrec (fun q : (((ℕ × ℕ) × ℕ) × List Bool) × ℕ ↦
      enumContainingAt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  have hfam := primrec_enumFamilyAt.comp
    ((Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × List Bool) (β := ℕ))).pair Primrec.snd)
  exact primrec_list_filter hfam
    (primrec_codeMem.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂

private lemma isPrefix_enumContainingAt {n a b : ℕ} {x : List Bool} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    enumContainingAt n a b x N₁ <+: enumContainingAt n a b x N₂ := by
  rcases isPrefix_enumFamilyAt (n := n) (a := a) (b := b) h with ⟨R, hR⟩
  exact ⟨R.filter fun w ↦ codeMem x w, by simp only [enumContainingAt, ← hR, List.filter_append]⟩

private lemma toFinset_enumContainingAt_subset (n a b : ℕ) (x : List Bool) (N : ℕ) :
    (enumContainingAt n a b x N).toFinset ⊆
      ((modelFamily n a b).filter fun T ↦ x ∈ T).map ⟨encodeFinset, encodeFinset_injective⟩ := by
  intro w hw
  simp only [enumContainingAt, List.mem_toFinset, List.mem_filter] at hw
  rcases Finset.mem_map.mp (toFinset_enumFamilyAt_subset n a b N (List.mem_toFinset.mpr hw.1))
    with ⟨T, hT, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk] at hw ⊢
  rw [codeMem_encodeFinset, decide_eq_true_eq] at hw
  exact Finset.mem_map.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hw.2⟩, rfl⟩

private lemma length_enumContainingAt_le (n a b : ℕ) (x : List Bool) (N : ℕ) :
    (enumContainingAt n a b x N).length ≤ elemMult n a b x := by
  have hnodup : (enumContainingAt n a b x N).Nodup := (nodup_enumFamilyAt n a b N).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  exact (Finset.card_le_card (toFinset_enumContainingAt_subset n a b x N)).trans_eq
    (Finset.card_map _)

private lemma length_enumContainingAt_eq_of_length_eq {n a b N : ℕ}
    (hlen : (enumFamilyAt n a b N).length = (modelFamily n a b).card) (z : List Bool) :
    (enumContainingAt n a b z N).length = elemMult n a b z := by
  apply le_antisymm (length_enumContainingAt_le n a b z N)
  have htoFin := toFinset_enumFamilyAt_eq_of_length_eq hlen
  have hsub : ((modelFamily n a b).filter fun T ↦ z ∈ T).map
      ⟨encodeFinset, encodeFinset_injective⟩ ⊆ (enumContainingAt n a b z N).toFinset := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨T, hT, rfl⟩
    rw [Finset.mem_filter] at hT
    dsimp only [Function.Embedding.coeFn_mk]
    simp only [enumContainingAt, List.mem_toFinset, List.mem_filter, codeMem_encodeFinset,
      decide_eq_true_eq]
    refine ⟨?_, hT.2⟩
    rw [← List.mem_toFinset, htoFin]
    exact Finset.mem_map.mpr ⟨T, hT.1, rfl⟩
  have hnodup : (enumContainingAt n a b z N).Nodup := (nodup_enumFamilyAt n a b N).filter _
  rw [← List.toFinset_card_of_nodup hnodup, elemMult]
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

private def containingStage (p x : List Bool) (N : ℕ) : Option (List Bool) :=
  let q := unpack4 p
  (enumContainingAt q.1.1.1 q.1.1.2 q.1.2.1 x N)[ofBits q.2]?

private lemma primrec_containingStage :
    Primrec (fun pxN : (List Bool × List Bool) × ℕ ↦ containingStage pxN.1.1 pxN.1.2 pxN.2) := by
  have hq := primrec_unpack4.comp (Primrec.fst.comp
    (Primrec.fst (α := List Bool × List Bool) (β := ℕ)))
  have hnab := ((Primrec.fst.comp (Primrec.fst.comp hq)).pair
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hq)))).pair
    (Primrec.snd.comp (Primrec.fst (α := List Bool × List Bool) (β := ℕ)))
  exact Primrec.list_getElem?.comp (primrec_enumContainingAt.comp (hnab.pair Primrec.snd))
    (primrec_ofBits.comp (Primrec.snd.comp hq))

private def containingMachine (p x : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (containingStage p x)

private lemma isPlainMachine_containingMachine : IsPlainMachine containingMachine :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt primrec_containingStage.to_comp.to₂)

private lemma plainComplexityCond_encodeFinset_le_mult :
    ∃ c : ℕ, ∀ (C_a n : ℕ) (x : List Bool) (S₀ : Finset (List Bool)),
      x ∈ S₀ → S₀ ⊆ stringsOfLength n → plainComplexitySet S₀ ≤ n + C_a →
      plainComplexityCond (encodeFinset S₀) x ≤
        Nat.log2 (elemMult n (plainComplexitySet S₀) (Nat.clog 2 S₀.card) x) +
          8 * Nat.log2 (n + 2) + (4 * C_a + c) := by
  obtain ⟨cM, hcM⟩ := plainComplexityCond_le_of_isPlainMachine isPlainMachine_containingMachine
  refine ⟨cM + 21, fun C_a n x S₀ hxS₀ hsub ha_lin ↦ ?_⟩
  let a := plainComplexitySet S₀
  let b := Nat.clog 2 S₀.card
  have hb_le_n : b ≤ n := by
    have hcard : S₀.card ≤ 2 ^ n := (Finset.card_le_card hsub).trans_eq (card_stringsOfLength n)
    simpa [b, Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard
  have hS₀_mem : S₀ ∈ modelFamily n a b :=
    mem_modelFamily.mpr ⟨hsub, Nat.le_pow_clog (by decide) S₀.card, le_rfl⟩
  have hmult_pos : 0 < elemMult n a b x :=
    Finset.card_pos.mpr ⟨S₀, Finset.mem_filter.mpr ⟨hS₀_mem, hxS₀⟩⟩
  let u := Nat.log2 (elemMult n a b x)
  have hu_le_a : u ≤ a := by
    have hlt_a : elemMult n a b x < 2 ^ (a + 1) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (card_modelFamily_lt n a b)
    have := (Nat.log2_lt hmult_pos.ne').mpr hlt_a; omega
  obtain ⟨σ₀, hσ₀⟩ := exists_stageModelAt_of_mem_modelFamily hS₀_mem
  have hmem_cont : encodeFinset S₀ ∈ enumContainingAt n a b x (σ₀ + 1) := by
    simp only [enumContainingAt, List.mem_filter, codeMem_encodeFinset, decide_eq_true_eq]
    exact ⟨mem_enumFamilyAt_iff.mpr ⟨σ₀, Nat.lt_succ_self σ₀, hσ₀⟩, hxS₀⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_cont
  have hj_pow : j < 2 ^ (u + 1) :=
    (hj_lt.trans_le (length_enumContainingAt_le n a b x (σ₀ + 1))).trans Nat.lt_log2_self
  let p := pack4 n a b u (padBits (u + 1) j)
  have hstage_eq : ∀ N : ℕ, containingStage p x N = (enumContainingAt n a b x N)[j]? := fun N ↦ by
    simp only [containingStage, p, unpack4_pack4, ofBits_padBits_of_lt hj_pow]
  have h₀ : (enumContainingAt n a b x (σ₀ + 1))[j]? = some (encodeFinset S₀) :=
    List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩
  have hmemM : encodeFinset S₀ ∈ containingMachine p x := by
    rw [containingMachine]
    refine mem_rfindOpt_of_unique (N₀ := σ₀ + 1) (by rw [hstage_eq]; exact h₀) fun {N w} hw ↦ ?_
    rw [hstage_eq] at hw
    rcases le_total (σ₀ + 1) N with hle | hle
    · exact Option.some.inj (hw.symm.trans
        (getElem?_eq_of_isPrefix (isPrefix_enumContainingAt hle) h₀))
    · exact Option.some.inj
        ((getElem?_eq_of_isPrefix (isPrefix_enumContainingAt hle) hw).symm.trans h₀)
  have hle := hcM p (encodeFinset S₀) x hmemM
  have hplen := length_pack4_le (le_refl n) ha_lin hb_le_n (hu_le_a.trans ha_lin)
    (padBits (u + 1) j)
  rw [length_padBits] at hplen
  dsimp only [p, a, b, u] at hle hplen ⊢
  omega

private lemma add_clog_sub_log2_mult_le :
    ∃ d₁ : ℕ, ∀ C_a : ℕ, ∃ d₀ : ℕ, ∀ (n : ℕ) (x : List Bool) (S₀ : Finset (List Bool)),
      x ∈ S₀ → S₀ ⊆ stringsOfLength n → plainComplexitySet S₀ ≤ n + C_a →
      (plainComplexitySet S₀ : ℝ) + (Nat.clog 2 S₀.card : ℝ) -
          (Nat.log2 (elemMult n (plainComplexitySet S₀) (Nat.clog 2 S₀.card) x) : ℝ) ≤
        (plainComplexity x : ℝ) + randDeficiency x S₀ +
          (d₁ : ℝ) * Real.logb 2 (n + 2) + (d₀ : ℝ) := by
  obtain ⟨k₁, k₀, hkl⟩ := add_le_plainComplexityPair_add_log2
  obtain ⟨c_comm, hcomm⟩ := plainComplexityPair_comm_le
  obtain ⟨c_up, hup⟩ := plainComplexityPair_le_add_two_log2
  obtain ⟨c_len, hlen⟩ := plainComplexity_le_length
  obtain ⟨c_drop, hdrop⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c₃, hstep3⟩ := plainComplexityCond_encodeFinset_le_mult
  refine ⟨k₁ + 10, fun C_a ↦
    ⟨4 * C_a + c₃ + 2 * (1 + c_len) + c_up + c_comm +
      k₁ * (5 + C_a + 3 * c_len + c_drop + c_up + c_comm + 2) + k₀ + 1,
      fun n x S₀ hxS₀ hsub ha_lin ↦ ?_⟩⟩
  have hxlen : x.length = n := mem_stringsOfLength.mp (hsub hxS₀)
  have hx_comp : plainComplexity x ≤ 1 * n + c_len := by have := hlen x; omega
  have hlog_x := log2_le_of_le_linear hx_comp
  have hcond_u := hstep3 C_a n x S₀ hxS₀ hsub ha_lin
  have hpair_sw := hcomm (encodeFinset S₀) x
  have hpair_x := hup x (encodeFinset S₀)
  have hpair_lin : plainComplexityPair (encodeFinset S₀) x + 2 ≤
      5 * n + (C_a + 3 * c_len + c_drop + c_up + c_comm + 2) := by
    have hcond_crude :
        plainComplexityCond (encodeFinset S₀) x ≤ plainComplexitySet S₀ + c_drop := by
      rw [plainComplexitySet_def]; exact hdrop (encodeFinset S₀) x
    have := Nat.log2_le_self (plainComplexity x)
    omega
  have hlog_pair := log2_le_of_le_linear hpair_lin
  have hkl_S₀ : plainComplexitySet S₀ + plainComplexityCond x (encodeFinset S₀) ≤
      plainComplexityPair (encodeFinset S₀) x +
        k₁ * Nat.log2 (plainComplexityPair (encodeFinset S₀) x + 2) + k₀ := by
    simpa only [plainComplexitySet_def] using hkl (encodeFinset S₀) x
  have hmul_k₁ : k₁ * Nat.log2 (plainComplexityPair (encodeFinset S₀) x + 2) ≤
      k₁ * Nat.log2 (n + 2) + k₁ * (5 + C_a + 3 * c_len + c_drop + c_up + c_comm + 2) := by
    calc k₁ * Nat.log2 (plainComplexityPair (encodeFinset S₀) x + 2)
        ≤ k₁ * (Nat.log2 (n + 2) + (5 + C_a + 3 * c_len + c_drop + c_up + c_comm + 2)) :=
            Nat.mul_le_mul_left k₁ (by omega)
      _ = k₁ * Nat.log2 (n + 2) + k₁ * (5 + C_a + 3 * c_len + c_drop + c_up + c_comm + 2) :=
            Nat.mul_add _ _ _
  have hnat : plainComplexitySet S₀ + plainComplexityCond x (encodeFinset S₀) ≤
      plainComplexity x + Nat.log2 (elemMult n (plainComplexitySet S₀) (Nat.clog 2 S₀.card) x) +
        (k₁ + 10) * Nat.log2 (n + 2) +
        (4 * C_a + c₃ + 2 * (1 + c_len) + c_up + c_comm +
          k₁ * (5 + C_a + 3 * c_len + c_drop + c_up + c_comm + 2) + k₀) := by
    have := Nat.add_mul k₁ 10 (Nat.log2 (n + 2)); omega
  have hreal := cast_le_add_logb hnat
  have hclog := nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hxS₀⟩)
  rw [randDeficiency_def]; push_cast at hreal ⊢; linarith

private def filterHeavyFromList (u : ℕ) (F₁ L : List (List Bool)) : List (List Bool) :=
  L.filter fun z ↦ decide (2 ^ u ≤ (F₁.filter fun v ↦ codeMem z v).length)

private lemma primrec_filterHeavyFromList :
    Primrec (fun q : (ℕ × List (List Bool)) × List (List Bool) ↦
      filterHeavyFromList q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × List (List Bool)) × List (List Bool)
  have hcnt : Primrec (fun qz : Q × List Bool ↦ (qz.1.1.2.filter fun v ↦ codeMem qz.2 v).length) :=
    Primrec.list_length.comp (primrec_list_filter
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst (α := Q) (β := List Bool))))
      (primrec_codeMem.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
  have hp : Primrec₂ (fun (q : Q) (z : List Bool) ↦
      decide (2 ^ q.1.1 ≤ (q.1.2.filter fun v ↦ codeMem z v).length)) :=
    ((Primrec.nat_le.comp (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hcnt).decide).to₂
  exact primrec_list_filter Primrec.snd hp

private def heavyStep (n a b u σ : ℕ) : List (List Bool) :=
  match stageModelAt n a b σ with
  | none => []
  | some w =>
    filterHeavyFromList u (enumFamilyAt n a b (σ + 1)) ((decodeSortedList w).getD [])

private lemma primrec_heavyStep :
    Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      heavyStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  have hnab := Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ))
  have hu := Primrec.snd.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ))
  have hst := primrec_stageModelAt.comp (hnab.pair Primrec.snd)
  have hF₁ := primrec_enumFamilyAt.comp (hnab.pair (Primrec.succ.comp Primrec.snd))
  have hbranch := primrec_filterHeavyFromList.comp
    (((hu.comp Primrec.fst).pair (hF₁.comp Primrec.fst)).pair
      (Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
        (Primrec.const ([] : List (List Bool)))))
  refine (Primrec.option_casesOn hst (Primrec.const ([] : List (List Bool)))
    hbranch.to₂).of_eq fun ⟨⟨⟨⟨n, a⟩, b⟩, u⟩, σ⟩ ↦ ?_
  dsimp only [heavyStep]; rcases stageModelAt n a b σ <;> rfl

private def enumHeavyAt (n a b u N : ℕ) : List (List Bool) :=
  accumList (heavyStep n a b u) N

private lemma primrec_enumHeavyAt :
    Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      enumHeavyAt q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
  primrec_accumList
    (primrec_heavyStep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂ Primrec.snd

private lemma isPrefix_enumHeavyAt {n a b u N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    enumHeavyAt n a b u N₁ <+: enumHeavyAt n a b u N₂ := isPrefix_accumList _ h

private lemma nodup_enumHeavyAt (n a b u N : ℕ) : (enumHeavyAt n a b u N).Nodup := by
  refine nodup_accumList (fun σ ↦ ?_) N
  rcases hst : stageModelAt n a b σ with _ | w
  · simp [heavyStep, hst]
  · obtain ⟨T, -, rfl⟩ := stageModelAt_eq_some_imp hst
    have hdec : (decodeSortedList (encodeFinset T)).getD [] = finsetSortedList T := by
      rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList T),
        Option.getD_some]
    simp only [heavyStep, hst, filterHeavyFromList, hdec]
    exact (nodup_finsetSortedList T).filter _

private lemma mem_enumHeavyAt_iff {n a b u N : ℕ} {z : List Bool} :
    z ∈ enumHeavyAt n a b u N ↔ 2 ^ u ≤ (enumContainingAt n a b z N).length := by
  rw [enumHeavyAt, mem_accumList_iff]
  refine ⟨fun ⟨σ, hσ, hz⟩ ↦ ?_, fun hge ↦ ?_⟩
  · rcases hst : stageModelAt n a b σ with _ | w
    · simp [heavyStep, hst] at hz
    · simp only [heavyStep, hst, filterHeavyFromList, List.mem_filter, decide_eq_true_eq] at hz
      exact hz.2.trans (isPrefix_enumContainingAt (Nat.succ_le_of_lt hσ)).length_le
  · induction N with
    | zero =>
      simp only [enumContainingAt, enumFamilyAt, accumList, List.filter_nil,
        List.length_nil] at hge
      exact absurd hge (not_le.mpr (Nat.two_pow_pos u))
    | succ σ ih =>
      by_cases hprev : 2 ^ u ≤ (enumContainingAt n a b z σ).length
      · rcases ih hprev with ⟨τ, hτ, hz⟩
        exact ⟨τ, Nat.lt_succ_of_lt hτ, hz⟩
      · refine ⟨σ, Nat.lt_succ_self σ, ?_⟩
        have hne : enumContainingAt n a b z (σ + 1) ≠ enumContainingAt n a b z σ :=
          fun heq ↦ hprev (heq ▸ hge)
        rcases hst : stageModelAt n a b σ with _ | w
        · exact absurd (by simp [enumContainingAt, enumFamilyAt, accumList, hst]) hne
        · simp only [heavyStep, hst, filterHeavyFromList, List.mem_filter, decide_eq_true_eq]
          refine ⟨?_, hge⟩
          by_contra hnot
          have hcm : codeMem z w = false := by simp [codeMem, hnot]
          refine hne ?_
          simp only [enumContainingAt, enumFamilyAt, accumList, hst, Option.toList_some,
            List.filter_append]
          have hempty : ((List.filter (fun z_1 ↦ !memWordList z_1
              (accumList (fun σ ↦ (stageModelAt n a b σ).toList) σ)) [w]).filter
              fun w ↦ codeMem z w) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            rw [List.mem_singleton.mp (List.mem_of_mem_filter hv), hcm]
            decide
          rw [hempty, List.append_nil]

private lemma enumHeavyAt_eq_of_length_enumFamilyAt_eq {n a b u N₁ N₂ : ℕ}
    (h₁ : (enumFamilyAt n a b N₁).length = (modelFamily n a b).card)
    (h₂ : (enumFamilyAt n a b N₂).length = (modelFamily n a b).card) :
    enumHeavyAt n a b u N₁ = enumHeavyAt n a b u N₂ := by
  have htoFin : (enumHeavyAt n a b u N₁).toFinset = (enumHeavyAt n a b u N₂).toFinset := by
    ext z
    simp only [List.mem_toFinset, mem_enumHeavyAt_iff,
      length_enumContainingAt_eq_of_length_eq h₁, length_enumContainingAt_eq_of_length_eq h₂]
  have hlen : (enumHeavyAt n a b u N₁).length = (enumHeavyAt n a b u N₂).length := by
    rw [← List.toFinset_card_of_nodup (nodup_enumHeavyAt n a b u N₁), htoFin,
      List.toFinset_card_of_nodup (nodup_enumHeavyAt n a b u N₂)]
  rcases le_total N₁ N₂ with hle | hle
  · exact eq_of_isPrefix_of_length_eq (isPrefix_enumHeavyAt hle) hlen
  · exact (eq_of_isPrefix_of_length_eq (isPrefix_enumHeavyAt hle) hlen.symm).symm

private lemma toFinset_enumHeavyAt_of_length_eq {n a b u N : ℕ}
    (hlen : (enumFamilyAt n a b N).length = (modelFamily n a b).card) :
    (enumHeavyAt n a b u N).toFinset = heavyWords n a b u := by
  ext z
  rw [List.mem_toFinset, mem_enumHeavyAt_iff, length_enumContainingAt_eq_of_length_eq hlen,
    mem_heavyWords]
  exact ⟨fun h ↦ ⟨length_eq_of_two_pow_le_elemMult h, h⟩, fun h ↦ h.2⟩

private lemma drop_take_eq_of_isPrefix {α : Type*} {L₁ L₂ : List α} {q W : ℕ}
    (hpref : L₁ <+: L₂) (hlen : (q + 1) * W ≤ L₁.length) :
    (L₂.drop (q * W)).take W = (L₁.drop (q * W)).take W := by
  rcases hpref with ⟨R, rfl⟩
  have hexp : (q + 1) * W = q * W + W := by ring
  have hqw : q * W ≤ L₁.length := by omega
  have hw_drop : W ≤ (L₁.drop (q * W)).length := by rw [List.length_drop]; omega
  rw [List.drop_append_of_le_length hqw, List.take_append_of_le_length hw_drop]

private def fullBlockStage (p : List Bool) (N : ℕ) : Option (List Bool) :=
  let s := unpack4 p
  let n := s.1.1.1; let a := s.1.1.2; let b := s.1.2.1; let u := s.1.2.2
  let q := ofBits s.2; let W := 2 ^ (b - u)
  let H := enumHeavyAt n a b u N
  if (q + 1) * W ≤ H.length then some (encodeWordSetOfLen n ((H.drop (q * W)).take W)) else none

private lemma primrec_fullBlockStage :
    Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ fullBlockStage pyN.1.1 pyN.2) := by
  have hs := primrec_unpack4.comp (Primrec.fst.comp
    (Primrec.fst (α := List Bool × List Bool) (β := ℕ)))
  have hn := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hs))
  have hq := primrec_ofBits.comp (Primrec.snd.comp hs)
  have hW := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hs)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hs))))
  have hnabu := ((Primrec.fst.comp (Primrec.fst.comp hs)).pair
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hs)))).pair
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hs)))
  have hH := primrec_enumHeavyAt.comp (hnabu.pair Primrec.snd)
  have hcond : PrimrecPred (fun pyN : (List Bool × List Bool) × ℕ ↦
      (ofBits (unpack4 pyN.1.1).2 + 1) * 2 ^ ((unpack4 pyN.1.1).1.2.1 - (unpack4 pyN.1.1).1.2.2) ≤
        (enumHeavyAt (unpack4 pyN.1.1).1.1.1 (unpack4 pyN.1.1).1.1.2
          (unpack4 pyN.1.1).1.2.1 (unpack4 pyN.1.1).1.2.2 pyN.2).length) :=
    Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.succ.comp hq) hW)
      (Primrec.list_length.comp hH)
  have hslice := Primrec.list_take.comp hW (Primrec.list_drop.comp (Primrec.nat_mul.comp hq hW) hH)
  exact Primrec.ite hcond
    (Primrec.option_some.comp (primrec_encodeWordSetOfLen.comp hn hslice)) (Primrec.const none)

private def fullBlockMachine (p _ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (fullBlockStage p)

private lemma isPlainMachine_fullBlockMachine : IsPlainMachine fullBlockMachine :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt primrec_fullBlockStage.to_comp.to₂)

private def lastBlockStage (p : List Bool) (N : ℕ) : Option (List Bool) :=
  let s := unpack4 p
  let n := s.1.1.1; let a := s.1.1.2; let b := s.1.2.1; let u := s.1.2.2
  let M := ofBits s.2; let W := 2 ^ (b - u)
  if (enumFamilyAt n a b N).length = M then
    let H := enumHeavyAt n a b u N
    some (encodeWordSetOfLen n (H.drop ((H.length / W) * W)))
  else none

private lemma primrec_lastBlockStage :
    Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ lastBlockStage pyN.1.1 pyN.2) := by
  have hs := primrec_unpack4.comp (Primrec.fst.comp
    (Primrec.fst (α := List Bool × List Bool) (β := ℕ)))
  have hn := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hs))
  have hM := primrec_ofBits.comp (Primrec.snd.comp hs)
  have hW := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hs)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hs))))
  have hnab := (Primrec.fst.comp (Primrec.fst.comp hs)).pair
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hs)))
  have hF := primrec_enumFamilyAt.comp (hnab.pair Primrec.snd)
  have hH := primrec_enumHeavyAt.comp
    ((hnab.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hs)))).pair Primrec.snd)
  have hcond : PrimrecPred (fun pyN : (List Bool × List Bool) × ℕ ↦
      (enumFamilyAt (unpack4 pyN.1.1).1.1.1 (unpack4 pyN.1.1).1.1.2
        (unpack4 pyN.1.1).1.2.1 pyN.2).length = ofBits (unpack4 pyN.1.1).2) :=
    Primrec.eq.comp (Primrec.list_length.comp hF) hM
  have hdrop := Primrec.list_drop.comp
    (Primrec.nat_mul.comp (Primrec.nat_div.comp (Primrec.list_length.comp hH) hW) hW) hH
  exact Primrec.ite hcond
    (Primrec.option_some.comp (primrec_encodeWordSetOfLen.comp hn hdrop)) (Primrec.const none)

private def lastBlockMachine (p _ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (lastBlockStage p)

private lemma isPlainMachine_lastBlockMachine : IsPlainMachine lastBlockMachine :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt primrec_lastBlockStage.to_comp.to₂)

private lemma exists_fullBlock_model {cA C_a n a b u N_max q idx_sub : ℕ} {x : List Bool}
    (hcA : ∀ p y, y ∈ fullBlockMachine p [] → plainComplexity y ≤ p.length + cA)
    (ha_lin : a ≤ n + C_a) (hb_le : b ≤ n) (hu_le : u ≤ a)
    (hN_max : (enumFamilyAt n a b N_max).length = (modelFamily n a b).card)
    (hx_drop : ((enumHeavyAt n a b u N_max).drop (q * 2 ^ (b - u)))[idx_sub]? = some x)
    (hidx_sub : idx_sub < 2 ^ (b - u))
    (hfull : (q + 1) * 2 ^ (b - u) ≤ (enumHeavyAt n a b u N_max).length) :
    ∃ S' : Finset (List Bool),
      x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
      plainComplexitySet S' ≤ a + 8 * Nat.log2 (n + 2) + (4 * C_a + cA + 21) ∧
      (plainComplexitySet S' : ℝ) + Real.logb 2 S'.card ≤
        (a : ℝ) + (b : ℝ) - (u : ℝ) +
          8 * Real.logb 2 (n + 2) + ((4 * C_a + cA + 21 : ℕ) : ℝ) := by
  let H_list := enumHeavyAt n a b u N_max
  let W := 2 ^ (b - u)
  let r := min a (a + b - u)
  have hH_toFin : H_list.toFinset = heavyWords n a b u := toFinset_enumHeavyAt_of_length_eq hN_max
  have hH_nodup : H_list.Nodup := nodup_enumHeavyAt n a b u N_max
  have hH_len_lt : H_list.length < 2 ^ (a + b + 1 - u) := by
    rw [← List.toFinset_card_of_nodup hH_nodup, hH_toFin]; exact card_heavyWords_lt hu_le
  have hr_le_a : r ≤ a := min_le_left _ _
  have hr_add : r + (b - u) = a + b - u := by omega
  have hq_pow : q < 2 ^ (r + 1) := by
    by_cases hub : u ≤ b
    · have hr_eq : r = a := min_eq_left (by omega)
      have hexp : a + b + 1 - u = (a + 1) + (b - u) := by omega
      have hlt_mul : (q + 1) * W < 2 ^ (a + 1) * W := by
        dsimp only [H_list, W] at hH_len_lt ⊢
        simpa only [hexp, Nat.pow_add] using hfull.trans_lt hH_len_lt
      have := Nat.lt_of_mul_lt_mul_right hlt_mul
      rw [hr_eq]; omega
    · have hW1 : 2 ^ (b - u) = 1 := by simp [show b - u = 0 by omega]
      have hr_eq : r + 1 = a + b + 1 - u := by omega
      rw [hW1, Nat.mul_one] at hfull
      dsimp only [H_list] at hH_len_lt
      rw [hr_eq]; omega
  let B := (H_list.drop (q * W)).take W
  have hB_sub : B.Sublist H_list := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hB_nodup : B.Nodup := hH_nodup.sublist hB_sub
  have hB_words : ∀ z ∈ B, z.length = n := fun z hz ↦
    (mem_heavyWords.mp (hH_toFin ▸ List.mem_toFinset.mpr (hB_sub.subset hz))).1
  have hx_B : x ∈ B := List.mem_of_getElem?
    (by rw [List.getElem?_take_of_lt hidx_sub]; exact hx_drop)
  have hB_len : B.length = 2 ^ (b - u) := by
    have hq1W : (q + 1) * 2 ^ (b - u) = q * 2 ^ (b - u) + 2 ^ (b - u) := by ring
    dsimp only [B, H_list, W]
    rw [List.length_take, List.length_drop]; exact min_eq_left (by omega)
  let p := pack4 n a b u (padBits (r + 1) q)
  have hp_stage : ∀ N : ℕ, fullBlockStage p N =
      if (q + 1) * W ≤ (enumHeavyAt n a b u N).length then
        some (encodeWordSetOfLen n (((enumHeavyAt n a b u N).drop (q * W)).take W))
      else none := fun N ↦ by
    simp only [fullBlockStage, p, unpack4_pack4, ofBits_padBits_of_lt hq_pow, W]
  have hmemM : encodeFinset B.toFinset ∈ fullBlockMachine p [] := by
    rw [← encodeWordSetOfLen_eq_encodeFinset hB_words, fullBlockMachine]
    refine mem_rfindOpt_of_unique (N₀ := N_max)
      (by rw [hp_stage]; simp only [H_list, W, hfull, ↓reduceIte, B]) fun {N y} hy ↦ ?_
    rw [hp_stage] at hy; split_ifs at hy with hN_len
    simp only [Option.some.injEq] at hy; subst hy; congr 1
    rcases le_total N N_max with hle | hle
    · exact (drop_take_eq_of_isPrefix (isPrefix_enumHeavyAt hle) hN_len).symm
    · exact drop_take_eq_of_isPrefix (isPrefix_enumHeavyAt hle) hfull
  have hcomp_B : plainComplexitySet B.toFinset ≤
      r + 8 * Nat.log2 (n + 2) + (4 * C_a + cA + 21) := by
    have hle := hcA p (encodeFinset B.toFinset) hmemM
    rw [← plainComplexitySet_def] at hle
    have hplen := length_pack4_le (le_refl n) ha_lin hb_le (hu_le.trans ha_lin)
      (padBits (r + 1) q)
    rw [length_padBits] at hplen
    dsimp only [p, r] at hle hplen ⊢; omega
  refine ⟨B.toFinset, List.mem_toFinset.mpr hx_B,
    fun z hz ↦ mem_stringsOfLength.mpr (hB_words z (List.mem_toFinset.mp hz)), by omega, ?_⟩
  have hlog_card : Real.logb 2 B.toFinset.card = ((b - u : ℕ) : ℝ) := by
    rw [List.toFinset_card_of_nodup hB_nodup, hB_len, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hnat_sum : plainComplexitySet B.toFinset + (b - u) ≤
      (a + b - u) + 8 * Nat.log2 (n + 2) + (4 * C_a + cA + 21) := by omega
  have hreal_sum := cast_le_add_logb hnat_sum
  have habu_cast : ((a + b - u : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - (u : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  rw [hlog_card]; push_cast at hreal_sum ⊢; linarith

private lemma exists_lastBlock_model {cB C_a n a b u N_max q idx_sub : ℕ} {x : List Bool}
    (hcB : ∀ p y, y ∈ lastBlockMachine p [] → plainComplexity y ≤ p.length + cB)
    (ha_lin : a ≤ n + C_a) (hb_le : b ≤ n) (hu_le : u ≤ a)
    (hN_max : (enumFamilyAt n a b N_max).length = (modelFamily n a b).card)
    (hqW_le : q * 2 ^ (b - u) ≤ (enumHeavyAt n a b u N_max).length)
    (hx_drop : ((enumHeavyAt n a b u N_max).drop (q * 2 ^ (b - u)))[idx_sub]? = some x)
    (hlt_full : (enumHeavyAt n a b u N_max).length < (q + 1) * 2 ^ (b - u)) :
    ∃ S' : Finset (List Bool),
      x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
      plainComplexitySet S' ≤ a + 8 * Nat.log2 (n + 2) + (4 * C_a + cB + 21) ∧
      (plainComplexitySet S' : ℝ) + Real.logb 2 S'.card ≤
        (a : ℝ) + (b : ℝ) - (u : ℝ) +
          8 * Real.logb 2 (n + 2) + ((4 * C_a + cB + 21 : ℕ) : ℝ) := by
  let H_list := enumHeavyAt n a b u N_max
  let W := 2 ^ (b - u)
  have hH_toFin : H_list.toFinset = heavyWords n a b u := toFinset_enumHeavyAt_of_length_eq hN_max
  have hB_sub : (H_list.drop (q * W)).Sublist H_list := List.drop_sublist _ _
  let B := H_list.drop (q * W)
  have hB_nodup : B.Nodup := (nodup_enumHeavyAt n a b u N_max).sublist hB_sub
  have hB_words : ∀ z ∈ B, z.length = n := fun z hz ↦
    (mem_heavyWords.mp (hH_toFin ▸ List.mem_toFinset.mpr (hB_sub.subset hz))).1
  have hx_B : x ∈ B := List.mem_of_getElem? hx_drop
  have hq1W : (q + 1) * W = q * W + W := by ring
  have hrem_lt : H_list.length - q * W < W := by dsimp only [H_list, W] at *; omega
  have hB_len_lt : B.length < 2 ^ (b - u) := by simpa only [B, List.length_drop, W] using hrem_lt
  have hu_lt_b : u < b := by
    by_contra hbu
    have hpos := List.length_pos_of_mem hx_B
    rw [show b - u = 0 by omega] at hB_len_lt; omega
  have hdiv_eq : H_list.length / W = q := by
    have hsplit : H_list.length = (H_list.length - q * W) + q * W := by
      dsimp only [H_list, W] at *; omega
    rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (b - u)),
      Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  let M := (modelFamily n a b).card
  have hM_lt : M < 2 ^ (a + 1) := card_modelFamily_lt n a b
  let p := pack4 n a b u (padBits (a + 1) M)
  have hp_stage : ∀ N : ℕ, lastBlockStage p N =
      if (enumFamilyAt n a b N).length = M then
        let H := enumHeavyAt n a b u N
        some (encodeWordSetOfLen n (H.drop ((H.length / W) * W)))
      else none := fun N ↦ by
    simp only [lastBlockStage, p, unpack4_pack4, ofBits_padBits_of_lt hM_lt, W]
  have hmemM : encodeFinset B.toFinset ∈ lastBlockMachine p [] := by
    rw [← encodeWordSetOfLen_eq_encodeFinset hB_words, lastBlockMachine]
    refine mem_rfindOpt_of_unique (N₀ := N_max)
      (by rw [hp_stage]; simp only [M, hN_max, ↓reduceIte, H_list, hdiv_eq, B]) fun {N y} hy ↦ ?_
    rw [hp_stage] at hy; split_ifs at hy with hN_eq
    simp only [Option.some.injEq] at hy; subst hy
    rw [enumHeavyAt_eq_of_length_enumFamilyAt_eq hN_eq hN_max, hdiv_eq]
  have hcomp_B : plainComplexitySet B.toFinset ≤
      a + 8 * Nat.log2 (n + 2) + (4 * C_a + cB + 21) := by
    have hle := hcB p (encodeFinset B.toFinset) hmemM
    rw [← plainComplexitySet_def] at hle
    have hplen := length_pack4_le (le_refl n) ha_lin hb_le (hu_le.trans ha_lin) (padBits (a + 1) M)
    rw [length_padBits] at hplen
    dsimp only [p, M] at hle hplen ⊢; omega
  refine ⟨B.toFinset, List.mem_toFinset.mpr hx_B,
    fun z hz ↦ mem_stringsOfLength.mpr (hB_words z (List.mem_toFinset.mp hz)), hcomp_B, ?_⟩
  have hcard_pos : (0 : ℝ) < B.toFinset.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, List.mem_toFinset.mpr hx_B⟩)
  have hcard_le : (B.toFinset.card : ℝ) ≤ (2 : ℝ) ^ (b - u) := by
    rw [List.toFinset_card_of_nodup hB_nodup]; exact_mod_cast hB_len_lt.le
  have hlog_card : Real.logb 2 B.toFinset.card ≤ (b : ℝ) - (u : ℝ) := by
    have hlog := Real.logb_le_logb_of_le one_lt_two hcard_pos hcard_le
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_sub hu_lt_b.le] at hlog
  have hreal_comp := cast_le_add_logb hcomp_B
  push_cast at hreal_comp ⊢; linarith

private lemma exists_block_model_of_heavy :
    ∃ c₅ : ℕ, ∀ (C_a n a b u : ℕ) (x : List Bool),
      a ≤ n + C_a → b ≤ n → u ≤ a → x ∈ heavyWords n a b u →
      ∃ S' : Finset (List Bool),
        x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
        plainComplexitySet S' ≤ a + 8 * Nat.log2 (n + 2) + (4 * C_a + c₅) ∧
        (plainComplexitySet S' : ℝ) + Real.logb 2 S'.card ≤
          (a : ℝ) + (b : ℝ) - (u : ℝ) +
            8 * Real.logb 2 (n + 2) + ((4 * C_a + c₅ : ℕ) : ℝ) := by
  obtain ⟨cA, hcA⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_fullBlockMachine
  obtain ⟨cB, hcB⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_lastBlockMachine
  refine ⟨cA + cB + 21, fun C_a n a b u x ha_lin hb_le hu_le hx_heavy ↦ ?_⟩
  obtain ⟨N_max, hN_max⟩ := exists_stabilize_enumFamilyAt n a b
  let H_list := enumHeavyAt n a b u N_max
  have hx_mem : x ∈ H_list :=
    List.mem_toFinset.mp ((toFinset_enumHeavyAt_of_length_eq hN_max).symm ▸ hx_heavy)
  let idx := H_list.idxOf x
  have hidx_lt : idx < H_list.length := List.idxOf_lt_length_of_mem hx_mem
  let W := 2 ^ (b - u)
  let q := idx / W
  have hqW_le : q * W ≤ idx := Nat.div_mul_le_self idx W
  have hidx_sub : idx - q * W < W := by
    have hdiv := Nat.div_add_mod idx W
    have hmod := Nat.mod_lt idx (Nat.two_pow_pos (b - u))
    have hcomm : W * (idx / W) = q * W := Nat.mul_comm W q
    dsimp only [idx, W, q] at hdiv hmod hcomm hqW_le ⊢
    omega
  have hx_drop : (H_list.drop (q * W))[idx - q * W]? = some x := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hqW_le]
    exact List.getElem?_eq_some_iff.mpr ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
  by_cases hfull : (q + 1) * W ≤ H_list.length
  · obtain ⟨S', hxS', hsub', hcomp', hsum'⟩ :=
      exists_fullBlock_model hcA ha_lin hb_le hu_le hN_max hx_drop hidx_sub hfull
    exact ⟨S', hxS', hsub', by omega, by push_cast at hsum' ⊢; linarith⟩
  · obtain ⟨S', hxS', hsub', hcomp', hsum'⟩ :=
      exists_lastBlock_model hcB ha_lin hb_le hu_le hN_max (hqW_le.trans hidx_lt.le)
        hx_drop (lt_of_not_ge hfull)
    exact ⟨S', hxS', hsub', by omega, by push_cast at hsum' ⊢; linarith⟩

end StageEnumerationAndHeavyBlocks

section VereshchaginVitanyiTheorems

/-- **Vereshchagin–Vitányi model selection on $\{0, 1\}^n$** (`arXiv:2303.13185v2`, Section 3,
lines 575–576, and Section 4): there exist uniform constants `c₁ c₀ : ℕ` such that for every
length `n : ℕ`, binary word `x : List Bool`, and finite model `S₀ ⊆ stringsOfLength n` containing
`x`, there exists a finite model `S' ⊆ stringsOfLength n` containing `x` satisfying
$C(S') \le C(S_0) + c_1 \lfloor \log_2(n + 2) \rfloor + c_0$ and
$\delta(x \mid S') \le d(x \mid S_0) + c_1 \log_2(n + 2) + c_0$. -/
theorem vereshchagin_vitanyi_level_model_selection :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool) (S₀ : Finset (List Bool)),
      x ∈ S₀ → S₀ ⊆ stringsOfLength n →
      ∃ S' : Finset (List Bool),
        x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
        plainComplexitySet S' ≤ plainComplexitySet S₀ + c₁ * Nat.log2 (n + 2) + c₀ ∧
        optDeficiency x S' ≤
          randDeficiency x S₀ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c_len, hlen⟩ := plainComplexity_le_length
  obtain ⟨c_neg, hneg⟩ := exists_neg_le_randDeficiency
  let C_a := c_len + singletonModelOverhead
  obtain ⟨d₁, hd⟩ := add_clog_sub_log2_mult_le
  obtain ⟨d₀, hkl_bound⟩ := hd C_a
  obtain ⟨c₅, hblock⟩ := exists_block_model_of_heavy
  let C_blk := 4 * C_a + c₅
  refine ⟨d₁ + 8, c_neg + singletonModelOverhead + d₀ + C_blk, fun n x S₀ hxS₀ hsub ↦ ?_⟩
  have hxlen : x.length = n := mem_stringsOfLength.mp (hsub hxS₀)
  by_cases hbig : n + C_a ≤ plainComplexitySet S₀
  · refine ⟨{x}, Finset.mem_singleton_self x, Finset.singleton_subset_iff.mpr (hsub hxS₀), ?_, ?_⟩
    · have hsing := plainComplexitySet_singleton_le x; have hx_c := hlen x; omega
    · have hsing : (plainComplexitySet {x} : ℝ) ≤
          (plainComplexity x : ℝ) + (singletonModelOverhead : ℝ) := by
        exact_mod_cast plainComplexitySet_singleton_le x
      have hrand := hneg S₀ x hxS₀
      have hlog_nn := mul_nonneg (Nat.cast_nonneg (d₁ + 8)) (logb_add_two_nonneg n)
      rw [optDeficiency_def, Finset.card_singleton, Nat.cast_one, Real.logb_one, add_zero]
      push_cast at hlog_nn ⊢; linarith
  · have ha_lin : plainComplexitySet S₀ ≤ n + C_a := le_of_not_ge hbig
    set a := plainComplexitySet S₀
    set b := Nat.clog 2 S₀.card
    have hb_le : b ≤ n := by
      have hcard : S₀.card ≤ 2 ^ n := (Finset.card_le_card hsub).trans_eq (card_stringsOfLength n)
      simpa [b, Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard
    have hS₀_mem : S₀ ∈ modelFamily n a b :=
      mem_modelFamily.mpr ⟨hsub, Nat.le_pow_clog (by decide) S₀.card, le_rfl⟩
    have hmult_pos : 0 < elemMult n a b x :=
      Finset.card_pos.mpr ⟨S₀, Finset.mem_filter.mpr ⟨hS₀_mem, hxS₀⟩⟩
    set u := Nat.log2 (elemMult n a b x)
    have hu_le : u ≤ a := by
      have hlt_a : elemMult n a b x < 2 ^ (a + 1) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (card_modelFamily_lt n a b)
      have := (Nat.log2_lt hmult_pos.ne').mpr hlt_a; omega
    have hx_heavy : x ∈ heavyWords n a b u :=
      mem_heavyWords.mpr ⟨hxlen, Nat.log2_self_le hmult_pos.ne'⟩
    obtain ⟨S', hxS', hsub', hcomp', hsum'⟩ := hblock C_a n a b u x ha_lin hb_le hu_le hx_heavy
    have habu := hkl_bound n x S₀ hxS₀ hsub ha_lin
    refine ⟨S', hxS', hsub', ?_, ?_⟩
    · have := Nat.mul_le_mul_right (Nat.log2 (n + 2)) (Nat.le_add_left 8 d₁)
      dsimp only [C_blk] at hcomp' ⊢; omega
    · rw [optDeficiency_def]; dsimp only [C_blk] at hsum' ⊢; push_cast at hsum' ⊢; linarith

/-- **Vereshchagin–Vitányi model selection theorem** (`arXiv:2303.13185v2`, Section 3,
lines 575–576, and Section 4): there exist uniform constants `c₁ c₀ : ℕ` such that for every
`n : ℕ`, every binary word `x : List Bool` of length `n`, and every finite set
`S : Finset (List Bool)` containing `x`, there exists a finite set `S' ⊆ stringsOfLength n`
containing `x` such that
$C(S') \le C(S) + c_1 \lfloor \log_2(n + 2) \rfloor + c_0$ and
$\delta(x \mid S') \le d(x \mid S) + c_1 \log_2(n + 2) + c_0$. -/
theorem vereshchagin_vitanyi_model_selection :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        ∃ S' : Finset (List Bool),
          x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
          plainComplexitySet S' ≤ plainComplexitySet S + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S' ≤
            randDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨k₁, k₀, hvv⟩ := vereshchagin_vitanyi_level_model_selection
  obtain ⟨c_int, hint⟩ := plainComplexitySet_inter_stringsOfLength_le
  obtain ⟨c_rd, hrd⟩ := randDeficiency_inter_stringsOfLength_le
  refine ⟨k₁ + 2, k₀ + c_int + c_rd, fun n x hxlen S hxS ↦ ?_⟩
  have hxS₀ : x ∈ S ∩ stringsOfLength n :=
    Finset.mem_inter.mpr ⟨hxS, mem_stringsOfLength.mpr hxlen⟩
  obtain ⟨S', hxS', hsub', hcomp', hopt'⟩ :=
    hvv n x (S ∩ stringsOfLength n) hxS₀ Finset.inter_subset_right
  have hint_S := hint n S
  have hrd_S := hrd n x hxlen S hxS
  refine ⟨S', hxS', hsub', ?_, ?_⟩
  · have := Nat.add_mul k₁ 2 (Nat.log2 (n + 2)); omega
  · push_cast; linarith

/-- Real-threshold corollary of `Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection`:
if `x` has length `n` and `S` witnesses `x ∈ S`, `plainComplexitySet S ≤ k`, and
`randDeficiency x S ≤ Δ`, then some `S' ⊆ stringsOfLength n` containing `x` satisfies
`plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀` and
`optDeficiency x S' ≤ Δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)`. -/
theorem vereshchagin_vitanyi_model_selection_of_le :
    ∃ c₁ c₀ : ℕ, ∀ (n k : ℕ) (Δ : ℝ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        plainComplexitySet S ≤ k → randDeficiency x S ≤ Δ →
        ∃ S' : Finset (List Bool),
          x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
          plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S' ≤ Δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c₁, c₀, hvv⟩ := vereshchagin_vitanyi_model_selection
  refine ⟨c₁, c₀, fun n k Δ x hxlen S hxS hk hΔ ↦ ?_⟩
  obtain ⟨S', hxS', hsub', hcomp', hopt'⟩ := hvv n x hxlen S hxS
  exact ⟨S', hxS', hsub', by omega, by linarith⟩

/-- Natural-number $(k, \ell)$-stochasticity corollary of
`Papers.«arxiv-2303.13185».vereshchagin_vitanyi_model_selection`: if `x` has length `n` and `S`
witnesses `x ∈ S`, `plainComplexitySet S ≤ k`, and `randDeficiency x S ≤ (ℓ : ℝ)`, then some
`S' ⊆ stringsOfLength n` containing `x` satisfies
`plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀` and
`optDeficiency x S' ≤ (ℓ : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)`. -/
theorem vereshchagin_vitanyi_model_selection_nat :
    ∃ c₁ c₀ : ℕ, ∀ (n k ℓ : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        plainComplexitySet S ≤ k → randDeficiency x S ≤ (ℓ : ℝ) →
        ∃ S' : Finset (List Bool),
          x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
          plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S' ≤ (ℓ : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c₁, c₀, hvv⟩ := vereshchagin_vitanyi_model_selection_of_le
  exact ⟨c₁, c₀, fun n k ℓ x hxlen S hxS hk hℓ ↦ hvv n k (ℓ : ℝ) x hxlen S hxS hk hℓ⟩

/-- Converse optimality-to-randomness deficiency bound (`arXiv:2303.13185v2`, Section 3,
lines 569–572, and Section 4, lines 591–614): there exist uniform constants `c₁ c₀ : ℕ` such that
for every `n : ℕ`, every binary word `x : List Bool` of length `n`, and every finite set
`S : Finset (List Bool)` containing `x`, both `randDeficiency x S` itself and the randomness
deficiency of a level-restricted model `S' ⊆ stringsOfLength n` containing `x` with
`plainComplexitySet S' ≤ plainComplexitySet S + c₁ * Nat.log2 (n + 2) + c₀` are bounded above by
`optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)`. -/
theorem vereshchagin_vitanyi_converse :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        randDeficiency x S ≤
          optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) ∧
        ∃ S' : Finset (List Bool),
          x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
          plainComplexitySet S' ≤ plainComplexitySet S + c₁ * Nat.log2 (n + 2) + c₀ ∧
          randDeficiency x S' ≤
            optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c_sub, hsub_cond⟩ := plainComplexity_le_add_cond
  obtain ⟨c_len, hlen⟩ := plainComplexity_le_length
  obtain ⟨c_int, hint⟩ := plainComplexitySet_inter_stringsOfLength_le
  obtain ⟨c_rd, hrd⟩ := randDeficiency_inter_stringsOfLength_le
  let c₀_base := 2 * (1 + c_len) + c_sub
  refine ⟨4, c₀_base + c_int + c_rd, fun n x hxlen S hxS ↦ ?_⟩
  have hself : randDeficiency x S ≤
      optDeficiency x S + 2 * Real.logb 2 (n + 2) + (c₀_base : ℝ) := by
    by_cases hbig : n + c_len ≤ plainComplexitySet S
    · have hx_c : (plainComplexity x : ℝ) ≤ (n : ℝ) + (c_len : ℝ) := by
        have := hlen x; have hnat : plainComplexity x ≤ n + c_len := by omega
        exact_mod_cast hnat
      have hS_c : (n : ℝ) + (c_len : ℝ) ≤ (plainComplexitySet S : ℝ) := by exact_mod_cast hbig
      have hlog_nn := logb_add_two_nonneg n
      rw [randDeficiency_def, optDeficiency_def]; linarith
    · have hlog_S := log2_le_of_le_linear (by omega : plainComplexitySet S ≤ 1 * n + c_len)
      have hnat : plainComplexity x ≤
          plainComplexitySet S + plainComplexityCond x (encodeFinset S) +
            2 * Nat.log2 (n + 2) + c₀_base := by
        have h := hsub_cond (encodeFinset S) x; rw [← plainComplexitySet_def] at h; omega
      have hreal := cast_le_add_logb hnat
      rw [randDeficiency_def, optDeficiency_def]; push_cast at hreal; linarith
  have hlog_nn := logb_add_two_nonneg n
  refine ⟨by push_cast; linarith, S ∩ stringsOfLength n,
    Finset.mem_inter.mpr ⟨hxS, mem_stringsOfLength.mpr hxlen⟩,
    Finset.inter_subset_right, ?_, ?_⟩
  · have := hint n S
    have := Nat.mul_le_mul_right (Nat.log2 (n + 2)) (by decide : 2 ≤ 4)
    omega
  · have hrd_S := hrd n x hxlen S hxS; push_cast; linarith

/-- **Monotone-hull epigraph correspondence between Kolmogorov's structure function and
stochasticity** (`arXiv:2303.13185v2`, Section 4, lines 591–614): there exist uniform constants
`c₁ c₀ : ℕ` such that for every `n : ℕ`, every `n`-bit string `x`, and every `(k, Δ) : ℕ × ℝ`:
1. if some finite set `S` containing `x` has `plainComplexitySet S ≤ k` and
   `randDeficiency x S ≤ Δ`, then some `k₀ ≤ k + c₁ * Nat.log2 (n + 2) + c₀` satisfies
   `(k₀ : EReal) + structureFn x k₀ ≤ ((plainComplexity x : ℝ) + (Δ + c₁ * log₂(n + 2) + c₀))`;
2. conversely, if some `k₀ ≤ k` satisfies
   `(k₀ : EReal) + structureFn x k₀ ≤ ((plainComplexity x : ℝ) + Δ : EReal)`, then some
   `S' ⊆ stringsOfLength n` containing `x` has
   `plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀` and
   `randDeficiency x S' ≤ Δ + c₁ * log₂(n + 2) + c₀`. -/
theorem vereshchagin_vitanyi_epigraph_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (Δ : ℝ),
        ((∃ S : Finset (List Bool),
            x ∈ S ∧ plainComplexitySet S ≤ k ∧ randDeficiency x S ≤ Δ) →
          ∃ k₀ ≤ k + c₁ * Nat.log2 (n + 2) + c₀,
            (k₀ : EReal) + structureFn x k₀ ≤
              (((plainComplexity x : ℝ) +
                (Δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) : ℝ) : EReal)) ∧
        ((∃ k₀ ≤ k,
            (k₀ : EReal) + structureFn x k₀ ≤ (((plainComplexity x : ℝ) + Δ : ℝ) : EReal)) →
          ∃ S' : Finset (List Bool),
            x ∈ S' ∧ S' ⊆ stringsOfLength n ∧
            plainComplexitySet S' ≤ k + c₁ * Nat.log2 (n + 2) + c₀ ∧
            randDeficiency x S' ≤ Δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) := by
  obtain ⟨u₁, u₀, hvv⟩ := vereshchagin_vitanyi_model_selection_of_le
  obtain ⟨v₁, v₀, hconv⟩ := vereshchagin_vitanyi_converse
  refine ⟨u₁ + v₁, u₀ + v₀, fun n x hxlen k Δ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨S, hxS, hSk, hrd⟩
    obtain ⟨S', hxS', -, hS'k, hopt⟩ := hvv n k Δ x hxlen S hxS hSk hrd
    have hm₁ := Nat.mul_le_mul_right (Nat.log2 (n + 2)) (Nat.le_add_right u₁ v₁)
    refine ⟨plainComplexitySet S', by omega, ?_⟩
    have hstr : structureFn x (plainComplexitySet S') ≤ ((Real.logb 2 S'.card : ℝ) : EReal) :=
      structureFn_le_of_mem hxS' le_rfl
    have hsum : ((plainComplexitySet S' : ℕ) : EReal) + structureFn x (plainComplexitySet S') ≤
        (((plainComplexitySet S' : ℝ) + Real.logb 2 S'.card : ℝ) : EReal) := by
      rw [show ((plainComplexitySet S' : ℕ) : EReal) = ((plainComplexitySet S' : ℝ) : EReal)
        by rfl, EReal.coe_add]
      exact add_le_add_right hstr _
    refine hsum.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hvl := mul_nonneg (Nat.cast_nonneg v₁) (logb_add_two_nonneg n)
    rw [optDeficiency_def] at hopt; push_cast; linarith
  · rintro ⟨k₀, hk₀_le, hk₀_str⟩
    have hfin : structureFn x k₀ ≠ ⊤ := fun htop ↦ by
      rw [show (k₀ : EReal) = ((k₀ : ℝ) : EReal) by rfl, htop, EReal.coe_add_top,
        top_le_iff] at hk₀_str
      exact EReal.coe_ne_top _ hk₀_str
    obtain ⟨S, hxS, hSk₀, heq⟩ := exists_mem_eq_structureFn hfin
    rw [show (k₀ : EReal) = ((k₀ : ℝ) : EReal) by rfl, heq, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hk₀_str
    have hSk₀_real : (plainComplexitySet S : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hSk₀
    have hopt_le : optDeficiency x S ≤ Δ := by rw [optDeficiency_def]; linarith
    obtain ⟨-, S', hxS', hsub', hcomp', hrd'⟩ := hconv n x hxlen S hxS
    have hm₁ := Nat.mul_le_mul_right (Nat.log2 (n + 2)) (Nat.le_add_left v₁ u₁)
    have hul := mul_nonneg (Nat.cast_nonneg u₁) (logb_add_two_nonneg n)
    refine ⟨S', hxS', hsub', by omega, ?_⟩
    push_cast; linarith

end VereshchaginVitanyiTheorems

end Papers.arxiv_2303_13185

end

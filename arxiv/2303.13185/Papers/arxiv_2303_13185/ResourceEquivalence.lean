module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v2), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.BusyBeaverBlum
public import Papers.arxiv_2303_13185.ResourceBounded
public import Papers.arxiv_2303_13185.StructureFunction

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import TauCeti.Computability.Primrec.List

/-!
# Section 4: Equivalence Between Resource-Bounded Complexity and Structure Functions

Formalization of the equivalence between Approach 1 (*Resource-bounded complexity*,
$k \mapsto C^{B(k)}(x) - C(x)$) and Approach 2 (*Structure function / optimality deficiency*,
$k \mapsto \min_{C(S) \le k} \delta(x \mid S)$) from Section 4 (*Равносильность трёх подходов*,
lines 577–614, 635) and Endnote 13 (lines 611–612, Gács–Tromp–Vitányi sublevel tail enumeration)
of Alexey Semenov, Alexander Shen, and Nikolay Vereshchagin, *Kolmogorov's Last Discovery?
(Kolmogorov and algorithmic statistics)* (`arXiv:2303.13185v2`), under standard Lean axioms:

- **Two-part finite-set model $\implies$ fast `busyBeaver`-bounded decompression**: for every
  $n$-bit string `x`, budget `k`, and finite model `S` containing `x` with `C(S) ≤ k`, intersecting
  `S` with `stringsOfLength n` and batch-bounding halting times over all $2^r$ padded indices yields
  `C^{B(k + O(\log n))}(x) ≤ C(S) + ⌈\log_2 |S|⌉ + O(\log n)`
  (`Papers.«arxiv-2303.13185».plainComplexityBounded_busyBeaver_le_of_finset`), together with its
  real-valued deficiency corollary
  (`Papers.«arxiv-2303.13185».exists_plainComplexityBounded_busyBeaver_le_of_finset`) and
  `plainDepth` bound (`Papers.«arxiv-2303.13185».plainDepth_busyBeaver_le_of_finset`).
- **Gács–Tromp–Vitányi sublevel tail enumeration (Endnote 13)**: canonical duplicate-free stage
  enumeration `Papers.«arxiv-2303.13185».plainSublevelEnum` of $\{z \mid C(z) \le m\}$ and tail
  count `Papers.«arxiv-2303.13185».plainSublevelTail`, constructing for any $C(x) \le m \le n$ with
  tail scale $s = \lfloor \log_2 N_{\mathrm{after}}(m, x) \rfloor$ a finite model
  $S \subseteq \{0, 1\}^n$ of complexity at most $(m - s) + O(\log n)$ and cardinality at most $2^s$
  (`Papers.«arxiv-2303.13185».exists_finset_of_plainSublevelTail`), paired with the Busy-Beaver
  tail bound $m - s \le k + O(\log m)$ whenever $C^{B(k)}(x) \le m$
  (`Papers.«arxiv-2303.13185».sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver`).
- **Fast `busyBeaver`-bounded program $\implies$ two-part finite-set model (`[2017abst]`)**:
  whenever $C^{B(k)}(x) \le m$ for an $n$-bit string `x`, there exists $S \subseteq \{0, 1\}^n$
  containing `x` with $C(S) \le k + O(\log n)$ and $\delta(x \mid S) \le m - C(x) + O(\log n)$
  (`Papers.«arxiv-2303.13185».exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver`),
  yielding the two-way $O(\log n)$ upper-graph equivalence for optimality deficiency
  (`Papers.«arxiv-2303.13185».exists_resource_optDeficiency_upperGraph_equiv`), the corresponding
  monotone-hull ($j \le k + O(\log n)$) epigraph correspondence for Kolmogorov's structure functions
  (`Papers.«arxiv-2303.13185».exists_resource_structureFn_upperGraph_equiv`), and
  coordinate-inversion duality between `Papers.«arxiv-2303.13185».bennettDepth` and
  `Papers.«arxiv-2303.13185».setSophistication`
  (`Papers.«arxiv-2303.13185».bennettDepth_le_busyBeaver_setSophistication`,
  `Papers.«arxiv-2303.13185».setSophistication_le_of_bennettDepth_le_busyBeaver`).

## Main declarations

- `Papers.«arxiv-2303.13185».plainComplexityBounded_busyBeaver_le_of_finset`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_busyBeaver_le_of_finset`,
  `Papers.«arxiv-2303.13185».plainDepth_busyBeaver_le_of_finset`.
- `Papers.«arxiv-2303.13185».plainSublevelEnum`,
  `Papers.«arxiv-2303.13185».mem_plainSublevelEnum_iff`,
  `Papers.«arxiv-2303.13185».length_plainSublevelEnum`,
  `Papers.«arxiv-2303.13185».plainSublevelTail`,
  `Papers.«arxiv-2303.13185».exists_finset_of_plainSublevelTail`,
  `Papers.«arxiv-2303.13185».sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver`.
- `Papers.«arxiv-2303.13185».exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver`,
  `Papers.«arxiv-2303.13185».exists_resource_optDeficiency_upperGraph_equiv`,
  `Papers.«arxiv-2303.13185».exists_resource_structureFn_upperGraph_equiv`,
  `Papers.«arxiv-2303.13185».bennettDepth_le_busyBeaver_setSophistication`,
  `Papers.«arxiv-2303.13185».setSophistication_le_of_bennettDepth_le_busyBeaver`.

## Source correspondence

Corresponds to `kolmogorov-algorithmic-statistics.tex`
(Section 4, `\section{Равносильность трёх подходов}`, lines 577–614, 635, and Endnote 13,
lines 611–612):
- Lines 584–614, 635:
  `Papers.«arxiv-2303.13185».plainComplexityBounded_busyBeaver_le_of_finset`,
  `Papers.«arxiv-2303.13185».exists_plainComplexityBounded_busyBeaver_le_of_finset`,
  `Papers.«arxiv-2303.13185».plainDepth_busyBeaver_le_of_finset`,
  `Papers.«arxiv-2303.13185».exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver`,
  `Papers.«arxiv-2303.13185».exists_resource_optDeficiency_upperGraph_equiv`,
  `Papers.«arxiv-2303.13185».exists_resource_structureFn_upperGraph_equiv`.
- Lines 589 & 596: `Papers.«arxiv-2303.13185».bennettDepth_le_busyBeaver_setSophistication`,
  `Papers.«arxiv-2303.13185».setSophistication_le_of_bennettDepth_le_busyBeaver`.
- Endnote 13 (lines 611–612): `Papers.«arxiv-2303.13185».plainSublevelEnum`,
  `Papers.«arxiv-2303.13185».plainSublevelTail`,
  `Papers.«arxiv-2303.13185».exists_finset_of_plainSublevelTail`,
  `Papers.«arxiv-2303.13185».sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability Encodable Denumerable

/-! ### 1. Logarithmic Calibration and Level-Intersection Helpers -/

section Preliminaries

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma length_bits_le_log2_add_two_succ {k n : ℕ} (hkn : k ≤ n) :
    k.bits.length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := length_bits_le_log2_add_one k
  have h2 := log2_mono (hkn.trans (Nat.le_add_right n 2))
  omega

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

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma logb_two_add_two_nonneg (n : ℕ) : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma rfind_some_dom {P : ℕ → Bool} {n : ℕ} (hn : P n = true) :
    (Nat.rfind fun k ↦ Part.some (P k)).Dom :=
  Nat.rfind_dom.mpr ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ ↦ trivial⟩

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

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
  have hsort : finsetSortedList L.toFinset = L := by
    rw [finsetSortedList_def]
    exact (List.toFinset_sort (· ≤ ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt)
  rw [encodeFinset_def, hsort]

private lemma plainComplexitySet_inter_stringsOfLength_le :
    ∃ c : ℕ, ∀ (n : ℕ) (S : Finset (List Bool)),
      plainComplexitySet (S ∩ stringsOfLength n) ≤
        plainComplexitySet S + 2 * Nat.log2 (n + 2) + c := by
  have hrel : PrimrecRel (fun (z : List Bool) (n : ℕ) ↦ z.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  have hfilt : Primrec (fun nL : ℕ × List (List Bool) ↦
      encodeSortedList (nL.2.filter fun z ↦ decide (z.length = nL.1))) :=
    primrec_encodeSortedList.comp
      ((hrel.listFilter.comp Primrec.snd Primrec.fst).of_eq fun _ ↦ rfl)
  have hcomb : Primrec (fun nu : ℕ × List Bool ↦
      (decodeSortedList nu.2).map fun L ↦
        encodeSortedList (L.filter fun z ↦ decide (z.length = nu.1))) :=
    Primrec.option_map (primrec_decodeSortedList.comp Primrec.snd)
      (hfilt.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (Part.ofOption (unpairStrings p)).bind fun nr ↦
      (univPlainMachine nr.2 []).bind fun u ↦ Part.ofOption
        ((decodeSortedList u).map fun L ↦
          encodeSortedList (L.filter fun z ↦ decide (z.length = ofBits nr.1)))
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hM : IsPlainMachine M := by
    have hp : Partrec (fun py : List Bool × List Bool ↦ Part.ofOption (unpairStrings py.1)) :=
      (primrec_unpairStrings.comp Primrec.fst).to_comp.ofOption
    have hu : Partrec (fun b : (List Bool × List Bool) × (List Bool × List Bool) ↦
        univPlainMachine b.2.2 []) :=
      Partrec₂.comp hU (Primrec.snd.comp Primrec.snd).to_comp (Computable.const [])
    have hc : Primrec (fun d : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
        (decodeSortedList d.2).map fun L ↦
          encodeSortedList (L.filter fun z ↦ decide (z.length = ofBits d.1.2.1))) :=
      hcomb.comp ((primrec_ofBits.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        Primrec.snd)
    exact isPlainMachine_iff.mpr (Partrec.bind hp (Partrec.bind hu hc.to_comp.ofOption.to₂).to₂)
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨cM + 3, fun n S ↦ ?_⟩
  set q := minPlainProg (encodeFinset S) []
  set p := pairStrings n.bits q
  set L' := (finsetSortedList S).filter fun z ↦ decide (z.length = n)
  have htoFin : L'.toFinset = S ∩ stringsOfLength n := by
    ext z; simp [L', mem_stringsOfLength]
  have henc : encodeSortedList L' = encodeFinset (S ∩ stringsOfLength n) := by
    rw [← htoFin, encodeFinset_toFinset_of_pairwise
      ((pairwise_lt_finsetSortedList S).sublist List.filter_sublist)]
  have hmem : encodeFinset (S ∩ stringsOfLength n) ∈ M p [] := by
    simp only [M, p, unpairStrings_pairStrings, Part.coe_some, Part.bind_some, Part.mem_bind_iff,
      Part.mem_ofOption, ofBits_bits]
    exact ⟨encodeFinset S, mem_univPlainMachine_minPlainProg _ [], Option.mem_def.mpr <| by
      rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S),
        Option.map_some, henc]⟩
  have hle := hcM p (encodeFinset (S ∩ stringsOfLength n)) hmem
  simp only [p, length_pairStrings, q, length_minPlainProg, plainComplexityCond_nil] at hle
  rw [← plainComplexitySet_def, ← plainComplexitySet_def] at hle
  have := length_bits_le_log2_add_two_succ (le_refl n)
  omega

end Preliminaries

/-! ### 2. Direction 1: Finite-Set Two-Part Model to Fast `busyBeaver`-Bounded Program -/

section FinsetToResourceBounded

private def parseIdxProg (u : List Bool) : Option (ℕ × List Bool) :=
  match unpairStrings u with
  | none => none
  | some (rb, rest) =>
    let r := ofBits rb
    if r ≤ rest.length then some (ofBits (rest.take r), rest.drop r) else none

private lemma parseIdxProg_pairStrings (rb : List Bool) (j : ℕ) (q : List Bool) :
    parseIdxProg (pairStrings rb (padBits (ofBits rb) j ++ q)) =
      some (j % 2 ^ ofBits rb, q) := by
  have hlen : (padBits (ofBits rb) j).length = ofBits rb := length_padBits _ _
  simp only [parseIdxProg, unpairStrings_pairStrings, List.length_append, hlen,
    Nat.le_add_right, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen, ofBits_padBits]

private lemma primrec_parseIdxProg : Primrec parseIdxProg := by
  have hr : Primrec (fun b : List Bool × List Bool ↦ ofBits b.1) := primrec_ofBits.comp Primrec.fst
  have hcond : PrimrecPred (fun b : List Bool × List Bool ↦ ofBits b.1 ≤ b.2.length) :=
    Primrec.nat_le.comp hr (Primrec.list_length.comp Primrec.snd)
  have hval : Primrec (fun b : List Bool × List Bool ↦
      (ofBits (b.2.take (ofBits b.1)), b.2.drop (ofBits b.1))) :=
    (primrec_ofBits.comp (Primrec.list_take.comp hr Primrec.snd)).pair
      (Primrec.list_drop.comp hr Primrec.snd)
  refine ((Primrec.option_bind₁
    (Primrec.ite hcond (Primrec.option_some.comp hval) (Primrec.const none))).comp
    primrec_unpairStrings).of_eq fun u ↦ ?_
  rcases h : unpairStrings u with _ | ⟨rb, rest⟩ <;> simp [parseIdxProg, h]

private def twoPartFastMachine (u _ : List Bool) : Part (List Bool) :=
  (Part.ofOption (parseIdxProg u)).bind fun jq ↦
    (univPlainMachine jq.2 []).map fun v ↦ ((decodeSortedList v).getD []).getD jq.1 []

private lemma isPlainMachine_twoPartFastMachine : IsPlainMachine twoPartFastMachine := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hp : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (parseIdxProg uy.1)) :=
    (primrec_parseIdxProg.comp Primrec.fst).to_comp.ofOption
  have hev : Partrec (fun b : (List Bool × List Bool) × (ℕ × List Bool) ↦
      univPlainMachine b.2.2 []) :=
    Partrec₂.comp hU (Primrec.snd.comp Primrec.snd).to_comp (Computable.const [])
  have hget : Primrec (fun d : ((List Bool × List Bool) × (ℕ × List Bool)) × List Bool ↦
      ((decodeSortedList d.2).getD []).getD d.1.2.1 []) :=
    (Primrec.list_getD ([] : List Bool)).comp
      (Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
        (Primrec.const ([] : List (List Bool))))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  exact isPlainMachine_iff.mpr (Partrec.bind hp (Partrec.map hev hget.to_comp.to₂).to₂)

private def mkFastProg (c : Nat.Partrec.Code) (rb : List Bool) (j : ℕ) (q : List Bool) :
    List Bool :=
  true :: encodeWithIndex (Encodable.encode c) (pairStrings rb (padBits (ofBits rb) j ++ q))

private lemma primrec_mkFastProg (c : Nat.Partrec.Code) :
    Primrec (fun a : (List Bool × ℕ) × List Bool ↦ mkFastProg c a.1.1 a.1.2 a.2) := by
  have hrb := Primrec.fst.comp (Primrec.fst (α := List Bool × ℕ) (β := List Bool))
  have hj := Primrec.snd.comp (Primrec.fst (α := List Bool × ℕ) (β := List Bool))
  have hpad := primrec_padBits.comp (primrec_ofBits.comp hrb) hj
  have hpair := primrec_pairStrings.comp (hrb.pair (Primrec.list_append.comp hpad Primrec.snd))
  exact Primrec.list_cons.comp (Primrec.const true)
    (primrec_encodeWithIndex.comp ((Primrec.const (Encodable.encode c)).pair hpair))

private lemma mem_univPlainMachine_mkFastProg {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = twoPartFastMachine) (rb : List Bool) (j : ℕ) {q v : List Bool}
    (hv : v ∈ univPlainMachine q []) :
    ((decodeSortedList v).getD []).getD (j % 2 ^ ofBits rb) [] ∈
      univPlainMachine (mkFastProg c rb j q) [] := by
  simp only [mkFastProg, univPlainMachine_true_cons, rawUnivPlain_encodeWithIndex, ofNat_encode,
    hc, twoPartFastMachine, parseIdxProg_pairStrings, Part.coe_some, Part.bind_some,
    Part.mem_map_iff]
  exact ⟨v, hv, rfl⟩

private def allFastHaltedAt (c : Nat.Partrec.Code) (rb q : List Bool) (t : ℕ) : Bool :=
  (List.range (2 ^ ofBits rb)).all fun j ↦ (univPlainStep (mkFastProg c rb j q) [] t).isSome

private lemma primrec_allFastHaltedAt (c : Nat.Partrec.Code) :
    Primrec (fun a : (List Bool × List Bool) × ℕ ↦ allFastHaltedAt c a.1.1 a.1.2 a.2) := by
  have hprog : Primrec (fun b : ℕ × ((List Bool × List Bool) × ℕ) ↦
      mkFastProg c b.2.1.1 b.1 b.2.1.2) :=
    (primrec_mkFastProg c).comp
      (((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair Primrec.fst).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hstep : Primrec (fun b : ℕ × ((List Bool × List Bool) × ℕ) ↦
      (univPlainStep (mkFastProg c b.2.1.1 b.1 b.2.1.2) [] b.2.2).isSome) :=
    Primrec.option_isSome.comp (primrec_univPlainStep.comp
      ((hprog.pair (Primrec.const ([] : List Bool))).pair (Primrec.snd.comp Primrec.snd)))
  have hR : PrimrecRel (fun (j : ℕ) (a : (List Bool × List Bool) × ℕ) ↦
      (univPlainStep (mkFastProg c a.1.1 j a.1.2) [] a.2).isSome = true) :=
    Primrec.eq.comp hstep (Primrec.const true)
  have hrange : Primrec (fun a : (List Bool × List Bool) × ℕ ↦ List.range (2 ^ ofBits a.1.1)) :=
    Primrec.list_range.comp (primrec_two_pow.comp (primrec_ofBits.comp
      (Primrec.fst.comp Primrec.fst)))
  refine (((PrimrecRel.forall_mem_list hR).comp hrange Primrec.id).of_eq fun _ ↦ Iff.rfl).decide
    |>.of_eq fun ⟨⟨rb, q⟩, t⟩ ↦ ?_
  rw [Bool.eq_iff_iff]; simp [allFastHaltedAt]

private lemma exists_allFastHaltedAt {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = twoPartFastMachine) (rb : List Bool) {q v : List Bool}
    (hv : v ∈ univPlainMachine q []) :
    ∃ t : ℕ, allFastHaltedAt c rb q t = true := by
  have hdom (j : ℕ) : (univPlainMachine (mkFastProg c rb j q) []).Dom :=
    (mem_univPlainMachine_mkFastProg hc rb j hv).fst
  refine ⟨(Finset.range (2 ^ ofBits rb)).sup fun j ↦ minUnivStep (mkFastProg c rb j q) (hdom j),
    ?_⟩
  simp only [allFastHaltedAt, List.all_eq_true, List.mem_range]
  intro j hj
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (isSome_univPlainStep_minUnivStep (mkFastProg c rb j q) (hdom j))
  exact Option.isSome_iff_exists.mpr ⟨z, univPlainStep_mono
    (Finset.le_sup (f := fun i ↦ minUnivStep (mkFastProg c rb i q) (hdom i))
      (Finset.mem_range.mpr hj)) hz⟩

private def fastBatchTimeMachine (c : Nat.Partrec.Code) (u _ : List Bool) : Part (List Bool) :=
  (Part.ofOption (unpairStrings u)).bind fun rbq ↦
    (Nat.rfind fun t ↦ Part.some (allFastHaltedAt c rbq.1 rbq.2 t)).map natAsString

private lemma isPlainMachine_fastBatchTimeMachine (c : Nat.Partrec.Code) :
    IsPlainMachine (fastBatchTimeMachine c) := by
  have hp : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (unpairStrings uy.1)) :=
    (primrec_unpairStrings.comp Primrec.fst).to_comp.ofOption
  have hall : Primrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × ℕ ↦
      allFastHaltedAt c b.1.2.1 b.1.2.2 b.2) :=
    (primrec_allFastHaltedAt c).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact isPlainMachine_iff.mpr (Partrec.bind hp
    ((Partrec.rfind hall.to_comp.partrec.to₂).map
      (computable_natAsString.comp Computable.snd).to₂).to₂)

/-- Two-part finite-set model $\implies$ fast `busyBeaver`-bounded decompression: uniform constants
`c₁ c₀ : ℕ` satisfy that for every `n : ℕ`, `x : List Bool` of length `n`, budget `k : ℕ`, and
`S : Finset (List Bool)` with `x ∈ S` and `plainComplexitySet S ≤ k`,
`plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x` is at most
`plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀`. -/
theorem plainComplexityBounded_busyBeaver_le_of_finset :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (S : Finset (List Bool)), x ∈ S → plainComplexitySet S ≤ k →
        plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤
          ((plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀ : ℕ) : ℕ∞) := by
  obtain ⟨c_int, hc_int⟩ := plainComplexitySet_inter_stringsOfLength_le
  obtain ⟨c_fast, hc_fast⟩ := exists_evalPlainCode_eq isPlainMachine_twoPartFastMachine
  obtain ⟨c_time, hc_time⟩ := plainComplexity_le_of_isPlainMachine
    (isPlainMachine_fastBatchTimeMachine c_fast)
  refine ⟨4, c_int + max (encode c_fast + 5) (c_time + 3), fun n x hxlen k S hxS hSk ↦ ?_⟩
  set S₀ := S ∩ stringsOfLength n
  have hxS₀ : x ∈ S₀ := Finset.mem_inter.mpr ⟨hxS, mem_stringsOfLength.mpr hxlen⟩
  have hS₀_comp : plainComplexitySet S₀ ≤ plainComplexitySet S + 2 * Nat.log2 (n + 2) + c_int :=
    hc_int n S
  set r := Nat.clog 2 S₀.card
  have hr_le_S : r ≤ Nat.clog 2 S.card :=
    Nat.clog_mono_right 2 (Finset.card_le_card Finset.inter_subset_left)
  have hr_le_n : r ≤ n := by
    have hcard_n : S₀.card ≤ 2 ^ n :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_stringsOfLength n)
    simpa [Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard_n
  set idx := (finsetSortedList S₀).idxOf x
  have hidx_len : idx < (finsetSortedList S₀).length :=
    List.idxOf_lt_length_of_mem (mem_finsetSortedList.mpr hxS₀)
  have hidx_pow : idx < 2 ^ r := by
    have hidx_card : idx < S₀.card := by rwa [length_finsetSortedList] at hidx_len
    exact lt_of_lt_of_le hidx_card (Nat.le_pow_clog (by decide : 1 < 2) S₀.card)
  set q₀ := minPlainProg (encodeFinset S₀) []
  have hq₀_mem := mem_univPlainMachine_minPlainProg (encodeFinset S₀) []
  set P := mkFastProg c_fast r.bits idx q₀
  have hx_P : x ∈ univPlainMachine P [] := by
    have hm := mem_univPlainMachine_mkFastProg hc_fast r.bits idx hq₀_mem
    have hmod : idx % 2 ^ ofBits r.bits = idx := by
      rw [ofBits_bits]; exact Nat.mod_eq_of_lt hidx_pow
    have hdec : ((decodeSortedList (encodeFinset S₀)).getD []).getD idx [] = x := by
      rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S₀),
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_len,
        Option.getD_some, List.getElem_idxOf hidx_len]
    rwa [hmod, hdec] at hm
  obtain ⟨t_all, ht_all⟩ := exists_allFastHaltedAt hc_fast r.bits hq₀_mem
  have hrf_dom := rfind_some_dom ht_all
  set T_rf := (Nat.rfind fun t ↦ Part.some (allFastHaltedAt c_fast r.bits q₀ t)).get hrf_dom
  have hT_rf_mem := Part.get_mem hrf_dom
  have hall_T : allFastHaltedAt c_fast r.bits q₀ T_rf = true :=
    (Part.mem_some_iff.mp (Nat.mem_rfind.mp hT_rf_mem).1).symm
  have hx_step_T : x ∈ univPlainStep P [] T_rf := by
    simp only [allFastHaltedAt, List.all_eq_true, List.mem_range, ofBits_bits] at hall_T
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hall_T idx hidx_pow)
    exact Part.mem_unique (mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨T_rf, hz⟩) hx_P ▸ hz
  set c₀ := c_int + max (encode c_fast + 5) (c_time + 3)
  have hrb_bits := length_bits_le_log2_add_two_succ hr_le_n
  have hhq₀_len : q₀.length = plainComplexitySet S₀ := by
    simp [q₀, length_minPlainProg, plainComplexitySet_def]
  have hT_comp : plainComplexityNat T_rf ≤ k + 4 * Nat.log2 (n + 2) + c₀ := by
    have hmem_time : natAsString T_rf ∈ fastBatchTimeMachine c_fast (pairStrings r.bits q₀) [] := by
      simp only [fastBatchTimeMachine, unpairStrings_pairStrings, Part.coe_some, Part.bind_some,
        Part.mem_map_iff]
      exact ⟨T_rf, hT_rf_mem, rfl⟩
    have hle_time := hc_time (pairStrings r.bits q₀) (natAsString T_rf) hmem_time
    rw [← plainComplexityNat_def, length_pairStrings, hhq₀_len] at hle_time
    have hc_r : c_time + 3 ≤ max (encode c_fast + 5) (c_time + 3) := le_max_right _ _
    dsimp only [c₀]
    omega
  have hx_step_bb : x ∈ univPlainStep P [] (busyBeaver (k + 4 * Nat.log2 (n + 2) + c₀)) :=
    univPlainStep_mono (le_busyBeaver_of_plainComplexityNat_le hT_comp) hx_step_T
  have hP_len : P.length ≤
      plainComplexitySet S + Nat.clog 2 S.card + 4 * Nat.log2 (n + 2) + c₀ := by
    simp only [P, mkFastProg, List.length_cons, length_encodeWithIndex, length_pairStrings,
      List.length_append, length_padBits, ofBits_bits, hhq₀_len]
    have hc_l : encode c_fast + 5 ≤ max (encode c_fast + 5) (c_time + 3) := le_max_left _ _
    dsimp only [c₀]
    omega
  exact (plainComplexityBounded_le_of_mem hx_step_bb).trans (Nat.cast_le.mpr hP_len)

/-- Real-valued optimality-deficiency corollary of
`Papers.«arxiv-2303.13185».plainComplexityBounded_busyBeaver_le_of_finset`: for every $n$-bit string
`x`, budget `k`, and finite model `S` with `x ∈ S` and `plainComplexitySet S ≤ k`, some `m : ℕ`
bounds `plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x` and satisfies
`(m : ℝ) - (plainComplexity x : ℝ) ≤ optDeficiency x S + c₁ * log₂(n + 2) + c₀`. -/
theorem exists_plainComplexityBounded_busyBeaver_le_of_finset :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (S : Finset (List Bool)), x ∈ S → plainComplexitySet S ≤ k →
        ∃ m : ℕ,
          plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤ (m : ℕ∞) ∧
          (m : ℝ) - (plainComplexity x : ℝ) ≤
            optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c₁, c₀, hc⟩ := plainComplexityBounded_busyBeaver_le_of_finset
  refine ⟨c₁, c₀ + 1, fun n x hxlen k S hxS hSk ↦ ?_⟩
  set m := plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀
  refine ⟨m, (antitone_plainComplexityBounded_busyBeaver x (by omega)).trans
    (hc n x hxlen k S hxS hSk), ?_⟩
  have hclog := nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hxS⟩)
  have hlog : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg c₁)
  rw [optDeficiency_def]; dsimp only [m]; push_cast; linarith

/-- Computational depth bound induced by a two-part finite-set model: for `x` of length `n` and
`S` with `x ∈ S` and `plainComplexitySet S ≤ k`, `plainDepth` at
`busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)` is bounded by
`plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀ - plainComplexity x`. -/
theorem plainDepth_busyBeaver_le_of_finset :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (S : Finset (List Bool)), x ∈ S → plainComplexitySet S ≤ k →
        plainDepth (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤
          ((plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀ -
            plainComplexity x : ℕ) : ℕ∞) := by
  obtain ⟨c₁, c₀, hc⟩ := plainComplexityBounded_busyBeaver_le_of_finset
  refine ⟨c₁, c₀, fun n x hxlen k S hxS hSk ↦ ?_⟩
  rw [plainDepth_def, ENat.natCast_sub]
  exact tsub_le_tsub_right (hc n x hxlen k S hxS hSk) (plainComplexity x : ℕ∞)

end FinsetToResourceBounded

/-! ### 3. Gács–Tromp–Vitányi Sublevel Tail Enumeration (Endnote 13) -/

section SublevelTailEnumeration

private lemma primrecRel_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (b : α) ↦ b ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private def stageSublevelWord (m σ : ℕ) : Option (List Bool) :=
  if (stageProg σ).length ≤ m then univPlainStep (stageProg σ) [] σ.unpair.1 else none

private lemma primrec_stageSublevelWord : Primrec₂ stageSublevelWord := by
  have hprog : Primrec (fun mσ : ℕ × ℕ ↦ stageProg mσ.2) := primrec_stageProg.comp Primrec.snd
  have hcond : PrimrecPred (fun mσ : ℕ × ℕ ↦ (stageProg mσ.2).length ≤ mσ.1) :=
    Primrec.nat_le.comp (Primrec.list_length.comp hprog) Primrec.fst
  have hstep : Primrec (fun mσ : ℕ × ℕ ↦ univPlainStep (stageProg mσ.2) [] mσ.2.unpair.1) :=
    primrec_univPlainStep.comp
      ((hprog.pair (Primrec.const ([] : List Bool))).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  exact Primrec.ite hcond hstep (Primrec.const none)

private lemma plainComplexity_le_of_stageSublevelWord {m σ : ℕ} {z : List Bool}
    (h : stageSublevelWord m σ = some z) : plainComplexity z ≤ m := by
  simp only [stageSublevelWord] at h
  split_ifs at h with hlen
  exact (plainComplexity_le (mem_univPlainMachine_iff_exists_univPlainStep.mpr ⟨_, h⟩)).trans hlen

private lemma stageSublevelWord_pair_encode {m t : ℕ} {p x : List Bool} (hp : p.length ≤ m)
    (hx : x ∈ univPlainStep p [] t) :
    stageSublevelWord m (Nat.pair t (Encodable.encode p)) = some x := by
  simp only [stageSublevelWord, stageProg_pair_encode, Nat.unpair_pair, hp, ↓reduceIte]
  exact hx

private lemma exists_stageSublevelWord_of_plainComplexity_le {z : List Bool} {m : ℕ}
    (h : plainComplexity z ≤ m) : ∃ σ : ℕ, stageSublevelWord m σ = some z := by
  obtain ⟨p, hp, hmem⟩ := plainComplexity_le_iff.mp h
  obtain ⟨t, ht⟩ := mem_univPlainMachine_iff_exists_univPlainStep.mp hmem
  exact ⟨Nat.pair t (Encodable.encode p), stageSublevelWord_pair_encode hp ht⟩

private def sublevelWordsUpTo (m : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | N + 1 =>
    let L := sublevelWordsUpTo m N
    match stageSublevelWord m N with
    | none => L
    | some z => if z ∈ L then L else L ++ [z]

private lemma primrec_sublevelWordsUpTo : Primrec₂ sublevelWordsUpTo := by
  have ho : Primrec (fun p : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ stageSublevelWord p.1.1 p.2.1) :=
    primrec_stageSublevelWord.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hL : Primrec (fun p : (ℕ × ℕ) × (ℕ × List (List Bool)) ↦ p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hbranch : Primrec₂
      (fun (p : (ℕ × ℕ) × (ℕ × List (List Bool))) (z : List Bool) ↦
        if z ∈ p.2.2 then p.2.2 else p.2.2 ++ [z]) :=
    Primrec.ite (primrecRel_list_mem.comp (hL.comp Primrec.fst) Primrec.snd)
      (hL.comp Primrec.fst) (Primrec.list_concat.comp (hL.comp Primrec.fst) Primrec.snd)
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const [])
    (Primrec.option_casesOn ho hL hbranch).to₂).to₂.of_eq fun m N ↦ ?_
  induction N with
  | zero => rfl
  | succ N ih =>
    change Option.casesOn (stageSublevelWord m N) (Nat.rec [] _ N) _ = sublevelWordsUpTo m (N + 1)
    rw [ih]; simp only [sublevelWordsUpTo]; rcases stageSublevelWord m N <;> rfl

private lemma isPrefix_sublevelWordsUpTo {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    sublevelWordsUpTo m N₁ <+: sublevelWordsUpTo m N₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step n _ ih =>
    refine ih.trans ?_
    rcases hst : stageSublevelWord m n with _ | z <;> simp only [sublevelWordsUpTo, hst]
    · exact List.prefix_refl _
    · split_ifs <;> [exact List.prefix_refl _; exact List.prefix_append _ [z]]

private lemma nodup_sublevelWordsUpTo (m N : ℕ) : (sublevelWordsUpTo m N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rcases hst : stageSublevelWord m N with _ | z <;> simp only [sublevelWordsUpTo, hst]
    · exact ih
    · split_ifs with hmem
      · exact ih
      · exact List.nodup_append.mpr
          ⟨ih, List.nodup_singleton z, fun _ hu _ hv huv ↦ hmem (by subst huv; simp_all)⟩

private lemma mem_sublevelWordsUpTo_iff {m N : ℕ} {z : List Bool} :
    z ∈ sublevelWordsUpTo m N ↔ ∃ σ < N, stageSublevelWord m σ = some z := by
  induction N with
  | zero => simp [sublevelWordsUpTo]
  | succ N ih =>
    have hstep_iff : (∃ σ < N + 1, stageSublevelWord m σ = some z) ↔
        (∃ σ < N, stageSublevelWord m σ = some z) ∨ stageSublevelWord m N = some z := by
      refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hσ) with rfl | hlt
        · exact Or.inr h
        · exact Or.inl ⟨σ, hlt, h⟩
      · rintro (⟨σ, hσ, h⟩ | h)
        · exact ⟨σ, Nat.lt_succ_of_lt hσ, h⟩
        · exact ⟨N, Nat.lt_succ_self N, h⟩
    rw [hstep_iff, ← ih]
    rcases hst : stageSublevelWord m N with _ | w <;>
      simp only [sublevelWordsUpTo, hst, reduceCtorEq, or_false]
    split_ifs with hmem
    · simp only [Option.some.injEq, iff_self_or]; rintro rfl; exact hmem
    · simp [Option.some.injEq, eq_comm]

private lemma finite_plainComplexity_le (m : ℕ) : {z : List Bool | plainComplexity z ≤ m}.Finite :=
  (finite_plainComplexity_lt (m + 1)).subset fun _ hz ↦ Nat.lt_succ_of_le hz

private noncomputable def sublevelFinset (m : ℕ) : Finset (List Bool) :=
  (finite_plainComplexity_le m).toFinset

private lemma mem_sublevelFinset_iff {m : ℕ} {z : List Bool} :
    z ∈ sublevelFinset m ↔ plainComplexity z ≤ m :=
  (finite_plainComplexity_le m).mem_toFinset

private lemma card_sublevelFinset_lt (m : ℕ) : (sublevelFinset m).card < 2 ^ (m + 1) := by
  have : Finite {z : List Bool | plainComplexity z < m + 1} :=
    (finite_plainComplexity_lt (m + 1)).to_subtype
  let f : {z : List Bool // z ∈ sublevelFinset m} →
      {z : List Bool | plainComplexity z < m + 1} :=
    fun z ↦ ⟨z.1, Nat.lt_succ_of_le (mem_sublevelFinset_iff.mp z.2)⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext
    (congr_arg (Subtype.val : {z : List Bool | plainComplexity z < m + 1} → List Bool) h)
  have hle : Nat.card {z : List Bool // z ∈ sublevelFinset m} ≤ 2 ^ (m + 1) - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexity_lt (m + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  omega

private lemma sublevelWordsUpTo_toFinset_subset (m N : ℕ) :
    (sublevelWordsUpTo m N).toFinset ⊆ sublevelFinset m := by
  intro z hz
  rw [List.mem_toFinset, mem_sublevelWordsUpTo_iff] at hz
  rcases hz with ⟨σ, -, hσ⟩
  exact mem_sublevelFinset_iff.mpr (plainComplexity_le_of_stageSublevelWord hσ)

private lemma length_sublevelWordsUpTo_le (m N : ℕ) :
    (sublevelWordsUpTo m N).length ≤ (sublevelFinset m).card := by
  rw [← List.toFinset_card_of_nodup (nodup_sublevelWordsUpTo m N)]
  exact Finset.card_le_card (sublevelWordsUpTo_toFinset_subset m N)

private lemma exists_length_sublevelWordsUpTo_eq (m : ℕ) :
    ∃ N : ℕ, (sublevelWordsUpTo m N).length = (sublevelFinset m).card := by
  classical
  have hex : ∀ z ∈ sublevelFinset m, ∃ σ, stageSublevelWord m σ = some z :=
    fun z hz ↦ exists_stageSublevelWord_of_plainComplexity_le (mem_sublevelFinset_iff.mp hz)
  let stageOf (z : List Bool) : ℕ :=
    if hz : z ∈ sublevelFinset m then Classical.choose (hex z hz) + 1 else 0
  let N₀ := (sublevelFinset m).sup stageOf
  refine ⟨N₀, le_antisymm (length_sublevelWordsUpTo_le m N₀) ?_⟩
  rw [← List.toFinset_card_of_nodup (nodup_sublevelWordsUpTo m N₀)]
  refine Finset.card_le_card fun z hz ↦ ?_
  have hle : stageOf z ≤ N₀ := Finset.le_sup hz
  simp only [stageOf, hz, ↓reduceDIte] at hle
  exact List.mem_toFinset.mpr
    (mem_sublevelWordsUpTo_iff.mpr ⟨_, by omega, Classical.choose_spec (hex z hz)⟩)

/-- Canonical duplicate-free stage enumeration list of the plain-complexity sublevel set
`{z : List Bool | plainComplexity z ≤ m}`, listing binary words in order of first appearance
under dovetailing bounded evaluation `Papers.«arxiv-2303.13185».univPlainStep` over programs of
length `≤ m`. -/
noncomputable def plainSublevelEnum (m : ℕ) : List (List Bool) :=
  sublevelWordsUpTo m
    (@Nat.find (fun N ↦ (sublevelWordsUpTo m N).length = (sublevelFinset m).card)
      (Classical.decPred _) (exists_length_sublevelWordsUpTo_eq m))

private lemma length_plainSublevelEnum_eq_card (m : ℕ) :
    (plainSublevelEnum m).length = (sublevelFinset m).card :=
  @Nat.find_spec (fun N ↦ (sublevelWordsUpTo m N).length = (sublevelFinset m).card)
    (Classical.decPred _) (exists_length_sublevelWordsUpTo_eq m)

/-- `Papers.«arxiv-2303.13185».plainSublevelEnum m` contains no duplicate words. -/
theorem nodup_plainSublevelEnum (m : ℕ) : (plainSublevelEnum m).Nodup :=
  nodup_sublevelWordsUpTo m _

private lemma toFinset_plainSublevelEnum_eq (m : ℕ) :
    (plainSublevelEnum m).toFinset = sublevelFinset m :=
  Finset.eq_of_subset_of_card_le (sublevelWordsUpTo_toFinset_subset m _)
    (by rw [List.toFinset_card_of_nodup (nodup_plainSublevelEnum m),
          length_plainSublevelEnum_eq_card])

/-- A word `z` belongs to `Papers.«arxiv-2303.13185».plainSublevelEnum m` iff
`plainComplexity z ≤ m`. -/
@[simp, grind =]
theorem mem_plainSublevelEnum_iff {m : ℕ} {z : List Bool} :
    z ∈ plainSublevelEnum m ↔ plainComplexity z ≤ m := by
  rw [← List.mem_toFinset, toFinset_plainSublevelEnum_eq, mem_sublevelFinset_iff]

/-- The length of `Papers.«arxiv-2303.13185».plainSublevelEnum m` equals
`Nat.card {z : List Bool | plainComplexity z ≤ m}`. -/
@[simp, grind =]
theorem length_plainSublevelEnum (m : ℕ) :
    (plainSublevelEnum m).length = Nat.card {z : List Bool | plainComplexity z ≤ m} := by
  rw [length_plainSublevelEnum_eq_card]
  have heq : {z : List Bool // z ∈ sublevelFinset m} ≃ {z : List Bool | plainComplexity z ≤ m} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_sublevelFinset_iff
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For every `m : ℕ`, `(plainSublevelEnum m).length < 2 ^ (m + 1)`. -/
theorem length_plainSublevelEnum_lt (m : ℕ) : (plainSublevelEnum m).length < 2 ^ (m + 1) := by
  rw [length_plainSublevelEnum_eq_card]; exact card_sublevelFinset_lt m

private lemma isPrefix_sublevelWordsUpTo_plainSublevelEnum (m N : ℕ) :
    sublevelWordsUpTo m N <+: plainSublevelEnum m := by
  set N₀ := @Nat.find (fun K ↦ (sublevelWordsUpTo m K).length = (sublevelFinset m).card)
    (Classical.decPred _) (exists_length_sublevelWordsUpTo_eq m)
  change sublevelWordsUpTo m N <+: sublevelWordsUpTo m N₀
  rcases le_total N N₀ with hle | hge
  · exact isPrefix_sublevelWordsUpTo hle
  · rcases isPrefix_sublevelWordsUpTo (m := m) hge with ⟨R, hR⟩
    have hlen_le := length_sublevelWordsUpTo_le m N
    have hlen_eq : (sublevelWordsUpTo m N₀).length = (sublevelFinset m).card :=
      length_plainSublevelEnum_eq_card m
    rw [← hR, List.length_append, hlen_eq] at hlen_le
    have hR_nil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [← hR, hR_nil, List.append_nil]

private lemma eq_plainSublevelEnum_of_length_le {m N : ℕ}
    (h : (plainSublevelEnum m).length ≤ (sublevelWordsUpTo m N).length) :
    sublevelWordsUpTo m N = plainSublevelEnum m := by
  rcases isPrefix_sublevelWordsUpTo_plainSublevelEnum m N with ⟨R, hR⟩
  have hlen : (plainSublevelEnum m).length = (sublevelWordsUpTo m N).length + R.length := by
    rw [← hR, List.length_append]
  have hR_nil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [← hR, hR_nil, List.append_nil]

/-- Gács–Tromp–Vitányi tail count $N_{\mathrm{after}}(m, x)$: the number of words in
`Papers.«arxiv-2303.13185».plainSublevelEnum m` enumerated at or after `x` (equal to `0` when
`m < plainComplexity x`). -/
noncomputable def plainSublevelTail (m : ℕ) (x : List Bool) : ℕ :=
  (plainSublevelEnum m).length - (plainSublevelEnum m).idxOf x

lemma plainSublevelTail_def (m : ℕ) (x : List Bool) :
    plainSublevelTail m x = (plainSublevelEnum m).length - (plainSublevelEnum m).idxOf x := by rfl

/-- When `plainComplexity x ≤ m`, `0 < plainSublevelTail m x`. -/
theorem plainSublevelTail_pos {m : ℕ} {x : List Bool} (hx : plainComplexity x ≤ m) :
    0 < plainSublevelTail m x := by
  have hlt := List.idxOf_lt_length_of_mem (mem_plainSublevelEnum_iff.mpr hx)
  rw [plainSublevelTail_def]; omega

private lemma length_le_idxOf_of_notMem {L : List (List Bool)} {x : List Bool} (hx : x ∉ L) :
    L.length ≤ L.idxOf x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.mem_cons, not_or] at hx
    have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hx.1)
    simp only [List.idxOf_cons, hbeq, List.length_cons]
    exact Nat.succ_le_succ (ih hx.2)

/-- When `m < plainComplexity x`, `plainSublevelTail m x = 0`. -/
theorem plainSublevelTail_eq_zero_of_lt {m : ℕ} {x : List Bool} (hx : m < plainComplexity x) :
    plainSublevelTail m x = 0 := by
  have hnot : x ∉ plainSublevelEnum m := by rw [mem_plainSublevelEnum_iff]; omega
  have hle := length_le_idxOf_of_notMem hnot
  rw [plainSublevelTail_def]; omega

/-- For all `m : ℕ` and `x : List Bool`, `plainSublevelTail m x < 2 ^ (m + 1)`. -/
theorem plainSublevelTail_lt (m : ℕ) (x : List Bool) : plainSublevelTail m x < 2 ^ (m + 1) := by
  rw [plainSublevelTail_def]
  exact (Nat.sub_le _ _).trans_lt (length_plainSublevelEnum_lt m)

/-- For all `m : ℕ` and `x : List Bool`, `Nat.log2 (plainSublevelTail m x) ≤ m`. -/
theorem log2_plainSublevelTail_le (m : ℕ) (x : List Bool) :
    Nat.log2 (plainSublevelTail m x) ≤ m := by
  rcases eq_or_ne (plainSublevelTail m x) 0 with h0 | hne
  · simp [h0]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr (plainSublevelTail_lt m x))

private def parseBlockArgs (p : List Bool) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match unpairStrings p with
  | none => none
  | some (nb, rest) =>
    match unpairStrings rest with
    | none => none
    | some (mb, qb) => some (ofBits nb, ofBits mb, ofBits mb + 1 - qb.length, ofBits qb)

private lemma parseBlockArgs_pairStrings (n m s q : ℕ) (hs : s ≤ m) :
    parseBlockArgs (pairStrings n.bits (pairStrings m.bits (padBits (m + 1 - s) q))) =
      some (n, m, s, q % 2 ^ (m + 1 - s)) := by
  have hsub : m + 1 - (m + 1 - s) = s := by omega
  simp [parseBlockArgs, hsub]

private lemma primrec_parseBlockArgs : Primrec parseBlockArgs := by
  have hinner : Primrec (fun nr : List Bool × List Bool ↦
      (unpairStrings nr.2).map fun mq ↦
        (ofBits nr.1, ofBits mq.1, ofBits mq.1 + 1 - mq.2.length, ofBits mq.2)) :=
    Primrec.option_map (primrec_unpairStrings.comp Primrec.snd) <|
      ((primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)).pair
        ((primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.nat_sub.comp
              (Primrec.succ.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)))
              (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).pair
            (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd))))).to₂
  refine ((Primrec.option_bind₁ hinner).comp primrec_unpairStrings).of_eq fun p ↦ ?_
  rcases h1 : unpairStrings p with _ | ⟨nb, rest⟩
  · simp [parseBlockArgs, h1]
  · rcases h2 : unpairStrings rest with _ | ⟨mb, qb⟩ <;> simp [parseBlockArgs, h1, h2]

private def buildBlockFinsetCode (n m s q N : ℕ) : List Bool :=
  let W := 2 ^ s
  let B := ((sublevelWordsUpTo m N).drop (q * W)).take W
  encodeSortedList ((wordsOfLength n).filter fun z ↦ decide (z ∈ B))

private lemma primrec_buildBlockFinsetCode :
    Primrec (fun a : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      buildBlockFinsetCode a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have hn := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ))
  have hm := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)))
  have hs := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ))))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ))))
  have hW := primrec_two_pow.comp hs
  have hB : Primrec (fun a : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      ((sublevelWordsUpTo a.1.2.1 a.2).drop (a.1.2.2.2 * 2 ^ a.1.2.2.1)).take (2 ^ a.1.2.2.1)) :=
    Primrec.list_take.comp hW
      (Primrec.list_drop.comp (Primrec.nat_mul.comp hq hW)
        (primrec_sublevelWordsUpTo.comp hm Primrec.snd))
  have hR : PrimrecRel (fun (z : List Bool) (B : List (List Bool)) ↦ z ∈ B) :=
    primrecRel_list_mem.comp Primrec.snd Primrec.fst
  exact primrec_encodeSortedList.comp
    ((hR.listFilter.comp (primrec_wordsOfLength.comp hn) hB).of_eq fun _ ↦ rfl)

private def blockSetSearch (a : ℕ × ℕ × ℕ × ℕ) : Part (List Bool) :=
  (Nat.rfind fun N ↦ Part.some (decide
    ((a.2.2.2 + 1) * 2 ^ a.2.2.1 ≤ (sublevelWordsUpTo a.2.1 N).length))).map fun N ↦
      buildBlockFinsetCode a.1 a.2.1 a.2.2.1 a.2.2.2 N

private lemma partrec_blockSetSearch : Partrec blockSetSearch := by
  have hm : Primrec (fun b : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦ b.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun b : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦ b.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hq : Primrec (fun b : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦ b.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hcond : Primrec (fun b : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      decide ((b.1.2.2.2 + 1) * 2 ^ b.1.2.2.1 ≤ (sublevelWordsUpTo b.1.2.1 b.2).length)) :=
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp hq) (primrec_two_pow.comp hs))
      (Primrec.list_length.comp (primrec_sublevelWordsUpTo.comp hm Primrec.snd))).decide
  exact (Partrec.rfind hcond.to_comp.partrec.to₂).map primrec_buildBlockFinsetCode.to_comp.to₂

private def blockSetMachine (p _ : List Bool) : Part (List Bool) :=
  (Part.ofOption (parseBlockArgs p)).bind blockSetSearch

private lemma isPlainMachine_blockSetMachine : IsPlainMachine blockSetMachine :=
  isPlainMachine_iff.mpr <| Partrec.bind
    ((primrec_parseBlockArgs.comp Primrec.fst).to_comp.ofOption)
    (partrec_blockSetSearch.comp Computable.snd).to₂

/-- Gács–Tromp–Vitányi sublevel tail model construction (Endnote 13): uniform constants `c₁ c₀ : ℕ`
ensure that for every `n : ℕ`, `x : List Bool` of length `n`, and `m : ℕ` with
`plainComplexity x ≤ m` and `m ≤ n`, setting `s := Nat.log2 (plainSublevelTail m x)`, some finite
set `S ⊆ stringsOfLength n` containing `x` satisfies
`plainComplexitySet S ≤ m - s + c₁ * Nat.log2 (n + 2) + c₀`, `S.card ≤ 2 ^ s`,
`Real.logb 2 S.card ≤ s`, and
`optDeficiency x S ≤ (m : ℝ) - (plainComplexity x : ℝ) + c₁ * log₂(n + 2) + c₀`. -/
theorem exists_finset_of_plainSublevelTail :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ m : ℕ, plainComplexity x ≤ m → m ≤ n →
        ∃ S : Finset (List Bool),
          x ∈ S ∧ S ⊆ stringsOfLength n ∧
          plainComplexitySet S ≤
            m - Nat.log2 (plainSublevelTail m x) + c₁ * Nat.log2 (n + 2) + c₀ ∧
          S.card ≤ 2 ^ Nat.log2 (plainSublevelTail m x) ∧
          Real.logb 2 S.card ≤ (Nat.log2 (plainSublevelTail m x) : ℝ) ∧
          optDeficiency x S ≤
            (m : ℝ) - (plainComplexity x : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c_blk, hc_blk⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_blockSetMachine
  refine ⟨4, c_blk + 7, fun n x hxlen m hxm hmn ↦ ?_⟩
  set E := plainSublevelEnum m
  set L := E.length
  set idx := E.idxOf x
  set tail := plainSublevelTail m x
  set s := Nat.log2 tail
  set W := 2 ^ s
  set q := idx / W
  have hidx_lt : idx < L := List.idxOf_lt_length_of_mem (mem_plainSublevelEnum_iff.mpr hxm)
  have htail_pos : 0 < tail := plainSublevelTail_pos hxm
  have hs_le_m : s ≤ m := log2_plainSublevelTail_le m x
  have hW_le_tail : W ≤ tail := Nat.log2_self_le htail_pos.ne'
  have htail_eq : tail = L - idx := plainSublevelTail_def m x
  have hdiv_mod : q * W + idx % W = idx := by
    have h := Nat.div_add_mod idx W; rw [Nat.mul_comm] at h; exact h
  have hq1W : (q + 1) * W = q * W + W := Nat.succ_mul q W
  have hmod_lt : idx % W < W := Nat.mod_lt idx (Nat.two_pow_pos s)
  have hqW_le : (q + 1) * W ≤ L := by omega
  have hq_pow : q < 2 ^ (m + 1 - s) := by
    have hL_lt : L < 2 ^ (m + 1) := length_plainSublevelEnum_lt m
    have hpow : 2 ^ (m + 1) = 2 ^ (m + 1 - s) * W := by
      dsimp only [W]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hlt_mul : (q + 1) * W < 2 ^ (m + 1 - s) * W := hpow ▸ hqW_le.trans_lt hL_lt
    have hq1_lt := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
  set B_q := (E.drop (q * W)).take W
  have hx_Bq : x ∈ B_q := by
    have hget_E : E[idx]? = some x :=
      (List.getElem?_eq_getElem hidx_lt).trans (congr_arg some (List.getElem_idxOf hidx_lt))
    have hget_Bq : B_q[idx % W]? = some x := by
      dsimp only [B_q]; rw [List.getElem?_take_of_lt hmod_lt, List.getElem?_drop, hdiv_mod, hget_E]
    exact List.mem_of_getElem? hget_Bq
  set S := B_q.toFinset ∩ stringsOfLength n
  have hxS : x ∈ S :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx_Bq, mem_stringsOfLength.mpr hxlen⟩
  have hcard_le : S.card ≤ W :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      ((List.toFinset_card_le B_q).trans (List.length_take_le W _))
  have hlogb_card : Real.logb 2 S.card ≤ (s : ℝ) := by
    have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS⟩)
    have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hcard_le
    have hlog := Real.logb_le_logb_of_le one_lt_two hpos hcast
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  obtain ⟨N₀, hN₀⟩ := exists_length_sublevelWordsUpTo_eq m
  have hrf_dom := rfind_some_dom
    (P := fun N ↦ decide ((q + 1) * W ≤ (sublevelWordsUpTo m N).length))
    (n := N₀) (by rw [decide_eq_true_eq, hN₀, ← length_plainSublevelEnum_eq_card m]; exact hqW_le)
  set N_rf := (Nat.rfind fun N ↦
    Part.some (decide ((q + 1) * W ≤ (sublevelWordsUpTo m N).length))).get hrf_dom
  have hN_rf_mem := Part.get_mem hrf_dom
  have hN_rf_le : (q + 1) * W ≤ (sublevelWordsUpTo m N_rf).length :=
    decide_eq_true_eq.mp (Part.mem_some_iff.mp (Nat.mem_rfind.mp hN_rf_mem).1).symm
  have hBq_eq : ((sublevelWordsUpTo m N_rf).drop (q * W)).take W = B_q := by
    rcases isPrefix_sublevelWordsUpTo_plainSublevelEnum m N_rf with ⟨R, hR⟩
    change ((sublevelWordsUpTo m N_rf).drop (q * W)).take W = (E.drop (q * W)).take W
    have hE : E = sublevelWordsUpTo m N_rf ++ R := hR.symm
    rw [hE, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hbuild_eq : buildBlockFinsetCode n m s q N_rf = encodeFinset S := by
    dsimp only [buildBlockFinsetCode]; rw [hBq_eq]
    have htoFin : ((wordsOfLength n).filter fun z ↦ decide (z ∈ B_q)).toFinset = S := by
      ext z; simp [S, mem_stringsOfLength, and_comm]
    rw [← htoFin, encodeFinset_toFinset_of_pairwise
      ((pairwise_lt_wordsOfLength n).sublist List.filter_sublist)]
  set p := pairStrings n.bits (pairStrings m.bits (padBits (m + 1 - s) q))
  have hmem_blk : encodeFinset S ∈ blockSetMachine p [] := by
    simp only [blockSetMachine, p, parseBlockArgs_pairStrings n m s q hs_le_m,
      Nat.mod_eq_of_lt hq_pow, Part.coe_some, Part.bind_some, blockSetSearch, Part.mem_map_iff]
    exact ⟨N_rf, hN_rf_mem, hbuild_eq⟩
  have hcomp_S : plainComplexitySet S ≤ m - s + 4 * Nat.log2 (n + 2) + (c_blk + 7) := by
    have hle := hc_blk p (encodeFinset S) hmem_blk
    rw [← plainComplexitySet_def] at hle
    simp only [p, length_pairStrings, length_padBits] at hle
    have := length_bits_le_log2_add_two_succ (le_refl n)
    have := length_bits_le_log2_add_two_succ hmn
    omega
  have hdef_S : optDeficiency x S ≤ (m : ℝ) - (plainComplexity x : ℝ) +
      (4 : ℕ) * Real.logb 2 (n + 2) + ((c_blk + 7 : ℕ) : ℝ) := by
    have hS_real : (plainComplexitySet S : ℝ) ≤
        ((m - s : ℕ) : ℝ) + 4 * (Nat.log2 (n + 2) : ℝ) + ((c_blk + 7 : ℕ) : ℝ) := by
      exact_mod_cast hcomp_S
    have hms_add : ((m - s : ℕ) : ℝ) + (s : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hs_le_m
    have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
    rw [optDeficiency_def]; push_cast at hS_real ⊢; linarith
  exact ⟨S, hxS, Finset.inter_subset_right, hcomp_S, hcard_le, hlogb_card, hdef_S⟩

private def wordsLengthLt : ℕ → List (List Bool)
  | 0 => []
  | r + 1 => wordsLengthLt r ++ wordsOfLength r

private lemma mem_wordsLengthLt {r : ℕ} {p : List Bool} : p ∈ wordsLengthLt r ↔ p.length < r := by
  induction r with
  | zero => simp [wordsLengthLt]
  | succ r ih => simp only [wordsLengthLt, List.mem_append, ih, mem_wordsOfLength]; omega

private lemma primrec_wordsLengthLt : Primrec wordsLengthLt := by
  refine (Primrec.nat_rec₁ ([] : List (List Bool))
    (Primrec.list_append.comp Primrec.snd (primrec_wordsOfLength.comp Primrec.fst)).to₂).of_eq
    fun r ↦ ?_
  induction r with | zero => rfl | succ r ih => simp [wordsLengthLt, ih]

private def maxStageAt (t m : ℕ) : ℕ :=
  ((wordsLengthLt (m + 1)).map fun p ↦ Nat.pair t (Encodable.encode p)).foldr max 0

private lemma primrec_maxStageAt : Primrec₂ maxStageAt :=
  (Primrec.list_foldr
    (Primrec.list_map (primrec_wordsLengthLt.comp (Primrec.succ.comp Primrec.snd))
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)).to₂)
    (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma pair_encode_le_maxStageAt {t m : ℕ} {p : List Bool} (hp : p.length ≤ m) :
    Nat.pair t (Encodable.encode p) ≤ maxStageAt t m := by
  have hmem : Nat.pair t (Encodable.encode p) ∈
      (wordsLengthLt (m + 1)).map fun q ↦ Nat.pair t (Encodable.encode q) :=
    List.mem_map.mpr ⟨p, mem_wordsLengthLt.mpr (Nat.lt_succ_of_le hp), rfl⟩
  dsimp only [maxStageAt]
  generalize (wordsLengthLt (m + 1)).map (fun q ↦ Nat.pair t (Encodable.encode q)) = L at hmem
  induction L with
  | nil => simp at hmem
  | cons a L ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact le_max_left _ _
    · exact (ih htail).trans (le_max_right _ _)

private def parseTailDiag (p : List Bool) : Option ((ℕ × ℕ) × List Bool) :=
  match unpairStrings p with
  | none => none
  | some (mb, rest₁) =>
    match unpairStrings rest₁ with
    | none => none
    | some (sb, rest₂) =>
      let s := ofBits sb
      if s + 1 ≤ rest₂.length then
        some ((ofBits mb, ofBits (rest₂.take (s + 1))), rest₂.drop (s + 1))
      else
        none

private lemma parseTailDiag_pairStrings (m s rem : ℕ) (q : List Bool) :
    parseTailDiag (pairStrings m.bits (pairStrings s.bits (padBits (s + 1) rem ++ q))) =
      some ((m, rem % 2 ^ (s + 1)), q) := by
  have hlen : (padBits (s + 1) rem).length = s + 1 := length_padBits _ _
  simp only [parseTailDiag, unpairStrings_pairStrings, ofBits_bits, List.length_append, hlen,
    Nat.le_add_right, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen, ofBits_padBits]

private lemma primrec_parseTailDiag : Primrec parseTailDiag := by
  have hmb : Primrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦ ofBits a.1.1) :=
    primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦ ofBits a.2.1) :=
    primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)
  have hr2 : Primrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcond : PrimrecPred (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
      ofBits a.2.1 + 1 ≤ a.2.2.length) :=
    Primrec.nat_le.comp (Primrec.succ.comp hs) (Primrec.list_length.comp hr2)
  have hval : Primrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
      ((ofBits a.1.1, ofBits (a.2.2.take (ofBits a.2.1 + 1))), a.2.2.drop (ofBits a.2.1 + 1))) :=
    (hmb.pair (primrec_ofBits.comp (Primrec.list_take.comp (Primrec.succ.comp hs) hr2))).pair
      (Primrec.list_drop.comp (Primrec.succ.comp hs) hr2)
  have hstep : Primrec (fun nr : List Bool × List Bool ↦
      (unpairStrings nr.2).bind fun sr ↦
        if ofBits sr.1 + 1 ≤ sr.2.length then
          some ((ofBits nr.1, ofBits (sr.2.take (ofBits sr.1 + 1))), sr.2.drop (ofBits sr.1 + 1))
        else none) :=
    Primrec.option_bind (primrec_unpairStrings.comp Primrec.snd)
      (Primrec.ite hcond (Primrec.option_some.comp hval) (Primrec.const none)).to₂
  refine ((Primrec.option_bind₁ hstep).comp primrec_unpairStrings).of_eq fun p ↦ ?_
  rcases h1 : unpairStrings p with _ | ⟨mb, rest₁⟩
  · simp [parseTailDiag, h1]
  · rcases h2 : unpairStrings rest₁ with _ | ⟨sb, rest₂⟩ <;> simp [parseTailDiag, h1, h2]

private def firstMissingWord (m N : ℕ) : List Bool :=
  ((wordsOfLength (m + 1)).find? fun w ↦ decide (w ∉ sublevelWordsUpTo m N)).getD []

private lemma primrec_firstMissingWord : Primrec₂ firstMissingWord := by
  have hmem : PrimrecRel (fun (mN : ℕ × ℕ) (w : List Bool) ↦ w ∉ sublevelWordsUpTo mN.1 mN.2) :=
    (primrecRel_list_mem.comp
      (primrec_sublevelWordsUpTo.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)) Primrec.snd).not
  exact (Primrec.option_getD.comp
    (Primrec.list_find? (primrec_wordsOfLength.comp (Primrec.succ.comp Primrec.fst)) hmem.decide)
    (Primrec.const ([] : List Bool))).to₂

private def tailDiagTargetLen (m rem : ℕ) (z : List Bool) : ℕ :=
  (sublevelWordsUpTo m (maxStageAt z.length m + 1)).length + rem

private lemma primrec_tailDiagTargetLen :
    Primrec (fun a : (ℕ × ℕ) × List Bool ↦ tailDiagTargetLen a.1.1 a.1.2 a.2) := by
  have hm := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool))
  have hrem := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := List Bool))
  have hstage := Primrec.succ.comp
    (primrec_maxStageAt.comp (Primrec.list_length.comp Primrec.snd) hm)
  exact Primrec.nat_add.comp
    (Primrec.list_length.comp (primrec_sublevelWordsUpTo.comp hm hstage)) hrem

private def tailDiagSearch (mr : ℕ × ℕ) (z : List Bool) : Part (List Bool) :=
  (Nat.rfind fun N ↦ Part.some (decide
    (tailDiagTargetLen mr.1 mr.2 z ≤ (sublevelWordsUpTo mr.1 N).length))).map fun N ↦
      firstMissingWord mr.1 N

private lemma partrec₂_tailDiagSearch : Partrec₂ tailDiagSearch := by
  have hm : Primrec (fun b : ((ℕ × ℕ) × List Bool) × ℕ ↦ b.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcond : Primrec (fun b : ((ℕ × ℕ) × List Bool) × ℕ ↦
      decide (tailDiagTargetLen b.1.1.1 b.1.1.2 b.1.2 ≤ (sublevelWordsUpTo b.1.1.1 b.2).length)) :=
    (Primrec.nat_le.comp (primrec_tailDiagTargetLen.comp Primrec.fst)
      (Primrec.list_length.comp (primrec_sublevelWordsUpTo.comp hm Primrec.snd))).decide
  have hout : Primrec (fun b : ((ℕ × ℕ) × List Bool) × ℕ ↦ firstMissingWord b.1.1.1 b.2) :=
    primrec_firstMissingWord.comp hm Primrec.snd
  exact ((Partrec.rfind hcond.to_comp.partrec.to₂).map hout.to_comp.to₂).to₂

private def tailDiagMachine (p _ : List Bool) : Part (List Bool) :=
  (Part.ofOption (parseTailDiag p)).bind fun mrq ↦
    (univPlainMachine mrq.2 []).bind (tailDiagSearch mrq.1)

private lemma isPlainMachine_tailDiagMachine : IsPlainMachine tailDiagMachine := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hp : Partrec (fun py : List Bool × List Bool ↦ Part.ofOption (parseTailDiag py.1)) :=
    (primrec_parseTailDiag.comp Primrec.fst).to_comp.ofOption
  have hev : Partrec (fun b : (List Bool × List Bool) × ((ℕ × ℕ) × List Bool) ↦
      univPlainMachine b.2.2 []) :=
    Partrec₂.comp hU (Primrec.snd.comp Primrec.snd).to_comp (Computable.const [])
  have hsrch : Partrec₂ (fun (b : (List Bool × List Bool) × ((ℕ × ℕ) × List Bool)) (z : List Bool) ↦
      tailDiagSearch b.2.1 z) :=
    Partrec₂.comp partrec₂_tailDiagSearch
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to_comp Computable.snd
  exact isPlainMachine_iff.mpr (Partrec.bind hp (Partrec.bind hev hsrch).to₂)

private lemma idxOf_eq_of_nodup_getElem? {L : List (List Bool)} (hnd : L.Nodup) {i : ℕ}
    {x : List Bool} (hi : L[i]? = some x) : L.idxOf x = i := by
  rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, rfl⟩
  have hidx := List.idxOf_lt_length_of_mem (List.getElem_mem hlt)
  exact hnd.getElem_inj_iff.mp (List.getElem_idxOf hidx)

/-- Busy-Beaver sublevel tail bound: uniform constants `c₁ c₀ : ℕ` ensure that whenever
`plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞)`, the tail scale
`s := Nat.log2 (plainSublevelTail m x)` satisfies `m - s ≤ k + c₁ * Nat.log2 (m + 2) + c₀`. -/
theorem sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver :
    ∃ c₁ c₀ : ℕ, ∀ (x : List Bool) (k m : ℕ),
      plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞) →
        m - Nat.log2 (plainSublevelTail m x) ≤ k + c₁ * Nat.log2 (m + 2) + c₀ := by
  obtain ⟨c_diag, hc_diag⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_tailDiagMachine
  refine ⟨4, plainComplexity [] + c_diag + 6, fun x k m hbm ↦ ?_⟩
  set tStar := busyBeaver k
  obtain ⟨p₀, hp₀_len, hp₀_step⟩ := plainComplexityBounded_le_natCast_iff.mp hbm
  set NStar := maxStageAt tStar m + 1
  have hx_NStar : x ∈ sublevelWordsUpTo m NStar :=
    mem_sublevelWordsUpTo_iff.mpr ⟨Nat.pair tStar (Encodable.encode p₀),
      Nat.lt_succ_of_le (pair_encode_le_maxStageAt hp₀_len),
      stageSublevelWord_pair_encode hp₀_len hp₀_step⟩
  set E := plainSublevelEnum m
  set L := E.length
  set idx := E.idxOf x
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx_NStar
  have hpref := isPrefix_sublevelWordsUpTo_plainSublevelEnum m NStar
  have hNStar_len_le : (sublevelWordsUpTo m NStar).length ≤ L := hpref.length_le
  have hE_i : E[i]? = some x := by
    rcases hpref with ⟨R, hR⟩
    have hE_eq : E = sublevelWordsUpTo m NStar ++ R := hR.symm
    rw [hE_eq, List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt, hi_eq]
  have hidx_eq : idx = i := idxOf_eq_of_nodup_getElem? (nodup_plainSublevelEnum m) hE_i
  have hidx_lt_NStar : idx < (sublevelWordsUpTo m NStar).length := hidx_eq ▸ hi_lt
  set s := Nat.log2 (plainSublevelTail m x)
  have hs_le_m : s ≤ m := log2_plainSublevelTail_le m x
  set rem := L - (sublevelWordsUpTo m NStar).length
  have hrem_pow : rem < 2 ^ (s + 1) := by
    have htail_eq : plainSublevelTail m x = L - idx := plainSublevelTail_def m x
    have hrem_lt_tail : rem < plainSublevelTail m x := by omega
    exact hrem_lt_tail.trans Nat.lt_log2_self
  set q_t := minPlainProg (natAsString tStar) []
  have hqt_mem := mem_univPlainMachine_minPlainProg (natAsString tStar) []
  have htgt_eq : tailDiagTargetLen m rem (natAsString tStar) = L := by
    simp only [tailDiagTargetLen, length_natAsString]
    change (sublevelWordsUpTo m NStar).length + rem = L
    omega
  obtain ⟨N₀, hN₀⟩ := exists_length_sublevelWordsUpTo_eq m
  have hrf_dom := rfind_some_dom (P := fun N ↦ decide (L ≤ (sublevelWordsUpTo m N).length))
    (n := N₀) (by rw [decide_eq_true_eq, hN₀, ← length_plainSublevelEnum_eq_card m])
  set N_full := (Nat.rfind fun N ↦
    Part.some (decide (L ≤ (sublevelWordsUpTo m N).length))).get hrf_dom
  have hN_full_mem := Part.get_mem hrf_dom
  have hN_full_eq : sublevelWordsUpTo m N_full = E :=
    eq_plainSublevelEnum_of_length_le
      (decide_eq_true_eq.mp (Part.mem_some_iff.mp (Nat.mem_rfind.mp hN_full_mem).1).symm)
  set w := firstMissingWord m N_full
  have hw_gt : m + 1 ≤ plainComplexity w := by
    obtain ⟨w₀, hw₀_len, hw₀_comp⟩ := exists_length_eq_and_le_plainComplexity (m + 1)
    have hw₀_mem : w₀ ∈ wordsOfLength (m + 1) := mem_wordsOfLength.mpr hw₀_len
    have hw₀_not : decide (w₀ ∉ E) = true := by
      rw [decide_eq_true_eq, mem_plainSublevelEnum_iff]; omega
    dsimp only [w, firstMissingWord]
    rw [hN_full_eq]
    cases hfind : (wordsOfLength (m + 1)).find? (fun u ↦ decide (u ∉ E)) with
    | none => exact absurd hw₀_not (by simp [List.find?_eq_none.mp hfind w₀ hw₀_mem])
    | some u =>
      simp only [Option.getD_some]
      have hu_dec := List.find?_some hfind
      simp only [decide_eq_true_eq] at hu_dec
      change u ∉ plainSublevelEnum m at hu_dec
      rw [mem_plainSublevelEnum_iff] at hu_dec
      omega
  set p := pairStrings m.bits (pairStrings s.bits (padBits (s + 1) rem ++ q_t))
  have hw_mem : w ∈ tailDiagMachine p [] := by
    simp only [tailDiagMachine, p, parseTailDiag_pairStrings, Nat.mod_eq_of_lt hrem_pow,
      Part.coe_some, Part.bind_some, Part.mem_bind_iff, tailDiagSearch, Part.mem_map_iff]
    exact ⟨natAsString tStar, hqt_mem, N_full, by simpa only [htgt_eq] using hN_full_mem, rfl⟩
  have hw_le := hc_diag p w hw_mem
  have hqt_len : q_t.length ≤ k + plainComplexity [] := by
    have hbb := plainComplexityNat_busyBeaver_le_add k
    simpa [q_t, length_minPlainProg, plainComplexityNat_def, tStar] using hbb
  simp only [p, length_pairStrings, List.length_append, length_padBits] at hw_le
  have := length_bits_le_log2_add_two_succ (le_refl m)
  have := length_bits_le_log2_add_two_succ hs_le_m
  omega

end SublevelTailEnumeration

/-! ### 4. Direction 2 and Section 4 Curve Equivalences (`[2017abst]`) -/

section ResourceBoundedToFinset

/-- Fast `busyBeaver`-bounded program $\implies$ two-part finite-set model (`[2017abst]`): uniform
constants `c₁ c₀ : ℕ` satisfy that for every `n : ℕ`, `x : List Bool` of length `n`, and `k m : ℕ`
with `plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞)`, some `S ⊆ stringsOfLength n` containing
`x` satisfies `plainComplexitySet S ≤ k + c₁ * Nat.log2 (n + 2) + c₀` and
`optDeficiency x S ≤ (m : ℝ) - (plainComplexity x : ℝ) + c₁ * log₂(n + 2) + c₀`. -/
theorem exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ k m : ℕ, plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞) →
        ∃ S : Finset (List Bool),
          x ∈ S ∧ S ⊆ stringsOfLength n ∧
          plainComplexitySet S ≤ k + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S ≤
            (m : ℝ) - (plainComplexity x : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c_lvl, hc_lvl⟩ := plainComplexitySet_stringsOfLength_le
  obtain ⟨a₁, a₀, ha⟩ := exists_finset_of_plainSublevelTail
  obtain ⟨b₁, b₀, hb⟩ := sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver
  refine ⟨max 1 (a₁ + b₁), max c_lvl (a₀ + b₀), fun n x hxlen k m hbm ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := logb_two_add_two_nonneg n
  by_cases hmn : m ≤ n
  · have hxm : plainComplexity x ≤ m :=
      Nat.cast_le.mp ((plainComplexity_le_plainComplexityBounded _ x).trans hbm)
    obtain ⟨S, hxS, hS_sub, hS_comp, -, -, hS_def⟩ := ha n x hxlen m hxm hmn
    have htail := hb x k m hbm
    have hlog_mn : Nat.log2 (m + 2) ≤ Nat.log2 (n + 2) := log2_mono (by omega)
    have hcomp_ab : plainComplexitySet S ≤ k + (a₁ + b₁) * Nat.log2 (n + 2) + (a₀ + b₀) := by
      have hmul_b : b₁ * Nat.log2 (m + 2) ≤ b₁ * Nat.log2 (n + 2) :=
        Nat.mul_le_mul_left b₁ hlog_mn
      have hring : a₁ * Nat.log2 (n + 2) + b₁ * Nat.log2 (n + 2) =
          (a₁ + b₁) * Nat.log2 (n + 2) := (Nat.add_mul a₁ b₁ _).symm
      omega
    have hcomp_bound : plainComplexitySet S ≤
        k + max 1 (a₁ + b₁) * Nat.log2 (n + 2) + max c_lvl (a₀ + b₀) :=
      hcomp_ab.trans (by gcongr <;> exact le_max_right _ _)
    have ha1_le : (a₁ : ℝ) ≤ ((max 1 (a₁ + b₁) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right a₁ b₁).trans (le_max_right _ _)
    have ha0_le : (a₀ : ℝ) ≤ ((max c_lvl (a₀ + b₀) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right a₀ b₀).trans (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_right ha1_le hlog_nn
    refine ⟨S, hxS, hS_sub, hcomp_bound, ?_⟩
    push_cast at hS_def hmul ha0_le ⊢
    linarith
  · have hnm : n ≤ m := by omega
    refine ⟨stringsOfLength n, mem_stringsOfLength.mpr hxlen, Finset.Subset.rfl, ?_, ?_⟩
    · have hlvl : plainComplexitySet (stringsOfLength n) ≤ 1 * Nat.log2 (n + 2) + c_lvl := by
        have h1 := hc_lvl n
        have h2 := log2_mono (Nat.le_add_right n 2)
        omega
      exact hlvl.trans (by
        have h1 : 1 * Nat.log2 (n + 2) + c_lvl ≤
            max 1 (a₁ + b₁) * Nat.log2 (n + 2) + max c_lvl (a₀ + b₀) := by
          gcongr <;> exact le_max_left _ _
        omega)
    · have hlvl_real : (plainComplexitySet (stringsOfLength n) : ℝ) ≤
          (Nat.log2 (n + 2) : ℝ) + (c_lvl : ℝ) := by
        have h1 := hc_lvl n
        have h2 := log2_mono (Nat.le_add_right n 2)
        exact_mod_cast (by omega : plainComplexitySet (stringsOfLength n) ≤
          Nat.log2 (n + 2) + c_lvl)
      have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
      have hc1 : (1 : ℝ) ≤ ((max 1 (a₁ + b₁) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have hc0 : (c_lvl : ℝ) ≤ ((max c_lvl (a₀ + b₀) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hc1 hlog_nn
      have hnm_real : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      rw [optDeficiency_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
      push_cast at hmul hc0 ⊢
      linarith

/-- Two-way $O(\log n)$ upper-graph equivalence between Busy-Beaver resource-bounded complexity
depth and finite-set optimality deficiency (`[2017abst]`, Section 4): each upper-graph is covered by
the $(c_1 \log_2(n + 2) + c_0)$-neighborhood of the other for all $n$-bit strings `x`. -/
theorem exists_resource_optDeficiency_upperGraph_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (δ : ℝ),
        ((∃ S : Finset (List Bool),
            x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ δ) →
          ∃ m : ℕ,
            plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤ (m : ℕ∞) ∧
            (m : ℝ) - (plainComplexity x : ℝ) ≤
              δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) ∧
        ((∃ m : ℕ,
            plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞) ∧
            (m : ℝ) - (plainComplexity x : ℝ) ≤ δ) →
          ∃ S : Finset (List Bool),
            x ∈ S ∧ S ⊆ stringsOfLength n ∧
            plainComplexitySet S ≤ k + c₁ * Nat.log2 (n + 2) + c₀ ∧
            optDeficiency x S ≤ δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) := by
  obtain ⟨a₁, a₀, ha⟩ := exists_plainComplexityBounded_busyBeaver_le_of_finset
  obtain ⟨b₁, b₀, hb⟩ := exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver
  refine ⟨max a₁ b₁, max a₀ b₀, fun n x hxlen k δ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨S, hxS, hSk, hSδ⟩
    obtain ⟨m, hm_bb, hm_def⟩ := ha n x hxlen k S hxS hSk
    have hk_le : k + a₁ * Nat.log2 (n + 2) + a₀ ≤
        k + max a₁ b₁ * Nat.log2 (n + 2) + max a₀ b₀ := by
      gcongr <;> exact le_max_left _ _
    have ha1 : (a₁ : ℝ) ≤ ((max a₁ b₁ : ℕ) : ℝ) := by exact_mod_cast le_max_left a₁ b₁
    have ha0 : (a₀ : ℝ) ≤ ((max a₀ b₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left a₀ b₀
    have hmul := mul_le_mul_of_nonneg_right ha1 (logb_two_add_two_nonneg n)
    refine ⟨m, (antitone_plainComplexityBounded_busyBeaver x hk_le).trans hm_bb, ?_⟩
    push_cast at hm_def hmul ha0 ⊢
    linarith
  · rintro ⟨m, hm_bb, hm_δ⟩
    obtain ⟨S, hxS, hS_sub, hS_comp, hS_def⟩ := hb n x hxlen k m hm_bb
    have hk_le : k + b₁ * Nat.log2 (n + 2) + b₀ ≤
        k + max a₁ b₁ * Nat.log2 (n + 2) + max a₀ b₀ := by
      gcongr <;> exact le_max_right _ _
    have hb1 : (b₁ : ℝ) ≤ ((max a₁ b₁ : ℕ) : ℝ) := by exact_mod_cast le_max_right a₁ b₁
    have hb0 : (b₀ : ℝ) ≤ ((max a₀ b₀ : ℕ) : ℝ) := by exact_mod_cast le_max_right a₀ b₀
    have hmul := mul_le_mul_of_nonneg_right hb1 (logb_two_add_two_nonneg n)
    refine ⟨S, hxS, hS_sub, hS_comp.trans hk_le, ?_⟩
    push_cast at hS_def hmul hb0 ⊢
    linarith

/-- Monotone-hull ($j \le k + O(\log n)$) epigraph correspondence between Busy-Beaver
resource-bounded complexity and Kolmogorov's structure functions `structureFn` and
`structureFnLevel` (while genuine mutual $\ell_\infty$ equivalence holds for `optCurve`). -/
theorem exists_resource_structureFn_upperGraph_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (k : ℕ) (δ : ℝ),
        (((k : EReal) + structureFn x k ≤ (((plainComplexity x : ℝ) + δ : ℝ) : EReal)) →
          ∃ m : ℕ,
            plainComplexityBounded (busyBeaver (k + c₁ * Nat.log2 (n + 2) + c₀)) x ≤ (m : ℕ∞) ∧
            (m : ℝ) - (plainComplexity x : ℝ) ≤
              δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) ∧
        ((∃ m : ℕ,
            plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞) ∧
            (m : ℝ) - (plainComplexity x : ℝ) ≤ δ) →
          ∃ j ≤ k + c₁ * Nat.log2 (n + 2) + c₀,
            (j : EReal) + structureFnLevel n x j ≤
              (((plainComplexity x : ℝ) + δ + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) : ℝ) :
                EReal)) := by
  obtain ⟨c₁, c₀, heq⟩ := exists_resource_optDeficiency_upperGraph_equiv
  refine ⟨c₁, c₀, fun n x hxlen k δ ↦ ⟨fun hk ↦ ?_, fun hm ↦ ?_⟩⟩
  · have hfin : structureFn x k ≠ ⊤ := fun htop ↦ by
      rw [show (k : EReal) = ((k : ℝ) : EReal) by rfl, htop, EReal.coe_add_top, top_le_iff] at hk
      exact EReal.coe_ne_top _ hk
    obtain ⟨S, hxS, hSk, hSeq⟩ := exists_mem_eq_structureFn hfin
    rw [show (k : EReal) = ((k : ℝ) : EReal) by rfl, hSeq, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hk
    have hSk_real : (plainComplexitySet S : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
    exact (heq n x hxlen k δ).1 ⟨S, hxS, hSk, by rw [optDeficiency_def]; linarith⟩
  · obtain ⟨S, hxS, hS_sub, hS_comp, hS_def⟩ := (heq n x hxlen k δ).2 hm
    refine ⟨plainComplexitySet S, hS_comp, ?_⟩
    have hlevel : structureFnLevel n x (plainComplexitySet S) ≤
        ((Real.logb 2 S.card : ℝ) : EReal) := by
      rw [structureFnLevel_def]
      exact iInf_le
        (fun T : {T : Finset (List Bool) //
          x ∈ T ∧ T ⊆ stringsOfLength n ∧ plainComplexitySet T ≤ plainComplexitySet S} ↦
          ((Real.logb 2 T.1.card : ℝ) : EReal))
        ⟨S, hxS, hS_sub, le_rfl⟩
    have hsum : ((plainComplexitySet S : ℝ) : EReal) +
        structureFnLevel n x (plainComplexitySet S) ≤
        (((plainComplexitySet S : ℝ) + Real.logb 2 S.card : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact add_le_add le_rfl hlevel
    exact hsum.trans (EReal.coe_le_coe_iff.mpr (by rw [optDeficiency_def] at hS_def; linarith))

/-- Coordinate-inversion bound from Koppel's `setSophistication` to Bennett's logical depth: for any
$n$-bit string `x`, deficiency budget `c ≥ singletonModelOverhead`, and significance slack `s : ℕ`
with `c + c₁ * log₂(n + 2) + c₀ ≤ s`, `bennettDepth s x` is bounded by
`busyBeaver (setSophistication c x + c₁ * Nat.log2 (n + 2) + c₀)`. -/
theorem bennettDepth_le_busyBeaver_setSophistication :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ (c : ℝ) (s : ℕ),
        (singletonModelOverhead : ℝ) ≤ c →
        c + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) ≤ (s : ℝ) →
          bennettDepth s x ≤
            busyBeaver (setSophistication c x + c₁ * Nat.log2 (n + 2) + c₀) := by
  obtain ⟨c₁, c₀, ha⟩ := exists_plainComplexityBounded_busyBeaver_le_of_finset
  refine ⟨c₁, c₀, fun n x hxlen c s hc hs ↦ ?_⟩
  obtain ⟨S, hxS, hSk, hSc⟩ := (setSophistication_le_iff hc (setSophistication c x)).mp le_rfl
  obtain ⟨m, hm_bb, hm_def⟩ := ha n x hxlen (setSophistication c x) S hxS hSk
  have hm_le_real : (m : ℝ) ≤ ((plainComplexity x + s : ℕ) : ℝ) := by push_cast; linarith
  exact bennettDepth_le_iff.mpr (hm_bb.trans (Nat.cast_le.mpr (Nat.cast_le.mp hm_le_real)))

/-- Coordinate-inversion bound from Bennett's logical depth to Koppel's `setSophistication`:
whenever `bennettDepth s x ≤ busyBeaver k` for an $n$-bit string `x`,
`setSophistication (s + c₁ * log₂(n + 2) + c₀) x ≤ k + c₁ * Nat.log2 (n + 2) + c₀`. -/
theorem setSophistication_le_of_bennettDepth_le_busyBeaver :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ k s : ℕ, bennettDepth s x ≤ busyBeaver k →
        setSophistication ((s : ℝ) + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) x ≤
          k + c₁ * Nat.log2 (n + 2) + c₀ := by
  obtain ⟨c₁, c₀, hb⟩ := exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver
  refine ⟨c₁, c₀, fun n x hxlen k s hbd ↦ ?_⟩
  obtain ⟨S, hxS, -, hS_comp, hS_def⟩ :=
    hb n x hxlen k (plainComplexity x + s) (bennettDepth_le_iff.mp hbd)
  rw [setSophistication_def]
  refine Nat.sInf_le ⟨S, hxS, hS_comp, ?_⟩
  push_cast at hS_def
  linarith

end ResourceBoundedToFinset

end Papers.arxiv_2303_13185

end

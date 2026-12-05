module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarno N. Alanko, Elena Biagi, Simon J.
   Puglisi, "Longest Common Prefix Arrays for Succinct k-Spectra", arXiv:2306.04850,
   https://arxiv.org/abs/2306.04850. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04850.BasicAlgo
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Concatenated SBWT and Super-Alphabet LCS Construction (Section 4)

This module formalizes Section 4 (`sec:superalpha-lol`, `main.tex:339-374`) of Alanko, Biagi, and
Puglisi (`arXiv:2306.04850`), including:

1. The concatenated representation `(V, B)` of an SBWT subset sequence (`main.tex:363`, Figure 3)
   and its lossless round-trip decoding.
2. Multi-step $c$-super-alphabet SBWT transitions (for arbitrary block size $c \ge 1$, including
   the $c = 2$ construction and the $c/2 \to c$ composition rule of `main.tex:364-366`).
3. The super-alphabet LCS construction algorithm (`main.tex:357-373`), proved correct for all
   $1 \le c \le k$, together with its amortized $O(cn + (k - c)n / c)$ operation bound
   (`main.tex:153, 357`).

## Main definitions

* `concatSBWT`, `decodeConcatSBWT`: concatenated `(V, B)` representation of a subset sequence
  (`main.tex:363`) and its decoder.
* `sbwtNext`, `superTarget`, `superSubsets`, `superCArrayFromL`: $c$-step SBWT transitions,
  super-character subsets, and the super-$C$ array (`main.tex:362-366`).
* `superPropagateConcat`: propagation of super-characters scanning `(V', B')` (`main.tex:369-371`).
* `superAlphabetLCSAlgo`, `superAlphabetLCSSteps`: complete two-phase super-alphabet LCS
  construction algorithm (`main.tex:357-373`).

## Main results

* `length_concatSBWT_sbwt`: for `0 < k`, `|V| = n - 1` and `|B| = 2n - 1`.
* `decodeConcatSBWT_concatSBWT`: `(V, B)` losslessly encodes any subset sequence.
* `superTarget_append`: composition law (`c/2 → c` super-alphabet construction, `main.tex:364-366`).
* `superAlphabetLCSAlgo_correct`: exact equality with `lcsArray k Ts` for all `0 < c ≤ k`.
* `superAlphabetLCSSteps_le`: exact amortized $O(cn + (k - c)n/c)$ step bound (`main.tex:153, 357`).
-/

public section

namespace Papers.arxiv_2306_04850

/-! ### Concatenated SBWT representation `(V, B)` (`main.tex:363`, Figure 3) -/

section ConcatSBWT

/-- Concatenated representation `(V, B)` of a subset sequence `X : Fin n → Finset β`
(`main.tex:363`): `V` concatenates the sorted elements of each `X i`, and `B` concatenates
`1 · 0^{|X i|}` (`true :: replicate |X i| false`). -/
def concatSBWT {β : Type*} [LinearOrder β] {n : ℕ} (X : Fin n → Finset β) :
    List β × List Bool :=
  let V := (List.finRange n).flatMap fun i ↦ (X i).sort (· ≤ ·)
  let B := (List.finRange n).flatMap fun i ↦ true :: List.replicate (X i).card false
  (V, B)

/-- Auxiliary decoder consuming leading `false` bits from `B` to read one subset from `V`. -/
def decodeRun {β : Type*} : List β → List Bool → List β × List β × List Bool
  | v :: vs, false :: bs =>
    let (cur, vs', bs') := decodeRun vs bs
    (v :: cur, vs', bs')
  | vs, bs => ([], vs, bs)

private theorem length_decodeRun_snd_le {β : Type*} :
    ∀ (vs : List β) (bs : List Bool), (decodeRun vs bs).2.2.length ≤ bs.length
  | [], bs => by simp only [decodeRun, le_rfl]
  | _ :: _, [] => by simp only [decodeRun, le_rfl]
  | _ :: _, true :: _ => by simp only [decodeRun, le_rfl]
  | _ :: vs, false :: bs => by
    simp only [decodeRun, List.length_cons]
    exact Nat.le_succ_of_le (length_decodeRun_snd_le vs bs)

/-- Decodes a concatenated SBWT `(V, B)` back into its sequence of sorted subsets. -/
def decodeConcatSBWT {β : Type*} : List β → List Bool → List (List β)
  | vs, true :: bs =>
    let r := decodeRun vs bs
    r.1 :: decodeConcatSBWT r.2.1 r.2.2
  | _, [] => []
  | _, false :: _ => []
termination_by _ bs => bs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (length_decodeRun_snd_le vs bs)

private theorem decodeRun_replicate_false {β : Type*} :
    ∀ (xs vs : List β) (bs : List Bool),
      (bs = [] ∨ ∃ bs', bs = true :: bs') →
      decodeRun (xs ++ vs) (List.replicate xs.length false ++ bs) = (xs, vs, bs)
  | [], vs, bs, hbs => by
    simp only [List.nil_append, List.length_nil, List.replicate_zero]
    rcases hbs with rfl | ⟨bs', rfl⟩
    · cases vs <;> rfl
    · cases vs <;> rfl
  | x :: xs, vs, bs, hbs => by
    simp only [List.cons_append, List.length_cons, List.replicate_succ, decodeRun,
      decodeRun_replicate_false xs vs bs hbs]

private theorem decodeConcatSBWT_flatMap {β : Type*} :
    ∀ (ls : List (List β)),
      decodeConcatSBWT (ls.flatMap id)
        (ls.flatMap fun s ↦ true :: List.replicate s.length false) = ls
  | [] => by simp only [List.flatMap_nil, decodeConcatSBWT]
  | s :: rest => by
    simp only [List.flatMap_cons, id_eq, List.cons_append]
    rw [decodeConcatSBWT]
    have hhead :
        (rest.flatMap fun t ↦ true :: List.replicate t.length false) = [] ∨
        ∃ bs', (rest.flatMap fun t ↦ true :: List.replicate t.length false) = true :: bs' := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons t ts => exact Or.inr ⟨_, rfl⟩
    rw [decodeRun_replicate_false s (rest.flatMap id) _ hhead]
    exact congrArg (s :: ·) (decodeConcatSBWT_flatMap rest)

private theorem map_finRange_eq_ofFn {β : Type*} {n : ℕ} (f : Fin n → β) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_ofFn]
  · intro i hi1 _
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.cast_mk]

/-- Lossless round-trip decoding of the concatenated SBWT representation (`main.tex:363`). -/
theorem decodeConcatSBWT_concatSBWT {β : Type*} [LinearOrder β] {n : ℕ}
    (X : Fin n → Finset β) :
    decodeConcatSBWT (concatSBWT X).1 (concatSBWT X).2 =
      List.ofFn fun i ↦ (X i).sort (· ≤ ·) := by
  let ls : List (List β) := (List.finRange n).map fun i ↦ (X i).sort (· ≤ ·)
  have hV : (concatSBWT X).1 = ls.flatMap id := by
    simp only [concatSBWT, ls, List.flatMap_map, id_eq]
  have hB : (concatSBWT X).2 = ls.flatMap fun s ↦ true :: List.replicate s.length false := by
    simp only [concatSBWT, ls, List.flatMap_map, Finset.length_sort]
  rw [hV, hB, decodeConcatSBWT_flatMap]
  exact map_finRange_eq_ofFn _

theorem length_concatSBWT_fst {β : Type*} [LinearOrder β] {n : ℕ} (X : Fin n → Finset β) :
    (concatSBWT X).1.length = ∑ i : Fin n, (X i).card := by
  simp only [concatSBWT, List.length_flatMap, Finset.length_sort, Fin.sum_univ_def]

theorem length_concatSBWT_snd {β : Type*} [LinearOrder β] {n : ℕ} (X : Fin n → Finset β) :
    (concatSBWT X).2.length = n + ∑ i : Fin n, (X i).card := by
  simp only [concatSBWT, List.length_flatMap, List.length_cons, List.length_replicate,
    Fin.sum_univ_def]
  have hmap : ∀ (l : List (Fin n)),
      (l.map fun i ↦ (X i).card + 1).sum = l.length + (l.map fun i ↦ (X i).card).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero]
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  rw [hmap, List.length_finRange]

/-- For the SBWT of any extended $k$-spectrum (`0 < k`), the concatenated representation `(V, B)`
has `|V| = n - 1` and `|B| = 2n - 1` (`main.tex:345-355, 363`). -/
theorem length_concatSBWT_sbwt {α : Type*} [LinearOrder α] [Fintype α]
    {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    (concatSBWT (sbwtSubset k Ts)).1.length = sbwtSize k Ts - 1 ∧
    (concatSBWT (sbwtSubset k Ts)).2.length = 2 * sbwtSize k Ts - 1 := by
  have hpos := sbwtSize_pos k Ts
  have hsum := sum_sbwtSubset_card hk Ts
  rw [length_concatSBWT_fst, length_concatSBWT_snd, hsum]
  exact ⟨rfl, by omega⟩

end ConcatSBWT

/-! ### Super-alphabet ($c$-step) SBWT and propagation (`main.tex:357-373`) -/

section SuperAlphabet

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Single-step SBWT transition from column `i` along character `a : α`: returns `some j` where
`j = 1 + C[a] + rank_a(i)` when `a ∈ sbwtSubset k Ts i`, and `none` otherwise. -/
def sbwtNext (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) (a : α) :
    Option (Fin (sbwtSize k Ts)) :=
  if a ∈ sbwtSubset k Ts i then
    let pos := 1 + cArray k Ts a + sbwtRank k Ts a i.val
    if hp : pos < sbwtSize k Ts then some ⟨pos, hp⟩ else none
  else
    none

theorem sbwtNext_eq_some_iff {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {i j : Fin (sbwtSize k Ts)} {a : α} :
    sbwtNext k Ts i a = some j ↔
      a ∈ sbwtSubset k Ts i ∧ sortedKmer k Ts j = sbwtStep k Ts i a := by
  unfold sbwtNext
  constructor
  · intro h
    by_cases ha : a ∈ sbwtSubset k Ts i
    · simp only [ha, ↓reduceIte] at h
      by_cases hp : 1 + cArray k Ts a + sbwtRank k Ts a i.val < sbwtSize k Ts
      · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
        obtain ⟨j', hj'⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset ha)
        have htarget := sbwt_rank_target hk ha hj'
        have hjeq : j' = j := Fin.ext (by rw [← h]; exact htarget)
        exact ⟨ha, hjeq ▸ hj'⟩
      · simp only [hp, ↓reduceDIte, reduceCtorEq] at h
    · simp only [ha, ↓reduceIte, reduceCtorEq] at h
  · rintro ⟨ha, hj⟩
    have htarget := sbwt_rank_target hk ha hj
    have hp : 1 + cArray k Ts a + sbwtRank k Ts a i.val < sbwtSize k Ts := by
      rw [← htarget]; exact j.isLt
    simp only [ha, hp, ↓reduceIte, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext htarget.symm

/-- Multi-step SBWT transition following a super-character `w : List α` in the pruned SBWT graph
(`main.tex:364-366`). -/
def superTarget (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts)) :
    List α → Option (Fin (sbwtSize k Ts))
  | [] => some i
  | a :: rest => (sbwtNext k Ts i a).bind fun v ↦ superTarget k Ts v rest

/-- Composition law (`main.tex:364-366`): extending a `c₁`-super-alphabet SBWT by a `c₂`-step
yields the `(c₁ + c₂)`-super-alphabet SBWT (in particular `c/2 → c` doubling). -/
theorem superTarget_append (k : ℕ) (Ts : Finset (List α)) (i : Fin (sbwtSize k Ts))
    (w₁ w₂ : List α) :
    superTarget k Ts i (w₁ ++ w₂) =
      (superTarget k Ts i w₁).bind fun v ↦ superTarget k Ts v w₂ := by
  induction w₁ generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, superTarget]
    cases sbwtNext k Ts i a with
    | none => rfl
    | some v => exact ih v

/-- If `superTarget k Ts i w = some j` with `w.length ≤ k`, then `sortedKmer j` is obtained by
dropping `w.length` leading symbols from `sortedKmer i` and appending `w.map (↑)`. -/
theorem sortedKmer_of_superTarget {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)} :
    ∀ {w : List α}, w.length ≤ k →
      ∀ {i j : Fin (sbwtSize k Ts)}, superTarget k Ts i w = some j →
        sortedKmer k Ts j = (sortedKmer k Ts i).drop w.length ++ w.map (↑)
  | [], _, i, j, h => by
    simp only [superTarget, Option.some.injEq] at h
    subst h
    simp only [List.length_nil, List.drop_zero, List.map_nil, List.append_nil]
  | a :: rest, hlen, i, j, h => by
    simp only [List.length_cons] at hlen ⊢
    simp only [superTarget, Option.bind_eq_some_iff] at h
    rcases h with ⟨v, hv, hrest⟩
    have hv_step := ((sbwtNext_eq_some_iff hk).mp hv).2
    have hrec := sortedKmer_of_superTarget hk (w := rest) (by omega) hrest
    have hlen_i := length_sortedKmer k Ts i
    have hlen_v := length_sortedKmer k Ts v
    rw [hrec]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop, List.length_map, List.length_cons,
        hlen_v, hlen_i]
      omega
    · intro m hm1 _
      simp only [List.length_append, List.length_drop, List.length_map, hlen_v] at hm1
      have hlen_dv : ((sortedKmer k Ts v).drop rest.length).length = k - rest.length := by
        simp only [List.length_drop, hlen_v]
      have hlen_di : ((sortedKmer k Ts i).drop (rest.length + 1)).length =
          k - (rest.length + 1) := by
        simp only [List.length_drop, hlen_i]
      by_cases hm_left : m < k - (rest.length + 1)
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_drop, List.getElem_drop]
        have hstep_m := getElem_sbwtStep_of_lt hk Ts i a (m := rest.length + m) (by omega)
        have hidx : rest.length + m + 1 = rest.length + 1 + m := by omega
        simpa only [← hv_step, hidx] using hstep_m
      · by_cases hm_eq : m = k - (rest.length + 1)
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_drop]
          have hsub0 : m - (k - (rest.length + 1)) = 0 := by omega
          have hidx_v : rest.length + m = k - 1 := by omega
          have hlast := getElem_sbwtStep_last hk Ts i a
          have hv_last : (sortedKmer k Ts v)[rest.length + m]'(by omega) = (a : WithBot α) := by
            simpa only [← hv_step, hidx_v] using hlast
          rw [hv_last]
          simp only [hlen_di, hsub0, List.map_cons, List.getElem_cons_zero]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [hlen_dv, hlen_di, List.map_cons]
          have hsub : m - (k - (rest.length + 1)) = (m - (k - rest.length)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]

/-- Strict monotonicity of `superTarget` for a fixed super-character `w : List α`. -/
theorem superTarget_strictMono {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)} :
    ∀ {w : List α} {i₁ i₂ j₁ j₂ : Fin (sbwtSize k Ts)},
      i₁ < i₂ → superTarget k Ts i₁ w = some j₁ → superTarget k Ts i₂ w = some j₂ → j₁ < j₂
  | [], i₁, i₂, j₁, j₂, hilt, h1, h2 => by
    simp only [superTarget, Option.some.injEq] at h1 h2
    rwa [← h1, ← h2]
  | a :: rest, i₁, i₂, j₁, j₂, hilt, h1, h2 => by
    simp only [superTarget, Option.bind_eq_some_iff] at h1 h2
    rcases h1 with ⟨v₁, hv₁, hr₁⟩
    rcases h2 with ⟨v₂, hv₂, hr₂⟩
    obtain ⟨ha₁, hstep₁⟩ := (sbwtNext_eq_some_iff hk).mp hv₁
    obtain ⟨ha₂, hstep₂⟩ := (sbwtNext_eq_some_iff hk).mp hv₂
    have hvlt : v₁ < v₂ := by
      rw [sortedKmer_lt_iff, hstep₁, hstep₂]
      exact sbwtStep_strictMono hilt ha₁ ha₂
    exact superTarget_strictMono hk hvlt hr₁ hr₂

private theorem drop_of_superTarget {k c : ℕ} (hk : 0 < k) (hc : c ≤ k) {Ts : Finset (List α)}
    {i j : Fin (sbwtSize k Ts)} {w : List α} (hw : w.length = c)
    (ht : superTarget k Ts i w = some j) :
    (sortedKmer k Ts j).drop (k - c) = w.map (↑) := by
  have hkj := sortedKmer_of_superTarget hk (by omega) ht
  rw [hkj, hw, List.drop_append_of_le_length, List.drop_of_length_le, List.nil_append]
  · simp only [List.length_drop, length_sortedKmer]; omega
  · simp only [List.length_drop, length_sortedKmer]; omega

omit [Fintype α] in
private theorem nonbot_of_drop_eq_map {k c : ℕ} (hc : c ≤ k) {Ts : Finset (List α)}
    {j : Fin (sbwtSize k Ts)} {w : List α} (hw : w.length = c)
    (hdrop : (sortedKmer k Ts j).drop (k - c) = w.map (↑)) :
    ∀ (t : ℕ) (ht : t < c),
      (sortedKmer k Ts j)[k - 1 - t]'(by rw [length_sortedKmer]; omega) ≠ ⊥ := by
  intro t ht
  have hlen := length_sortedKmer k Ts j
  have hget := congrArg (fun l : List (WithBot α) ↦ l[c - 1 - t]?) hdrop
  simp only [List.getElem?_drop, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : k - c + (c - 1 - t) < (sortedKmer k Ts j).length),
    List.getElem?_eq_getElem (by omega : c - 1 - t < w.length),
    Option.map_some, Option.some.injEq] at hget
  have hidx : k - c + (c - 1 - t) = k - 1 - t := by omega
  have hget' : (sortedKmer k Ts j)[k - 1 - t]'(by omega) = (w[c - 1 - t]'(by omega) : WithBot α) :=
    by simpa only [hidx] using hget
  rw [hget']
  exact WithBot.coe_ne_bot

/-- Existence and uniqueness of a `c`-step predecessor `(i, w)` (`w.length = c`) in the SBWT
for every $k$-mer whose last `c` characters are all in `α` (non-`⊥`). -/
theorem existsUnique_super_pred {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)} :
    ∀ {c : ℕ} (hc : c ≤ k) {j : Fin (sbwtSize k Ts)},
      (∀ (t : ℕ) (ht : t < c), (sortedKmer k Ts j)[k - 1 - t]'(by
        rw [length_sortedKmer]; omega) ≠ ⊥) →
      ∃! p : Fin (sbwtSize k Ts) × List α,
        p.2.length = c ∧ superTarget k Ts p.1 p.2 = some j
  | 0, _, j, _ => by
    refine ⟨(j, []), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨i, w⟩ ⟨hw, hf⟩
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hwnil
    simp only [superTarget, Option.some.injEq] at hf
    exact Prod.ext hf rfl
  | c + 1, hc, j, hnonbot => by
    have hlast_ne : (sortedKmer k Ts j)[k - 1]'(by rw [length_sortedKmer]; omega) ≠ ⊥ := by
      simpa only [Nat.sub_zero] using hnonbot 0 (Nat.zero_lt_succ c)
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      simp only [hj0, sortedKmer_zero, List.getElem_replicate] at hlast_ne
      exact hlast_ne rfl
    obtain ⟨⟨v, a⟩, ⟨ha_sub, hv_step⟩, hv_uniq⟩ := existsUnique_sbwt_pred hk hj_pos
    dsimp only at ha_sub hv_step
    have hv_next : sbwtNext k Ts v a = some j :=
      (sbwtNext_eq_some_iff hk).mpr ⟨ha_sub, hv_step.symm⟩
    have hv_nonbot : ∀ t : ℕ, t < c →
        (sortedKmer k Ts v)[k - 1 - t]'(by rw [length_sortedKmer]; omega) ≠ ⊥ := by
      intro t ht
      have hget := getElem_sbwtStep_of_lt hk Ts v a (m := k - 1 - (t + 1)) (by omega)
      have hidx : k - 1 - (t + 1) + 1 = k - 1 - t := by omega
      have h1 : (sortedKmer k Ts j)[k - 1 - (t + 1)]'(by rw [length_sortedKmer]; omega) =
          (sortedKmer k Ts v)[k - 1 - t]'(by rw [length_sortedKmer]; omega) := by
        simpa only [hv_step, hidx] using hget
      rw [← h1]
      exact hnonbot (t + 1) (by omega)
    obtain ⟨⟨i, w⟩, ⟨hw_len, hiw⟩, hiw_uniq⟩ :=
      existsUnique_super_pred hk (c := c) (by omega) hv_nonbot
    dsimp only at hw_len hiw
    have htg : superTarget k Ts i (w ++ [a]) = some j := by
      rw [superTarget_append, hiw, Option.bind_some, superTarget, hv_next]
      rfl
    refine ⟨(i, w ++ [a]), ⟨by simp only [List.length_append, hw_len, List.length_singleton], htg⟩,
      ?_⟩
    rintro ⟨i', w'⟩ ⟨hw'_len, hg'⟩
    dsimp only at hw'_len hg'
    have hsplit : w' = w'.take c ++ [w'[c]'(by omega)] := by
      have h1 : w' = w'.take c ++ w'.drop c := (List.take_append_drop c w').symm
      have hdrop : w'.drop c = [w'[c]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega),
          List.drop_eq_nil_iff.mpr (by omega)]
      rwa [← hdrop]
    set a' := w'[c]'(by omega)
    set u' := w'.take c
    have hu'_len : u'.length = c := by simp only [u', List.length_take, hw'_len]; omega
    rw [hsplit, superTarget_append, Option.bind_eq_some_iff] at hg'
    rcases hg' with ⟨v', hv', ha'⟩
    simp only [superTarget, Option.bind_eq_some_iff] at ha'
    rcases ha' with ⟨v'', hv'', heq_v''⟩
    simp only [Option.some.injEq] at heq_v''
    subst heq_v''
    obtain ⟨ha'_sub, hv'_step⟩ := (sbwtNext_eq_some_iff hk).mp hv''
    have hva_eq : (v', a') = (v, a) := hv_uniq (v', a') ⟨ha'_sub, hv'_step.symm⟩
    have hv_eq : v' = v := congrArg Prod.fst hva_eq
    have ha_eq : a' = a := congrArg Prod.snd hva_eq
    subst hv_eq
    have hiw_eq : (i', u') = (i, w) := hiw_uniq (i', u') ⟨hu'_len, hv'⟩
    have hi_eq : i' = i := congrArg Prod.fst hiw_eq
    have hu_eq : u' = w := congrArg Prod.snd hiw_eq
    exact Prod.ext hi_eq (by rw [hsplit, hu_eq, ha_eq])

/-- The `c`-super-alphabet SBWT subset at index `i`: all length-`c` strings `w : List α` for which
a `c`-step path exists from `i` in the SBWT (`main.tex:364-366`). -/
def superSubsets (k : ℕ) (Ts : Finset (List α)) (c : ℕ) (i : Fin (sbwtSize k Ts)) :
    Finset (List α) :=
  ((Finset.univ : Finset (Fin c → α)).image List.ofFn).filter fun w ↦
    (superTarget k Ts i w).isSome

theorem mem_superSubsets_iff {k c : ℕ} {Ts : Finset (List α)} {i : Fin (sbwtSize k Ts)}
    {w : List α} :
    w ∈ superSubsets k Ts c i ↔ w.length = c ∧ (superTarget k Ts i w).isSome := by
  simp only [superSubsets, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hs⟩
    exact ⟨List.length_ofFn, hs⟩
  · rintro ⟨hlen, hs⟩
    refine ⟨⟨fun idx ↦ w[idx.val]'(by omega), ?_⟩, hs⟩
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen]
    · intro idx _ _
      simp only [List.getElem_ofFn]

/-- Rank of a `c`-super-character `w` in the first `r` subsets of the `c`-super-alphabet SBWT. -/
def superRank (k : ℕ) (Ts : Finset (List α)) (c : ℕ) (w : List α) (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
    fun i ↦ i.val < r ∧ w ∈ superSubsets k Ts c i).card

/-- Super-$C$ array constructed directly from the Phase-1 `c`-suffix array `L₀` (`main.tex:362`):
counts how many $k$-mers in `L₀` have `c`-suffix strictly colex-smaller than `w`. -/
def superCArrayFromL {n c : ℕ} (L₀ : Fin n → (Fin c → WithBot α)) (w : List α) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    fun j ↦ (List.ofFn (L₀ j)).reverse < (w.map ((↑) : α → WithBot α)).reverse).card

/-- Exact target rank formula for the `c`-super-alphabet SBWT: if `L₀ j` holds the `c`-suffix of
`sortedKmer j` and `superTarget k Ts i w = some j` (`w.length = c`), then
`j.val = superCArrayFromL L₀ w + superRank k Ts c w i.val`. -/
theorem super_rank_target {k c : ℕ} (hk : 0 < k) (hc : c ≤ k) {Ts : Finset (List α)}
    {L₀ : Fin (sbwtSize k Ts) → (Fin c → WithBot α)}
    (hL₀ : ∀ j : Fin (sbwtSize k Ts), List.ofFn (L₀ j) = (sortedKmer k Ts j).drop (k - c))
    {i j : Fin (sbwtSize k Ts)} {w : List α} (hw : w.length = c)
    (ht : superTarget k Ts i w = some j) :
    j.val = superCArrayFromL L₀ w + superRank k Ts c w i.val := by
  have hj_suf := drop_of_superTarget hk hc hw ht
  let prevJ : Finset (Fin (sbwtSize k Ts)) := Finset.univ.filter fun j' ↦ j' < j
  have hcard_prevJ : prevJ.card = j.val := by
    have hbij : prevJ.card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun j' _ ↦ j'.val) ?_ ?_ ?_
      · intro j' hj'
        simp only [prevJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact Finset.mem_range.mpr hj'
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_trans hm' j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  let ltSuf : Finset (Fin (sbwtSize k Ts)) :=
    Finset.univ.filter fun j' ↦ (List.ofFn (L₀ j')).reverse < (w.map ((↑) : α → WithBot α)).reverse
  let eqSuf : Finset (Fin (sbwtSize k Ts)) :=
    prevJ.filter fun j' ↦ List.ofFn (L₀ j') = w.map ((↑) : α → WithBot α)
  have hprev_eq : prevJ = ltSuf ∪ eqSuf := by
    ext j'
    simp only [prevJ, ltSuf, eqSuf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hL₀ j']
    constructor
    · intro hlt
      have hcolex : (sortedKmer k Ts j').reverse < (sortedKmer k Ts j).reverse :=
        colexLt_iff.mp (sortedKmer_strictMono hlt)
      have hle_suf : ((sortedKmer k Ts j').drop (k - c)).reverse ≤
          ((sortedKmer k Ts j).drop (k - c)).reverse := by
        rw [List.reverse_drop, List.reverse_drop, length_sortedKmer, length_sortedKmer,
          show k - (k - c) = c by omega]
        exact List.take_le_take_of_le (le_of_lt hcolex) c
      rw [hj_suf] at hle_suf
      rcases lt_or_eq_of_le hle_suf with hlt_s | heq_s
      · exact Or.inl hlt_s
      · exact Or.inr ⟨hlt, List.reverse_injective heq_s⟩
    · rintro (hlt_s | ⟨hlt, _⟩)
      · rw [sortedKmer_lt_iff, colexLt_iff]
        rw [List.reverse_drop, length_sortedKmer, show k - (k - c) = c by omega] at hlt_s
        have hrev_j : (sortedKmer k Ts j).reverse.take c = (w.map ((↑) : α → WithBot α)).reverse :=
          by rw [← hj_suf, List.reverse_drop, length_sortedKmer, show k - (k - c) = c by omega]
        rw [← hrev_j] at hlt_s
        have h1 : (sortedKmer k Ts j').reverse =
            (sortedKmer k Ts j').reverse.take c ++ (sortedKmer k Ts j').reverse.drop c :=
          (List.take_append_drop c _).symm
        have h2 : (sortedKmer k Ts j).reverse =
            (sortedKmer k Ts j).reverse.take c ++ (sortedKmer k Ts j).reverse.drop c :=
          (List.take_append_drop c _).symm
        rw [h1, h2]
        exact List.append_lt_append_of_lt_of_length_eq hlt_s
          (by simp only [List.length_take, List.length_reverse, length_sortedKmer]) _ _
      · exact hlt
  have hdisj : Disjoint ltSuf eqSuf := by
    rw [Finset.disjoint_left]
    intro j' h1 h2
    simp only [ltSuf, eqSuf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2.2] at h1
    exact lt_irrefl _ h1
  have hcard_eqSuf : eqSuf.card = superRank k Ts c w i.val := by
    rw [superRank]
    refine Finset.card_bij
      (fun (j' : Fin (sbwtSize k Ts)) (hj' : j' ∈ eqSuf) ↦
        (existsUnique_super_pred hk hc
          (nonbot_of_drop_eq_map hc hw
            ((hL₀ j').symm.trans (Finset.mem_filter.mp hj').2))).choose.1)
      ?_ ?_ ?_
    · intro j' hj'
      have hnb := nonbot_of_drop_eq_map hc hw ((hL₀ j').symm.trans (Finset.mem_filter.mp hj').2)
      set p := (existsUnique_super_pred hk hc hnb).choose
      have hp := (existsUnique_super_pred hk hc hnb).choose_spec.1
      have hp_w : p.2 = w := by
        have hsuf' := drop_of_superTarget hk hc hp.1 hp.2
        exact List.map_injective_iff.mpr WithBot.coe_injective
          (hsuf'.symm.trans ((hL₀ j').symm.trans (Finset.mem_filter.mp hj').2))
      have hj'_lt : j' < j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj').1).2
      have hp2 : superTarget k Ts p.1 w = some j' := hp_w ▸ hp.2
      have hp_lt : p.1 < i := by
        rcases lt_trichotomy p.1 i with hlt | heq | hgt
        · exact hlt
        · rw [heq, ht, Option.some.injEq] at hp2
          exact absurd hp2.symm (ne_of_lt hj'_lt)
        · exact absurd (lt_trans hj'_lt (superTarget_strictMono hk hgt ht hp2)) (lt_irrefl _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt,
        mem_superSubsets_iff.mpr ⟨hw, by rw [hp2]; rfl⟩⟩
    · intro a ha b hb hab
      have hnb_a := nonbot_of_drop_eq_map hc hw ((hL₀ a).symm.trans (Finset.mem_filter.mp ha).2)
      have hnb_b := nonbot_of_drop_eq_map hc hw ((hL₀ b).symm.trans (Finset.mem_filter.mp hb).2)
      have hpa := (existsUnique_super_pred hk hc hnb_a).choose_spec.1
      have hpb := (existsUnique_super_pred hk hc hnb_b).choose_spec.1
      have hwa : (existsUnique_super_pred hk hc hnb_a).choose.2 = w :=
        List.map_injective_iff.mpr WithBot.coe_injective
          ((drop_of_superTarget hk hc hpa.1 hpa.2).symm.trans
            ((hL₀ a).symm.trans (Finset.mem_filter.mp ha).2))
      have hwb : (existsUnique_super_pred hk hc hnb_b).choose.2 = w :=
        List.map_injective_iff.mpr WithBot.coe_injective
          ((drop_of_superTarget hk hc hpb.1 hpb.2).symm.trans
            ((hL₀ b).symm.trans (Finset.mem_filter.mp hb).2))
      have hpa' : superTarget k Ts (existsUnique_super_pred hk hc hnb_a).choose.1 w = some a :=
        hwa ▸ hpa.2
      have hpb' : superTarget k Ts (existsUnique_super_pred hk hc hnb_b).choose.1 w = some b :=
        hwb ▸ hpb.2
      rw [hab] at hpa'
      exact Option.some.inj (hpa'.symm.trans hpb')
    · intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_superSubsets_iff,
        Option.isSome_iff_exists] at hi'
      rcases hi' with ⟨hilt, _, j', hj'⟩
      have hj'_lt : j' < j := superTarget_strictMono hk hilt hj' ht
      have hsuf' : List.ofFn (L₀ j') = w.map (↑) :=
        (hL₀ j').trans (drop_of_superTarget hk hc hw hj')
      have hj'_mem : j' ∈ eqSuf :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_lt⟩, hsuf'⟩
      refine ⟨j', hj'_mem, ?_⟩
      have hnb := nonbot_of_drop_eq_map hc hw ((hL₀ j').symm.trans hsuf')
      have huniq := (existsUnique_super_pred hk hc hnb).choose_spec.2 (i', w) ⟨hw, hj'⟩
      exact congrArg Prod.fst huniq.symm
  rw [← hcard_prevJ, hprev_eq, Finset.card_union_of_disjoint hdisj, hcard_eqSuf]
  rfl

/-- Total number of `c`-super-alphabet edges is at most `n`. -/
theorem sum_superSubsets_card_le {k c : ℕ} (hk : 0 < k) (hc : c ≤ k) (Ts : Finset (List α)) :
    ∑ i : Fin (sbwtSize k Ts), (superSubsets k Ts c i).card ≤ sbwtSize k Ts := by
  let edges := Finset.sigma (Finset.univ : Finset (Fin (sbwtSize k Ts))) (superSubsets k Ts c)
  have hsum : edges.card = ∑ i : Fin (sbwtSize k Ts), (superSubsets k Ts c i).card :=
    Finset.card_sigma _ _
  rw [← hsum]
  have hle : edges.card ≤ (Finset.univ : Finset (Fin (sbwtSize k Ts))).card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (superTarget k Ts p.1 p.2).getD ⟨0, sbwtSize_pos k Ts⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, edges, Finset.mem_sigma, Finset.mem_univ, true_and,
      mem_superSubsets_iff, Option.isSome_iff_exists] at hp1 hp2
    rcases hp1 with ⟨hw1, j1, hj1⟩
    rcases hp2 with ⟨hw2, j2, hj2⟩
    simp only [hj1, hj2, Option.getD_some] at heq
    subst heq
    have hnb := nonbot_of_drop_eq_map hc hw1 (drop_of_superTarget hk hc hw1 hj1)
    have h1 := (existsUnique_super_pred hk hc hnb).choose_spec.2 (p1.1, p1.2) ⟨hw1, hj1⟩
    have h2 := (existsUnique_super_pred hk hc hnb).choose_spec.2 (p2.1, p2.2) ⟨hw2, hj2⟩
    have hp := h1.trans h2.symm
    rcases p1 with ⟨i1, w1⟩; rcases p2 with ⟨i2, w2⟩
    simp only [Prod.mk.injEq] at hp
    exact Sigma.ext hp.1 (heq_of_eq hp.2)
  simpa only [Finset.card_fin] using hle

/-- Propagation of super-characters using the concatenated representation `(V, B)` of the
`c`-super-alphabet SBWT and the super-$C$ array (`main.tex:369-371`). Scans `V` and `B` in
tandem, tracking the current subset index `v`, advancing `C'[w]` and writing `P[C'[w]] ← L[v]`. -/
def superPropagateScan {n c : ℕ} (L : Fin n → (Fin c → WithBot α)) :
    ℕ → List (List α) → List Bool →
      (Fin n → (Fin c → WithBot α)) × (List α → ℕ) →
      (Fin n → (Fin c → WithBot α)) × (List α → ℕ)
  | _, _, [], st => st
  | v, vs, true :: bs, st => superPropagateScan L (v + 1) vs bs st
  | _, [], false :: _, st => st
  | v, w :: vs, false :: bs, st =>
    let idx := v - 1
    let pos := st.2 w
    let P' :=
      if h1 : idx < n then
        if h2 : pos < n then Function.update st.1 ⟨pos, h2⟩ (L ⟨idx, h1⟩) else st.1
      else st.1
    superPropagateScan L v vs bs (P', Function.update st.2 w (pos + 1))

/-- One full super-character propagation step from the concatenated super-SBWT `(V, B)`
and super-$C$ array `Csup` (`main.tex:369-371`). -/
def superPropagateConcat {n c : ℕ} (V : List (List α)) (B : List Bool)
    (Csup : List α → ℕ) (L : Fin n → (Fin c → WithBot α)) :
    Fin n → (Fin c → WithBot α) :=
  (superPropagateScan L 0 V B (fun _ _ ↦ ⊥, Csup)).1

/-- Right-to-left mismatch scan inside a `c`-character super-symbol (`main.tex:373`):
returns `some t` for the smallest `t < c` (offset from right) where `u (c - 1 - t) ≠ v (c - 1 - t)`,
or `none` if `u = v`. -/
def firstSuperMismatch {c : ℕ} (u v : Fin c → WithBot α) : Option ℕ :=
  let rec go : ℕ → Option ℕ
    | 0 => none
    | m + 1 =>
      if h : c - 1 - (c - 1 - m) < c then
        if u ⟨c - 1 - (c - 1 - m), h⟩ ≠ v ⟨c - 1 - (c - 1 - m), h⟩ then some (c - 1 - m)
        else go m
      else none
  go c

omit [Fintype α] in
private theorem firstSuperMismatch_go_spec {c : ℕ} (u v : Fin c → WithBot α) :
    ∀ m, m ≤ c →
      (firstSuperMismatch.go u v m = none ↔
        ∀ t, c - m ≤ t → (ht : t < c) →
          u ⟨c - 1 - t, by omega⟩ = v ⟨c - 1 - t, by omega⟩) ∧
      (∀ t, firstSuperMismatch.go u v m = some t ↔
        c - m ≤ t ∧ ∃ (ht : t < c),
          u ⟨c - 1 - t, by omega⟩ ≠ v ⟨c - 1 - t, by omega⟩ ∧
          ∀ s, c - m ≤ s → s < t →
            u ⟨c - 1 - s, by omega⟩ = v ⟨c - 1 - s, by omega⟩) := by
  intro m hm
  induction m with
  | zero =>
    unfold firstSuperMismatch.go
    simp only [Nat.sub_zero, reduceCtorEq, false_iff, true_iff]
    refine ⟨fun t hge ht ↦ absurd hge (by omega), fun t ⟨hge, ht, _, _⟩ ↦ by omega⟩
  | succ m ih =>
    obtain ⟨ih_none, ih_some⟩ := ih (by omega)
    have ht_lt : c - 1 - m < c := by omega
    constructor
    · rw [firstSuperMismatch.go]
      simp only [show c - 1 - (c - 1 - m) < c by omega, ↓reduceDIte]
      split_ifs with hne
      · simp only [false_iff, not_forall]
        exact ⟨c - 1 - m, by omega, ht_lt, hne⟩
      · rw [not_not] at hne
        rw [ih_none]
        constructor
        · intro hall t hge ht
          by_cases hteq : t = c - 1 - m
          · subst hteq; exact hne
          · exact hall t (by omega) ht
        · intro hall t hge ht
          exact hall t (by omega) ht
    · intro t
      rw [firstSuperMismatch.go]
      simp only [show c - 1 - (c - 1 - m) < c by omega, ↓reduceDIte]
      split_ifs with hne
      · simp only [Option.some.injEq]
        constructor
        · intro heq
          subst heq
          exact ⟨by omega, ht_lt, hne, fun s hge hlt ↦ by omega⟩
        · rintro ⟨hge, ht, hne_t, hprev⟩
          by_contra hne_eq
          exact hne (hprev (c - 1 - m) (by omega) (by omega))
      · rw [not_not] at hne
        rw [ih_some t]
        constructor
        · rintro ⟨hge, ht, hne_t, hprev⟩
          refine ⟨by omega, ht, hne_t, fun s hs1 hs2 ↦ ?_⟩
          by_cases hseq : s = c - 1 - m
          · subst hseq; exact hne
          · exact hprev s (by omega) hs2
        · rintro ⟨hge, ht, hne_t, hprev⟩
          have hne_m : t ≠ c - 1 - m := fun h ↦ hne_t (by subst h; exact hne)
          exact ⟨by omega, ht, hne_t, fun s hs1 hs2 ↦ hprev s (by omega) hs2⟩

/-- State of the super-alphabet LCS algorithm during Phase 2 (`main.tex:368-373`). -/
@[ext]
structure SuperLCSState (α : Type*) (n c : ℕ) where
  /-- Current LCS array entries. -/
  lcs : Fin n → ℕ
  /-- Flags marking positions whose LCS entry is already finalized. -/
  mismatches : Fin n → Bool
  /-- Current super-character array `L` (each entry holds `c` symbols of `WithBot α`). -/
  curL : Fin n → (Fin c → WithBot α)
  /-- Cumulative elementary operation count (packed word comparisons + character mismatch checks
  + concatenated SBWT scan steps). -/
  steps : ℕ

/-- One super-round (step size `c`) of the super-alphabet algorithm at base offset `r`
(`main.tex:368-373`): propagates `L` by `c` steps via `(V, B)` and checks mismatches only at
positions where `mismatches i = false` and `L i ≠ L (i - 1)`. -/
def superLCSRound {n c : ℕ} (V : List (List α)) (B : List Bool)
    (Csup : List α → ℕ) (r : ℕ) (st : SuperLCSState α n c) : SuperLCSState α n c :=
  let nextL := superPropagateConcat V B Csup st.curL
  let newlyFinalized : Finset (Fin n) :=
    Finset.univ.filter fun i ↦
      0 < i.val ∧ st.mismatches i = false ∧
      ∃ (h : 0 < i.val), nextL i ≠ nextL ⟨i.val - 1, by omega⟩
  let newMismatches : Fin n → Bool := fun i ↦
    if h : 0 < i.val then
      st.mismatches i || decide (nextL i ≠ nextL ⟨i.val - 1, by omega⟩)
    else
      st.mismatches i
  let newLcs : Fin n → ℕ := fun i ↦
    if h : 0 < i.val then
      if !st.mismatches i then
        match firstSuperMismatch (nextL i) (nextL ⟨i.val - 1, by omega⟩) with
        | some t => r + t
        | none => st.lcs i
      else
        st.lcs i
    else
      st.lcs i
  { lcs := newLcs
    mismatches := newMismatches
    curL := nextL
    steps := st.steps + V.length + B.length + (n - 1) + c * newlyFinalized.card }

/-- Runs `m` Phase-2 super-rounds (at offsets `c, 2c, ..., m * c`) starting from Phase 1. -/
def superLCSPhase2 {n c : ℕ} (V : List (List α)) (B : List Bool)
    (Csup : List α → ℕ) (init : SuperLCSState α n c) : ℕ → SuperLCSState α n c
  | 0 => init
  | m + 1 => superLCSRound V B Csup ((m + 1) * c) (superLCSPhase2 V B Csup init m)

/-- Phase-1 initial state for the super-alphabet algorithm (`main.tex:357-362`): runs `c` rounds
of Algorithm 1 to compute `LCS < c` and assemble the `c`-character suffix `L₀` of each $k$-mer. -/
def superLCSPhase1 {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (c : ℕ) :
    SuperLCSState α n c :=
  let st := basicLCSLoop M C c
  let L₀ : Fin n → (Fin c → WithBot α) := fun j idx ↦
    (basicLCSLoop M C (c - 1 - idx.val)).curL j
  { lcs := st.lcs
    mismatches := st.mismatches
    curL := L₀
    steps := st.steps }

/-- Full Section 4 super-alphabet LCS algorithm (`main.tex:357-373`) with block size `c`
(`1 ≤ c ≤ k`): Phase 1 executes `c` basic rounds, builds the concatenated `c`-super-alphabet
SBWT `(V, B)` and super-$C$ array, and Phase 2 executes `⌈(k - c) / c⌉` super-rounds. -/
def superAlphabetLCSAlgo (k c : ℕ) (Ts : Finset (List α)) : List ℕ :=
  let init := superLCSPhase1 (plainMatrixSBWT k Ts) (cArray k Ts) c
  let Csup := superCArrayFromL init.curL
  let conc := concatSBWT (superSubsets k Ts c)
  let rounds := (k - c + c - 1) / c
  List.ofFn (superLCSPhase2 conc.1 conc.2 Csup init rounds).lcs

/-- Total elementary operation count of `superAlphabetLCSAlgo`. -/
def superAlphabetLCSSteps (k c : ℕ) (Ts : Finset (List α)) : ℕ :=
  let init := superLCSPhase1 (plainMatrixSBWT k Ts) (cArray k Ts) c
  let Csup := superCArrayFromL init.curL
  let conc := concatSBWT (superSubsets k Ts c)
  let rounds := (k - c + c - 1) / c
  (superLCSPhase2 conc.1 conc.2 Csup init rounds).steps

/-! ### Correctness of `superPropagateConcat` and `superAlphabetLCSAlgo` -/

omit [Fintype α] in
private theorem superPropagateScan_run {n c : ℕ}
    (L : Fin n → (Fin c → WithBot α)) (v : ℕ) (hv : v < n) :
    ∀ (ws : List (List α)) (vs : List (List α)) (bs : List Bool)
      (st : (Fin n → (Fin c → WithBot α)) × (List α → ℕ)),
      superPropagateScan L (v + 1) (ws ++ vs) (List.replicate ws.length false ++ bs) st =
        superPropagateScan L (v + 1) vs bs
          (ws.foldl (fun s w ↦
            let pos := s.2 w
            let P' := if h : pos < n then Function.update s.1 ⟨pos, h⟩ (L ⟨v, hv⟩) else s.1
            (P', Function.update s.2 w (pos + 1))) st)
  | [], vs, bs, st => by
    simp only [List.nil_append, List.length_nil, List.replicate_zero, List.foldl_nil]
  | w :: ws, vs, bs, st => by
    simp only [List.cons_append, List.length_cons, List.replicate_succ, superPropagateScan,
      Nat.add_sub_cancel, hv, ↓reduceDIte, List.foldl_cons]
    exact superPropagateScan_run L v hv ws vs bs _

omit [Fintype α] in
private theorem foldl_superScan_snd {n c : ℕ} (val : Fin c → WithBot α)
    (ws : List (List α)) (hnd : ws.Nodup)
    (st : (Fin n → (Fin c → WithBot α)) × (List α → ℕ)) (w : List α) :
    (ws.foldl (fun s u ↦
      let pos := s.2 u
      let P' := if h : pos < n then Function.update s.1 ⟨pos, h⟩ val else s.1
      (P', Function.update s.2 u (pos + 1))) st).2 w =
      st.2 w + if w ∈ ws then 1 else 0 := by
  induction ws generalizing st with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte, Nat.add_zero]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    by_cases hwa : w = a
    · subst hwa
      simp only [Function.update_self, hnd.1, ↓reduceIte, Nat.add_zero, List.mem_cons, true_or]
    · simp only [Function.update_of_ne hwa, List.mem_cons, hwa, false_or]

omit [Fintype α] in
private theorem foldl_superScan_fst {n c : ℕ} (val : Fin c → WithBot α)
    (ws : List (List α)) (hnd : ws.Nodup)
    (st : (Fin n → (Fin c → WithBot α)) × (List α → ℕ))
    (j : Fin n) :
    (ws.foldl (fun s u ↦
      let pos := s.2 u
      let P' := if h : pos < n then Function.update s.1 ⟨pos, h⟩ val else s.1
      (P', Function.update s.2 u (pos + 1))) st).1 j =
      if ∃ u ∈ ws, st.2 u = j.val then val else st.1 j := by
  induction ws generalizing st with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, ↓reduceIte]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    have hst_snd : ∀ u ∈ t, (Function.update st.2 a (st.2 a + 1)) u = st.2 u := by
      intro u hu
      exact Function.update_of_ne (fun (h : u = a) ↦ hnd.1 (h ▸ hu)) _ _
    by_cases ht : ∃ u ∈ t, (Function.update st.2 a (st.2 a + 1)) u = j.val
    · have hcons : ∃ u ∈ a :: t, st.2 u = j.val := by
        rcases ht with ⟨u, hu, hpos⟩
        rw [hst_snd u hu] at hpos
        exact ⟨u, List.mem_cons_of_mem a hu, hpos⟩
      simp only [ht, hcons, ↓reduceIte]
    · by_cases hcons : ∃ u ∈ a :: t, st.2 u = j.val
      · simp only [ht, hcons, ↓reduceIte]
        rcases hcons with ⟨u, hu, hpos⟩
        have hua : u = a := by
          rcases List.mem_cons.mp hu with rfl | hut
          · rfl
          · exact absurd ⟨u, hut, by rw [hst_snd u hut]; exact hpos⟩ ht
        subst hua
        have hjlt : st.2 u < n := hpos ▸ j.isLt
        simp only [hjlt, ↓reduceDIte]
        have hfin : (⟨st.2 u, hjlt⟩ : Fin n) = j := Fin.ext hpos
        rw [hfin, Function.update_self]
      · simp only [ht, hcons, ↓reduceIte]
        by_cases hlt : st.2 a < n
        · simp only [hlt, ↓reduceDIte]
          have hne : j ≠ ⟨st.2 a, hlt⟩ := fun heq ↦
            hcons ⟨a, List.mem_cons_self, (congrArg Fin.val heq).symm⟩
          exact Function.update_of_ne hne _ _
        · simp only [hlt, ↓reduceDIte]

omit [Fintype α] in
private theorem superPropagateScan_prefix {n c : ℕ} (X : Fin n → Finset (List α))
    (L : Fin n → (Fin c → WithBot α)) (Csup : List α → ℕ) :
    ∀ t, t ≤ n →
      let subRange := (List.finRange n).take t
      let V := subRange.flatMap fun i ↦ (X i).sort (· ≤ ·)
      let B := subRange.flatMap fun i ↦ true :: List.replicate (X i).card false
      let res := superPropagateScan L 0 V B (fun _ _ ↦ ⊥, Csup)
      (∀ w : List α,
        res.2 w = Csup w + ((Finset.univ : Finset (Fin n)).filter
          fun i ↦ i.val < t ∧ w ∈ X i).card) ∧
      (∀ j : Fin n,
        (∀ i₁ i₂ : Fin n, ∀ w₁ w₂ : List α,
          w₁ ∈ X i₁ → w₂ ∈ X i₂ →
          Csup w₁ + ((Finset.univ : Finset (Fin n)).filter
            fun i ↦ i.val < i₁.val ∧ w₁ ∈ X i).card =
          Csup w₂ + ((Finset.univ : Finset (Fin n)).filter
            fun i ↦ i.val < i₂.val ∧ w₂ ∈ X i).card →
          i₁ = i₂ ∧ w₁ = w₂) →
        (∀ (i : Fin n) (w : List α), i.val < t → w ∈ X i →
          Csup w + ((Finset.univ : Finset (Fin n)).filter
            fun i' ↦ i'.val < i.val ∧ w ∈ X i').card = j.val →
          res.1 j = L i) ∧
        ((∀ (i : Fin n) (w : List α), i.val < t → w ∈ X i →
          Csup w + ((Finset.univ : Finset (Fin n)).filter
            fun i' ↦ i'.val < i.val ∧ w ∈ X i').card ≠ j.val) →
          res.1 j = fun _ ↦ ⊥)) := by
  intro t ht
  have hstep_gen :
      ∀ (m : ℕ), m ≤ n → ∀ (vs : List (List α)) (bs : List Bool)
        (st : (Fin n → (Fin c → WithBot α)) × (List α → ℕ)),
        let sub := (List.finRange n).take m
        let Vm := sub.flatMap fun i ↦ (X i).sort (· ≤ ·)
        let Bm := sub.flatMap fun i ↦ true :: List.replicate (X i).card false
        superPropagateScan L 0 (Vm ++ vs) (Bm ++ bs) st =
          superPropagateScan L m vs bs
            (sub.foldl (fun s i ↦
              ((X i).sort (· ≤ ·)).foldl (fun s' u ↦
                let pos := s'.2 u
                let P' := if h : pos < n then Function.update s'.1 ⟨pos, h⟩ (L i) else s'.1
                (P', Function.update s'.2 u (pos + 1))) s) st) := by
    intro m
    induction m with
    | zero =>
      intro _ vs bs st
      simp only [List.take_zero, List.flatMap_nil, List.nil_append, List.foldl_nil]
    | succ m ih =>
      intro hm vs bs st
      have hm_lt : m < n := by omega
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm_lt⟩] := by
        have hlen : m < (List.finRange n).length := by rw [List.length_finRange]; exact hm_lt
        rw [List.take_succ_eq_append_getElem hlen, List.getElem_finRange, Fin.cast_mk]
      simp only [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      simp only [List.cons_append, superPropagateScan]
      have hlen_sort : ((X ⟨m, hm_lt⟩).sort (· ≤ ·)).length = (X ⟨m, hm_lt⟩).card :=
        Finset.length_sort (· ≤ ·)
      rw [← hlen_sort]
      exact superPropagateScan_run L m hm_lt ((X ⟨m, hm_lt⟩).sort (· ≤ ·)) vs bs _
  have hrewrite := hstep_gen t ht [] [] (fun _ _ ↦ ⊥, Csup)
  simp only [List.append_nil, superPropagateScan] at hrewrite
  dsimp only
  rw [hrewrite]
  clear hrewrite hstep_gen
  induction t with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty, Nat.add_zero, IsEmpty.forall_iff, implies_true, and_self]
  | succ t ih =>
    have ht_lt : t < n := by omega
    obtain ⟨ih_snd, ih_fst⟩ := ih (by omega)
    have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht_lt⟩] := by
      have hlen : t < (List.finRange n).length := by rw [List.length_finRange]; exact ht_lt
      rw [List.take_succ_eq_append_getElem hlen, List.getElem_finRange, Fin.cast_mk]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let st : (Fin n → (Fin c → WithBot α)) × (List α → ℕ) :=
      ((List.finRange n).take t).foldl (fun s i ↦
        ((X i).sort (· ≤ ·)).foldl (fun s' u ↦
          let pos := s'.2 u
          let P' := if h : pos < n then Function.update s'.1 ⟨pos, h⟩ (L i) else s'.1
          (P', Function.update s'.2 u (pos + 1))) s) (fun _ _ ↦ ⊥, Csup)
    have hcard_succ : ∀ w : List α,
        ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < t + 1 ∧ w ∈ X i).card =
        ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < t ∧ w ∈ X i).card +
          if w ∈ X ⟨t, ht_lt⟩ then 1 else 0 := by
      intro w
      by_cases hw : w ∈ X ⟨t, ht_lt⟩
      · have hset : ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < t + 1 ∧ w ∈ X i) =
            insert ⟨t, ht_lt⟩ ((Finset.univ : Finset (Fin n)).filter
              fun i ↦ i.val < t ∧ w ∈ X i) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hwi⟩
            by_cases heq : i.val = t
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, hwi⟩
          · rintro (heq | ⟨hlt, hwi⟩)
            · refine ⟨by omega, ?_⟩
              have : i = ⟨t, ht_lt⟩ := Fin.ext heq
              rwa [this]
            · exact ⟨by omega, hwi⟩
        have hnot : (⟨t, ht_lt⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter
            fun i ↦ i.val < t ∧ w ∈ X i := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, false_and,
            not_false_eq_true]
        rw [hset, Finset.card_insert_of_notMem hnot]
        simp only [hw, ↓reduceIte]
      · have hset : ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < t + 1 ∧ w ∈ X i) =
            ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < t ∧ w ∈ X i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hwi⟩
            refine ⟨?_, hwi⟩
            by_contra hge
            have : i = ⟨t, ht_lt⟩ := Fin.ext (show i.val = t by omega)
            rw [this] at hwi
            exact hw hwi
          · rintro ⟨hlt, hwi⟩; exact ⟨by omega, hwi⟩
        rw [hset]
        simp only [hw, ↓reduceIte, Nat.add_zero]
    constructor
    · intro w
      rw [foldl_superScan_snd (L ⟨t, ht_lt⟩) _ ((X ⟨t, ht_lt⟩).sort_nodup (· ≤ ·)) st w,
        ih_snd w, hcard_succ w]
      simp only [Finset.mem_sort]
      omega
    · intro j huniq
      rw [foldl_superScan_fst (L ⟨t, ht_lt⟩) _ ((X ⟨t, ht_lt⟩).sort_nodup (· ≤ ·)) st j]
      constructor
      · intro i w hilt hw hpos
        by_cases hcur : ∃ u ∈ (X ⟨t, ht_lt⟩).sort (· ≤ ·), st.2 u = j.val
        · simp only [hcur, ↓reduceIte]
          rcases hcur with ⟨u, hu, hu_pos⟩
          rw [Finset.mem_sort] at hu
          rw [ih_snd u] at hu_pos
          have ⟨hi_eq, _⟩ := huniq ⟨t, ht_lt⟩ i u w hu hw (hu_pos.trans hpos.symm)
          rw [hi_eq]
        · simp only [hcur, ↓reduceIte]
          have hit : i.val < t := by
            by_contra hge
            have hieq : i = ⟨t, ht_lt⟩ := Fin.ext (show i.val = t by omega)
            subst hieq
            exact hcur ⟨w, (Finset.mem_sort (· ≤ ·)).mpr hw, by rw [ih_snd w]; exact hpos⟩
          exact (ih_fst j huniq).1 i w hit hw hpos
      · intro hnone
        have hncur : ¬ ∃ u ∈ (X ⟨t, ht_lt⟩).sort (· ≤ ·), st.2 u = j.val := by
          rintro ⟨u, hu, hpos⟩
          rw [Finset.mem_sort] at hu
          rw [ih_snd u] at hpos
          exact hnone ⟨t, ht_lt⟩ u (Nat.lt_succ_self t) hu hpos
        simp only [hncur, ↓reduceIte]
        exact (ih_fst j huniq).2 fun i w hit hw ↦ hnone i w (by omega) hw

/-- Super-character invariant across Phase-2 rounds: after `m` super-rounds, for every `j : Fin n`
and every offset `t < c` with `m * c + t < k`, the `(c - 1 - t)`-th symbol of `curL j` equals
`(sortedKmer k Ts j)[k - 1 - (m * c + t)]`. -/
theorem superLCSPhase2_curL {k c : ℕ} (hk : 0 < k) (hc_pos : 0 < c) (hc : c ≤ k)
    (Ts : Finset (List α)) :
    let init := superLCSPhase1 (plainMatrixSBWT k Ts) (cArray k Ts) c
    let Csup := superCArrayFromL init.curL
    let conc := concatSBWT (superSubsets k Ts c)
    ∀ (m : ℕ) (j : Fin (sbwtSize k Ts)) (t : ℕ) (ht : t < c),
      m * c + t < k →
      (superLCSPhase2 conc.1 conc.2 Csup init m).curL j ⟨c - 1 - t, by omega⟩ =
        (sortedKmer k Ts j)[k - 1 - (m * c + t)]'(by rw [length_sortedKmer]; omega) := by
  intro init Csup conc m
  have hL₀ : ∀ j : Fin (sbwtSize k Ts),
      List.ofFn (init.curL j) = (sortedKmer k Ts j).drop (k - c) := by
    intro j
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_drop, length_sortedKmer]; omega
    · intro idx hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.getElem_drop, init, superLCSPhase1]
      rw [basicLCSLoop_curL hk Ts (c - 1 - idx) (by omega) j]
      congr 1
      omega
  have huniq : ∀ (i₁ i₂ : Fin (sbwtSize k Ts)) (w₁ w₂ : List α),
      w₁ ∈ superSubsets k Ts c i₁ → w₂ ∈ superSubsets k Ts c i₂ →
      Csup w₁ + superRank k Ts c w₁ i₁.val = Csup w₂ + superRank k Ts c w₂ i₂.val →
      i₁ = i₂ ∧ w₁ = w₂ := by
    intro i₁ i₂ w₁ w₂ hw₁ hw₂ heq
    rw [mem_superSubsets_iff, Option.isSome_iff_exists] at hw₁ hw₂
    rcases hw₁ with ⟨hl1, j₁, hj₁⟩
    rcases hw₂ with ⟨hl2, j₂, hj₂⟩
    have hr1 := super_rank_target hk hc hL₀ hl1 hj₁
    have hr2 := super_rank_target hk hc hL₀ hl2 hj₂
    have hjeq : j₁ = j₂ := Fin.ext (by rw [hr1, hr2]; exact heq)
    subst hjeq
    have hnb := nonbot_of_drop_eq_map hc hl1 (drop_of_superTarget hk hc hl1 hj₁)
    have h1 := (existsUnique_super_pred hk hc hnb).choose_spec.2 (i₁, w₁) ⟨hl1, hj₁⟩
    have h2 := (existsUnique_super_pred hk hc hnb).choose_spec.2 (i₂, w₂) ⟨hl2, hj₂⟩
    have hp := h1.trans h2.symm
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  induction m with
  | zero =>
    intro j t ht _
    simp only [superLCSPhase2, init, superLCSPhase1, zero_mul, Nat.zero_add]
    rw [basicLCSLoop_curL hk Ts (c - 1 - (c - 1 - t)) (by omega) j]
    congr 1
    omega
  | succ m ih =>
    intro j t ht hlt_k
    simp only [superLCSPhase2, superLCSRound, superPropagateConcat]
    have hscan := (superPropagateScan_prefix (superSubsets k Ts c)
      (superLCSPhase2 conc.1 conc.2 Csup init m).curL Csup (sbwtSize k Ts) le_rfl).2 j huniq
    have htake : (List.finRange (sbwtSize k Ts)).take (sbwtSize k Ts) =
        List.finRange (sbwtSize k Ts) :=
      List.take_of_length_le (by rw [List.length_finRange])
    rw [htake] at hscan
    rcases hscan with ⟨hscan_hit, hscan_miss⟩
    by_cases hnb : ∀ (s : ℕ) (hs : s < c),
        (sortedKmer k Ts j)[k - 1 - s]'(by rw [length_sortedKmer]; omega) ≠ ⊥
    · obtain ⟨⟨i, w⟩, ⟨hw_len, hiw⟩, _⟩ := existsUnique_super_pred hk hc hnb
      dsimp only at hw_len hiw
      have hw_sub : w ∈ superSubsets k Ts c i :=
        mem_superSubsets_iff.mpr ⟨hw_len, by rw [hiw]; rfl⟩
      have htarget := super_rank_target hk hc hL₀ hw_len hiw
      have hval := hscan_hit i w i.isLt hw_sub htarget.symm
      change (superPropagateScan (superLCSPhase2 conc.1 conc.2 Csup init m).curL 0 conc.1 conc.2
        (fun _ _ ↦ ⊥, Csup)).1 j = _ at hval
      rw [hval, ih i t ht (by nlinarith)]
      have hkj := sortedKmer_of_superTarget hk (by omega) hiw
      have hlen_i := length_sortedKmer k Ts i
      have hlen_j := length_sortedKmer k Ts j
      have hget := congrArg (fun l : List (WithBot α) ↦ l[k - 1 - ((m + 1) * c + t)]?) hkj
      have hmc : (m + 1) * c = m * c + c := by ring
      have hidx_l : k - 1 - ((m + 1) * c + t) < ((sortedKmer k Ts i).drop w.length).length := by
        simp only [List.length_drop, hlen_i, hw_len]; omega
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left hidx_l,
        List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hget
      simp only [Option.some.injEq] at hget
      have hidx_eq : w.length + (k - 1 - ((m + 1) * c + t)) = k - 1 - (m * c + t) := by
        rw [hw_len]; omega
      simpa only [hidx_eq] using hget.symm
    · have hval := hscan_miss fun i w _ hw_sub hpos ↦ by
        rw [mem_superSubsets_iff, Option.isSome_iff_exists] at hw_sub
        rcases hw_sub with ⟨hw_len, j', hj'⟩
        have htarget := super_rank_target hk hc hL₀ hw_len hj'
        have hjeq : j' = j := Fin.ext (by rw [htarget]; exact hpos)
        subst hjeq
        exact hnb (nonbot_of_drop_eq_map hc hw_len (drop_of_superTarget hk hc hw_len hj'))
      change (superPropagateScan (superLCSPhase2 conc.1 conc.2 Csup init m).curL 0 conc.1 conc.2
        (fun _ _ ↦ ⊥, Csup)).1 j = _ at hval
      rw [hval]
      push Not at hnb
      rcases hnb with ⟨s, hs, hbot⟩
      have hlen_j := length_sortedKmer k Ts j
      have hmc : (m + 1) * c = m * c + c := by ring
      exact (getElem_eq_bot_of_le (sortedKmer_mem k Ts j) (by omega) (by omega) hbot).symm

/-- Phase-2 correctness invariant for `mismatches` and `lcs` (`main.tex:371-373`). -/
theorem superLCSPhase2_invariant {k c : ℕ} (hk : 0 < k) (hc_pos : 0 < c) (hc : c ≤ k)
    (Ts : Finset (List α)) :
    let init := superLCSPhase1 (plainMatrixSBWT k Ts) (cArray k Ts) c
    let Csup := superCArrayFromL init.curL
    let conc := concatSBWT (superSubsets k Ts c)
    ∀ (m : ℕ) (j : Fin (sbwtSize k Ts)),
      (superLCSPhase2 conc.1 conc.2 Csup init m).mismatches j =
        decide (0 < j.val ∧ lcsVal k Ts j < (m + 1) * c) ∧
      (0 < j.val ∧ lcsVal k Ts j < (m + 1) * c →
        (superLCSPhase2 conc.1 conc.2 Csup init m).lcs j = lcsVal k Ts j) ∧
      (j.val = 0 → (superLCSPhase2 conc.1 conc.2 Csup init m).lcs j = 0) := by
  intro init Csup conc m
  induction m with
  | zero =>
    intro j
    simp only [superLCSPhase2, init, superLCSPhase1, Nat.zero_add, one_mul]
    exact basicLCSLoop_invariant hk Ts c hc j
  | succ m ih =>
    intro j
    obtain ⟨ih_mis, ih_lcs, ih_zero⟩ := ih j
    by_cases hj : 0 < j.val
    · have hlcs_eq : lcsVal k Ts j =
          lcsLen (sortedKmer k Ts ⟨j.val - 1, by omega⟩) (sortedKmer k Ts j) :=
        lcsVal_of_pos k Ts hj
      have hlen_j := length_sortedKmer k Ts j
      have hlen_prev := length_sortedKmer k Ts ⟨j.val - 1, by omega⟩
      have hlt_k : lcsVal k Ts j < k := lcsVal_lt_k hk j
      have hne_at_lcs : (sortedKmer k Ts j)[k - 1 - lcsVal k Ts j]'(by omega) ≠
          (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - lcsVal k Ts j]'(by omega) := by
        have hlt_colex := sortedKmer_strictMono
          (show (⟨j.val - 1, by omega⟩ : Fin (sbwtSize k Ts)) < j from Fin.mk_lt_mk.mpr (by omega))
        have hlt_el := getElem_lt_of_colexLt hlen_prev hlen_j hlt_colex
        simpa only [hlcs_eq] using ne_of_gt hlt_el
      have heq_below : ∀ s < lcsVal k Ts j,
          (sortedKmer k Ts j)[k - 1 - s]'(by omega) =
          (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - s]'(by omega) := by
        intro s hs
        have h1 := (le_lcsLen_iff_getElem hlen_prev hlen_j (by omega)).mp
          (by rw [← hlcs_eq]) s hs
        exact h1.symm
      set nextL := (superLCSPhase2 conc.1 conc.2 Csup init (m + 1)).curL
      have hnext_eq : superPropagateConcat conc.1 conc.2 Csup
          (superLCSPhase2 conc.1 conc.2 Csup init m).curL = nextL := rfl
      have hnext_j : ∀ (t : ℕ) (ht : t < c), (m + 1) * c + t < k →
          nextL j ⟨c - 1 - t, by omega⟩ =
            (sortedKmer k Ts j)[k - 1 - ((m + 1) * c + t)]'(by rw [length_sortedKmer]; omega) :=
        superLCSPhase2_curL hk hc_pos hc Ts (m + 1) j
      have hnext_prev : ∀ (t : ℕ) (ht : t < c), (m + 1) * c + t < k →
          nextL ⟨j.val - 1, by omega⟩ ⟨c - 1 - t, by omega⟩ =
            (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - ((m + 1) * c + t)]'(by
              rw [length_sortedKmer]; omega) :=
        superLCSPhase2_curL hk hc_pos hc Ts (m + 1) ⟨j.val - 1, by omega⟩
      simp only [superLCSPhase2, superLCSRound, hj, ↓reduceDIte, ih_mis, true_and, hnext_eq]
      by_cases hlt_old : lcsVal k Ts j < (m + 1) * c
      · have hlt_new : lcsVal k Ts j < (m + 1 + 1) * c := by nlinarith
        simp only [hlt_old, hlt_new, decide_true, Bool.true_or, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, true_and]
        exact ⟨fun _ ↦ ih_lcs ⟨hj, hlt_old⟩, fun h0 ↦ absurd h0 (by omega)⟩
      · by_cases hlt_new : lcsVal k Ts j < (m + 1 + 1) * c
        · set tStar := lcsVal k Ts j - (m + 1) * c
          have htStar_lt : tStar < c := by
            have hadd : (m + 1 + 1) * c = (m + 1) * c + c := by ring
            dsimp only [tStar]; omega
          have htStar_eq : (m + 1) * c + tStar = lcsVal k Ts j := by
            dsimp only [tStar]; omega
          have hne_tStar :
              nextL j ⟨c - 1 - tStar, by omega⟩ ≠
              nextL ⟨j.val - 1, by omega⟩ ⟨c - 1 - tStar, by omega⟩ := by
            rw [hnext_j tStar htStar_lt (by omega), hnext_prev tStar htStar_lt (by omega)]
            simpa only [htStar_eq] using hne_at_lcs
          have hne_vec : nextL j ≠ nextL ⟨j.val - 1, by omega⟩ := fun h ↦
            hne_tStar (congrFun h _)
          have hfirst : firstSuperMismatch (nextL j) (nextL ⟨j.val - 1, by omega⟩) = some tStar :=
            by
            rw [firstSuperMismatch, (firstSuperMismatch_go_spec _ _ c le_rfl).2 tStar]
            refine ⟨by omega, htStar_lt, hne_tStar, fun s _ hs ↦ ?_⟩
            rw [hnext_j s (by omega) (by omega), hnext_prev s (by omega) (by omega)]
            exact heq_below ((m + 1) * c + s) (by omega)
          simp only [hlt_old, hlt_new, decide_false, decide_true, Bool.false_or, Bool.not_false,
            ↓reduceIte, decide_eq_true hne_vec, hfirst, true_and]
          exact ⟨fun _ ↦ htStar_eq, fun h0 ↦ absurd h0 (by omega)⟩
        · have heq_vec : nextL j = nextL ⟨j.val - 1, by omega⟩ := by
            funext idx
            set s := c - 1 - idx.val
            have hs_lt : s < c := by omega
            have hidx_eq : (⟨c - 1 - s, by omega⟩ : Fin c) = idx := Fin.ext (by
              have := idx.isLt; dsimp only [s]; omega)
            rw [← hidx_eq, hnext_j s hs_lt (by nlinarith), hnext_prev s hs_lt (by nlinarith)]
            exact heq_below ((m + 1) * c + s) (by nlinarith)
          have hfirst : firstSuperMismatch (nextL j) (nextL ⟨j.val - 1, by omega⟩) = none := by
            rw [firstSuperMismatch, (firstSuperMismatch_go_spec _ _ c le_rfl).1]
            intro s _ hs
            exact congrFun heq_vec _
          simp only [hlt_old, hlt_new, decide_false, Bool.false_or, Bool.not_false, ↓reduceIte,
            decide_eq_false (not_not.mpr heq_vec), hfirst, true_and]
          exact ⟨False.elim, fun h0 ↦ absurd h0 (by omega)⟩
    · simp only [superLCSPhase2, superLCSRound, hj, ↓reduceDIte, ih_mis, false_and, decide_false,
        IsEmpty.forall_iff, true_and]
      exact ih_zero

/-- Correctness of the Section 4 super-alphabet LCS algorithm (`main.tex:357-373`): for any
block size `0 < c ≤ k`, `superAlphabetLCSAlgo k c Ts` computes the exact `lcsArray k Ts`. -/
theorem superAlphabetLCSAlgo_correct {k c : ℕ} (hc_pos : 0 < c) (hc : c ≤ k)
    (Ts : Finset (List α)) :
    superAlphabetLCSAlgo k c Ts = lcsArray k Ts := by
  have hk : 0 < k := by omega
  apply List.ext_getElem
  · simp only [superAlphabetLCSAlgo, length_lcsArray, List.length_ofFn]
  · intro i hi1 _
    simp only [superAlphabetLCSAlgo, List.length_ofFn] at hi1
    simp only [superAlphabetLCSAlgo, List.getElem_ofFn, getElem_lcsArray k Ts hi1]
    set rounds := (k - c + c - 1) / c
    have hcov : k ≤ (rounds + 1) * c := by
      have hkc : k - c + c - 1 = k - 1 := by omega
      have hdiv := Nat.div_add_mod (k - 1) c
      have hmod := Nat.mod_lt (k - 1) hc_pos
      have hreq : rounds = (k - 1) / c := by simp only [rounds, hkc]
      have hmul : ((k - 1) / c + 1) * c = c * ((k - 1) / c) + c := by ring
      rw [hreq, hmul]
      omega
    obtain ⟨_, hlcs, hzero⟩ := superLCSPhase2_invariant hk hc_pos hc Ts rounds ⟨i, hi1⟩
    by_cases hi : 0 < i
    · exact hlcs ⟨hi, Nat.lt_of_lt_of_le (lcsVal_lt_k hk ⟨i, hi1⟩) hcov⟩
    · have hi0 : i = 0 := by omega
      have hfin : (⟨i, hi1⟩ : Fin (sbwtSize k Ts)) = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext hi0
      rw [hzero hi0, hfin, lcsVal_zero]

/-- Amortized operation bound for the Section 4 super-alphabet LCS algorithm (`main.tex:153, 357`):
Phase 1 takes `≤ (σ + 1) * n * (c + 1)` operations, each of the `⌈(k - c) / c⌉` Phase-2 rounds
scans `(V, B)` and compares `n` packed super-characters (`≤ 4 * n` work per round), and the
character-by-character mismatch scans cost at most `c * n` amortized across ALL rounds combined,
giving $O(c n + (k - c) n / c)$ overall for constant alphabet size $\sigma$. -/
theorem superAlphabetLCSSteps_le {k c : ℕ} (hc_pos : 0 < c) (hc : c ≤ k)
    (Ts : Finset (List α)) :
    superAlphabetLCSSteps k c Ts ≤
      (Fintype.card α + 1) * (sbwtSize k Ts * (c + 1)) +
      ((k - c + c - 1) / c) * (4 * sbwtSize k Ts) +
      c * sbwtSize k Ts := by
  have hk : 0 < k := by omega
  set init := superLCSPhase1 (plainMatrixSBWT k Ts) (cArray k Ts) c
  set Csup := superCArrayFromL init.curL
  set conc := concatSBWT (superSubsets k Ts c)
  have hV_le : conc.1.length ≤ sbwtSize k Ts := by
    rw [length_concatSBWT_fst]
    exact sum_superSubsets_card_le hk hc Ts
  have hB_le : conc.2.length ≤ 2 * sbwtSize k Ts := by
    rw [length_concatSBWT_snd]
    have := sum_superSubsets_card_le hk hc Ts
    omega
  have hphase2_amort : ∀ m : ℕ,
      (superLCSPhase2 conc.1 conc.2 Csup init m).steps ≤
        init.steps + m * (4 * sbwtSize k Ts) +
        c * ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
          fun i ↦ (superLCSPhase2 conc.1 conc.2 Csup init m).mismatches i = true).card := by
    intro m
    induction m with
    | zero =>
      simp only [superLCSPhase2, zero_mul, Nat.add_zero]
      exact Nat.le_add_right _ _
    | succ m ih =>
      simp only [superLCSPhase2, superLCSRound]
      set st := superLCSPhase2 conc.1 conc.2 Csup init m
      let S_old := (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
        fun i ↦ st.mismatches i = true
      let S_new := (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
        fun i ↦ 0 < i.val ∧ st.mismatches i = false ∧
          ∃ (h : 0 < i.val), superPropagateConcat conc.1 conc.2 Csup st.curL i ≠
            superPropagateConcat conc.1 conc.2 Csup st.curL ⟨i.val - 1, by omega⟩
      let S_tot := (Finset.univ : Finset (Fin (sbwtSize k Ts))).filter
        fun i ↦ (if h : 0 < i.val then
          st.mismatches i || decide (superPropagateConcat conc.1 conc.2 Csup st.curL i ≠
            superPropagateConcat conc.1 conc.2 Csup st.curL ⟨i.val - 1, by omega⟩)
          else st.mismatches i) = true
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [S_old, S_new, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2.2.1
      have hsub : S_old ∪ S_new ⊆ S_tot := by
        intro i hi
        simp only [S_old, S_new, S_tot, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        rcases hi with h1 | ⟨hpos, _, _, hne⟩
        · by_cases hp : 0 < i.val
          · simp only [hp, ↓reduceDIte, h1, Bool.true_or]
          · simp only [hp, ↓reduceDIte, h1]
        · simp only [hpos, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr hne
      have hcard_le : S_old.card + S_new.card ≤ S_tot.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      change st.steps + conc.1.length + conc.2.length + (sbwtSize k Ts - 1) + c * S_new.card ≤
        init.steps + (m + 1) * (4 * sbwtSize k Ts) + c * S_tot.card
      have hsub1 : sbwtSize k Ts - 1 ≤ sbwtSize k Ts := Nat.sub_le _ _
      nlinarith
  have htot := hphase2_amort ((k - c + c - 1) / c)
  have hinit : init.steps ≤ (Fintype.card α + 1) * (sbwtSize k Ts * (c + 1)) := by
    have h1 : init.steps = basicLCSSteps (plainMatrixSBWT k Ts) (cArray k Ts) c := by
      simp only [init, superLCSPhase1, basicLCSSteps_eq_loop_steps]
    rw [h1]
    exact basicLCSSteps_le (plainMatrixSBWT k Ts) (cArray k Ts) c
  have hcard_univ :
      ((Finset.univ : Finset (Fin (sbwtSize k Ts))).filter fun i ↦
        (superLCSPhase2 conc.1 conc.2 Csup init ((k - c + c - 1) / c)).mismatches i = true).card
        ≤ sbwtSize k Ts := by
    calc _ ≤ (Finset.univ : Finset (Fin (sbwtSize k Ts))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = sbwtSize k Ts := Finset.card_fin _
  change (superLCSPhase2 conc.1 conc.2 Csup init ((k - c + c - 1) / c)).steps ≤ _
  nlinarith

/-- Explicit $c = 2$ specialization matching the `SA-2` algorithm (`main.tex:360-373, 464`). -/
theorem superAlphabetLCSAlgo_two_correct {k : ℕ} (hk : 2 ≤ k) (Ts : Finset (List α)) :
    superAlphabetLCSAlgo k 2 Ts = lcsArray k Ts :=
  superAlphabetLCSAlgo_correct (by omega) hk Ts

end SuperAlphabet

end Papers.arxiv_2306_04850

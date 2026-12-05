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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2306_04850.SBWTProperties
import Mathlib.Tactic.Linarith

/-!
# Basic $O(nk)$-Time LCS Array Construction (Section 3, Algorithm 1)

This module formalizes Section 3 (`sec:basic`, Algorithm 1 `alg:subsetWT_rank_query`,
`main.tex:290-336`) of Alanko, Biagi, and Puglisi (`arXiv:2306.04850`), including both full
$k$-spectrum recovery from the plain matrix SBWT `(M, C)` (`main.tex:293-296`) and the basic
$O(n \sigma k)$-time ($O(nk)$ for constant alphabet size $\sigma$) LCS array construction
algorithm.

## Main definitions

* `basicPropagateStep`: one column-by-column propagation scan of the plain matrix SBWT `M` using a
  mutable copy `C'` of the $C$ array (`main.tex:316-325`).
* `basicInitL`: initialization of the last-character array `L` from `(M, C)` (`main.tex:306`).
* `BasicLCSState`, `basicLCSLoop`, `basicLCSAlgo`: faithful implementation of Algorithm 1
  (`main.tex:301-336`) producing the LCS array together with its exact operation count.
* `basicRecoverKmer`: full $k$-mer recovery from `(M, C)` (`main.tex:293-296`).

## Main results

* `basicRecoverKmer_eq_sortedKmer`: Algorithm 1's propagation recovers every $k$-mer of
  $S'_k(T_1, \dots, T_m)$ in colexicographic order purely from `(plainMatrixSBWT, cArray)`.
* `basicLCSAlgo_correct`: for `0 < k`, Algorithm 1 outputs the exact `lcsArray k Ts`.
* `basicLCSSteps_le` and `basicLCSAlgo_costIsBigO`: Algorithm 1 runs in
  `≤ (σ + 1) * n * (k + 1)` operations, which is $O(nk)$ for constant alphabet size $\sigma$.
-/

public section

namespace Papers.arxiv_2306_04850

section BasicAlgorithm

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- One character check during the scan of column `i` in Algorithm 1 (`main.tex:319-324`):
if `M c i = true`, writes `val` at `1 + C' c` in `P` and increments `C' c`. -/
def basicScanChar {n : ℕ} (M : Matrix α (Fin n) Bool) (i : Fin n) (val : WithBot α)
    (st : (Fin n → WithBot α) × (α → ℕ)) (c : α) :
    (Fin n → WithBot α) × (α → ℕ) :=
  if M c i then
    let pos := 1 + st.2 c
    let P' := if h : pos < n then Function.update st.1 ⟨pos, h⟩ val else st.1
    (P', Function.update st.2 c (st.2 c + 1))
  else
    st

/-- One full column scan over all `c ∈ Σ` in sorted order (`main.tex:319-324`). -/
def basicScanCol {n : ℕ} (M : Matrix α (Fin n) Bool) (L : Fin n → WithBot α)
    (st : (Fin n → WithBot α) × (α → ℕ)) (i : Fin n) :
    (Fin n → WithBot α) × (α → ℕ) :=
  ((Finset.univ : Finset α).sort (· ≤ ·)).foldl (basicScanChar M i (L i)) st

/-- Propagation phase of Algorithm 1 (`main.tex:316-325`): initializes `P` to `⊥` (`$`) and `C'`
to `C`, then scans columns `i = 0, ..., n - 1` and characters `c ∈ Σ`, advancing `C'[c]` and
setting `P[1 + C'[c]] ← L[i]` whenever `M c i = true`. -/
def basicPropagateStep {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ)
    (L : Fin n → WithBot α) : Fin n → WithBot α :=
  ((List.finRange n).foldl (basicScanCol M L) (fun _ ↦ ⊥, C)).1

/-- Initialization of `L` according to `(M, C)` (`main.tex:306`): sets position `0` to `⊥` (`$`)
and fills each character block `1 + C c .. 1 + C c + count(c) - 1` with `c`. -/
def basicInitL {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) : Fin n → WithBot α :=
  let stepCol (st : (Fin n → WithBot α) × (α → ℕ)) (i : Fin n) :=
    ((Finset.univ : Finset α).sort (· ≤ ·)).foldl
      (fun s (c : α) ↦ basicScanChar M i (c : WithBot α) s c) st
  ((List.finRange n).foldl stepCol (fun _ ↦ ⊥, C)).1

/-- State maintained by Algorithm 1 (`main.tex:304-307`). -/
@[ext]
structure BasicLCSState (α : Type*) (n : ℕ) where
  /-- Current LCS array entries (initialized to `0`). -/
  lcs : Fin n → ℕ
  /-- Flags marking positions whose LCS entry has already been finalized. -/
  mismatches : Fin n → Bool
  /-- Current character column `L` (propagated one step per round). -/
  curL : Fin n → WithBot α
  /-- Cumulative elementary operation count (comparisons + matrix inspections). -/
  steps : ℕ

/-- One round of Algorithm 1 (`main.tex:307-328`): checks adjacent mismatches in `L`, updates
unfinalized LCS entries to `round`, and propagates `L` through `M`. -/
def basicLCSRound {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (round : ℕ)
    (st : BasicLCSState α n) : BasicLCSState α n :=
  let newMismatches : Fin n → Bool := fun i ↦
    if h : 0 < i.val then
      st.mismatches i || decide (st.curL i ≠ st.curL ⟨i.val - 1, by omega⟩)
    else
      st.mismatches i
  let newLcs : Fin n → ℕ := fun i ↦
    if h : 0 < i.val then
      if !st.mismatches i && decide (st.curL i ≠ st.curL ⟨i.val - 1, by omega⟩) then
        round
      else
        st.lcs i
    else
      st.lcs i
  { lcs := newLcs
    mismatches := newMismatches
    curL := basicPropagateStep M C st.curL
    steps := st.steps + (n - 1) + n * Fintype.card α }

/-- Runs `r` rounds (`0, 1, ..., r - 1`) of Algorithm 1 starting from the initial state. -/
def basicLCSLoop {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) :
    ℕ → BasicLCSState α n
  | 0 =>
    { lcs := fun _ ↦ 0
      mismatches := fun _ ↦ false
      curL := basicInitL M C
      steps := n * Fintype.card α }
  | r + 1 => basicLCSRound M C r (basicLCSLoop M C r)

/-- Algorithm 1 (`alg:subsetWT_rank_query`, `main.tex:301-336`): computes the $k$-bounded LCS
array from the plain matrix SBWT `M` and cumulative array `C`. -/
def basicLCSAlgo {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) : List ℕ :=
  List.ofFn (basicLCSLoop M C k).lcs

/-- Elementary step count of Algorithm 1 (`basicLCSAlgo`). -/
def basicLCSSteps {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) : ℕ :=
  (basicLCSLoop M C k).steps

theorem basicLCSSteps_eq_loop_steps {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) :
    basicLCSSteps M C k = (basicLCSLoop M C k).steps := by
  rfl

/-- Full $k$-mer recovery from `(M, C)` (`main.tex:293-296`): collects the propagated symbols at
rounds `0, ..., k - 1` back-to-front to reconstruct the $j$-th $k$-mer. -/
def basicRecoverKmer {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) (j : Fin n) :
    List (WithBot α) :=
  List.ofFn fun idx : Fin k ↦ (basicLCSLoop M C (k - 1 - idx.val)).curL j

/-! ### Correctness of `basicScanCol`, `basicInitL`, and `basicPropagateStep` -/

omit [Fintype α] in
private theorem foldl_basicScanChar_snd {n : ℕ} (M : Matrix α (Fin n) Bool) (i : Fin n)
    (valOf : α → WithBot α) (cs : List α) (hnd : cs.Nodup)
    (st : (Fin n → WithBot α) × (α → ℕ)) (c : α) :
    (cs.foldl (fun s d ↦ basicScanChar M i (valOf d) s d) st).2 c =
      st.2 c + if c ∈ cs ∧ M c i = true then 1 else 0 := by
  induction cs generalizing st with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, ↓reduceIte, Nat.add_zero]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    unfold basicScanChar
    by_cases hMa : M a i = true
    · simp only [hMa, ↓reduceIte]
      by_cases hca : c = a
      · subst hca
        simp only [Function.update_self, hnd.1, false_and, ↓reduceIte, Nat.add_zero,
          List.mem_cons, true_or, hMa, and_self]
      · simp only [Function.update_of_ne hca, List.mem_cons, hca, false_or]
    · simp only [hMa, Bool.false_eq_true, ↓reduceIte]
      by_cases hca : c = a
      · subst hca
        simp only [List.mem_cons, true_or, hMa, Bool.false_eq_true, and_false, ↓reduceIte, hnd.1]
      · simp only [List.mem_cons, hca, false_or]

omit [Fintype α] in
private theorem foldl_basicScanChar_fst {n : ℕ} (M : Matrix α (Fin n) Bool) (i : Fin n)
    (valOf : α → WithBot α) (cs : List α) (hnd : cs.Nodup)
    (st : (Fin n → WithBot α) × (α → ℕ))
    (hinj : ∀ d₁ ∈ cs, ∀ d₂ ∈ cs, M d₁ i = true → M d₂ i = true →
      1 + st.2 d₁ = 1 + st.2 d₂ → d₁ = d₂)
    (j : Fin n) :
    (cs.foldl (fun s d ↦ basicScanChar M i (valOf d) s d) st).1 j =
      if h : ∃ d ∈ cs, M d i = true ∧ 1 + st.2 d = j.val then
        valOf h.choose
      else
        st.1 j := by
  induction cs generalizing st with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, ↓reduceDIte]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    have hst_a_snd : ∀ d ∈ t,
        (basicScanChar M i (valOf a) st a).2 d = st.2 d := by
      intro d hd
      have hda : d ≠ a := fun heq ↦ hnd.1 (heq ▸ hd)
      unfold basicScanChar
      split_ifs
      · exact Function.update_of_ne hda _ _
      · rfl
    have hinj_t : ∀ d₁ ∈ t, ∀ d₂ ∈ t, M d₁ i = true → M d₂ i = true →
        1 + (basicScanChar M i (valOf a) st a).2 d₁ =
        1 + (basicScanChar M i (valOf a) st a).2 d₂ → d₁ = d₂ := by
      intro d₁ hd₁ d₂ hd₂ hM1 hM2 heq
      rw [hst_a_snd d₁ hd₁, hst_a_snd d₂ hd₂] at heq
      exact hinj d₁ (List.mem_cons_of_mem a hd₁) d₂ (List.mem_cons_of_mem a hd₂) hM1 hM2 heq
    rw [ih hnd.2 _ hinj_t]
    by_cases ht : ∃ d ∈ t, M d i = true ∧ 1 + (basicScanChar M i (valOf a) st a).2 d = j.val
    · have hcons : ∃ d ∈ a :: t, M d i = true ∧ 1 + st.2 d = j.val := by
        rcases ht with ⟨d, hd, hMd, hpos⟩
        rw [hst_a_snd d hd] at hpos
        exact ⟨d, List.mem_cons_of_mem a hd, hMd, hpos⟩
      simp only [ht, hcons, ↓reduceDIte]
      have hd1_spec := ht.choose_spec
      have hd2_spec := hcons.choose_spec
      rw [hst_a_snd ht.choose hd1_spec.1] at hd1_spec
      have heq := hinj ht.choose (List.mem_cons_of_mem a hd1_spec.1) hcons.choose hd2_spec.1
        hd1_spec.2.1 hd2_spec.2.1 (hd1_spec.2.2.trans hd2_spec.2.2.symm)
      rw [heq]
    · by_cases hcons : ∃ d ∈ a :: t, M d i = true ∧ 1 + st.2 d = j.val
      · simp only [ht, hcons, ↓reduceDIte]
        rcases hcons with ⟨d, hd, hMd, hpos⟩
        have hda : d = a := by
          rcases List.mem_cons.mp hd with rfl | hdt
          · rfl
          · exfalso
            exact ht ⟨d, hdt, hMd, by rw [hst_a_snd d hdt]; exact hpos⟩
        have hch : (⟨d, hd, hMd, hpos⟩ : ∃ d ∈ a :: t, M d i = true ∧ 1 + st.2 d = j.val).choose =
            a := by
          have hspec :=
            (⟨d, hd, hMd, hpos⟩ : ∃ d ∈ a :: t, M d i = true ∧ 1 + st.2 d = j.val).choose_spec
          exact hinj _ hspec.1 a List.mem_cons_self hspec.2.1
            (hda ▸ hMd) (hspec.2.2.trans (hda ▸ hpos).symm)
        rw [hch]
        subst hda
        unfold basicScanChar
        simp only [hMd, ↓reduceIte]
        have hjlt : 1 + st.2 d < n := hpos ▸ j.isLt
        simp only [hjlt, ↓reduceDIte]
        have hfin : (⟨1 + st.2 d, hjlt⟩ : Fin n) = j := Fin.ext hpos
        rw [hfin, Function.update_self]
      · simp only [ht, hcons, ↓reduceDIte]
        unfold basicScanChar
        by_cases hMa : M a i = true
        · simp only [hMa, ↓reduceIte]
          by_cases hlt : 1 + st.2 a < n
          · simp only [hlt, ↓reduceDIte]
            have hne : j ≠ ⟨1 + st.2 a, hlt⟩ := by
              intro heq
              apply hcons
              exact ⟨a, List.mem_cons_self, hMa, (congrArg Fin.val heq).symm⟩
            exact Function.update_of_ne hne _ _
          · simp only [hlt, ↓reduceDIte]
        · simp only [hMa, Bool.false_eq_true, ↓reduceIte]

private theorem foldl_scan_sbwt_invariant {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (valOf : Fin (sbwtSize k Ts) → α → WithBot α) :
    ∀ t, t ≤ sbwtSize k Ts →
      let stepCol (st : (Fin (sbwtSize k Ts) → WithBot α) × (α → ℕ))
          (i : Fin (sbwtSize k Ts)) :=
        ((Finset.univ : Finset α).sort (· ≤ ·)).foldl
          (fun s d ↦ basicScanChar (plainMatrixSBWT k Ts) i (valOf i d) s d) st
      let res := ((List.finRange (sbwtSize k Ts)).take t).foldl stepCol (fun _ ↦ ⊥, cArray k Ts)
      (∀ c : α, res.2 c = cArray k Ts c + sbwtRank k Ts c t) ∧
      (∀ j : Fin (sbwtSize k Ts),
        res.1 j =
          if h : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
              i.val < t ∧ c ∈ sbwtSubset k Ts i ∧
              1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val then
            valOf h.choose h.choose_spec.choose
          else ⊥) := by
  intro t ht
  induction t with
  | zero =>
    dsimp only
    simp only [List.take_zero, List.foldl_nil, sbwtRank_zero, Nat.add_zero, Nat.not_lt_zero,
      false_and, exists_false, ↓reduceDIte, implies_true, and_self]
  | succ t ih =>
    have ht_lt : t < sbwtSize k Ts := by omega
    obtain ⟨ih_snd, ih_fst⟩ := ih (by omega)
    dsimp only at ih_snd ih_fst ⊢
    let stepCol : (Fin (sbwtSize k Ts) → WithBot α) × (α → ℕ) → Fin (sbwtSize k Ts) →
        (Fin (sbwtSize k Ts) → WithBot α) × (α → ℕ) :=
      fun st i ↦ ((Finset.univ : Finset α).sort (· ≤ ·)).foldl
        (fun s d ↦ basicScanChar (plainMatrixSBWT k Ts) i (valOf i d) s d) st
    have htake : (List.finRange (sbwtSize k Ts)).take (t + 1) =
        (List.finRange (sbwtSize k Ts)).take t ++ [⟨t, ht_lt⟩] := by
      have hlen : t < (List.finRange (sbwtSize k Ts)).length := by
        rw [List.length_finRange]; exact ht_lt
      rw [List.take_succ_eq_append_getElem hlen, List.getElem_finRange, Fin.cast_mk]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := ((List.finRange (sbwtSize k Ts)).take t).foldl stepCol (fun _ ↦ ⊥, cArray k Ts)
    have hnd : ((Finset.univ : Finset α).sort (· ≤ ·)).Nodup :=
      (Finset.univ : Finset α).sort_nodup (· ≤ ·)
    have hmem_sort : ∀ c : α, c ∈ (Finset.univ : Finset α).sort (· ≤ ·) := fun c ↦
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ c)
    have hinj : ∀ d₁ ∈ (Finset.univ : Finset α).sort (· ≤ ·),
        ∀ d₂ ∈ (Finset.univ : Finset α).sort (· ≤ ·),
        plainMatrixSBWT k Ts d₁ ⟨t, ht_lt⟩ = true →
        plainMatrixSBWT k Ts d₂ ⟨t, ht_lt⟩ = true →
        1 + st.2 d₁ = 1 + st.2 d₂ → d₁ = d₂ := by
      intro d₁ _ d₂ _ hM1 hM2 heq
      rw [ih_snd d₁, ih_snd d₂] at heq
      have hd1_sub : d₁ ∈ sbwtSubset k Ts ⟨t, ht_lt⟩ :=
        (plainMatrixSBWT_eq_true_iff k Ts d₁ ⟨t, ht_lt⟩).mp hM1
      have hd2_sub : d₂ ∈ sbwtSubset k Ts ⟨t, ht_lt⟩ :=
        (plainMatrixSBWT_eq_true_iff k Ts d₂ ⟨t, ht_lt⟩).mp hM2
      obtain ⟨j₁, hj₁⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hd1_sub)
      obtain ⟨j₂, hj₂⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hd2_sub)
      have hr1 := sbwt_rank_target hk hd1_sub hj₁
      have hr2 := sbwt_rank_target hk hd2_sub hj₂
      dsimp only at hr1 hr2
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      rw [hj_eq] at hj₁
      have hstep_eq : sbwtStep k Ts ⟨t, ht_lt⟩ d₁ = sbwtStep k Ts ⟨t, ht_lt⟩ d₂ :=
        hj₁.symm.trans hj₂
      have hlast := congrArg List.getLast? hstep_eq
      rw [getLast?_sbwtStep, getLast?_sbwtStep] at hlast
      simp only [Option.some.injEq, WithBot.coe_eq_coe] at hlast
      exact hlast
    have huniq_pair : ∀ (i₁ i₂ : Fin (sbwtSize k Ts)) (c₁ c₂ : α),
        c₁ ∈ sbwtSubset k Ts i₁ → c₂ ∈ sbwtSubset k Ts i₂ →
        1 + cArray k Ts c₁ + sbwtRank k Ts c₁ i₁.val =
          1 + cArray k Ts c₂ + sbwtRank k Ts c₂ i₂.val →
        i₁ = i₂ ∧ c₁ = c₂ := by
      intro i₁ i₂ c₁ c₂ hc₁ hc₂ heq
      obtain ⟨j₁, hj₁⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hc₁)
      obtain ⟨j₂, hj₂⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hc₂)
      have hr1 := sbwt_rank_target hk hc₁ hj₁
      have hr2 := sbwt_rank_target hk hc₂ hj₂
      have hjeq : j₁ = j₂ := Fin.ext (by omega)
      rw [hjeq] at hj₁
      have hpos : 0 < j₂.val := by omega
      have h1 := (existsUnique_sbwt_pred hk hpos).choose_spec.2 (i₁, c₁) ⟨hc₁, hj₁.symm⟩
      have h2 := (existsUnique_sbwt_pred hk hpos).choose_spec.2 (i₂, c₂) ⟨hc₂, hj₂.symm⟩
      have hp : (i₁, c₁) = (i₂, c₂) := h1.trans h2.symm
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    constructor
    · intro c
      rw [foldl_basicScanChar_snd (plainMatrixSBWT k Ts) ⟨t, ht_lt⟩ (valOf ⟨t, ht_lt⟩) _ hnd st c,
        ih_snd c, sbwtRank_succ k Ts c ht_lt]
      simp only [hmem_sort c, true_and, plainMatrixSBWT_eq_true_iff]
      omega
    · intro j
      rw [foldl_basicScanChar_fst (plainMatrixSBWT k Ts) ⟨t, ht_lt⟩ (valOf ⟨t, ht_lt⟩) _ hnd
        st hinj j]
      by_cases hcur : ∃ d ∈ (Finset.univ : Finset α).sort (· ≤ ·),
          plainMatrixSBWT k Ts d ⟨t, ht_lt⟩ = true ∧ 1 + st.2 d = j.val
      · have htot : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
            i.val < t + 1 ∧ c ∈ sbwtSubset k Ts i ∧
            1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val := by
          rcases hcur with ⟨d, _, hMd, hpos⟩
          rw [ih_snd d] at hpos
          have hd_sub : d ∈ sbwtSubset k Ts ⟨t, ht_lt⟩ :=
            (plainMatrixSBWT_eq_true_iff k Ts d ⟨t, ht_lt⟩).mp hMd
          exact ⟨⟨t, ht_lt⟩, d, by simp only [Nat.lt_succ_self], hd_sub, by dsimp only; omega⟩
        simp only [hcur, htot, ↓reduceDIte]
        have hd_spec := hcur.choose_spec
        rw [ih_snd hcur.choose] at hd_spec
        have hd_sub : hcur.choose ∈ sbwtSubset k Ts ⟨t, ht_lt⟩ :=
          (plainMatrixSBWT_eq_true_iff k Ts hcur.choose ⟨t, ht_lt⟩).mp hd_spec.2.1
        have hic_spec := htot.choose_spec.choose_spec
        have ⟨hi_eq, hc_eq⟩ := huniq_pair ⟨t, ht_lt⟩ htot.choose hcur.choose
          htot.choose_spec.choose hd_sub hic_spec.2.1 (by
            have h1 := hd_spec.2.2
            have h2 := hic_spec.2.2
            dsimp only
            omega)
        exact congrArg₂ valOf hi_eq hc_eq
      · by_cases htot : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
            i.val < t + 1 ∧ c ∈ sbwtSubset k Ts i ∧
            1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val
        · have hprev : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
              i.val < t ∧ c ∈ sbwtSubset k Ts i ∧
              1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val := by
            rcases htot with ⟨i, c, hilt, hc_sub, hpos⟩
            by_cases hit : i.val < t
            · exact ⟨i, c, hit, hc_sub, hpos⟩
            · exfalso
              have hieq : i = ⟨t, ht_lt⟩ := Fin.ext (show i.val = t by omega)
              subst hieq
              exact hcur ⟨c, hmem_sort c,
                (plainMatrixSBWT_eq_true_iff k Ts c ⟨t, ht_lt⟩).mpr hc_sub,
                by rw [ih_snd c]; dsimp only at hpos; omega⟩
          simp only [hcur, htot, ↓reduceDIte]
          rw [ih_fst j]
          simp only [hprev, ↓reduceDIte]
          have h1_spec := hprev.choose_spec.choose_spec
          have h2_spec := htot.choose_spec.choose_spec
          have ⟨hi_eq, hc_eq⟩ := huniq_pair hprev.choose htot.choose
            hprev.choose_spec.choose htot.choose_spec.choose h1_spec.2.1 h2_spec.2.1
            (h1_spec.2.2.trans h2_spec.2.2.symm)
          exact congrArg₂ valOf hi_eq hc_eq
        · have hprev : ¬ ∃ (i : Fin (sbwtSize k Ts)) (c : α),
              i.val < t ∧ c ∈ sbwtSubset k Ts i ∧
              1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val := by
            rintro ⟨i, c, hit, hc_sub, hpos⟩
            exact htot ⟨i, c, by omega, hc_sub, hpos⟩
          simp only [hcur, htot, ↓reduceDIte]
          rw [ih_fst j]
          simp only [hprev, ↓reduceDIte]

/-- `basicInitL` computes the exact last character `(sortedKmer k Ts j)[k - 1]` for every
`j : Fin (sbwtSize k Ts)` (`main.tex:306`). -/
theorem basicInitL_eq_last {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (j : Fin (sbwtSize k Ts)) :
    basicInitL (plainMatrixSBWT k Ts) (cArray k Ts) j =
      (sortedKmer k Ts j)[k - 1]'(by rw [length_sortedKmer]; omega) := by
  have hinv := (foldl_scan_sbwt_invariant hk Ts (fun _ c ↦ (c : WithBot α))
    (sbwtSize k Ts) le_rfl).2 j
  have htake : (List.finRange (sbwtSize k Ts)).take (sbwtSize k Ts) =
      List.finRange (sbwtSize k Ts) :=
    List.take_of_length_le (by rw [List.length_finRange])
  rw [htake] at hinv
  rw [basicInitL, hinv]
  by_cases hj : 0 < j.val
  · obtain ⟨⟨i, c⟩, ⟨hc_sub, hstep⟩, _⟩ := existsUnique_sbwt_pred hk hj
    dsimp only at hc_sub hstep
    have htarget := sbwt_rank_target hk hc_sub hstep.symm
    have hex : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
        i.val < sbwtSize k Ts ∧ c ∈ sbwtSubset k Ts i ∧
        1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val :=
      ⟨i, c, i.isLt, hc_sub, htarget.symm⟩
    simp only [hex, ↓reduceDIte]
    set i' := hex.choose
    set c' := hex.choose_spec.choose
    have hic_spec := hex.choose_spec.choose_spec
    obtain ⟨j', hj'⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hic_spec.2.1)
    have htarget' := sbwt_rank_target hk hic_spec.2.1 hj'
    have hjeq : j' = j := Fin.ext (by omega)
    rw [hjeq] at hj'
    simpa only [hj'] using (getElem_sbwtStep_last hk Ts i' c').symm
  · have hno : ¬ ∃ (i : Fin (sbwtSize k Ts)) (c : α),
        i.val < sbwtSize k Ts ∧ c ∈ sbwtSubset k Ts i ∧
        1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val := by
      rintro ⟨_, _, _, _, hpos⟩
      omega
    simp only [hno, ↓reduceDIte]
    have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos hj)
    simp only [hj0, sortedKmer_zero, List.getElem_replicate]

/-- `basicPropagateStep` propagates every `L[i]` forward along the unique incoming SBWT edge
to `j` (and leaves position `0` as `⊥`) (`main.tex:294-296`). -/
theorem basicPropagateStep_eq {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (L : Fin (sbwtSize k Ts) → WithBot α) (j : Fin (sbwtSize k Ts)) :
    basicPropagateStep (plainMatrixSBWT k Ts) (cArray k Ts) L j =
      if hj : 0 < j.val then
        L (existsUnique_sbwt_pred hk hj).choose.1
      else
        ⊥ := by
  have hinv := (foldl_scan_sbwt_invariant hk Ts (fun i _ ↦ L i)
    (sbwtSize k Ts) le_rfl).2 j
  have htake : (List.finRange (sbwtSize k Ts)).take (sbwtSize k Ts) =
      List.finRange (sbwtSize k Ts) :=
    List.take_of_length_le (by rw [List.length_finRange])
  rw [htake] at hinv
  rw [basicPropagateStep]
  have hcol : basicScanCol (plainMatrixSBWT k Ts) L =
      fun st i ↦ ((Finset.univ : Finset α).sort (· ≤ ·)).foldl
        (fun s d ↦ basicScanChar (plainMatrixSBWT k Ts) i (L i) s d) st := rfl
  rw [hcol, hinv]
  by_cases hj : 0 < j.val
  · simp only [hj, ↓reduceDIte]
    set p := (existsUnique_sbwt_pred hk hj).choose
    have hp := (existsUnique_sbwt_pred hk hj).choose_spec.1
    have htarget := sbwt_rank_target hk hp.1 hp.2.symm
    have hex : ∃ (i : Fin (sbwtSize k Ts)) (c : α),
        i.val < sbwtSize k Ts ∧ c ∈ sbwtSubset k Ts i ∧
        1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val :=
      ⟨p.1, p.2, p.1.isLt, hp.1, htarget.symm⟩
    simp only [hex, ↓reduceDIte]
    set i' := hex.choose
    set c' := hex.choose_spec.choose
    have hic_spec := hex.choose_spec.choose_spec
    obtain ⟨j', hj'⟩ := exists_sortedKmer_eq (sbwtStep_mem_of_mem_sbwtSubset hic_spec.2.1)
    have htarget' := sbwt_rank_target hk hic_spec.2.1 hj'
    have hjeq : j' = j := Fin.ext (by omega)
    rw [hjeq] at hj'
    have huniq := (existsUnique_sbwt_pred hk hj).choose_spec.2 (i', c') ⟨hic_spec.2.1, hj'.symm⟩
    have hi_eq : i' = p.1 := congrArg Prod.fst huniq
    rw [hi_eq]
  · simp only [hj, ↓reduceDIte]
    have hno : ¬ ∃ (i : Fin (sbwtSize k Ts)) (c : α),
        i.val < sbwtSize k Ts ∧ c ∈ sbwtSubset k Ts i ∧
        1 + cArray k Ts c + sbwtRank k Ts c i.val = j.val := by
      rintro ⟨_, _, _, _, hpos⟩
      omega
    simp only [hno, ↓reduceDIte]

/-- Round invariant for `curL`: at the start of round `r < k`, `curL j` holds the `(r + 1)`-th
character from the right of `sortedKmer k Ts j`, i.e., `(sortedKmer k Ts j)[k - 1 - r]`
(`main.tex:294-296`). -/
theorem basicLCSLoop_curL {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    ∀ r (hr : r < k) (j : Fin (sbwtSize k Ts)),
      (basicLCSLoop (plainMatrixSBWT k Ts) (cArray k Ts) r).curL j =
        (sortedKmer k Ts j)[k - 1 - r]'(by rw [length_sortedKmer]; omega) := by
  intro r
  induction r with
  | zero =>
    intro _ j
    simpa only [basicLCSLoop, Nat.sub_zero] using basicInitL_eq_last hk Ts j
  | succ r ih =>
    intro hr j
    simp only [basicLCSLoop, basicLCSRound]
    rw [basicPropagateStep_eq hk Ts _ j]
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      rw [ih (by omega)]
      set p := (existsUnique_sbwt_pred hk hj).choose
      have hp := (existsUnique_sbwt_pred hk hj).choose_spec.1
      have hget := getElem_sbwtStep_of_lt hk Ts p.1 p.2 (m := k - 1 - (r + 1)) (by omega)
      have heq_idx : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
      have hp2 : sbwtStep k Ts p.1 p.2 = sortedKmer k Ts j := hp.2
      have hget' : (sortedKmer k Ts j)[k - 1 - (r + 1)]'(by rw [length_sortedKmer]; omega) =
          (sortedKmer k Ts p.1)[k - 1 - r]'(by rw [length_sortedKmer]; omega) := by
        simpa only [hp2, heq_idx] using hget
      exact hget'.symm
    · simp only [hj, ↓reduceDIte]
      have hj0 : j = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext (Nat.eq_zero_of_not_pos hj)
      simp only [hj0, sortedKmer_zero, List.getElem_replicate]

/-- Full $k$-spectrum recovery theorem (`main.tex:293-296`): iterating `basicPropagateStep` for
`k` rounds recovers every $k$-mer in `sortedSpectrum k Ts` purely from
`(plainMatrixSBWT, cArray)`. -/
theorem basicRecoverKmer_eq_sortedKmer {k : ℕ} (hk : 0 < k) (Ts : Finset (List α))
    (j : Fin (sbwtSize k Ts)) :
    basicRecoverKmer (plainMatrixSBWT k Ts) (cArray k Ts) k j = sortedKmer k Ts j := by
  apply List.ext_getElem
  · simp only [basicRecoverKmer, List.length_ofFn, length_sortedKmer]
  · intro idx hi1 _
    simp only [basicRecoverKmer, List.length_ofFn] at hi1
    simp only [basicRecoverKmer, List.getElem_ofFn]
    rw [basicLCSLoop_curL hk Ts (k - 1 - idx) (by omega) j]
    congr 1
    omega

/-- Round invariant for `mismatches` and `lcs` in Algorithm 1 (`main.tex:297, 307-314`). -/
theorem basicLCSLoop_invariant {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    ∀ r, r ≤ k → ∀ (j : Fin (sbwtSize k Ts)),
      (basicLCSLoop (plainMatrixSBWT k Ts) (cArray k Ts) r).mismatches j =
        decide (0 < j.val ∧ lcsVal k Ts j < r) ∧
      (0 < j.val ∧ lcsVal k Ts j < r →
        (basicLCSLoop (plainMatrixSBWT k Ts) (cArray k Ts) r).lcs j = lcsVal k Ts j) ∧
      (j.val = 0 → (basicLCSLoop (plainMatrixSBWT k Ts) (cArray k Ts) r).lcs j = 0) := by
  intro r
  induction r with
  | zero =>
    intro _ j
    simp only [basicLCSLoop, Nat.not_lt_zero, and_false, decide_false, IsEmpty.forall_iff,
      implies_true, and_self]
  | succ r ih =>
    intro hr j
    obtain ⟨ih_mis, ih_lcs, ih_zero⟩ := ih (by omega) j
    by_cases hj : 0 < j.val
    · have hlcs_eq : lcsVal k Ts j =
          lcsLen (sortedKmer k Ts ⟨j.val - 1, by omega⟩) (sortedKmer k Ts j) :=
        lcsVal_of_pos k Ts hj
      have hcur_j := basicLCSLoop_curL hk Ts r (by omega) j
      have hcur_prev := basicLCSLoop_curL hk Ts r (by omega) ⟨j.val - 1, by omega⟩
      have hlen_j := length_sortedKmer k Ts j
      have hlen_prev := length_sortedKmer k Ts ⟨j.val - 1, by omega⟩
      have hlt_k : lcsVal k Ts j < k := lcsVal_lt_k hk j
      have hne_at_lcs : (sortedKmer k Ts j)[k - 1 - lcsVal k Ts j]'(by omega) ≠
          (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - lcsVal k Ts j]'(by omega) := by
        have hlt_colex := sortedKmer_strictMono
          (show (⟨j.val - 1, by omega⟩ : Fin (sbwtSize k Ts)) < j from Fin.mk_lt_mk.mpr (by omega))
        have hlt_el := getElem_lt_of_colexLt hlen_prev hlen_j hlt_colex
        simpa only [hlcs_eq] using ne_of_gt hlt_el
      have heq_below : ∀ m < lcsVal k Ts j,
          (sortedKmer k Ts j)[k - 1 - m]'(by omega) =
          (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - m]'(by omega) := by
        intro m hm
        have h1 := (le_lcsLen_iff_getElem hlen_prev hlen_j (by omega)).mp
          (by rw [← hlcs_eq]) m hm
        exact h1.symm
      simp only [basicLCSLoop, basicLCSRound, hj, ↓reduceDIte, ih_mis, hcur_j, hcur_prev,
        true_and]
      rcases lt_trichotomy (lcsVal k Ts j) r with hlt | heq | hgt
      · have hlt' : lcsVal k Ts j < r + 1 := by omega
        simp only [hlt, hlt', decide_true, Bool.true_or, Bool.not_true, Bool.false_and, true_and]
        exact ⟨fun _ ↦ ih_lcs ⟨hj, hlt⟩, fun h0 ↦ absurd h0 (by omega)⟩
      · have hnot : ¬ lcsVal k Ts j < r := by omega
        have hlt' : lcsVal k Ts j < r + 1 := by omega
        have hne_r : (sortedKmer k Ts j)[k - 1 - r]'(by omega) ≠
            (sortedKmer k Ts ⟨j.val - 1, by omega⟩)[k - 1 - r]'(by omega) := by
          simpa only [heq] using hne_at_lcs
        simp only [hnot, hlt', decide_false, decide_true, Bool.false_or, Bool.not_false,
          Bool.true_and, decide_eq_true hne_r, ↓reduceIte, true_and]
        exact ⟨fun _ ↦ heq.symm, fun h0 ↦ absurd h0 (by omega)⟩
      · have hnot : ¬ lcsVal k Ts j < r := by omega
        have hnot' : ¬ lcsVal k Ts j < r + 1 := by omega
        have heq_r := heq_below r hgt
        simp only [hnot, hnot', decide_false, Bool.false_or, Bool.not_false, Bool.true_and,
          decide_eq_false (not_not.mpr heq_r), Bool.false_eq_true, ↓reduceIte, true_and]
        exact ⟨False.elim, fun h0 ↦ absurd h0 (by omega)⟩
    · simp only [basicLCSLoop, basicLCSRound, hj, ↓reduceDIte, ih_mis, false_and, decide_false,
        IsEmpty.forall_iff, true_and]
      exact ih_zero

/-- Correctness of Algorithm 1 (`alg:subsetWT_rank_query`, `main.tex:301-336`): for `0 < k`,
`basicLCSAlgo` outputs the exact `lcsArray k Ts`. -/
theorem basicLCSAlgo_correct {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    basicLCSAlgo (plainMatrixSBWT k Ts) (cArray k Ts) k = lcsArray k Ts := by
  apply List.ext_getElem
  · simp only [basicLCSAlgo, length_lcsArray, List.length_ofFn]
  · intro i hi1 _
    simp only [basicLCSAlgo, List.length_ofFn] at hi1
    simp only [basicLCSAlgo, List.getElem_ofFn, getElem_lcsArray k Ts hi1]
    obtain ⟨_, hlcs, hzero⟩ := basicLCSLoop_invariant hk Ts k le_rfl ⟨i, hi1⟩
    by_cases hi : 0 < i
    · exact hlcs ⟨hi, lcsVal_lt_k hk ⟨i, hi1⟩⟩
    · have hi0 : i = 0 := by omega
      have hfin : (⟨i, hi1⟩ : Fin (sbwtSize k Ts)) = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext hi0
      rw [hzero hi0, hfin, lcsVal_zero]

/-- Exact elementary operation count of Algorithm 1 (`main.tex:298-299`). -/
theorem basicLCSSteps_eq {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) :
    basicLCSSteps M C k = n * Fintype.card α + k * ((n - 1) + n * Fintype.card α) := by
  unfold basicLCSSteps
  induction k with
  | zero =>
    simp only [basicLCSLoop, zero_mul, Nat.add_zero]
  | succ k ih =>
    simp only [basicLCSLoop, basicLCSRound, ih]
    ring

/-- Upper bound `basicLCSSteps M C k ≤ (σ + 1) * n * (k + 1)`, i.e. $O(n \sigma k)$
(`main.tex:298-299`, $O(nk)$ for constant alphabet size $\sigma$). -/
theorem basicLCSSteps_le {n : ℕ} (M : Matrix α (Fin n) Bool) (C : α → ℕ) (k : ℕ) :
    basicLCSSteps M C k ≤ (Fintype.card α + 1) * (n * (k + 1)) := by
  rw [basicLCSSteps_eq]
  have hsub : n - 1 ≤ n := Nat.sub_le n 1
  nlinarith

/-- Asymptotic $O(nk)$ time complexity of Algorithm 1 for a fixed finite alphabet `α`
(`main.tex:290, 298-299`, using `Cslib.CostIsBigO`). -/
theorem basicLCSAlgo_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun m : ℕ ↦ (m : ℝ))
      (fun p : ℕ × Finset (List α) ↦ sbwtSize p.1 p.2 * (p.1 + 1))
      (fun p ↦ basicLCSSteps (plainMatrixSBWT p.1 p.2) (cArray p.1 p.2) p.1) :=
  Cslib.CostIsBigO.of_le_add_mul 0 (Fintype.card α + 1) fun p ↦ by
    simpa only [Nat.zero_add] using
      basicLCSSteps_le (plainMatrixSBWT p.1 p.2) (cArray p.1 p.2) p.1

end BasicAlgorithm

end Papers.arxiv_2306_04850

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
public import Papers.arxiv_2306_04850.LIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint-Only Linear-Time LCS Construction (Section 5.1, `main.tex:443`)

This module formalizes the small-alphabet endpoint-only optimization noted at the end of
Section 5.1 (`main.tex:443`, used in the Section 6 experiments `main.tex:462`): replacing
`EnumerateRight` by trying all $\sigma$ characters $c \in \Sigma$ and tracking only interval right
endpoints $r$, computing $r' = C[c] + \mathrm{rank}_c(r + 1)$ directly.

## Main definitions

* `EndpointLCSState`, `endpointStepChar`, `endpointStepRight`, `endpointLCSRound`,
  `endpointLCSInit`, `endpointLCSLoop`: endpoint-only variant of Algorithm 2 (`main.tex:443`).
* `linearLCSEndpointsAlgo`, `linearLCSEndpointsSteps`: output LCS array and elementary operation
  count.

## Main results

* `linearLCSEndpointsAlgo_correct`: for every `k > 0`, the endpoint-only variant outputs the exact
  `(lcsArray k Ts).map some`, even though it tests characters `c ∉ EnumerateRight(ℓ, r)`.
* `linearLCSEndpointsSteps_le`, `linearLCSEndpointsAlgo_costIsBigO`: the endpoint-only variant
  runs in `≤ (σ + 2) * n + 3` operations, i.e. $O(n)$ for constant alphabet size $\sigma$.
-/

public section

namespace Papers.arxiv_2306_04850

section EndpointOnly

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- State of the endpoint-only variant of Algorithm 2 (`main.tex:443`), tracking only interval
right endpoints `r`. -/
@[ext]
structure EndpointLCSState (n : ℕ) where
  /-- Current partial LCS array. -/
  lcs : Fin n → Option ℕ
  /-- Right endpoints for the current round. -/
  curR : List ℕ
  /-- Right endpoints collected for the next round. -/
  nextR : List ℕ
  /-- Cumulative elementary operation count. -/
  steps : ℕ

/-- One character extension step in the endpoint-only variant (`main.tex:443`): computes
`r' = C[c] + rank_c(r + 1)` directly without needing `ℓ` or `EnumerateRight`. -/
def endpointStepChar (k : ℕ) (Ts : Finset (List α)) (val r : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) (c : α) : EndpointLCSState (sbwtSize k Ts) :=
  let r' := cArray k Ts c + sbwtRank k Ts c (r + 1)
  if h : r' + 1 < sbwtSize k Ts then
    match st.lcs ⟨r' + 1, h⟩ with
    | none =>
      { st with
        lcs := Function.update st.lcs ⟨r' + 1, h⟩ (some val)
        nextR := r' :: st.nextR
        steps := st.steps + 1 }
    | some _ => { st with steps := st.steps + 1 }
  else
    { st with steps := st.steps + 1 }

/-- Processing one right endpoint `r` by testing all `σ` characters `c ∈ Σ` (`main.tex:443`). -/
def endpointStepRight (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) (r : ℕ) : EndpointLCSState (sbwtSize k Ts) :=
  let chars := (Finset.univ : Finset α).sort (· ≤ ·)
  let st1 := chars.foldl (endpointStepChar k Ts val r) st
  { st1 with steps := st1.steps + 1 }

/-- One outer round of the endpoint-only variant (`main.tex:443`). -/
def endpointLCSRound (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) : EndpointLCSState (sbwtSize k Ts) :=
  let st1 := st.curR.foldl (endpointStepRight k Ts val) st
  { lcs := st1.lcs
    curR := st1.nextR
    nextR := []
    steps := st1.steps + 1 }

/-- Initial state of the repaired endpoint-only variant (`main.tex:443`). -/
def endpointLCSInit (k : ℕ) (Ts : Finset (List α)) : EndpointLCSState (sbwtSize k Ts) where
  lcs := fun j ↦ if j.val = 0 ∨ j.val = 1 then some 0 else none
  curR := [sbwtSize k Ts - 1]
  nextR := if 1 < sbwtSize k Ts then [0] else []
  steps := 2

/-- Outer loop of the endpoint-only variant, terminating early when `curR = []`. -/
def endpointLCSLoop (k : ℕ) (Ts : Finset (List α)) :
    ℕ → ℕ → EndpointLCSState (sbwtSize k Ts) → EndpointLCSState (sbwtSize k Ts)
  | 0, _, st => st
  | rem + 1, val, st =>
    match st.curR with
    | [] => { st with steps := st.steps + 1 }
    | _ :: _ => endpointLCSLoop k Ts rem (val + 1) (endpointLCSRound k Ts val st)

/-- Output of the endpoint-only linear-time algorithm (`main.tex:443`). -/
def linearLCSEndpointsAlgo (k : ℕ) (Ts : Finset (List α)) : List (Option ℕ) :=
  List.ofFn (endpointLCSLoop k Ts k 0 (endpointLCSInit k Ts)).lcs

/-- Elementary operation count of the endpoint-only algorithm (`main.tex:443`). -/
def linearLCSEndpointsSteps (k : ℕ) (Ts : Finset (List α)) : ℕ :=
  (endpointLCSLoop k Ts k 0 (endpointLCSInit k Ts)).steps

theorem length_linearLCSEndpointsAlgo (k : ℕ) (Ts : Finset (List α)) :
    (linearLCSEndpointsAlgo k Ts).length = sbwtSize k Ts := by
  simp only [linearLCSEndpointsAlgo, List.length_ofFn]

/-- At the boundary immediately after a character block (`r' = C[c]` or `r' = C[c] + count(c)`),
if `0 < r'` and `r' + 1 < n`, then `lcsVal k Ts ⟨r' + 1, _⟩ = 0`. -/
private theorem lcsVal_eq_zero_of_block_boundary {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {r' : ℕ} (hr'0 : 0 < r') (hr' : r' + 1 < sbwtSize k Ts) (c : α)
    (hbound : r' = cArray k Ts c ∨ r' = cArray k Ts c + sbwtCount k Ts c) :
    lcsVal k Ts ⟨r' + 1, hr'⟩ = 0 := by
  have hne_last :
      (sortedKmer k Ts ⟨r', by omega⟩)[k - 1]'(by rw [length_sortedKmer]; omega) ≠
      (sortedKmer k Ts ⟨r' + 1, hr'⟩)[k - 1]'(by rw [length_sortedKmer]; omega) := by
    obtain ⟨b, hb⟩ := exists_last_coe_sortedKmer_of_pos hk (Ts := Ts) (i := ⟨r', by omega⟩) hr'0
    obtain ⟨e, he⟩ :=
      exists_last_coe_sortedKmer_of_pos hk (Ts := Ts) (i := ⟨r' + 1, hr'⟩) (Nat.succ_pos _)
    have hgb : (sortedKmer k Ts ⟨r', by omega⟩)[k - 1]'(by rw [length_sortedKmer]; omega) =
        (b : WithBot α) := by
      have hlen_t : ((sortedKmer k Ts ⟨r', by omega⟩).take (k - 1)).length = k - 1 := by
        rw [List.length_take, length_sortedKmer]; omega
      have hg : ((sortedKmer k Ts ⟨r', by omega⟩).take (k - 1) ++ [(b : WithBot α)])[k - 1]'(by
          rw [List.length_append, hlen_t, List.length_singleton]; omega) = (b : WithBot α) := by
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_t, Nat.sub_self, List.getElem_singleton]
      simpa only [← hb] using hg
    have hge : (sortedKmer k Ts ⟨r' + 1, hr'⟩)[k - 1]'(by rw [length_sortedKmer]; omega) =
        (e : WithBot α) := by
      have hlen_t : ((sortedKmer k Ts ⟨r' + 1, hr'⟩).take (k - 1)).length = k - 1 := by
        rw [List.length_take, length_sortedKmer]; omega
      have hg : ((sortedKmer k Ts ⟨r' + 1, hr'⟩).take (k - 1) ++ [(e : WithBot α)])[k - 1]'(by
          rw [List.length_append, hlen_t, List.length_singleton]; omega) = (e : WithBot α) := by
        rw [List.getElem_append_right (by omega)]
        simp only [hlen_t, Nat.sub_self, List.getElem_singleton]
      simpa only [← he] using hg
    rw [hgb, hge]
    intro hbe
    have hbe' : b = e := WithBot.coe_injective hbe
    subst hbe'
    have hrb := (getLast_sortedKmer_eq_coe_iff hk (j := ⟨r', by omega⟩) (c := b)).mp hgb
    have hre := (getLast_sortedKmer_eq_coe_iff hk (j := ⟨r' + 1, hr'⟩) (c := b)).mp hge
    dsimp only at hrb hre
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · have hle_c := sbwtCount_add_cArray_le_cArray (k := k) (Ts := Ts) hlt
      rcases hbound with rfl | rfl <;> omega
    · rcases hbound with rfl | rfl <;> omega
    · have hle_b := sbwtCount_add_cArray_le_cArray (k := k) (Ts := Ts) hgt
      rcases hbound with rfl | rfl <;> omega
  rw [lcsVal_of_pos k Ts (Nat.succ_pos r')]
  have hsub : (⟨r' + 1 - 1, by omega⟩ : Fin (sbwtSize k Ts)) = ⟨r', by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel r' 1)
  rw [hsub]
  by_contra hpos
  have h1 : 1 ≤ lcsLen (sortedKmer k Ts ⟨r', by omega⟩) (sortedKmer k Ts ⟨r' + 1, hr'⟩) := by omega
  have hget := (le_lcsLen_iff_getElem (length_sortedKmer k Ts _) (length_sortedKmer k Ts _)
    hk).mp h1 0 Nat.zero_lt_one
  exact hne_last (by simpa only [Nat.sub_zero] using hget)

/-- Key soundness lemma for the endpoint-only variant (`main.tex:443`):
for any L-interval `[ℓ, r]_s` of length `d` (`0 ≤ d < k`) and ANY character `c : α` (whether or
not `c ∈ EnumerateRight(ℓ, r)`), if `r' = C[c] + rank_c(r + 1)` satisfies `r' + 1 < n` and
`d ≤ lcsVal k Ts ⟨r' + 1, _⟩` (and `1 ≤ r'` when `d = 0`), then `lcsVal k Ts ⟨r' + 1, _⟩ = d` and
`r'` is the right endpoint of an L-interval of length `d + 1`. -/
private theorem endpoint_extend_sound {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d ℓ r : ℕ} {s : List (WithBot α)} (hd : d < k) (hs : s.length = d)
    (hL : IsLInterval k Ts ℓ r s) (c : α)
    (hr' : cArray k Ts c + sbwtRank k Ts c (r + 1) + 1 < sbwtSize k Ts)
    (hge : d ≤ lcsVal k Ts ⟨cArray k Ts c + sbwtRank k Ts c (r + 1) + 1, hr'⟩)
    (hr'pos : d = 0 → 0 < cArray k Ts c + sbwtRank k Ts c (r + 1)) :
    lcsVal k Ts ⟨cArray k Ts c + sbwtRank k Ts c (r + 1) + 1, hr'⟩ = d ∧
    ∃ ℓ' u, u.length = d + 1 ∧
      IsLInterval k Ts ℓ' (cArray k Ts c + sbwtRank k Ts c (r + 1)) u := by
  set r' := cArray k Ts c + sbwtRank k Ts c (r + 1)
  change d ≤ lcsVal k Ts ⟨r' + 1, hr'⟩ at hge
  have hval_eq : lcsVal k Ts ⟨r' + 1, hr'⟩ = d := by
    by_cases hd0 : d = 0
    · subst hd0
      have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
      subst hnil
      have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
      have hr_eq : r = sbwtSize k Ts - 1 := huniq.2
      have hpos := sbwtSize_pos k Ts
      have hrank_all : sbwtRank k Ts c (r + 1) = sbwtCount k Ts c :=
        sbwtRank_of_ge k Ts c (by omega)
      have hr'_eq : r' = cArray k Ts c + sbwtCount k Ts c := by simp only [r', hrank_all]
      exact lcsVal_eq_zero_of_block_boundary hk (hr'pos rfl) hr' c (Or.inr hr'_eq)
    · have hd1 : 1 ≤ d := by omega
      by_cases hc : c ∈ enumerateRight k Ts ℓ r
      · have hext := isColexInterval_extendRight hk hL.colex (by omega : s.length < k) hc
        have hlen_ext : (s ++ [(c : WithBot α)]).length = d + 1 := by
          simp only [List.length_append, List.length_singleton, hs]
        have hr'_snd : (extendRight k Ts ℓ r c).2 = r' := extendRight_snd k Ts ℓ r c
        rw [hr'_snd] at hext
        have ⟨_, heq⟩ := isLInterval_of_ge_lcsVal hext hr' (by omega)
          (by rw [hlen_ext, Nat.add_sub_cancel]; exact hge)
        rwa [hlen_ext, Nat.add_sub_cancel] at heq
      · have hrank_pos : 0 < sbwtRank k Ts c (r + 1) := by
          by_contra h0
          have hz : sbwtRank k Ts c (r + 1) = 0 := by omega
          have hr'_eq : r' = cArray k Ts c := by simp only [r', hz, Nat.add_zero]
          by_cases hca : r' = 0
          · have hfin : (⟨r' + 1, hr'⟩ : Fin (sbwtSize k Ts)) = ⟨1, by omega⟩ :=
              Fin.ext (show r' + 1 = 1 by omega)
            rw [hfin, lcsVal_one_eq_zero hk (by omega)] at hge
            omega
          · have h0' := lcsVal_eq_zero_of_block_boundary hk (by omega) hr' c (Or.inl hr'_eq)
            omega
        have hrank_lt : sbwtRank k Ts c (r + 1) < sbwtCount k Ts c := by
          have hle := sbwtRank_le_sbwtCount k Ts c (r + 1)
          by_contra hnot
          have heq_cnt : sbwtRank k Ts c (r + 1) = sbwtCount k Ts c := by omega
          have hr'_eq : r' = cArray k Ts c + sbwtCount k Ts c := by simp only [r', heq_cnt]
          have h0' := lcsVal_eq_zero_of_block_boundary hk (by omega) hr' c (Or.inr hr'_eq)
          omega
        have hlast_r' : (sortedKmer k Ts ⟨r', by omega⟩)[k - 1]'(by rw [length_sortedKmer]; omega) =
            (c : WithBot α) :=
          (getLast_sortedKmer_eq_coe_iff hk).mpr (by dsimp only; omega)
        have hlast_r'1 :
            (sortedKmer k Ts ⟨r' + 1, hr'⟩)[k - 1]'(by rw [length_sortedKmer]; omega) =
              (c : WithBot α) :=
          (getLast_sortedKmer_eq_coe_iff hk).mpr (by dsimp only; omega)
        obtain ⟨⟨i, di⟩, ⟨hdi_sub, hdi_step⟩, _⟩ :=
          existsUnique_sbwt_pred hk (Ts := Ts) (j := ⟨r', by omega⟩) (show 0 < r' by omega)
        obtain ⟨⟨j, dj⟩, ⟨hdj_sub, hdj_step⟩, _⟩ :=
          existsUnique_sbwt_pred hk (Ts := Ts) (j := ⟨r' + 1, hr'⟩) (Nat.succ_pos _)
        dsimp only at hdi_sub hdi_step hdj_sub hdj_step
        have hdi_c : di = c := by
          have hg := getElem_sbwtStep_last hk Ts i di
          have heq : (di : WithBot α) = (c : WithBot α) := by
            simpa only [hdi_step, hlast_r'] using hg.symm
          exact WithBot.coe_injective heq
        have hdj_c : dj = c := by
          have hg := getElem_sbwtStep_last hk Ts j dj
          have heq : (dj : WithBot α) = (c : WithBot α) := by
            simpa only [hdj_step, hlast_r'1] using hg.symm
          exact WithBot.coe_injective heq
        rw [hdi_c] at hdi_sub hdi_step
        rw [hdj_c] at hdj_sub hdj_step
        have hti := sbwt_rank_target hk hdi_sub hdi_step.symm
        have htj := sbwt_rank_target hk hdj_sub hdj_step.symm
        dsimp only at hti htj
        have hi_le_r : i.val ≤ r := by
          by_contra hgt
          have hm := sbwtRank_mono k Ts c (show r + 1 ≤ i.val by omega)
          omega
        have hj_gt_r : r < j.val := by
          by_contra hle
          have hm := sbwtRank_mono k Ts c (show j.val + 1 ≤ r + 1 by omega)
          rw [sbwtRank_succ k Ts c j.isLt] at hm
          simp only [hdj_sub, ↓reduceIte] at hm
          omega
        have hi_lt_ℓ : i.val < ℓ := by
          by_contra hge_ℓ
          exact hc (mem_enumerateRight_exists.mpr ⟨i, by omega, hi_le_r, hdi_sub⟩)
        have hℓ_lt : ℓ < sbwtSize k Ts := lt_of_le_of_lt hL.colex.le hL.colex.rt_lt
        have hℓ_lt_j : ℓ < j.val := by have := hL.colex.le; omega
        have hs_ℓ : s <:+ sortedKmer k Ts ⟨ℓ, hℓ_lt⟩ :=
          (hL.colex.mem_iff ⟨ℓ, hℓ_lt⟩).mpr ⟨le_rfl, hL.colex.le⟩
        have hs_not_i : ¬ s <:+ sortedKmer k Ts i := by
          intro hs_i
          have hin := (hL.colex.mem_iff i).mp hs_i
          omega
        have hlcs_iℓ : lcsLen (sortedKmer k Ts i) (sortedKmer k Ts ⟨ℓ, hℓ_lt⟩) < d := by
          by_contra hge_d
          have hge_s : s.length ≤ lcsLen (sortedKmer k Ts ⟨ℓ, hℓ_lt⟩) (sortedKmer k Ts i) := by
            rw [lcsLen_comm]; omega
          exact hs_not_i ((length_le_lcsLen_of_suffix_iff hs_ℓ).mp hge_s)
        have hlcs_ij : lcsLen (sortedKmer k Ts i) (sortedKmer k Ts j) ≤
            lcsLen (sortedKmer k Ts i) (sortedKmer k Ts ⟨ℓ, hℓ_lt⟩) :=
          lcsLen_le_lcsLen_of_colex_le_left
            (sortedKmer_mono (show i ≤ ⟨ℓ, hℓ_lt⟩ from le_of_lt hi_lt_ℓ))
            (sortedKmer_mono (show (⟨ℓ, hℓ_lt⟩ : Fin (sbwtSize k Ts)) ≤ j from le_of_lt hℓ_lt_j))
        have hle_d : lcsVal k Ts ⟨r' + 1, hr'⟩ ≤ d := by
          rw [lcsVal_of_pos k Ts (Nat.succ_pos r')]
          have hsub : (⟨r' + 1 - 1, by omega⟩ : Fin (sbwtSize k Ts)) = ⟨r', by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel r' 1)
          rw [hsub, ← hdi_step, ← hdj_step]
          have hstep := lcsLen_sbwtStep_le hk Ts i j c
          omega
        omega
  refine ⟨hval_eq, ?_⟩
  obtain ⟨ℓ', u, hLu⟩ := exists_isLInterval_of_lt (show r' < sbwtSize k Ts by omega)
  cases u with
  | nil =>
    have huniq := isColexInterval_unique hLu.colex (isColexInterval_nil k Ts)
    omega
  | cons a tl =>
    obtain ⟨hr'', htl⟩ := lemma_L_interval_to_lcs_withBot hLu
    have hfin : (⟨r' + 1, hr''⟩ : Fin (sbwtSize k Ts)) = ⟨r' + 1, hr'⟩ := rfl
    rw [hfin, hval_eq] at htl
    exact ⟨ℓ', a :: tl, by simp only [List.length_cons]; omega, hLu⟩

private def EndpointLoopInv (k : ℕ) (Ts : Finset (List α)) (d : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) : Prop :=
  LCSInv k Ts d st.lcs ∧
  st.nextR = [] ∧
  ∀ r : ℕ, r ∈ st.curR ↔ ∃ ℓ s, s.length = d ∧ IsLInterval k Ts ℓ r s

private def EndpointPartialInv (k : ℕ) (Ts : Finset (List α)) (d : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) : Prop :=
  (∀ j : Fin (sbwtSize k Ts),
    if j.val = 0 then st.lcs j = some 0
    else if lcsVal k Ts j < d then st.lcs j = some (lcsVal k Ts j)
    else if lcsVal k Ts j = d then st.lcs j = none ∨ st.lcs j = some d
    else st.lcs j = none) ∧
  (∀ r' : ℕ, r' ∈ st.nextR →
    (∃ ℓ' s, s.length = d + 1 ∧ IsLInterval k Ts ℓ' r' s) ∧
    ∃ hr' : r' + 1 < sbwtSize k Ts, st.lcs ⟨r' + 1, hr'⟩ = some d) ∧
  (∀ j : Fin (sbwtSize k Ts), 0 < j.val → lcsVal k Ts j = d → st.lcs j = some d →
    j.val - 1 ∈ st.nextR)

private theorem endpointStepChar_partialInv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d ℓ r : ℕ} {s : List (WithBot α)} (hd : d < k) (hs : s.length = d)
    (hL : IsLInterval k Ts ℓ r s) (c : α)
    {st : EndpointLCSState (sbwtSize k Ts)} (hinv : EndpointPartialInv k Ts d st)
    (h1_set : ∀ hn1 : 1 < sbwtSize k Ts, st.lcs ⟨1, hn1⟩ ≠ none) :
    let st' := endpointStepChar k Ts d r st c
    EndpointPartialInv k Ts d st' ∧
    (∀ j, st.lcs j ≠ none → st'.lcs j = st.lcs j) ∧
    (∀ x, x ∈ st.nextR → x ∈ st'.nextR) ∧
    (c ∈ enumerateRight k Ts ℓ r →
      IsLInterval k Ts (extendRight k Ts ℓ r c).1 (extendRight k Ts ℓ r c).2
        (s ++ [(c : WithBot α)]) →
      ∃ hr' : (extendRight k Ts ℓ r c).2 + 1 < sbwtSize k Ts,
        st'.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ = some d ∧
        (extendRight k Ts ℓ r c).2 ∈ st'.nextR) := by
  obtain ⟨hlcs_inv, hnext_inv, hback_inv⟩ := hinv
  unfold endpointStepChar
  dsimp only
  set r' := cArray k Ts c + sbwtRank k Ts c (r + 1)
  have hr'_eq_ext : (extendRight k Ts ℓ r c).2 = r' := extendRight_snd k Ts ℓ r c
  split_ifs with hr'
  · cases hcur : st.lcs ⟨r' + 1, hr'⟩ with
    | none =>
      dsimp only
      have hge : d ≤ lcsVal k Ts ⟨r' + 1, hr'⟩ := by
        have hj := hlcs_inv ⟨r' + 1, hr'⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hj
        by_contra hlt
        push Not at hlt
        simp only [hlt, ↓reduceIte] at hj
        rw [hcur] at hj
        exact Option.some_ne_none _ hj.symm
      have hr'pos : d = 0 → 0 < r' := by
        intro _
        by_contra h0
        have hr'0 : r' = 0 := by omega
        have hn1 : 1 < sbwtSize k Ts := by omega
        have hfin : (⟨r' + 1, hr'⟩ : Fin (sbwtSize k Ts)) = ⟨1, hn1⟩ :=
          Fin.ext (show r' + 1 = 1 by omega)
        rw [hfin] at hcur
        exact h1_set hn1 hcur
      obtain ⟨hval_eq, ℓ', u, hu_len, hLu⟩ :=
        endpoint_extend_sound hk hd hs hL c hr' hge hr'pos
      change lcsVal k Ts ⟨r' + 1, hr'⟩ = d at hval_eq
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j
        dsimp only
        by_cases hjeq : j = ⟨r' + 1, hr'⟩
        · subst hjeq
          simp only [Nat.succ_ne_zero, ↓reduceIte, hval_eq, lt_self_iff_false, Function.update_self,
            or_true]
        · rw [Function.update_of_ne hjeq]
          exact hlcs_inv j
      · intro x hx
        dsimp only at hx ⊢
        rcases List.mem_cons.mp hx with rfl | hx_old
        · exact ⟨⟨ℓ', u, hu_len, hLu⟩, hr', Function.update_self _ _ _⟩
        · obtain ⟨hLx, hrx, hlx⟩ := hnext_inv x hx_old
          refine ⟨hLx, hrx, ?_⟩
          by_cases hjeq : (⟨x + 1, hrx⟩ : Fin (sbwtSize k Ts)) = ⟨r' + 1, hr'⟩
          · rw [hjeq, Function.update_self]
          · rw [Function.update_of_ne hjeq]; exact hlx
      · intro j hjpos hjd hsome
        dsimp only at hsome ⊢
        by_cases hjeq : j = ⟨r' + 1, hr'⟩
        · subst hjeq
          simp only [Nat.add_sub_cancel, List.mem_cons, true_or]
        · rw [Function.update_of_ne hjeq] at hsome
          exact List.mem_cons_of_mem _ (hback_inv j hjpos hjd hsome)
      · intro j hne
        by_cases hjeq : j = ⟨r' + 1, hr'⟩
        · subst hjeq; exact absurd hcur hne
        · rw [Function.update_of_ne hjeq]
      · intro x hx; exact List.mem_cons_of_mem _ hx
      · intro _ _
        rw [hr'_eq_ext]
        exact ⟨hr', Function.update_self _ _ _, List.mem_cons_self⟩
    | some v =>
      dsimp only
      refine ⟨⟨hlcs_inv, hnext_inv, hback_inv⟩, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ hL_ext ↦ ?_⟩
      rw [hr'_eq_ext] at hL_ext ⊢
      have hval_eq : lcsVal k Ts ⟨r' + 1, hr'⟩ = d := by
        cases hsp : s ++ [(c : WithBot α)] with
        | nil => exact absurd hsp (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        | cons a tl =>
          rw [hsp] at hL_ext
          obtain ⟨_, heq⟩ := lemma_L_interval_to_lcs_withBot hL_ext
          have htl : tl.length = d := by
            have := congrArg List.length hsp
            simp only [List.length_append, List.length_cons, List.length_nil, hs] at this
            omega
          rw [htl] at heq
          exact heq
      have hj := hlcs_inv ⟨r' + 1, hr'⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, hval_eq, lt_self_iff_false, hcur,
        reduceCtorEq, false_or, Option.some.injEq] at hj
      subst hj
      have hmem := hback_inv ⟨r' + 1, hr'⟩ (Nat.succ_pos _) hval_eq hcur
      simp only [Nat.add_sub_cancel] at hmem
      exact ⟨hr', hcur, hmem⟩
  · refine ⟨⟨hlcs_inv, hnext_inv, hback_inv⟩, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ hL_ext ↦ ?_⟩
    rw [hr'_eq_ext] at hL_ext
    have hlt := succ_lt_of_isLInterval_ne_nil hL_ext
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    exact absurd hlt hr'

private theorem endpointStepRight_partialInv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d ℓ r : ℕ} {s : List (WithBot α)} (hd : d < k) (hs : s.length = d)
    (hL : IsLInterval k Ts ℓ r s)
    {st : EndpointLCSState (sbwtSize k Ts)} (hinv : EndpointPartialInv k Ts d st)
    (h1_set : ∀ hn1 : 1 < sbwtSize k Ts, st.lcs ⟨1, hn1⟩ ≠ none) :
    let st' := endpointStepRight k Ts d st r
    EndpointPartialInv k Ts d st' ∧
    (∀ j, st.lcs j ≠ none → st'.lcs j = st.lcs j) ∧
    (∀ x, x ∈ st.nextR → x ∈ st'.nextR) ∧
    (∀ (c : α), c ∈ enumerateRight k Ts ℓ r →
      IsLInterval k Ts (extendRight k Ts ℓ r c).1 (extendRight k Ts ℓ r c).2
        (s ++ [(c : WithBot α)]) →
      ∃ hr' : (extendRight k Ts ℓ r c).2 + 1 < sbwtSize k Ts,
        st'.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ = some d ∧
        (extendRight k Ts ℓ r c).2 ∈ st'.nextR) := by
  unfold endpointStepRight
  dsimp only
  have hfold : ∀ (cs : List α) (s₀ : EndpointLCSState (sbwtSize k Ts)),
      EndpointPartialInv k Ts d s₀ →
      (∀ hn1 : 1 < sbwtSize k Ts, s₀.lcs ⟨1, hn1⟩ ≠ none) →
      let sf := cs.foldl (endpointStepChar k Ts d r) s₀
      EndpointPartialInv k Ts d sf ∧
      (∀ j, s₀.lcs j ≠ none → sf.lcs j = s₀.lcs j) ∧
      (∀ x, x ∈ s₀.nextR → x ∈ sf.nextR) ∧
      (∀ c ∈ cs, c ∈ enumerateRight k Ts ℓ r →
        IsLInterval k Ts (extendRight k Ts ℓ r c).1 (extendRight k Ts ℓ r c).2
          (s ++ [(c : WithBot α)]) →
        ∃ hr' : (extendRight k Ts ℓ r c).2 + 1 < sbwtSize k Ts,
          sf.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ = some d ∧
          (extendRight k Ts ℓ r c).2 ∈ sf.nextR) := by
    intro cs
    induction cs with
    | nil =>
      intro s₀ h0 _
      exact ⟨h0, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ hm ↦ absurd hm List.not_mem_nil⟩
    | cons c cs ih =>
      intro s₀ h0 h1
      simp only [List.foldl_cons]
      obtain ⟨hinv1, hpres1, hmem1, hhit1⟩ :=
        endpointStepChar_partialInv hk hd hs hL c h0 h1
      have h1' : ∀ hn1 : 1 < sbwtSize k Ts,
          (endpointStepChar k Ts d r s₀ c).lcs ⟨1, hn1⟩ ≠ none := fun hn1 ↦ by
        rw [hpres1 ⟨1, hn1⟩ (h1 hn1)]; exact h1 hn1
      obtain ⟨hinv2, hpres2, hmem2, hhit2⟩ := ih _ hinv1 h1'
      refine ⟨hinv2, fun j hj ↦ ?_, fun x hx ↦ hmem2 x (hmem1 x hx), fun x hx hc hLx ↦ ?_⟩
      · have hp1 := hpres1 j hj
        have hj1 : (endpointStepChar k Ts d r s₀ c).lcs j ≠ none := by rw [hp1]; exact hj
        rw [hpres2 j hj1, hp1]
      · rcases List.mem_cons.mp hx with rfl | hx'
        · obtain ⟨hr', hl', hm'⟩ := hhit1 hc hLx
          refine ⟨hr', ?_, hmem2 _ hm'⟩
          rw [hpres2 ⟨(extendRight k Ts ℓ r x).2 + 1, hr'⟩
            (by rw [hl']; exact Option.some_ne_none _), hl']
        · exact hhit2 x hx' hc hLx
  obtain ⟨hinv', hpres', hmem', hhit'⟩ :=
    hfold ((Finset.univ : Finset α).sort (· ≤ ·)) st hinv h1_set
  exact ⟨hinv', hpres', hmem', fun c hc hLx ↦
    hhit' c ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ c)) hc hLx⟩

private theorem foldl_endpointStepRight_partialInv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d : ℕ} (hd : d < k) (rs : List ℕ)
    (hrs : ∀ r ∈ rs, ∃ ℓ s, s.length = d ∧ IsLInterval k Ts ℓ r s)
    (s₀ : EndpointLCSState (sbwtSize k Ts)) (h0 : EndpointPartialInv k Ts d s₀)
    (h1 : ∀ hn1 : 1 < sbwtSize k Ts, s₀.lcs ⟨1, hn1⟩ ≠ none) :
    let sf := rs.foldl (endpointStepRight k Ts d) s₀
    EndpointPartialInv k Ts d sf ∧
    (∀ j, s₀.lcs j ≠ none → sf.lcs j = s₀.lcs j) ∧
    (∀ x, x ∈ s₀.nextR → x ∈ sf.nextR) ∧
    (∀ (ℓ r : ℕ) (s : List (WithBot α)) (c : α),
      r ∈ rs → s.length = d → IsLInterval k Ts ℓ r s → c ∈ enumerateRight k Ts ℓ r →
      IsLInterval k Ts (extendRight k Ts ℓ r c).1 (extendRight k Ts ℓ r c).2
        (s ++ [(c : WithBot α)]) →
      ∃ hr' : (extendRight k Ts ℓ r c).2 + 1 < sbwtSize k Ts,
        sf.lcs ⟨(extendRight k Ts ℓ r c).2 + 1, hr'⟩ = some d ∧
        (extendRight k Ts ℓ r c).2 ∈ sf.nextR) := by
  induction rs generalizing s₀ with
  | nil =>
    exact ⟨h0, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ _ _ hm ↦ absurd hm List.not_mem_nil⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨ℓ₁, s₁, hs₁, hL₁⟩ := hrs r List.mem_cons_self
    obtain ⟨hinv1, hpres1, hmem1, hhit1⟩ :=
      endpointStepRight_partialInv hk hd hs₁ hL₁ h0 h1
    have h1' : ∀ hn1 : 1 < sbwtSize k Ts,
        (endpointStepRight k Ts d s₀ r).lcs ⟨1, hn1⟩ ≠ none := fun hn1 ↦ by
      rw [hpres1 ⟨1, hn1⟩ (h1 hn1)]; exact h1 hn1
    obtain ⟨hinv2, hpres2, hmem2, hhit2⟩ :=
      ih (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx)) _ hinv1 h1'
    refine ⟨hinv2, fun j hj ↦ ?_, fun x hx ↦ hmem2 x (hmem1 x hx), ?_⟩
    · have hp1 := hpres1 j hj
      have hj1 : (endpointStepRight k Ts d s₀ r).lcs j ≠ none := by rw [hp1]; exact hj
      rw [hpres2 j hj1, hp1]
    · intro ℓ₀ r₀ s₀' c hmem hs₀ hL₀ hc hLx
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · obtain ⟨rfl, rfl⟩ := isLInterval_unique hL₀ hL₁
        obtain ⟨hr', hl', hm'⟩ := hhit1 c hc hLx
        refine ⟨hr', ?_, hmem2 _ hm'⟩
        rw [hpres2 ⟨(extendRight k Ts ℓ₀ r₀ c).2 + 1, hr'⟩
          (by rw [hl']; exact Option.some_ne_none _), hl']
      · exact hhit2 ℓ₀ r₀ s₀' c hmem' hs₀ hL₀ hc hLx

private theorem endpointLCSRound_zero_inv {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    EndpointLoopInv k Ts 1 (endpointLCSRound k Ts 0 (endpointLCSInit k Ts)) := by
  have hinit_part : EndpointPartialInv k Ts 0 (endpointLCSInit k Ts) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      simp only [endpointLCSInit, Nat.not_lt_zero, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_or, ↓reduceIte]
      · simp only [hj0, false_or, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · have hn1 : 1 < sbwtSize k Ts := by omega
          have hfin : j = ⟨1, hn1⟩ := Fin.ext hj1
          have h0 : lcsVal k Ts j = 0 := by rw [hfin]; exact lcsVal_one_eq_zero hk hn1
          simp only [hj1, ↓reduceIte, h0, or_true]
        · simp only [hj1, ↓reduceIte]
          split_ifs
          exact Or.inl trivial
    · intro r' hmem
      simp only [endpointLCSInit] at hmem
      split_ifs at hmem with hn1
      · simp only [List.mem_singleton] at hmem
        subst hmem
        refine ⟨⟨0, [(⊥ : WithBot α)], rfl, isLInterval_singleton_bot hk hn1⟩, hn1, ?_⟩
        simp only [endpointLCSInit, or_true, ↓reduceIte]
      · exact absurd hmem List.not_mem_nil
    · intro j hjpos _ hsome
      simp only [endpointLCSInit] at hsome
      split_ifs at hsome with h01
      have hj1 : j.val = 1 := by omega
      have hn1 : 1 < sbwtSize k Ts := by omega
      simp only [endpointLCSInit, hn1, ↓reduceIte, hj1, List.mem_singleton]
  have h1 : ∀ hn1 : 1 < sbwtSize k Ts, (endpointLCSInit k Ts).lcs ⟨1, hn1⟩ ≠ none := by
    intro hn1
    simp only [endpointLCSInit, or_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  have hrs : ∀ r ∈ (endpointLCSInit k Ts).curR,
      ∃ ℓ s, s.length = 0 ∧ IsLInterval k Ts ℓ r s := by
    intro r hr
    simp only [endpointLCSInit, List.mem_singleton] at hr
    subst hr
    exact ⟨0, [], rfl, isLInterval_nil k Ts⟩
  obtain ⟨⟨hlcs', hnext', _⟩, hpres', hmem', hhit'⟩ :=
    foldl_endpointStepRight_partialInv hk hk (endpointLCSInit k Ts).curR hrs
      (endpointLCSInit k Ts) hinit_part h1
  have hcomplete : ∀ ℓ' r' s, s.length = 1 → IsLInterval k Ts ℓ' r' s →
      ∃ hr' : r' + 1 < sbwtSize k Ts,
        (endpointLCSRound k Ts 0 (endpointLCSInit k Ts)).lcs ⟨r' + 1, hr'⟩ = some 0 ∧
        r' ∈ (endpointLCSRound k Ts 0 (endpointLCSInit k Ts)).curR := by
    intro ℓ' r' s hs hL
    cases s with
    | nil => simp only [List.length_nil] at hs; omega
    | cons a tl =>
      have htl : tl = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hs; omega)
      subst htl
      cases a with
      | bot =>
        have hr' := succ_lt_of_isLInterval_ne_nil hL (List.cons_ne_nil _ _)
        have hn1 : 1 < sbwtSize k Ts := by omega
        obtain ⟨rfl, rfl⟩ := isColexInterval_unique hL.colex (isColexInterval_singleton_bot hk Ts)
        refine ⟨hn1, ?_, ?_⟩
        · unfold endpointLCSRound
          dsimp only
          have hinit1 : (endpointLCSInit k Ts).lcs ⟨1, hn1⟩ = some 0 := by
            simp only [endpointLCSInit, or_true, ↓reduceIte]
          rw [hpres' ⟨1, hn1⟩ (by rw [hinit1]; exact Option.some_ne_none _), hinit1]
        · unfold endpointLCSRound
          dsimp only
          exact hmem' 0 (by simp only [endpointLCSInit, hn1, ↓reduceIte, List.mem_singleton])
      | coe c =>
        have hL_app : IsLInterval k Ts ℓ' r' ([] ++ [(c : WithBot α)]) := hL
        obtain ⟨ℓ₀, r₀, hL₀, hc₀, hext₀⟩ := lemma_L_interval_tree_withBot hk hL_app
        obtain ⟨rfl, rfl⟩ := isColexInterval_unique hL₀.colex (isColexInterval_nil k Ts)
        have hin : sbwtSize k Ts - 1 ∈ (endpointLCSInit k Ts).curR := by
          simp only [endpointLCSInit, List.mem_singleton]
        have hres := hhit' 0 (sbwtSize k Ts - 1) [] c hin rfl hL₀ hc₀ (by rw [hext₀]; exact hL_app)
        unfold endpointLCSRound
        dsimp only
        simpa only [hext₀] using hres
  refine ⟨?_, rfl, fun r' ↦ ⟨fun hm ↦ (hnext' r' hm).1, ?_⟩⟩
  · rw [lcsInv_iff]
    intro j
    have hj := hlcs' j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
    · simp only [hj0, ↓reduceIte] at hj ⊢
      by_cases hlt1 : lcsVal k Ts j < 1
      · have h0 : lcsVal k Ts j = 0 := by omega
        simp only [hlt1, ↓reduceIte]
        rw [h0]
        obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
        cases s with
        | nil =>
          have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
          omega
        | cons a tl =>
          obtain ⟨hr', heq⟩ := lemma_L_interval_to_lcs_withBot hL
          have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
            Fin.ext (show j.val - 1 + 1 = j.val by omega)
          rw [hfin, h0] at heq
          obtain ⟨hr'', hlcs'', _⟩ := hcomplete ℓ' (j.val - 1) (a :: tl)
            (by simp only [List.length_cons]; omega) hL
          have hfin2 : (⟨j.val - 1 + 1, hr''⟩ : Fin (sbwtSize k Ts)) = j :=
            Fin.ext (show j.val - 1 + 1 = j.val by omega)
          rwa [hfin2] at hlcs''
      · have hne0 : lcsVal k Ts j ≠ 0 := by omega
        simp only [hlt1, ↓reduceIte, Nat.not_lt_zero, hne0] at hj ⊢
        exact hj
  · rintro ⟨ℓ', s, hs, hL⟩
    exact (hcomplete ℓ' r' s hs hL).2.2

private theorem endpointLCSRound_pos_inv {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) {st : EndpointLCSState (sbwtSize k Ts)}
    (hinv : EndpointLoopInv k Ts d st) :
    EndpointLoopInv k Ts (d + 1) (endpointLCSRound k Ts d st) := by
  obtain ⟨hlcs_d, hnext_nil, hcur_d⟩ := hinv
  rw [lcsInv_iff] at hlcs_d
  have hpart : EndpointPartialInv k Ts d st := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj := hlcs_d j
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
      · simp only [hj0, ↓reduceIte] at hj ⊢
        by_cases hlt : lcsVal k Ts j < d
        · simp only [hlt, ↓reduceIte] at hj ⊢; exact hj
        · simp only [hlt, ↓reduceIte] at hj ⊢
          split_ifs
          · exact Or.inl hj
          · exact hj
    · intro _ hm; rw [hnext_nil] at hm; exact absurd hm List.not_mem_nil
    · intro j hj0 hjd hsome
      have hj := hlcs_d j
      simp only [Nat.ne_of_gt hj0, ↓reduceIte, hjd, lt_self_iff_false] at hj
      rw [hj] at hsome
      exact False.elim (Option.some_ne_none _ hsome.symm)
  have h1 : ∀ hn1 : 1 < sbwtSize k Ts, st.lcs ⟨1, hn1⟩ ≠ none := by
    intro hn1
    have hj := hlcs_d ⟨1, hn1⟩
    simp only [one_ne_zero, ↓reduceIte, lcsVal_one_eq_zero hk hn1,
      show (0 : ℕ) < d by omega] at hj
    rw [hj]
    exact Option.some_ne_none _
  have hrs : ∀ r ∈ st.curR, ∃ ℓ s, s.length = d ∧ IsLInterval k Ts ℓ r s :=
    fun r hr ↦ (hcur_d r).mp hr
  obtain ⟨⟨hlcs', hnext', _⟩, _, _, hhit'⟩ :=
    foldl_endpointStepRight_partialInv hk hdk st.curR hrs st hpart h1
  have hcomplete : ∀ ℓ' r' s, s.length = d + 1 → IsLInterval k Ts ℓ' r' s →
      ∃ hr' : r' + 1 < sbwtSize k Ts,
        (endpointLCSRound k Ts d st).lcs ⟨r' + 1, hr'⟩ = some d ∧
        r' ∈ (endpointLCSRound k Ts d st).curR := by
    intro ℓ' r' s hs hL
    obtain ⟨t, c, ht_len, rfl⟩ := isLInterval_exists_append_coe hL (by omega)
    obtain ⟨ℓ, r, hLt, hc, hext⟩ := lemma_L_interval_tree_withBot hk hL
    have hin : r ∈ st.curR := (hcur_d r).mpr ⟨ℓ, t, by omega, hLt⟩
    have hres := hhit' ℓ r t c hin (by omega) hLt hc (by rw [hext]; exact hL)
    unfold endpointLCSRound
    dsimp only
    simpa only [hext] using hres
  refine ⟨?_, rfl, fun r' ↦ ⟨fun hm ↦ (hnext' r' hm).1, ?_⟩⟩
  · rw [lcsInv_iff]
    intro j
    have hj := hlcs' j
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
    · simp only [hj0, ↓reduceIte] at hj ⊢
      by_cases hlt : lcsVal k Ts j < d
      · have hlt' : lcsVal k Ts j < d + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte] at hj ⊢; exact hj
      · by_cases heq : lcsVal k Ts j = d
        · have hlt' : lcsVal k Ts j < d + 1 := by omega
          simp only [hlt', ↓reduceIte]
          rw [heq]
          obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
          cases s with
          | nil =>
            have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
            omega
          | cons a tl =>
            obtain ⟨hr', htl⟩ := lemma_L_interval_to_lcs_withBot hL
            have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
              Fin.ext (show j.val - 1 + 1 = j.val by omega)
            rw [hfin, heq] at htl
            obtain ⟨hr'', hlcs'', _⟩ := hcomplete ℓ' (j.val - 1) (a :: tl)
              (by simp only [List.length_cons]; omega) hL
            have hfin2 : (⟨j.val - 1 + 1, hr''⟩ : Fin (sbwtSize k Ts)) = j :=
              Fin.ext (show j.val - 1 + 1 = j.val by omega)
            rwa [hfin2] at hlcs''
        · have hnot : ¬ lcsVal k Ts j < d + 1 := by omega
          simp only [hlt, heq, hnot, ↓reduceIte] at hj ⊢; exact hj
  · rintro ⟨ℓ', s, hs, hL⟩
    exact (hcomplete ℓ' r' s hs hL).2.2

/-- Correctness of the endpoint-only linear-time variant (`main.tex:443`): for every `k > 0`
and every `Ts : Finset (List α)`, `linearLCSEndpointsAlgo k Ts = (lcsArray k Ts).map some`. -/
theorem linearLCSEndpointsAlgo_correct {k : ℕ} (hk : 0 < k) (Ts : Finset (List α)) :
    linearLCSEndpointsAlgo k Ts = (lcsArray k Ts).map some := by
  have hloop : ∀ (rem d : ℕ) (st : EndpointLCSState (sbwtSize k Ts)),
      1 ≤ d → d + rem ≤ k → EndpointLoopInv k Ts d st →
      LCSInv k Ts (d + rem) (endpointLCSLoop k Ts rem d st).lcs := by
    intro rem
    induction rem with
    | zero =>
      intro d st _ _ hinv
      simpa only [endpointLCSLoop, Nat.add_zero] using hinv.1
    | succ rem ih =>
      intro d st hd1 hle hinv
      unfold endpointLCSLoop
      cases hcur : st.curR with
      | nil =>
        dsimp only
        have hno_d : ∀ ℓ r s, s.length = d → ¬ IsLInterval k Ts ℓ r s := by
          intro ℓ r s hs hL
          have hmem := (hinv.2.2 r).mpr ⟨ℓ, s, hs, hL⟩
          rw [hcur] at hmem
          exact List.not_mem_nil hmem
        have hno_ge := no_isLInterval_of_ge hk hd1 hno_d
        rw [lcsInv_iff]
        intro j
        have hj := lcsInv_iff.mp hinv.1 j
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte] at hj ⊢; exact hj
        · simp only [hj0, ↓reduceIte] at hj ⊢
          have hlt_d : lcsVal k Ts j < d := by
            by_contra hge
            push Not at hge
            obtain ⟨ℓ', s, hL⟩ := exists_isLInterval_of_lt (show j.val - 1 < sbwtSize k Ts by omega)
            cases s with
            | nil =>
              have huniq := isColexInterval_unique hL.colex (isColexInterval_nil k Ts)
              omega
            | cons a tl =>
              obtain ⟨hr', htl⟩ := lemma_L_interval_to_lcs_withBot hL
              have hfin : (⟨j.val - 1 + 1, hr'⟩ : Fin (sbwtSize k Ts)) = j :=
                Fin.ext (show j.val - 1 + 1 = j.val by omega)
              rw [hfin] at htl
              exact hno_ge (a :: tl).length (by simp only [List.length_cons]; omega)
                ℓ' (j.val - 1) (a :: tl) rfl hL
          have hlt' : lcsVal k Ts j < d + (rem + 1) := by omega
          simp only [hlt_d, hlt', ↓reduceIte] at hj ⊢
          exact hj
      | cons _ _ =>
        have hnext := endpointLCSRound_pos_inv hk hd1 (by omega) hinv
        have hres := ih (d + 1) _ (by omega) (by omega) hnext
        have heq : d + 1 + rem = d + (rem + 1) := by omega
        rwa [heq] at hres
  have hfinal : LCSInv k Ts k (endpointLCSLoop k Ts k 0 (endpointLCSInit k Ts)).lcs := by
    have hstep : ∀ m, m = k →
        endpointLCSLoop k Ts m 0 (endpointLCSInit k Ts) =
          endpointLCSLoop k Ts (k - 1) 1 (endpointLCSRound k Ts 0 (endpointLCSInit k Ts)) := by
      rintro (_ | m) hm
      · omega
      · have hm' : m = k - 1 := by omega
        subst hm'
        rfl
    rw [hstep k rfl]
    have h1 := endpointLCSRound_zero_inv hk Ts
    have hres := hloop (k - 1) 1 _ le_rfl (by omega) h1
    have heq : 1 + (k - 1) = k := by omega
    rwa [heq] at hres
  apply List.ext_getElem
  · simp only [linearLCSEndpointsAlgo, List.length_ofFn, List.length_map, length_lcsArray]
  · intro i hi1 _
    simp only [linearLCSEndpointsAlgo, List.length_ofFn] at hi1
    simp only [linearLCSEndpointsAlgo, List.getElem_ofFn, List.getElem_map,
      getElem_lcsArray k Ts hi1]
    have hj := lcsInv_iff.mp hfinal ⟨i, hi1⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hj
      rw [hj, lcsVal_zero]
    · simp only [hi0, ↓reduceIte, lcsVal_lt_k hk ⟨i, hi1⟩] at hj
      exact hj

private theorem endpointStepChar_potential (k : ℕ) (Ts : Finset (List α)) (val r : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) (c : α) :
    (endpointStepChar k Ts val r st c).nextR.length +
        unsetCount (endpointStepChar k Ts val r st c).lcs =
      st.nextR.length + unsetCount st.lcs ∧
    (endpointStepChar k Ts val r st c).steps = st.steps + 1 := by
  unfold endpointStepChar
  dsimp only
  split_ifs with h
  · cases hval : st.lcs ⟨cArray k Ts c + sbwtRank k Ts c (r + 1) + 1, h⟩ with
    | none =>
      dsimp only
      have hu := unsetCount_update_some hval val
      refine ⟨?_, rfl⟩
      simp only [List.length_cons]
      omega
    | some _ => exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem endpointStepRight_potential (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) (r : ℕ) :
    (endpointStepRight k Ts val st r).nextR.length +
        unsetCount (endpointStepRight k Ts val st r).lcs =
      st.nextR.length + unsetCount st.lcs ∧
    (endpointStepRight k Ts val st r).steps = st.steps + Fintype.card α + 1 := by
  unfold endpointStepRight
  dsimp only
  have hfold : ∀ (cs : List α) (s : EndpointLCSState (sbwtSize k Ts)),
      (cs.foldl (endpointStepChar k Ts val r) s).nextR.length +
          unsetCount (cs.foldl (endpointStepChar k Ts val r) s).lcs =
        s.nextR.length + unsetCount s.lcs ∧
      (cs.foldl (endpointStepChar k Ts val r) s).steps = s.steps + cs.length := by
    intro cs
    induction cs with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons c cs ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨hp1, hs1⟩ := endpointStepChar_potential k Ts val r s c
      obtain ⟨hp2, hs2⟩ := ih (endpointStepChar k Ts val r s c)
      omega
  obtain ⟨hp, hs⟩ := hfold ((Finset.univ : Finset α).sort (· ≤ ·)) st
  have hcard : ((Finset.univ : Finset α).sort (· ≤ ·)).length = Fintype.card α := by
    rw [Finset.length_sort, Finset.card_univ]
  exact ⟨hp, by omega⟩

private theorem endpointLCSRound_potential (k : ℕ) (Ts : Finset (List α)) (val : ℕ)
    (st : EndpointLCSState (sbwtSize k Ts)) (hne : st.curR ≠ []) :
    (endpointLCSRound k Ts val st).curR.length + (endpointLCSRound k Ts val st).nextR.length +
        unsetCount (endpointLCSRound k Ts val st).lcs + st.curR.length =
      st.curR.length + st.nextR.length + unsetCount st.lcs ∧
    (endpointLCSRound k Ts val st).steps ≤
      st.steps + st.curR.length * (Fintype.card α + 2) := by
  unfold endpointLCSRound
  dsimp only
  have hfold : ∀ (rs : List ℕ) (s : EndpointLCSState (sbwtSize k Ts)),
      (rs.foldl (endpointStepRight k Ts val) s).nextR.length +
          unsetCount (rs.foldl (endpointStepRight k Ts val) s).lcs =
        s.nextR.length + unsetCount s.lcs ∧
      (rs.foldl (endpointStepRight k Ts val) s).steps =
        s.steps + rs.length * (Fintype.card α + 1) := by
    intro rs
    induction rs with
    | nil =>
      intro s
      exact ⟨rfl, by simp only [List.foldl_nil, List.length_nil, zero_mul, Nat.add_zero]⟩
    | cons r rs ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨hp1, hs1⟩ := endpointStepRight_potential k Ts val s r
      obtain ⟨hp2, hs2⟩ := ih (endpointStepRight k Ts val s r)
      refine ⟨hp2.trans hp1, ?_⟩
      have hmul : (rs.length + 1) * (Fintype.card α + 1) =
          rs.length * (Fintype.card α + 1) + (Fintype.card α + 1) := by ring
      omega
  obtain ⟨hp, hs⟩ := hfold st.curR st
  have hpos : 1 ≤ st.curR.length := List.length_pos_of_ne_nil hne
  have hmul : st.curR.length * (Fintype.card α + 2) =
      st.curR.length * (Fintype.card α + 1) + st.curR.length := by ring
  exact ⟨by simp only [List.length_nil]; omega, by omega⟩

/-- Linear operation bound for the endpoint-only variant (`main.tex:443`):
`linearLCSEndpointsSteps k Ts ≤ (Fintype.card α + 2) * sbwtSize k Ts + 3`, independent of `k`. -/
theorem linearLCSEndpointsSteps_le (k : ℕ) (Ts : Finset (List α)) :
    linearLCSEndpointsSteps k Ts ≤ (Fintype.card α + 2) * sbwtSize k Ts + 3 := by
  let Φ (st : EndpointLCSState (sbwtSize k Ts)) : ℕ :=
    st.curR.length + st.nextR.length + unsetCount st.lcs
  have hloop : ∀ (rem val : ℕ) (st : EndpointLCSState (sbwtSize k Ts)),
      (endpointLCSLoop k Ts rem val st).steps +
          (Fintype.card α + 2) * Φ (endpointLCSLoop k Ts rem val st) ≤
        st.steps + (Fintype.card α + 2) * Φ st + 1 := by
    intro rem
    induction rem with
    | zero => intro _ _; simp only [endpointLCSLoop]; omega
    | succ rem ih =>
      intro val st
      unfold endpointLCSLoop
      cases hcur : st.curR with
      | nil =>
        dsimp only [Φ]
        rw [hcur]
        omega
      | cons a tl =>
        dsimp only
        have hne : st.curR ≠ [] := by rw [hcur]; exact List.cons_ne_nil a tl
        obtain ⟨hΦ, hst⟩ := endpointLCSRound_potential k Ts val st hne
        have hstep : (endpointLCSRound k Ts val st).steps +
            (Fintype.card α + 2) * Φ (endpointLCSRound k Ts val st) ≤
            st.steps + (Fintype.card α + 2) * Φ st := by
          have hΦ' : Φ (endpointLCSRound k Ts val st) + st.curR.length = Φ st := hΦ
          have hmul : (Fintype.card α + 2) * Φ st =
              (Fintype.card α + 2) * Φ (endpointLCSRound k Ts val st) +
                st.curR.length * (Fintype.card α + 2) := by
            rw [← hΦ']; ring
          omega
        have hih := ih (val + 1) (endpointLCSRound k Ts val st)
        omega
  have hinit_Φ : Φ (endpointLCSInit k Ts) = sbwtSize k Ts := by
    have h01 := unsetCount_init_01 (sbwtSize_pos k Ts)
    dsimp only [Φ, endpointLCSInit]
    split_ifs at h01 ⊢ <;> simp only [List.length_singleton, List.length_nil] <;> omega
  have hbound := hloop k 0 (endpointLCSInit k Ts)
  unfold linearLCSEndpointsSteps
  have hinit_steps : (endpointLCSInit k Ts).steps = 2 := rfl
  rw [hinit_Φ, hinit_steps] at hbound
  omega

/-- Asymptotic $O(n)$ time complexity of the endpoint-only variant (`main.tex:443`) for a fixed
finite alphabet `α`. -/
theorem linearLCSEndpointsAlgo_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : ℕ × Finset (List α) ↦ sbwtSize p.1 p.2)
      (fun p ↦ linearLCSEndpointsSteps p.1 p.2) :=
  Cslib.CostIsBigO.of_le_add_mul 3 (Fintype.card α + 2) fun p ↦ by
    have h := linearLCSEndpointsSteps_le p.1 p.2
    omega

end EndpointOnly

end Papers.arxiv_2306_04850

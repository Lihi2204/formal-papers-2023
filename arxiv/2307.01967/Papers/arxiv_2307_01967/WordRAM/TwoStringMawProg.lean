module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.TwoStringPreProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.FinCases

/-!
# Linear-Time Word-RAM MAW Computation for Two Strings (Lemmas 1–2, Theorem 2, Corollary 1)

Completes the Word-RAM end-to-end correctness and complexity proofs for `k = 2` strings from
`arXiv:2307.01967` (`main.tex:703-794`), compiling `twoStringFixedProg` and
`twoStringTheorem2Prog` into uniform, deterministic, width-blind
`Cslib.WordRAM.Program .standard r` machines.

## Main results

* `Papers.arxiv_2307_01967.lemma1_maw_B10`: **Lemma 1 (`main.tex:703-708`)** — computes
  `MAW(𝒮_{10})` in `O(c · n + |MAW(𝒮_{10})|)` time and `O(n)` working space.
* `Papers.arxiv_2307_01967.lemma2_maw_B11`: **Lemma 2 (`main.tex:763-768`)** — computes
  `MAW(𝒮_{11})` in `O(c · n + |MAW(𝒮_{11})|)` time and `O(n)` working space.
* `Papers.arxiv_2307_01967.theorem2_two_strings`: **Theorem 2 (`theo:two_strings`,
  `main.tex:775-782`)** — computes `MAW(𝒮_B)` for every `B ∈ {01, 10, 11}` in
  `O(c · n + |MAW(𝒮_B)|)` time and `O(n)` working space.
* `Papers.arxiv_2307_01967.corollary1_two_strings_inter`,
  `Papers.arxiv_2307_01967.corollary1_two_strings_symmDiff`,
  `Papers.arxiv_2307_01967.corollary1_two_strings_union`: **Corollary 1 (`coro:two_strings`,
  `main.tex:785-794`)** — computes `MAW(S₁) ∩ MAW(S₂)`, `MAW(S₁) △ MAW(S₂)`, and
  `MAW(S₁) ∪ MAW(S₂)` in optimal output-sensitive time and `O(n)` working space.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-- Target MAW set indexed by the two-string query mode `0..4`. -/
private def twoModeTarget (S₀ S₁ : List ℕ) (mode : ℕ) : Set (List ℕ) :=
  if mode = 0 then mawFamily ![S₀, S₁] ![true, false]
  else if mode = 1 then mawFamily ![S₀, S₁] ![false, true]
  else if mode = 2 then mawFamily ![S₀, S₁] ![true, true]
  else if mode = 3 then symmDiff (maw S₀) (maw S₁)
  else maw S₀ ∪ maw S₁

private theorem list_getD_eq_getElem_tsm {α : Type*} {l : List α} {i : ℕ} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem ncard_union_disjoint {α : Type*} {A B : Set α} {l₁ l₂ : List α}
    (hnd1 : l₁.Nodup) (hm1 : ∀ x, x ∈ l₁ ↔ x ∈ A)
    (hnd2 : l₂.Nodup) (hm2 : ∀ x, x ∈ l₂ ↔ x ∈ B)
    (hdisj : Disjoint A B) :
    (l₁ ++ l₂).Nodup ∧ (∀ x, x ∈ l₁ ++ l₂ ↔ x ∈ A ∪ B) ∧
      (A ∪ B).ncard = l₁.length + l₂.length := by
  have hnd : (l₁ ++ l₂).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx1 y hx2 heq => by
    subst heq; exact Set.disjoint_left.mp hdisj ((hm1 x).mp hx1) ((hm2 x).mp hx2)⟩
  have hmem : ∀ x, x ∈ l₁ ++ l₂ ↔ x ∈ A ∪ B := fun x => by
    simp only [List.mem_append, Set.mem_union, hm1, hm2]
  exact ⟨hnd, hmem, by rw [ncard_eq_length_of_nodup hnd hmem, List.length_append]⟩

private theorem twoStringDispatchProg_spec {w : ℕ} (S₀ S₁ : List ℕ) (σ mode : ℕ)
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hchar0 : ∀ ch ∈ S₀, ch < σ) (hchar1 : ∀ ch ∈ S₁, ch < σ)
    (hTlen : d.Tlen = S₀.length + S₁.length + 2) (hV1 : 1 ≤ d.V)
    (hD : MawDawgState ![S₀, S₁] (fun i => σ + i.val) d sc.E s₀.mem)
    (hdisj : MawScratchDisjoint d sc)
    (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ d.cls) (hfr_par : d.parent + d.V ≤ d.cls)
    (hfr_dep : d.depth + d.V ≤ d.cls) (hfr_rep : d.rep + d.V ≤ d.cls)
    (hfr_op : d.origPos + d.Tlen ≤ d.cls) (hfr_ah : d.adjHead + (d.V + 1) ≤ d.cls)
    (hfr_ac : d.adjChar + sc.E ≤ d.cls) (hfr_ad : d.adjDst + sc.E ≤ d.cls)
    (hfr_cls : d.cls + d.V ≤ sc.scBase)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hadjC_lt : ∀ p < sc.E, s₀.mem (d.adjChar + p) < σ + 2)
    (horig_le : ∀ p < d.Tlen, s₀.mem (d.origPos + p) ≤ S₀.length + S₁.length)
    (hcls_reach : ∀ v < d.V,
      dawgReachable (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
        (buildLCPTree (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).length
          (suffixArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
          (lcpArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
            (suffixArray
              (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)))
        (fun i : Fin 2 => σ + i.val)
        (rawDawgEdges (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
          (suffixArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
          (buildLCPTree (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).length
            (suffixArray
              (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
            (lcpArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
              (suffixArray
                (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse))))
        v →
      s₀.mem (d.cls + v) = oneZeroNodeClass ![S₀, S₁] 1
        (shortestNodeStr (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
          (buildLCPTree (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).length
            (suffixArray
              (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
            (lcpArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
              (suffixArray
                (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)))
          v))
    (hcls_unreach : ∀ v < d.V,
      ¬ dawgReachable (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
        (buildLCPTree (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).length
          (suffixArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
          (lcpArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
            (suffixArray
              (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)))
        (fun i : Fin 2 => σ + i.val)
        (rawDawgEdges (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
          (suffixArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
          (buildLCPTree (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).length
            (suffixArray
              (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse)
            (lcpArray (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse
              (suffixArray
                (concatStrings (appendSeps ![S₀, S₁] (fun i : Fin 2 => σ + i.val))).reverse))))
        v →
      s₀.mem (d.cls + v) = 0)
    (hfit_sig : Fits w (σ + 2))
    (hfit_out : Fits w (s₀.frontier + 1 +
      3 * { x | x ∈ twoModeTarget S₀ S₁ mode ∧ ∀ c ∈ x, c < σ }.ncard + 3 * sc.E + 3)) :
    let outPtr := (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), mode))
    let s' := (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), mode))
    let outList := outputList s'.mem outPtr
    let out := decodeMawTriples (S₀ ++ S₁) outList
    TwoStringDispatchSafe w (((d, sc), σ), mode) s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (twoStringDispatchProg (((d, sc), σ), mode))) ∧
      memoryCost (twoStringDispatchProg (((d, sc), σ), mode)) s₀ ≤
        102 * d.V + 137 * sc.E + 16 + 6 * out.length ∧
      s'.frontier = s₀.frontier + 1 + outList.length ∧
      outList.length = 3 * out.length ∧
      Fits w (outPtr + outList.length) ∧
      out.Nodup ∧
      (∀ x, x ∈ out ↔ x ∈ twoModeTarget S₀ S₁ mode ∧ ∀ c ∈ x, c < σ) := by
  dsimp only
  set S : Fin 2 → List ℕ := ![S₀, S₁]
  set seps : Fin 2 → ℕ := fun i => σ + i.val
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
  set raw := rawDawgEdges T'.reverse sa tTree
  have hT_eq : concatStrings S = S₀ ++ S₁ := by
    have h0 : (List.finRange 2).take 0 = [] := by decide
    have h1 : (List.finRange 2).drop 1 = [(1 : Fin 2)] := by decide
    simpa [S, h0, h1] using concatStrings_split S 0
  have hchar : ∀ i : Fin 2, ∀ ch ∈ S i, ch < σ := fun i => by fin_cases i <;> assumption
  have hsep_ge : ∀ i : Fin 2, σ ≤ seps i := fun i => by dsimp only [seps]; omega
  have hsep : HasUniqueEndMarkers S' seps := hasUniqueEndMarkers_appendSeps_add hchar
  have hB10 : ∀ i : Fin 2, (![true, false] : Fin 2 → Bool) i = false ↔ i = 1 := fun i => by
    fin_cases i <;> decide
  have hB01 : ∀ i : Fin 2, (![false, true] : Fin 2 → Bool) i = false ↔ i = 0 := fun i => by
    fin_cases i <;> decide
  have hne1 : ∃ j : Fin 2, j ≠ 1 := ⟨0, by decide⟩
  have hne0 : ∃ j : Fin 2, j ≠ 0 := ⟨1, by decide⟩
  have hsc_le_fr : sc.scBase ≤ s₀.frontier := by
    have : 0 ≤ mawScratchSize d.V sc.E := Nat.zero_le _; omega
  have hfit_fr : Fits w (s₀.frontier + 1) := hfit_out.of_le (by omega)
  have hfit_5 : Fits w 5 := hfit_out.of_le (by omega)
  have hfit_T : Fits w d.Tlen := hfit_out.of_le (by omega)
  let s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 1⟩
  let outPtr := s₀.frontier
  have hfits_big : ∀ W, ∀ x ≤ W, Fits W x := fun W x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
  have hcls3_iff : ∀ v < d.V, s₀.mem (d.cls + v) = 3 ↔
      dawgReachable T'.reverse tTree seps raw v ∧
      ∀ i, shortestNodeStr T'.reverse tTree v <:+: S i := fun v hv => by
    constructor
    · intro h3
      have hrv : dawgReachable T'.reverse tTree seps raw v := by
        by_contra hnr; rw [hcls_unreach v hv hnr] at h3; omega
      rw [hcls_reach v hv hrv] at h3
      exact ⟨hrv, oneZeroNodeClass_eq_three_iff.mp h3⟩
    · rintro ⟨hrv, hall⟩; rw [hcls_reach v hv hrv]; exact oneZeroNodeClass_eq_three_iff.mpr hall
  -- Helper: run `runB10Pipeline` using `wBig` first to learn exact `cnt = ncard` without needing
  -- `w`
  have hrunB10 : ∀ {s_cur : Memory.State} {B : Fin 2 → Bool} {i₀ : Fin 2},
      (∀ i, B i = false ↔ i = i₀) → (∃ j : Fin 2, j ≠ i₀) →
      s₀.frontier + 1 ≤ s_cur.frontier →
      (∀ a < d.cls, s_cur.mem a = s₀.mem a) →
      (∀ v < d.V, dawgReachable T'.reverse tTree seps raw v →
        s_cur.mem (d.cls + v) = oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v)) →
      (∀ v < d.V, ¬ dawgReachable T'.reverse tTree seps raw v → s_cur.mem (d.cls + v) = 0) →
      let cnt := (Memory.spec 0).clientResult s_cur (runB10Pipeline (d, sc))
      let s_next := (Memory.spec 0).clientState s_cur (runB10Pipeline (d, sc))
      let out := decodeMawTriples (S₀ ++ S₁) (readMemSlice s_next.mem s_cur.frontier (3 * cnt))
      out.Nodup ∧ (∀ x, x ∈ out ↔ x ∈ mawFamily S B ∧ ∀ c ∈ x, c < σ) ∧
      cnt = { x | x ∈ mawFamily S B ∧ ∀ c ∈ x, c < σ }.ncard ∧
      s_next.frontier = s_cur.frontier + 3 * cnt ∧
      (∀ a < s_cur.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s_next.mem a = s_cur.mem a) ∧
      memoryCost (runB10Pipeline (d, sc)) s_cur ≤ 41 * d.V + 55 * sc.E + 5 + 6 * cnt ∧
      (Fits w (s_cur.frontier + 3 * cnt + 3 * sc.E + 3) →
        B10PipelineSafe w (d, sc) s_cur ∧
        (Memory.spec w).ValidHistory s_cur
          ((Memory.spec w).clientHistory s_cur (runB10Pipeline (d, sc)))) := by
    intro s_cur B i₀ hB hne hfr_cur hmem_cur hcl_r hcl_u
    dsimp only
    set cnt := (Memory.spec 0).clientResult s_cur (runB10Pipeline (d, sc))
    have hD_cur : MawDawgState S seps d sc.E s_cur.mem :=
      hD.congr_below hmem_cur hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad
    have hadj_cur : ∀ p < sc.E, s_cur.mem (d.adjChar + p) < σ + 2 := fun p hp => by
      rw [hmem_cur _ (by omega)]; exact hadjC_lt p hp
    have hop_cur : ∀ p < d.Tlen, s_cur.mem (d.origPos + p) ≤ S₀.length + S₁.length := fun p hp => by
      rw [hmem_cur _ (by omega)]; exact horig_le p hp
    set wBig := s_cur.frontier + 3 * cnt + 3 * sc.E + 3 + d.Tlen + σ + 10
    obtain ⟨_, _, hmc, hfr_n, hframe_n, hnd, hmem_out⟩ :=
      runB10Pipeline_spec (w := wBig) (S := S) (seps := seps) (B := B) (i₀ := i₀) d sc (s₀ := s_cur)
        hB hne hchar hsep_ge hsep hD_cur hdisj hcl_r hcl_u
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (fun p hp => hfits_big wBig _ (le_trans (le_of_lt (hadj_cur p hp)) (by omega)))
        (fun p hp => hfits_big wBig _ (le_trans (hop_cur p hp) (by omega)))
        (hfits_big wBig _ (by omega))
        (hfits_big wBig _ (by omega)) (hfits_big wBig 5 (by omega))
    rw [hT_eq] at hnd hmem_out
    have hcnt_eq : cnt = { x | x ∈ mawFamily S B ∧ ∀ c ∈ x, c < σ }.ncard := by
      rw [ncard_eq_length_of_nodup hnd hmem_out, length_decodeMawTriples_slice]
    refine ⟨hnd, hmem_out, hcnt_eq, hfr_n, hframe_n, hmc, fun hfit_c => ?_⟩
    obtain ⟨hsf_w, hv_w, _⟩ :=
      runB10Pipeline_spec (w := w) (S := S) (seps := seps) (B := B) (i₀ := i₀) d sc (s₀ := s_cur)
        hB hne hchar hsep_ge hsep hD_cur hdisj hcl_r hcl_u
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (fun p hp => hfit_sig.of_le (le_of_lt (hadj_cur p hp)))
        (fun p hp => hfit_out.of_le (le_trans (hop_cur p hp) (by omega)))
        hfit_T hfit_c hfit_5
    exact ⟨hsf_w, hv_w⟩
  -- Helper: run `runB11Pipeline` using `wBig` first to learn exact `cnt = ncard`
  have hrunB11 : ∀ {s_cur : Memory.State},
      s₀.frontier + 1 ≤ s_cur.frontier →
      (∀ a < d.cls, s_cur.mem a = s₀.mem a) →
      (∀ v < d.V, s_cur.mem (d.cls + v) = 3 ↔
        dawgReachable T'.reverse tTree seps raw v ∧
        ∀ i, shortestNodeStr T'.reverse tTree v <:+: S i) →
      let cnt := (Memory.spec 0).clientResult s_cur (runB11Pipeline ((d, sc), σ))
      let s_next := (Memory.spec 0).clientState s_cur (runB11Pipeline ((d, sc), σ))
      let out := decodeMawTriples (S₀ ++ S₁) (readMemSlice s_next.mem s_cur.frontier (3 * cnt))
      out.Nodup ∧ (∀ x, x ∈ out ↔ x ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ x, c < σ) ∧
      cnt = { x | x ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ x, c < σ }.ncard ∧
      s_next.frontier = s_cur.frontier + 3 * cnt ∧
      (∀ a < s_cur.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s_next.mem a = s_cur.mem a) ∧
      memoryCost (runB11Pipeline ((d, sc), σ)) s_cur ≤ 16 * d.V + 27 * sc.E + 3 + 6 * cnt ∧
      (Fits w (s_cur.frontier + 3 * cnt + 3 * sc.E + 3) →
        B11PipelineSafe w ((d, sc), σ) s_cur ∧
        (Memory.spec w).ValidHistory s_cur
          ((Memory.spec w).clientHistory s_cur (runB11Pipeline ((d, sc), σ)))) := by
    intro s_cur hfr_cur hmem_cur hcl3
    dsimp only
    set cnt := (Memory.spec 0).clientResult s_cur (runB11Pipeline ((d, sc), σ))
    have hD_cur : MawDawgState S seps d sc.E s_cur.mem :=
      hD.congr_below hmem_cur hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac hfr_ad
    have hadj_cur : ∀ p < sc.E, s_cur.mem (d.adjChar + p) < σ + 2 := fun p hp => by
      rw [hmem_cur _ (by omega)]; exact hadjC_lt p hp
    have hop_cur : ∀ p < d.Tlen, s_cur.mem (d.origPos + p) ≤ S₀.length + S₁.length := fun p hp => by
      rw [hmem_cur _ (by omega)]; exact horig_le p hp
    set wBig := s_cur.frontier + 3 * cnt + 3 * sc.E + 3 + d.Tlen + σ + 10
    obtain ⟨_, _, hmc, hfr_n, hframe_n, hnd, hmem_out⟩ :=
      runB11Pipeline_spec (w := wBig) (S := S) (seps := seps) d sc (s₀ := s_cur)
        hchar hsep_ge hsep hD_cur hdisj hcl3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (fun p hp => hfits_big wBig _ (le_trans (le_of_lt (hadj_cur p hp)) (by omega)))
        (fun p hp => hfits_big wBig _ (le_trans (hop_cur p hp) (by omega)))
        (hfits_big wBig _ (by omega))
        (hfits_big wBig _ (by omega)) (hfits_big wBig 5 (by omega))
    rw [hT_eq] at hnd hmem_out
    have hcnt_eq : cnt = { x | x ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ x, c < σ }.ncard := by
      rw [ncard_eq_length_of_nodup hnd hmem_out, length_decodeMawTriples_slice]
    refine ⟨hnd, hmem_out, hcnt_eq, hfr_n, hframe_n, hmc, fun hfit_c => ?_⟩
    obtain ⟨hsf_w, hv_w, _⟩ :=
      runB11Pipeline_spec (w := w) (S := S) (seps := seps) d sc (s₀ := s_cur)
        hchar hsep_ge hsep hD_cur hdisj hcl3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (fun p hp => hfit_sig.of_le (le_of_lt (hadj_cur p hp)))
        (fun p hp => hfit_out.of_le (le_trans (hop_cur p hp) (by omega)))
        hfit_T hfit_c hfit_5
    exact ⟨hsf_w, hv_w⟩
  have h11_eq : (fun _ : Fin 2 => true) = ![true, true] := by ext i; fin_cases i <;> rfl
  -- Dispatch on the 5 modes
  by_cases hm0 : mode = 0
  · subst hm0
    have htg : twoModeTarget S₀ S₁ 0 = mawFamily S ![true, false] := rfl
    obtain ⟨hnd, hmem_o, hcnt_eq, hfr2, _, hmc2, hsafe2⟩ :=
      hrunB10 (s_cur := s1) hB10 hne1 le_rfl (fun _ _ => rfl) hcls_reach hcls_unreach
    obtain ⟨c, hc_def⟩ : ∃ c, (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc)) = c :=
      ⟨_, rfl⟩
    obtain ⟨s2, hs2_def⟩ : ∃ s2, (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc)) = s2 :=
      ⟨_, rfl⟩
    simp only [hc_def, hs2_def] at hnd hmem_o hcnt_eq hfr2 hmc2 hsafe2
    have hfit_c : Fits w (s1.frontier + 3 * c + 3 * sc.E + 3) := by
      dsimp only [s1]; rw [hcnt_eq]; simpa only [htg] using hfit_out
    obtain ⟨hsf2, hv2⟩ := hsafe2 hfit_c
    have hst : (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), 0)) =
        ⟨Function.update s2.mem outPtr (3 * c), s2.frontier⟩ := by
      rw [twoStringDispatchProg_val]; dsimp only
      rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
      simp only [↓reduceIte]
      change (Memory.spec 0).clientState s1 _ = _
      rw [clientState_bind, hs2_def, hc_def, clientState_bind_write, clientState_pure]
    have hres : (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), 0)) =
      outPtr := by
      rw [twoStringDispatchProg_val]; dsimp only
      rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
      simp only [↓reduceIte]
      change (Memory.spec 0).clientResult s1 _ = _
      rw [clientResult_bind, hs2_def, hc_def, clientResult_bind_write, clientResult_pure]
    have hout_eq : outputList (Function.update s2.mem outPtr (3 * c)) outPtr =
        readMemSlice s2.mem (outPtr + 1) (3 * c) := by
      rw [outputList_eq_readMemSlice (Function.update_self ..)]
      rw [readMemSlice_val]; apply List.map_congr_left
      intro i _; rw [Function.update_of_ne (by omega)]
    rw [hst, hres, hout_eq]
    have hlen_dec : (decodeMawTriples (S₀ ++ S₁) (readMemSlice s2.mem (outPtr +
      1) (3 * c))).length = c :=
      length_decodeMawTriples_slice ..
    refine ⟨twoStringDispatchSafe_mode0 (hfit_5.of_le (by omega)) hsf2
        (by rw [hc_def]; exact hfit_c.of_le (by omega)),
      by rw [twoStringDispatchProg_val]; dsimp only
         refine validHistory_allocDirty_bind hfit_fr ?_
         simp only [↓reduceIte]
         change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
         refine validHistory_bind_step hv2 ?_; rw [hs2_def, hc_def]
         exact validHistory_write_bind (by dsimp only [outPtr, s1] at hfr2 ⊢; omega)
           (hfit_c.of_le (by omega)) (validHistory_pure w _ _),
      by rw [twoStringDispatchProg_val]; dsimp only
         rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
           clientState_allocDirty]
         simp only [↓reduceIte]
         change 1 + memoryCost _ s1 ≤ _
         rw [memoryCost_bind', hs2_def, hc_def, memoryCost_bind', memoryCost_write, memoryCost_pure]
         rw [hlen_dec]; omega,
      by dsimp only [s1, outPtr] at hfr2 ⊢; rw [length_readMemSlice]; omega,
      by rw [length_readMemSlice, hlen_dec],
      by rw [length_readMemSlice]; exact hfit_c.of_le (by dsimp only [s1, outPtr]; omega),
      hnd, hmem_o⟩
  · by_cases hm1 : mode = 1
    · subst hm1
      have htg : twoModeTarget S₀ S₁ 1 = mawFamily S ![false, true] := rfl
      obtain ⟨hsf_sw, hv_sw, hmc_sw, hfr_sw, hmod_sw, hdone_sw⟩ :=
        swap12Prog_spec (w := w) ⟨d.cls, d.V⟩ (s₀ := s1) (by dsimp only [s1]; omega)
          (hfit_fr.of_le (by dsimp only; omega)) (hfit_5.of_le (by omega))
      obtain ⟨s2, hs2_def⟩ : ∃ s2, (Memory.spec 0).clientState s1 (swap12Prog ⟨d.cls, d.V⟩) = s2 :=
        ⟨_, rfl⟩
      rw [hs2_def] at hfr_sw hmod_sw hdone_sw
      obtain ⟨hnd, hmem_o, hcnt_eq, hfr3, _, hmc3, hsafe3⟩ :=
        hrunB10 (s_cur := s2) hB01 hne0 (by rw [hfr_sw])
          (fun a ha => hmod_sw a (by dsimp only; omega))
          (fun v hv hrv => by
            rw [hdone_sw v hv, hcls_reach v hv hrv, oneZeroNodeClass_two_one,
              oneZeroNodeClass_two_zero])
          (fun v hv hnr => by rw [hdone_sw v hv, hcls_unreach v hv hnr]; rfl)
      obtain ⟨c, hc_def⟩ : ∃ c, (Memory.spec 0).clientResult s2 (runB10Pipeline (d, sc)) = c :=
        ⟨_, rfl⟩
      obtain ⟨s3, hs3_def⟩ : ∃ s3, (Memory.spec 0).clientState s2 (runB10Pipeline (d, sc)) = s3 :=
        ⟨_, rfl⟩
      simp only [hc_def, hs3_def] at hnd hmem_o hcnt_eq hfr3 hmc3 hsafe3
      have hfit_c : Fits w (s2.frontier + 3 * c + 3 * sc.E + 3) := by
        rw [hfr_sw]; dsimp only [s1]; rw [hcnt_eq]; simpa only [htg] using hfit_out
      obtain ⟨hsf3, hv3⟩ := hsafe3 hfit_c
      have hst : (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), 1)) =
          ⟨Function.update s3.mem outPtr (3 * c), s3.frontier⟩ := by
        rw [twoStringDispatchProg_val]; dsimp only
        rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        change (Memory.spec 0).clientState s1 _ = _
        rw [clientState_bind, hs2_def, clientState_bind, hs3_def, hc_def, clientState_bind_write,
          clientState_pure]
      have hres : (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), 1)) =
        outPtr := by
        rw [twoStringDispatchProg_val]; dsimp only
        rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        change (Memory.spec 0).clientResult s1 _ = _
        rw [clientResult_bind, hs2_def, clientResult_bind, hs3_def, hc_def, clientResult_bind_write,
          clientResult_pure]
      have hout_eq : outputList (Function.update s3.mem outPtr (3 * c)) outPtr =
          readMemSlice s3.mem (outPtr + 1) (3 * c) := by
        rw [outputList_eq_readMemSlice (Function.update_self ..)]
        rw [readMemSlice_val]; apply List.map_congr_left
        intro i _; rw [Function.update_of_ne (by omega)]
      rw [hst, hres, hout_eq]
      rw [hfr_sw] at hnd hmem_o hfr3
      have hlen_dec : (decodeMawTriples (S₀ ++ S₁) (readMemSlice s3.mem (outPtr +
        1) (3 * c))).length = c :=
        length_decodeMawTriples_slice ..
      refine ⟨twoStringDispatchSafe_mode1 (hfit_5.of_le (by omega)) hsf_sw
          (by rw [hs2_def]; exact hsf3)
          (by rw [hs2_def, hc_def]; exact hfit_c.of_le (by omega)),
        by rw [twoStringDispatchProg_val]; dsimp only
           refine validHistory_allocDirty_bind hfit_fr ?_
           simp only [Nat.reduceEqDiff, ↓reduceIte]
           change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
           refine validHistory_bind_step hv_sw ?_; rw [hs2_def]
           refine validHistory_bind_step hv3 ?_; rw [hs3_def, hc_def]
           exact validHistory_write_bind (by dsimp only [outPtr, s1] at hfr3 ⊢; omega)
             (hfit_c.of_le (by omega)) (validHistory_pure w _ _),
        by rw [twoStringDispatchProg_val]; dsimp only
           rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
             clientState_allocDirty]
           simp only [Nat.reduceEqDiff, ↓reduceIte]
           change 1 + memoryCost _ s1 ≤ _
           rw [memoryCost_bind', hs2_def, memoryCost_bind', hs3_def, hc_def, memoryCost_bind',
             memoryCost_write, memoryCost_pure]
           dsimp only at hmc_sw; rw [hlen_dec]; omega,
        by dsimp only [s1, outPtr] at hfr3 ⊢; rw [length_readMemSlice]; omega,
        by rw [length_readMemSlice, hlen_dec],
        by rw [length_readMemSlice]
           exact hfit_c.of_le (by rw [hfr_sw]; dsimp only [s1, outPtr]; omega),
        hnd, hmem_o⟩
    · by_cases hm2 : mode = 2
      · subst hm2
        have htg : twoModeTarget S₀ S₁ 2 = mawFamily S (fun _ => true) := by
          simp only [twoModeTarget, h11_eq]; rfl
        obtain ⟨hnd, hmem_o, hcnt_eq, hfr2, _, hmc2, hsafe2⟩ :=
          hrunB11 (s_cur := s1) le_rfl (fun _ _ => rfl) hcls3_iff
        obtain ⟨c, hc_def⟩ : ∃ c, (Memory.spec 0).clientResult s1 (runB11Pipeline ((d, sc), σ)) =
          c :=
          ⟨_, rfl⟩
        obtain ⟨s2, hs2_def⟩ : ∃ s2, (Memory.spec 0).clientState s1 (runB11Pipeline ((d, sc), σ)) =
          s2 :=
          ⟨_, rfl⟩
        simp only [hc_def, hs2_def] at hnd hmem_o hcnt_eq hfr2 hmc2 hsafe2
        have hfit_c : Fits w (s1.frontier + 3 * c + 3 * sc.E + 3) := by
          dsimp only [s1]; rw [hcnt_eq]; simpa only [htg] using hfit_out
        obtain ⟨hsf2, hv2⟩ := hsafe2 hfit_c
        have hst : (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), 2)) =
            ⟨Function.update s2.mem outPtr (3 * c), s2.frontier⟩ := by
          rw [twoStringDispatchProg_val]; dsimp only
          rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
          change (Memory.spec 0).clientState s1 _ = _
          rw [clientState_bind, hs2_def, hc_def, clientState_bind_write, clientState_pure]
        have hres : (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), 2)) =
            outPtr := by
          rw [twoStringDispatchProg_val]; dsimp only
          rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
          simp only [Nat.reduceEqDiff, ↓reduceIte]
          change (Memory.spec 0).clientResult s1 _ = _
          rw [clientResult_bind, hs2_def, hc_def, clientResult_bind_write, clientResult_pure]
        have hout_eq : outputList (Function.update s2.mem outPtr (3 * c)) outPtr =
            readMemSlice s2.mem (outPtr + 1) (3 * c) := by
          rw [outputList_eq_readMemSlice (Function.update_self ..)]
          rw [readMemSlice_val]; apply List.map_congr_left
          intro i _; rw [Function.update_of_ne (by omega)]
        rw [hst, hres, hout_eq]
        have hlen_dec : (decodeMawTriples (S₀ ++ S₁) (readMemSlice s2.mem (outPtr +
          1) (3 * c))).length = c :=
          length_decodeMawTriples_slice ..
        refine ⟨twoStringDispatchSafe_mode2 (hfit_5.of_le (by omega)) hsf2
            (by rw [hc_def]; exact hfit_c.of_le (by omega)),
          by rw [twoStringDispatchProg_val]; dsimp only
             refine validHistory_allocDirty_bind hfit_fr ?_
             simp only [Nat.reduceEqDiff, ↓reduceIte]
             change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
             refine validHistory_bind_step hv2 ?_; rw [hs2_def, hc_def]
             exact validHistory_write_bind (by dsimp only [outPtr, s1] at hfr2 ⊢; omega)
               (hfit_c.of_le (by omega)) (validHistory_pure w _ _),
          by rw [twoStringDispatchProg_val]; dsimp only
             rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
               clientState_allocDirty]
             simp only [Nat.reduceEqDiff, ↓reduceIte]
             change 1 + memoryCost _ s1 ≤ _
             rw [memoryCost_bind', hs2_def, hc_def, memoryCost_bind', memoryCost_write,
               memoryCost_pure]
             rw [hlen_dec]; omega,
          by dsimp only [s1, outPtr] at hfr2 ⊢; rw [length_readMemSlice]; omega,
          by rw [length_readMemSlice, hlen_dec],
          by rw [length_readMemSlice]; exact hfit_c.of_le (by dsimp only [s1, outPtr]; omega),
          hnd, fun x => by rw [hmem_o, htg]⟩
      · -- Modes 3 (`△`) and ≥ 4 (`∪`) share Stages 1–3 (`B10`, `swap12`, `B01`)
        obtain ⟨hnd1, hmem1, _, hfr2, hmod2, hmc2, hsafe2⟩ :=
          hrunB10 (s_cur := s1) hB10 hne1 le_rfl (fun _ _ => rfl) hcls_reach hcls_unreach
        obtain ⟨c1, hc1_def⟩ : ∃ c1, (Memory.spec 0).clientResult s1 (runB10Pipeline (d, sc)) =
          c1 :=
          ⟨_, rfl⟩
        obtain ⟨s2, hs2_def⟩ : ∃ s2, (Memory.spec 0).clientState s1 (runB10Pipeline (d, sc)) = s2 :=
          ⟨_, rfl⟩
        simp only [hc1_def, hs2_def] at hnd1 hmem1 hfr2 hmod2 hmc2 hsafe2
        obtain ⟨hsf_sw, hv_sw, hmc_sw, hfr_sw, hmod_sw, hdone_sw⟩ :=
          swap12Prog_spec (w := w) ⟨d.cls, d.V⟩ (s₀ := s2)
            (by rw [hfr2]; dsimp only [s1]; omega)
            (hfit_fr.of_le (by dsimp only; omega)) (hfit_5.of_le (by omega))
        obtain ⟨s3, hs3_def⟩ : ∃ s3, (Memory.spec 0).clientState s2 (swap12Prog ⟨d.cls, d.V⟩) =
          s3 :=
          ⟨_, rfl⟩
        rw [hs3_def] at hfr_sw hmod_sw hdone_sw
        have hs2_lt_sc : ∀ a < sc.scBase, s2.mem a = s₀.mem a := fun a ha =>
          hmod2 a (by dsimp only [s1]; omega) (by omega)
        obtain ⟨hnd2, hmem2, _, hfr4, hmod4, hmc4, hsafe4⟩ :=
          hrunB10 (s_cur := s3) hB01 hne0 (by rw [hfr_sw, hfr2]; dsimp only [s1]; omega)
            (fun a ha => (hmod_sw a (by dsimp only; omega)).trans (hs2_lt_sc a (by omega)))
            (fun v hv hrv => by
              rw [hdone_sw v hv, hs2_lt_sc _ (by dsimp only; omega), hcls_reach v hv hrv,
                oneZeroNodeClass_two_one, oneZeroNodeClass_two_zero])
            (fun v hv hnr => by
              rw [hdone_sw v hv, hs2_lt_sc _ (by dsimp only; omega), hcls_unreach v hv hnr]; rfl)
        obtain ⟨c2, hc2_def⟩ : ∃ c2, (Memory.spec 0).clientResult s3 (runB10Pipeline (d, sc)) =
          c2 :=
          ⟨_, rfl⟩
        obtain ⟨s4, hs4_def⟩ : ∃ s4, (Memory.spec 0).clientState s3 (runB10Pipeline (d, sc)) = s4 :=
          ⟨_, rfl⟩
        simp only [hc2_def, hs4_def] at hnd2 hmem2 hfr4 hmod4 hmc4 hsafe4
        -- Segment 1 output in `s4` equals segment 1 output in `s2`
        have hs4_seg1 : readMemSlice s4.mem (outPtr + 1) (3 * c1) =
            readMemSlice s2.mem (outPtr + 1) (3 * c1) := by
          rw [readMemSlice_val]; apply List.map_congr_left
          intro i hi
          have hi' : i < 3 * c1 := List.mem_range.mp hi
          rw [hmod4 _ (by rw [hfr_sw, hfr2]; dsimp only [s1, outPtr]; omega)
              (by dsimp only [outPtr]; omega),
            hmod_sw _ (by dsimp only [outPtr]; omega)]
        have hdisj12 : Disjoint { x | x ∈ mawFamily S ![true, false] ∧ ∀ c ∈ x, c < σ }
            { x | x ∈ mawFamily S ![false, true] ∧ ∀ c ∈ x, c < σ } := by
          rw [Set.disjoint_left]; intro x hx1 hx2
          exact Set.disjoint_left.mp (disjoint_mawFamily_of_ne (S := S) (by decide)) hx1.1 hx2.1
        have hsd_eq : { x | x ∈ mawFamily S ![true, false] ∧ ∀ c ∈ x, c < σ } ∪
            { x | x ∈ mawFamily S ![false, true] ∧ ∀ c ∈ x, c < σ } =
            { x | x ∈ symmDiff (maw S₀) (maw S₁) ∧ ∀ c ∈ x, c < σ } := by
          ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, symmDiff_maw_eq]; tauto
        obtain ⟨hnd12, hmem12, hcard12⟩ := ncard_union_disjoint hnd1 hmem1 hnd2 hmem2 hdisj12
        rw [hsd_eq, length_decodeMawTriples_slice, length_decodeMawTriples_slice] at hcard12
        rw [hsd_eq] at hmem12
        have hslice12 : decodeMawTriples (S₀ ++ S₁) (readMemSlice s4.mem (outPtr + 1) (3 * (c1 +
          c2))) =
            decodeMawTriples (S₀ ++ S₁) (readMemSlice s2.mem s1.frontier (3 * c1)) ++
            decodeMawTriples (S₀ ++ S₁) (readMemSlice s4.mem s3.frontier (3 * c2)) := by
          rw [decodeMawTriples_slice_add, hs4_seg1, hfr_sw, hfr2]
        by_cases hm3 : mode = 3
        · subst hm3
          have htg : twoModeTarget S₀ S₁ 3 = symmDiff (maw S₀) (maw S₁) := rfl
          have hfit_c2 : Fits w (s3.frontier + 3 * c2 + 3 * sc.E + 3) := by
            rw [hfr_sw, hfr2]; dsimp only [s1]
            rw [show s₀.frontier + 1 + 3 * c1 + 3 * c2 + 3 * sc.E + 3 =
              s₀.frontier + 1 + 3 * (c1 + c2) + 3 * sc.E + 3 by omega, ← hcard12]
            simpa only [htg] using hfit_out
          have hfit_c1 : Fits w (s1.frontier + 3 * c1 + 3 * sc.E + 3) :=
            hfit_c2.of_le (by rw [hfr_sw, hfr2]; omega)
          obtain ⟨hsf2, hv2⟩ := hsafe2 hfit_c1
          obtain ⟨hsf4, hv4⟩ := hsafe4 hfit_c2
          have hst : (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), 3)) =
              ⟨Function.update s4.mem outPtr (3 * (c1 + c2)), s4.frontier⟩ := by
            rw [twoStringDispatchProg_val]; dsimp only
            rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
            simp only [Nat.reduceEqDiff, ↓reduceIte]
            change (Memory.spec 0).clientState s1 _ = _
            rw [clientState_bind, hs2_def, hc1_def, clientState_bind, hs3_def, clientState_bind,
              hs4_def, hc2_def, clientState_bind_write, clientState_pure]
          have hres : (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), 3)) =
              outPtr := by
            rw [twoStringDispatchProg_val]; dsimp only
            rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty]
            simp only [Nat.reduceEqDiff, ↓reduceIte]
            change (Memory.spec 0).clientResult s1 _ = _
            rw [clientResult_bind, hs2_def, hc1_def, clientResult_bind, hs3_def, clientResult_bind,
              hs4_def, hc2_def, clientResult_bind_write, clientResult_pure]
          have hout_eq : outputList (Function.update s4.mem outPtr (3 * (c1 + c2))) outPtr =
              readMemSlice s4.mem (outPtr + 1) (3 * (c1 + c2)) := by
            rw [outputList_eq_readMemSlice (Function.update_self ..)]
            rw [readMemSlice_val]; apply List.map_congr_left
            intro i _; rw [Function.update_of_ne (by omega)]
          rw [hst, hres, hout_eq]
          have hlen_dec : (decodeMawTriples (S₀ ++ S₁)
              (readMemSlice s4.mem (outPtr + 1) (3 * (c1 + c2)))).length = c1 + c2 :=
            length_decodeMawTriples_slice ..
          refine ⟨twoStringDispatchSafe_mode3 (hfit_5.of_le (by omega)) hsf2
              (by rw [hs2_def]; exact hsf_sw) (by rw [hs2_def, hs3_def]; exact hsf4)
              (by rw [hs2_def, hs3_def, hc1_def, hc2_def]
                  exact hfit_c2.of_le (by rw [hfr_sw, hfr2]; omega)),
            by rw [twoStringDispatchProg_val]; dsimp only
               refine validHistory_allocDirty_bind hfit_fr ?_
               simp only [Nat.reduceEqDiff, ↓reduceIte]
               change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
               refine validHistory_bind_step hv2 ?_; rw [hs2_def, hc1_def]
               refine validHistory_bind_step hv_sw ?_; rw [hs3_def]
               refine validHistory_bind_step hv4 ?_; rw [hs4_def, hc2_def]
               exact validHistory_write_bind
                 (by rw [hfr4, hfr_sw, hfr2]; dsimp only [outPtr, s1]; omega)
                 (hfit_c2.of_le (by rw [hfr_sw, hfr2]; omega)) (validHistory_pure w _ _),
            by rw [twoStringDispatchProg_val]; dsimp only
               rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
                 clientState_allocDirty]
               simp only [Nat.reduceEqDiff, ↓reduceIte]
               change 1 + memoryCost _ s1 ≤ _
               rw [memoryCost_bind', hs2_def, hc1_def, memoryCost_bind', hs3_def, memoryCost_bind',
                 hs4_def, hc2_def, memoryCost_bind', memoryCost_write, memoryCost_pure]
               dsimp only at hmc_sw; rw [hlen_dec]; omega,
            by rw [hfr4, hfr_sw, hfr2, length_readMemSlice]; dsimp only [s1]; omega,
            by rw [length_readMemSlice, hlen_dec],
            by rw [length_readMemSlice]
               exact hfit_c2.of_le (by rw [hfr_sw, hfr2]; dsimp only [s1, outPtr]; omega),
            by rw [hslice12]; exact hnd12,
            fun x => by rw [hslice12, htg]; exact hmem12 x⟩
        · -- Mode ≥ 4: Union (`B10` + `B01` + `B11`)
          have htg : twoModeTarget S₀ S₁ mode = maw S₀ ∪ maw S₁ := by
            simp only [twoModeTarget, hm0, hm1, hm2, hm3, ↓reduceIte]
          have hs4_lt_sc : ∀ a < sc.scBase, s4.mem a = s3.mem a := fun a ha =>
            hmod4 a (by rw [hfr_sw, hfr2]; dsimp only [s1]; omega) (by omega)
          obtain ⟨hnd3, hmem3, _, hfr5, hmod5, hmc5, hsafe5⟩ :=
            hrunB11 (s_cur := s4) (by rw [hfr4, hfr_sw, hfr2]; dsimp only [s1]; omega)
              (fun a ha => (hs4_lt_sc a (by omega)).trans
                ((hmod_sw a (by dsimp only; omega)).trans (hs2_lt_sc a (by omega))))
              (fun v hv => by
                rw [hs4_lt_sc _ (by omega), hdone_sw v hv, hs2_lt_sc _ (by dsimp only; omega)]
                have hsw3 : swapCode12 (s₀.mem (d.cls + v)) = 3 ↔ s₀.mem (d.cls + v) = 3 := by
                  rw [swapCode12_val]; split_ifs <;> omega
                rw [hsw3]; exact hcls3_iff v hv)
          obtain ⟨c3, hc3_def⟩ : ∃ c3, (Memory.spec 0).clientResult s4 (runB11Pipeline ((d, sc),
            σ)) = c3 :=
            ⟨_, rfl⟩
          obtain ⟨s5, hs5_def⟩ : ∃ s5, (Memory.spec 0).clientState s4 (runB11Pipeline ((d, sc),
            σ)) = s5 :=
            ⟨_, rfl⟩
          simp only [hc3_def, hs5_def] at hnd3 hmem3 hfr5 hmod5 hmc5 hsafe5
          have hdisj123 : Disjoint { x | x ∈ symmDiff (maw S₀) (maw S₁) ∧ ∀ c ∈ x, c < σ }
              { x | x ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ x, c < σ } := by
            rw [Set.disjoint_left]; intro x hx1 hx2
            rw [symmDiff_maw_eq] at hx1; rw [h11_eq] at hx2
            rcases hx1.1 with h10 | h01
            · exact Set.disjoint_left.mp (disjoint_mawFamily_of_ne (S := S) (by decide)) h10 hx2.1
            · exact Set.disjoint_left.mp (disjoint_mawFamily_of_ne (S := S) (by decide)) h01 hx2.1
          have hun_eq : { x | x ∈ symmDiff (maw S₀) (maw S₁) ∧ ∀ c ∈ x, c < σ } ∪
              { x | x ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ x, c < σ } =
              { x | x ∈ maw S₀ ∪ maw S₁ ∧ ∀ c ∈ x, c < σ } := by
            ext x
            simp only [Set.mem_union, Set.mem_ofPred_eq, symmDiff_maw_eq, union_maw_eq, h11_eq, S]
            constructor
            · rintro (⟨h10 | h01, hlt⟩ | ⟨h11, hlt⟩)
              · exact ⟨Or.inl (Or.inr h10), hlt⟩
              · exact ⟨Or.inr h01, hlt⟩
              · exact ⟨Or.inl (Or.inl h11), hlt⟩
            · rintro ⟨(h11 | h10) | h01, hlt⟩
              · exact Or.inr ⟨h11, hlt⟩
              · exact Or.inl ⟨Or.inl h10, hlt⟩
              · exact Or.inl ⟨Or.inr h01, hlt⟩
          obtain ⟨hnd123, hmem123, hcard123⟩ :=
            ncard_union_disjoint hnd12 hmem12 hnd3 hmem3 hdisj123
          rw [hun_eq, List.length_append, length_decodeMawTriples_slice,
            length_decodeMawTriples_slice, length_decodeMawTriples_slice] at hcard123
          rw [hun_eq] at hmem123
          have hfit_c3 : Fits w (s4.frontier + 3 * c3 + 3 * sc.E + 3) := by
            rw [hfr4, hfr_sw, hfr2]; dsimp only [s1]
            rw [show s₀.frontier + 1 + 3 * c1 + 3 * c2 + 3 * c3 + 3 * sc.E + 3 =
              s₀.frontier + 1 + 3 * (c1 + c2 + c3) + 3 * sc.E + 3 by omega, ← hcard123]
            simpa only [htg] using hfit_out
          have hfit_c2 : Fits w (s3.frontier + 3 * c2 + 3 * sc.E + 3) :=
            hfit_c3.of_le (by rw [hfr4]; omega)
          have hfit_c1 : Fits w (s1.frontier + 3 * c1 + 3 * sc.E + 3) :=
            hfit_c2.of_le (by rw [hfr_sw, hfr2]; omega)
          obtain ⟨hsf2, hv2⟩ := hsafe2 hfit_c1
          obtain ⟨hsf4, hv4⟩ := hsafe4 hfit_c2
          obtain ⟨hsf5, hv5⟩ := hsafe5 hfit_c3
          have hs5_seg12 : readMemSlice s5.mem (outPtr + 1) (3 * (c1 + c2)) =
              readMemSlice s4.mem (outPtr + 1) (3 * (c1 + c2)) := by
            rw [readMemSlice_val]; apply List.map_congr_left
            intro i hi
            have hi' : i < 3 * (c1 + c2) := List.mem_range.mp hi
            rw [hmod5 _ (by rw [hfr4, hfr_sw, hfr2]; dsimp only [s1, outPtr]; omega)
              (by dsimp only [outPtr]; omega)]
          have hslice123 : decodeMawTriples (S₀ ++ S₁)
              (readMemSlice s5.mem (outPtr + 1) (3 * (c1 + c2 + c3))) =
              (decodeMawTriples (S₀ ++ S₁) (readMemSlice s2.mem s1.frontier (3 * c1)) ++
                decodeMawTriples (S₀ ++ S₁) (readMemSlice s4.mem s3.frontier (3 * c2))) ++
              decodeMawTriples (S₀ ++ S₁) (readMemSlice s5.mem s4.frontier (3 * c3)) := by
            rw [decodeMawTriples_slice_add, hs5_seg12, hslice12, hfr4, hfr_sw, hfr2]
            have hidx : outPtr + 1 + 3 * (c1 + c2) = s1.frontier + 3 * c1 + 3 * c2 := by
              dsimp only [s1, outPtr]; omega
            rw [hidx]
          have hst : (Memory.spec 0).clientState s₀ (twoStringDispatchProg (((d, sc), σ), mode)) =
              ⟨Function.update s5.mem outPtr (3 * (c1 + c2 + c3)), s5.frontier⟩ := by
            rw [twoStringDispatchProg_val]; dsimp only
            rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty,
              ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
            change (Memory.spec 0).clientState s1 _ = _
            rw [clientState_bind, hs2_def, hc1_def, clientState_bind, hs3_def, clientState_bind,
              hs4_def, hc2_def, clientState_bind, hs5_def, hc3_def, clientState_bind_write,
              clientState_pure]
          have hres : (Memory.spec 0).clientResult s₀ (twoStringDispatchProg (((d, sc), σ), mode)) =
              outPtr := by
            rw [twoStringDispatchProg_val]; dsimp only
            rw [clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
              ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
            change (Memory.spec 0).clientResult s1 _ = _
            rw [clientResult_bind, hs2_def, hc1_def, clientResult_bind, hs3_def, clientResult_bind,
              hs4_def, hc2_def, clientResult_bind, hs5_def, hc3_def, clientResult_bind_write,
              clientResult_pure]
          have hout_eq : outputList (Function.update s5.mem outPtr (3 * (c1 + c2 + c3))) outPtr =
              readMemSlice s5.mem (outPtr + 1) (3 * (c1 + c2 + c3)) := by
            rw [outputList_eq_readMemSlice (Function.update_self ..)]
            rw [readMemSlice_val]; apply List.map_congr_left
            intro i _; rw [Function.update_of_ne (by omega)]
          rw [hst, hres, hout_eq]
          have hlen_dec : (decodeMawTriples (S₀ ++ S₁)
              (readMemSlice s5.mem (outPtr + 1) (3 * (c1 + c2 + c3)))).length = c1 + c2 + c3 :=
            length_decodeMawTriples_slice ..
          refine ⟨twoStringDispatchSafe_mode_other hm0 hm1 hm2 hm3 (hfit_5.of_le (by omega)) hsf2
              (by rw [hs2_def]; exact hsf_sw) (by rw [hs2_def, hs3_def]; exact hsf4)
              (by rw [hs2_def, hs3_def, hs4_def]; exact hsf5)
              (by rw [hs2_def, hs3_def, hs4_def, hc1_def, hc2_def, hc3_def]
                  exact hfit_c3.of_le (by rw [hfr4, hfr_sw, hfr2]; omega)),
            by rw [twoStringDispatchProg_val]; dsimp only
               refine validHistory_allocDirty_bind hfit_fr ?_
               rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
               change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 _)
               refine validHistory_bind_step hv2 ?_; rw [hs2_def, hc1_def]
               refine validHistory_bind_step hv_sw ?_; rw [hs3_def]
               refine validHistory_bind_step hv4 ?_; rw [hs4_def, hc2_def]
               refine validHistory_bind_step hv5 ?_; rw [hs5_def, hc3_def]
               exact validHistory_write_bind
                 (by rw [hfr5, hfr4, hfr_sw, hfr2]; dsimp only [outPtr, s1]; omega)
                 (hfit_c3.of_le (by rw [hfr4, hfr_sw, hfr2]; omega)) (validHistory_pure w _ _),
            by rw [twoStringDispatchProg_val]; dsimp only
               rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
                 clientState_allocDirty, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
                 ite_eq_right hm3]
               change 1 + memoryCost _ s1 ≤ _
               rw [memoryCost_bind', hs2_def, hc1_def, memoryCost_bind', hs3_def, memoryCost_bind',
                 hs4_def, hc2_def, memoryCost_bind', hs5_def, hc3_def, memoryCost_bind',
                 memoryCost_write, memoryCost_pure]
               dsimp only at hmc_sw; rw [hlen_dec]; omega,
            by rw [hfr5, hfr4, hfr_sw, hfr2, length_readMemSlice]; dsimp only [s1]; omega,
            by rw [length_readMemSlice, hlen_dec],
            by rw [length_readMemSlice]
               exact hfit_c3.of_le (by rw [hfr4, hfr_sw, hfr2]; dsimp only [s1, outPtr]; omega),
            by rw [hslice123]; exact hnd123,
            fun x => by rw [hslice123, htg]; exact hmem123 x⟩

/-! ### Part 2: End-to-end compilation helper for fixed modes (Lemmas 1–2, Corollary 1) -/

private theorem twoStringFixed_main (mode : ℕ) (hmode : mode ≤ 4) :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ twoModeTarget S₀ S₁ mode ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ twoModeTarget S₀ S₁ mode ∧ ∀ ch ∈ x, ch < σ) := by
  obtain ⟨r, C, pc, prog0, hnw0, frontier, outReg, hex⟩ :=
    (twoStringFixedProg_realizes mode).exists_standard_basis_init_program_state_from_words (i := 0)
  let prog := stripRand prog0
  refine ⟨r, 4000 * (C + 1), 220, prog, frontier,
    not_readsWidth_stripRand hnw0, isRandFree_stripRand prog0, ?_⟩
  intro c S₀ S₁ σ hchar0 hchar1 hσ_pow w hfitW hfit_sig hin
  set n := S₀.length + S₁.length
  set words := encodeTwoStringInput S₀ S₁ σ
  set s₀ := Memory.State.init words
  have hwords_len : words.length = 3 + n := by
    change (encodeTwoStringInput S₀ S₁ σ).length = 3 + n
    rw [length_encodeTwoStringInput]; omega
  have hs0_fr : s₀.frontier = 4 + n := by change words.length + 1 = 4 + n; omega
  have hs0_1 : s₀.mem 1 = σ := by change words.getD 0 0 = σ; simp [words, encodeTwoStringInput_val]
  have hs0_2 : s₀.mem 2 = S₀.length := by
    change words.getD 1 0 = S₀.length; simp [words, encodeTwoStringInput_val]
  have hs0_3 : s₀.mem 3 = S₁.length := by
    change words.getD 2 0 = S₁.length; simp [words, encodeTwoStringInput_val]
  have hs0_txt : ∀ p (hp : p < (S₀ ++ S₁).length), s₀.mem (4 + p) = (S₀ ++ S₁)[p] := fun p hp => by
    have hidx : 4 + p = (3 + p) + 1 := by omega
    rw [hidx]; change words.getD (3 + p) 0 = (S₀ ++ S₁)[p]
    rw [list_getD_eq_getElem_tsm (by rw [hwords_len]; simp only [List.length_append] at hp; omega)]
    have hw_eq : words = [σ, S₀.length, S₁.length] ++ (S₀ ++ S₁) := by
      simp [words, encodeTwoStringInput_val]
    simp only [hw_eq]
    rw [List.getElem_append_right (by simp)]
    simp
  obtain ⟨hsfP, hvP, hmcP, hbaseP, hn'P, hsigP, hfrP, hTlenP, hV1P, hVleP, hEleP, hDP, hdisjP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hscP, hadjCP, horigP, hclsR, hclsU⟩ :=
    twoStringPreProg_spec (w := w) (c := c) (hdr := 0) S₀ S₁ σ (s₀ := s₀)
      hchar0 hchar1 hσ_pow hs0_1 hs0_2 hs0_3 hs0_txt hs0_fr (Nat.zero_le 2)
      (hfitW.of_le (by omega)) hfit_sig
  obtain ⟨stP, hstP_def⟩ : ∃ stP, (Memory.spec 0).clientResult s₀ (twoStringPreProg 0) = stP :=
    ⟨_, rfl⟩
  obtain ⟨sP, hsP_def⟩ : ∃ sP, (Memory.spec 0).clientState s₀ (twoStringPreProg 0) = sP := ⟨_, rfl⟩
  simp only [hstP_def, hsP_def] at hbaseP hn'P hsigP hfrP hTlenP hV1P hVleP hEleP hDP hdisjP
  simp only [hstP_def, hsP_def] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hscP hadjCP horigP hclsR hclsU
  have hfrP_eq : sP.frontier = 95 * n + 210 := by omega
  obtain ⟨hsfD, hvD, hmcD, hfrD, hlenD, hfit_outD, hndD, hmemD⟩ :=
    twoStringDispatchProg_spec (w := w) S₀ S₁ σ mode stP.toCase1Args stP.toScratchArgs (s₀ := sP)
      hchar0 hchar1 hTlenP hV1P hDP hdisjP (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 hscP
      hadjCP horigP hclsR hclsU hfit_sig
      (hfitW.of_le (by rw [TwoPreOut.toScratchArgs_E]; omega))
  have hdisp_eq : twoStringDispatchFromPre (stP, mode) =
      twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode) := by
    rw [twoStringDispatchFromPre_val, hsigP]
  have hsf_all : TwoStringFixedSafe mode w () s₀ :=
    twoStringFixedSafe_of (hfitW.of_le (by omega)) hsfP (hfitW.of_le (by omega))
      (by rw [hstP_def, hbaseP, hn'P]; exact hfitW.of_le (by omega))
      (by rw [hstP_def, hsP_def, hsigP]; exact hsfD)
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (twoStringFixedProg mode ())) := by
    rw [twoStringFixedProg_val]
    refine validHistory_bind_step hvP ?_
    rw [hsP_def, hstP_def, hdisp_eq]; exact hvD
  have hst_all : (Memory.spec 0).clientState s₀ (twoStringFixedProg mode ()) =
      (Memory.spec 0).clientState sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode)) := by
    rw [twoStringFixedProg_val]; rw [clientState_bind, hsP_def, hstP_def, hdisp_eq]
  have hres_all : (Memory.spec 0).clientResult s₀ (twoStringFixedProg mode ()) =
      (Memory.spec 0).clientResult sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode)) := by
    rw [twoStringFixedProg_val]; rw [clientResult_bind, hsP_def, hstP_def, hdisp_eq]
  have hmc_all : memoryCost (twoStringFixedProg mode ()) s₀ ≤
      (16 * (n + 2) + 3) * (c + 1) + 835 * (n + 2) + 120 +
      (102 * stP.toCase1Args.V + 137 * stP.toScratchArgs.E + 16 +
        6 * (decodeMawTriples (S₀ ++ S₁)
          (outputList ((Memory.spec 0).clientState s₀ (twoStringFixedProg mode ())).mem
            ((Memory.spec 0).clientResult s₀ (twoStringFixedProg mode ())))).length) := by
    rw [hst_all, hres_all]
    conv_lhs => rw [twoStringFixedProg_val]
    rw [memoryCost_bind', hsP_def, hstP_def, hdisp_eq]
    rw [TwoPreOut.toCase1Args_V, TwoPreOut.toScratchArgs_E] at hmcD ⊢
    dsimp only [n]; omega
  obtain ⟨y, m, hrun0, hhalt0, hmem_eq, _, hm_le⟩ :=
    hex w () words (fun j => nomatch j) (Nat.zero_le _) (hfitW.of_le (by omega)) hin hsf_all hv_all
  have hrc_eq := runClient_memSpec_eq w s₀ (twoStringFixedProg mode ())
  have hcs_eq : (Memory.spec w).clientState s₀ (twoStringFixedProg mode ()) =
      (Memory.spec 0).clientState s₀ (twoStringFixedProg mode ()) := by
    simp only [StateTransitionSpec.clientState, hrc_eq]
  have hcr_eq : (Memory.spec w).clientResult s₀ (twoStringFixedProg mode ()) =
      (Memory.spec 0).clientResult s₀ (twoStringFixedProg mode ()) := by
    simp only [StateTransitionSpec.clientResult, hrc_eq]
  rw [hcs_eq] at hmem_eq; rw [hcr_eq] at hhalt0
  have hmem_m : y.mem = ((Memory.spec 0).clientState s₀ (twoStringFixedProg mode ())).mem := by
    simpa only [memoryState] using congrArg Memory.State.mem hmem_eq
  have hmem_fr : y.regs frontier =
      ((Memory.spec 0).clientState s₀ (twoStringFixedProg mode ())).frontier := by
    simpa only [memoryState] using congrArg Memory.State.frontier hmem_eq
  set outPtr := (Memory.spec 0).clientResult s₀ (twoStringFixedProg mode ())
  set outList := outputList y.mem outPtr
  have hrun := runs_stripRand hrun0
  have hhalt : step w prog ⟨pc, y⟩ = .halt outPtr := by
    simpa only [wordWords, Equiv.funUnique_symm_apply, Equiv.coe_toEmbedding,
      uniqueElim_const] using step_stripRand_of_halt hhalt0
  have houtL_eq : outList = outputList
      ((Memory.spec 0).clientState sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode))).mem
      ((Memory.spec 0).clientResult sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode))) := by
    dsimp only [outList]; rw [hmem_m, hst_all, hres_all]
  have hsteps_le : m + 1 ≤
      4000 * (C + 1) * ((c + 1) * (n + 1) + (decodeMawTriples (S₀ ++ S₁) outList).length) := by
    set L := (decodeMawTriples (S₀ ++ S₁) outList).length
    have hmc_s : memoryCost (twoStringFixedProg mode ()) s₀ + 0 + 1 ≤
        3999 * ((c + 1) * (n + 1) + L) := by
      have hmul : (16 * (n + 2) + 3) * (c + 1) ≤ 35 * ((c + 1) * (n + 1)) := by
        have : 16 * (n + 2) + 3 ≤ 35 * (n + 1) := by omega
        calc (16 * (n + 2) + 3) * (c + 1) ≤ (35 * (n + 1)) * (c + 1) :=
              Nat.mul_le_mul_right _ this
          _ = 35 * ((c + 1) * (n + 1)) := by ring
      have h1 : n + 1 ≤ (c + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      have hout_eq' : (decodeMawTriples (S₀ ++ S₁)
          (outputList ((Memory.spec 0).clientState s₀ (twoStringFixedProg mode ())).mem
            ((Memory.spec 0).clientResult s₀ (twoStringFixedProg mode ())))).length = L := by
        dsimp only [L, outList, outPtr]; rw [hmem_m]
      rw [hout_eq', TwoPreOut.toCase1Args_V, TwoPreOut.toScratchArgs_E] at hmc_all
      omega
    have h2 := Nat.mul_le_mul_left C hmc_s
    have h3 : 1 ≤ (c + 1) * (n + 1) + L := by
      have := Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos n); omega
    have h4 : C * (3999 * ((c + 1) * (n + 1) + L)) + 1 ≤
        4000 * (C + 1) * ((c + 1) * (n + 1) + L) := by
      calc C * (3999 * ((c + 1) * (n + 1) + L)) + 1
          ≤ C * (3999 * ((c + 1) * (n + 1) + L)) + ((c + 1) * (n + 1) + L) := by omega
        _ = (3999 * C + 1) * ((c + 1) * (n + 1) + L) := by ring
        _ ≤ (4000 * (C + 1)) * ((c + 1) * (n + 1) + L) :=
            Nat.mul_le_mul_right _ (by omega)
    change m + 1 ≤ C * (memoryCost _ s₀ + 0 + 1) + 1 at hm_le
    omega
  refine ⟨outList, m + 1, ⟨pc, y⟩, hrun,
    ⟨⟨pc, y⟩, m, outPtr, hrun, hhalt, rfl, by
      rw [houtL_eq, hres_all]; exact hfit_outD, rfl⟩,
    by rw [houtL_eq]; exact hlenD,
    hsteps_le,
    by dsimp only; rw [hmem_fr, hst_all, hfrD, houtL_eq]; omega,
    by rw [houtL_eq]; exact hndD,
    fun x => by rw [houtL_eq]; exact hmemD x⟩

/-! ### Part 3: Headline Theorems (Lemmas 1–2, Theorem 2, Corollary 1) -/

public section

/-- **Lemma 1 (`main.tex:703-708`) — Linear-time MAW computation for `B = 10`**:
There exists a uniform, deterministic, width-blind Word-RAM program computing `MAW(𝒮_{10})`
(represented as duplicate-free `(pos, len, c)` triples over `S₀ ++ S₁`) in
`O(c · (|S₀| + |S₁| + 1) + |MAW(𝒮_{10})|)` time and `O(|S₀| + |S₁| + 1)` words of working space
for polynomial integer alphabets `Σ = [0, σ)` with `σ ≤ (|S₀| + |S₁| + 1)^c`. -/
theorem lemma1_maw_B10 :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ mawFamily ![S₀, S₁] ![true, false] ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ mawFamily ![S₀, S₁] ![true, false] ∧ ∀ ch ∈ x, ch < σ) :=
  twoStringFixed_main 0 (by omega)

/-- **Lemma 2 (`main.tex:763-768`) — Linear-time MAW computation for `B = 11`**:
There exists a uniform, deterministic, width-blind Word-RAM program computing `MAW(𝒮_{11})` in
`O(c · (|S₀| + |S₁| + 1) + |MAW(𝒮_{11})|)` time and `O(|S₀| + |S₁| + 1)` words of working space
for polynomial integer alphabets `Σ = [0, σ)` with `σ ≤ (|S₀| + |S₁| + 1)^c`. -/
theorem lemma2_maw_B11 :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ mawFamily ![S₀, S₁] ![true, true] ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ mawFamily ![S₀, S₁] ![true, true] ∧ ∀ ch ∈ x, ch < σ) :=
  twoStringFixed_main 2 (by omega)

/-- **Theorem 2 (`theo:two_strings`, `main.tex:775-782`)**:
There exists a single uniform, deterministic, width-blind Word-RAM program that, given two strings
`S₀, S₁` over a polynomial integer alphabet `[0, σ)` (`σ ≤ (|S₀| + |S₁| + 1)^c`) and any nonzero
bit vector `B ∈ {01, 10, 11}`, computes `MAW(𝒮_B)` in
`O(c · (|S₀| + |S₁| + 1) + |MAW(𝒮_B)|)` time and `O(|S₀| + |S₁| + 1)` words of working space. -/
theorem theorem2_two_strings :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (B : Fin 2 → Bool) (σ : ℕ),
        (∃ i : Fin 2, B i = true) →
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ mawFamily ![S₀, S₁] B ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringWithBits S₀ S₁ B σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringWithBits S₀ S₁ B σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringWithBits S₀ S₁ B σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ mawFamily ![S₀, S₁] B ∧ ∀ ch ∈ x, ch < σ) := by
  obtain ⟨r, C, pc, prog0, hnw0, frontier, outReg, hex⟩ :=
    twoStringTheorem2Prog_realizes.exists_standard_basis_init_program_state_from_words (i := 0)
  let prog := stripRand prog0
  refine ⟨r, 4000 * (C + 1), 220, prog, frontier,
    not_readsWidth_stripRand hnw0, isRandFree_stripRand prog0, ?_⟩
  intro c S₀ S₁ B σ hB_nz hchar0 hchar1 hσ_pow w hfitW hfit_sig hin
  set n := S₀.length + S₁.length
  set words := encodeTwoStringWithBits S₀ S₁ B σ
  set s₀ := Memory.State.init words
  have hwords_len : words.length = 5 + n := by
    change (encodeTwoStringWithBits S₀ S₁ B σ).length = 5 + n
    rw [length_encodeTwoStringWithBits]; omega
  have hs0_fr : s₀.frontier = 6 + n := by change words.length + 1 = 6 + n; omega
  have hs0_1 : s₀.mem 1 = σ := by
    change words.getD 0 0 = σ; simp [words, encodeTwoStringWithBits_val]
  have hs0_2 : s₀.mem 2 = if B 0 then 1 else 0 := by
    change words.getD 1 0 = _; simp [words, encodeTwoStringWithBits_val]
  have hs0_3 : s₀.mem 3 = if B 1 then 1 else 0 := by
    change words.getD 2 0 = _; simp [words, encodeTwoStringWithBits_val]
  have hs0_4 : s₀.mem 4 = S₀.length := by
    change words.getD 3 0 = S₀.length; simp [words, encodeTwoStringWithBits_val]
  have hs0_5 : s₀.mem 5 = S₁.length := by
    change words.getD 4 0 = S₁.length; simp [words, encodeTwoStringWithBits_val]
  have hs0_txt : ∀ p (hp : p < (S₀ ++ S₁).length), s₀.mem (6 + p) = (S₀ ++ S₁)[p] := fun p hp => by
    have hidx : 6 + p = (5 + p) + 1 := by omega
    rw [hidx]; change words.getD (5 + p) 0 = (S₀ ++ S₁)[p]
    rw [list_getD_eq_getElem_tsm (by rw [hwords_len]; simp only [List.length_append] at hp; omega)]
    have hw_eq : words =
        [σ, if B 0 then 1 else 0, if B 1 then 1 else 0, S₀.length, S₁.length] ++ (S₀ ++ S₁) := by
      simp [words, encodeTwoStringWithBits_val]
    simp only [hw_eq]
    rw [List.getElem_append_right (by simp)]
    simp
  let mode := if s₀.mem 2 = 1 then (if s₀.mem 3 = 1 then 2 else 0) else 1
  have htg_eq : twoModeTarget S₀ S₁ mode = mawFamily ![S₀, S₁] B := by
    dsimp only [mode]
    rw [hs0_2, hs0_3]
    cases h0 : B 0 <;> cases h1 : B 1
    · exfalso; obtain ⟨i, hi⟩ := hB_nz
      fin_cases i
      · exact Bool.false_ne_true (h0.symm.trans hi)
      · exact Bool.false_ne_true (h1.symm.trans hi)
    · have hB_eq : B = ![false, true] := by ext i; fin_cases i <;> assumption
      rw [hB_eq]; rfl
    · have hB_eq : B = ![true, false] := by ext i; fin_cases i <;> assumption
      rw [hB_eq]; rfl
    · have hB_eq : B = ![true, true] := by ext i; fin_cases i <;> assumption
      rw [hB_eq]; rfl
  obtain ⟨hsfP, hvP, hmcP, hbaseP, hn'P, hsigP, hfrP, hTlenP, hV1P, hVleP, hEleP, hDP, hdisjP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hscP, hadjCP, horigP, hclsR, hclsU⟩ :=
    twoStringPreProg_spec (w := w) (c := c) (hdr := 2) S₀ S₁ σ (s₀ := s₀)
      hchar0 hchar1 hσ_pow hs0_1 hs0_4 hs0_5 hs0_txt hs0_fr le_rfl
      (hfitW.of_le (by omega)) hfit_sig
  obtain ⟨stP, hstP_def⟩ : ∃ stP, (Memory.spec 0).clientResult s₀ (twoStringPreProg 2) = stP :=
    ⟨_, rfl⟩
  obtain ⟨sP, hsP_def⟩ : ∃ sP, (Memory.spec 0).clientState s₀ (twoStringPreProg 2) = sP := ⟨_, rfl⟩
  simp only [hstP_def, hsP_def] at hbaseP hn'P hsigP hfrP hTlenP hV1P hVleP hEleP hDP hdisjP
  simp only [hstP_def, hsP_def] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hscP hadjCP horigP hclsR hclsU
  have hfrP_eq : sP.frontier = 95 * n + 212 := by omega
  obtain ⟨hsfD, hvD, hmcD, hfrD, hlenD, hfit_outD, hndD, hmemD⟩ :=
    twoStringDispatchProg_spec (w := w) S₀ S₁ σ mode stP.toCase1Args stP.toScratchArgs (s₀ := sP)
      hchar0 hchar1 hTlenP hV1P hDP hdisjP (by omega) h1 h2 h3 h4 h5 h6 h7 h8 h9 hscP
      hadjCP horigP hclsR hclsU hfit_sig
      (by rw [htg_eq]; exact hfitW.of_le (by rw [TwoPreOut.toScratchArgs_E]; omega))
  have hdisp_eq : twoStringDispatchFromPre (stP, mode) =
      twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode) := by
    rw [twoStringDispatchFromPre_val, hsigP]
  have hsf_all : TwoStringTheorem2Safe w () s₀ :=
    twoStringTheorem2Safe_of (hfitW.of_le (by omega)) hsfP (hfitW.of_le (by omega))
      (by rw [hstP_def, hbaseP, hn'P]; exact hfitW.of_le (by omega))
      (by rw [hstP_def, hsP_def, hsigP]; exact hsfD)
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (twoStringTheorem2Prog ())) := by
    rw [twoStringTheorem2Prog_val]
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_bind_step hvP ?_
    rw [hsP_def, hstP_def, hdisp_eq]; exact hvD
  have hst_all : (Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ()) =
      (Memory.spec 0).clientState sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode)) := by
    rw [twoStringTheorem2Prog_val]
    rw [clientState_bind_read, clientState_bind_read, clientState_bind, hsP_def, hstP_def,
      hdisp_eq]
  have hres_all : (Memory.spec 0).clientResult s₀ (twoStringTheorem2Prog ()) =
      (Memory.spec 0).clientResult sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode)) := by
    rw [twoStringTheorem2Prog_val]
    rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, hsP_def, hstP_def,
      hdisp_eq]
  have hmc_all : memoryCost (twoStringTheorem2Prog ()) s₀ ≤
      2 + ((16 * (n + 2) + 3) * (c + 1) + 835 * (n + 2) + 120) +
      (102 * stP.toCase1Args.V + 137 * stP.toScratchArgs.E + 16 +
        6 * (decodeMawTriples (S₀ ++ S₁)
          (outputList ((Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ())).mem
            ((Memory.spec 0).clientResult s₀ (twoStringTheorem2Prog ())))).length) := by
    rw [hst_all, hres_all]
    conv_lhs => rw [twoStringTheorem2Prog_val]
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', hsP_def, hstP_def, hdisp_eq]
    rw [TwoPreOut.toCase1Args_V, TwoPreOut.toScratchArgs_E] at hmcD ⊢
    dsimp only [n]; omega
  obtain ⟨y, m, hrun0, hhalt0, hmem_eq, _, hm_le⟩ :=
    hex w () words (fun j => nomatch j) (Nat.zero_le _) (hfitW.of_le (by omega)) hin hsf_all hv_all
  have hrc_eq := runClient_memSpec_eq w s₀ (twoStringTheorem2Prog ())
  have hcs_eq : (Memory.spec w).clientState s₀ (twoStringTheorem2Prog ()) =
      (Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ()) := by
    simp only [StateTransitionSpec.clientState, hrc_eq]
  have hcr_eq : (Memory.spec w).clientResult s₀ (twoStringTheorem2Prog ()) =
      (Memory.spec 0).clientResult s₀ (twoStringTheorem2Prog ()) := by
    simp only [StateTransitionSpec.clientResult, hrc_eq]
  rw [hcs_eq] at hmem_eq; rw [hcr_eq] at hhalt0
  have hmem_m : y.mem = ((Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ())).mem := by
    simpa only [memoryState] using congrArg Memory.State.mem hmem_eq
  have hmem_fr : y.regs frontier =
      ((Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ())).frontier := by
    simpa only [memoryState] using congrArg Memory.State.frontier hmem_eq
  set outPtr := (Memory.spec 0).clientResult s₀ (twoStringTheorem2Prog ())
  set outList := outputList y.mem outPtr
  have hrun := runs_stripRand hrun0
  have hhalt : step w prog ⟨pc, y⟩ = .halt outPtr := by
    simpa only [wordWords, Equiv.funUnique_symm_apply, Equiv.coe_toEmbedding,
      uniqueElim_const] using step_stripRand_of_halt hhalt0
  have houtL_eq : outList = outputList
      ((Memory.spec 0).clientState sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode))).mem
      ((Memory.spec 0).clientResult sP
        (twoStringDispatchProg (((stP.toCase1Args, stP.toScratchArgs), σ), mode))) := by
    dsimp only [outList]; rw [hmem_m, hst_all, hres_all]
  have hsteps_le : m + 1 ≤
      4000 * (C + 1) * ((c + 1) * (n + 1) + (decodeMawTriples (S₀ ++ S₁) outList).length) := by
    set L := (decodeMawTriples (S₀ ++ S₁) outList).length
    have hmc_s : memoryCost (twoStringTheorem2Prog ()) s₀ + 0 + 1 ≤
        3999 * ((c + 1) * (n + 1) + L) := by
      have hmul : (16 * (n + 2) + 3) * (c + 1) ≤ 35 * ((c + 1) * (n + 1)) := by
        have : 16 * (n + 2) + 3 ≤ 35 * (n + 1) := by omega
        calc (16 * (n + 2) + 3) * (c + 1) ≤ (35 * (n + 1)) * (c + 1) :=
              Nat.mul_le_mul_right _ this
          _ = 35 * ((c + 1) * (n + 1)) := by ring
      have h1 : n + 1 ≤ (c + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
      have hout_eq' : (decodeMawTriples (S₀ ++ S₁)
          (outputList ((Memory.spec 0).clientState s₀ (twoStringTheorem2Prog ())).mem
            ((Memory.spec 0).clientResult s₀ (twoStringTheorem2Prog ())))).length = L := by
        dsimp only [L, outList, outPtr]; rw [hmem_m]
      rw [hout_eq', TwoPreOut.toCase1Args_V, TwoPreOut.toScratchArgs_E] at hmc_all
      omega
    have h2 := Nat.mul_le_mul_left C hmc_s
    have h3 : 1 ≤ (c + 1) * (n + 1) + L := by
      have := Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos n); omega
    have h4 : C * (3999 * ((c + 1) * (n + 1) + L)) + 1 ≤
        4000 * (C + 1) * ((c + 1) * (n + 1) + L) := by
      calc C * (3999 * ((c + 1) * (n + 1) + L)) + 1
          ≤ C * (3999 * ((c + 1) * (n + 1) + L)) + ((c + 1) * (n + 1) + L) := by omega
        _ = (3999 * C + 1) * ((c + 1) * (n + 1) + L) := by ring
        _ ≤ (4000 * (C + 1)) * ((c + 1) * (n + 1) + L) :=
            Nat.mul_le_mul_right _ (by omega)
    change m + 1 ≤ C * (memoryCost _ s₀ + 0 + 1) + 1 at hm_le
    omega
  refine ⟨outList, m + 1, ⟨pc, y⟩, hrun,
    ⟨⟨pc, y⟩, m, outPtr, hrun, hhalt, rfl, by
      rw [houtL_eq, hres_all]; exact hfit_outD, rfl⟩,
    by rw [houtL_eq]; exact hlenD,
    hsteps_le,
    by dsimp only; rw [hmem_fr, hst_all, hfrD, houtL_eq]; omega,
    by rw [houtL_eq]; exact hndD,
    fun x => by rw [houtL_eq, hmemD, htg_eq]⟩

/-- **Corollary 1 (`coro:two_strings`, `main.tex:785-794`) — Intersection**:
Computes `MAW(S₀) ∩ MAW(S₁)` in `O(c · (|S₀| + |S₁| + 1) + |MAW(S₀) ∩ MAW(S₁)|)` time and
`O(|S₀| + |S₁| + 1)` working space for polynomial integer alphabets. -/
theorem corollary1_two_strings_inter :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ maw S₀ ∩ maw S₁ ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ maw S₀ ∩ maw S₁ ∧ ∀ ch ∈ x, ch < σ) := by
  simpa only [mawFamily_two_11] using lemma2_maw_B11

/-- **Corollary 1 (`coro:two_strings`, `main.tex:785-794`) — Symmetric Difference**:
Computes `MAW(S₀) △ MAW(S₁)` in `O(c · (|S₀| + |S₁| + 1) + |MAW(S₀) △ MAW(S₁)|)` time and
`O(|S₀| + |S₁| + 1)` working space for polynomial integer alphabets. -/
theorem corollary1_two_strings_symmDiff :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ symmDiff (maw S₀) (maw S₁) ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ symmDiff (maw S₀) (maw S₁) ∧ ∀ ch ∈ x, ch < σ) :=
  twoStringFixed_main 3 (by omega)

/-- **Corollary 1 (`coro:two_strings`, `main.tex:785-794`) — Union**:
Computes `MAW(S₀) ∪ MAW(S₁)` in `O(c · (|S₀| + |S₁| + 1) + |MAW(S₀) ∪ MAW(S₁)|)` time and
`O(|S₀| + |S₁| + 1)` working space for polynomial integer alphabets. -/
theorem corollary1_two_strings_union :
    ∃ (r C_t C_s : ℕ) (prog : Program .standard r) (frontier : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ {c : ℕ} (S₀ S₁ : List ℕ) (σ : ℕ),
        (∀ ch ∈ S₀, ch < σ) → (∀ ch ∈ S₁, ch < σ) →
        σ ≤ (S₀.length + S₁.length + 1) ^ c →
        ∀ w,
          Fits w (250 * (S₀.length + S₁.length + 1) +
            3 * { x | x ∈ maw S₀ ∪ maw S₁ ∧ ∀ ch ∈ x, ch < σ }.ncard) →
          Fits w (σ + 2) →
          InputFits w (encodeTwoStringInput S₀ S₁ σ) →
          ∃ outList steps y,
            Runs w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) y (steps - 1) ∧
            ExecutesList w prog (State.init (encodeTwoStringInput S₀ S₁ σ)) outList steps ∧
            let out := decodeMawTriples (S₀ ++ S₁) outList
            outList.length = 3 * out.length ∧
            steps ≤ C_t * ((c + 1) * (S₀.length + S₁.length + 1) + out.length) ∧
            y.data.regs frontier - outList.length ≤ C_s * (S₀.length + S₁.length + 1) ∧
            out.Nodup ∧
            (∀ x, x ∈ out ↔ x ∈ maw S₀ ∪ maw S₁ ∧ ∀ ch ∈ x, ch < σ) :=
  twoStringFixed_main 4 (by omega)

end

end Papers.arxiv_2307_01967

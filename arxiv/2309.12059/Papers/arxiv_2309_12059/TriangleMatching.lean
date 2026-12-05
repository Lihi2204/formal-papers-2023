module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
public import Papers.arxiv_2309_12059.MatchingPolyTime
public import Papers.arxiv_2309_12059.SjfReduction
public import Papers.arxiv_2309_12059.ZigZag
public import Papers.arxiv_2309_12059.NoTripath
public import Papers.arxiv_2309_12059.Tripath
import Papers.arxiv_2309_12059.TriangleMatchingBase
import Papers.arxiv_2309_12059.KeyLinear
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
# Component partition, combined matching + `C_q^k` algorithm, and full dichotomy

This module completes Section 10.2 (`Proposition 10.6`, `Theorem 10.5`) and assembles the full
two-atom dichotomy (`Theorem 2.1`, `main.tex:370-373`).

## Main results

* `prop_component_partition`: `Proposition 10.6` (`main.tex:1142-1151`) — for any `TwoWayDet`
  query `q` admitting no fork-tripath, every database `D` partitions into `q`-connected components
  `C₁, ..., Cₙ`, each either tripath-free or a clique-database, satisfying items (1)–(4).
* `thm_no_fork_triangle_path`: `Theorem 10.5` (`main.tex:1132-1137`) — if `q` is `TwoWayDet` and
  admits no fork-tripath, then `CertainLang q = CertKLang q S.certBound ∪ (MatchingLang q)ᶜ`, and
  hence `CertainLang q ∈ P (encDB S.arity)`.
* `main_theorem`: `Theorem 2.1` (`main.tex:370-373`) — for every two-atom query `q`, either
  `CertainLang q ∈ P (encDB S.arity)` or `coNPComplete (encDB S.arity) (CertainLang q)`.
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity

/-! ### Coord 1 and Coord 2 branch builders for `Proposition 10.6 (1)` -/

private noncomputable def dirOfUnord {β : Type*} {S : Schema} {q : Query S}
    {x y : Fact β S.arity} (_ : MatchesUnord q x y) : Bool := by
  classical
  exact if MatchesPair q x y then true else false

private theorem dirOfUnord_spec {β : Type*} {S : Schema} {q : Query S}
    {x y : Fact β S.arity} (h : MatchesUnord q x y) :
    (dirOfUnord h = true → MatchesPair q x y) ∧
    (dirOfUnord h = false → MatchesPair q y x) := by
  classical
  unfold dirOfUnord
  split_ifs with hp
  · exact ⟨fun _ => hp, fun hf => by cases hf⟩
  · exact ⟨(fun ht => by cases ht), fun _ => h.resolve_left hp⟩

/-- Coord 1 stem realization: walks `W` from `b` to `T₀.e`, then cycles `(T₀.d, T₀.e, T₀.f)`. -/
private noncomputable def mkCoord1Stem {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T₀ : Tripath (α := α) q) (hT0_tri : T₀.IsTriangleTripath)
    {b : Fact α S.arity} {k : ℕ}
    (wK : Fin (k + 1) → Fin S.keyArity → α) (wDir : Fin k → Bool)
    (wOut wIn : Fin k → Fact α S.arity)
    (hwK0 : wK 0 = bkey S b) (hwKk : wK ⟨k, by omega⟩ = bkey S T₀.e)
    (hwStep : ∀ t : Fin k,
      bkey S (wOut t) = wK t.castSucc ∧ bkey S (wIn t) = wK t.succ ∧
      (wDir t = true → MatchesPair q (wOut t) (wIn t)) ∧
      (wDir t = false → MatchesPair q (wIn t) (wOut t)))
    (dirsS_vn : List Bool) :
    { br : BranchReal (β := α) q (List.ofFn wDir ++ dirsS_vn) //
      br.inF ⟨0, by omega⟩ = b } := by
  let wDirs := List.ofFn wDir
  let dirsS := wDirs ++ dirsS_vn
  have hwDirs_len : wDirs.length = k := List.length_ofFn
  let tri₀ := triCycle T₀.d T₀.e T₀.f
  let inS1 : Fin (dirsS.length + 1) → Fact α S.arity := fun t =>
    if h0 : t.1 = 0 then b
    else if hk : t.1 ≤ k then wIn ⟨t.1 - 1, by omega⟩
    else tri₀ (dirHeight dirsS_vn (t.1 - k))
  let outS1 : Fin (dirsS.length + 1) → Fact α S.arity := fun t =>
    if hk : t.1 < k then wOut ⟨t.1, hk⟩
    else tri₀ (dirHeight dirsS_vn (t.1 - k))
  refine ⟨⟨inS1, outS1, fun t _ => ?_, fun t => ?_⟩, by simp [inS1]⟩
  · dsimp only [outS1, inS1]
    split_ifs with hk h0 hk_le
    · have h0_eq : (⟨t.1, hk⟩ : Fin k).castSucc = 0 := Fin.ext h0
      have hstep := (hwStep ⟨t.1, hk⟩).1
      rw [h0_eq, hwK0] at hstep
      exact hstep
    · change bkey S (wOut ⟨t.1, hk⟩) = bkey S (wIn ⟨t.1 - 1, by omega⟩)
      rw [(hwStep ⟨t.1, hk⟩).1, (hwStep ⟨t.1 - 1, by omega⟩).2.1]
      congr 1; ext; simp; omega
    · omega
    · have hk0 : k = 0 := by omega
      have : wK 0 = wK ⟨k, by omega⟩ := by congr 1; ext; omega
      rw [hwK0, hwKk] at this
      simp only [show t.1 - k = 0 by omega, dirHeight_zero, tri₀, triCycle_zero]
      exact this.symm
    · have hkeq : t.1 = k := by omega
      change bkey S (tri₀ (dirHeight dirsS_vn (t.1 - k))) = bkey S (wIn ⟨t.1 - 1, by omega⟩)
      simp only [hkeq, Nat.sub_self, dirHeight_zero, tri₀, triCycle_zero]
      rw [(hwStep ⟨k - 1, by omega⟩).2.1]; symm; convert hwKk using 2; ext; simp; omega
    · rfl
  · by_cases hk : t.1 < k
    · have hdir : dirsS[t.1] = wDir ⟨t.1, hk⟩ := by
        simp [dirsS, List.getElem_append_left (by omega : t.1 < wDirs.length), wDirs]
      have hout : outS1 t.castSucc = wOut ⟨t.1, hk⟩ := by simp [outS1, hk]
      have hin : inS1 t.succ = wIn ⟨t.1, hk⟩ := by
        simp only [inS1, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          show t.1 + 1 ≤ k by omega, Nat.add_sub_cancel]
      rw [hdir, hout, hin]
      exact ⟨(hwStep ⟨t.1, hk⟩).2.2.1, (hwStep ⟨t.1, hk⟩).2.2.2⟩
    · have hlt : t.1 < dirsS.length := t.2
      have hlen_s : dirsS.length = k + dirsS_vn.length := by
        simp only [dirsS, List.length_append, hwDirs_len]
      have hs : t.1 - k < dirsS_vn.length := by omega
      have hdir : dirsS[t.1] = dirsS_vn[t.1 - k]'hs := by
        simp [dirsS, List.getElem_append_right (by omega : wDirs.length ≤ t.1), hwDirs_len]
      have hout : outS1 t.castSucc = tri₀ (dirHeight dirsS_vn (t.1 - k)) := by simp [outS1, hk]
      have hsub : t.1 + 1 - k = (t.1 - k) + 1 := by omega
      have hin : inS1 t.succ = tri₀ (dirHeight dirsS_vn ((t.1 - k) + 1)) := by
        simp only [inS1, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          show ¬(t.1 + 1 ≤ k) by omega, hsub]
      rw [hdir, hout, hin, dirHeight_succ hs]
      constructor
      · intro ht; simp only [ht, ↓reduceIte]
        exact triCycle_step T₀.center_de T₀.center_ef hT0_tri _
      · intro hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [← sub_eq_add_neg]
        exact triCycle_step_sub T₀.center_de T₀.center_ef hT0_tri _

/-- Coord 1 side-branch realization (used for both Left with `dir0 = true, dirEnd = false`,
`shift = -1` and Right with `dir0 = false, dirEnd = true, shift = 1`). -/
private noncomputable def mkCoord1Side {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T₀ : Tripath (α := α) q) (hT0_tri : T₀.IsTriangleTripath)
    {start b : Fact α S.arity} (dir0 dirEnd : Bool) (shift : ℤ)
    (hstep0 : (dir0 = true → MatchesPair q start b) ∧ (dir0 = false → MatchesPair q b start))
    (hstepEnd : (dirEnd = true → MatchesPair q T₀.e (triCycle T₀.d T₀.e T₀.f shift)) ∧
      (dirEnd = false → MatchesPair q (triCycle T₀.d T₀.e T₀.f shift) T₀.e))
    {k : ℕ} (wK : Fin (k + 1) → Fin S.keyArity → α) (wDir : Fin k → Bool)
    (wOut wIn : Fin k → Fact α S.arity)
    (hwK0 : wK 0 = bkey S b) (hwKk : wK ⟨k, by omega⟩ = bkey S T₀.e)
    (hwStep : ∀ t : Fin k,
      bkey S (wOut t) = wK t.castSucc ∧ bkey S (wIn t) = wK t.succ ∧
      (wDir t = true → MatchesPair q (wOut t) (wIn t)) ∧
      (wDir t = false → MatchesPair q (wIn t) (wOut t)))
    (dirs_vn : List Bool) :
    { br : BranchReal (β := α) q ([dir0] ++ List.ofFn wDir ++ [dirEnd] ++ dirs_vn) //
      br.inF ⟨0, by omega⟩ = start } := by
  let wDirs := List.ofFn wDir
  let dirs := [dir0] ++ wDirs ++ [dirEnd] ++ dirs_vn
  have hwDirs_len : wDirs.length = k := List.length_ofFn
  let tri₀ := triCycle T₀.d T₀.e T₀.f
  let in1 : Fin (dirs.length + 1) → Fact α S.arity := fun t =>
    if h0 : t.1 = 0 then start
    else if h1 : t.1 = 1 then b
    else if hk : t.1 ≤ k + 1 then wIn ⟨t.1 - 2, by omega⟩
    else tri₀ (dirHeight dirs_vn (t.1 - (k + 2)) + shift)
  let out1 : Fin (dirs.length + 1) → Fact α S.arity := fun t =>
    if h0 : t.1 = 0 then start
    else if hk : t.1 < k + 1 then wOut ⟨t.1 - 1, by omega⟩
    else if hk1 : t.1 = k + 1 then T₀.e
    else tri₀ (dirHeight dirs_vn (t.1 - (k + 2)) + shift)
  refine ⟨⟨in1, out1, fun t _ => ?_, fun t => ?_⟩, by simp [in1]⟩
  · dsimp only [out1, in1]
    split_ifs with h0 hk h1 hk_le hk1
    · rfl
    · have h0_eq : (⟨t.1 - 1, by omega⟩ : Fin k).castSucc = 0 := Fin.ext (by simp; omega)
      have hstep := (hwStep ⟨t.1 - 1, by omega⟩).1
      rw [h0_eq, hwK0] at hstep
      exact hstep
    · change bkey S (wOut ⟨t.1 - 1, by omega⟩) = bkey S (wIn ⟨t.1 - 2, by omega⟩)
      rw [(hwStep ⟨t.1 - 1, by omega⟩).1, (hwStep ⟨t.1 - 2, by omega⟩).2.1]
      congr 1; ext; simp; omega
    · omega
    · have hk0 : k = 0 := by omega
      have : wK 0 = wK ⟨k, by omega⟩ := by congr 1; ext; omega
      rw [hwK0, hwKk] at this; exact this.symm
    · change bkey S T₀.e = bkey S (wIn ⟨t.1 - 2, by omega⟩)
      rw [(hwStep ⟨t.1 - 2, by omega⟩).2.1]; symm; convert hwKk using 2; ext; simp; omega
    · omega
    · omega
    · omega
    · rfl
  · by_cases h0 : t.1 = 0
    · have hdir : dirs[t.1] = dir0 := by simp [dirs, h0]
      have hout : out1 t.castSucc = start := by simp only [out1, Fin.val_castSucc, h0, ↓reduceDIte]
      have hin : in1 t.succ = b := by
        simp only [in1, Fin.val_succ, h0, show ¬(0 + 1 = 0) by omega, ↓reduceDIte]
      rw [hdir, hout, hin]; exact hstep0
    · by_cases hk : t.1 < k + 1
      · have hdir : dirs[t.1] = wDir ⟨t.1 - 1, by omega⟩ := by
          have hlt1 : t.1 < ([dir0] ++ wDirs).length := by simp [hwDirs_len]; omega
          have hlt2 : t.1 < ([dir0] ++ wDirs ++ [dirEnd]).length := by simp [hwDirs_len]; omega
          dsimp only [dirs]
          rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
            List.getElem_append_right (by simp; omega)]
          simp [wDirs]
        have hout : out1 t.castSucc = wOut ⟨t.1 - 1, by omega⟩ := by
          simp only [out1, Fin.val_castSucc, h0, hk, ↓reduceDIte]
        have hin : in1 t.succ = wIn ⟨t.1 - 1, by omega⟩ := by
          simp only [in1, Fin.val_succ, show t.1 + 1 ≠ 0 by omega, show t.1 + 1 ≠ 1 by omega,
            show t.1 + 1 ≤ k + 1 by omega, ↓reduceDIte]
          congr 1
        rw [hdir, hout, hin]
        exact ⟨(hwStep ⟨t.1 - 1, by omega⟩).2.2.1, (hwStep ⟨t.1 - 1, by omega⟩).2.2.2⟩
      · by_cases hk1 : t.1 = k + 1
        · have hdir : dirs[t.1] = dirEnd := by
            have hlt2 : t.1 < ([dir0] ++ wDirs ++ [dirEnd]).length := by simp [hwDirs_len]; omega
            have hge1 : ([dir0] ++ wDirs).length ≤ t.1 := by simp [hwDirs_len]; omega
            dsimp only [dirs]
            rw [List.getElem_append_left hlt2, List.getElem_append_right hge1]
            simp [hwDirs_len, hk1]
          have hout : out1 t.castSucc = T₀.e := by
            dsimp only [out1, Fin.val_castSucc]; split_ifs; rfl
          have hin : in1 t.succ = tri₀ shift := by
            simp only [in1, Fin.val_succ, show t.1 + 1 ≠ 0 by omega, show t.1 + 1 ≠ 1 by omega,
              show ¬(t.1 + 1 ≤ k + 1) by omega, ↓reduceDIte]
            simp only [hk1, show k + 1 + 1 - (k + 2) = 0 by omega, dirHeight_zero, zero_add]
          rw [hdir, hout, hin]; exact hstepEnd
        · have hlt : t.1 < dirs.length := t.2
          have hlen_d : dirs.length = k + 2 + dirs_vn.length := by
            simp only [dirs, List.length_append, List.length_singleton, hwDirs_len]; omega
          have hs : t.1 - (k + 2) < dirs_vn.length := by omega
          have hdir : dirs[t.1] = dirs_vn[t.1 - (k + 2)]'hs := by
            have hlen3 : ([dir0] ++ wDirs ++ [dirEnd]).length = k + 2 := by
              simp only [List.length_append, List.length_singleton, hwDirs_len]; omega
            dsimp only [dirs]
            rw [List.getElem_append_right (by omega)]
            simp only [hlen3]
          have hout : out1 t.castSucc = tri₀ (dirHeight dirs_vn (t.1 - (k + 2)) + shift) := by
            dsimp only [out1, Fin.val_castSucc]; split_ifs; rfl
          have hsub : t.1 + 1 - (k + 2) = (t.1 - (k + 2)) + 1 := by omega
          have hin : in1 t.succ = tri₀ (dirHeight dirs_vn ((t.1 - (k + 2)) + 1) + shift) := by
            simp only [in1, Fin.val_succ, show t.1 + 1 ≠ 0 by omega, show t.1 + 1 ≠ 1 by omega,
              show ¬(t.1 + 1 ≤ k + 1) by omega, ↓reduceDIte, hsub]
          rw [hdir, hout, hin, dirHeight_succ hs]
          constructor
          · intro ht; simp only [ht, ↓reduceIte]
            have hadd : dirHeight dirs_vn (t.1 - (k + 2)) + 1 + shift =
                (dirHeight dirs_vn (t.1 - (k + 2)) + shift) + 1 := by omega
            rw [hadd]; exact triCycle_step T₀.center_de T₀.center_ef hT0_tri _
          · intro hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hsub' : dirHeight dirs_vn (t.1 - (k + 2)) + (-1) + shift =
                (dirHeight dirs_vn (t.1 - (k + 2)) + shift) - 1 := by omega
            rw [hsub']; exact triCycle_step_sub T₀.center_de T₀.center_ef hT0_tri _

/-- Coord 2 stem realization: cycles `(Tvn.d, Tvn.e, Tvn.f)` during `wDirs`, then follows
`Tvn.stem` in reverse to `Tvn.u₀`. -/
private noncomputable def mkCoord2Stem {S : Schema} {q : Query S}
    (Tvn : Tripath (α := ℕ) q) (hvn_tri : Tvn.IsTriangleTripath) (wDirs : List Bool) :
    let dirsS_vn : List Bool := List.ofFn fun t : Fin (Tvn.stem.length - 1) =>
      dirOfUnord (Tvn.stem_edges (Tvn.stem.length - 2 - t.1) (by have := Tvn.stem_len; omega)).symm
    { br : BranchReal (β := ℕ) q (wDirs ++ dirsS_vn) //
      br.inF ⟨0, by omega⟩ = triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length) ∧
      br.inF ⟨(wDirs ++ dirsS_vn).length, by omega⟩ = Tvn.u₀ } := by
  let mS := Tvn.stem.length
  have hmS2 : 2 ≤ mS := Tvn.stem_len
  let dirsS_vn : List Bool := List.ofFn fun t : Fin (mS - 1) =>
    dirOfUnord (Tvn.stem_edges (mS - 2 - t.1) (by omega)).symm
  let dirsS := wDirs ++ dirsS_vn
  let k := wDirs.length
  let Δ := dirHeight wDirs k
  let tri₂ := triCycle Tvn.d Tvn.e Tvn.f
  have hlenS : dirsS.length = k + (mS - 1) := by simp [dirsS, dirsS_vn, k]
  let inS2 : Fin (dirsS.length + 1) → Fact ℕ S.arity := fun t =>
    if hk : t.1 ≤ k then tri₂ (dirHeight wDirs t.1 - Δ)
    else (Tvn.stem[mS - 1 - (t.1 - k)]'(by omega)).1
  let outS2 : Fin (dirsS.length + 1) → Fact ℕ S.arity := fun t =>
    if hk : t.1 < k then tri₂ (dirHeight wDirs t.1 - Δ)
    else (Tvn.stem[mS - 1 - (t.1 - k)]'(by omega)).2
  refine ⟨⟨inS2, outS2, fun t ht => ?_, fun t => ?_⟩, ?_, ?_⟩
  · have ht' : t.1 < dirsS.length := ht
    dsimp only [outS2, inS2]
    split_ifs with hk hk_le
    · rfl
    · omega
    · have hkeq : t.1 = k := by omega
      simp only [hkeq, Nat.sub_self, Nat.sub_zero,
        show dirHeight wDirs k - Δ = 0 by simp [Δ], tri₂, triCycle_zero, Tvn.e_eq_stem_last]
      exact (Tvn.stem_blocks (mS - 1) (by omega) (by omega)).1.symm
    · exact (Tvn.stem_blocks (mS - 1 - (t.1 - k)) (by omega) (by omega)).1.symm
  · by_cases hk : t.1 < k
    · have hdir : dirsS[t.1] = wDirs[t.1]'hk := by simp [dirsS, List.getElem_append_left hk]
      have hout : outS2 t.castSucc = tri₂ (dirHeight wDirs t.1 - Δ) := by simp [outS2, hk]
      have hin : inS2 t.succ = tri₂ (dirHeight wDirs (t.1 + 1) - Δ) := by
        simp [inS2, show t.1 + 1 ≤ k by omega]
      rw [hdir, hout, hin, dirHeight_succ hk]
      constructor
      · intro ht; simp only [ht, ↓reduceIte]
        have hadd : dirHeight wDirs t.1 + 1 - Δ = (dirHeight wDirs t.1 - Δ) + 1 := by omega
        rw [hadd]; exact triCycle_step Tvn.center_de Tvn.center_ef hvn_tri _
      · intro hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hsub : dirHeight wDirs t.1 + (-1) - Δ = (dirHeight wDirs t.1 - Δ) - 1 := by omega
        rw [hsub]; exact triCycle_step_sub Tvn.center_de Tvn.center_ef hvn_tri _
    · have hlt : t.1 < dirsS.length := t.2
      have hs : t.1 - k < mS - 1 := by omega
      have hdir : dirsS[t.1] = dirsS_vn[t.1 - k]'(by simp [dirsS_vn]; omega) := by
        simp [dirsS, List.getElem_append_right (show wDirs.length ≤ t.1 by omega), k]
      have hout : outS2 t.castSucc = (Tvn.stem[mS - 1 - (t.1 - k)]'(by omega)).2 := by
        simp [outS2, hk]
      have hin : inS2 t.succ = (Tvn.stem[mS - 2 - (t.1 - k)]'(by omega)).1 := by
        simp only [inS2, Fin.val_succ, show ¬(t.1 + 1 ≤ k) by omega, ↓reduceDIte]
        congr 2; omega
      rw [hdir, hout, hin]
      have hd_eq : dirsS_vn[t.1 - k]'(by simp [dirsS_vn]; omega) =
          dirOfUnord (Tvn.stem_edges (mS - 2 - (t.1 - k)) (by omega)).symm := by
        simp [dirsS_vn]
      rw [hd_eq]
      have hspec := dirOfUnord_spec (Tvn.stem_edges (mS - 2 - (t.1 - k)) (by omega)).symm
      have hidx : mS - 2 - (t.1 - k) + 1 = mS - 1 - (t.1 - k) := by omega
      exact ⟨fun ht => by simpa only [hidx] using hspec.1 ht,
        fun hf => by simpa only [hidx] using hspec.2 hf⟩
  · simp [inS2, dirHeight_zero, tri₂, Δ, k]
  · change inS2 ⟨dirsS.length, by omega⟩ = (Tvn.stem[0]'(by omega)).1
    simp only [inS2, show ¬(dirsS.length ≤ k) by omega, ↓reduceDIte]
    congr 2; omega

/-- Coord 2 side-branch realization (used for both Left and Right branches of `Tvn`). -/
private noncomputable def mkCoord2Side {S : Schema} {q : Query S}
    (Tvn : Tripath (α := ℕ) q) (hvn_tri : Tvn.IsTriangleTripath) (wDirs : List Bool)
    (br : List (Fact ℕ S.arity × Fact ℕ S.arity)) (hbr1 : 1 ≤ br.length)
    (hbr_blocks : ∀ i (hi : i < br.length), i + 1 < br.length →
      KeyEq S (br[i]).1 (br[i]).2 ∧ (br[i]).1 ≠ (br[i]).2)
    (hbr_edges : ∀ i (hi : i + 1 < br.length), MatchesUnord q (br[i]).1 (br[i + 1]).2)
    (dir0 dirEnd : Bool) (shift : ℤ)
    (hstart_step :
      (dir0 = true → MatchesPair q
        (triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length + shift))
        (triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length))) ∧
      (dir0 = false → MatchesPair q (triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length))
        (triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length + shift))))
    (hend_step : (dirEnd = true → MatchesPair q Tvn.e (br[0]'(by omega)).2) ∧
      (dirEnd = false → MatchesPair q (br[0]'(by omega)).2 Tvn.e)) :
    let dirs_vn : List Bool := List.ofFn fun t : Fin (br.length - 1) =>
      dirOfUnord (hbr_edges t.1 (by omega))
    { b : BranchReal (β := ℕ) q ([dir0] ++ wDirs ++ [dirEnd] ++ dirs_vn) //
      b.inF ⟨0, by omega⟩ = triCycle Tvn.d Tvn.e Tvn.f (-dirHeight wDirs wDirs.length + shift) ∧
      b.inF ⟨([dir0] ++ wDirs ++ [dirEnd] ++ dirs_vn).length, by omega⟩ =
        (br[br.length - 1]'(by omega)).2 } := by
  let dirs_vn : List Bool := List.ofFn fun t : Fin (br.length - 1) =>
    dirOfUnord (hbr_edges t.1 (by omega))
  let dirs := [dir0] ++ wDirs ++ [dirEnd] ++ dirs_vn
  let k := wDirs.length
  let Δ := dirHeight wDirs k
  let tri₂ := triCycle Tvn.d Tvn.e Tvn.f
  have hlen : dirs.length = k + 2 + (br.length - 1) := by simp [dirs, dirs_vn, k]; omega
  let in2 : Fin (dirs.length + 1) → Fact ℕ S.arity := fun t =>
    if h0 : t.1 = 0 then tri₂ (-Δ + shift)
    else if hk : t.1 ≤ k + 1 then tri₂ (dirHeight wDirs (t.1 - 1) - Δ)
    else (br[t.1 - (k + 2)]'(by omega)).2
  let out2 : Fin (dirs.length + 1) → Fact ℕ S.arity := fun t =>
    if h0 : t.1 = 0 then tri₂ (-Δ + shift)
    else if hk : t.1 ≤ k + 1 then tri₂ (dirHeight wDirs (t.1 - 1) - Δ)
    else (br[t.1 - (k + 2)]'(by omega)).1
  refine ⟨⟨in2, out2, fun t ht => ?_, fun t => ?_⟩, by simp [in2, tri₂, Δ, k], ?_⟩
  · have ht' : t.1 < dirs.length := ht
    dsimp only [out2, in2]
    split_ifs with h0 hk
    · rfl
    · rfl
    · exact (hbr_blocks (t.1 - (k + 2)) (by omega) (by omega)).1
  · by_cases h0 : t.1 = 0
    · have hdir : dirs[t.1] = dir0 := by simp [dirs, h0]
      have hout : out2 t.castSucc = tri₂ (-Δ + shift) := by
        simp only [out2, Fin.val_castSucc, h0, ↓reduceDIte]
      have hin : in2 t.succ = tri₂ (-Δ) := by
        simp only [in2, Fin.val_succ, h0, show ¬(0 + 1 = 0) by omega, show 0 + 1 ≤ k + 1 by omega,
          ↓reduceDIte, Nat.add_sub_cancel, dirHeight_zero, zero_sub]
      rw [hdir, hout, hin]; exact hstart_step
    · by_cases hk : t.1 < k + 1
      · have hdir : dirs[t.1] = wDirs[t.1 - 1]'(by omega) := by
          have hlt1 : t.1 < ([dir0] ++ wDirs).length := by simp; omega
          have hlt2 : t.1 < ([dir0] ++ wDirs ++ [dirEnd]).length := by simp; omega
          dsimp only [dirs]
          rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
            List.getElem_append_right (by simp; omega)]
          simp
        have hout : out2 t.castSucc = tri₂ (dirHeight wDirs (t.1 - 1) - Δ) := by
          simp only [out2, Fin.val_castSucc, h0, show t.1 ≤ k + 1 by omega, ↓reduceDIte]
        have hin : in2 t.succ = tri₂ (dirHeight wDirs ((t.1 - 1) + 1) - Δ) := by
          simp only [in2, Fin.val_succ, show t.1 + 1 ≠ 0 by omega, show t.1 + 1 ≤ k + 1 by omega,
            ↓reduceDIte, Nat.add_sub_cancel, show t.1 - 1 + 1 = t.1 by omega]
        rw [hdir, hout, hin, dirHeight_succ (by omega : t.1 - 1 < wDirs.length)]
        constructor
        · intro ht; simp only [ht, ↓reduceIte]
          have hadd : dirHeight wDirs (t.1 - 1) + 1 - Δ =
              (dirHeight wDirs (t.1 - 1) - Δ) + 1 := by omega
          rw [hadd]; exact triCycle_step Tvn.center_de Tvn.center_ef hvn_tri _
        · intro hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
          have hsub : dirHeight wDirs (t.1 - 1) + (-1) - Δ =
              (dirHeight wDirs (t.1 - 1) - Δ) - 1 := by omega
          rw [hsub]; exact triCycle_step_sub Tvn.center_de Tvn.center_ef hvn_tri _
      · by_cases hk1 : t.1 = k + 1
        · have hdir : dirs[t.1] = dirEnd := by
            have hlt2 : t.1 < ([dir0] ++ wDirs ++ [dirEnd]).length := by simp; omega
            have hge1 : ([dir0] ++ wDirs).length ≤ t.1 := by simp; omega
            dsimp only [dirs]
            rw [List.getElem_append_left hlt2, List.getElem_append_right hge1]
            simp [k, hk1]
          have hout : out2 t.castSucc = Tvn.e := by
            dsimp only [out2, Fin.val_castSucc]
            split_ifs <;> first | omega | (simp only [hk1, Nat.add_sub_cancel,
              show dirHeight wDirs k - Δ = 0 by simp [Δ], tri₂, triCycle_zero])
          have hin : in2 t.succ = (br[0]'(by omega)).2 := by
            simp only [in2, Fin.val_succ, show t.1 + 1 ≠ 0 by omega,
              show ¬(t.1 + 1 ≤ k + 1) by omega, ↓reduceDIte]
            congr 2; omega
          rw [hdir, hout, hin]; exact hend_step
        · have hlt : t.1 < dirs.length := t.2
          have hs : t.1 - (k + 2) < br.length - 1 := by omega
          have hdir : dirs[t.1] = dirs_vn[t.1 - (k + 2)]'(by simp [dirs_vn]; omega) := by
            have hlen3 : ([dir0] ++ wDirs ++ [dirEnd]).length = k + 2 := by
              simp only [List.length_append, List.length_singleton, k]; omega
            dsimp only [dirs]
            rw [List.getElem_append_right (by omega)]
            simp only [hlen3]
          have hout : out2 t.castSucc = (br[t.1 - (k + 2)]'(by omega)).1 := by
            simp only [out2, Fin.val_castSucc, h0, show ¬(t.1 ≤ k + 1) by omega, ↓reduceDIte]
          have hin : in2 t.succ = (br[(t.1 - (k + 2)) + 1]'(by omega)).2 := by
            simp only [in2, Fin.val_succ, show t.1 + 1 ≠ 0 by omega,
              show ¬(t.1 + 1 ≤ k + 1) by omega, ↓reduceDIte]
            congr 2; omega
          rw [hdir, hout, hin]
          have hd_eq : dirs_vn[t.1 - (k + 2)]'(by simp [dirs_vn]; omega) =
              dirOfUnord (hbr_edges (t.1 - (k + 2)) (by omega)) := by
            simp [dirs_vn]
          rw [hd_eq]
          exact dirOfUnord_spec (hbr_edges (t.1 - (k + 2)) (by omega))
  · change in2 ⟨dirs.length, by omega⟩ = (br[br.length - 1]'(by omega)).2
    simp only [in2, show dirs.length ≠ 0 by omega, show ¬(dirs.length ≤ k + 1) by omega,
      ↓reduceDIte]
    congr 2; omega

private theorem admitsForkTripath_of_connected_triangle_and_protoFork
    {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {C : Database α S.arity}
    (T₀ : Tripath (α := α) q) (hT0_sub : T₀.toDatabase ⊆ C) (hT0_tri : T₀.IsTriangleTripath)
    {a b c : Fact α S.arity} (hbC : b ∈ C)
    (hab : MatchesPair q a b) (hbc : MatchesPair q b c) (hnca : ¬MatchesPair q c a)
    (hconn : (BlockGraph q C).Reachable
      ⟨bkey S b, Finset.mem_image.mpr ⟨b, hbC, rfl⟩⟩
      ⟨bkey S T₀.e, Finset.mem_image.mpr ⟨T₀.e, hT0_sub T₀.e_mem_toDatabase, rfl⟩⟩) :
    AdmitsForkTripath q := by
  obtain ⟨Tvn, hvn_nice, -, hvn_tri_imp⟩ := prop_nice_tripath htwd T₀
  have hvn_tri : Tvn.IsTriangleTripath := hvn_tri_imp hT0_tri
  have hvn : Tvn.VariableNice := by
    rcases hvn_nice with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2, -⟩
    exact ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
  have hinfAB : ¬∃ r : ℕ, ForcedAB q r := fun hfin =>
    no_triangle_tripath_of_finite_r0 hfin Tvn hvn_tri
  have hinfBA : ¬∃ r : ℕ, ForcedBA q r := fun ⟨r, hr⟩ => by
    have hfin_sw : ∃ r : ℕ, ForcedAB q.swap r := ⟨r, forcedBA_iff_forcedAB_swap.mp hr⟩
    have htri_sw : Tvn.swap.IsTriangleTripath := by
      change MatchesPair q.swap Tvn.swap.f Tvn.swap.d
      rw [Tripath.swap_f, Tripath.swap_d, matchesPair_swap_iff]
      exact hvn_tri
    exact no_triangle_tripath_of_finite_r0 hfin_sw Tvn.swap htri_sw
  rcases hconn with ⟨walkW⟩
  obtain ⟨wK, wDir, wOut, wIn, hwK0, hwKk, hwStep⟩ := blockWalk_of_walk walkW
  let wDirs := List.ofFn wDir
  let Δ := dirHeight wDirs wDirs.length
  let c2S := mkCoord2Stem Tvn hvn_tri wDirs
  let c2L := mkCoord2Side Tvn hvn_tri wDirs Tvn.leftBranch Tvn.left_len Tvn.left_blocks
    Tvn.left_edges true false (-1)
    ⟨(fun _ => by
        rw [← sub_eq_add_neg]
        exact triCycle_step_sub Tvn.center_de Tvn.center_ef hvn_tri (-Δ)),
      fun h => by cases h⟩
    ⟨(fun h => by cases h), fun _ => Tvn.center_de⟩
  let c2R := mkCoord2Side Tvn hvn_tri wDirs Tvn.rightBranch Tvn.right_len Tvn.right_blocks
    Tvn.right_edges false true 1
    ⟨(fun h => by cases h), fun _ => triCycle_step Tvn.center_de Tvn.center_ef hvn_tri (-Δ)⟩
    ⟨fun _ => Tvn.center_ef, fun h => by cases h⟩
  let dirsS_vn : List Bool := List.ofFn fun t : Fin (Tvn.stem.length - 1) =>
    dirOfUnord (Tvn.stem_edges (Tvn.stem.length - 2 - t.1) (by have := Tvn.stem_len; omega)).symm
  let dirsL_vn : List Bool := List.ofFn fun t : Fin (Tvn.leftBranch.length - 1) =>
    dirOfUnord (Tvn.left_edges t.1 (by omega))
  let dirsR_vn : List Bool := List.ofFn fun t : Fin (Tvn.rightBranch.length - 1) =>
    dirOfUnord (Tvn.right_edges t.1 (by omega))
  let c1S := mkCoord1Stem T₀ hT0_tri wK wDir wOut wIn hwK0 hwKk hwStep dirsS_vn
  let c1L := mkCoord1Side T₀ hT0_tri true false (-1)
    ⟨fun _ => hab, fun h => by cases h⟩
    ⟨(fun h => by cases h), fun _ => by rw [triCycle_neg_one]; exact T₀.center_de⟩
    wK wDir wOut wIn hwK0 hwKk hwStep dirsL_vn
  let c1R := mkCoord1Side T₀ hT0_tri false true 1
    ⟨(fun h => by cases h), fun _ => hbc⟩
    ⟨fun _ => by rw [triCycle_one]; exact T₀.center_ef, fun h => by cases h⟩
    wK wDir wOut wIn hwK0 hwKk hwStep dirsR_vn
  have hS1 : 1 ≤ (wDirs ++ dirsS_vn).length := by
    have := Tvn.stem_len; simp [dirsS_vn]; omega
  refine admitsForkTripath_of_branchReals htwd hinfAB hinfBA hS1 c1S.1 c1L.1 c1R.1
    (by rw [c1L.2, c1S.2]; exact hab)
    (by rw [c1S.2, c1R.2]; exact hbc)
    (by rw [c1R.2, c1L.2]; exact hnca)
    Tvn hvn hvn_tri Δ c2S.1 c2L.1 c2R.1
    (by simpa [sub_eq_add_neg] using c2L.2.1)
    c2S.2.1 c2R.2.1 c2S.2.2 c2L.2.2 c2R.2.2

/-! ### `Proposition 10.6`, `Theorem 10.5`, and `Theorem 2.1` (`main_theorem`) -/

/-- `Proposition 10.6` (`prop-component-partition`, `main.tex:1142-1151`): for any `TwoWayDet`
query `q` admitting no fork-tripath and any database `D`, there is a partition `C₀, ..., C_{n-1}`
of `D` such that:
1. every component `C i` either contains no tripath or is a clique-database for `q`;
2. `Certain q D ↔ ∃ i, Certain q (C i)`;
3. for every `k`, `(∃ i, CertK q k (C i)) → CertK q k D`;
4. `Matching q D → ∀ i, Matching q (C i)`. -/
theorem prop_component_partition {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hnf : ¬AdmitsForkTripath q) (D : Database α S.arity) :
    ∃ (n : ℕ) (C : Fin n → Database α S.arity),
      (∀ i, C i ⊆ D) ∧
      (∀ a ∈ D, ∃! i, a ∈ C i) ∧
      (∀ i, ¬ContainsTripath q (C i) ∨ IsCliqueDatabase q (C i)) ∧
      (Certain q D ↔ ∃ i, Certain q (C i)) ∧
      (∀ k, (∃ i, CertK q k (C i)) → CertK q k D) ∧
      (Matching q D → ∀ i, Matching q (C i)) := by
  classical
  let G := BlockGraph q D
  let Comp := G.ConnectedComponent
  have : Fintype Comp := Fintype.ofFinite Comp
  let e := Fintype.equivFin Comp
  let n := Fintype.card Comp
  let compOf : {a : Fact α S.arity // a ∈ D} → Fin n := fun a =>
    e (G.connectedComponentMk ⟨bkey S a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩)
  let C : Fin n → Database α S.arity := fun i =>
    D.filter fun a => ∃ ha : a ∈ D, compOf ⟨a, ha⟩ = i
  have hC_sub : ∀ i, C i ⊆ D := fun i => Finset.filter_subset _ _
  have hmem_C : ∀ {i} {a}, a ∈ C i ↔ ∃ ha : a ∈ D, compOf ⟨a, ha⟩ = i := fun {i a} => by
    simp only [C, Finset.mem_filter]
    exact ⟨fun ⟨_, h⟩ => h, fun ⟨ha, h⟩ => ⟨ha, ha, h⟩⟩
  have hpart : ∀ a ∈ D, ∃! i, a ∈ C i := fun a ha =>
    ⟨compOf ⟨a, ha⟩, hmem_C.mpr ⟨ha, rfl⟩, fun j hj => (hmem_C.mp hj).2.symm⟩
  have hblock_same : ∀ {a b : Fact α S.arity} (ha : a ∈ D) (hb : b ∈ D),
      KeyEq S a b → compOf ⟨a, ha⟩ = compOf ⟨b, hb⟩ := fun ha hb hkeq => by
    simp only [compOf]
    congr 2; exact Subtype.ext hkeq
  have hsol_same : ∀ {a b : Fact α S.arity} (ha : a ∈ D) (hb : b ∈ D),
      MatchesUnord q a b → compOf ⟨a, ha⟩ = compOf ⟨b, hb⟩ := by
    intro a b ha hb hab
    by_cases hkeq : KeyEq S a b
    · exact hblock_same ha hb hkeq
    · have hne : (⟨bkey S a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩ :
          {κ // κ ∈ blockKeys S D}) ≠ ⟨bkey S b, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩ :=
        fun h => hkeq (congrArg Subtype.val h)
      have hadj : G.Adj ⟨bkey S a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
          ⟨bkey S b, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩ :=
        ⟨hne, a, ha, b, hb, rfl, rfl, hab⟩
      exact congrArg e (SimpleGraph.ConnectedComponent.sound hadj.reachable)
  have hblk_eq : ∀ i κ, κ ∈ blockKeys S (C i) → blockByKey S (C i) κ = blockByKey S D κ := by
    intro i κ hκ
    rcases Finset.mem_image.mp hκ with ⟨a₀, ha0C, rfl⟩
    obtain ⟨ha0D, hcomp0⟩ := hmem_C.mp ha0C
    ext u
    simp only [mem_blockByKey_iff]
    refine ⟨fun ⟨huC, hk⟩ => ⟨hC_sub i huC, hk⟩, fun ⟨huD, hk⟩ => ⟨?_, hk⟩⟩
    exact hmem_C.mpr ⟨huD, (hblock_same huD ha0D hk).trans hcomp0⟩
  refine ⟨n, C, hC_sub, hpart, ?_, ?_, ?_, ?_⟩
  · -- Item (1): every component `C i` either has no tripath or is a clique-database.
    intro i
    by_cases hct : ContainsTripath q (C i)
    · right
      by_contra hnc
      rcases hct with ⟨T₀, hT0_sub⟩
      have hT0_tri : T₀.IsTriangleTripath := Classical.byContradiction fun hfork =>
        hnf (T₀.admitsForkTripath_of_exists hfork)
      obtain ⟨a, haC, b, hbC, c, hcC, hab, hbc, hnca⟩ :=
        exists_protoFork_of_not_isCliqueDatabase htwd hnc
      have hbD : b ∈ D := hC_sub i hbC
      have heC : T₀.e ∈ C i := hT0_sub T₀.e_mem_toDatabase
      have heD : T₀.e ∈ D := hC_sub i heC
      have hcomp_eq : G.connectedComponentMk ⟨bkey S b, Finset.mem_image.mpr ⟨b, hbD, rfl⟩⟩ =
          G.connectedComponentMk ⟨bkey S T₀.e, Finset.mem_image.mpr ⟨T₀.e, heD, rfl⟩⟩ :=
        e.injective ((hmem_C.mp hbC).2.trans (hmem_C.mp heC).2.symm)
      rcases SimpleGraph.ConnectedComponent.exact hcomp_eq with ⟨pD⟩
      have hlift_walk : ∀ {u v : {κ // κ ∈ blockKeys S D}} (p : G.Walk u v),
          e (G.connectedComponentMk u) = i →
          ∃ (huC : u.1 ∈ blockKeys S (C i)) (hvC : v.1 ∈ blockKeys S (C i)),
            (BlockGraph q (C i)).Reachable ⟨u.1, huC⟩ ⟨v.1, hvC⟩ := by
        intro u v p
        induction p with
        | @nil u =>
          intro hcu
          rcases Finset.mem_image.mp u.2 with ⟨x, hxD, hkx⟩
          have hxC : x ∈ C i := hmem_C.mpr ⟨hxD,
            (congrArg (fun v => e (G.connectedComponentMk v)) (Subtype.ext hkx)).trans hcu⟩
          have huC : u.1 ∈ blockKeys S (C i) := Finset.mem_image.mpr ⟨x, hxC, hkx⟩
          exact ⟨huC, huC, SimpleGraph.Reachable.refl _⟩
        | @cons x y z hadj rest ih =>
          intro hcx
          have hcy : e (G.connectedComponentMk y) = i :=
            (congrArg e (SimpleGraph.ConnectedComponent.sound hadj.reachable)).symm.trans hcx
          rcases ih hcy with ⟨hyC, hzC, hreach_yz⟩
          rcases hadj with ⟨hne, x₁, hx1D, y₁, hy1D, hkx1, hky1, hxy⟩
          have hx1C : x₁ ∈ C i := hmem_C.mpr ⟨hx1D,
            (congrArg (fun v => e (G.connectedComponentMk v)) (Subtype.ext hkx1)).trans hcx⟩
          have hy1C : y₁ ∈ C i := hmem_C.mpr ⟨hy1D,
            (congrArg (fun v => e (G.connectedComponentMk v)) (Subtype.ext hky1)).trans hcy⟩
          have hxC : x.1 ∈ blockKeys S (C i) := Finset.mem_image.mpr ⟨x₁, hx1C, hkx1⟩
          have hadjC : (BlockGraph q (C i)).Adj ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ :=
            ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)),
              x₁, hx1C, y₁, hy1C, hkx1, hky1, hxy⟩
          exact ⟨hxC, hzC, hadjC.reachable.trans hreach_yz⟩
      obtain ⟨_, _, hconnC⟩ := hlift_walk pD (hmem_C.mp hbC).2
      exact hnf (admitsForkTripath_of_connected_triangle_and_protoFork htwd T₀ hT0_sub hT0_tri
        hbC hab hbc hnca hconnC)
    · exact Or.inl hct
  · -- Item (2): `Certain q D ↔ ∃ i, Certain q (C i)`.
    constructor
    · intro hcert
      by_contra hno
      push Not at hno
      have hrep_ex : ∀ i : Fin n, ∃ r, IsRepair S (C i) r ∧ ¬Satisfies q r := by
        intro i; have hi := hno i; rw [certain_iff] at hi; push Not at hi; exact hi
      let rPick : Fin n → Database α S.arity := fun i => (hrep_ex i).choose
      have hrPick_rep : ∀ i, IsRepair S (C i) (rPick i) := fun i => (hrep_ex i).choose_spec.1
      have hrPick_ns : ∀ i, ¬Satisfies q (rPick i) := fun i => (hrep_ex i).choose_spec.2
      let r : Database α S.arity := Finset.univ.biUnion rPick
      have hr : IsRepair S D r := by
        rw [isRepair_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
          exact hC_sub i ((isRepair_iff.mp (hrPick_rep i)).1 hxi)
        · intro x hx y hy hkeq
          rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
          rcases Finset.mem_biUnion.mp hy with ⟨j, -, hyj⟩
          have hxC : x ∈ C i := (isRepair_iff.mp (hrPick_rep i)).1 hxi
          have hyC : y ∈ C j := (isRepair_iff.mp (hrPick_rep j)).1 hyj
          have hij : i = j := by
            rw [← (hmem_C.mp hxC).2, ← (hmem_C.mp hyC).2]
            exact hblock_same (hC_sub i hxC) (hC_sub j hyC) hkeq
          subst hij
          exact (isRepair_iff.mp (hrPick_rep i)).2.1 x hxi y hyj hkeq
        · intro d hd
          obtain ⟨i, hiC, -⟩ := hpart d hd
          obtain ⟨u, hu_r, hdu⟩ := (isRepair_iff.mp (hrPick_rep i)).2.2 d hiC
          exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu_r⟩, hdu⟩
      rcases hcert r hr with ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_biUnion.mp ha with ⟨i, -, hai⟩
      rcases Finset.mem_biUnion.mp hb with ⟨j, -, hbj⟩
      have haC : a ∈ C i := (isRepair_iff.mp (hrPick_rep i)).1 hai
      have hbC : b ∈ C j := (isRepair_iff.mp (hrPick_rep j)).1 hbj
      have hij : i = j := by
        rw [← (hmem_C.mp haC).2, ← (hmem_C.mp hbC).2]
        exact hsol_same (hC_sub i haC) (hC_sub j hbC) (Or.inl hab)
      subst hij
      exact hrPick_ns i ⟨a, hai, b, hbj, hab⟩
    · rintro ⟨i, hci⟩ r hr
      let ri : Database α S.arity := r.filter fun a => a ∈ C i
      have hri : IsRepair S (C i) ri := by
        rw [isRepair_iff]
        refine ⟨fun x hx => (Finset.mem_filter.mp hx).2,
          fun x hx y hy hkeq => (isRepair_iff.mp hr).2.1 x (Finset.mem_filter.mp hx).1
            y (Finset.mem_filter.mp hy).1 hkeq,
          fun d hd => ?_⟩
        obtain ⟨u, hu_r, hdu⟩ := (isRepair_iff.mp hr).2.2 d (hC_sub i hd)
        have huD : u ∈ D := (isRepair_iff.mp hr).1 hu_r
        have huC : u ∈ C i := hmem_C.mpr ⟨huD,
          (hblock_same huD (hC_sub i hd) hdu.symm).trans (hmem_C.mp hd).2⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨hu_r, huC⟩, hdu⟩
      rcases hci ri hri with ⟨a, ha, b, hb, hab⟩
      exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab⟩
  · -- Item (3): `∀ k, (∃ i, CertK q k (C i)) → CertK q k D`.
    rintro k ⟨i, hck⟩
    have hlift : ∀ K, DeltaK q k (C i) K → DeltaK q k D K := by
      intro K hK
      induction hK with
      | base hks hsat =>
        exact DeltaK.base ⟨hks.1.trans (hC_sub i), hks.2.1, hks.2.2⟩ hsat
      | step κ f hks hκ hsub _ ih =>
        have hκD : κ ∈ blockKeys S D := Finset.image_subset_image (hC_sub i) hκ
        have hbe := hblk_eq i κ hκ
        exact DeltaK.step κ f ⟨hks.1.trans (hC_sub i), hks.2.1, hks.2.2⟩ hκD
          (fun u hu => hsub u (hbe.symm ▸ hu)) (fun u hu => ih u (hbe.symm ▸ hu))
    exact hlift ∅ hck
  · -- Item (4): `Matching q D → ∀ i, Matching q (C i)`.
    rintro ⟨f, hf_inj, hpick⟩ i
    have hreach_iff : ∀ (u v : {x : Fact α S.arity // x ∈ C i}),
        (SolGraph q (C i)).Reachable u v ↔
          (SolGraph q D).Reachable ⟨u.1, hC_sub i u.2⟩ ⟨v.1, hC_sub i v.2⟩ := by
      intro u v
      constructor
      · rintro ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (G := SolGraph q D)
            ⟨fun h => hadj.1 (Subtype.ext (Subtype.mk.inj h)), hadj.2⟩).trans ih
      · rintro ⟨p⟩
        have haux : ∀ {x y : {a : Fact α S.arity // a ∈ D}} (p : (SolGraph q D).Walk x y)
            (hx : x.1 ∈ C i) (hy : y.1 ∈ C i),
            (SolGraph q (C i)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          intro x y p
          induction p with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons x₁ y₁ z₁ hadj _ ih =>
            intro hx1 hz1
            have hy1 : y₁.1 ∈ C i := hmem_C.mpr ⟨y₁.2,
              (hsol_same x₁.2 y₁.2 hadj.2).symm.trans (hmem_C.mp hx1).2⟩
            have hadj' : (SolGraph q (C i)).Adj ⟨x₁.1, hx1⟩ ⟨y₁.1, hy1⟩ :=
              ⟨fun h => hadj.1 (Subtype.ext (Subtype.mk.inj h)), hadj.2⟩
            exact hadj'.reachable.trans (ih hy1 hz1)
        exact haux p u.2 v.2
    have hcc_sub_C : ∀ {u : {x : Fact α S.arity // x ∈ C i}} {v : {x : Fact α S.arity // x ∈ D}},
        (SolGraph q D).Reachable ⟨u.1, hC_sub i u.2⟩ v → v.1 ∈ C i := by
      intro u v hr
      rcases hr with ⟨p⟩
      have haux : ∀ {x y : {a : Fact α S.arity // a ∈ D}} (p : (SolGraph q D).Walk x y),
          x.1 ∈ C i → y.1 ∈ C i := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x₁ y₁ _ hadj _ ih =>
          intro hx1
          exact ih (hmem_C.mpr ⟨y₁.2, (hsol_same x₁.2 y₁.2 hadj.2).symm.trans (hmem_C.mp hx1).2⟩)
      exact haux p u.2
    have hqc_iff : ∀ a : {x : Fact α S.arity // x ∈ C i},
        IsQuasiClique q (C i) ((SolGraph q (C i)).connectedComponentMk a) ↔
          IsQuasiClique q D ((SolGraph q D).connectedComponentMk ⟨a.1, hC_sub i a.2⟩) := by
      intro a
      constructor
      · intro hqc u v hu hv hnk
        have hru := SimpleGraph.ConnectedComponent.exact hu.symm
        have hrv := SimpleGraph.ConnectedComponent.exact hv.symm
        have huC := hcc_sub_C hru
        have hvC := hcc_sub_C hrv
        exact hqc ⟨u.1, huC⟩ ⟨v.1, hvC⟩
          (SimpleGraph.ConnectedComponent.sound ((hreach_iff a ⟨u.1, huC⟩).mpr hru).symm)
          (SimpleGraph.ConnectedComponent.sound ((hreach_iff a ⟨v.1, hvC⟩).mpr hrv).symm) hnk
      · intro hqc u v hu hv hnk
        exact hqc ⟨u.1, hC_sub i u.2⟩ ⟨v.1, hC_sub i v.2⟩
          (SimpleGraph.ConnectedComponent.sound
            ((hreach_iff u a).mp (SimpleGraph.ConnectedComponent.exact hu)))
          (SimpleGraph.ConnectedComponent.sound
            ((hreach_iff v a).mp (SimpleGraph.ConnectedComponent.exact hv))) hnk
    have hclique_eq : ∀ a : {x : Fact α S.arity // x ∈ C i},
        cliqueSet q (C i) a = cliqueSet q D ⟨a.1, hC_sub i a.2⟩ := by
      intro a
      by_cases hqc : IsQuasiClique q (C i) ((SolGraph q (C i)).connectedComponentMk a)
      · have hqcD := (hqc_iff a).mp hqc
        ext x
        rw [mem_cliqueSet_iff_of_isQuasiClique hqc, mem_cliqueSet_iff_of_isQuasiClique hqcD]
        constructor
        · rintro ⟨hxC, hcc⟩
          exact ⟨hC_sub i hxC, SimpleGraph.ConnectedComponent.sound
            ((hreach_iff ⟨x, hxC⟩ a).mp (SimpleGraph.ConnectedComponent.exact hcc))⟩
        · rintro ⟨hxD, hcc⟩
          have hrD := SimpleGraph.ConnectedComponent.exact hcc.symm
          have hxC := hcc_sub_C hrD
          exact ⟨hxC, SimpleGraph.ConnectedComponent.sound ((hreach_iff a ⟨x, hxC⟩).mpr hrD).symm⟩
      · have hqcD : ¬IsQuasiClique q D
            ((SolGraph q D).connectedComponentMk ⟨a.1, hC_sub i a.2⟩) :=
          fun h => hqc ((hqc_iff a).mpr h)
        rw [cliqueSet_eq_singleton_of_not_isQuasiClique hqc,
          cliqueSet_eq_singleton_of_not_isQuasiClique hqcD]
    let incl : {κ // κ ∈ blockKeys S (C i)} → {κ // κ ∈ blockKeys S D} :=
      fun κ => ⟨κ.1, Finset.image_subset_image (hC_sub i) κ.2⟩
    refine ⟨fun κ => f (incl κ),
      fun κ₁ κ₂ heq => Subtype.ext (congrArg (fun p : {κ // κ ∈ blockKeys S D} => p.1)
        (hf_inj heq)),
      fun κ => ?_⟩
    obtain ⟨a, ha_k, ha_f, ha_ns⟩ := hpick (incl κ)
    have haC : a.1 ∈ C i := by
      have hmemB : a.1 ∈ blockByKey S D κ.1 := Finset.mem_filter.mpr ⟨a.2, ha_k⟩
      rw [← hblk_eq i κ.1 κ.2] at hmemB
      exact (Finset.mem_filter.mp hmemB).1
    exact ⟨⟨a.1, haC⟩, ha_k, ha_f.trans (hclique_eq ⟨a.1, haC⟩).symm, ha_ns⟩

/-- `Theorem 10.5` (`thm-no fork triangle path`, `main.tex:1132-1137`): if `q` is `TwoWayDet` and
does not admit a fork-tripath, then `CertainLang q = CertKLang q S.certBound ∪ (MatchingLang q)ᶜ`,
and hence `CertainLang q ∈ P (encDB S.arity)`. -/
theorem thm_no_fork_triangle_path {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (hnf : ¬AdmitsForkTripath q) :
    CertainLang q = CertKLang q S.certBound ∪ (MatchingLang q)ᶜ ∧
      CertainLang q ∈ P (encDB S.arity) := by
  have heq : CertainLang q = CertKLang q S.certBound ∪ (MatchingLang q)ᶜ := by
    ext L
    simp only [mem_certainLang_iff, Set.mem_union, Set.mem_compl_iff, mem_certKLang_iff,
      mem_matchingLang_iff]
    constructor
    · intro hcert
      by_cases hm : Matching q L.toFinset
      · left
        obtain ⟨n, C, _, _, h1, h2, h3, h4⟩ := prop_component_partition htwd hnf L.toFinset
        obtain ⟨j, hcj⟩ := h2.mp hcert
        have hmj : Matching q (C j) := h4 hm j
        have hnot_cl : ¬IsCliqueDatabase q (C j) := fun hcl =>
          ((thm_triangle_query_ptime hcl).mpr hcj) hmj
        have hnt : ¬ContainsTripath q (C j) := (h1 j).resolve_right hnot_cl
        have hckj : CertK q S.certBound (C j) := (lemma_k_minimal_or_tripath htwd hnt).mp hcj
        exact h3 S.certBound ⟨j, hckj⟩
      · exact Or.inr hm
    · rintro (hck | hnm)
      · exact hck.certain
      · exact prop_matching_under_approx hnm
  exact ⟨heq, heq ▸ certK_union_compl_matching_mem_P q S.certBound⟩

/-- `Theorem 2.1` (`main-theorem`, `main.tex:370-373`): dichotomy for consistent query answering
of every two-atom Boolean conjunctive query `q`: `certain(q)` is either in `P` or `coNP`-complete.
-/
theorem main_theorem {S : Schema} (q : Query S) :
    CertainLang q ∈ P (encDB S.arity) ∨ coNPComplete (encDB S.arity) (CertainLang q) := by
  by_cases hnr : NonRedundant q
  · by_cases h1 : (key S q.atomA ⊆ key S q.atomB) ∨
        (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomB)
    · exact Or.inl (thm_hp_X_plus h1)
    · by_cases h2 : (key S q.atomB ⊆ key S q.atomA) ∨
          (vars q.atomA ∩ vars q.atomB ⊆ key S q.atomA)
      · exact Or.inl (thm_hp_X_plus_symm h2)
      · push Not at h1 h2
        by_cases h3 : ¬(key S q.atomA ⊆ vars q.atomB) ∨ ¬(key S q.atomB ⊆ vars q.atomA)
        · exact Or.inr (thm_sjf_to_sj hnr h2.2 h1.2 h1.1 h2.1 h3)
        · push Not at h3
          have htwd : TwoWayDet q := ⟨h1.1, h2.1, h3.1, h3.2⟩
          by_cases hfork : AdmitsForkTripath q
          · exact Or.inr (theorem_conp_hardness htwd hfork)
          · exact Or.inl (thm_no_fork_triangle_path htwd hfork).2
  · exact Or.inl (certain_mem_P_of_redundant hnr)

end Papers.arxiv_2309_12059

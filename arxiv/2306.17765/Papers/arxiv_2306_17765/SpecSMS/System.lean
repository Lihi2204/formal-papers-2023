module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.SpecSMS.Resolution
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# The `specSMS` Transition System and Global State Invariant

This module formalizes the full `specSMS` transition system (Figure 1, Section 3, and Appendix A of
*Speculative SAT Modulo SAT*, `arXiv:2306.17765`), its trail-boundary splitting primitives, trail
extension helpers, and global inductive state invariant `SpecInv`.

## Main definitions

* `ValidInterface`: interface soundness (`Φ_s.vars ∩ Φ_m.vars ⊆ I`).
* `baseTrail`, `aboveBase`: frozen base-trail boundary and active suffix above a boundary length.
* `SpecMode`, `SpecSMSState`, `initSpecSMS`: search modes (`⟨P, D^0⟩`, `⟨D^i, P⟩`, `⟨F, D^{i,M}⟩`,
  `⟨D^N, F⟩`, `⟨F, F⟩`), configurations, and initial state.
* `NormalConflictStep`, `SpecSConflictStep`, `SpecStep`: the full operational semantics of
  `specSMS` with incremental strict modular DRUP proof logging.
* `ModeInv`, `SpecInv`: inductive invariant of reachable `specSMS` configurations.

## Main results

* `secCDCLTrail_aboveBase_split_of_lt`, `mainCDCLTrail_aboveBase_split_of_lt`: boundary-aware CDCL
  backjump split lemmas supporting backjumps to the exact mode boundary level.
* `SpecInv.init`: the initial configuration satisfies `SpecInv`.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section BaseBoundary

variable {V : Type*}

/-- Interface condition for modular SAT query `⟨Φs, Φm⟩`: every variable appearing in both `Φs`
and `Φm` is marked as an interface variable by `I`. -/
@[expose] def ValidInterface (Φs Φm : CNF V) (I : V → Bool) : Prop :=
  ∀ v, v ∈ Φs.vars → v ∈ Φm.vars → I v = true

/-- Frozen base suffix of `T` of length `k` (the trail snapshot at boundary `k`). -/
@[expose] def baseTrail (T : JointTrail V) (k : ℕ) : JointTrail V :=
  T.drop (T.length - k)

/-- Active prefix of `T` strictly above the frozen base suffix of length `k`. -/
@[expose] def aboveBase (T : JointTrail V) (k : ℕ) : JointTrail V :=
  T.take (T.length - k)

theorem aboveBase_append_baseTrail (T : JointTrail V) (k : ℕ) :
    aboveBase T k ++ baseTrail T k = T :=
  List.take_append_drop (T.length - k) T

theorem length_baseTrail {T : JointTrail V} {k : ℕ} (hk : k ≤ T.length) :
    (baseTrail T k).length = k := by
  simp only [baseTrail, List.length_drop]
  omega

theorem length_aboveBase {T : JointTrail V} {k : ℕ} (hk : k ≤ T.length) :
    (aboveBase T k).length = T.length - k := by
  simp only [aboveBase, List.length_take]
  omega

theorem baseTrail_self (T : JointTrail V) : baseTrail T T.length = T := by
  simp [baseTrail]

theorem aboveBase_self (T : JointTrail V) : aboveBase T T.length = [] := by
  simp [aboveBase]

theorem baseTrail_cons {e : JointEntry V} {T : JointTrail V} {k : ℕ} (hk : k ≤ T.length) :
    baseTrail (e :: T) k = baseTrail T k := by
  unfold baseTrail
  have hsub : (e :: T).length - k = (T.length - k) + 1 := by simp; omega
  rw [hsub, List.drop_succ_cons]

theorem aboveBase_cons {e : JointEntry V} {T : JointTrail V} {k : ℕ} (hk : k ≤ T.length) :
    aboveBase (e :: T) k = e :: aboveBase T k := by
  unfold aboveBase
  have hsub : (e :: T).length - k = (T.length - k) + 1 := by simp; omega
  rw [hsub, List.take_succ_cons]

theorem baseTrail_baseTrail {T : JointTrail V} {iLen mLen : ℕ}
    (him : iLen ≤ mLen) (hmT : mLen ≤ T.length) :
    baseTrail (baseTrail T mLen) iLen = baseTrail T iLen := by
  simp only [baseTrail, List.length_drop, List.drop_drop]
  congr 1
  omega

private theorem truncate_append_of_le :
    ∀ (pre suf : JointTrail V) (target : ℕ),
      level suf ≤ target →
      ∃ pre', truncate (pre ++ suf) target = pre' ++ suf ∧
        (∀ e ∈ pre', e ∈ pre) ∧ pre'.length ≤ pre.length
  | [], suf, target, hle =>
    ⟨[], by simp [truncate_of_le hle], fun _ h => h, Nat.le_refl _⟩
  | e :: rest, suf, target, hle => by
    by_cases hfull : level (e :: (rest ++ suf)) ≤ target
    · exact ⟨e :: rest, by rw [List.cons_append, truncate_of_le hfull],
        fun _ h => h, Nat.le_refl _⟩
    · simp only [List.cons_append, truncate, hfull, ↓reduceIte]
      obtain ⟨pre', htr, hsub, hlen⟩ := truncate_append_of_le rest suf target hle
      exact ⟨pre', htr, fun x hx => List.mem_cons_of_mem _ (hsub x hx),
        Nat.le_trans hlen (Nat.le_succ _)⟩

theorem baseTrail_truncate {T : JointTrail V} {k target : ℕ}
    (hk : k ≤ T.length) (hlev : level (baseTrail T k) ≤ target) :
    k ≤ (truncate T target).length ∧
      baseTrail (truncate T target) k = baseTrail T k ∧
      ∀ e ∈ aboveBase (truncate T target) k, e ∈ aboveBase T k := by
  have hsplit := aboveBase_append_baseTrail T k
  obtain ⟨pre', htr, hsub, _⟩ :=
    truncate_append_of_le (aboveBase T k) (baseTrail T k) target hlev
  rw [hsplit] at htr
  have hlenB : (baseTrail T k).length = k := length_baseTrail hk
  have hlenTr : (truncate T target).length = pre'.length + k := by
    rw [htr, List.length_append, hlenB]
  refine ⟨by omega, ?_, ?_⟩
  · unfold baseTrail
    rw [hlenTr, Nat.add_sub_cancel, htr, List.drop_left]
    rfl
  · intro e he
    have hab : aboveBase (truncate T target) k = pre' := by
      simp only [aboveBase, hlenTr, Nat.add_sub_cancel]
      rw [htr, List.take_left]
    rw [hab] at he
    exact hsub e he

private theorem secCDCLTrail_split_append :
    ∀ {pre suf : JointTrail V} {target : ℕ},
      level suf ≤ target → target < level (pre ++ suf) →
      (∀ e ∈ pre, ∀ l b, e ≠ .decideM l b) →
      ∃ N d, secCDCLTrail pre =
        N ++ ⟨d, true⟩ :: secCDCLTrail (aboveBase (truncate (pre ++ suf) target) suf.length)
  | [], suf, target, hle, hlt, _ => by
    simp only [List.nil_append] at hlt
    omega
  | e :: rest, suf, target, hle, hlt, hnoM => by
    have hnotle : ¬ level (e :: (rest ++ suf)) ≤ target := by
      simpa [List.cons_append] using Nat.not_le_of_lt hlt
    have hnoM_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideM l b :=
      fun e' he' => hnoM e' (List.mem_cons_of_mem _ he')
    cases e with
    | decideM l b => exact absurd rfl (hnoM _ List.mem_cons_self l b)
    | decideS l b =>
      have hstep : level (JointEntry.decideS l b :: (rest ++ suf)) = level (rest ++ suf) + 1 := by
        simp [level_cons]
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      by_cases hkr : target < level (rest ++ suf)
      · obtain ⟨N, d, hsp⟩ := secCDCLTrail_split_append hle hkr hnoM_rest
        exact ⟨⟨l, true⟩ :: N, d, by simp [hsp]⟩
      · have hlev_eq : level (rest ++ suf) ≤ target := Nat.le_of_not_lt hkr
        rw [truncate_of_le hlev_eq]
        have hab : aboveBase (rest ++ suf) suf.length = rest := by
          simp only [aboveBase, List.length_append, Nat.add_sub_cancel]
          exact List.take_left
        rw [hab]
        exact ⟨[], l, by simp⟩
    | propS l r b =>
      have hstep : level (JointEntry.propS l r b :: (rest ++ suf)) = level (rest ++ suf) := by
        simp [level_cons]
      have hkr : target < level (rest ++ suf) := by simp only [List.cons_append] at hlt; omega
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      obtain ⟨N, d, hsp⟩ := secCDCLTrail_split_append hle hkr hnoM_rest
      exact ⟨⟨l, false⟩ :: N, d, by simp [hsp]⟩
    | propM l r b =>
      have hstep : level (JointEntry.propM l r b :: (rest ++ suf)) = level (rest ++ suf) := by
        simp [level_cons]
      have hkr : target < level (rest ++ suf) := by simp only [List.cons_append] at hlt; omega
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      obtain ⟨N, d, hsp⟩ := secCDCLTrail_split_append hle hkr hnoM_rest
      cases b with
      | true => exact ⟨⟨l, false⟩ :: N, d, by simp [hsp]⟩
      | false => exact ⟨N, d, by simp [hsp]⟩

/-- Backjump split lemma for `secCDCLTrail (aboveBase T k)`, valid even when
`target = level (baseTrail T k)`. -/
theorem secCDCLTrail_aboveBase_split_of_lt {T : JointTrail V} {k target : ℕ}
    (hk : k ≤ T.length) (hlev : level (baseTrail T k) ≤ target) (hlt : target < level T)
    (hnoM : ∀ e ∈ aboveBase T k, ∀ l b, e ≠ .decideM l b) :
    ∃ N d, secCDCLTrail (aboveBase T k) =
      N ++ ⟨d, true⟩ :: secCDCLTrail (aboveBase (truncate T target) k) := by
  have hsplit := aboveBase_append_baseTrail T k
  have hlenB : (baseTrail T k).length = k := length_baseTrail hk
  have h := secCDCLTrail_split_append (pre := aboveBase T k) (suf := baseTrail T k)
    hlev (by rwa [hsplit]) hnoM
  rwa [hsplit, hlenB] at h

private theorem mainCDCLTrail_split_append :
    ∀ {pre suf : JointTrail V} {target : ℕ},
      level suf ≤ target → target < level (pre ++ suf) →
      (∀ e ∈ pre, ∀ l b, e ≠ .decideS l b) →
      ∃ N d, mainCDCLTrail pre =
        N ++ ⟨d, true⟩ :: mainCDCLTrail (aboveBase (truncate (pre ++ suf) target) suf.length)
  | [], suf, target, hle, hlt, _ => by
    simp only [List.nil_append] at hlt
    omega
  | e :: rest, suf, target, hle, hlt, hnoS => by
    have hnotle : ¬ level (e :: (rest ++ suf)) ≤ target := by
      simpa [List.cons_append] using Nat.not_le_of_lt hlt
    have hnoS_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideS l b :=
      fun e' he' => hnoS e' (List.mem_cons_of_mem _ he')
    cases e with
    | decideS l b => exact absurd rfl (hnoS _ List.mem_cons_self l b)
    | decideM l b =>
      have hstep : level (JointEntry.decideM l b :: (rest ++ suf)) = level (rest ++ suf) + 1 := by
        simp [level_cons]
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      by_cases hkr : target < level (rest ++ suf)
      · obtain ⟨N, d, hsp⟩ := mainCDCLTrail_split_append hle hkr hnoS_rest
        exact ⟨⟨l, true⟩ :: N, d, by simp [hsp]⟩
      · have hlev_eq : level (rest ++ suf) ≤ target := Nat.le_of_not_lt hkr
        rw [truncate_of_le hlev_eq]
        have hab : aboveBase (rest ++ suf) suf.length = rest := by
          simp only [aboveBase, List.length_append, Nat.add_sub_cancel]
          exact List.take_left
        rw [hab]
        exact ⟨[], l, by simp⟩
    | propM l r b =>
      have hstep : level (JointEntry.propM l r b :: (rest ++ suf)) = level (rest ++ suf) := by
        simp [level_cons]
      have hkr : target < level (rest ++ suf) := by simp only [List.cons_append] at hlt; omega
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      obtain ⟨N, d, hsp⟩ := mainCDCLTrail_split_append hle hkr hnoS_rest
      exact ⟨⟨l, false⟩ :: N, d, by simp [hsp]⟩
    | propS l r b =>
      have hstep : level (JointEntry.propS l r b :: (rest ++ suf)) = level (rest ++ suf) := by
        simp [level_cons]
      have hkr : target < level (rest ++ suf) := by simp only [List.cons_append] at hlt; omega
      rw [List.cons_append, truncate_cons_of_not_le hnotle]
      obtain ⟨N, d, hsp⟩ := mainCDCLTrail_split_append hle hkr hnoS_rest
      cases b with
      | true => exact ⟨⟨l, false⟩ :: N, d, by simp [hsp]⟩
      | false => exact ⟨N, d, by simp [hsp]⟩

/-- Backjump split lemma for `mainCDCLTrail (aboveBase T k)` (validation mode), valid even when
`target = level (baseTrail T k)`. -/
theorem mainCDCLTrail_aboveBase_split_of_lt {T : JointTrail V} {k target : ℕ}
    (hk : k ≤ T.length) (hlev : level (baseTrail T k) ≤ target) (hlt : target < level T)
    (hnoS : ∀ e ∈ aboveBase T k, ∀ l b, e ≠ .decideS l b) :
    ∃ N d, mainCDCLTrail (aboveBase T k) =
      N ++ ⟨d, true⟩ :: mainCDCLTrail (aboveBase (truncate T target) k) := by
  have hsplit := aboveBase_append_baseTrail T k
  have hlenB : (baseTrail T k).length = k := length_baseTrail hk
  have h := mainCDCLTrail_split_append (pre := aboveBase T k) (suf := baseTrail T k)
    hlev (by rwa [hsplit]) hnoS
  rwa [hsplit, hlenB] at h

theorem litLevelM_gt_of_mem_decideM_append [DecidableEq V] :
    ∀ {pre suf : JointTrail V} {l : Literal V} {b : Bool},
      (varsM (pre ++ suf)).Nodup →
      JointEntry.decideM l b ∈ pre →
      level suf < litLevelM (pre ++ suf) l
  | [], _, _, _, _, h => by simp at h
  | e :: rest, suf, l, b, hnd, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · rw [List.cons_append, litLevelM_cons]
      simp only [JointEntry.litM_decideM, ↓reduceIte, level_cons, JointEntry.isDecision_decideM,
        level_append]
      omega
    · have hnd_rest : (varsM (rest ++ suf)).Nodup := by
        rw [List.cons_append, varsM_cons] at hnd
        cases hopt : e.litM with
        | none => rw [hopt] at hnd; exact hnd
        | some u => rw [hopt] at hnd; exact (List.nodup_cons.1 hnd).2
      have hne : e.litM ≠ some l := by
        intro hEq
        rw [List.cons_append, varsM_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsM_of_mem_litsM
          (List.mem_filterMap.2 ⟨.decideM l b, List.mem_append_left _ htail, rfl⟩))
      rw [List.cons_append, litLevelM_cons]
      simp only [hne, ↓reduceIte]
      exact litLevelM_gt_of_mem_decideM_append hnd_rest htail

theorem litLevelS_gt_of_mem_decideS_append [DecidableEq V] :
    ∀ {pre suf : JointTrail V} {l : Literal V} {b : Bool},
      (varsS (pre ++ suf)).Nodup →
      JointEntry.decideS l b ∈ pre →
      level suf < litLevelS (pre ++ suf) l
  | [], _, _, _, _, h => by simp at h
  | e :: rest, suf, l, b, hnd, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · rw [List.cons_append, litLevelS_cons]
      simp only [JointEntry.litS_decideS, ↓reduceIte, level_cons, JointEntry.isDecision_decideS,
        level_append]
      omega
    · have hnd_rest : (varsS (rest ++ suf)).Nodup := by
        rw [List.cons_append, varsS_cons] at hnd
        cases hopt : e.litS with
        | none => rw [hopt] at hnd; exact hnd
        | some u => rw [hopt] at hnd; exact (List.nodup_cons.1 hnd).2
      have hne : e.litS ≠ some l := by
        intro hEq
        rw [List.cons_append, varsS_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsS_of_mem_litsS
          (List.mem_filterMap.2 ⟨.decideS l b, List.mem_append_left _ htail, rfl⟩))
      rw [List.cons_append, litLevelS_cons]
      simp only [hne, ↓reduceIte]
      exact litLevelS_gt_of_mem_decideS_append hnd_rest htail

theorem mem_aboveLevel_of_mem_decideM_append {pre suf : JointTrail V}
    {l : Literal V} {b : Bool} (hmem : JointEntry.decideM l b ∈ pre) :
    JointEntry.decideM l b ∈ aboveLevel (pre ++ suf) (level suf) := by
  induction pre with
  | nil => simp at hmem
  | cons e rest ih =>
    have hpos : level suf < level (e :: (rest ++ suf)) := by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp [level_cons, level_append]; omega
      · have h1 : 0 < level rest := by
          clear ih
          induction rest with
          | nil => simp at htail
          | cons e' r' ihr =>
            simp only [List.mem_cons] at htail
            rcases htail with rfl | ht'
            · simp [level_cons]
            · have := ihr ht'
              have hc := level_cons e' r'
              cases hd : e'.isDecision <;> simp [hd] at hc <;> omega
        have hc := level_cons e (rest ++ suf)
        rw [level_append] at hc
        cases hd : e.isDecision <;> simp [hd] at hc <;> omega
    have hnotle : ¬ level (e :: (rest ++ suf)) ≤ level suf := by omega
    rw [List.cons_append, aboveLevel_cons_of_not_le hnotle, List.mem_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact Or.inl rfl
    · exact Or.inr (ih htail)

theorem mem_aboveLevel_of_mem_decideS_append {pre suf : JointTrail V}
    {l : Literal V} {b : Bool} (hmem : JointEntry.decideS l b ∈ pre) :
    JointEntry.decideS l b ∈ aboveLevel (pre ++ suf) (level suf) := by
  induction pre with
  | nil => simp at hmem
  | cons e rest ih =>
    have hpos : level suf < level (e :: (rest ++ suf)) := by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp [level_cons, level_append]; omega
      · have h1 : 0 < level rest := by
          clear ih
          induction rest with
          | nil => simp at htail
          | cons e' r' ihr =>
            simp only [List.mem_cons] at htail
            rcases htail with rfl | ht'
            · simp [level_cons]
            · have := ihr ht'
              have hc := level_cons e' r'
              cases hd : e'.isDecision <;> simp [hd] at hc <;> omega
        have hc := level_cons e (rest ++ suf)
        rw [level_append] at hc
        cases hd : e.isDecision <;> simp [hd] at hc <;> omega
    have hnotle : ¬ level (e :: (rest ++ suf)) ≤ level suf := by omega
    rw [List.cons_append, aboveLevel_cons_of_not_le hnotle, List.mem_cons]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact Or.inl rfl
    · exact Or.inr (ih htail)

theorem mem_litsM_truncate_of_mem_baseTrail {T : JointTrail V} {k : ℕ} {l : Literal V}
    (hk : k ≤ T.length) (hl : l ∈ litsM (baseTrail T k)) :
    l ∈ litsM (truncate T (level (baseTrail T k))) := by
  have ⟨h1, hbase, _⟩ := baseTrail_truncate hk (Nat.le_refl _)
  rw [← aboveBase_append_baseTrail (truncate T (level (baseTrail T k))) k, hbase,
    litsM_append, List.mem_append]
  exact Or.inr hl

theorem mem_litsS_truncate_of_mem_baseTrail {T : JointTrail V} {k : ℕ} {l : Literal V}
    (hk : k ≤ T.length) (hl : l ∈ litsS (baseTrail T k)) :
    l ∈ litsS (truncate T (level (baseTrail T k))) := by
  have ⟨h1, hbase, _⟩ := baseTrail_truncate hk (Nat.le_refl _)
  rw [← aboveBase_append_baseTrail (truncate T (level (baseTrail T k))) k, hbase,
    litsS_append, List.mem_append]
  exact Or.inr hl

end BaseBoundary

section TrailExtensionHelpers

variable {V : Type*}

theorem TrailWF.notMem_varsS_of_notMem_varsM_of_shared {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T)
    {v : V} (hIv : I v = true) (hnotM : v ∉ varsM T) : v ∉ varsS T := by
  intro hvS
  obtain ⟨u, huS, hufst⟩ := List.mem_map.1 hvS
  have hIu : I u.1 = true := hufst ▸ hIv
  have huM := (hwf.mem_litsM_iff_mem_litsS_of_shared hIu).2 huS
  exact hnotM (hufst ▸ mem_varsM_of_mem_litsM huM)

theorem TrailWF.notMem_varsM_of_notMem_varsS_of_shared {I : V → Bool} {V_all : List V}
    {dbS dbM : CNF V} {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T)
    {v : V} (hIv : I v = true) (hnotS : v ∉ varsS T) : v ∉ varsM T := by
  intro hvM
  obtain ⟨u, huM, hufst⟩ := List.mem_map.1 hvM
  have hIu : I u.1 = true := hufst ▸ hIv
  have huS := (hwf.mem_litsM_iff_mem_litsS_of_shared hIu).1 huM
  exact hnotS (hufst ▸ mem_varsS_of_mem_litsS huS)

private theorem mem_cons_sub {V_all L : List V} {v x : V}
    (hv : v ∈ V_all) (hL : ∀ u ∈ L, u ∈ V_all) (hx : x ∈ v :: L) : x ∈ V_all := by
  rcases List.mem_cons.1 hx with rfl | hx'
  · exact hv
  · exact hL x hx'

private theorem disjoint_local_cons {I : V → Bool} {L₁ L₂ : List V} {v x : V}
    (hdisj : ∀ u, I u = false → u ∈ L₁ → u ∉ L₂)
    (hloc : I v = false → v ∉ L₂)
    (hIx : I x = false) (hx1 : x ∈ v :: L₁)
    (hx2 : x ∈ (if I v then v :: L₂ else L₂)) : False := by
  cases hI : I v with
  | false =>
    simp only [hI, Bool.false_eq_true, ↓reduceIte] at hx2
    rcases List.mem_cons.1 hx1 with rfl | hx1'
    · exact hloc hIx hx2
    · exact hdisj x hIx hx1' hx2
  | true =>
    simp only [hI, ↓reduceIte, List.mem_cons] at hx2
    rcases List.mem_cons.1 hx1 with rfl | hx1'
    · simp [hI] at hIx
    · rcases hx2 with rfl | hx2'
      · simp [hI] at hIx
      · exact hdisj x hIx hx1' hx2'

theorem TrailWF.cons_decideM {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T) {l : Literal V}
    (hlV : l.1 ∈ V_all) (hnotM : l.1 ∉ varsM T) (hloc : I l.1 = false → l.1 ∉ varsS T) :
    TrailWF I V_all dbS dbM (.decideM l (I l.1) :: T) where
  nodupM := by rw [varsM_cons_decideM, List.nodup_cons]; exact ⟨hnotM, hwf.nodupM⟩
  nodupS := by
    cases hI : I l.1 with
    | false => simpa using hwf.nodupS
    | true =>
      rw [varsS_cons_decideM_true, List.nodup_cons]
      exact ⟨hwf.notMem_varsS_of_notMem_varsM_of_shared hI hnotM, hwf.nodupS⟩
  varsM_sub x hx := mem_cons_sub hlV hwf.varsM_sub (by simpa only [varsM_cons_decideM] using hx)
  varsS_sub x hx := by
    cases hI : I l.1 with
    | false => exact hwf.varsS_sub x (by simpa only [hI, varsS_cons_decideM_false] using hx)
    | true =>
      exact mem_cons_sub hlV hwf.varsS_sub (by simpa only [hI, varsS_cons_decideM_true] using hx)
  shared_ok e he := by
    rcases List.mem_cons.1 he with rfl | he'
    · rfl
    · exact hwf.shared_ok e he'
  disjoint_local x hIx hxM hxS := by
    refine disjoint_local_cons hwf.disjoint_local hloc hIx
      (by simpa only [varsM_cons_decideM] using hxM) ?_
    cases hI : I l.1 with
    | false => simpa only [hI, Bool.false_eq_true, ↓reduceIte, varsS_cons_decideM_false] using hxS
    | true => simpa only [hI, ↓reduceIte, varsS_cons_decideM_true] using hxS
  reasons pre e suf hT := by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hT
      rcases hT with ⟨rfl, _⟩
      exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact hwf.reasons pre' e suf hT.2

theorem TrailWF.cons_decideS {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T) {l : Literal V}
    (hlV : l.1 ∈ V_all) (hnotS : l.1 ∉ varsS T) (hloc : I l.1 = false → l.1 ∉ varsM T) :
    TrailWF I V_all dbS dbM (.decideS l (I l.1) :: T) where
  nodupM := by
    cases hI : I l.1 with
    | false => simpa using hwf.nodupM
    | true =>
      rw [varsM_cons_decideS_true, List.nodup_cons]
      exact ⟨hwf.notMem_varsM_of_notMem_varsS_of_shared hI hnotS, hwf.nodupM⟩
  nodupS := by rw [varsS_cons_decideS, List.nodup_cons]; exact ⟨hnotS, hwf.nodupS⟩
  varsM_sub x hx := by
    cases hI : I l.1 with
    | false => exact hwf.varsM_sub x (by simpa only [hI, varsM_cons_decideS_false] using hx)
    | true =>
      exact mem_cons_sub hlV hwf.varsM_sub (by simpa only [hI, varsM_cons_decideS_true] using hx)
  varsS_sub x hx := mem_cons_sub hlV hwf.varsS_sub (by simpa only [varsS_cons_decideS] using hx)
  shared_ok e he := by
    rcases List.mem_cons.1 he with rfl | he'
    · rfl
    · exact hwf.shared_ok e he'
  disjoint_local x hIx hxM hxS := by
    refine disjoint_local_cons (fun u hu hS hM => hwf.disjoint_local u hu hM hS) hloc hIx
      (by simpa only [varsS_cons_decideS] using hxS) ?_
    cases hI : I l.1 with
    | false => simpa only [hI, Bool.false_eq_true, ↓reduceIte, varsM_cons_decideS_false] using hxM
    | true => simpa only [hI, ↓reduceIte, varsM_cons_decideS_true] using hxM
  reasons pre e suf hT := by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hT
      rcases hT with ⟨rfl, _⟩
      exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact hwf.reasons pre' e suf hT.2

theorem TrailWF.cons_propM {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T) {l : Literal V} {r : Clause V}
    (hr : r ∈ dbM) (hlr : l ∈ r) (hfalse : ∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsM T)
    (hlV : l.1 ∈ V_all) (hnotM : l.1 ∉ varsM T) (hloc : I l.1 = false → l.1 ∉ varsS T) :
    TrailWF I V_all dbS dbM (.propM l r (I l.1) :: T) where
  nodupM := by rw [varsM_cons_propM, List.nodup_cons]; exact ⟨hnotM, hwf.nodupM⟩
  nodupS := by
    cases hI : I l.1 with
    | false => simpa using hwf.nodupS
    | true =>
      rw [varsS_cons_propM_true, List.nodup_cons]
      exact ⟨hwf.notMem_varsS_of_notMem_varsM_of_shared hI hnotM, hwf.nodupS⟩
  varsM_sub x hx := mem_cons_sub hlV hwf.varsM_sub (by simpa only [varsM_cons_propM] using hx)
  varsS_sub x hx := by
    cases hI : I l.1 with
    | false => exact hwf.varsS_sub x (by simpa only [hI, varsS_cons_propM_false] using hx)
    | true =>
      exact mem_cons_sub hlV hwf.varsS_sub (by simpa only [hI, varsS_cons_propM_true] using hx)
  shared_ok e he := by
    rcases List.mem_cons.1 he with rfl | he'
    · rfl
    · exact hwf.shared_ok e he'
  disjoint_local x hIx hxM hxS := by
    refine disjoint_local_cons hwf.disjoint_local hloc hIx
      (by simpa only [varsM_cons_propM] using hxM) ?_
    cases hI : I l.1 with
    | false => simpa only [hI, Bool.false_eq_true, ↓reduceIte, varsS_cons_propM_false] using hxS
    | true => simpa only [hI, ↓reduceIte, varsS_cons_propM_true] using hxS
  reasons pre e suf hT := by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hT
      rcases hT with ⟨rfl, rfl⟩
      refine ⟨fun l' r' b' h => ?_, fun _ _ _ h => (by cases h)⟩
      cases h
      exact ⟨hr, hlr, hfalse⟩
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact hwf.reasons pre' e suf hT.2

theorem TrailWF.cons_propS {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} (hwf : TrailWF I V_all dbS dbM T) {l : Literal V} {r : Clause V}
    (hr : r ∈ dbS) (hlr : l ∈ r) (hfalse : ∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsS T)
    (hlV : l.1 ∈ V_all) (hnotS : l.1 ∉ varsS T) (hloc : I l.1 = false → l.1 ∉ varsM T) :
    TrailWF I V_all dbS dbM (.propS l r (I l.1) :: T) where
  nodupM := by
    cases hI : I l.1 with
    | false => simpa using hwf.nodupM
    | true =>
      rw [varsM_cons_propS_true, List.nodup_cons]
      exact ⟨hwf.notMem_varsM_of_notMem_varsS_of_shared hI hnotS, hwf.nodupM⟩
  nodupS := by rw [varsS_cons_propS, List.nodup_cons]; exact ⟨hnotS, hwf.nodupS⟩
  varsM_sub x hx := by
    cases hI : I l.1 with
    | false => exact hwf.varsM_sub x (by simpa only [hI, varsM_cons_propS_false] using hx)
    | true =>
      exact mem_cons_sub hlV hwf.varsM_sub (by simpa only [hI, varsM_cons_propS_true] using hx)
  varsS_sub x hx := mem_cons_sub hlV hwf.varsS_sub (by simpa only [varsS_cons_propS] using hx)
  shared_ok e he := by
    rcases List.mem_cons.1 he with rfl | he'
    · rfl
    · exact hwf.shared_ok e he'
  disjoint_local x hIx hxM hxS := by
    refine disjoint_local_cons (fun u hu hS hM => hwf.disjoint_local u hu hM hS) hloc hIx
      (by simpa only [varsS_cons_propS] using hxS) ?_
    cases hI : I l.1 with
    | false => simpa only [hI, Bool.false_eq_true, ↓reduceIte, varsM_cons_propS_false] using hxM
    | true => simpa only [hI, ↓reduceIte, varsM_cons_propS_true] using hxM
  reasons pre e suf hT := by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hT
      rcases hT with ⟨rfl, rfl⟩
      refine ⟨fun _ _ _ h => (by cases h), fun l' r' b' h => ?_⟩
      cases h
      exact ⟨hr, hlr, hfalse⟩
    | cons a pre' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact hwf.reasons pre' e suf hT.2

variable [DecidableEq V]

theorem resolveClause_vars_pred {P : V → Prop} {C r : Clause V} {l : Literal V}
    (hC : ∀ x ∈ C, P x.1) (hr : ∀ x ∈ r, P x.1) :
    ∀ x ∈ resolveClause C r l, P x.1 := by
  intro x hx
  rw [mem_resolveClause_iff] at hx
  rcases hx with ⟨hxC, _⟩ | ⟨hxr, _⟩
  · exact hC x hxC
  · exact hr x hxr

theorem analyzeFinalS_vars_pred {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {P : V → Prop} :
    ∀ {T suf : JointTrail V} {C : Clause V},
      TrailWF I V_all dbS dbM (T ++ suf) →
      (∀ c ∈ dbS, ∀ x ∈ c, P x.1) →
      (∀ x ∈ C, P x.1) →
      ∀ x ∈ analyzeFinalS T C, P x.1
  | [], _, _, _, _, hC => hC
  | e :: rest, suf, C, hwf, hdb, hC => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    cases e with
    | propS l r b =>
      rw [analyzeFinalS_cons_propS]
      split
      · obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r b) (rest ++ suf) rfl
        obtain ⟨hrdb, _, _⟩ := h2 l r b rfl
        exact analyzeFinalS_vars_pred hwf' hdb (resolveClause_vars_pred hC (hdb r hrdb))
      · exact analyzeFinalS_vars_pred hwf' hdb hC
    | decideM _ _ => rw [analyzeFinalS_cons_decideM]; exact analyzeFinalS_vars_pred hwf' hdb hC
    | decideS _ _ => rw [analyzeFinalS_cons_decideS]; exact analyzeFinalS_vars_pred hwf' hdb hC
    | propM _ _ _ => rw [analyzeFinalS_cons_propM]; exact analyzeFinalS_vars_pred hwf' hdb hC

theorem analyzeFinalM_vars_pred {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {P : V → Prop} :
    ∀ {T suf : JointTrail V} {C : Clause V},
      TrailWF I V_all dbS dbM (T ++ suf) →
      (∀ c ∈ dbM, ∀ x ∈ c, P x.1) →
      (∀ x ∈ C, P x.1) →
      ∀ x ∈ analyzeFinalM T C, P x.1
  | [], _, _, _, _, hC => hC
  | e :: rest, suf, C, hwf, hdb, hC => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    cases e with
    | propM l r b =>
      rw [analyzeFinalM_cons_propM]
      split
      · obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r b) (rest ++ suf) rfl
        obtain ⟨hrdb, _, _⟩ := h1 l r b rfl
        exact analyzeFinalM_vars_pred hwf' hdb (resolveClause_vars_pred hC (hdb r hrdb))
      · exact analyzeFinalM_vars_pred hwf' hdb hC
    | decideM _ _ => rw [analyzeFinalM_cons_decideM]; exact analyzeFinalM_vars_pred hwf' hdb hC
    | decideS _ _ => rw [analyzeFinalM_cons_decideS]; exact analyzeFinalM_vars_pred hwf' hdb hC
    | propS _ _ _ => rw [analyzeFinalM_cons_propS]; exact analyzeFinalM_vars_pred hwf' hdb hC

theorem resolveInterModM_db_vars {Φs Φm : CNF V} {I : V → Bool} :
    ∀ {T : JointTrail V} {C : Clause V} {dbS dbM : CNF V} {π : List (ModDRUPStep V)},
      TrailWF I (Φs ++ Φm).vars dbS dbM T →
      (∀ e ∈ T, ∀ l b, e ≠ .decideS l b) →
      (∀ c ∈ dbS, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars)) →
      (∀ c ∈ dbM, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars)) →
      let res := resolveInterModM T C dbS dbM π
      (∀ c ∈ res.2.1, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars)) ∧
      (∀ c ∈ res.2.2.1, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars))
  | [], _, _, _, _, _, _, hS, hM => ⟨hS, hM⟩
  | e :: rest, C, dbS, dbM, π, hwf, hnoS, hS, hM => by
    have hwf_rest : TrailWF I (Φs ++ Φm).vars dbS dbM rest := by
      have : e :: rest = [e] ++ rest := rfl
      rw [this] at hwf; exact hwf.of_append_right
    have hnoS_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideS l b :=
      fun e' he' => hnoS e' (List.mem_cons_of_mem _ he')
    cases e with
    | decideS l b => exact absurd rfl (hnoS _ List.mem_cons_self l b)
    | decideM _ _ =>
      rw [resolveInterModM_cons_decideM]
      exact resolveInterModM_db_vars hwf_rest hnoS_rest hS hM
    | propM l r _ =>
      rw [resolveInterModM_cons_propM]
      split <;> exact resolveInterModM_db_vars hwf_rest hnoS_rest hS hM
    | propS l r b =>
      cases b with
      | false =>
        rw [resolveInterModM_cons_propS_false]
        exact resolveInterModM_db_vars hwf_rest hnoS_rest hS hM
      | true =>
        rw [resolveInterModM_cons_propS_true]
        by_cases hlC : l.negate ∈ C
        · simp only [hlC, ↓reduceIte]
          obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r true) rest rfl
          obtain ⟨hrdb, hlr, hfalse⟩ := h2 l r true rfl
          let R := analyzeFinalS rest r
          have hshl : I l.1 = true := (hwf.shared_ok _ List.mem_cons_self).symm
          have hndS : l.1 ∉ varsS rest := by
            have hnd := hwf.nodupS
            rw [varsS_cons_propS, List.nodup_cons] at hnd
            exact hnd.1
          have hwf_nil : TrailWF I (Φs ++ Φm).vars dbS dbM (rest ++ []) := by simpa using hwf_rest
          have hR_V : ∀ x ∈ R, x.1 ∈ (Φs ++ Φm).vars :=
            analyzeFinalS_vars_pred hwf_nil (fun c hc x hx => (hS c hc x hx).1)
              (fun x hx => (hS r hrdb x hx).1)
          have hr_spec : ∀ x ∈ r, x ∈ [l] ∨ x.negate ∈ litsS (rest ++ []) := by
            intro x hx
            by_cases hxl : x = l
            · exact Or.inl (by simp [hxl])
            · exact Or.inr (by simpa using hfalse x hx hxl)
          obtain ⟨hR_mem, _⟩ := analyzeFinalS_prefix_spec hwf_nil hr_spec
            (fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hndS)
          have hRI : ∀ x ∈ R, I x.1 = true := by
            intro x hx
            rcases hR_mem x hx with hk | hnil | hnp
            · simp only [List.mem_singleton] at hk; exact hk ▸ hshl
            · simp at hnil
            · rcases hnp with ⟨b', hb'⟩ | hm | ⟨r', hr'⟩
              · exact absurd rfl (hnoS_rest _ hb' _ b')
              · simpa [Std.Sat.Literal.negate] using (hwf_rest.shared_ok _ hm).symm
              · simpa [Std.Sat.Literal.negate] using (hwf_rest.shared_ok _ hr').symm
          have hS' : ∀ c ∈ R :: dbS, ∀ x ∈ c,
              x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars) := by
            intro c hc x hx
            cases hc with
            | head => exact ⟨hR_V x hx, fun h => by rw [hRI x hx] at h; cases h⟩
            | tail _ hct => exact hS c hct x hx
          have hM' : ∀ c ∈ R :: dbM, ∀ x ∈ c,
              x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars) := by
            intro c hc x hx
            cases hc with
            | head => exact ⟨hR_V x hx, fun h => by rw [hRI x hx] at h; cases h⟩
            | tail _ hct => exact hM c hct x hx
          have hwf' : TrailWF I (Φs ++ Φm).vars (R :: dbS) (R :: dbM) rest :=
            hwf_rest.mono_db (fun _ h => List.mem_cons_of_mem _ h)
              (fun _ h => List.mem_cons_of_mem _ h)
          exact resolveInterModM_db_vars hwf' hnoS_rest hS' hM'
        · simp only [hlC, ↓reduceIte]
          exact resolveInterModM_db_vars hwf_rest hnoS_rest hS hM

theorem resolveSpecS_db_vars {Φs Φm : CNF V} {I : V → Bool} :
    ∀ {T_above T_i : JointTrail V} {C : Clause V} {dbS dbM : CNF V} {π : List (ModDRUPStep V)},
      TrailWF I (Φs ++ Φm).vars dbS dbM (T_above ++ T_i) →
      (∀ c ∈ dbS, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars)) →
      (∀ c ∈ dbM, ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φm.vars)) →
      match resolveSpecS I T_above T_i C dbS π with
      | .refine _ dbS' _ =>
        ∀ c ∈ dbS', ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars)
      | .resolved _ dbS' _ =>
        ∀ c ∈ dbS', ∀ x ∈ c, x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars)
  | [], _, _, _, _, _, _, hS, _ => hS
  | e :: rest, T_i, C, dbS, dbM, π, hwf, hS, hM => by
    have hwf_rest : TrailWF I (Φs ++ Φm).vars dbS dbM (rest ++ T_i) := by
      have : e :: (rest ++ T_i) = [e] ++ (rest ++ T_i) := rfl
      rw [List.cons_append, this] at hwf; exact hwf.of_append_right
    cases e with
    | decideM _ _ => rw [resolveSpecS_cons_decideM]; exact resolveSpecS_db_vars hwf_rest hS hM
    | decideS _ _ => rw [resolveSpecS_cons_decideS]; exact resolveSpecS_db_vars hwf_rest hS hM
    | propS l r _ =>
      rw [resolveSpecS_cons_propS]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]; exact resolveSpecS_db_vars hwf_rest hS hM
      · simp only [hlC, ↓reduceIte]; exact resolveSpecS_db_vars hwf_rest hS hM
    | propM l r b =>
      cases b with
      | false => rw [resolveSpecS_cons_propM_false]; exact resolveSpecS_db_vars hwf_rest hS hM
      | true =>
        rw [resolveSpecS_cons_propM_true]
        by_cases hlC : l.negate ∈ C
        · simp only [hlC, ↓reduceIte]
          cases hreason : reasonFromM I (rest ++ T_i) r with
          | none => exact hS
          | some R =>
            obtain ⟨rfl, hRI⟩ := (reasonFromM_eq_some_iff I (rest ++ T_i) r R).1 hreason
            obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r true) (rest ++ T_i) rfl
            obtain ⟨hrdb, _, _⟩ := h1 l r true rfl
            have hwf_nil : TrailWF I (Φs ++ Φm).vars dbS dbM ((rest ++ T_i) ++ []) := by
              simpa using hwf_rest
            have hR_V : ∀ x ∈ analyzeFinalM (rest ++ T_i) r, x.1 ∈ (Φs ++ Φm).vars :=
              analyzeFinalM_vars_pred hwf_nil (fun c hc x hx => (hM c hc x hx).1)
                (fun x hx => (hM r hrdb x hx).1)
            have hS' : ∀ c ∈ analyzeFinalM (rest ++ T_i) r :: dbS, ∀ x ∈ c,
                x.1 ∈ (Φs ++ Φm).vars ∧ (I x.1 = false → x.1 ∈ Φs.vars) := by
              intro c hc x hx
              cases hc with
              | head => exact ⟨hR_V x hx, fun h => by rw [hRI x hx] at h; cases h⟩
              | tail _ hct => exact hS c hct x hx
            have hwf' : TrailWF I (Φs ++ Φm).vars
                (analyzeFinalM (rest ++ T_i) r :: dbS) dbM (rest ++ T_i) :=
              hwf_rest.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
            exact resolveSpecS_db_vars hwf' hS' hM
        · simp only [hlC, ↓reduceIte]
          exact resolveSpecS_db_vars hwf_rest hS hM

end TrailExtensionHelpers

section SpecSMSSystem

variable {V : Type*} [DecidableEq V]

/-- Search mode of `specSMS` (Figure 1, `main.tex:380-427`, and Appendix A).
Boundary snapshots (`baseLen`, `specBaseLen`, `valBaseLen`, `mainBaseLen`) record the frozen trail
lengths at which mode transitions occurred, so backjumps to the boundary level preserve the exact
pre-mode trail snapshot. -/
inductive SpecMode where
  /-- Normal mode `⟨P, D^0⟩`: `S_m` decides and propagates, `S_s` propagates only. -/
  | normal
  /-- Speculation mode `⟨D^i, P⟩`: `S_s` decides above the frozen base trail of length `baseLen`,
  while `S_m` propagates only. -/
  | speculate (baseLen : ℕ)
  /-- Validation mode `⟨F, D^{i,M}⟩`: `S_s` completed `Φ_s` at trail length `valBaseLen` (having
  entered speculation at `specBaseLen`), and `S_m` validates above `valBaseLen`. -/
  | validate (specBaseLen valBaseLen : ℕ)
  /-- Finish-secondary mode `⟨D^N, F⟩`: `S_m` completed `Φ_m` at trail length `mainBaseLen`, and
  `S_s` extends the assignment to `Φ_s`. -/
  | finishS (mainBaseLen : ℕ)
  /-- Satisfiable terminal configuration `⟨F, F⟩`. -/
  | sat
  deriving DecidableEq, Repr

/-- Configuration of `specSMS`. -/
inductive SpecSMSState (V : Type*) where
  /-- Active (or `⟨F, F⟩` sat-terminal) configuration with search mode, clause databases
  `(dbS, dbM)`, synchronized joint trail `trail`, and modular DRUP proof log `log`. -/
  | running (mode : SpecMode) (dbS dbM : CNF V) (trail : JointTrail V)
      (log : List (ModDRUPStep V))
  /-- Unsatisfiable terminal configuration `unsat` carrying the produced modular DRUP proof log. -/
  | unsat (log : List (ModDRUPStep V))

/-- Initial `specSMS` configuration (`Initialize`, Table 1 `main.tex:1011`). -/
@[expose] def initSpecSMS (Φs Φm : CNF V) : SpecSMSState V :=
  .running .normal Φs Φm [] (initDRUPLog Φs Φm)

/-- A configuration is terminal iff it is `⟨F, F⟩` (`.running .sat ...`) or `.unsat ...`. -/
@[expose] def SpecSMSState.isTerminal : SpecSMSState V → Prop
  | .running .sat _ _ _ _ => True
  | .unsat _ => True
  | _ => False

/-- Inter-modular conflict resolution in `S_m` on a trail `T_base` containing no `decideS` entries
(`Backjump_m` / `Fail_m` in Table 2, `BackjumpVE_m` in Table 8, and level-`≤ i` exits). -/
inductive NormalConflictStep (Φs Φm : CNF V) (I : V → Bool)
    (dbS dbM : CNF V) (T_base : JointTrail V) (log : List (ModDRUPStep V)) (C : Clause V) :
    SpecSMSState V → Prop where
  /-- Empty conflict clause derived at level 0 (`Fail_m`): log `(rup, m, ⊥)` and return `unsat`. -/
  | unsat {C_m : Clause V} {dbS' dbM' : CNF V} {π' : List (ModDRUPStep V)} :
      resolveInterModM T_base C dbS dbM log = (C_m, dbS', dbM', π') →
      maxLevelM T_base C_m = 0 →
      NormalConflictStep Φs Φm I dbS dbM T_base log C (.unsat (π' ++ [.rup .m []]))
  /-- Non-empty all-`decideM` conflict clause (`Backjump_m` / `BackjumpVE_m`): log `(rup, m, C_m)`,
  backjump to asserting level `target < level T_base`, and propagate `x₀` in `.normal`. -/
  | backjump {C_m : Clause V} {dbS' dbM' : CNF V} {π' : List (ModDRUPStep V)}
      {x₀ : Literal V} {target : ℕ} :
      resolveInterModM T_base C dbS dbM log = (C_m, dbS', dbM', π') →
      0 < maxLevelM T_base C_m →
      x₀ ∈ C_m →
      target < level T_base →
      x₀.1 ∉ varsM (truncate T_base target) →
      (∀ l' ∈ C_m, l' ≠ x₀ → l'.negate ∈ litsM (truncate T_base target)) →
      NormalConflictStep Φs Φm I dbS dbM T_base log C
        (.running .normal dbS' (C_m :: dbM')
          (.propM x₀ C_m (I x₀.1) :: truncate T_base target) (π' ++ [.rup .m C_m]))

/-- Inter-modular conflict resolution in `S_s` during speculation (`⟨D^i, P⟩`), invoking Algorithm 1
(`resolveSpecS`): either triggers `REFINE` (`Explain⊥_s`), backjumps inside speculation
(`Backjump_s`), or exits speculation via `analyzeFinalS` + copy to `S_m` + `NormalConflictStep`. -/
inductive SpecSConflictStep (Φs Φm : CNF V) (I : V → Bool) (iLen : ℕ)
    (dbS dbM : CNF V) (T : JointTrail V) (log : List (ModDRUPStep V)) (C : Clause V) :
    SpecSMSState V → Prop where
  /-- Algorithm 1 (`Reason`) failed on shared literal `lit`: exit speculation (`REFINE` /
  `Explain⊥_s`), restore `T_i`, and force `S_m` to decide `¬lit`. -/
  | refine {lit : Literal V} {dbS' : CNF V} {π' : List (ModDRUPStep V)} :
      resolveSpecS I (aboveBase T iLen) (baseTrail T iLen) C dbS log = .refine lit dbS' π' →
      SpecSConflictStep Φs Φm I iLen dbS dbM T log C
        (.running .normal dbS' dbM (.decideM lit.negate true :: baseTrail T iLen) π')
  /-- Conflict resolved above speculation boundary (`Backjump_s`): learn `C''` in `S_s` and
  backjump to asserting level `level T_i ≤ target < level T` inside `.speculate iLen`. -/
  | backjumpS {C'' : Clause V} {dbS' : CNF V} {π' : List (ModDRUPStep V)}
      {x₀ : Literal V} {target : ℕ} :
      resolveSpecS I (aboveBase T iLen) (baseTrail T iLen) C dbS log = .resolved C'' dbS' π' →
      level (baseTrail T iLen) < maxLevelS T C'' →
      x₀ ∈ C'' →
      level (baseTrail T iLen) ≤ target →
      target < level T →
      x₀.1 ∉ varsS (truncate T target) →
      (∀ l' ∈ C'', l' ≠ x₀ → l'.negate ∈ litsS (truncate T target)) →
      SpecSConflictStep Φs Φm I iLen dbS dbM T log C
        (.running (.speculate iLen) (C'' :: dbS') dbM
          (.propS x₀ C'' (I x₀.1) :: truncate T target) (π' ++ [.rup .s C'']))
  /-- Conflict resolved to level `≤ i` (Case 2, `main.tex:532-539`): extract interface clause
  `C_if = analyzeFinalS T_i C''`, copy to `S_m`, and resolve via `NormalConflictStep`. -/
  | exitNormal {C'' : Clause V} {dbS' : CNF V} {π' : List (ModDRUPStep V)}
      {st' : SpecSMSState V} :
      resolveSpecS I (aboveBase T iLen) (baseTrail T iLen) C dbS log = .resolved C'' dbS' π' →
      maxLevelS T C'' ≤ level (baseTrail T iLen) →
      NormalConflictStep Φs Φm I
        (analyzeFinalS (baseTrail T iLen) C'' :: dbS')
        (analyzeFinalS (baseTrail T iLen) C'' :: dbM)
        (baseTrail T iLen)
        (π' ++ [.rup .s (analyzeFinalS (baseTrail T iLen) C''),
                .cp .s .m (analyzeFinalS (baseTrail T iLen) C'')])
        (analyzeFinalS (baseTrail T iLen) C'') st' →
      SpecSConflictStep Φs Φm I iLen dbS dbM T log C st'

/-- One-step operational semantics of `specSMS` (Figure 1, Section 3, and Appendix A of
`arXiv:2306.17765`). -/
inductive SpecStep (Φs Φm : CNF V) (I : V → Bool) :
    SpecSMSState V → SpecSMSState V → Prop where
  /-- Unit propagation in `S_m` (`Prop_m` / `Prop_{mS}`, Table 1), allowed whenever `S_m` is in
  mode `D` or `P` (`.normal`, `.speculate`, `.validate`). -/
  | propM {mode : SpecMode} {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {r : Clause V} {l : Literal V} :
      (mode = .normal ∨ (∃ i, mode = .speculate i) ∨ (∃ i m, mode = .validate i m)) →
      r ∈ dbM → l ∈ r → l.1 ∉ varsM T →
      (∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsM T) →
      SpecStep Φs Φm I
        (.running mode dbS dbM T log)
        (.running mode dbS dbM (.propM l r (I l.1) :: T) log)
  /-- Unit propagation in `S_s` (`Prop_s` / `Prop_{sS}`, Table 1), allowed whenever `S_s` is in
  mode `D` or `P` (`.normal`, `.speculate`, `.finishS`). -/
  | propS {mode : SpecMode} {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {r : Clause V} {l : Literal V} :
      (mode = .normal ∨ (∃ i, mode = .speculate i) ∨ (∃ n, mode = .finishS n)) →
      r ∈ dbS → l ∈ r → l.1 ∉ varsS T →
      (∀ l' ∈ r, l' ≠ l → l'.negate ∈ litsS T) →
      SpecStep Φs Φm I
        (.running mode dbS dbM T log)
        (.running mode dbS dbM (.propS l r (I l.1) :: T) log)
  /-- Decision in `S_m` (`Decide_m` / `Decide_{mS}`, Table 2), allowed in `.normal` and
  `.validate`. -/
  | decideM {mode : SpecMode} {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {l : Literal V} :
      (mode = .normal ∨ ∃ i m, mode = .validate i m) →
      l.1 ∈ (Φs ++ Φm).vars → (I l.1 = false → l.1 ∈ Φm.vars) → l.1 ∉ varsM T →
      SpecStep Φs Φm I
        (.running mode dbS dbM T log)
        (.running mode dbS dbM (.decideM l (I l.1) :: T) log)
  /-- Decision in `S_s` (`Decide_s` / `Decide_{sS}`, Table 5), allowed in `.speculate` and
  `.finishS`. -/
  | decideS {mode : SpecMode} {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {l : Literal V} :
      ((∃ i, mode = .speculate i) ∨ ∃ n, mode = .finishS n) →
      l.1 ∈ (Φs ++ Φm).vars → (I l.1 = false → l.1 ∈ Φs.vars) → l.1 ∉ varsS T →
      SpecStep Φs Φm I
        (.running mode dbS dbM T log)
        (.running mode dbS dbM (.decideS l (I l.1) :: T) log)
  /-- Enter speculation (`SPECM_m`, Table 4): transition `⟨P, D^0⟩ → ⟨D^i, P⟩` when `dbM` has no
  falsified or unit clauses under `T`. -/
  | speculate {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)} :
      NoConflictOrUnitM dbM T →
      SpecStep Φs Φm I
        (.running .normal dbS dbM T log)
        (.running (.speculate T.length) dbS dbM T log)
  /-- `S_m` finishes `Φ_m` (`FA_m`, Table 3): transition `⟨P, D^0⟩ → ⟨D^N, F⟩`. -/
  | finishM {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)} :
      (∀ c ∈ Φm, ¬ FalsifiesM T c) →
      (∀ v ∈ Φm.vars, v ∈ varsM T) →
      SpecStep Φs Φm I
        (.running .normal dbS dbM T log)
        (.running (.finishS T.length) dbS dbM T log)
  /-- `S_s` finishes `Φ_s` during speculation (`FA_A`, Table 6): transition
  `⟨D^i, P⟩ → ⟨F, D^{i,M}⟩`. -/
  | finishS_to_validate {iLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} :
      (∀ c ∈ Φs, ¬ FalsifiesS T c) →
      (∀ v ∈ Φs.vars, v ∈ varsS T) →
      SpecStep Φs Φm I
        (.running (.speculate iLen) dbS dbM T log)
        (.running (.validate iLen T.length) dbS dbM T log)
  /-- `S_s` finishes `Φ_s` in `⟨D^N, F⟩` (`FA_A`, Table 6): transition `⟨D^N, F⟩ → ⟨F, F⟩`. -/
  | finishS_to_sat {nLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} :
      (∀ c ∈ Φs, ¬ FalsifiesS T c) →
      (∀ v ∈ Φs.vars, v ∈ varsS T) →
      SpecStep Φs Φm I
        (.running (.finishS nLen) dbS dbM T log)
        (.running .sat dbS dbM T log)
  /-- `S_m` finishes `Φ_m` in validation (`FAV_m`, Table 8): transition `⟨F, D^{i,M}⟩ → ⟨F, F⟩`. -/
  | finishV_to_sat {iLen mLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} :
      (∀ c ∈ Φm, ¬ FalsifiesM T c) →
      (∀ v ∈ Φm.vars, v ∈ varsM T) →
      SpecStep Φs Φm I
        (.running (.validate iLen mLen) dbS dbM T log)
        (.running .sat dbS dbM T log)
  /-- Conflict in `S_m` during `.normal` (`Conflict_m` + inter-modular resolution). -/
  | conflictNormalM {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbM → FalsifiesM T c →
      NormalConflictStep Φs Φm I dbS dbM T log c st' →
      SpecStep Φs Φm I (.running .normal dbS dbM T log) st'
  /-- Conflict in `S_s` during `.normal` (`Conflict_s` + `analyzeFinalS` + copy + `S_m`
  resolution). -/
  | conflictNormalS {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbS → FalsifiesS T c →
      NormalConflictStep Φs Φm I (analyzeFinalS T c :: dbS) (analyzeFinalS T c :: dbM) T
        (log ++ [.rup .s (analyzeFinalS T c), .cp .s .m (analyzeFinalS T c)])
        (analyzeFinalS T c) st' →
      SpecStep Φs Φm I (.running .normal dbS dbM T log) st'
  /-- Conflict in `S_s` during `.speculate` (`Conflict_s` + `SpecSConflictStep`). -/
  | conflictSpecS {iLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)}
      {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbS → FalsifiesS T c →
      SpecSConflictStep Φs Φm I iLen dbS dbM T log c st' →
      SpecStep Φs Φm I (.running (.speculate iLen) dbS dbM T log) st'
  /-- Conflict in `S_m` during `.speculate` yielding a non-interface `analyzeFinalM` clause
  (`Explain⊥_{sm}`, Table 6): exit speculation (`REFINE`) and force `S_m` to decide shared
  literal `x` unassigned in `T_i`. -/
  | conflictSpecM_refine {iLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {x : Literal V} :
      c ∈ dbM → FalsifiesM T c →
      (∃ y ∈ analyzeFinalM (aboveBase T iLen) c, I y.1 = false) →
      x ∈ analyzeFinalM (aboveBase T iLen) c → I x.1 = true → x.1 ∉ varsM (baseTrail T iLen) →
      SpecStep Φs Φm I
        (.running (.speculate iLen) dbS dbM T log)
        (.running .normal dbS dbM (.decideM x true :: baseTrail T iLen) log)
  /-- Conflict in `S_m` during `.speculate` yielding a pure interface `analyzeFinalM` clause
  (`Learn_{sm}` + `Explain_{sm}`): copy `C'` to `S_s` and resolve via `SpecSConflictStep`. -/
  | conflictSpecM_copy {iLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbM → FalsifiesM T c →
      (∀ y ∈ analyzeFinalM (aboveBase T iLen) c, I y.1 = true) →
      SpecSConflictStep Φs Φm I iLen (analyzeFinalM (aboveBase T iLen) c :: dbS) dbM T
        (log ++ [.rup .m (analyzeFinalM (aboveBase T iLen) c),
                 .cp .m .s (analyzeFinalM (aboveBase T iLen) c)])
        (analyzeFinalM (aboveBase T iLen) c) st' →
      SpecStep Φs Φm I (.running (.speculate iLen) dbS dbM T log) st'
  /-- Conflict in `S_m` during `.validate` resolved above `M` (`BackjumpV_m`, Table 7). -/
  | conflictValidate_backjumpV {iLen mLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {x₀ : Literal V} {target : ℕ} :
      c ∈ dbM → FalsifiesM T c →
      level (baseTrail T mLen) < maxLevelM T (analyzeFinalM (aboveBase T mLen) c) →
      x₀ ∈ analyzeFinalM (aboveBase T mLen) c →
      level (baseTrail T mLen) ≤ target → target < level T →
      x₀.1 ∉ varsM (truncate T target) →
      (∀ l' ∈ analyzeFinalM (aboveBase T mLen) c,
        l' ≠ x₀ → l'.negate ∈ litsM (truncate T target)) →
      SpecStep Φs Φm I
        (.running (.validate iLen mLen) dbS dbM T log)
        (.running (.validate iLen mLen) dbS (analyzeFinalM (aboveBase T mLen) c :: dbM)
          (.propM x₀ (analyzeFinalM (aboveBase T mLen) c) (I x₀.1) :: truncate T target)
          (log ++ [.rup .m (analyzeFinalM (aboveBase T mLen) c)]))
  /-- Conflict in `S_m` during `.validate` reaching an external `S_s` literal between `i` and `M`
  (`Explain⊥_m`, Table 8): exit validation (`REFINE`) and force `S_m` to decide `x` at `T_i`. -/
  | conflictValidate_refine {iLen mLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {x : Literal V} :
      c ∈ dbM → FalsifiesM T c →
      maxLevelM T (analyzeFinalM (aboveBase T mLen) c) ≤ level (baseTrail T mLen) →
      x ∈ analyzeFinalM (aboveBase (baseTrail T mLen) iLen)
        (analyzeFinalM (aboveBase T mLen) c) →
      x.negate ∉ litsM (baseTrail T iLen) →
      SpecStep Φs Φm I
        (.running (.validate iLen mLen) dbS dbM T log)
        (.running .normal dbS dbM (.decideM x true :: baseTrail T iLen) log)
  /-- Conflict in `S_m` during `.validate` resolving below `i` (`BackjumpVE_m` / `Fail_m`,
  Table 8). -/
  | conflictValidate_exit {iLen mLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbM → FalsifiesM T c →
      maxLevelM T (analyzeFinalM (aboveBase T mLen) c) ≤ level (baseTrail T mLen) →
      FalsifiesM (baseTrail T iLen)
        (analyzeFinalM (aboveBase (baseTrail T mLen) iLen)
          (analyzeFinalM (aboveBase T mLen) c)) →
      NormalConflictStep Φs Φm I dbS dbM (baseTrail T iLen) log
        (analyzeFinalM (aboveBase (baseTrail T mLen) iLen)
          (analyzeFinalM (aboveBase T mLen) c)) st' →
      SpecStep Φs Φm I (.running (.validate iLen mLen) dbS dbM T log) st'
  /-- Conflict in `S_s` during `.finishS` resolved above `N` (`Backjump_s`). -/
  | conflictFinishS_backjumpS {nLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {x₀ : Literal V} {target : ℕ} :
      c ∈ dbS → FalsifiesS T c →
      level (baseTrail T nLen) < maxLevelS T (analyzeFinalS (aboveBase T nLen) c) →
      x₀ ∈ analyzeFinalS (aboveBase T nLen) c →
      level (baseTrail T nLen) ≤ target → target < level T →
      x₀.1 ∉ varsS (truncate T target) →
      (∀ l' ∈ analyzeFinalS (aboveBase T nLen) c,
        l' ≠ x₀ → l'.negate ∈ litsS (truncate T target)) →
      SpecStep Φs Φm I
        (.running (.finishS nLen) dbS dbM T log)
        (.running (.finishS nLen) (analyzeFinalS (aboveBase T nLen) c :: dbS) dbM
          (.propS x₀ (analyzeFinalS (aboveBase T nLen) c) (I x₀.1) :: truncate T target)
          (log ++ [.rup .s (analyzeFinalS (aboveBase T nLen) c)]))
  /-- Conflict in `S_s` during `.finishS` resolving below `N` (extract interface clause, copy to
  `S_m`, and resolve via `NormalConflictStep`). -/
  | conflictFinishS_exit {nLen : ℕ} {dbS dbM : CNF V} {T : JointTrail V}
      {log : List (ModDRUPStep V)} {c : Clause V} {st' : SpecSMSState V} :
      c ∈ dbS → FalsifiesS T c →
      maxLevelS T (analyzeFinalS (aboveBase T nLen) c) ≤ level (baseTrail T nLen) →
      NormalConflictStep Φs Φm I
        (analyzeFinalS (baseTrail T nLen) (analyzeFinalS (aboveBase T nLen) c) :: dbS)
        (analyzeFinalS (baseTrail T nLen) (analyzeFinalS (aboveBase T nLen) c) :: dbM)
        (baseTrail T nLen)
        (log ++ [.rup .s (analyzeFinalS (baseTrail T nLen) (analyzeFinalS (aboveBase T nLen) c)),
                 .cp .s .m (analyzeFinalS (baseTrail T nLen) (analyzeFinalS (aboveBase T nLen) c))])
        (analyzeFinalS (baseTrail T nLen) (analyzeFinalS (aboveBase T nLen) c)) st' →
      SpecStep Φs Φm I (.running (.finishS nLen) dbS dbM T log) st'

/-- Mode-specific structural invariant on trail boundaries, decision ownership, quiescence, and
completed assignments. -/
@[expose] def ModeInv (Φs Φm : CNF V) (dbM : CNF V) (T : JointTrail V) : SpecMode → Prop
  | .normal =>
    ∀ e ∈ T, ∀ l b, e ≠ .decideS l b
  | .speculate iLen =>
    iLen ≤ T.length ∧
    (∀ e ∈ baseTrail T iLen, ∀ l b, e ≠ .decideS l b) ∧
    (∀ e ∈ aboveBase T iLen, ∀ l b, e ≠ .decideM l b) ∧
    NoConflictOrUnitM dbM (baseTrail T iLen)
  | .validate iLen mLen =>
    iLen ≤ mLen ∧ mLen ≤ T.length ∧
    (∀ e ∈ baseTrail T iLen, ∀ l b, e ≠ .decideS l b) ∧
    (∀ e ∈ aboveBase (baseTrail T mLen) iLen, ∀ l b, e ≠ .decideM l b) ∧
    (∀ e ∈ aboveBase T mLen, ∀ l b, e ≠ .decideS l b) ∧
    (∀ e ∈ aboveBase T mLen, ∀ l r b, e ≠ .propS l r b) ∧
    (∀ c ∈ Φs, ¬ FalsifiesS (baseTrail T mLen) c) ∧
    (∀ v ∈ Φs.vars, v ∈ varsS (baseTrail T mLen))
  | .finishS nLen =>
    nLen ≤ T.length ∧
    (∀ e ∈ baseTrail T nLen, ∀ l b, e ≠ .decideS l b) ∧
    (∀ e ∈ aboveBase T nLen, ∀ l b, e ≠ .decideM l b) ∧
    (∀ e ∈ aboveBase T nLen, ∀ l r b, e ≠ .propM l r b) ∧
    (∀ c ∈ Φm, ¬ FalsifiesM (baseTrail T nLen) c) ∧
    (∀ v ∈ Φm.vars, v ∈ varsM (baseTrail T nLen))
  | .sat =>
    (∀ c ∈ Φs, ¬ FalsifiesS T c) ∧ (∀ v ∈ Φs.vars, v ∈ varsS T) ∧
    (∀ c ∈ Φm, ¬ FalsifiesM T c) ∧ (∀ v ∈ Φm.vars, v ∈ varsM T)

/-- Global inductive invariant for reachable `specSMS` configurations. -/
@[expose] def SpecInv (Φs Φm : CNF V) (I : V → Bool) : SpecSMSState V → Prop
  | .running mode dbS dbM T log =>
    (∀ c ∈ Φs, c ∈ dbS) ∧
    (∀ c ∈ Φm, c ∈ dbM) ∧
    (∀ c ∈ dbS, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φs.vars)) ∧
    (∀ c ∈ dbM, ∀ l ∈ c, l.1 ∈ (Φs ++ Φm).vars ∧ (I l.1 = false → l.1 ∈ Φm.vars)) ∧
    (∀ x ∈ varsM T, I x = false → x ∈ Φm.vars) ∧
    (∀ x ∈ varsS T, I x = false → x ∈ Φs.vars) ∧
    ValidModDRUPPrefix Φs Φm I log ∧
    (∀ c ∈ dbS, c ∈ modActiveClauses log .s) ∧
    (∀ c ∈ dbM, c ∈ modActiveClauses log .m) ∧
    TrailWF I (Φs ++ Φm).vars dbS dbM T ∧
    ModeInv Φs Φm dbM T mode
  | .unsat log =>
    IsStrictModDRUPProofOf Φs Φm log ∧ CopyOverInterface (fun v => I v = true) log

theorem SpecInv.init {Φs Φm : CNF V} {I : V → Bool} :
    SpecInv Φs Φm I (initSpecSMS Φs Φm) := by
  refine ⟨fun _ h => h, fun _ h => h, ?_, ?_, ?_, ?_, ValidModDRUPPrefix.init Φs Φm I, ?_, ?_,
    TrailWF.nil I (Φs ++ Φm).vars Φs Φm, fun _ h => by simp at h⟩
  · intro c hc l hl
    have hv : l.1 ∈ Φs.vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    exact ⟨CNF.mem_vars.2 ⟨c, List.mem_append_left _ hc, l.2, hl⟩, fun _ => hv⟩
  · intro c hc l hl
    have hv : l.1 ∈ Φm.vars := CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    exact ⟨CNF.mem_vars.2 ⟨c, List.mem_append_right _ hc, l.2, hl⟩, fun _ => hv⟩
  · intro _ h; simp at h
  · intro _ h; simp at h
  · intro c hc; exact mem_modActiveClauses_initDRUPLog_s hc
  · intro c hc; exact mem_modActiveClauses_initDRUPLog_m hc

end SpecSMSSystem


end Papers.arxiv_2306_17765

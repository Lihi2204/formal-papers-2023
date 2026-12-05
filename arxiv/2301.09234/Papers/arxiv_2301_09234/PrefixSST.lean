module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.CopylessSST
public import Papers.arxiv_2301_09234.LocalVisits
import Mathlib.Data.Fintype.Option

/-!
# Prefix-Guided Copyless Streaming String Substitution for a `TwoWayDFT`

This module converts any total `TwoWayDFT Q Γ Δ` into a left-to-right copyless symbolic register
substitution over register set `Option Q`, guided by the crossing DFAs `leftDFA` and `rightDFA`,
used to prove Rozoy's pumping lemma (`lem:2dftoutpump`) in `RozoyPumping.lean`.

## Main definitions

* `Papers.arxiv_2301_09234.activeRegs`: active cut registers from `(behL, retR)`.
* `Papers.arxiv_2301_09234.wordSubst`: copyless substitution for a factor between `behL` and
  `retR`.
* `Papers.arxiv_2301_09234.finalWord`: final symbolic output word combining all active registers.

## Main results

* `Papers.arxiv_2301_09234.isCopyless_wordSubst`: every factor substitution is copyless.
* `Papers.arxiv_2301_09234.wordSubst_append`, `wordSubst_replicate`: functoriality on
  concatenation and repetition.
* `Papers.arxiv_2301_09234.eval_eq_wordSubst`: exact agreement with `TwoWayDFT.eval`.
-/

public section

namespace Papers.arxiv_2301_09234


section PrefixSST

variable {Q Γ Δ : Type*}

private theorem nextCfg_eq_some_iff {T : TwoWayDFT Q Γ Δ} {w : List Γ}
    {c c' : Q × Fin (w.length + 2)} :
    T.nextCfg w c = some c' ↔ ∃ out, T.stepCfg w c = some (c'.1, c'.2, out) := by
  simp only [TwoWayDFT.nextCfg_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨q', p', out⟩, hst, hp⟩
    cases hp; exact ⟨out, hst⟩
  · rintro ⟨out, hst⟩
    exact ⟨(c'.1, c'.2, out), hst, rfl⟩

private theorem unfoldOpt_none {α : Type*} (f : α → Option α) (n : ℕ) :
    TwoWayDFT.unfoldOpt f n none = [] := by
  cases n <;> rfl

private theorem substSkel_eq_elim {R : Type*} (U : Subst R Δ) (r : R) :
    substSkel U r = (U r).filterMap (Sum.elim (fun _ => none) some) := by
  simp only [substSkel_eq]; congr 1; funext x; cases x <;> rfl

private theorem filterMap_map_inl {R : Type*} (out : List Δ) :
    (out.map (Sum.inl (β := R))).filterMap (Sum.elim (fun _ => none) some) = [] := by
  induction out with | nil => rfl | cons _ _ _ => simp

private theorem evalSymWord_map_inl {R : Type*} (out : List Δ) (vals : R → List Δ) :
    evalSymWord (out.map (Sum.inl (β := R))) vals = out := by
  induction out with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalSymWord_eq_flatMap, List.flatMap_cons,
      List.singleton_append] at ih ⊢
    exact congrArg (c :: ·) ih

private theorem sublist_flatMap_of_forall {α β : Type*} {L : List α} {f g : α → List β}
    (h : ∀ a ∈ L, (f a).Sublist (g a)) : (L.flatMap f).Sublist (L.flatMap g) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a as ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private def prefixTrace (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) :
    ℕ → Q × Fin (w.length + 2) → List (Q × Fin (w.length + 2))
  | 0, _ => []
  | k + 1, c =>
    match T.nextCfg w c with
    | none => [c]
    | some (q', p') =>
      if p'.1 = bound + 1 then [c]
      else c :: prefixTrace T w bound k (q', p')

private theorem exitRight_of_runAux {T : TwoWayDFT Q Γ Δ} {w : List Γ} {bound : ℕ}
    {k k₁ : ℕ} {c : Q × Fin (w.length + 2)} {q' : Q}
    (hk : (T.runAux w k c).isSome) (he : T.exitRight w bound k₁ c = some q') :
    T.exitRight w bound k c = some q' := by
  induction k generalizing k₁ c with
  | zero => simp [TwoWayDFT.runAux_zero] at hk
  | succ k ih =>
    cases k₁ with
    | zero => simp [TwoWayDFT.exitRight_zero] at he
    | succ k₁ =>
      simp only [TwoWayDFT.exitRight_succ] at he ⊢
      cases hn : T.nextCfg w c with
      | none => rw [hn] at he; cases he
      | some c' =>
        rcases c' with ⟨q₁, p₁⟩
        rw [hn] at he; dsimp only at he ⊢
        split_ifs at he ⊢ with hhit
        · exact he
        · simp only [TwoWayDFT.nextCfg_eq, Option.map_eq_some_iff] at hn
          rcases hn with ⟨⟨q₂, p₂, out⟩, hst, hp⟩; cases hp
          simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hk
          exact ih hk he

private theorem exitLeft_of_runAux {T : TwoWayDFT Q Γ Δ} {w : List Γ} {bound : ℕ}
    {k k₁ : ℕ} {c : Q × Fin (w.length + 2)} {q' : Q}
    (hk : (T.runAux w k c).isSome) (he : T.exitLeft w bound k₁ c = some q') :
    T.exitLeft w bound k c = some q' := by
  induction k generalizing k₁ c with
  | zero => simp [TwoWayDFT.runAux_zero] at hk
  | succ k ih =>
    cases k₁ with
    | zero => simp [TwoWayDFT.exitLeft_zero] at he
    | succ k₁ =>
      simp only [TwoWayDFT.exitLeft_succ] at he ⊢
      cases hn : T.nextCfg w c with
      | none => rw [hn] at he; cases he
      | some c' =>
        rcases c' with ⟨q₁, p₁⟩
        rw [hn] at he; dsimp only at he ⊢
        split_ifs at he ⊢ with hhit
        · exact he
        · simp only [TwoWayDFT.nextCfg_eq, Option.map_eq_some_iff] at hn
          rcases hn with ⟨⟨q₂, p₂, out⟩, hst, hp⟩; cases hp
          simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hk
          exact ih hk he

private theorem trace_split_le (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ)
    (hb : bound ≤ w.length) :
    ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      c.2.1 ≤ bound →
      (T.runAux w m c).isSome →
      (∀ j < m, T.runAux w j c = none) →
      (∀ d ∈ prefixTrace T w bound m c, d.2.1 ≤ bound) ∧
      (prefixTrace T w bound m c).head? = some c ∧
      (match T.exitRight w bound m c with
        | none => T.traceCfg w m c = prefixTrace T w bound m c
        | some q' => ∃ m' < m,
            (T.runAux w m' (q', ⟨bound + 1, by omega⟩)).isSome ∧
            (∀ j < m', T.runAux w j (q', ⟨bound + 1, by omega⟩) = none) ∧
            T.traceCfg w m c = prefixTrace T w bound m c ++
              T.traceCfg w m' (q', ⟨bound + 1, by omega⟩)) := by
  intro m
  induction m with
  | zero => intro c _ hm; simp [TwoWayDFT.runAux_zero] at hm
  | succ m ih =>
    intro c hc hm hmin
    cases hn : T.nextCfg w c with
    | none =>
      refine ⟨fun d hd => ?_, by simp [prefixTrace, hn], by simp [TwoWayDFT.exitRight_succ,
        TwoWayDFT.traceCfg_succ, prefixTrace, hn]⟩
      simp only [prefixTrace, hn, List.mem_singleton] at hd; subst hd; exact hc
    | some c₁ =>
      rcases c₁ with ⟨q₁, p₁⟩
      have hadj := T.nextCfg_pos_adj w hn; dsimp only at hadj
      obtain ⟨out, hst⟩ := nextCfg_eq_some_iff.1 hn
      have hm' : (T.runAux w m (q₁, p₁)).isSome := by
        simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hm; exact hm
      have hmin' : ∀ j < m, T.runAux w j (q₁, p₁) = none := by
        intro j hj; have := hmin (j + 1) (by omega)
        simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
      by_cases hhit : p₁.1 = bound + 1
      · have hp1 : p₁ = ⟨bound + 1, by omega⟩ := Fin.ext hhit
        rw [hp1] at hn hm' hmin'
        refine ⟨fun d hd => ?_, by simp [prefixTrace, hn], ?_⟩
        · simp only [prefixTrace, hn, ↓reduceIte, List.mem_singleton] at hd; subst hd; exact hc
        · simp only [TwoWayDFT.exitRight_succ, hn, ↓reduceIte]
          exact ⟨m, Nat.lt_succ_self m, hm', hmin',
            by simp [TwoWayDFT.traceCfg_succ, prefixTrace, hn]⟩
      · obtain ⟨hle, _, hmatch⟩ := ih (q₁, p₁) (by dsimp only; omega) hm' hmin'
        refine ⟨fun d hd => ?_, by simp [prefixTrace, hn, hhit], ?_⟩
        · simp only [prefixTrace, hn, hhit, ↓reduceIte, List.mem_cons] at hd
          rcases hd with rfl | hd'
          · exact hc
          · exact hle d hd'
        · simp only [TwoWayDFT.exitRight_succ, hn, hhit, ↓reduceIte]
          cases he : T.exitRight w bound m (q₁, p₁) with
          | none =>
            rw [he] at hmatch
            simp only [TwoWayDFT.traceCfg_succ, prefixTrace, hn, hhit, ↓reduceIte, hmatch]
          | some q' =>
            rw [he] at hmatch
            rcases hmatch with ⟨m', hm'lt, hr', hminr', htr'⟩
            refine ⟨m', by omega, hr', hminr', ?_⟩
            simp only [TwoWayDFT.traceCfg_succ, prefixTrace, hn, hhit, ↓reduceIte, List.cons_append]
            rw [htr']

private theorem trace_split_gt (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ)
    (hb : bound ≤ w.length) :
    ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      bound + 1 ≤ c.2.1 →
      (T.runAux w m c).isSome →
      (∀ j < m, T.runAux w j c = none) →
      match T.exitLeft w (bound + 1) m c with
      | none => ∀ d ∈ T.traceCfg w m c, bound + 1 ≤ d.2.1
      | some q' => ∃ (m' : ℕ) (segR : List (Q × Fin (w.length + 2))),
          m' < m ∧
          (∀ d ∈ segR, bound + 1 ≤ d.2.1) ∧
          (T.runAux w m' (q', ⟨bound, by omega⟩)).isSome ∧
          (∀ j < m', T.runAux w j (q', ⟨bound, by omega⟩) = none) ∧
          T.traceCfg w m c = segR ++ T.traceCfg w m' (q', ⟨bound, by omega⟩) := by
  intro m
  induction m with
  | zero => intro c _ hm; simp [TwoWayDFT.runAux_zero] at hm
  | succ m ih =>
    intro c hc hm hmin
    cases hn : T.nextCfg w c with
    | none =>
      simp only [TwoWayDFT.exitLeft_succ, TwoWayDFT.traceCfg_succ, hn, List.mem_singleton]
      rintro d rfl; exact hc
    | some c₁ =>
      rcases c₁ with ⟨q₁, p₁⟩
      have hadj := T.nextCfg_pos_adj w hn; dsimp only at hadj
      obtain ⟨out, hst⟩ := nextCfg_eq_some_iff.1 hn
      have hm' : (T.runAux w m (q₁, p₁)).isSome := by
        simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hm; exact hm
      have hmin' : ∀ j < m, T.runAux w j (q₁, p₁) = none := by
        intro j hj; have := hmin (j + 1) (by omega)
        simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
      simp only [TwoWayDFT.exitLeft_succ, hn]
      by_cases hhit : p₁.1 + 1 = bound + 1
      · have hp1 : p₁ = ⟨bound, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hp1] at hn hm' hmin'; simp only [hhit, ↓reduceIte]
        refine ⟨m, [c], Nat.lt_succ_self m, fun d hd => ?_, hm', hmin', ?_⟩
        · simp only [List.mem_singleton] at hd; subst hd; exact hc
        · simp [TwoWayDFT.traceCfg_succ, hn]
      · simp only [hhit, ↓reduceIte]
        have hih := ih (q₁, p₁) (by dsimp only; omega) hm' hmin'
        cases he : T.exitLeft w (bound + 1) m (q₁, p₁) with
        | none =>
          rw [he] at hih
          intro d hd
          simp only [TwoWayDFT.traceCfg_succ, hn, List.mem_cons] at hd
          rcases hd with rfl | hd'
          · exact hc
          · exact hih d hd'
        | some q' =>
          rw [he] at hih
          rcases hih with ⟨m', segR, hm'lt, hseg, hr', hminr', htr'⟩
          refine ⟨m', c :: segR, by omega, fun d hd => ?_, hr', hminr', ?_⟩
          · simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact hc
            · exact hseg d hd'
          · simp only [TwoWayDFT.traceCfg_succ, hn, List.cons_append]; rw [htr']

private theorem prefixTrace_split_succ (T : TwoWayDFT Q Γ Δ) (w : List Γ) {m : ℕ}
    (hm : m < w.length) :
    ∀ (r : ℕ) (c : Q × Fin (w.length + 2)),
      c.2.1 ≤ m → (T.runAux w r c).isSome → (∀ i < r, T.runAux w i c = none) →
      match T.exitRight w m r c with
      | none => prefixTrace T w (m + 1) r c = prefixTrace T w m r c
      | some q₂ => ∃ r' < r,
          (T.runAux w r' (q₂, ⟨m + 1, by omega⟩)).isSome ∧
          (∀ i < r', T.runAux w i (q₂, ⟨m + 1, by omega⟩) = none) ∧
          prefixTrace T w (m + 1) r c =
            prefixTrace T w m r c ++ prefixTrace T w (m + 1) r' (q₂, ⟨m + 1, by omega⟩) := by
  intro r
  induction r with
  | zero => intro c _ hr; simp [TwoWayDFT.runAux_zero] at hr
  | succ r ihr =>
    intro c hc hr hminr
    cases hn0 : T.nextCfg w c with
    | none => simp [TwoWayDFT.exitRight_succ, prefixTrace, hn0]
    | some c' =>
      rcases c' with ⟨qa, pa⟩
      have hadj := T.nextCfg_pos_adj w hn0; dsimp only at hadj
      obtain ⟨out0, hst0⟩ := nextCfg_eq_some_iff.1 hn0
      have hr' : (T.runAux w r (qa, pa)).isSome := by
        simp only [TwoWayDFT.runAux_succ, hst0, Option.isSome_map] at hr; exact hr
      have hminr' : ∀ i < r, T.runAux w i (qa, pa) = none := by
        intro i hi; have := hminr (i + 1) (by omega)
        simp only [TwoWayDFT.runAux_succ, hst0, Option.map_eq_none_iff] at this; exact this
      have hne2 : pa.1 ≠ m + 1 + 1 := by omega
      simp only [TwoWayDFT.exitRight_succ, hn0]
      by_cases hhit : pa.1 = m + 1
      · have hpa : pa = ⟨m + 1, by omega⟩ := Fin.ext hhit
        rw [hpa] at hn0 hr' hminr'; simp only [hhit, ↓reduceIte]
        exact ⟨r, Nat.lt_succ_self r, hr', hminr', by simp [prefixTrace, hn0]⟩
      · simp only [hhit, ↓reduceIte]
        have hrec := ihr (qa, pa) (by dsimp only; omega) hr' hminr'
        cases he : T.exitRight w m r (qa, pa) with
        | none => rw [he] at hrec; simp [prefixTrace, hn0, hhit, hne2, hrec]
        | some q₂ =>
          rw [he] at hrec; rcases hrec with ⟨r', hr'lt, ha, hb', hpe⟩
          exact ⟨r', by omega, ha, hb', by simp [prefixTrace, hn0, hhit, hne2, hpe]⟩

private theorem filter_le_of_all_le {α : Type*} {p : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = true) : L.filter p = L :=
  List.filter_eq_self.2 h

private theorem filter_le_of_all_false {α : Type*} {p : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = false) : L.filter p = [] :=
  List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx]

/-- Active register sequence at a cut with left behavior `behL` and right return table `retR`. -/
@[expose] def activeRegs [Fintype Q] (behL : TwoWayDFT.LeftBehavior Q)
    (retR : TwoWayDFT.RightBehavior Q) : List (Option Q) :=
  none :: (TwoWayDFT.unfoldOpt (fun q => (behL.2 q).bind retR) (Fintype.card Q)
    (behL.1.bind retR)).map some

/-- Symbolic output word generated at a single cell `c` given prefix return table `retL`. -/
private def symWordAux (T : TwoWayDFT Q Γ Δ) (retL : Q → Option Q) (c : Γ) :
    ℕ → Q → List (Δ ⊕ Option Q)
  | 0, _ => []
  | n + 1, q =>
    match T.deltaSym q c with
    | .halt => []
    | .step _ .right out => out.map .inl
    | .step q' .stay out => out.map .inl ++ symWordAux T retL c n q'
    | .step q' .left out =>
      out.map .inl ++ [.inr (some q')] ++
        match retL q' with
        | none => []
        | some q'' => symWordAux T retL c n q''

private def symWord [Fintype Q] (T : TwoWayDFT Q Γ Δ) (retL : Q → Option Q) (c : Γ) (q : Q) :
    List (Δ ⊕ Option Q) :=
  symWordAux T retL c (Fintype.card Q) q

/-- Raw single-letter register substitution for `(behL, c, retR')`. -/
private def stepSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (c : Γ) (retR' : TwoWayDFT.RightBehavior Q) :
    Subst (Option Q) Δ :=
  let act := activeRegs (T.leftDFA.step behL c) retR'
  fun r =>
    if r ∈ act then
      match r with
      | none =>
        .inr none :: match behL.1 with
          | none => []
          | some q₀ => symWord T behL.2 c q₀
      | some q => symWord T behL.2 c q
    else []

/-- Copyless-guarded single-letter register substitution. -/
private def safeStepSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (c : Γ) (retR' : TwoWayDFT.RightBehavior Q) :
    Subst (Option Q) Δ :=
  let U := stepSubst T behL c retR'
  if IsCopyless (substSkel U) then U else fun _ => []

private theorem isCopyless_safeStepSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (c : Γ) (retR' : TwoWayDFT.RightBehavior Q) :
    IsCopyless (substSkel (safeStepSubst T behL c retR')) := by
  dsimp only [safeStepSubst]
  split_ifs with h
  · exact h
  · refine ⟨fun _ => List.nodup_nil, fun _ _ _ hx => ?_⟩
    simp [substSkel_eq] at hx

/-- Composed copyless substitution for a factor `u` between left behavior `behL` and suffix
return table `retR`. -/
def wordSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) :
    List Γ → TwoWayDFT.RightBehavior Q → Subst (Option Q) Δ
  | [], _ => idSubst
  | c :: cs, retR =>
    let retR_mid := List.foldl T.rightDFA.step retR cs.reverse
    compSubst (wordSubst T (T.leftDFA.step behL c) cs retR) (safeStepSubst T behL c retR_mid)

/-- Every factor substitution `wordSubst` has a copyless register skeleton. -/
theorem isCopyless_wordSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (u : List Γ) (retR : TwoWayDFT.RightBehavior Q) :
    IsCopyless (substSkel (wordSubst T behL u retR)) := by
  induction u generalizing behL with
  | nil =>
    rw [wordSubst, substSkel_id]
    exact isCopyless_idSkel
  | cons c cs ih =>
    rw [wordSubst, substSkel_comp]
    exact isCopyless_compSkel (ih _) (isCopyless_safeStepSubst T behL c _)

/-- `wordSubst` composes functorially on word concatenation. -/
theorem wordSubst_append [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (u v : List Γ) (retR : TwoWayDFT.RightBehavior Q) :
    wordSubst T behL (u ++ v) retR =
      compSubst (wordSubst T (List.foldl T.leftDFA.step behL u) v retR)
        (wordSubst T behL u (List.foldl T.rightDFA.step retR v.reverse)) := by
  induction u generalizing behL with
  | nil => simp [wordSubst, compSubst_id_right]
  | cons c cs ih =>
    simp only [List.cons_append, wordSubst, List.foldl_cons]
    rw [ih (T.leftDFA.step behL c), compSubst_assoc]
    simp [List.reverse_append, List.foldl_append]

private theorem wordSubst_append_singleton [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (u : List Γ) (c : Γ) (retR : TwoWayDFT.RightBehavior Q) :
    wordSubst T behL (u ++ [c]) retR =
      compSubst (safeStepSubst T (List.foldl T.leftDFA.step behL u) c retR)
        (wordSubst T behL u (T.rightDFA.step retR c)) := by
  rw [wordSubst_append]; simp [wordSubst, compSubst_id_left]

/-- Evaluating `wordSubst` on `y^n` iterates the single-copy substitution when `y` fixes `behL`
and `retR`. -/
theorem wordSubst_replicate [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q) (y : List Γ) (retR : TwoWayDFT.RightBehavior Q)
    (hL : List.foldl T.leftDFA.step behL y = behL)
    (hR : List.foldl T.rightDFA.step retR y.reverse = retR) (n : ℕ)
    (vals : Option Q → List Δ) :
    evalSubst (wordSubst T behL (List.replicate n y).flatten retR) vals =
      (evalSubst (wordSubst T behL y retR))^[n] vals := by
  have hR_rep : ∀ k,
      List.foldl T.rightDFA.step retR (List.replicate k y).flatten.reverse = retR := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.reverse_append, List.foldl_append, ih, hR]
  induction n generalizing vals with
  | zero => simp [wordSubst, evalSubst_id]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, wordSubst_append, hL, hR_rep n,
      evalSubst_comp, ih, Function.iterate_succ_apply]

/-- Final symbolic output word combining all active registers at the right end of `w`. -/
@[expose] def finalWord [Fintype Q] (T : TwoWayDFT Q Γ Δ) (behL : TwoWayDFT.LeftBehavior Q) :
    List (Δ ⊕ Option Q) :=
  (activeRegs behL T.rightDFA.start).map .inr

theorem finalWord_eq [Fintype Q] (T : TwoWayDFT Q Γ Δ) (behL : TwoWayDFT.LeftBehavior Q) :
    finalWord T behL = (activeRegs behL T.rightDFA.start).map .inr := rfl

private def entryCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) (hb : bound ≤ w.length) :
    Option Q → Q × Fin (w.length + 2)
  | none => (T.start, 0)
  | some q => (q, ⟨bound, by omega⟩)

private theorem runAux_sublist_of_traceCfg (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome →
      (∀ j < m, T.runAux w j c = none) →
      ∀ d ∈ T.traceCfg w m c,
        ∃ m' ≤ m, (T.runAux w m' d).isSome ∧ (∀ j < m', T.runAux w j d = none) ∧
          (T.traceCfg w m' d).Sublist (T.traceCfg w m c) := by
  intro m
  induction m with
  | zero => intro c hm; simp [TwoWayDFT.runAux_zero] at hm
  | succ m ih =>
    intro c hm hmin d hd
    cases hn : T.nextCfg w c with
    | none =>
      simp only [TwoWayDFT.traceCfg_succ, hn, List.mem_singleton] at hd; subst hd
      exact ⟨m + 1, le_refl _, hm, hmin, List.Sublist.refl _⟩
    | some c₁ =>
      simp only [TwoWayDFT.traceCfg_succ, hn, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact ⟨m + 1, le_refl _, hm, hmin, List.Sublist.refl _⟩
      · obtain ⟨out, hst⟩ := nextCfg_eq_some_iff.1 hn
        have hm' : (T.runAux w m c₁).isSome := by
          simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hm; exact hm
        have hmin' : ∀ j < m, T.runAux w j c₁ = none := by
          intro j hj; have := hmin (j + 1) (by omega)
          simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
        obtain ⟨m', hm'le, hr', hminr', hsub⟩ := ih c₁ hm' hmin' d hd'
        refine ⟨m', by omega, hr', hminr', ?_⟩
        rw [TwoWayDFT.traceCfg_succ, hn]
        exact List.Sublist.cons c hsub

private theorem traceCfg_unique_of_minimal (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {m₁ m₂ : ℕ} {c : Q × Fin (w.length + 2)}
    (h₁ : (T.runAux w m₁ c).isSome) (hmin₁ : ∀ j < m₁, T.runAux w j c = none)
    (h₂ : (T.runAux w m₂ c).isSome) (hmin₂ : ∀ j < m₂, T.runAux w j c = none) :
    m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmin₂ m₁ hlt; rw [this] at h₁; cases h₁
  · have := hmin₁ m₂ hgt; rw [this] at h₂; cases h₂

private noncomputable def cutSeg (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (bound : ℕ) (hb : bound ≤ w.length) (r : Option Q) : List (Q × Fin (w.length + 2)) := by
  classical
  let c := entryCfg T w bound hb r
  exact if h : ∃ m, (T.runAux w m c).isSome then
    prefixTrace T w bound (Nat.find h) c
  else []

private theorem cutSeg_eq (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (bound : ℕ) (hb : bound ≤ w.length) (r : Option Q) {m : ℕ}
    (hm : (T.runAux w m (entryCfg T w bound hb r)).isSome)
    (hmin : ∀ j < m, T.runAux w j (entryCfg T w bound hb r) = none) :
    cutSeg T w bound hb r = prefixTrace T w bound m (entryCfg T w bound hb r) := by
  classical
  have hex : ∃ k, (T.runAux w k (entryCfg T w bound hb r)).isSome := ⟨m, hm⟩
  simp only [cutSeg, hex, ↓reduceDIte]
  have hfind_eq : Nat.find hex = m :=
    traceCfg_unique_of_minimal T w (Nat.find_spec hex) (fun j hj => by
      have hns := Nat.find_min hex hj
      cases hr : T.runAux w j (entryCfg T w bound hb r) with
      | none => rfl | some _ => simp [hr] at hns) hm hmin
  rw [hfind_eq]

private noncomputable def cutOut (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (bound : ℕ) (hb : bound ≤ w.length) (r : Option Q) : List Δ :=
  (cutSeg T w bound hb r).flatMap fun d => (T.stepOut w d).map Prod.fst

private theorem activeRegs_decompose [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} (hk : (T.runAux w k (T.start, 0)).isSome)
    (hmin : ∀ j < k, T.runAux w j (T.start, 0) = none)
    (bound : ℕ) (hb : bound ≤ w.length) :
    let act := activeRegs (T.leftDFA.run (w.take bound)) (T.rightDFA.run (w.drop bound).reverse)
    (T.traceCfg w k (T.start, 0)).filter (fun d => decide (d.2.1 ≤ bound)) =
      act.flatMap (cutSeg T w bound hb) ∧
    act.Nodup ∧
    ∀ r ∈ act, ∃ m ≤ k, (T.runAux w m (entryCfg T w bound hb r)).isSome ∧
      (∀ j < m, T.runAux w j (entryCfg T w bound hb r) = none) ∧
      (cutSeg T w bound hb r).Sublist (T.traceCfg w k (T.start, 0)) := by
  classical
  set behL := T.leftDFA.run (w.take bound)
  set retR := T.rightDFA.run (w.drop bound).reverse
  have htr_nd : (T.traceCfg w k (T.start, 0)).Nodup := (T.traceCfg_nodup_of_minimal w hk hmin).1
  have hspecL := T.leftDFA_run_spec w hb
  have hspecR := T.rightDFA_run_spec w hb
  have hunfold : ∀ (m : ℕ) (q : Q) (n : ℕ),
      (T.runAux w m (q, ⟨bound, by omega⟩)).isSome →
      (∀ j < m, T.runAux w j (q, ⟨bound, by omega⟩) = none) →
      (T.traceCfg w m (q, ⟨bound, by omega⟩)).Sublist (T.traceCfg w k (T.start, 0)) →
      ((T.traceCfg w m (q, ⟨bound, by omega⟩)).filter (fun d => decide (d.2.1 = bound))).length ≤
        n →
      let qs := TwoWayDFT.unfoldOpt (fun p => (behL.2 p).bind retR) n (some q)
      (T.traceCfg w m (q, ⟨bound, by omega⟩)).filter (fun d => decide (d.2.1 ≤ bound)) =
        (qs.map some).flatMap (cutSeg T w bound hb) ∧
      qs.Nodup ∧
      (∀ p ∈ qs, (p, ⟨bound, by omega⟩) ∈ T.traceCfg w m (q, ⟨bound, by omega⟩)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro q n hm hminm hsub hlen
      have hnd_m : (T.traceCfg w m (q, ⟨bound, by omega⟩)).Nodup := htr_nd.sublist hsub
      obtain ⟨hseg_le, hseg_head, hsplit⟩ :=
        trace_split_le T w bound hb m (q, ⟨bound, by omega⟩) (le_refl bound) hm hminm
      have hq_mem_seg : (q, ⟨bound, by omega⟩) ∈
          prefixTrace T w bound m (q, ⟨bound, by omega⟩) :=
        List.mem_of_head? hseg_head
      have hnpos : 0 < n := by
        have hq_mem_tr : (q, ⟨bound, by omega⟩) ∈ T.traceCfg w m (q, ⟨bound, by omega⟩) := by
          cases he : T.exitRight w bound m (q, ⟨bound, by omega⟩) with
          | none => rw [he] at hsplit; rw [hsplit]; exact hq_mem_seg
          | some q' =>
            rw [he] at hsplit; rcases hsplit with ⟨_, _, _, _, htr'⟩
            rw [htr']; exact List.mem_append_left _ hq_mem_seg
        have hmem_f : (q, ⟨bound, by omega⟩) ∈
            (T.traceCfg w m (q, ⟨bound, by omega⟩)).filter (fun d => decide (d.2.1 = bound)) :=
          List.mem_filter.2 ⟨hq_mem_tr, by simp⟩
        have := List.length_pos_of_mem hmem_f; omega
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hcut_q : cutSeg T w bound hb (some q) =
          prefixTrace T w bound m (q, ⟨bound, by omega⟩) :=
        cutSeg_eq T w bound hb (some q) hm hminm
      have hretL_eq : behL.2 q = T.exitRight w bound m (q, ⟨bound, by omega⟩) := by
        cases h1 : behL.2 q with
        | none =>
          cases h2 : T.exitRight w bound m (q, ⟨bound, by omega⟩) with
          | none => rfl
          | some q' =>
            have := (hspecL.1 q q').2 ⟨m, h2⟩; rw [h1] at this; cases this
        | some q' =>
          obtain ⟨k₁, hk₁⟩ := (hspecL.1 q q').1 h1
          exact (exitRight_of_runAux hm hk₁).symm
      cases heL : T.exitRight w bound m (q, ⟨bound, by omega⟩) with
      | none =>
        rw [heL] at hsplit hretL_eq; dsimp only
        simp only [TwoWayDFT.unfoldOpt_succ_some, hretL_eq, Option.bind_none, unfoldOpt_none,
          List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨?_, List.nodup_singleton q, fun p hp => ?_⟩
        · rw [hsplit, hcut_q, filter_le_of_all_le (fun d hd => by simp [hseg_le d hd])]
        · simp only [List.mem_singleton] at hp; subst hp; rw [hsplit]; exact hq_mem_seg
      | some q₁ =>
        rw [heL] at hsplit hretL_eq
        rcases hsplit with ⟨m₁, hm₁lt, hm₁, hmin₁, htr₁⟩
        have hsplitR := trace_split_gt T w bound hb m₁ (q₁, ⟨bound + 1, by omega⟩) (le_refl _)
          hm₁ hmin₁
        have hretR_eq : retR q₁ = T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) := by
          cases h1 : retR q₁ with
          | none =>
            cases h2 : T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) with
            | none => rfl
            | some q₂ =>
              have := (hspecR q₁ q₂).2 ⟨m₁, h2⟩
              dsimp only [retR] at h1; rw [h1] at this; cases this
          | some q₂ =>
            obtain ⟨k₁, hk₁⟩ := (hspecR q₁ q₂).1 h1
            exact (exitLeft_of_runAux hm₁ hk₁).symm
        cases heR : T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) with
        | none =>
          rw [heR] at hsplitR hretR_eq; dsimp only
          simp only [TwoWayDFT.unfoldOpt_succ_some, hretL_eq, Option.bind_some, hretR_eq,
            unfoldOpt_none, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          refine ⟨?_, List.nodup_singleton q, fun p hp => ?_⟩
          · rw [htr₁, List.filter_append, hcut_q,
              filter_le_of_all_le (fun d hd => by simp [hseg_le d hd]),
              filter_le_of_all_false (fun d hd => by
                have := hsplitR d hd; simp [show ¬(d.2.1 ≤ bound) by omega]),
              List.append_nil]
          · simp only [List.mem_singleton] at hp; subst hp
            rw [htr₁]; exact List.mem_append_left _ hq_mem_seg
        | some q₂ =>
          rw [heR] at hsplitR hretR_eq
          rcases hsplitR with ⟨m₂, segR, hm₂lt, hsegR, hm₂, hmin₂, htr₂⟩
          have htr_all : T.traceCfg w m (q, ⟨bound, by omega⟩) =
              prefixTrace T w bound m (q, ⟨bound, by omega⟩) ++
                segR ++ T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩) := by
            rw [htr₁, htr₂, List.append_assoc]
          have hsub₂ : (T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).Sublist
              (T.traceCfg w k (T.start, 0)) := by
            refine List.Sublist.trans ?_ hsub
            rw [htr_all]; exact List.sublist_append_right _ _
          have hlen₂ : ((T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).filter
              (fun d => decide (d.2.1 = bound))).length ≤ n' := by
            have hf : (T.traceCfg w m (q, ⟨bound, by omega⟩)).filter
                (fun d => decide (d.2.1 = bound)) =
                (prefixTrace T w bound m (q, ⟨bound, by omega⟩)).filter
                  (fun d => decide (d.2.1 = bound)) ++
                (segR.filter (fun d => decide (d.2.1 = bound))) ++
                (T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).filter
                  (fun d => decide (d.2.1 = bound)) := by
              rw [htr_all, List.filter_append, List.filter_append]
            have hpos1 : 0 < ((prefixTrace T w bound m (q, ⟨bound, by omega⟩)).filter
                (fun d => decide (d.2.1 = bound))).length :=
              List.length_pos_of_mem (List.mem_filter.2 ⟨hq_mem_seg, by simp⟩)
            rw [hf, List.length_append, List.length_append] at hlen; omega
          obtain ⟨ih_flt, ih_nd, ih_mem⟩ := ihm m₂ (by omega) q₂ n' hm₂ hmin₂ hsub₂ hlen₂
          simp only [TwoWayDFT.unfoldOpt_succ_some, hretL_eq, Option.bind_some, hretR_eq,
            List.map_cons, List.flatMap_cons]
          refine ⟨?_, List.nodup_cons.2 ⟨fun hq_in => ?_, ih_nd⟩, fun p hp => ?_⟩
          · rw [htr_all, List.filter_append, List.filter_append, hcut_q,
              filter_le_of_all_le (fun d hd => by simp [hseg_le d hd]),
              filter_le_of_all_false (fun d hd => by
                have := hsegR d hd; simp [show ¬(d.2.1 ≤ bound) by omega]),
              List.append_nil, ih_flt]
          · have hmem₂ := ih_mem q hq_in
            rw [htr_all, List.nodup_append] at hnd_m
            exact hnd_m.2.2 (q, ⟨bound, by omega⟩) (List.mem_append_left _ hq_mem_seg)
              (q, ⟨bound, by omega⟩) hmem₂ rfl
          · simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · rw [htr_all]; exact List.mem_append_left _ (List.mem_append_left _ hq_mem_seg)
            · rw [htr_all]; exact List.mem_append_right _ (ih_mem p hp')
  obtain ⟨hseg0_le, _, hsplit0⟩ :=
    trace_split_le T w bound hb k (T.start, 0) (Nat.zero_le _) hk hmin
  have hcut0 : cutSeg T w bound hb none = prefixTrace T w bound k (T.start, 0) :=
    cutSeg_eq T w bound hb none hk hmin
  have hent_eq : behL.1 = T.exitRight w bound k (T.start, 0) := by
    cases h1 : behL.1 with
    | none =>
      cases h2 : T.exitRight w bound k (T.start, 0) with
      | none => rfl
      | some q' => have := (hspecL.2 q').2 ⟨k, h2⟩; rw [h1] at this; cases this
    | some q' =>
      obtain ⟨k₁, hk₁⟩ := (hspecL.2 q').1 h1
      exact (exitRight_of_runAux hk hk₁).symm
  have hmain_eq : (T.traceCfg w k (T.start, 0)).filter (fun d => decide (d.2.1 ≤ bound)) =
      (activeRegs behL retR).flatMap (cutSeg T w bound hb) ∧
      (activeRegs behL retR).Nodup ∧
      ∀ r ∈ activeRegs behL retR, entryCfg T w bound hb r ∈ T.traceCfg w k (T.start, 0) := by
    cases he0 : T.exitRight w bound k (T.start, 0) with
    | none =>
      rw [he0] at hsplit0 hent_eq
      simp only [activeRegs, hent_eq, Option.bind_none, unfoldOpt_none, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨?_, List.nodup_singleton none, fun r hr => ?_⟩
      · rw [hsplit0, hcut0, filter_le_of_all_le (fun d hd => by simp [hseg0_le d hd])]
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hsplit0]; exact List.mem_of_head? (trace_split_le T w bound hb k (T.start, 0)
          (Nat.zero_le _) hk hmin).2.1
    | some q₁ =>
      rw [he0] at hsplit0 hent_eq
      rcases hsplit0 with ⟨m₁, hm₁lt, hm₁, hmin₁, htr₁⟩
      have hsplitR := trace_split_gt T w bound hb m₁ (q₁, ⟨bound + 1, by omega⟩) (le_refl _)
        hm₁ hmin₁
      have hretR_eq : retR q₁ = T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) := by
        cases h1 : retR q₁ with
        | none =>
          cases h2 : T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) with
          | none => rfl
          | some q₂ =>
            have := (hspecR q₁ q₂).2 ⟨m₁, h2⟩; dsimp only [retR] at h1; rw [h1] at this; cases this
        | some q₂ =>
          obtain ⟨k₁, hk₁⟩ := (hspecR q₁ q₂).1 h1
          exact (exitLeft_of_runAux hm₁ hk₁).symm
      cases heR : T.exitLeft w (bound + 1) m₁ (q₁, ⟨bound + 1, by omega⟩) with
      | none =>
        rw [heR] at hsplitR hretR_eq
        simp only [activeRegs, hent_eq, Option.bind_some, hretR_eq, unfoldOpt_none,
          List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine ⟨?_, List.nodup_singleton none, fun r hr => ?_⟩
        · rw [htr₁, List.filter_append, hcut0,
            filter_le_of_all_le (fun d hd => by simp [hseg0_le d hd]),
            filter_le_of_all_false (fun d hd => by
              have := hsplitR d hd; simp [show ¬(d.2.1 ≤ bound) by omega]),
            List.append_nil]
        · simp only [List.mem_singleton] at hr; subst hr
          rw [htr₁]; exact List.mem_append_left _ (List.mem_of_head? (trace_split_le T w bound hb
            k (T.start, 0) (Nat.zero_le _) hk hmin).2.1)
      | some q₂ =>
        rw [heR] at hsplitR hretR_eq
        rcases hsplitR with ⟨m₂, segR, hm₂lt, hsegR, hm₂, hmin₂, htr₂⟩
        have htr_all : T.traceCfg w k (T.start, 0) =
            prefixTrace T w bound k (T.start, 0) ++
              segR ++ T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩) := by
          rw [htr₁, htr₂, List.append_assoc]
        have hsub₂ : (T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).Sublist
            (T.traceCfg w k (T.start, 0)) := by
          rw [htr_all]; exact List.sublist_append_right _ _
        have hcard_le : ((T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).filter
            (fun d => decide (d.2.1 = bound))).length ≤ Fintype.card Q := by
          let L := (T.traceCfg w m₂ (q₂, ⟨bound, by omega⟩)).filter
            (fun d => decide (d.2.1 = bound))
          have hndL : (L.map Prod.fst).Nodup := by
            have hnd' : L.Nodup := (htr_nd.sublist hsub₂).filter _
            rw [List.nodup_map_iff_inj_on hnd']
            intro a ha b hb' hab
            have ha' := (List.mem_filter.1 ha).2
            have hb'' := (List.mem_filter.1 hb').2
            exact Prod.ext hab (Fin.ext (by simp at ha' hb''; omega))
          simpa [L] using hndL.length_le_card
        obtain ⟨ih_flt, ih_nd, ih_mem⟩ := hunfold m₂ q₂ (Fintype.card Q) hm₂ hmin₂ hsub₂ hcard_le
        simp only [activeRegs, hent_eq, Option.bind_some, hretR_eq, List.flatMap_cons]
        refine ⟨?_, List.nodup_cons.2 ⟨by simp, ih_nd.map (fun _ _ h => Option.some.inj h)⟩,
          fun r hr => ?_⟩
        · rw [htr_all, List.filter_append, List.filter_append, hcut0,
            filter_le_of_all_le (fun d hd => by simp [hseg0_le d hd]),
            filter_le_of_all_false (fun d hd => by
              have := hsegR d hd; simp [show ¬(d.2.1 ≤ bound) by omega]),
            List.append_nil, ih_flt]
        · simp only [List.mem_cons, List.mem_map] at hr
          rcases hr with rfl | ⟨p, hp, rfl⟩
          · rw [htr_all]; exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_of_head? (trace_split_le T w bound hb k (T.start, 0)
                (Nat.zero_le _) hk hmin).2.1))
          · exact hsub₂.subset (ih_mem p hp)
  refine ⟨hmain_eq.1, hmain_eq.2.1, fun r hr => ?_⟩
  obtain ⟨m', hm'le, hr', hminr', hsub'⟩ :=
    runAux_sublist_of_traceCfg T w k (T.start, 0) hk hmin _ (hmain_eq.2.2 r hr)
  refine ⟨m', hm'le, hr', hminr', ?_⟩
  rw [cutSeg_eq T w bound hb r hr' hminr']
  have hc_le : (entryCfg T w bound hb r).2.1 ≤ bound := by
    cases r with | none => simp [entryCfg] | some _ => simp [entryCfg]
  have hsp := (trace_split_le T w bound hb m' (entryCfg T w bound hb r) hc_le hr' hminr').2.2
  cases he : T.exitRight w bound m' (entryCfg T w bound hb r) with
  | none => rw [he] at hsp; rw [← hsp]; exact hsub'
  | some q' =>
    rw [he] at hsp; rcases hsp with ⟨_, _, _, _, htr'⟩
    exact List.Sublist.trans (by rw [htr']; exact List.sublist_append_left _ _) hsub'

private theorem symWordAux_spec [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {m : ℕ} (hm : m < w.length) (_hnd_tr : ∀ k' c, (T.runAux w k' c).isSome →
      (∀ j < k', T.runAux w j c = none) → (T.traceCfg w k' c).Nodup) :
    ∀ (n k' : ℕ) (q : Q),
      (T.runAux w k' (q, ⟨m + 1, by omega⟩)).isSome →
      (∀ j < k', T.runAux w j (q, ⟨m + 1, by omega⟩) = none) →
      ((prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).filter
        (fun d => decide (d.2.1 = m + 1))).length ≤ n →
      let sw := symWordAux T (T.leftDFA.run (w.take m)).2 w[m] n q
      ((sw.filterMap (Sum.elim (fun _ => none) some)).map
        (entryCfg T w m (by omega))).Sublist
        (prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)) ∧
      evalSymWord sw (cutOut T w m (by omega)) =
        (prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).flatMap
          fun d => (T.stepOut w d).map Prod.fst := by
  intro n
  induction n with
  | zero =>
    intro k' q hk' hmin' hlen
    have hhead := (trace_split_le T w (m + 1) (by omega) k' (q, ⟨m + 1, by omega⟩)
      (le_refl _) hk' hmin').2.1
    have hmem : (q, ⟨m + 1, by omega⟩) ∈
        (prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).filter
          (fun d => decide (d.2.1 = m + 1)) :=
      List.mem_filter.2 ⟨List.mem_of_head? hhead, by simp⟩
    have := List.length_pos_of_mem hmem; omega
  | succ n ih =>
    intro k' q hk' hmin' hlen
    cases k' with
    | zero => simp [TwoWayDFT.runAux_zero] at hk'
    | succ k' =>
      let j : Fin w.length := ⟨m, hm⟩
      have hso : (T.stepOut w (q, ⟨j.1 + 1, by omega⟩)).map Prod.fst =
          match T.deltaSym q w[j] with | .halt => [] | .step _ _ out => out := by
        simp only [TwoWayDFT.stepOut_eq, T.stepCfg_sym]
        cases T.deltaSym q w[j] with
        | halt => rfl
        | step _ dir out =>
          dsimp only
          cases dir with
          | left =>
            rw [movePos_left_of_pos (show 0 < (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
            simp [List.map_map, Function.comp_def]
          | stay => rw [movePos_stay]; simp [List.map_map, Function.comp_def]
          | right =>
            rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
              w.length + 2 by simp [j]; omega)]
            simp [List.map_map, Function.comp_def]
      have hnc := T.nextCfg_sym w q j
      simp only [symWordAux]
      cases hds : T.deltaSym q w[j] with
      | halt =>
        have hnc' : T.nextCfg w (q, ⟨m + 1, by omega⟩) = none := by
          change T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) = none; rw [hnc, hds]
        simp only [j] at hso hds; rw [hds] at hso
        simp [prefixTrace, hnc', hso, evalSymWord_eq_flatMap]
      | step q₁ dir out =>
        simp only [j] at hso hds; rw [hds] at hso
        cases dir with
        | right =>
          have hnc' : T.nextCfg w (q, ⟨m + 1, by omega⟩) = some (q₁, ⟨m + 2, by omega⟩) := by
            change T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) = _
            rw [hnc, show T.deltaSym q w[j] = .step q₁ .right out from hds]; dsimp only
            rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
              w.length + 2 by simp [j]; omega)]; rfl
          simp only [prefixTrace, hnc', ↓reduceIte, filterMap_map_inl, List.map_nil,
            evalSymWord_map_inl, List.flatMap_cons, List.flatMap_nil, List.append_nil, hso]
          exact ⟨List.nil_sublist _, trivial⟩
        | stay =>
          dsimp only
          have hst : T.stepCfg w (q, ⟨m + 1, by omega⟩) =
              some (q₁, ⟨m + 1, by omega⟩, out.map (·, j)) := by
            change T.stepCfg w (q, ⟨j.1 + 1, by omega⟩) = _
            rw [T.stepCfg_sym, show T.deltaSym q w[j] = .step q₁ .stay out from hds]; dsimp only
            rw [movePos_stay]; rfl
          have hnc' : T.nextCfg w (q, ⟨m + 1, by omega⟩) = some (q₁, ⟨m + 1, by omega⟩) := by
            simp [TwoWayDFT.nextCfg_eq, hst]
          have hk₁ : (T.runAux w k' (q₁, ⟨m + 1, by omega⟩)).isSome := by
            simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hk'; exact hk'
          have hmin₁ : ∀ i < k', T.runAux w i (q₁, ⟨m + 1, by omega⟩) = none := by
            intro i hi; have := hmin' (i + 1) (by omega)
            simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
          have hpt : prefixTrace T w (m + 1) (k' + 1) (q, ⟨m + 1, by omega⟩) =
              (q, ⟨m + 1, by omega⟩) :: prefixTrace T w (m + 1) k' (q₁, ⟨m + 1, by omega⟩) := by
            simp [prefixTrace, hnc']
          have hlen₁ : ((prefixTrace T w (m + 1) k' (q₁, ⟨m + 1, by omega⟩)).filter
              (fun d => decide (d.2.1 = m + 1))).length ≤ n := by
            rw [hpt, List.filter_cons] at hlen; simp at hlen; omega
          obtain ⟨ih_sub, ih_ev⟩ := ih k' q₁ hk₁ hmin₁ hlen₁
          rw [hpt]
          refine ⟨?_, ?_⟩
          · rw [List.filterMap_append, filterMap_map_inl, List.nil_append]
            exact List.Sublist.cons _ ih_sub
          · rw [evalSymWord_eq_flatMap, List.flatMap_append]
            change evalSymWord (out.map (Sum.inl (β := Option Q))) (cutOut T w m (by omega)) ++
                evalSymWord _ (cutOut T w m (by omega)) = _
            rw [evalSymWord_map_inl, ih_ev, List.flatMap_cons, hso]
        | left =>
          dsimp only
          have hst : T.stepCfg w (q, ⟨m + 1, by omega⟩) =
              some (q₁, ⟨m, by omega⟩, out.map (·, j)) := by
            change T.stepCfg w (q, ⟨j.1 + 1, by omega⟩) = _
            rw [T.stepCfg_sym, show T.deltaSym q w[j] = .step q₁ .left out from hds]; dsimp only
            rw [movePos_left_of_pos (show 0 < (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
            simp [j]
          have hnc' : T.nextCfg w (q, ⟨m + 1, by omega⟩) = some (q₁, ⟨m, by omega⟩) := by
            simp [TwoWayDFT.nextCfg_eq, hst]
          have hk₁ : (T.runAux w k' (q₁, ⟨m, by omega⟩)).isSome := by
            simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hk'; exact hk'
          have hmin₁ : ∀ i < k', T.runAux w i (q₁, ⟨m, by omega⟩) = none := by
            intro i hi; have := hmin' (i + 1) (by omega)
            simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
          have hpt : prefixTrace T w (m + 1) (k' + 1) (q, ⟨m + 1, by omega⟩) =
              (q, ⟨m + 1, by omega⟩) :: prefixTrace T w (m + 1) k' (q₁, ⟨m, by omega⟩) := by
            simp [prefixTrace, hnc', show m ≠ m + 1 + 1 by omega]
          have hcut_q₁ : cutSeg T w m (by omega) (some q₁) =
              prefixTrace T w m k' (q₁, ⟨m, by omega⟩) :=
            cutSeg_eq T w m (by omega) (some q₁) hk₁ hmin₁
          have hretL_eq : (T.leftDFA.run (w.take m)).2 q₁ =
              T.exitRight w m k' (q₁, ⟨m, by omega⟩) := by
            have hsp := (T.leftDFA_run_spec w (show m ≤ w.length by omega)).1
            cases h1 : (T.leftDFA.run (w.take m)).2 q₁ with
            | none =>
              cases h2 : T.exitRight w m k' (q₁, ⟨m, by omega⟩) with
              | none => rfl
              | some q₂ => have := (hsp q₁ q₂).2 ⟨k', h2⟩; rw [h1] at this; cases this
            | some q₂ =>
              obtain ⟨k₂, hk₂⟩ := (hsp q₁ q₂).1 h1
              exact (exitRight_of_runAux hk₁ hk₂).symm
          have hsp_q₁ := prefixTrace_split_succ T w hm k' (q₁, ⟨m, by omega⟩) (le_refl m) hk₁ hmin₁
          have hhead_q₁ : (q₁, ⟨m, by omega⟩) ∈ prefixTrace T w m k' (q₁, ⟨m, by omega⟩) :=
            List.mem_of_head? (trace_split_le T w m (by omega) k' (q₁, ⟨m, by omega⟩)
              (le_refl m) hk₁ hmin₁).2.1
          rw [hretL_eq]
          cases he : T.exitRight w m k' (q₁, ⟨m, by omega⟩) with
          | none =>
            rw [he] at hsp_q₁; rw [hpt, hsp_q₁]
            refine ⟨?_, ?_⟩
            · simp only [List.append_nil, List.filterMap_append, filterMap_map_inl, List.nil_append,
                List.filterMap_cons, Sum.elim_inr, List.filterMap_nil, List.map_cons, List.map_nil]
              exact List.Sublist.cons _ (List.singleton_sublist.2 hhead_q₁)
            · simp only [List.append_nil]
              rw [evalSymWord_eq_flatMap, List.flatMap_append]
              change evalSymWord (out.map (Sum.inl (β := Option Q))) (cutOut T w m (by omega)) ++
                  evalSymWord [.inr (some q₁)] (cutOut T w m (by omega)) = _
              rw [evalSymWord_map_inl, evalSymWord_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.flatMap_cons, hso]; dsimp only [cutOut]; rw [hcut_q₁]
          | some q₂ =>
            rw [he] at hsp_q₁
            rcases hsp_q₁ with ⟨k₂, hk₂lt, hk₂, hmin₂, hpe⟩
            have hlen₂ : ((prefixTrace T w (m + 1) k₂ (q₂, ⟨m + 1, by omega⟩)).filter
                (fun d => decide (d.2.1 = m + 1))).length ≤ n := by
              rw [hpt, hpe, List.filter_cons, List.filter_append] at hlen
              simp only [decide_true, ↓reduceIte, List.length_cons, List.length_append] at hlen
              omega
            obtain ⟨ih_sub, ih_ev⟩ := ih k₂ q₂ hk₂ hmin₂ hlen₂
            rw [hpt, hpe]
            refine ⟨?_, ?_⟩
            · simp only [List.filterMap_append, filterMap_map_inl, List.nil_append,
                List.filterMap_cons, Sum.elim_inr, List.filterMap_nil, List.cons_append,
                List.map_cons]
              exact List.Sublist.cons _ (List.Sublist.append
                (List.singleton_sublist.2 hhead_q₁) ih_sub)
            · rw [evalSymWord_eq_flatMap, List.flatMap_append, List.flatMap_append]
              change evalSymWord (out.map (Sum.inl (β := Option Q))) (cutOut T w m (by omega)) ++
                  evalSymWord [.inr (some q₁)] (cutOut T w m (by omega)) ++
                  evalSymWord _ (cutOut T w m (by omega)) = _
              rw [evalSymWord_map_inl, evalSymWord_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, ih_ev, List.flatMap_cons, List.flatMap_append, hso]
              dsimp only [cutOut]; rw [hcut_q₁, List.append_assoc]

/-- Active registers at the end of a total 2DFT's run on any word have no duplicates. -/
theorem activeRegs_nodup_of_total [Fintype Q] (T : TwoWayDFT Q Γ Δ) (htot : T.IsTotal)
    (w : List Γ) : (activeRegs (T.leftDFA.run w) T.rightDFA.start).Nodup := by
  obtain ⟨k0, hk0, hmin0⟩ := T.exists_minimal_fuel w (htot w)
  have hdec := (activeRegs_decompose T w hk0 hmin0 w.length (le_refl _)).2.1
  simpa using hdec

/-- Evaluating `wordSubst` followed by `finalWord` reproduces `TwoWayDFT.eval w`. -/
theorem eval_eq_wordSubst [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ)
    (htot : T.IsTotal) (w : List Γ) :
    evalSymWord (finalWord T (T.leftDFA.run w))
      (evalSubst (wordSubst T T.leftDFA.start w T.rightDFA.start) (fun _ => [])) = T.eval w := by
  classical
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w (htot w)
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  have htr_nd := (T.traceCfg_nodup_of_minimal w hk hmin).1
  have hnd_all : ∀ k' c, (T.runAux w k' c).isSome →
      (∀ j < k', T.runAux w j c = none) → (T.traceCfg w k' c).Nodup :=
    fun k' c hc hmc => (T.traceCfg_nodup_of_minimal w hc hmc).1
  have hpref : ∀ (m : ℕ) (hm : m ≤ w.length),
      ∀ r ∈ activeRegs (T.leftDFA.run (w.take m)) (T.rightDFA.run (w.drop m).reverse),
        evalSubst (wordSubst T T.leftDFA.start (w.take m) (T.rightDFA.run (w.drop m).reverse))
          (fun _ => []) r = cutOut T w m hm r := by
    intro m
    induction m with
    | zero =>
      intro _ r _
      change evalSubst idSubst (fun _ => []) r = cutOut T w 0 (Nat.zero_le _) r
      rw [evalSubst_id]
      symm
      rw [cutOut, List.flatMap_eq_nil_iff]
      intro d hd
      have hd0 : d.2.1 ≤ 0 := by
        classical
        dsimp only [cutSeg] at hd
        split_ifs at hd with hex
        · have hminf : ∀ j < Nat.find hex,
              T.runAux w j (entryCfg T w 0 (Nat.zero_le _) r) = none := by
            intro j hj; have hns := Nat.find_min hex hj
            cases hr' : T.runAux w j (entryCfg T w 0 (Nat.zero_le _) r) with
            | none => rfl | some _ => simp [hr'] at hns
          have hc0 : (entryCfg T w 0 (Nat.zero_le _) r).2.1 ≤ 0 := by
            cases r <;> simp [entryCfg]
          exact (trace_split_le T w 0 (Nat.zero_le _) (Nat.find hex) _ hc0
            (Nat.find_spec hex) hminf).1 d hd
        · cases hd
      have hd_eq : d.2 = 0 := Fin.ext (by change d.2.1 = 0; omega)
      have hdeq : d = (d.1, 0) := Prod.ext rfl hd_eq
      rw [hdeq]; simp only [TwoWayDFT.stepOut_eq, T.stepCfg_left]
      cases T.deltaLeft d.1 with
      | halt => rfl
      | step _ dir => dsimp only; cases movePos (0 : Fin (w.length + 2)) dir <;> rfl
    | succ m ihm =>
      intro hm
      have hmlt : m < w.length := by omega
      have htake : w.take (m + 1) = w.take m ++ [w[m]] := list_take_succ_eq w hmlt
      have hdrop : (w.drop m).reverse = (w.drop (m + 1)).reverse ++ [w[m]] := by
        rw [← List.cons_getElem_drop_succ (h := hmlt), List.reverse_cons]
      set behL := T.leftDFA.run (w.take m)
      set behL' := T.leftDFA.run (w.take (m + 1))
      set retR := T.rightDFA.run (w.drop m).reverse
      set retR' := T.rightDFA.run (w.drop (m + 1)).reverse
      have hbehL' : behL' = T.leftDFA.step behL w[m] := by
        simp only [behL', behL, htake, SimpleDFA.run_append_singleton]
      have hretR : retR = T.rightDFA.step retR' w[m] := by
        simp only [retR, retR', hdrop, SimpleDFA.run_append_singleton]
      obtain ⟨hflt', hnd_act', hact'⟩ := activeRegs_decompose T w hk hmin (m + 1) hm
      have hsub_and_ev : ∀ r ∈ activeRegs behL' retR',
          ((substSkel (stepSubst T behL w[m] retR') r).map (entryCfg T w m (by omega))).Sublist
            (cutSeg T w (m + 1) hm r) ∧
          evalSymWord (stepSubst T behL w[m] retR' r) (cutOut T w m (by omega)) =
            cutOut T w (m + 1) hm r := by
        intro r hr
        obtain ⟨mr, _, hmr, hminr, hsubr⟩ := hact' r hr
        have hcut_r : cutSeg T w (m + 1) hm r =
            prefixTrace T w (m + 1) mr (entryCfg T w (m + 1) hm r) :=
          cutSeg_eq T w (m + 1) hm r hmr hminr
        have hcard_bound : ∀ (k' : ℕ) (q : Q),
            (T.runAux w k' (q, ⟨m + 1, by omega⟩)).isSome →
            (∀ j < k', T.runAux w j (q, ⟨m + 1, by omega⟩) = none) →
            ((prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).filter
              (fun d => decide (d.2.1 = m + 1))).length ≤ Fintype.card Q := by
          intro k' q hk' hmin'
          have hnd_pt : (prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).Nodup := by
            have hsp := (trace_split_le T w (m + 1) hm k' (q, ⟨m + 1, by omega⟩) (le_refl _)
              hk' hmin').2.2
            cases he : T.exitRight w (m + 1) k' (q, ⟨m + 1, by omega⟩) with
            | none => rw [he] at hsp; rw [← hsp]; exact hnd_all k' _ hk' hmin'
            | some q' =>
              rw [he] at hsp; rcases hsp with ⟨_, _, _, _, htr'⟩
              exact (hnd_all k' _ hk' hmin').sublist
                (by rw [htr']; exact List.sublist_append_left _ _)
          let L := (prefixTrace T w (m + 1) k' (q, ⟨m + 1, by omega⟩)).filter
            (fun d => decide (d.2.1 = m + 1))
          have hndL : (L.map Prod.fst).Nodup := by
            rw [List.nodup_map_iff_inj_on (hnd_pt.filter _)]
            intro a ha b hb' hab
            have ha' := (List.mem_filter.1 ha).2; have hb'' := (List.mem_filter.1 hb').2
            exact Prod.ext hab (Fin.ext (by simp at ha' hb''; omega))
          simpa [L] using hndL.length_le_card
        cases r with
        | some q =>
          have hstep_q : stepSubst T behL w[m] retR' (some q) = symWord T behL.2 w[m] q := by
            simp only [stepSubst, ← hbehL', hr, ↓reduceIte]
          rw [substSkel_eq_elim, hstep_q, hcut_r]
          have hsp := symWordAux_spec T w hmlt hnd_all (Fintype.card Q) mr q hmr hminr
            (hcard_bound mr q hmr hminr)
          exact ⟨hsp.1, by rw [cutOut, hcut_r]; exact hsp.2⟩
        | none =>
          have hstep_0 : stepSubst T behL w[m] retR' none =
              .inr none :: match behL.1 with
                | none => []
                | some q₀ => symWord T behL.2 w[m] q₀ := by
            simp only [stepSubst, ← hbehL', hr, ↓reduceIte]
          rw [substSkel_eq_elim, hstep_0, hcut_r]
          have hcut0 : cutSeg T w m (by omega) none = prefixTrace T w m mr (T.start, 0) :=
            cutSeg_eq T w m (by omega) none hmr hminr
          have hent_eq : behL.1 = T.exitRight w m mr (T.start, 0) := by
            have hsp := (T.leftDFA_run_spec w (show m ≤ w.length by omega)).2
            cases h1 : behL.1 with
            | none =>
              cases h2 : T.exitRight w m mr (T.start, 0) with
              | none => rfl
              | some q₀ => have := (hsp q₀).2 ⟨mr, h2⟩; rw [h1] at this; cases this
            | some q₀ =>
              obtain ⟨k₀, hk₀⟩ := (hsp q₀).1 h1
              exact (exitRight_of_runAux hmr hk₀).symm
          have hsp0 := prefixTrace_split_succ T w hmlt mr (T.start, 0) (Nat.zero_le m) hmr hminr
          have hhead0 : (T.start, 0) ∈ prefixTrace T w m mr (T.start, 0) :=
            List.mem_of_head? (trace_split_le T w m (by omega) mr (T.start, 0)
              (Nat.zero_le m) hmr hminr).2.1
          rw [hent_eq]
          cases he0 : T.exitRight w m mr (T.start, 0) with
          | none =>
            rw [he0] at hsp0
            refine ⟨?_, ?_⟩
            · simp only [List.filterMap_cons, Sum.elim_inr, List.filterMap_nil, List.map_cons,
                List.map_nil, entryCfg, hsp0]
              exact List.singleton_sublist.2 hhead0
            · simp only [evalSymWord_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, cutOut, hcut0, hcut_r, entryCfg, hsp0]
          | some q₀ =>
            rw [he0] at hsp0
            rcases hsp0 with ⟨mr', hmr'lt, hmr', hminr', hpe⟩
            have hsym := symWordAux_spec T w hmlt hnd_all (Fintype.card Q) mr' q₀ hmr' hminr'
              (hcard_bound mr' q₀ hmr' hminr')
            refine ⟨?_, ?_⟩
            · simp only [symWord, List.filterMap_cons, Sum.elim_inr, List.map_cons, entryCfg, hpe]
              exact List.Sublist.append (List.singleton_sublist.2 hhead0) hsym.1
            · simp only [evalSymWord_eq_flatMap, List.flatMap_cons, symWord] at hsym ⊢
              rw [cutOut, hcut0, cutOut, hcut_r, entryCfg, hpe, List.flatMap_append, hsym.2]
      have hcopyless : IsCopyless (substSkel (stepSubst T behL w[m] retR')) := by
        have hsub_all : ((activeRegs behL' retR').flatMap
            (fun r => (substSkel (stepSubst T behL w[m] retR') r).map
              (entryCfg T w m (by omega)))).Sublist
            ((activeRegs behL' retR').flatMap (cutSeg T w (m + 1) hm)) :=
          sublist_flatMap_of_forall fun r hr => (hsub_and_ev r hr).1
        have hnd_map : ((activeRegs behL' retR').flatMap
            (fun r => substSkel (stepSubst T behL w[m] retR') r)).Nodup := by
          have hnd_rhs : ((activeRegs behL' retR').flatMap (cutSeg T w (m + 1) hm)).Nodup := by
            rw [← hflt']; exact htr_nd.filter _
          have hnd_sub := hnd_rhs.sublist hsub_all
          have hmap_eq : ((activeRegs behL' retR').flatMap
              (fun r => substSkel (stepSubst T behL w[m] retR') r)).map
              (entryCfg T w m (by omega)) =
              (activeRegs behL' retR').flatMap
                (fun r => (substSkel (stepSubst T behL w[m] retR') r).map
                  (entryCfg T w m (by omega))) := by
            rw [List.map_flatMap]
          rw [← hmap_eq] at hnd_sub
          exact List.Nodup.of_map _ hnd_sub
        rw [List.nodup_flatMap] at hnd_map
        refine ⟨fun r => ?_, fun r₁ r₂ x hx1 hx2 => ?_⟩
        · by_cases hr : r ∈ activeRegs behL' retR'
          · exact hnd_map.1 r hr
          · simp [substSkel_eq, stepSubst, ← hbehL', hr]
        · have hr₁ : r₁ ∈ activeRegs behL' retR' := by
            by_contra hnot; simp [substSkel_eq, stepSubst, ← hbehL', hnot] at hx1
          have hr₂ : r₂ ∈ activeRegs behL' retR' := by
            by_contra hnot; simp [substSkel_eq, stepSubst, ← hbehL', hnot] at hx2
          by_contra hne
          obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hr₁
          obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hr₂
          have hpw := List.pairwise_iff_getElem.1 hnd_map.2
          rcases lt_or_gt_of_ne (show i₁ ≠ i₂ from fun h => hne (by subst h; rfl)) with hlt | hgt
          · exact hpw i₁ i₂ hi₁ hi₂ hlt hx1 hx2
          · exact (hpw i₂ i₁ hi₂ hi₁ hgt).symm hx1 hx2
      have hsafe_eq : safeStepSubst T behL w[m] retR' = stepSubst T behL w[m] retR' := by
        simp [safeStepSubst, hcopyless]
      have hreg_active : ∀ r ∈ activeRegs behL' retR',
          ∀ x ∈ substSkel (stepSubst T behL w[m] retR') r, x ∈ activeRegs behL retR := by
        intro r hr x hx
        have hsub_x := (hsub_and_ev r hr).1
        have hmem_seg : entryCfg T w m (by omega) x ∈ cutSeg T w (m + 1) hm r :=
          hsub_x.subset (List.mem_map.2 ⟨x, hx, rfl⟩)
        have hmem_flt : entryCfg T w m (by omega) x ∈
            (T.traceCfg w k (T.start, 0)).filter (fun d => decide (d.2.1 ≤ m)) := by
          have hmem_tr : entryCfg T w m (by omega) x ∈ T.traceCfg w k (T.start, 0) := by
            obtain ⟨_, _, _, _, hsubr⟩ := hact' r hr; exact hsubr.subset hmem_seg
          exact List.mem_filter.2 ⟨hmem_tr, by cases x <;> simp [entryCfg]⟩
        obtain ⟨hflt_m, _, hact_m⟩ := activeRegs_decompose T w hk hmin m (by omega)
        rw [hflt_m, List.mem_flatMap] at hmem_flt
        rcases hmem_flt with ⟨y, hy, hmem_y⟩
        cases x with
        | none => simp [activeRegs]
        | some q' =>
          have hq'_entry : (q', ⟨m, by omega⟩) ∈ cutSeg T w m (by omega) y := hmem_y
          have hy_head : (q', ⟨m, by omega⟩) = entryCfg T w m (by omega) y := by
            obtain ⟨my, _, hmy, hminy, hsuby⟩ := hact_m y hy
            rw [cutSeg_eq T w m (by omega) y hmy hminy] at hq'_entry
            by_contra hne_head
            have hpred_m : ∃ c_prev ∈ T.traceCfg w k (T.start, 0),
                c_prev.2.1 ≤ m ∧ T.nextCfg w c_prev = some (q', ⟨m, by omega⟩) := by
              have haux : ∀ (s : ℕ) (c0 : Q × Fin (w.length + 2)),
                  c0.2.1 ≤ m → (T.runAux w s c0).isSome → (∀ j < s, T.runAux w j c0 = none) →
                  (q', ⟨m, by omega⟩) ∈ prefixTrace T w m s c0 → (q', ⟨m, by omega⟩) ≠ c0 →
                  ∃ c_prev ∈ prefixTrace T w m s c0,
                    c_prev.2.1 ≤ m ∧ T.nextCfg w c_prev = some (q', ⟨m, by omega⟩) := by
                intro s
                induction s with
                | zero => intro c0 _ hs; simp [TwoWayDFT.runAux_zero] at hs
                | succ s ihs =>
                  intro c0 hc0 hs hmins hmem0 hne0
                  cases hn0 : T.nextCfg w c0 with
                  | none =>
                    simp only [prefixTrace, hn0, List.mem_singleton] at hmem0
                    exact (hne0 hmem0).elim
                  | some c1 =>
                    rcases c1 with ⟨q1, p1⟩
                    simp only [prefixTrace, hn0] at hmem0
                    by_cases hhit : p1.1 = m + 1
                    · simp only [hhit, ↓reduceIte, List.mem_singleton] at hmem0
                      exact (hne0 hmem0).elim
                    · simp only [hhit, ↓reduceIte, List.mem_cons] at hmem0
                      rcases hmem0 with heq | hmem1
                      · exact (hne0 heq).elim
                      · by_cases h1eq : (q', ⟨m, by omega⟩) = (q1, p1)
                        · rw [← h1eq] at hn0
                          exact ⟨c0, by simp [prefixTrace, hn0], hc0, hn0⟩
                        · have hadj := T.nextCfg_pos_adj w hn0; dsimp only at hadj
                          obtain ⟨out0, hst0⟩ := nextCfg_eq_some_iff.1 hn0
                          have hs' : (T.runAux w s (q1, p1)).isSome := by
                            simpa only [TwoWayDFT.runAux_succ, hst0, Option.isSome_map] using hs
                          have hmins' : ∀ j < s, T.runAux w j (q1, p1) = none := by
                            intro j hj; have := hmins (j + 1) (by omega)
                            simp only [TwoWayDFT.runAux_succ, hst0, Option.map_eq_none_iff] at this
                            exact this
                          obtain ⟨cp, hcp_mem, hcp_le, hcp_nc⟩ :=
                            ihs (q1, p1) (by dsimp only; omega) hs' hmins' hmem1 h1eq
                          exact ⟨cp, by simp [prefixTrace, hn0, hhit, hcp_mem], hcp_le, hcp_nc⟩
              obtain ⟨cp, hcp_seg, hcp_le, hcp_nc⟩ :=
                haux my _ (by cases y <;> simp [entryCfg]) hmy hminy hq'_entry hne_head
              rw [cutSeg_eq T w m (by omega) y hmy hminy] at hsuby
              exact ⟨cp, hsuby.subset hcp_seg, hcp_le, hcp_nc⟩
            have hpred_m1 : ∃ c_src ∈ T.traceCfg w k (T.start, 0),
                c_src.2.1 = m + 1 ∧ T.nextCfg w c_src = some (q', ⟨m, by omega⟩) := by
              have hsrc_sym : ∀ (n k' : ℕ) (q0 : Q),
                  (T.runAux w k' (q0, ⟨m + 1, by omega⟩)).isSome →
                  (∀ j < k', T.runAux w j (q0, ⟨m + 1, by omega⟩) = none) →
                  some q' ∈ (symWordAux T behL.2 w[m] n q0).filterMap
                    (Sum.elim (fun _ => none) some) →
                  ∃ c_src ∈ prefixTrace T w (m + 1) k' (q0, ⟨m + 1, by omega⟩),
                    c_src.2.1 = m + 1 ∧ T.nextCfg w c_src = some (q', ⟨m, by omega⟩) := by
                intro n
                induction n with
                | zero => intro _ _ _ _ hm0; simp [symWordAux] at hm0
                | succ n ihn =>
                  intro k' q0 hk' hmin' hmem_sw
                  cases k' with
                  | zero => simp [TwoWayDFT.runAux_zero] at hk'
                  | succ k' =>
                    let j : Fin w.length := ⟨m, hmlt⟩
                    simp only [symWordAux] at hmem_sw
                    cases hds : T.deltaSym q0 w[j] with
                    | halt =>
                      simp only [j, Fin.getElem_fin] at hds; rw [hds] at hmem_sw; simp at hmem_sw
                    | step q₁ dir out =>
                      simp only [j, Fin.getElem_fin] at hds; rw [hds] at hmem_sw
                      cases dir with
                      | right => simp at hmem_sw
                      | stay =>
                        rw [List.filterMap_append, filterMap_map_inl, List.nil_append] at hmem_sw
                        have hst : T.stepCfg w (q0, ⟨m + 1, by omega⟩) =
                            some (q₁, ⟨m + 1, by omega⟩, out.map (·, j)) := by
                          change T.stepCfg w (q0, ⟨j.1 + 1, by omega⟩) = _
                          rw [T.stepCfg_sym, show T.deltaSym q0 w[j] = .step q₁ .stay out from hds]
                          dsimp only; rw [movePos_stay]; rfl
                        have hnc' : T.nextCfg w (q0, ⟨m + 1, by omega⟩) =
                            some (q₁, ⟨m + 1, by omega⟩) := by simp [TwoWayDFT.nextCfg_eq, hst]
                        have hk₁ : (T.runAux w k' (q₁, ⟨m + 1, by omega⟩)).isSome := by
                          simpa only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] using hk'
                        have hmin₁ : ∀ i < k', T.runAux w i (q₁, ⟨m + 1, by omega⟩) = none := by
                          intro i hi; have := hmin' (i + 1) (by omega)
                          simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this
                          exact this
                        obtain ⟨cs, hcs_m, hcs_p, hcs_nc⟩ := ihn k' q₁ hk₁ hmin₁ hmem_sw
                        exact ⟨cs, by simp [prefixTrace, hnc', hcs_m], hcs_p, hcs_nc⟩
                      | left =>
                        simp only [List.filterMap_append, filterMap_map_inl, List.nil_append,
                          List.filterMap_cons, Sum.elim_inr, List.filterMap_nil, List.cons_append,
                          List.mem_cons] at hmem_sw
                        have hst : T.stepCfg w (q0, ⟨m + 1, by omega⟩) =
                            some (q₁, ⟨m, by omega⟩, out.map (·, j)) := by
                          change T.stepCfg w (q0, ⟨j.1 + 1, by omega⟩) = _
                          rw [T.stepCfg_sym, show T.deltaSym q0 w[j] = .step q₁ .left out from hds]
                          dsimp only
                          rw [movePos_left_of_pos (show 0 < (⟨j.1 + 1, by omega⟩ :
                            Fin (w.length + 2)).1 by simp)]
                          simp [j]
                        have hnc' : T.nextCfg w (q0, ⟨m + 1, by omega⟩) =
                            some (q₁, ⟨m, by omega⟩) := by simp [TwoWayDFT.nextCfg_eq, hst]
                        rcases hmem_sw with heq | hmem_tail
                        · cases heq
                          exact ⟨(q0, ⟨m + 1, by omega⟩),
                            by simp [prefixTrace, hnc', show m ≠ m + 1 + 1 by omega], rfl, hnc'⟩
                        · have hk₁ : (T.runAux w k' (q₁, ⟨m, by omega⟩)).isSome := by
                            simpa only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] using hk'
                          have hmin₁ : ∀ i < k', T.runAux w i (q₁, ⟨m, by omega⟩) = none := by
                            intro i hi; have := hmin' (i + 1) (by omega)
                            simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this
                            exact this
                          cases hrl : behL.2 q₁ with
                          | none => rw [hrl] at hmem_tail; simp at hmem_tail
                          | some q₂ =>
                            rw [hrl] at hmem_tail
                            have heqL : T.exitRight w m k' (q₁, ⟨m, by omega⟩) = some q₂ := by
                              obtain ⟨k₂, hk₂⟩ :=
                                (T.leftDFA_run_spec w (show m ≤ w.length by omega)).1 q₁ q₂ |>.1 hrl
                              exact exitRight_of_runAux hk₁ hk₂
                            have htr_sp := (trace_split_le T w m (by omega) k' (q₁, ⟨m, by omega⟩)
                              (le_refl m) hk₁ hmin₁).2.2
                            rw [heqL] at htr_sp
                            rcases htr_sp with ⟨k₂, _, hk₂, hmin₂, htr₂⟩
                            obtain ⟨cs, hcs_m, hcs_p, hcs_nc⟩ := ihn k₂ q₂ hk₂ hmin₂ hmem_tail
                            have hsub_pt :
                                (prefixTrace T w (m + 1) k₂ (q₂, ⟨m + 1, by omega⟩)).Sublist
                                  (prefixTrace T w (m + 1) k' (q₁, ⟨m, by omega⟩)) := by
                              have hsp2 := prefixTrace_split_succ T w hmlt k' (q₁, ⟨m, by omega⟩)
                                (le_refl m) hk₁ hmin₁
                              rw [heqL] at hsp2
                              rcases hsp2 with ⟨k₂', _, hk₂', hmin₂', hpe⟩
                              have huniq := traceCfg_unique_of_minimal T w hk₂' hmin₂' hk₂ hmin₂
                              subst huniq
                              rw [hpe]; exact List.sublist_append_right _ _
                            exact ⟨cs, by simp [prefixTrace, hnc', show m ≠ m + 1 + 1 by omega,
                              hsub_pt.subset hcs_m], hcs_p, hcs_nc⟩
              obtain ⟨mr, _, hmr, hminr, hsubr⟩ := hact' r hr
              have hcut_r : cutSeg T w (m + 1) hm r =
                  prefixTrace T w (m + 1) mr (entryCfg T w (m + 1) hm r) :=
                cutSeg_eq T w (m + 1) hm r hmr hminr
              cases r with
              | some q0 =>
                rw [substSkel_eq_elim] at hx
                simp only [stepSubst, ← hbehL', hr, ↓reduceIte, symWord] at hx
                obtain ⟨cs, hcs_m, hcs_p, hcs_nc⟩ :=
                  hsrc_sym (Fintype.card Q) mr q0 hmr hminr hx
                exact ⟨cs, hsubr.subset (by rw [hcut_r]; exact hcs_m), hcs_p, hcs_nc⟩
              | none =>
                rw [substSkel_eq_elim] at hx
                simp only [stepSubst, ← hbehL', hr, ↓reduceIte, List.filterMap_cons, Sum.elim_inr,
                  List.mem_cons, reduceCtorEq, false_or] at hx
                cases h1 : behL.1 with
                | none => rw [h1] at hx; simp at hx
                | some q₀ =>
                  rw [h1] at hx; dsimp only [symWord] at hx
                  have heq0 : T.exitRight w m mr (T.start, 0) = some q₀ := by
                    obtain ⟨k₀, hk₀⟩ :=
                      (T.leftDFA_run_spec w (show m ≤ w.length by omega)).2 q₀ |>.1 h1
                    exact exitRight_of_runAux hmr hk₀
                  have htr_sp := (trace_split_le T w m (by omega) mr (T.start, 0)
                    (Nat.zero_le m) hmr hminr).2.2
                  rw [heq0] at htr_sp
                  rcases htr_sp with ⟨mr', _, hmr', hminr', htr'⟩
                  obtain ⟨cs, hcs_m, hcs_p, hcs_nc⟩ :=
                    hsrc_sym (Fintype.card Q) mr' q₀ hmr' hminr' hx
                  have hsub_tr' : (prefixTrace T w (m + 1) mr' (q₀, ⟨m + 1, by omega⟩)).Sublist
                      (T.traceCfg w k (T.start, 0)) := by
                    have hsub_mr' : (T.traceCfg w mr' (q₀, ⟨m + 1, by omega⟩)).Sublist
                        (T.traceCfg w k (T.start, 0)) := by
                      have hsub_mr : (T.traceCfg w mr (T.start, 0)).Sublist
                          (T.traceCfg w k (T.start, 0)) := by
                        have huniq := traceCfg_unique_of_minimal T w hmr hminr hk hmin
                        subst huniq; exact List.Sublist.refl _
                      exact List.Sublist.trans (by rw [htr']; exact List.sublist_append_right _ _)
                        hsub_mr
                    have hsp' := (trace_split_le T w (m + 1) hm mr' (q₀, ⟨m + 1, by omega⟩)
                      (le_refl _) hmr' hminr').2.2
                    cases he' : T.exitRight w (m + 1) mr' (q₀, ⟨m + 1, by omega⟩) with
                    | none => rw [he'] at hsp'; rw [← hsp']; exact hsub_mr'
                    | some _ =>
                      rw [he'] at hsp'; rcases hsp' with ⟨_, _, _, _, htr''⟩
                      exact List.Sublist.trans (by rw [htr'']; exact List.sublist_append_left _ _)
                        hsub_mr'
                  exact ⟨cs, hsub_tr'.subset hcs_m, hcs_p, hcs_nc⟩
            rcases hpred_m with ⟨cp, hcp_tr, hcp_le, hcp_nc⟩
            rcases hpred_m1 with ⟨cs, hcs_tr, hcs_pos, hcs_nc⟩
            have huniq_pred := (T.trace_pred_spec w hk hmin).2.1
            obtain ⟨t_idx, ht_idx, ht_eq⟩ := List.getElem_of_mem
              ((hact' r hr |> fun ⟨_, _, _, _, hs⟩ => hs.subset hmem_seg))
            simp only [entryCfg] at ht_eq
            have hidx_pos : 0 < t_idx := by
              by_contra hz
              have ht0 : t_idx = 0 := by omega
              subst ht0
              have hhead_tr : (T.traceCfg w k (T.start, 0))[0] = (T.start, 0) := by
                have hhd : (T.traceCfg w k (T.start, 0)).head? = some (T.start, 0) := by
                  cases k with
                  | zero => simp [TwoWayDFT.runAux_zero] at hk
                  | succ k' =>
                    simp only [TwoWayDFT.traceCfg_succ]; cases T.nextCfg w (T.start, 0) <;> rfl
                generalize htr : T.traceCfg w k (T.start, 0) = L at hhd ht_idx ⊢
                cases L with
                | nil => simp at ht_idx
                | cons a as => simp only [List.head?_cons, Option.some.injEq] at hhd; exact hhd
              rw [hhead_tr] at ht_eq
              obtain ⟨s_idx, hs_idx, hs_eq⟩ := List.getElem_of_mem hcs_tr
              have hs_lt : s_idx + 1 < (T.traceCfg w k (T.start, 0)).length := by
                by_contra hnot
                have hsl : s_idx = (T.traceCfg w k (T.start, 0)).length - 1 := by omega
                have hlast : T.nextCfg w (T.traceCfg w k (T.start, 0))[s_idx] = none := by
                  have haux_last : ∀ (k0 : ℕ) (c0 : Q × Fin (w.length + 2)),
                      (T.runAux w k0 c0).isSome → (∀ j < k0, T.runAux w j c0 = none) →
                      ∀ (h0 : 0 < (T.traceCfg w k0 c0).length),
                        T.nextCfg w (T.traceCfg w k0 c0)[(T.traceCfg w k0 c0).length - 1] =
                          none := by
                    intro k0; induction k0 with
                    | zero => intro c0 hc0; simp [TwoWayDFT.runAux_zero] at hc0
                    | succ k0 ih0 =>
                      intro c0 hc0 hmin0 _
                      cases hn0 : T.nextCfg w c0 with
                      | none => simp [TwoWayDFT.traceCfg_succ, hn0]
                      | some c1 =>
                        simp only [TwoWayDFT.traceCfg_succ, hn0]
                        obtain ⟨_, hst0⟩ := nextCfg_eq_some_iff.1 hn0
                        have hc1 : (T.runAux w k0 c1).isSome := by
                          simpa [TwoWayDFT.runAux_succ, hst0] using hc0
                        have hmin1 : ∀ j < k0, T.runAux w j c1 = none := fun j hj => by
                          have := hmin0 (j + 1) (by omega)
                          simpa [TwoWayDFT.runAux_succ, hst0] using this
                        have hpos1 : 0 < (T.traceCfg w k0 c1).length := by
                          cases k0 with
                          | zero => simp [TwoWayDFT.runAux_zero] at hc1
                          | succ _ =>
                            simp only [TwoWayDFT.traceCfg_succ]; cases T.nextCfg w c1 <;> simp
                        have hcons : ∀ (l : List (Q × Fin (w.length + 2))) (hl : 0 < l.length),
                            (c0 :: l)[(c0 :: l).length - 1]'(by simp) =
                              l[l.length - 1]'(by omega) :=
                          fun l hl => by cases l with | nil => simp at hl | cons _ _ => simp
                        rw [hcons _ hpos1]; exact ih0 c1 hc1 hmin1 hpos1
                  have := haux_last k (T.start, 0) hk hmin (Nat.zero_lt_of_lt hs_idx)
                  simpa [hsl] using this
                rw [hs_eq, hcs_nc] at hlast; cases hlast
              have hstep_s := (T.trace_pred_spec w hk hmin).1 s_idx hs_lt
              rw [hs_eq, hcs_nc] at hstep_s
              have h2 : (T.traceCfg w k (T.start, 0))[0] =
                  (T.traceCfg w k (T.start, 0))[s_idx + 1] :=
                hhead_tr.trans (ht_eq.trans (Option.some.inj hstep_s))
              have hinj := (List.Nodup.getElem_inj_iff htr_nd).1 h2; omega
            have ht_sub : t_idx - 1 + 1 = t_idx := by omega
            have hcp_eq := huniq_pred (t_idx - 1) (by omega) cp hcp_tr (by
              simpa [ht_sub, ht_eq] using hcp_nc)
            have hcs_eq := huniq_pred (t_idx - 1) (by omega) cs hcs_tr (by
              simpa [ht_sub, ht_eq] using hcs_nc)
            rw [← hcp_eq] at hcs_eq
            rw [hcs_eq] at hcs_pos; omega
          cases y with
          | some qy =>
            simp only [entryCfg, Prod.mk.injEq] at hy_head
            rw [hy_head.1]; exact hy
          | none =>
            simp only [entryCfg, Prod.mk.injEq] at hy_head
            exfalso
            have hm0 : m = 0 := by simpa using congrArg Fin.val hy_head.2
            have hq'0 : q' = T.start := hy_head.1
            have hnd_act_sub : ((activeRegs behL' retR').flatMap
                (fun r0 => (substSkel (stepSubst T behL w[m] retR') r0).map
                  (entryCfg T w m (by omega)))).Nodup := by
              have hsub_all : ((activeRegs behL' retR').flatMap
                  (fun r0 => (substSkel (stepSubst T behL w[m] retR') r0).map
                    (entryCfg T w m (by omega)))).Sublist
                  ((activeRegs behL' retR').flatMap (cutSeg T w (m + 1) hm)) :=
                sublist_flatMap_of_forall fun r0 hr0 => (hsub_and_ev r0 hr0).1
              have hnd_rhs : ((activeRegs behL' retR').flatMap (cutSeg T w (m + 1) hm)).Nodup := by
                rw [← hflt']; exact htr_nd.filter _
              exact hnd_rhs.sublist hsub_all
            have hnone_mem : none ∈ activeRegs behL' retR' := by simp [activeRegs]
            have hnone_skel : none ∈ substSkel (stepSubst T behL w[m] retR') none := by
              simp [substSkel_eq, stepSubst, ← hbehL', hnone_mem]
            have hcfg_eq : entryCfg T w m (by omega) (some q') =
                entryCfg T w m (by omega) none := by
              simp only [entryCfg, hq'0, Prod.mk.injEq, true_and]
              exact Fin.ext (by simp [hm0])
            rw [List.nodup_flatMap] at hnd_act_sub
            by_cases hrn : r = none
            · subst hrn
              have hnd0 := hnd_act_sub.1 none hnone_mem
              simp only [substSkel_eq, stepSubst, ← hbehL', hnone_mem, ↓reduceIte,
                List.filterMap_cons, List.map_cons, List.nodup_cons] at hnd0
              simp only [substSkel_eq, stepSubst, ← hbehL', hnone_mem, ↓reduceIte,
                List.filterMap_cons, List.mem_cons, reduceCtorEq, false_or] at hx
              exact hnd0.1 (hcfg_eq ▸ List.mem_map.2 ⟨some q', hx, rfl⟩)
            · have hdisj : List.Disjoint
                  ((substSkel (stepSubst T behL w[m] retR') none).map
                    (entryCfg T w m (by omega)))
                  ((substSkel (stepSubst T behL w[m] retR') r).map
                    (entryCfg T w m (by omega))) := by
                have hpw := hnd_act_sub.2
                simp only [activeRegs, List.pairwise_cons] at hpw
                exact hpw.1 r ((List.mem_cons.1 hr).resolve_left hrn)
              exact hdisj (List.mem_map.2 ⟨none, hnone_skel, rfl⟩)
                (hcfg_eq ▸ List.mem_map.2 ⟨some q', hx, rfl⟩)
      intro r hr
      rw [htake, wordSubst_append_singleton, ← SimpleDFA.run_eq_foldl, ← hretR, evalSubst_comp]
      rw [hsafe_eq, evalSubst_eq]
      have hcongr : evalSymWord (stepSubst T behL w[m] retR' r)
          (evalSubst (wordSubst T T.leftDFA.start (w.take m) retR) (fun _ => [])) =
          evalSymWord (stepSubst T behL w[m] retR' r) (cutOut T w m (by omega)) := by
        refine List.flatMap_congr fun a ha => ?_
        cases a with
        | inl _ => rfl
        | inr x =>
          refine ihm (by omega) x (hreg_active r hr x ?_)
          rw [substSkel_eq_elim, List.mem_filterMap]
          exact ⟨.inr x, ha, rfl⟩
      rw [hcongr]
      exact (hsub_and_ev r hr).2
  have hfull := hpref w.length (le_refl w.length)
  simp only [List.take_length, List.drop_length, List.reverse_nil, SimpleDFA.run_nil] at hfull
  obtain ⟨hflt, _, _⟩ := activeRegs_decompose T w hk hmin w.length (le_refl w.length)
  simp only [List.take_length, List.drop_length, List.reverse_nil, SimpleDFA.run_nil] at hflt
  rw [finalWord, evalSymWord_eq_flatMap, List.flatMap_map]
  have hcongr : (activeRegs (T.leftDFA.run w) T.rightDFA.start).flatMap
      (fun r => evalSubst (wordSubst T T.leftDFA.start w T.rightDFA.start) (fun _ => []) r) =
      (activeRegs (T.leftDFA.run w) T.rightDFA.start).flatMap (cutOut T w w.length (le_refl _)) :=
    List.flatMap_congr fun r hr => hfull r hr
  rw [hcongr]
  have hcut_flat : (activeRegs (T.leftDFA.run w) T.rightDFA.start).flatMap
      (cutOut T w w.length (le_refl _)) =
      ((T.traceCfg w k (T.start, 0)).filter (fun d => decide (d.2.1 ≤ w.length))).flatMap
        (fun d => (T.stepOut w d).map Prod.fst) := by
    rw [hflt, List.flatMap_assoc]; rfl
  rw [hcut_flat, T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres,
    T.runAux_eq_flatMap_traceCfg w hres, List.map_flatMap]
  have hright_nil : ∀ d : Q × Fin (w.length + 2), ¬(d.2.1 ≤ w.length) →
      (T.stepOut w d).map Prod.fst = [] := by
    intro d hd
    have hlast : d.2 = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    have hdeq : d = (d.1, Fin.last (w.length + 1)) := Prod.ext rfl hlast
    rw [hdeq]; simp only [TwoWayDFT.stepOut_eq, T.stepCfg_right]
    cases T.deltaRight d.1 with
    | halt => rfl
    | step _ dir => dsimp only; cases movePos (Fin.last (w.length + 1)) dir <;> rfl
  induction (T.traceCfg w k (T.start, 0)) with
  | nil => rfl
  | cons d ds ih =>
    by_cases hle : d.2.1 ≤ w.length
    · simp only [List.filter_cons, decide_eq_true hle, ↓reduceIte, List.flatMap_cons, ih]
    · simp only [List.filter_cons, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, hright_nil d hle, List.nil_append, ih]

end PrefixSST

end Papers.arxiv_2301_09234

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.FinAutomata
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.List

/-!
# Effective Bar-Hillel Intersection `FinCFG × FinDFA → FinCFG`

Effective, primitive recursive Bar-Hillel product construction (`finCFGInterDFA`) intersecting a
finite CFG (`FinCFG`) with a finite DFA (`FinDFA`). Used by the decidability theorems in
Sections 3 and 4 of Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models
Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.finCFGInterDFA`: effective Bar-Hillel intersection.

## Main results

* `finCFGInterDFA_language`: `(finCFGInterDFA G D).toCFG.language = G.toCFG.language ⊓ L(D)`.
* `primrec_finCFGInterDFA`: `finCFGInterDFA` is primitive recursive.
-/

public section

namespace Papers.arxiv_2309_02749

private def bhEnc (N M p A q : ℕ) : ℕ := (p * N + A) * M + q

private lemma bhEnc_lt {N M p A q : ℕ} (hp : p < M) (hA : A < N) (hq : q < M) :
    bhEnc N M p A q < M * N * M := by
  unfold bhEnc
  have h1 : p * N + A < M * N := by
    calc p * N + A < p * N + N := Nat.add_lt_add_left hA _
      _ = (p + 1) * N := by rw [Nat.add_one_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hp
  calc (p * N + A) * M + q < (p * N + A) * M + M := Nat.add_lt_add_left hq _
    _ = (p * N + A + 1) * M := by rw [Nat.add_one_mul]
    _ ≤ (M * N) * M := Nat.mul_le_mul_right M h1

private lemma bhEnc_inj {N M p₁ A₁ q₁ p₂ A₂ q₂ : ℕ}
    (hA₁ : A₁ < N) (hq₁ : q₁ < M) (hA₂ : A₂ < N) (hq₂ : q₂ < M)
    (heq : bhEnc N M p₁ A₁ q₁ = bhEnc N M p₂ A₂ q₂) :
    p₁ = p₂ ∧ A₁ = A₂ ∧ q₁ = q₂ := by
  unfold bhEnc at heq
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hq₁
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hA₁
  have hq : q₁ = q₂ := by
    have := congrArg (· % M) heq
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using this
  subst hq
  have hdiv : p₁ * N + A₁ = p₂ * N + A₂ :=
    Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel heq)
  have hA : A₁ = A₂ := by
    have := congrArg (· % N) hdiv
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hA₁, Nat.mod_eq_of_lt hA₂] using this
  subst hA
  exact ⟨Nat.eq_of_mul_eq_mul_right hN (Nat.add_right_cancel hdiv), rfl, rfl⟩

private def bhZipSymsRaw (numNT numStates : ℕ) (trans : List (ℕ × ℕ × ℕ)) :
    List (Bool × ℕ) → List ℕ → Option (List (Bool × ℕ))
  | [], [_] => some []
  | (false, a) :: rest, p :: q :: qs =>
    if q = dfaLookupRaw numStates trans p a then
      (bhZipSymsRaw numNT numStates trans rest (q :: qs)).map ((false, a) :: ·)
    else none
  | (true, B) :: rest, p :: q :: qs =>
    (bhZipSymsRaw numNT numStates trans rest (q :: qs)).map
      ((true, bhEnc (numNT + 1) (numStates + 1) p B q) :: ·)
  | _, _ => none

private def bhRuleImagesRaw (numT numNT numStates : ℕ) (trans : List (ℕ × ℕ × ℕ))
    (r : ℕ × List (Bool × ℕ)) : List (ℕ × List (Bool × ℕ)) :=
  let N := numNT + 1
  let M := numStates + 1
  if FinCFG.validRule numT numNT r then
    let seqs := (List.replicate (r.2.length + 1) (List.range M)).sections
    seqs.filterMap fun qs ↦
      match qs.head?, qs.getLast?, bhZipSymsRaw numNT numStates trans r.2 qs with
      | some p0, some qf, some out => some (bhEnc N M p0 r.1 qf, out)
      | _, _, _ => none
  else []

/-- Rule list for `finCFGInterDFA G D`. -/
def finCFGInterDFARules (G : FinCFG) (D : FinDFA) : List (ℕ × List (Bool × ℕ)) :=
  let N := G.numNT + 1
  let M := D.numStates + 1
  let startRules := (D.accepts.filter fun q ↦ decide (q < M)).map fun q ↦
    (M * N * M, [(true, bhEnc N M (D.start % M) (G.initial % N) q)])
  startRules ++ G.rules.flatMap (bhRuleImagesRaw G.numT G.numNT D.numStates D.trans)

/-- Effective Bar-Hillel intersection `FinCFG` accepting `G.toCFG.language ⊓ D.toDFA.accepts`
(when `D.numAlpha = G.numT`). -/
abbrev finCFGInterDFA (G : FinCFG) (D : FinDFA) : FinCFG where
  numNT := (D.numStates + 1) * (G.numNT + 1) * (D.numStates + 1)
  numT := G.numT
  initial := (D.numStates + 1) * (G.numNT + 1) * (D.numStates + 1)
  rules := finCFGInterDFARules G D

private lemma dfa_step_cast_val (D : FinDFA) {k : ℕ} (hk : D.numAlpha = k)
    (q : Fin (D.numStates + 1)) (a : Fin k) :
    (D.toDFA.step q (hk.symm ▸ a)).val = dfaLookupRaw D.numStates D.trans q.val a.val := by
  subst hk; rfl

private lemma bhZipSymsRaw_eq_some_iff (G : FinCFG) (D : FinDFA) (hα : D.numAlpha = G.numT)
    (rhs : List (Symbol (Fin G.numT) (Fin (G.numNT + 1))))
    (qs : List ℕ) (hqs_lt : ∀ q ∈ qs, q < D.numStates + 1)
    (out : List (Bool × ℕ)) :
    bhZipSymsRaw G.numNT D.numStates D.trans (rhs.map FinCFG.encodeSym) qs = some out ↔
      ∃ (p₀ : Fin (D.numStates + 1)) (qList : List (Fin (D.numStates + 1))),
        qs = p₀.val :: qList.map Fin.val ∧
        ∃ (f : Fin (rhs.length + 1) → Fin (D.numStates + 1)),
          f 0 = p₀ ∧
          (∀ i : Fin rhs.length, qList[i.val]? = some (f i.succ)) ∧
          qList.length = rhs.length ∧
          (∀ i : Fin rhs.length, match rhs[i.val] with
            | .terminal a => f i.succ = D.toDFA.step (f i.castSucc) (hα.symm ▸ a)
            | .nonterminal _ => True) ∧
          out = (List.finRange rhs.length).map fun i ↦ match rhs[i.val] with
            | .terminal a => (false, a.val)
            | .nonterminal B =>
              (true, bhEnc (G.numNT + 1) (D.numStates + 1)
                (f i.castSucc).val B.val (f i.succ).val) := by
  induction rhs generalizing qs out with
  | nil =>
    cases qs with
    | nil => simp [bhZipSymsRaw]
    | cons p0 rest =>
      cases rest with
      | nil =>
        simp only [List.map_nil, bhZipSymsRaw, Option.some.injEq]
        constructor
        · rintro rfl
          have hp0 : p0 < D.numStates + 1 := hqs_lt p0 List.mem_cons_self
          exact ⟨⟨p0, hp0⟩, [], rfl, fun _ ↦ ⟨p0, hp0⟩, rfl, fun i ↦ i.elim0, rfl,
            fun i ↦ i.elim0, rfl⟩
        · rintro ⟨_, _, _, _, _, _, _, _, rfl⟩; simp
      | cons _ _ =>
        simp only [List.map_nil, bhZipSymsRaw, reduceCtorEq, false_iff]
        rintro ⟨p₀, qList, hqs, _, _, _, hlen, _, _⟩
        have := congrArg List.length (List.cons.inj hqs).2
        simp [hlen] at this
  | cons s rest ih =>
    cases qs with
    | nil => cases s <;>
        simp [bhZipSymsRaw, FinCFG.encodeSym_terminal, FinCFG.encodeSym_nonterminal]
    | cons p0 qs1 =>
      cases qs1 with
      | nil =>
        cases s with
        | terminal a =>
          simp only [List.map_cons, FinCFG.encodeSym_terminal, bhZipSymsRaw, reduceCtorEq,
            false_iff]
          rintro ⟨_, qList, hqs, _, _, _, hlen, _, _⟩
          have := congrArg List.length (List.cons.inj hqs).2; simp [hlen] at this
        | nonterminal B =>
          simp only [List.map_cons, FinCFG.encodeSym_nonterminal, bhZipSymsRaw, reduceCtorEq,
            false_iff]
          rintro ⟨_, qList, hqs, _, _, _, hlen, _, _⟩
          have := congrArg List.length (List.cons.inj hqs).2; simp [hlen] at this
      | cons q1 qs2 =>
        have hp0 : p0 < D.numStates + 1 := hqs_lt p0 List.mem_cons_self
        have hq1 : q1 < D.numStates + 1 := hqs_lt q1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hqs_tail : ∀ q ∈ q1 :: qs2, q < D.numStates + 1 :=
          fun q hq ↦ hqs_lt q (List.mem_cons_of_mem _ hq)
        cases s with
        | terminal a =>
          simp only [List.map_cons, FinCFG.encodeSym_terminal, bhZipSymsRaw]
          constructor
          · intro h
            split_ifs at h with hstep
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨out', hout', rfl⟩
            rcases (ih (q1 :: qs2) hqs_tail out').mp hout' with
              ⟨p₁, qList', hqs', f', hf'0, hget', hlen', hst', rfl⟩
            have hp1_eq : p₁ = ⟨q1, hq1⟩ := Fin.ext (List.cons.inj hqs').1.symm
            subst hp1_eq
            let f : Fin (rest.length + 1 + 1) → Fin (D.numStates + 1) := Fin.cons ⟨p0, hp0⟩ f'
            refine ⟨⟨p0, hp0⟩, ⟨q1, hq1⟩ :: qList', by simpa using hqs', f, rfl, ?_,
              by simp [hlen'], ?_, ?_⟩
            · intro i; refine Fin.cases ?_ (fun j ↦ by simpa [f] using hget' j) i
              simp [f, hf'0]
            · intro i; refine Fin.cases ?_ (fun j ↦ hst' j) i
              simp only [Fin.val_zero, List.getElem_cons_zero, Fin.castSucc_zero, f,
                Fin.cons_zero, Fin.cons_succ, hf'0]
              apply Fin.ext
              rw [dfa_step_cast_val D hα ⟨p0, hp0⟩ a]
              exact hstep
            · simp [List.finRange_succ, f]
          · rintro ⟨p₀, qList, hqs, f, hf0, hget, hlen, hst, rfl⟩
            cases qList with
            | nil => simp at hlen
            | cons q₁ qList' =>
              simp only [List.map_cons, List.cons.injEq] at hqs
              rcases hqs with ⟨hp0_eq, hq1_eq, hqs2_eq⟩
              have hstep0 : f 1 = D.toDFA.step (f 0) (hα.symm ▸ a) := hst 0
              have hf1_eq : q₁ = f 1 := Option.some.inj (hget 0)
              have hstep_val : q1 = dfaLookupRaw D.numStates D.trans p0 a.val := by
                have hv := congrArg Fin.val hstep0
                rw [hf0, dfa_step_cast_val D hα p₀ a, ← hp0_eq] at hv
                rw [hq1_eq, hf1_eq, hv]
              simp only [hstep_val, ↓reduceIte, Option.map_eq_some_iff]
              refine ⟨(List.finRange rest.length).map fun j ↦ match rest[j.val] with
                  | .terminal a => (false, a.val)
                  | .nonterminal B =>
                    (true, bhEnc (G.numNT + 1) (D.numStates + 1)
                      (f j.succ.castSucc).val B.val (f j.succ.succ).val), ?_, ?_⟩
              · rw [← hstep_val, ih (q1 :: qs2) hqs_tail]
                refine ⟨q₁, qList', by simp [hq1_eq, hqs2_eq], fun i ↦ f i.succ, hf1_eq.symm,
                  fun j ↦ hget j.succ, by simpa using hlen, fun j ↦ hst j.succ, rfl⟩
              · simp [List.finRange_succ]
        | nonterminal B =>
          simp only [List.map_cons, FinCFG.encodeSym_nonterminal, bhZipSymsRaw,
            Option.map_eq_some_iff]
          constructor
          · rintro ⟨out', hout', rfl⟩
            rcases (ih (q1 :: qs2) hqs_tail out').mp hout' with
              ⟨p₁, qList', hqs', f', hf'0, hget', hlen', hst', rfl⟩
            have hp1_eq : p₁ = ⟨q1, hq1⟩ := Fin.ext (List.cons.inj hqs').1.symm
            subst hp1_eq
            let f : Fin (rest.length + 1 + 1) → Fin (D.numStates + 1) := Fin.cons ⟨p0, hp0⟩ f'
            refine ⟨⟨p0, hp0⟩, ⟨q1, hq1⟩ :: qList', by simpa using hqs', f, rfl, ?_,
              by simp [hlen'], ?_, ?_⟩
            · intro i; refine Fin.cases ?_ (fun j ↦ by simpa [f] using hget' j) i
              simp [f, hf'0]
            · intro i; refine Fin.cases trivial (fun j ↦ hst' j) i
            · simp [List.finRange_succ, f, hf'0]
          · rintro ⟨p₀, qList, hqs, f, hf0, hget, hlen, hst, rfl⟩
            cases qList with
            | nil => simp at hlen
            | cons q₁ qList' =>
              simp only [List.map_cons, List.cons.injEq] at hqs
              rcases hqs with ⟨hp0_eq, hq1_eq, hqs2_eq⟩
              have hf1_eq : q₁ = f 1 := Option.some.inj (hget 0)
              refine ⟨(List.finRange rest.length).map fun j ↦ match rest[j.val] with
                  | .terminal a => (false, a.val)
                  | .nonterminal B =>
                    (true, bhEnc (G.numNT + 1) (D.numStates + 1)
                      (f j.succ.castSucc).val B.val (f j.succ.succ).val), ?_, ?_⟩
              · rw [ih (q1 :: qs2) hqs_tail]
                refine ⟨q₁, qList', by simp [hq1_eq, hqs2_eq], fun i ↦ f i.succ, hf1_eq.symm,
                  fun j ↦ hget j.succ, by simpa using hlen, fun j ↦ hst j.succ, rfl⟩
              · simp [List.finRange_succ, hf0, ← hp0_eq, ← hf1_eq, ← hq1_eq]

/-- `finCFGInterDFA G D` generates `G.toCFG.language ⊓ D.toDFA.accepts`
(when `D.numAlpha = G.numT`). -/
theorem finCFGInterDFA_language (G : FinCFG) (D : FinDFA) (hα : D.numAlpha = G.numT) :
    (finCFGInterDFA G D).toCFG.language =
      G.toCFG.language ⊓
        ({ w : List (Fin G.numT) | w.map (fun a ↦ hα.symm ▸ a) ∈ D.toDFA.accepts } :
          Language (Fin G.numT)) := by
  let D' : DFA (Fin G.numT) (Fin (D.numStates + 1)) :=
    { start := D.toDFA.start
      accept := D.toDFA.accept
      step := fun q a ↦ D.toDFA.step q (hα.symm ▸ a) }
  have hD'_acc : D'.accepts =
      ({ w : List (Fin G.numT) | w.map (fun a ↦ hα.symm ▸ a) ∈ D.toDFA.accepts } :
        Language (Fin G.numT)) := by
    ext w
    change D'.eval w ∈ D'.accept ↔ w.map (fun a ↦ hα.symm ▸ a) ∈ D.toDFA.accepts
    rw [DFA.mem_accepts]
    have haux : ∀ q, D'.evalFrom q w = D.toDFA.evalFrom q (w.map fun a ↦ hα.symm ▸ a) := by
      induction w with
      | nil => intro q; rfl
      | cons a ws ih =>
        intro q; rw [DFA.evalFrom_cons, List.map_cons, DFA.evalFrom_cons]; exact ih _
    exact Iff.of_eq (congrArg (· ∈ D.toDFA.accept) (haux D.toDFA.start))
  rw [← hD'_acc]
  let N := G.numNT + 1
  let M := D.numStates + 1
  let eNT : Option (Fin M × G.toCFG.NT × Fin M) → (finCFGInterDFA G D).toCFG.NT
    | none => ⟨M * N * M, Nat.lt_succ_self _⟩
    | some (p, A, q) =>
      ⟨bhEnc N M p.val A.val q.val, Nat.lt_succ_of_lt (bhEnc_lt p.isLt A.isLt q.isLt)⟩
  have heNT_inj : Function.Injective eNT := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some t =>
        rcases t with ⟨p, A, q⟩
        have hlt : bhEnc N M p.val A.val q.val < M * N * M := bhEnc_lt p.isLt A.isLt q.isLt
        have hval : M * N * M = bhEnc N M p.val A.val q.val := congrArg Fin.val hxy
        omega
    | some t₁ =>
      cases y with
      | none =>
        rcases t₁ with ⟨p, A, q⟩
        have hlt : bhEnc N M p.val A.val q.val < M * N * M := bhEnc_lt p.isLt A.isLt q.isLt
        have hval : bhEnc N M p.val A.val q.val = M * N * M := congrArg Fin.val hxy
        omega
      | some t₂ =>
        rcases t₁ with ⟨p₁, A₁, q₁⟩
        rcases t₂ with ⟨p₂, A₂, q₂⟩
        have hval : bhEnc N M p₁.val A₁.val q₁.val = bhEnc N M p₂.val A₂.val q₂.val :=
          congrArg Fin.val hxy
        rcases bhEnc_inj A₁.isLt q₁.isLt A₂.isLt q₂.isLt hval with ⟨hp, hA, hq⟩
        rw [Fin.ext hp, Fin.ext hA, Fin.ext hq]
  let bhRHS : (xs : List (Symbol (Fin G.numT) G.toCFG.NT)) →
      (Fin (xs.length + 1) → Fin M) →
      List (Symbol (Fin G.numT) (finCFGInterDFA G D).toCFG.NT) :=
    fun xs f ↦ (List.finRange xs.length).map fun i ↦ match xs[i.val] with
      | .terminal a => .terminal a
      | .nonterminal B => .nonterminal (eNT (some (f i.castSucc, B, f i.succ)))
  have hmem_enc : ∀ r : ContextFreeRule (Fin G.numT) (finCFGInterDFA G D).toCFG.NT,
      r ∈ (finCFGInterDFA G D).toCFG.rules ↔
        (r.input.val, r.output.map fun s ↦ match s with
          | .terminal a => (false, a.val)
          | .nonterminal A => (true, A.val)) ∈ finCFGInterDFARules G D := fun r ↦ by
    have h := FinCFG.mem_toCFG_rules_iff (finCFGInterDFA G D) r
    refine h.trans ?_
    have hmap : r.output.map FinCFG.encodeSym = r.output.map fun s ↦ match s with
        | .terminal a => (false, a.val)
        | .nonterminal A => (true, A.val) :=
      List.map_congr_left fun s _ ↦ by cases s <;> rfl
    change (r.input.val, r.output.map FinCFG.encodeSym) ∈ finCFGInterDFARules G D ↔ _
    rw [hmap]
  have hrules_iff : ∀ r : ContextFreeRule (Fin G.numT) (finCFGInterDFA G D).toCFG.NT,
      r ∈ (finCFGInterDFA G D).toCFG.rules ↔
        (∃ q ∈ D'.accept,
          r = ⟨eNT none, [.nonterminal (eNT (some (D'.start, G.toCFG.initial, q)))]⟩) ∨
        (∃ rG ∈ G.toCFG.rules, ∃ f : Fin (rG.output.length + 1) → Fin M,
          (∀ i : Fin rG.output.length, match rG.output[i.val] with
            | .terminal a => f i.succ = D'.step (f i.castSucc) a
            | .nonterminal _ => True) ∧
          r = ⟨eNT (some (f 0, rG.input, f (Fin.last rG.output.length))),
            bhRHS rG.output f⟩) := by
    intro r
    rw [hmem_enc r]
    simp only [finCFGInterDFARules, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq, List.mem_flatMap]
    constructor
    · rintro (⟨q, ⟨hq_acc, hq_lt⟩, hreq⟩ | ⟨rawR, hraw_mem, hbh⟩)
      · left
        refine ⟨⟨q, hq_lt⟩, hq_acc, ?_⟩
        cases r with
        | mk inp out =>
          simp only [Prod.mk.injEq] at hreq
          rcases hreq with ⟨hin, hout⟩
          have hin' : inp = eNT none := Fin.ext hin.symm
          have hout' : out =
              [Symbol.nonterminal (eNT (some (D'.start, G.toCFG.initial, ⟨q, hq_lt⟩)))] := by
            cases out with
            | nil => simp at hout
            | cons s os =>
              cases os with
              | cons _ _ => simp at hout
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq] at hout
                cases s with
                | terminal _ => simp at hout
                | nonterminal X =>
                  simp only [Prod.mk.injEq, true_and] at hout
                  exact congrArg (fun z ↦ [Symbol.nonterminal z]) (Fin.ext hout.1.symm)
          rw [hin', hout']
      · right
        unfold bhRuleImagesRaw at hbh; dsimp only at hbh
        split_ifs at hbh with hval
        · rcases (FinCFG.validRule_iff_exists_decode rawR).mp hval with ⟨rG, rfl⟩
          have hrG_mem : rG ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff rG).mpr hraw_mem
          rw [List.mem_filterMap] at hbh
          rcases hbh with ⟨qs, hqs_sec, hopt⟩
          rw [List.mem_sections] at hqs_sec
          have hqs_lt : ∀ q ∈ qs, q < M := by
            intro q hq
            rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
            have hlen := hqs_sec.length_eq
            have hrel := (List.forall₂_iff_get.mp hqs_sec).2 i hi (by rw [← hlen]; exact hi)
            simp only [List.get_eq_getElem, List.getElem_replicate, List.mem_range] at hrel
            exact hrel
          cases hhd : qs.head? with
          | none => rw [hhd] at hopt; cases hopt
          | some p0 =>
            cases hlast : qs.getLast? with
            | none => rw [hhd, hlast] at hopt; cases hopt
            | some qf =>
              simp only [FinCFG.encodeRule_eq] at hopt
              cases hzip : bhZipSymsRaw G.numNT D.numStates D.trans
                  (rG.output.map FinCFG.encodeSym) qs with
              | none => rw [hhd, hlast, hzip] at hopt; cases hopt
              | some outRaw =>
                rw [hhd, hlast, hzip] at hopt; simp only [Option.some.injEq] at hopt
                rcases (bhZipSymsRaw_eq_some_iff G D hα rG.output qs hqs_lt outRaw).mp hzip with
                  ⟨p₀, qList, hqs_eq, f, hf0, hget, hlen, hst, rfl⟩
                have hp0_eq : p0 = (f 0).val := by rw [hqs_eq] at hhd; cases hhd; rw [hf0]
                have hqf_eq : qf = (f (Fin.last rG.output.length)).val := by
                  rw [hqs_eq] at hlast
                  cases hqL : qList with
                  | nil =>
                    rw [hqL] at hlast hlen
                    simp only [List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
                    have hlast0 : Fin.last rG.output.length = 0 := Fin.ext hlen.symm
                    rw [hlast0, ← hlast, hf0]
                  | cons q1 qr =>
                    have hne : (q1 :: qr).map Fin.val ≠ [] := by simp
                    rw [hqL, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_getElem?] at hlast
                    have hidx : rG.output.length - 1 < rG.output.length := by
                      rw [← hlen, hqL]; simp
                    have hget_last := hget ⟨rG.output.length - 1, hidx⟩
                    rw [hqL] at hget_last hlen
                    have hlen_map : ((q1 :: qr).map Fin.val).length - 1 = rG.output.length - 1 := by
                      simp only [List.length_map, hlen]
                    rw [hlen_map, List.getElem?_map, hget_last] at hlast
                    simp only [Option.map_some, Option.some.injEq] at hlast
                    rw [← hlast]
                    congr 1; apply congrArg f; apply Fin.ext; dsimp; omega
                refine ⟨rG, hrG_mem, f, hst, ?_⟩
                cases r with
                | mk inp out =>
                  simp only [Prod.mk.injEq] at hopt
                  rcases hopt with ⟨hin, hout⟩
                  have hin' : inp = eNT (some (f 0, rG.input, f (Fin.last rG.output.length))) := by
                    apply Fin.ext; dsimp [eNT]; rw [← hin, hp0_eq, hqf_eq]
                  let encS : Symbol (Fin G.numT) (finCFGInterDFA G D).toCFG.NT → Bool × ℕ
                    | .terminal a => (false, a.val)
                    | .nonterminal A => (true, A.val)
                  have henc_inj : Function.Injective encS := by
                    intro s₁ s₂ h
                    cases s₁ <;> cases s₂ <;> simp only [encS, Prod.mk.injEq, Bool.false_eq_true,
                      Bool.true_eq_false, false_and, true_and, Symbol.terminal.injEq,
                      Symbol.nonterminal.injEq] at h ⊢
                    · exact Fin.ext h
                    · exact Fin.ext h
                  have hout' : out = bhRHS rG.output f := by
                    apply (List.map_injective_iff (f := encS)).mpr henc_inj
                    rw [← hout]; simp only [bhRHS, List.map_map]
                    refine List.map_congr_left fun i _ ↦ ?_
                    change _ = encS (match rG.output[i.val] with
                      | .terminal a => .terminal a
                      | .nonterminal B => .nonterminal (eNT (some (f i.castSucc, B, f i.succ))))
                    cases rG.output[i.val] <;> rfl
                  rw [hin', hout']
                  rfl
        · cases hbh
    · rintro (⟨q, hq_acc, rfl⟩ | ⟨rG, hrG_mem, f, hf_step, rfl⟩)
      · left
        refine ⟨q.val, ⟨hq_acc, q.isLt⟩, ?_⟩
        simp [eNT, D', FinDFA.toDFA_start, FinCFG.toCFG_initial, M, N]
      · right
        refine ⟨FinCFG.encodeRule rG, (G.mem_toCFG_rules_iff rG).mp hrG_mem, ?_⟩
        unfold bhRuleImagesRaw; dsimp only
        have hval : FinCFG.validRule G.numT G.numNT (FinCFG.encodeRule rG) = true :=
          (FinCFG.validRule_iff_exists_decode _).mpr ⟨rG, rfl⟩
        simp only [hval, ↓reduceIte, List.mem_filterMap]
        let qList : List (Fin M) := (List.finRange rG.output.length).map fun i ↦ f i.succ
        let qs : List ℕ := (f 0).val :: qList.map Fin.val
        have hqs_lt : ∀ q ∈ qs, q < M := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact (f 0).isLt
          · rcases List.mem_map.mp hq' with ⟨x, _, rfl⟩; exact x.isLt
        have hqs_len : qs.length = (FinCFG.encodeRule rG).2.length + 1 := by
          simp only [qs, qList, FinCFG.encodeRule_toCFG, List.length_cons, List.length_map,
            List.length_finRange]
          exact congrArg (· + 1) (List.length_map (f := FinCFG.encodeSym) (as := rG.output)).symm
        refine ⟨qs, ?_, ?_⟩
        · rw [List.mem_sections, List.forall₂_iff_get]
          refine ⟨by simp [hqs_len], fun i hi₁ hi₂ ↦ ?_⟩
          simp only [List.get_eq_getElem, List.getElem_replicate, List.mem_range]
          exact hqs_lt qs[i] (List.getElem_mem hi₁)
        · have hzip : bhZipSymsRaw G.numNT D.numStates D.trans (rG.output.map FinCFG.encodeSym) qs =
              some ((List.finRange rG.output.length).map fun i ↦ match rG.output[i.val] with
                | .terminal a => (false, a.val)
                | .nonterminal B => (true, bhEnc N M (f i.castSucc).val B.val (f i.succ).val)) := by
            rw [bhZipSymsRaw_eq_some_iff G D hα rG.output qs hqs_lt]
            refine ⟨f 0, qList, rfl, f, rfl, fun i ↦ ?_,
              by simp only [qList, List.length_map, List.length_finRange]; rfl,
              fun i ↦ hf_step i, rfl⟩
            have hlt_fr : i.val < (List.finRange rG.output.length).length := by
              rw [List.length_finRange]; exact i.isLt
            simp only [qList, List.getElem?_map, List.getElem?_eq_getElem hlt_fr,
              List.getElem_finRange, Option.map_some]
            rfl
          have hhd : qs.head? = some (f 0).val := rfl
          have hlast : qs.getLast? = some (f (Fin.last rG.output.length)).val := by
            cases hqL : qList with
            | nil =>
              have hr0 : rG.output.length = 0 := by
                have hlen0 := congrArg List.length hqL
                simpa only [qList, List.length_map, List.length_finRange, List.length_nil]
                  using hlen0
              have hlast0 : Fin.last rG.output.length = 0 :=
                Fin.ext (show (Fin.last rG.output.length).val = (0 : Fin _).val from hr0)
              simp [qs, hqL, hlast0]
            | cons q1 qr =>
              have hne : (q1 :: qr).map Fin.val ≠ [] := by simp
              simp only [qs, hqL, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_getElem?]
              have hlen : (q1 :: qr).length = rG.output.length := by
                rw [← hqL]; simp only [qList, List.length_map, List.length_finRange]
              have hidx : rG.output.length - 1 < rG.output.length := by rw [← hlen]; simp
              have hget : (q1 :: qr)[rG.output.length - 1]? =
                  some (f (Fin.succ ⟨rG.output.length - 1, hidx⟩)) := by
                rw [← hqL]
                have hlt_fr : rG.output.length - 1 < (List.finRange rG.output.length).length := by
                  rw [List.length_finRange]; exact hidx
                simp only [qList, List.getElem?_map, List.getElem?_eq_getElem hlt_fr,
                  List.getElem_finRange, Option.map_some]
                rfl
              have hlen_m : ((q1 :: qr).map Fin.val).length - 1 = rG.output.length - 1 := by
                simp only [List.length_map, hlen]
              rw [hlen_m, List.getElem?_map, hget]
              simp only [Option.map_some, Option.some.injEq]
              congr 1; apply congrArg f; apply Fin.ext; dsimp; omega
          simp only [FinCFG.encodeRule_toCFG] at hzip ⊢
          rw [hhd, hlast, hzip]
          simp only [Option.some.injEq, Prod.mk.injEq, eNT, bhRHS, List.map_map]
          refine ⟨rfl, List.map_congr_left fun i _ ↦ ?_⟩
          dsimp only [Function.comp_apply]
          cases rG.output[i.val] <;> rfl
  have hbhRHS_nil : ∀ f : Fin 1 → Fin M, bhRHS [] f = [] := fun _ ↦ rfl
  have hbhRHS_cons : ∀ (y : Symbol (Fin G.numT) G.toCFG.NT)
      (yr : List (Symbol (Fin G.numT) G.toCFG.NT))
      (f : Fin ((y :: yr).length + 1) → Fin M),
      bhRHS (y :: yr) f =
        (match y with
          | .terminal a => .terminal a
          | .nonterminal B => .nonterminal (eNT (some (f 0, B, f 1)))) ::
        bhRHS yr (fun i ↦ f i.succ) := by
    intro y yr f
    simp only [bhRHS, List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · cases y <;> simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_apply, Fin.val_succ, List.getElem_cons_succ]
      cases yr[i.val] <;> simp
  have hinit_eq : (finCFGInterDFA G D).toCFG.initial = eNT none := by
    apply Fin.ext
    simp [finCFGInterDFA, FinCFG.toCFG_initial, eNT, M, N]
  have hfwd : ∀ (sz : ℕ),
      (∀ {s : Symbol (Fin G.numT) (finCFGInterDFA G D).toCFG.NT}
          (t : ParseTree (finCFGInterDFA G D).toCFG s), t.size ≤ sz →
        (∀ p A q, s = .nonterminal (eNT (some (p, A, q))) →
          G.toCFG.Derives [.nonterminal A] (t.yield.map Symbol.terminal) ∧
          D'.evalFrom p t.yield = q) ∧
        (s = .nonterminal (eNT none) →
          G.toCFG.Derives [.nonterminal G.toCFG.initial] (t.yield.map Symbol.terminal) ∧
          t.yield ∈ D'.accepts)) ∧
      (∀ {xs : List (Symbol (Fin G.numT) (finCFGInterDFA G D).toCFG.NT)}
          (ch : ParseForest (finCFGInterDFA G D).toCFG xs), ch.size ≤ sz →
        ∀ (ys : List (Symbol (Fin G.numT) G.toCFG.NT)) (f : Fin (ys.length + 1) → Fin M),
          xs = bhRHS ys f →
          (∀ i : Fin ys.length, match ys[i.val] with
            | .terminal a => f i.succ = D'.step (f i.castSucc) a
            | .nonterminal _ => True) →
          G.toCFG.Derives ys (ch.yield.map Symbol.terminal) ∧
          D'.evalFrom (f 0) ch.yield = f (Fin.last ys.length)) := by
    intro sz; induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun ch hs ↦ ?_⟩
      · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
      · match ch, hs with
        | .nil, _ =>
          intro ys f hxs _
          cases ys with
          | nil =>
            exact ⟨by simp only [ParseForest.yield_nil, List.map_nil]
                      exact Relation.ReflTransGen.refl, by simp⟩
          | cons y yr => rw [hbhRHS_cons] at hxs; cases hxs
        | .cons _ _, hs => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs ↦ ?_, fun ch hs ↦ ?_⟩
      · match t, hs with
        | .leaf _, _ => exact ⟨fun _ _ _ h ↦ (by cases h), fun h ↦ (by cases h)⟩
        | .node r hr children, hs =>
          simp only [ParseTree.size_node] at hs
          rcases (hrules_iff r).mp hr with
            ⟨qf, hqf, rfl⟩ | ⟨rG, hrG, f, hst, rfl⟩
          · refine ⟨fun p A q h ↦ ?_, fun _ ↦ ?_⟩
            · dsimp only at h; rw [Symbol.nonterminal.injEq] at h
              have hnone := @heNT_inj none (some (p, A, q)) h; cases hnone
            · match children, hs with
              | .cons head .nil, hs =>
                simp only [ParseForest.size_cons, ParseForest.size_nil] at hs
                have hhd := (ih.1 head (by omega)).1 D'.start G.toCFG.initial qf rfl
                simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseForest.yield_nil,
                  List.append_nil]
                exact ⟨hhd.1, by simpa [DFA.mem_accepts, DFA.eval, hhd.2] using hqf⟩
          · refine ⟨fun p A q h ↦ ?_, fun h ↦ ?_⟩
            · dsimp only at h; rw [Symbol.nonterminal.injEq] at h
              have heq := @heNT_inj (some (f 0, rG.input, f (Fin.last rG.output.length)))
                (some (p, A, q)) h
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl⟩
              have hch := ih.2 children (by omega) rG.output f rfl hst
              simp only [ParseTree.yield_node]
              exact ⟨Relation.ReflTransGen.head ⟨rG, hrG, ContextFreeRule.Rewrites.input_output⟩
                hch.1, hch.2⟩
            · dsimp only at h; rw [Symbol.nonterminal.injEq] at h
              have hnone := @heNT_inj (some (f 0, rG.input, f (Fin.last rG.output.length)))
                none h; cases hnone
      · match ch, hs with
        | .nil, _ =>
          intro ys f hxs _
          cases ys with
          | nil =>
            exact ⟨by simp only [ParseForest.yield_nil, List.map_nil]
                      exact Relation.ReflTransGen.refl, by simp⟩
          | cons y yr => rw [hbhRHS_cons] at hxs; cases hxs
        | .cons head tail, hs =>
          simp only [ParseForest.size_cons] at hs
          intro ys f hxs hst
          cases ys with
          | nil => rw [hbhRHS_nil] at hxs; cases hxs
          | cons y yr =>
            rw [hbhRHS_cons] at hxs
            rcases List.cons.inj hxs with ⟨hhead_eq, htail_eq⟩
            have htail_ih := ih.2 tail (by omega) yr (fun i ↦ f i.succ) htail_eq
              (fun j ↦ hst j.succ)
            cases y with
            | terminal a =>
              dsimp only at hhead_eq
              subst hhead_eq
              match head with
              | .leaf _ =>
                have hstep0 : f 1 = D'.step (f 0) a := hst 0
                simp only [ParseForest.yield_cons, ParseTree.yield_leaf, List.singleton_append,
                  List.map_cons, DFA.evalFrom_cons]
                refine ⟨htail_ih.1.append_left [Symbol.terminal a], ?_⟩
                rw [← hstep0]; exact htail_ih.2
            | nonterminal B =>
              dsimp only at hhead_eq
              have hhd := (ih.1 head (by omega)).1 (f 0) B (f 1) hhead_eq
              simp only [ParseForest.yield_cons, List.map_append, DFA.evalFrom_of_append]
              refine ⟨(hhd.1.append_right yr).trans (htail_ih.1.append_left _), ?_⟩
              rw [hhd.2]; exact htail_ih.2
  have hback : ∀ (sz : ℕ),
      (∀ {s : Symbol (Fin G.numT) G.toCFG.NT} (t : ParseTree G.toCFG s), t.size ≤ sz →
        ∀ (A : G.toCFG.NT) (p : Fin M), s = .nonterminal A →
          (finCFGInterDFA G D).toCFG.Derives
            [.nonterminal (eNT (some (p, A, D'.evalFrom p t.yield)))]
            (t.yield.map Symbol.terminal)) ∧
      (∀ {ys : List (Symbol (Fin G.numT) G.toCFG.NT)} (ch : ParseForest G.toCFG ys),
        ch.size ≤ sz →
        ∀ (p : Fin M), ∃ f : Fin (ys.length + 1) → Fin M,
          f 0 = p ∧
          f (Fin.last ys.length) = D'.evalFrom p ch.yield ∧
          (∀ i : Fin ys.length, match ys[i.val] with
            | .terminal a => f i.succ = D'.step (f i.castSucc) a
            | .nonterminal _ => True) ∧
          (finCFGInterDFA G D).toCFG.Derives (bhRHS ys f) (ch.yield.map Symbol.terminal)) := by
    intro sz; induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun ch hs ↦ ?_⟩
      · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
      · match ch, hs with
        | .nil, _ =>
          intro p
          exact ⟨fun _ ↦ p, rfl, by simp, fun i ↦ i.elim0,
            by simp only [hbhRHS_nil, ParseForest.yield_nil, List.map_nil]
               exact Relation.ReflTransGen.refl⟩
        | .cons _ _, hs => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs ↦ ?_, fun ch hs ↦ ?_⟩
      · match t, hs with
        | .leaf _, _ => intro _ _ h; cases h
        | .node rG hrG children, hs =>
          simp only [ParseTree.size_node] at hs
          intro A p hA
          rcases Symbol.nonterminal.inj hA with rfl
          rcases ih.2 children (by omega) p with ⟨f, hf0, hflast, hst, hderiv⟩
          have hr_mem : (⟨eNT (some (f 0, rG.input, f (Fin.last rG.output.length))),
              bhRHS rG.output f⟩ :
              ContextFreeRule (Fin G.numT) (finCFGInterDFA G D).toCFG.NT) ∈
              (finCFGInterDFA G D).toCFG.rules :=
            (hrules_iff _).mpr (Or.inr ⟨rG, hrG, f, hst, rfl⟩)
          simp only [ParseTree.yield_node]
          rw [← hflast, ← hf0]
          exact Relation.ReflTransGen.head ⟨_, hr_mem, ContextFreeRule.Rewrites.input_output⟩ hderiv
      · match ch, hs with
        | .nil, _ =>
          intro p
          exact ⟨fun _ ↦ p, rfl, by simp, fun i ↦ i.elim0,
            by simp only [hbhRHS_nil, ParseForest.yield_nil, List.map_nil]
               exact Relation.ReflTransGen.refl⟩
        | .cons head tail, hs =>
          simp only [ParseForest.size_cons] at hs
          intro p
          match head, hs with
          | .leaf a, hs =>
            rcases ih.2 tail (by omega) (D'.step p a) with ⟨f', hf'0, hf'last, hst', hd'⟩
            let f : Fin (_ + 1 + 1) → Fin M := Fin.cons p f'
            refine ⟨f, rfl, ?_, ?_, ?_⟩
            · simp only [ParseForest.yield_cons, ParseTree.yield_leaf, List.singleton_append,
                DFA.evalFrom_cons, f, ← hf'last]
              rfl
            · intro i; refine Fin.cases ?_ (fun j ↦ hst' j) i
              simp [List.getElem_cons_zero, Fin.castSucc_zero, f, hf'0]
            · rw [hbhRHS_cons]
              simp only [ParseForest.yield_cons, ParseTree.yield_leaf, List.singleton_append,
                List.map_cons]
              exact hd'.append_left [Symbol.terminal a]
          | .node rG hrG chH, hs =>
            have hhd := ih.1 (.node rG hrG chH) (by omega) rG.input p rfl
            let rMid := D'.evalFrom p chH.yield
            rcases ih.2 tail (by omega) rMid with ⟨f', hf'0, hf'last, hst', hd'⟩
            let f : Fin (_ + 1 + 1) → Fin M := Fin.cons p f'
            refine ⟨f, rfl, ?_, ?_, ?_⟩
            · simp only [ParseForest.yield_cons, ParseTree.yield_node, DFA.evalFrom_of_append, f]
              exact hf'last
            · intro i; refine Fin.cases trivial (fun j ↦ hst' j) i
            · rw [hbhRHS_cons]
              simp only [ParseForest.yield_cons, List.map_append]
              have h1 : (finCFGInterDFA G D).toCFG.Derives
                  [.nonterminal (eNT (some (f 0, rG.input, f 1)))]
                  ((ParseTree.node rG hrG chH).yield.map Symbol.terminal) := by
                simpa [f, hf'0, rMid] using hhd
              exact (h1.append_right _).trans (hd'.append_left _)
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (finCFGInterDFA G D).toCFG.Derives _ _ ↔ w ∈ G.toCFG.language ∧ w ∈ D'.accepts
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro hd
    rcases derives_iff_exists_cfgDeriv.mp hd with ⟨k, hdk⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hdk with ⟨t, hy, _⟩
    rw [← hy]
    exact (hfwd t.size).1 t le_rfl |>.2 (congrArg Symbol.nonterminal hinit_eq)
  · rintro ⟨hdG, hacc⟩
    rcases derives_iff_exists_cfgDeriv.mp hdG with ⟨k, hdk⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hdk with ⟨t, hy, _⟩
    have htr := (hback t.size).1 t le_rfl G.toCFG.initial D'.start rfl
    rw [hy] at htr
    have hr_mem : (⟨eNT none,
        [.nonterminal (eNT (some (D'.start, G.toCFG.initial, D'.evalFrom D'.start w)))]⟩ :
        ContextFreeRule (Fin G.numT) (Fin (M * N * M + 1))) ∈
        (finCFGInterDFA G D).toCFG.rules :=
      (hrules_iff _).mpr (Or.inl ⟨D'.evalFrom D'.start w, hacc, rfl⟩)
    rw [hinit_eq]
    exact Relation.ReflTransGen.head ⟨_, hr_mem, ContextFreeRule.Rewrites.input_output⟩ htr

/-! ### Primitivity of `finCFGInterDFA` on flat raw tuples -/

private abbrev BHParams := ℕ × ℕ × List (ℕ × ℕ × ℕ)

private lemma primrec_bhEnc :
    Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ bhEnc t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold bhEnc
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

private def bhStepFold (bp : BHParams)
    (acc : Option (List (Bool × ℕ)) × List ℕ) (s : Bool × ℕ) :
    Option (List (Bool × ℕ)) × List ℕ :=
  match acc.1, acc.2 with
  | some out, q :: p :: qs' =>
    if s.1 then (some ((true, bhEnc (bp.1 + 1) (bp.2.1 + 1) p s.2 q) :: out), p :: qs')
    else if q = dfaLookupRaw bp.2.1 bp.2.2 p s.2 then (some ((false, s.2) :: out), p :: qs')
    else (none, [])
  | _, _ => (none, [])

private lemma primrec_bhStepFold :
    Primrec₂ (fun (bp : BHParams) (st : (Option (List (Bool × ℕ)) × List ℕ) × (Bool × ℕ)) ↦
      bhStepFold bp st.1 st.2) := by
  let U := BHParams × ((Option (List (Bool × ℕ)) × List ℕ) × (Bool × ℕ))
  have hhd : Primrec (List.head? : List ℕ → Option ℕ) :=
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
  have htl : Primrec (List.tail : List ℕ → List ℕ) :=
    (Primrec.list_drop.comp (Primrec.const 1) Primrec.id).of_eq fun l ↦ by cases l <;> rfl
  have hbp : Primrec (fun u : U ↦ u.1) := Primrec.fst
  have hst : Primrec (fun u : U ↦ u.2) := Primrec.snd
  have hnt := Primrec.fst.comp hbp
  have hns := Primrec.fst.comp (Primrec.snd.comp hbp)
  have htr := Primrec.snd.comp (Primrec.snd.comp hbp)
  have hacc1 := Primrec.fst.comp (Primrec.fst.comp hst)
  have hacc2 := Primrec.snd.comp (Primrec.fst.comp hst)
  have hs := Primrec.snd.comp hst
  have hqOpt := hhd.comp hacc2
  have htl1 := htl.comp hacc2
  have hpOpt := hhd.comp htl1
  have hok : PrimrecPred (fun u : U ↦ u.2.1.1.isSome = true ∧ u.2.1.2.length ≥ 2) :=
    (Primrec.eq.comp (Primrec.option_isSome.comp hacc1) (Primrec.const true)).and
      (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp hacc2))
  have hout := Primrec.option_getD.comp hacc1 (Primrec.const [])
  have hq := Primrec.option_getD.comp hqOpt (Primrec.const 0)
  have hp := Primrec.option_getD.comp hpOpt (Primrec.const 0)
  have henc := primrec_bhEnc.comp
    (((Primrec.succ.comp hnt).pair (Primrec.succ.comp hns)).pair
      (hp.pair ((Primrec.snd.comp hs).pair hq)))
  have hlk := primrec_dfaLookupRaw.comp ((hns.pair htr).pair (hp.pair (Primrec.snd.comp hs)))
  have htrue := (Primrec.option_some.comp
    (Primrec.list_cons.comp ((Primrec.const true).pair henc) hout)).pair htl1
  have hfalse := Primrec.ite (Primrec.eq.comp hq hlk)
    ((Primrec.option_some.comp
      (Primrec.list_cons.comp ((Primrec.const false).pair (Primrec.snd.comp hs)) hout)).pair htl1)
    (Primrec.const (none, []))
  have hbody := Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp hs) (Primrec.const true)) htrue hfalse
  refine (Primrec.ite hok hbody (Primrec.const (none, []))).to₂.of_eq fun bp ⟨⟨o, qs⟩, ⟨b, x⟩⟩ ↦ ?_
  cases o with
  | none => simp [bhStepFold]
  | some out =>
    cases qs with
    | nil => simp [bhStepFold]
    | cons q rest =>
      cases rest with
      | nil => simp [bhStepFold]
      | cons p qs' =>
        cases b
        · simp only [bhStepFold, Option.isSome_some, List.length_cons, ge_iff_le,
            Nat.reduceLeDiff, and_self, ↓reduceIte, Bool.false_eq_true, List.head?_cons,
            Option.getD_some, List.tail_cons]
          by_cases hqeq : q = dfaLookupRaw bp.2.1 bp.2.2 p x <;> simp [hqeq]
        · simp [bhStepFold]

private lemma primrec_bhZipSymsRaw :
    Primrec (fun x : BHParams × (List (Bool × ℕ) × List ℕ) ↦
      bhZipSymsRaw x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  have hinit : Primrec (fun x : BHParams × (List (Bool × ℕ) × List ℕ) ↦
      match x.2.2.reverse with
      | [] => (none, ([] : List ℕ))
      | q :: qs => (some ([] : List (Bool × ℕ)), q :: qs)) :=
    (Primrec.list_casesOn (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (none, []))
      ((Primrec.const (some ([] : List (Bool × ℕ)))).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun x ↦ by
      cases x.2.2.reverse <;> rfl
  have hfold := Primrec.list_foldl
    (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)) hinit
    (primrec_bhStepFold.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hcheck := Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
    (Primrec.fst.comp hfold) (Primrec.const none)
  refine hcheck.of_eq fun ⟨bp, rhs, qs⟩ ↦ ?_
  have hspec : ∀ (l : List (Bool × ℕ)) (zs : List ℕ), zs.length = l.length + 1 →
      ∀ (init : List (Bool × ℕ)) (tail : List ℕ),
        l.reverse.foldl (bhStepFold bp) (some init, zs.reverse ++ tail) =
        match bhZipSymsRaw bp.1 bp.2.1 bp.2.2 l zs with
        | some out => (some (out ++ init), zs.take 1 ++ tail)
        | none => (none, []) := by
    intro l; induction l with
    | nil =>
      intro zs hlen init tail
      cases zs with
      | nil => simp at hlen
      | cons z rest => cases rest with | nil => simp [bhZipSymsRaw] | cons _ _ => simp at hlen
    | cons s rest ih =>
      intro zs hlen init tail
      cases zs with
      | nil => simp at hlen
      | cons p zs1 =>
        cases zs1 with
        | nil => simp at hlen
        | cons q zs2 =>
          have hrev : (p :: q :: zs2).reverse ++ tail = (q :: zs2).reverse ++ (p :: tail) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrev, List.reverse_cons (a := s), List.foldl_append,
            ih (q :: zs2) (by simpa using hlen) init (p :: tail)]
          cases hsub : bhZipSymsRaw bp.1 bp.2.1 bp.2.2 rest (q :: zs2) with
          | none => cases s with | mk b x => cases b <;> simp [bhZipSymsRaw, bhStepFold, hsub]
          | some out =>
            cases s with
            | mk b x =>
              cases b with
              | true => simp [bhZipSymsRaw, bhStepFold, hsub]
              | false =>
                simp only [bhZipSymsRaw, hsub, Option.map_some, List.foldl_cons, bhStepFold,
                  List.take_succ_cons, List.take_zero, List.singleton_append, Bool.false_eq_true,
                  ↓reduceIte]
                split_ifs <;> rfl
  by_cases hlen : qs.length = rhs.length + 1
  · simp only [hlen, ↓reduceIte]
    cases hqr : qs.reverse with
    | nil => have : qs.length = 0 := by rw [← List.length_reverse, hqr]; rfl
             omega
    | cons q0 qrest =>
      have hs := hspec rhs qs hlen [] []
      rw [List.append_nil, hqr] at hs; rw [hs]
      cases bhZipSymsRaw bp.1 bp.2.1 bp.2.2 rhs qs <;> simp
  · simp only [hlen, ↓reduceIte]
    symm
    have hnone : ∀ l zs, zs.length ≠ l.length + 1 →
        bhZipSymsRaw bp.1 bp.2.1 bp.2.2 l zs = none := by
      intro l; induction l with
      | nil =>
        intro zs h; cases zs with
        | nil => rfl
        | cons _ rest => cases rest with | nil => simp at h | cons _ _ => rfl
      | cons s rest ih =>
        intro zs h; cases zs with
        | nil => cases s with | mk b _ => cases b <;> rfl
        | cons p zs1 =>
          cases zs1 with
          | nil => cases s with | mk b _ => cases b <;> rfl
          | cons q zs2 =>
            have hne : (q :: zs2).length ≠ rest.length + 1 := by simp at h ⊢; omega
            cases s with | mk b x => cases b <;> simp [bhZipSymsRaw, ih _ hne]
    exact hnone rhs qs hlen

private lemma primrec_bhRuleImagesRaw :
    Primrec₂ (fun (p : (ℕ × ℕ) × (ℕ × List (ℕ × ℕ × ℕ))) (r : ℕ × List (Bool × ℕ)) ↦
      bhRuleImagesRaw p.1.1 p.1.2 p.2.1 p.2.2 r) := by
  have hvalid : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (nt : ℕ × ℕ) ↦
      FinCFG.validRule nt.1 nt.2 r = true) := by
    have hsym : PrimrecRel (fun (s : Bool × ℕ) (nt : ℕ × ℕ) ↦
        FinCFG.validSym nt.1 nt.2 s = true) := by
      have hb : Primrec (fun u : (Bool × ℕ) × (ℕ × ℕ) ↦ FinCFG.validSym u.2.1 u.2.2 u.1) :=
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).decide
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).decide).of_eq fun ⟨⟨b, x⟩, nt⟩ ↦ by
          cases b <;> simp [FinCFG.validSym_eq]
      exact Primrec.eq.comp hb (Primrec.const true)
    refine ((PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).and
      ((PrimrecRel.forall_mem_list hsym).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
      fun ⟨r, nt⟩ ↦ ?_
    dsimp only
    rw [FinCFG.validRule_eq]
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have hhd : Primrec (List.head? : List ℕ → Option ℕ) :=
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
  have hlast : Primrec (List.getLast? : List ℕ → Option ℕ) :=
    (hhd.comp Primrec.list_reverse).of_eq fun l ↦ List.getLast?_eq_head?_reverse.symm
  let V := ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × List (Bool × ℕ))
  have hseqs : Primrec (fun u : V ↦
      (List.replicate (u.2.2.length + 1) (List.range (u.1.2.1 + 1))).sections) :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp
        (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_range.comp
          (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
  have hopt : Primrec (fun w : V × List ℕ ↦
      match w.2.head?, w.2.getLast?, bhZipSymsRaw w.1.1.1.2 w.1.1.2.1 w.1.1.2.2 w.1.2.2 w.2 with
      | some p0, some qf, some out =>
        some (bhEnc (w.1.1.1.2 + 1) (w.1.1.2.1 + 1) p0 w.1.2.1 qf, out)
      | _, _, _ => none) := by
    have hu : Primrec (fun w : V × List ℕ ↦ w.1) := Primrec.fst
    have hqs : Primrec (fun w : V × List ℕ ↦ w.2) := Primrec.snd
    have hnt := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hu))
    have hns := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hu))
    have htr := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hu))
    have hlhs := Primrec.fst.comp (Primrec.snd.comp hu)
    have hrhs := Primrec.snd.comp (Primrec.snd.comp hu)
    have h1 := hhd.comp hqs
    have h2 := hlast.comp hqs
    have hz := primrec_bhZipSymsRaw.comp ((hnt.pair (hns.pair htr)).pair (hrhs.pair hqs))
    have his := (Primrec.eq.comp (Primrec.option_isSome.comp h1) (Primrec.const true)).and
      ((Primrec.eq.comp (Primrec.option_isSome.comp h2) (Primrec.const true)).and
       (Primrec.eq.comp (Primrec.option_isSome.comp hz) (Primrec.const true)))
    have hp0 := Primrec.option_getD.comp h1 (Primrec.const 0)
    have hqf := Primrec.option_getD.comp h2 (Primrec.const 0)
    have hout := Primrec.option_getD.comp hz (Primrec.const [])
    have henc := primrec_bhEnc.comp
      (((Primrec.succ.comp hnt).pair (Primrec.succ.comp hns)).pair (hp0.pair (hlhs.pair hqf)))
    refine (Primrec.ite his (Primrec.option_some.comp (henc.pair hout))
      (Primrec.const none)).of_eq fun w ↦ ?_
    cases w.2.head? <;> cases w.2.getLast? <;>
      cases bhZipSymsRaw w.1.1.1.2 w.1.1.2.1 w.1.1.2.2 w.1.2.2 w.2 <;> simp
  have hsingle : Primrec₂ (fun (u : V) (qs : List ℕ) ↦
      match (match qs.head?, qs.getLast?,
          bhZipSymsRaw u.1.1.2 u.1.2.1 u.1.2.2 u.2.2 qs with
        | some p0, some qf, some out =>
          some (bhEnc (u.1.1.2 + 1) (u.1.2.1 + 1) p0 u.2.1 qf, out)
        | _, _, _ => none) with
      | none => ([] : List (ℕ × List (Bool × ℕ)))
      | some x => [x]) :=
    ((Primrec.option_casesOn hopt (Primrec.const ([] : List (ℕ × List (Bool × ℕ))))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).to₂).of_eq fun u qs ↦ by
      cases qs.head? <;> cases qs.getLast? <;>
        cases bhZipSymsRaw u.1.1.2 u.1.2.1 u.1.2.2 u.2.2 qs <;> rfl
  have hfm : Primrec (fun u : V ↦
      (List.replicate (u.2.2.length + 1) (List.range (u.1.2.1 + 1))).sections.filterMap fun qs ↦
        match qs.head?, qs.getLast?, bhZipSymsRaw u.1.1.2 u.1.2.1 u.1.2.2 u.2.2 qs with
        | some p0, some qf, some out => some (bhEnc (u.1.1.2 + 1) (u.1.2.1 + 1) p0 u.2.1 qf, out)
        | _, _, _ => none) :=
    (Primrec.list_flatMap hseqs hsingle).of_eq fun u ↦ by
      induction (List.replicate (u.2.2.length + 1) (List.range (u.1.2.1 + 1))).sections with
      | nil => rfl
      | cons qs rest ih =>
        simp only [List.flatMap_cons, List.filterMap_cons, ih]
        cases qs.head? <;> cases qs.getLast? <;>
          cases bhZipSymsRaw u.1.1.2 u.1.2.1 u.1.2.2 u.2.2 qs <;> simp
  exact (Primrec.ite (hvalid.comp Primrec.snd (Primrec.fst.comp Primrec.fst)) hfm
    (Primrec.const [])).to₂.of_eq fun p r ↦ by unfold bhRuleImagesRaw; simp

private abbrev RawCFG' := ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))
private abbrev RawDFA' := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- `finCFGInterDFA` is primitive recursive. -/
theorem primrec_finCFGInterDFA : Primrec₂ finCFGInterDFA := by
  have hraw : Primrec (fun p : RawCFG' × RawDFA' ↦
      FinCFG.equivTuple (finCFGInterDFA
        (FinCFG.equivTuple.symm p.1) (FinDFA.equivTuple.symm p.2))) := by
    have hGnt : Primrec (fun p : RawCFG' × RawDFA' ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    have hGt : Primrec (fun p : RawCFG' × RawDFA' ↦ p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hGinit : Primrec (fun p : RawCFG' × RawDFA' ↦ p.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hGrules : Primrec (fun p : RawCFG' × RawDFA' ↦ p.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hDn : Primrec (fun p : RawCFG' × RawDFA' ↦ p.2.1) := Primrec.fst.comp Primrec.snd
    have hDst : Primrec (fun p : RawCFG' × RawDFA' ↦ p.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hDacc : Primrec (fun p : RawCFG' × RawDFA' ↦ p.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hDtr : Primrec (fun p : RawCFG' × RawDFA' ↦ p.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hN := Primrec.succ.comp hGnt
    have hM := Primrec.succ.comp hDn
    have hMNM := Primrec.nat_mul.comp (Primrec.nat_mul.comp hM hN) hM
    have hstartRules : Primrec (fun p : RawCFG' × RawDFA' ↦
        (p.2.2.2.2.1.filter fun q ↦ decide (q < p.2.1 + 1)).map fun q ↦
          ((p.2.1 + 1) * (p.1.1 + 1) * (p.2.1 + 1),
            [(true, bhEnc (p.1.1 + 1) (p.2.1 + 1)
              (p.2.2.2.1 % (p.2.1 + 1)) (p.1.2.2.1 % (p.1.1 + 1)) q)])) := by
      have hfilt := (PrimrecRel.listFilter
        (PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd)).comp hDacc hM
      have helem : Primrec₂ (fun (c : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (q : ℕ) ↦
          (c.2.1, [(true, bhEnc c.1.1 c.1.2 c.2.2.1 c.2.2.2 q)])) :=
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.list_cons.comp
            ((Primrec.const true).pair
              (primrec_bhEnc.comp ((Primrec.fst.comp Primrec.fst).pair
                ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
                  ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
                    Primrec.snd)))))
            (Primrec.const []))).to₂
      have hc : Primrec (fun p : RawCFG' × RawDFA' ↦
          ((p.1.1 + 1, p.2.1 + 1),
            ((p.2.1 + 1) * (p.1.1 + 1) * (p.2.1 + 1),
              p.2.2.2.1 % (p.2.1 + 1), p.1.2.2.1 % (p.1.1 + 1)))) :=
        (hN.pair hM).pair (hMNM.pair
          ((Primrec.nat_mod.comp hDst hM).pair (Primrec.nat_mod.comp hGinit hN)))
      exact Primrec.list_map hfilt (helem.comp (hc.comp Primrec.fst) Primrec.snd).to₂
    have hbody := Primrec.list_flatMap hGrules
      (primrec_bhRuleImagesRaw.comp (((hGt.pair hGnt).pair (hDn.pair hDtr)).comp Primrec.fst)
        Primrec.snd).to₂
    exact (hMNM.pair (hGt.pair (hMNM.pair (Primrec.list_append.comp hstartRules hbody)))).of_eq
      fun p ↦ by
        simp [FinCFG.equivTuple_apply, FinCFG.equivTuple_symm_apply, FinDFA.equivTuple_symm_apply,
          finCFGInterDFA, finCFGInterDFARules]
  exact (((Primrec.of_equiv_symm (e := FinCFG.equivTuple)).comp
    (hraw.comp (((Primrec.of_equiv (e := FinCFG.equivTuple)).comp Primrec.fst).pair
      ((Primrec.of_equiv (e := FinDFA.equivTuple)).comp Primrec.snd)))).to₂).of_eq fun G D ↦ by
    simp [FinCFG.equivTuple_apply, FinCFG.equivTuple_symm_apply, FinDFA.equivTuple_apply,
      FinDFA.equivTuple_symm_apply]

end Papers.arxiv_2309_02749

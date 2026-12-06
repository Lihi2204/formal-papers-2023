module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.Parikh
import Mathlib.Tactic.Linarith

/-!
# Effective DVPA-to-CFG Translation, Emptiness, and Lemma `lemma semilinear`

This module applies the constructive Parikh theorem from `Parikh.lean` to deterministic visibly
pushdown automata (DVPAs), formalizing Lemma `lemma semilinear` and effective DVPA emptiness for
Sections 5.3 and 6 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"*
(Göller & Grosshans, `arXiv:2302.13116`).

## Main definitions

* `dvpaToCFG`: constructive translation of a DVPA into an equivalent `CompCFG`
* `decideDVPANonempty`: computable non-emptiness test for DVPAs
* `dvpaParikhRep`: computable weighted Parikh presentation for any DVPA
* `markedVPAlphabet`, `dvpaMarkedParikhRep`: computable 2-dimensional semilinear presentation for
  $P(L(A)) = \{(|u|, |v|) \mid u \# v \in L(A)\}$

## Main results

* `dvpaToCFG_language`, `decideDVPANonempty_iff`
* `dvpaParikhRep_spec`, `dvpaMarkedParikhRep_spec`: Lemma `lemma semilinear`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Constructive DVPA-to-CFG translation and emptiness -/

/-- Constructive translation of a DVPA `A` over finite enumerable types into an equivalent
`CompCFG α (Option (Q × Γ × Q))`. Nonterminal `none` is the start symbol; `some (p, γ, q)`
generates exactly the well-matched words taking `(p, [γ])` to `(q, [γ])`. -/
def dvpaToCFG {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ] {V : VPAlphabet α}
    (A : DVPA V Q Γ) : CompCFG α (Option (Q × Γ × Q)) :=
  let allα := FinEnum.toList α
  let allQ := FinEnum.toList Q
  let allΓ := FinEnum.toList Γ
  let startRules : List (ContextFreeRule α (Option (Q × Γ × Q))) :=
    (allQ.filter fun qf => A.final qf).map fun qf =>
      ⟨none, [.nonterminal (some (A.q0, A.bot, qf))]⟩
  let epsRules : List (ContextFreeRule α (Option (Q × Γ × Q))) :=
    allQ.flatMap fun p => allΓ.map fun γ => ⟨some (p, γ, p), []⟩
  let intRules : List (ContextFreeRule α (Option (Q × Γ × Q))) :=
    allQ.flatMap fun p => allΓ.flatMap fun γ =>
      (allα.filter fun c => decide (V.IsInt c)).map fun c =>
        ⟨some (p, γ, (A.delta p c γ).1), [.terminal c]⟩
  let wrapRules : List (ContextFreeRule α (Option (Q × Γ × Q))) :=
    allQ.flatMap fun p => allΓ.flatMap fun γ =>
      (allα.filter fun a => decide (V.IsCall a)).flatMap fun a =>
        (allα.filter fun b => decide (V.IsRet b)).flatMap fun b =>
          allQ.flatMap fun q₁ =>
            match A.delta p a γ with
            | (p₁, γ' :: _) =>
              [⟨some (p, γ, (A.delta q₁ b γ').1),
                [.terminal a, .nonterminal (some (p₁, γ', q₁)), .terminal b]⟩]
            | (_, []) => []
  let concatRules : List (ContextFreeRule α (Option (Q × Γ × Q))) :=
    allQ.flatMap fun p => allΓ.flatMap fun γ =>
      allQ.flatMap fun r => allQ.map fun q =>
        ⟨some (p, γ, q), [.nonterminal (some (p, γ, r)), .nonterminal (some (r, γ, q))]⟩
  ⟨startRules ++ epsRules ++ intRules ++ wrapRules ++ concatRules, none⟩

/-- Exact soundness of `dvpaToCFG`: every `PTree` rooted at `some (p, γ, q)` yields a well-matched
word taking `(p, [γ])` to `(q, [γ])`. -/
private theorem dvpaToCFG_sound_triple {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∀ {N : Option (Q × Γ × Q)} (t : PTree (dvpaToCFG A) N),
      match N with
      | none => t.yield ∈ A.language
      | some (p, γ, q) => WellMatched V t.yield ∧ (A.run p t.yield [γ]).1 = q := by
  intro N t
  induction hsz : t.size using Nat.strong_induction_on generalizing N with
  | ind sz ih =>
    cases t with
    | node r hr ch =>
      simp only [dvpaToCFG, List.mem_append] at hr
      rcases hr with (((hstart | heps) | hint) | hwrap) | hconcat
      · simp only [List.mem_map, List.mem_filter] at hstart
        obtain ⟨qf, ⟨_, hqf⟩, rfl⟩ := hstart
        cases ch with
        | nonterm t₁ rest =>
          cases rest with
          | nil =>
            have ht₁_sz : t₁.size < sz := by
              rw [← hsz, PTree.size_node, PForest.size_nonterm, PForest.size_nil]; omega
            obtain ⟨hwm, hrun⟩ := ih t₁.size ht₁_sz t₁ rfl
            dsimp only
            rw [DVPA.mem_language]
            simp only [PTree.yield_node, PForest.yield_nonterm, PForest.yield_nil, List.append_nil]
            exact ⟨by rw [hrun]; exact hqf, A.run_wellMatched_singleton hwm A.q0 A.bot⟩
      · simp only [List.mem_flatMap, List.mem_map] at heps
        obtain ⟨p, _, γ, _, rfl⟩ := heps
        cases ch with
        | nil => exact ⟨.nil, by simp⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hint
        obtain ⟨p, _, γ, _, c, ⟨_, hc⟩, rfl⟩ := hint
        cases ch with
        | term _ rest =>
          cases rest with
          | nil =>
            obtain ⟨q', hδ⟩ := A.int_spec p c γ hc
            refine ⟨.int hc, ?_⟩
            simp [DVPA.run_cons_cons, hδ]
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hwrap
        obtain ⟨p, _, γ, _, a, ⟨_, ha⟩, b, ⟨_, hb⟩, q₁, _, hmem⟩ := hwrap
        obtain ⟨p₁, γ', _, hδa⟩ := A.call_spec p a γ ha
        rw [hδa] at hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        cases ch with
        | term _ r1 =>
          cases r1 with
          | nonterm t₁ r2 =>
            cases r2 with
            | term _ r3 =>
              cases r3 with
              | nil =>
                have ht₁_sz : t₁.size < sz := by
                  rw [← hsz, PTree.size_node, PForest.size_term, PForest.size_nonterm,
                    PForest.size_term, PForest.size_nil]
                  omega
                obtain ⟨hwm, hrun⟩ := ih t₁.size ht₁_sz t₁ rfl
                refine ⟨by simpa using WellMatched.wrap ha hb hwm, ?_⟩
                change (A.run p (a :: (t₁.yield ++ [b])) [γ]).1 = (A.delta q₁ b γ').1
                rw [DVPA.run_cons_cons, hδa, List.append_nil, DVPA.run_append,
                  A.run_wellMatched hwm p₁ γ' [γ], hrun, DVPA.run_cons_cons]
                obtain ⟨p₂, hδb⟩ := A.ret_spec q₁ b γ' hb
                simp [hδb]
      · simp only [List.mem_flatMap, List.mem_map] at hconcat
        obtain ⟨p, _, γ, _, r', _, q, _, rfl⟩ := hconcat
        cases ch with
        | nonterm t₁ r1 =>
          cases r1 with
          | nonterm t₂ r2 =>
            cases r2 with
            | nil =>
              have ht₁_sz : t₁.size < sz := by
                rw [← hsz, PTree.size_node, PForest.size_nonterm, PForest.size_nonterm,
                  PForest.size_nil]; omega
              have ht₂_sz : t₂.size < sz := by
                rw [← hsz, PTree.size_node, PForest.size_nonterm, PForest.size_nonterm,
                  PForest.size_nil]; omega
              obtain ⟨hwm1, hrun1⟩ := ih t₁.size ht₁_sz t₁ rfl
              obtain ⟨hwm2, hrun2⟩ := ih t₂.size ht₂_sz t₂ rfl
              refine ⟨by simpa using hwm1.append hwm2, ?_⟩
              simp only [PTree.yield_node, PForest.yield_nonterm, PForest.yield_nil,
                List.append_nil]
              rw [DVPA.run_append]
              dsimp only
              rw [A.run_wellMatched_singleton hwm1 p γ, hrun1, hrun2]

/-- Completeness of `dvpaToCFG`: every well-matched word `w` has a derivation tree rooted at
`some (p, γ, (A.run p w [γ]).1)`. -/
private theorem dvpaToCFG_complete_triple {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {w : List α} (hw : WellMatched V w) :
    ∀ (p : Q) (γ : Γ), ∃ t : PTree (dvpaToCFG A) (some (p, γ, (A.run p w [γ]).1)),
      t.yield = w := by
  induction hw with
  | nil =>
    intro p γ
    have hr : ⟨some (p, γ, p), []⟩ ∈ (dvpaToCFG A).rules := by
      simp only [dvpaToCFG, List.mem_append, List.mem_flatMap, List.mem_map]
      left; left; left; right
      exact ⟨p, FinEnum.mem_toList _, γ, FinEnum.mem_toList _, rfl⟩
    rw [DVPA.run_nil]
    exact ⟨.node ⟨some (p, γ, p), []⟩ hr .nil, rfl⟩
  | @int c hc =>
    intro p γ
    obtain ⟨q, hδ⟩ := A.int_spec p c γ hc
    have hrun : (A.run p [c] [γ]).1 = (A.delta p c γ).1 := by
      simp [DVPA.run_cons_cons, hδ]
    rw [hrun]
    have hr : ⟨some (p, γ, (A.delta p c γ).1), [.terminal c]⟩ ∈ (dvpaToCFG A).rules := by
      simp only [dvpaToCFG, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      left; left; right
      exact ⟨p, FinEnum.mem_toList _, γ, FinEnum.mem_toList _, c, ⟨FinEnum.mem_toList _, hc⟩, rfl⟩
    exact ⟨.node _ hr (.term c .nil), rfl⟩
  | @wrap a b u ha hb hu ih =>
    intro p γ
    obtain ⟨p₁, γ', _, hδa⟩ := A.call_spec p a γ ha
    set q₁ := (A.run p₁ u [γ']).1
    obtain ⟨t₁, ht₁⟩ := ih p₁ γ'
    obtain ⟨p₂, hδb⟩ := A.ret_spec q₁ b γ' hb
    have hrun : (A.run p ([a] ++ u ++ [b]) [γ]).1 = (A.delta q₁ b γ').1 := by
      have h1 : [a] ++ u ++ [b] = a :: (u ++ [b]) := by simp
      rw [h1, DVPA.run_cons_cons, hδa, List.append_nil, DVPA.run_append,
        A.run_wellMatched hu p₁ γ' [γ], DVPA.run_cons_cons, hδb, DVPA.run_nil]
    rw [hrun]
    have hr : ⟨some (p, γ, (A.delta q₁ b γ').1),
        [.terminal a, .nonterminal (some (p₁, γ', q₁)), .terminal b]⟩ ∈ (dvpaToCFG A).rules := by
      simp only [dvpaToCFG, List.mem_append, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      left; right
      refine ⟨p, FinEnum.mem_toList _, γ, FinEnum.mem_toList _, a, ⟨FinEnum.mem_toList _, ha⟩,
        b, ⟨FinEnum.mem_toList _, hb⟩, q₁, FinEnum.mem_toList _, ?_⟩
      rw [hδa]; simp
    exact ⟨.node _ hr (.term a (.nonterm t₁ (.term b .nil))), by
      simp [ht₁]⟩
  | @append u v hu hv ih1 ih2 =>
    intro p γ
    set r' := (A.run p u [γ]).1
    obtain ⟨t₁, ht₁⟩ := ih1 p γ
    obtain ⟨t₂, ht₂⟩ := ih2 r' γ
    have hrun : (A.run p (u ++ v) [γ]).1 = (A.run r' v [γ]).1 := by
      rw [DVPA.run_append]; dsimp only
      rw [A.run_wellMatched_singleton hu p γ]
    rw [hrun]
    have hr : ⟨some (p, γ, (A.run r' v [γ]).1),
        [.nonterminal (some (p, γ, r')), .nonterminal (some (r', γ, (A.run r' v [γ]).1))]⟩ ∈
        (dvpaToCFG A).rules := by
      simp only [dvpaToCFG, List.mem_append, List.mem_flatMap, List.mem_map]
      right
      exact ⟨p, FinEnum.mem_toList _, γ, FinEnum.mem_toList _, r', FinEnum.mem_toList _,
        (A.run r' v [γ]).1, FinEnum.mem_toList _, rfl⟩
    exact ⟨.node _ hr (.nonterm t₁ (.nonterm t₂ .nil)), by
      simp [ht₁, ht₂]⟩

/-- Exact language equivalence between a DVPA `A` and `dvpaToCFG A`. -/
theorem dvpaToCFG_language {α Q Γ : Type} [FinEnum α] [DecidableEq α] [FinEnum Q] [DecidableEq Q]
    [FinEnum Γ] [DecidableEq Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (dvpaToCFG A).language = A.language := by
  ext w
  rw [mem_language_iff_exists_ptree]
  constructor
  · rintro ⟨t, rfl⟩
    exact dvpaToCFG_sound_triple A t
  · intro hw
    have hwm := A.mem_language_wellMatched hw
    obtain ⟨t₁, ht₁⟩ := dvpaToCFG_complete_triple A hwm A.q0 A.bot
    rw [DVPA.mem_language] at hw
    have hfin : A.final (A.run A.q0 w [A.bot]).1 = true := hw.1
    have hr : ⟨none, [.nonterminal (some (A.q0, A.bot, (A.run A.q0 w [A.bot]).1))]⟩ ∈
        (dvpaToCFG A).rules := by
      simp only [dvpaToCFG, List.mem_append, List.mem_map, List.mem_filter]
      left; left; left; left
      exact ⟨_, ⟨FinEnum.mem_toList _, hfin⟩, rfl⟩
    exact ⟨.node _ hr (.nonterm t₁ .nil), (List.append_nil _).trans ht₁⟩

/-- Computable non-emptiness test for a DVPA `A`. -/
def decideDVPANonempty {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) : Bool :=
  decideCFGNonempty (dvpaToCFG A) (FinEnum.card Q * FinEnum.card Γ * FinEnum.card Q + 1)

/-- Soundness and completeness of `decideDVPANonempty`. -/
theorem decideDVPANonempty_iff {α Q Γ : Type} [FinEnum α]
    [FinEnum Q] [DecidableEq Q] [FinEnum Γ] [DecidableEq Γ] {V : VPAlphabet α} (A : DVPA V Q Γ) :
    decideDVPANonempty A = true ↔ ∃ w : List α, w ∈ A.language := by
  classical
  have hcard : Fintype.card (Option (Q × Γ × Q)) ≤
      FinEnum.card Q * FinEnum.card Γ * FinEnum.card Q + 1 := by
    simp [Fintype.card_option, Fintype.card_prod, FinEnum.card_eq_fintypeCard, mul_assoc]
  rw [decideDVPANonempty, decideCFGNonempty_iff (dvpaToCFG A) _ hcard, dvpaToCFG_language]

/-- Computable semilinear presentation of the weighted Parikh image `{ wordWeight wt w | w ∈ L(A) }`
of a DVPA `A`. -/
def dvpaParikhRep {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] {V : VPAlphabet α} {d : ℕ}
    (A : DVPA V Q Γ) (wt : α → Fin d → ℕ) : SemilinearRep d :=
  cfgParikhRep (dvpaToCFG A) (FinEnum.card Q * FinEnum.card Γ * FinEnum.card Q + 1) wt

/-- Soundness and completeness of `dvpaParikhRep`. -/
theorem dvpaParikhRep_spec {α Q Γ : Type} [FinEnum α]
    [FinEnum Q] [DecidableEq Q] [FinEnum Γ] [DecidableEq Γ] {V : VPAlphabet α} {d : ℕ}
    (A : DVPA V Q Γ) (wt : α → Fin d → ℕ) :
    (dvpaParikhRep A wt).toSet = { v | ∃ w ∈ A.language, wordWeight wt w = v } := by
  classical
  have hcard : Fintype.card (Option (Q × Γ × Q)) ≤
      FinEnum.card Q * FinEnum.card Γ * FinEnum.card Q + 1 := by
    simp [Fintype.card_option, Fintype.card_prod, FinEnum.card_eq_fintypeCard, mul_assoc]
  rw [dvpaParikhRep, cfgParikhRep_spec (dvpaToCFG A) _ hcard, dvpaToCFG_language]

/-! ### Lemma `lemma semilinear`: two-component length Parikh image for `u # v ∈ L(A)` -/

/-- Marked visibly pushdown alphabet `Option α` where `none` is the internal separator `#`
and `some a` inherits `V.kind a`. -/
@[expose] def markedVPAlphabet {α : Type*} (V : VPAlphabet α) : VPAlphabet (Option α) :=
  ⟨fun x => match x with | none => .int | some a => V.kind a⟩

@[simp] theorem markedVPAlphabet_kind_none {α : Type*} (V : VPAlphabet α) :
    (markedVPAlphabet V).kind none = .int := rfl
@[simp] theorem markedVPAlphabet_kind_some {α : Type*} (V : VPAlphabet α) (a : α) :
    (markedVPAlphabet V).kind (some a) = V.kind a := rfl
theorem markedVPAlphabet_isInt_none {α : Type*} (V : VPAlphabet α) :
    (markedVPAlphabet V).IsInt none := rfl
@[simp] theorem markedVPAlphabet_isCall_some {α : Type*} (V : VPAlphabet α) (a : α) :
    (markedVPAlphabet V).IsCall (some a) ↔ V.IsCall a := Iff.rfl
@[simp] theorem markedVPAlphabet_isRet_some {α : Type*} (V : VPAlphabet α) (a : α) :
    (markedVPAlphabet V).IsRet (some a) ↔ V.IsRet a := Iff.rfl
@[simp] theorem markedVPAlphabet_isInt_some {α : Type*} (V : VPAlphabet α) (a : α) :
    (markedVPAlphabet V).IsInt (some a) ↔ V.IsInt a := Iff.rfl
@[simp] theorem markedVPAlphabet_not_isCall_none {α : Type*} (V : VPAlphabet α) :
    ¬ (markedVPAlphabet V).IsCall none := by intro h; cases h
@[simp] theorem markedVPAlphabet_not_isRet_none {α : Type*} (V : VPAlphabet α) :
    ¬ (markedVPAlphabet V).IsRet none := by intro h; cases h

/-- Split visibly pushdown alphabet `Option (α × Bool)` tagging letters before `#` (`false`) and
after `#` (`true`), with `none` as the internal separator `#`. -/
@[expose] def splitMarkedVPAlphabet {α : Type*} (V : VPAlphabet α) :
    VPAlphabet (Option (α × Bool)) :=
  ⟨fun x => match x with | none => .int | some (a, _) => V.kind a⟩

/-- Transform a DVPA `A` over `markedVPAlphabet V` into a DVPA over `splitMarkedVPAlphabet V`
accepting exactly `{ u.map (some ·, false) ++ [none] ++ v.map (some ·, true) |
u.map some ++ [none] ++ v.map some ∈ A.language }`. -/
def dvpaSplitMarked {α Q Γ : Type} {V : VPAlphabet α} (A : DVPA (markedVPAlphabet V) Q Γ) :
    DVPA (splitMarkedVPAlphabet V) (Option (Q × Bool)) Γ where
  q0 := some (A.q0, false)
  final := fun s => match s with | some (q, true) => A.final q | _ => false
  bot := A.bot
  delta := fun s x γ =>
    match s, x with
    | some (q, false), some (a, false) =>
      let res := A.delta q (some a) γ
      (some (res.1, false), res.2)
    | some (q, false), none =>
      let res := A.delta q none γ
      (some (res.1, true), res.2)
    | some (q, true), some (a, true) =>
      let res := A.delta q (some a) γ
      (some (res.1, true), res.2)
    | _, some (a, _) => (none, (A.delta A.q0 (some a) γ).2)
    | _, none => (none, (A.delta A.q0 none γ).2)
  call_spec := fun s x γ hx => by
    cases x with
    | none => simp [splitMarkedVPAlphabet, VPAlphabet.isCall_iff] at hx
    | some p =>
      rcases p with ⟨a, b⟩
      have ha : (markedVPAlphabet V).IsCall (some a) := hx
      cases s with
      | none =>
        obtain ⟨q', γ', hne, hδ⟩ := A.call_spec A.q0 (some a) γ ha
        exact ⟨none, γ', hne, by simp [hδ]⟩
      | some qb =>
        rcases qb with ⟨q, flag⟩
        cases flag <;> cases b
        · obtain ⟨q', γ', hne, hδ⟩ := A.call_spec q (some a) γ ha
          exact ⟨some (q', false), γ', hne, by simp [hδ]⟩
        · obtain ⟨q', γ', hne, hδ⟩ := A.call_spec A.q0 (some a) γ ha
          exact ⟨none, γ', hne, by simp [hδ]⟩
        · obtain ⟨q', γ', hne, hδ⟩ := A.call_spec A.q0 (some a) γ ha
          exact ⟨none, γ', hne, by simp [hδ]⟩
        · obtain ⟨q', γ', hne, hδ⟩ := A.call_spec q (some a) γ ha
          exact ⟨some (q', true), γ', hne, by simp [hδ]⟩
  ret_spec := fun s x γ hx => by
    cases x with
    | none => simp [splitMarkedVPAlphabet, VPAlphabet.isRet_iff] at hx
    | some p =>
      rcases p with ⟨a, b⟩
      have ha : (markedVPAlphabet V).IsRet (some a) := hx
      cases s with
      | none =>
        obtain ⟨q', hδ⟩ := A.ret_spec A.q0 (some a) γ ha
        exact ⟨none, by simp [hδ]⟩
      | some qb =>
        rcases qb with ⟨q, flag⟩
        cases flag <;> cases b
        · obtain ⟨q', hδ⟩ := A.ret_spec q (some a) γ ha
          exact ⟨some (q', false), by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.ret_spec A.q0 (some a) γ ha
          exact ⟨none, by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.ret_spec A.q0 (some a) γ ha
          exact ⟨none, by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.ret_spec q (some a) γ ha
          exact ⟨some (q', true), by simp [hδ]⟩
  int_spec := fun s x γ hx => by
    cases x with
    | none =>
      have hnone : (markedVPAlphabet V).IsInt none := rfl
      cases s with
      | none =>
        obtain ⟨q', hδ⟩ := A.int_spec A.q0 none γ hnone
        exact ⟨none, by simp [hδ]⟩
      | some qb =>
        rcases qb with ⟨q, flag⟩
        cases flag
        · obtain ⟨q', hδ⟩ := A.int_spec q none γ hnone
          exact ⟨some (q', true), by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.int_spec A.q0 none γ hnone
          exact ⟨none, by simp [hδ]⟩
    | some p =>
      rcases p with ⟨a, b⟩
      have ha : (markedVPAlphabet V).IsInt (some a) := hx
      cases s with
      | none =>
        obtain ⟨q', hδ⟩ := A.int_spec A.q0 (some a) γ ha
        exact ⟨none, by simp [hδ]⟩
      | some qb =>
        rcases qb with ⟨q, flag⟩
        cases flag <;> cases b
        · obtain ⟨q', hδ⟩ := A.int_spec q (some a) γ ha
          exact ⟨some (q', false), by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.int_spec A.q0 (some a) γ ha
          exact ⟨none, by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.int_spec A.q0 (some a) γ ha
          exact ⟨none, by simp [hδ]⟩
        · obtain ⟨q', hδ⟩ := A.int_spec q (some a) γ ha
          exact ⟨some (q', true), by simp [hδ]⟩

/-- Run invariant of `dvpaSplitMarked` on the sink state `none`. -/
private theorem dvpaSplitMarked_run_none {α Q Γ : Type} {V : VPAlphabet α}
    (A : DVPA (markedVPAlphabet V) Q Γ) (w : List (Option (α × Bool))) (β : List Γ) :
    ((dvpaSplitMarked A).run none w β).1 = none := by
  induction w generalizing β with
  | nil => simp [DVPA.run_nil]
  | cons x w ih =>
    cases β with
    | nil => simp [DVPA.run_empty_stack]
    | cons γ β =>
      rw [DVPA.run_cons_cons]
      have h1 : ((dvpaSplitMarked A).delta none x γ).1 = none := by
        cases x with | none => rfl | some p => cases p; rfl
      rw [h1]; exact ih _

/-- Run invariant of `dvpaSplitMarked` on a tagged half-word `u.map (fun a => some (a, flag))`. -/
private theorem dvpaSplitMarked_run_half {α Q Γ : Type} {V : VPAlphabet α}
    (A : DVPA (markedVPAlphabet V) Q Γ) (flag : Bool) (u : List α) :
    ∀ (q : Q) (β : List Γ),
      (dvpaSplitMarked A).run (some (q, flag)) (u.map fun a => some (a, flag)) β =
        let res := A.run q (u.map some) β
        (some (res.1, flag), res.2) := by
  induction u with
  | nil => intro q β; simp [DVPA.run_nil]
  | cons a u ih =>
    intro q β
    cases β with
    | nil => simp [DVPA.run_empty_stack]
    | cons γ β =>
      simp only [List.map_cons, DVPA.run_cons_cons]
      have hδ : (dvpaSplitMarked A).delta (some (q, flag)) (some (a, flag)) γ =
          (some ((A.delta q (some a) γ).1, flag), (A.delta q (some a) γ).2) := by
        cases flag <;> rfl
      rw [hδ]
      exact ih (A.delta q (some a) γ).1 ((A.delta q (some a) γ).2 ++ β)

/-- Exact characterization of `(dvpaSplitMarked A).language`. -/
private theorem dvpaSplitMarked_language {α Q Γ : Type} {V : VPAlphabet α}
    (A : DVPA (markedVPAlphabet V) Q Γ) (w : List (Option (α × Bool))) :
    w ∈ (dvpaSplitMarked A).language ↔
      ∃ u v : List α,
        w = u.map (fun a => some (a, false)) ++ [none] ++ v.map (fun a => some (a, true)) ∧
        u.map some ++ [none] ++ v.map some ∈ A.language := by
  have hq0 : (dvpaSplitMarked A).q0 = some (A.q0, false) := rfl
  have hbot : (dvpaSplitMarked A).bot = A.bot := rfl
  constructor
  · intro hw
    have hsplit_from_true : ∀ (w' : List (Option (α × Bool))) (q : Q) (β : List Γ),
        ∃ v : List α, (((dvpaSplitMarked A).run (some (q, true)) w' β).1 ≠ none ∧
          ((dvpaSplitMarked A).run (some (q, true)) w' β).2 ≠ []) →
          w' = v.map (fun a => some (a, true)) := by
      intro w'
      induction w' with
      | nil => intro _ _ ; exact ⟨[], fun _ => rfl⟩
      | cons x w' ih =>
        intro q β
        cases β with
        | nil =>
          refine ⟨[], fun ⟨_, hne⟩ => ?_⟩
          rw [DVPA.run_empty_stack] at hne
          exact absurd rfl hne
        | cons γ β =>
          cases x with
          | none =>
            refine ⟨[], fun ⟨hnone, _⟩ => ?_⟩
            rw [DVPA.run_cons_cons] at hnone
            have hd : ((dvpaSplitMarked A).delta (some (q, true)) none γ).1 = none := rfl
            rw [hd, dvpaSplitMarked_run_none] at hnone
            exact absurd rfl hnone
          | some p =>
            rcases p with ⟨a, b⟩
            cases b with
            | false =>
              refine ⟨[], fun ⟨hnone, _⟩ => ?_⟩
              rw [DVPA.run_cons_cons] at hnone
              have hd : ((dvpaSplitMarked A).delta (some (q, true)) (some (a, false)) γ).1 = none :=
                rfl
              rw [hd, dvpaSplitMarked_run_none] at hnone
              exact absurd rfl hnone
            | true =>
              obtain ⟨v, hv⟩ := ih (A.delta q (some a) γ).1 ((A.delta q (some a) γ).2 ++ β)
              refine ⟨a :: v, fun hgood => ?_⟩
              rw [DVPA.run_cons_cons] at hgood
              exact congrArg (some (a, true) :: ·) (hv hgood)
    have hsplit_from_false : ∀ (w' : List (Option (α × Bool))) (q : Q) (β : List Γ),
        (∃ qf, ((dvpaSplitMarked A).run (some (q, false)) w' β).1 = some (qf, true)) →
        ((dvpaSplitMarked A).run (some (q, false)) w' β).2 ≠ [] →
        ∃ u v : List α,
          w' = u.map (fun a => some (a, false)) ++ [none] ++ v.map (fun a => some (a, true)) := by
      intro w'
      induction w' with
      | nil =>
        intro q β ⟨qf, hqf⟩ _
        simp [DVPA.run_nil] at hqf
      | cons x w' ih =>
        intro q β ⟨qf, hqf⟩ hne
        cases β with
        | nil => simp [DVPA.run_empty_stack] at hne
        | cons γ β =>
          rw [DVPA.run_cons_cons] at hqf hne
          cases x with
          | none =>
            have hd : (dvpaSplitMarked A).delta (some (q, false)) none γ =
                (some ((A.delta q none γ).1, true), (A.delta q none γ).2) := rfl
            rw [hd] at hqf hne
            obtain ⟨v, hv⟩ := hsplit_from_true w' (A.delta q none γ).1 ((A.delta q none γ).2 ++ β)
            exact ⟨[], v, by simp [hv ⟨by rw [hqf]; simp, hne⟩]⟩
          | some p =>
            rcases p with ⟨a, b⟩
            cases b with
            | true =>
              have hd : ((dvpaSplitMarked A).delta (some (q, false)) (some (a, true)) γ).1 = none :=
                rfl
              rw [hd, dvpaSplitMarked_run_none] at hqf
              cases hqf
            | false =>
              have hd : (dvpaSplitMarked A).delta (some (q, false)) (some (a, false)) γ =
                  (some ((A.delta q (some a) γ).1, false), (A.delta q (some a) γ).2) := rfl
              rw [hd] at hqf hne
              obtain ⟨u, v, huv⟩ := ih (A.delta q (some a) γ).1 ((A.delta q (some a) γ).2 ++ β)
                ⟨qf, hqf⟩ hne
              exact ⟨a :: u, v, by simp [huv]⟩
    rw [DVPA.mem_language, hq0, hbot] at hw
    obtain ⟨hfin, hstack⟩ := hw
    have hex_true : ∃ qf, ((dvpaSplitMarked A).run (some (A.q0, false)) w [A.bot]).1 =
        some (qf, true) := by
      cases hs : ((dvpaSplitMarked A).run (some (A.q0, false)) w [A.bot]).1 with
      | none =>
        rw [hs] at hfin
        change false = true at hfin
        cases hfin
      | some qb =>
        rcases qb with ⟨q, flag⟩
        cases flag with
        | false =>
          rw [hs] at hfin
          change false = true at hfin
          cases hfin
        | true => exact ⟨q, rfl⟩
    obtain ⟨u, v, rfl⟩ := hsplit_from_false w A.q0 [A.bot] hex_true (by rw [hstack]; simp)
    refine ⟨u, v, rfl, ?_⟩
    rw [DVPA.mem_language]
    have hrun_split : (dvpaSplitMarked A).run (some (A.q0, false))
        (u.map (fun a => some (a, false)) ++ [none] ++ v.map (fun a => some (a, true))) [A.bot] =
        let res := A.run A.q0 (u.map some ++ [none] ++ v.map some) [A.bot]
        (some (res.1, true), res.2) := by
      rw [DVPA.run_append, DVPA.run_append, dvpaSplitMarked_run_half A false u A.q0 [A.bot]]
      dsimp only
      rw [DVPA.run_append, DVPA.run_append]
      dsimp only
      cases hst : (A.run A.q0 (u.map some) [A.bot]).2 with
      | nil =>
        exfalso
        have h1 := dvpaSplitMarked_run_half A false u A.q0 [A.bot]
        rw [DVPA.run_append, DVPA.run_append, h1] at hstack
        dsimp only at hstack
        rw [hst, DVPA.run_empty_stack, DVPA.run_empty_stack] at hstack
        simp at hstack
      | cons γ β =>
        simp only [DVPA.run_cons_cons, DVPA.run_nil]
        have hd : (dvpaSplitMarked A).delta (some ((A.run A.q0 (u.map some) [A.bot]).1, false))
            none γ =
            (some ((A.delta (A.run A.q0 (u.map some) [A.bot]).1 none γ).1, true),
             (A.delta (A.run A.q0 (u.map some) [A.bot]).1 none γ).2) := rfl
        rw [hd]
        exact dvpaSplitMarked_run_half A true v _ _
    rw [hrun_split] at hfin hstack
    exact ⟨hfin, hstack⟩
  · rintro ⟨u, v, rfl, hw⟩
    rw [DVPA.mem_language] at hw
    rw [DVPA.mem_language, hq0, hbot]
    obtain ⟨hfin, hstack⟩ := hw
    have hst_ne : (A.run A.q0 (u.map some) [A.bot]).2 ≠ [] := by
      intro hemp
      rw [DVPA.run_append, DVPA.run_append] at hstack
      dsimp only at hstack
      rw [hemp, DVPA.run_empty_stack, DVPA.run_empty_stack] at hstack
      simp at hstack
    cases hst : (A.run A.q0 (u.map some) [A.bot]).2 with
    | nil => exact absurd hst hst_ne
    | cons γ β =>
      have hrun_split : (dvpaSplitMarked A).run (some (A.q0, false))
          (u.map (fun a => some (a, false)) ++ [none] ++ v.map (fun a => some (a, true))) [A.bot] =
          let res := A.run A.q0 (u.map some ++ [none] ++ v.map some) [A.bot]
          (some (res.1, true), res.2) := by
        rw [DVPA.run_append, DVPA.run_append, dvpaSplitMarked_run_half A false u A.q0 [A.bot]]
        dsimp only
        rw [DVPA.run_append, DVPA.run_append]
        dsimp only
        rw [hst]
        simp only [DVPA.run_cons_cons, DVPA.run_nil]
        have hd : (dvpaSplitMarked A).delta (some ((A.run A.q0 (u.map some) [A.bot]).1, false))
            none γ =
            (some ((A.delta (A.run A.q0 (u.map some) [A.bot]).1 none γ).1, true),
             (A.delta (A.run A.q0 (u.map some) [A.bot]).1 none γ).2) := rfl
        rw [hd]
        exact dvpaSplitMarked_run_half A true v _ _
      rw [hrun_split]
      exact ⟨hfin, hstack⟩

/-- Explicit `FinEnum` structure on `Bool` (avoiding global instances on core types). -/
@[instance_reducible]
def finEnumBool : FinEnum Bool :=
  FinEnum.ofList [false, true] fun b => by cases b <;> simp

/-- Explicit `FinEnum` structure on `Option α` from `FinEnum α`. -/
@[instance_reducible]
def finEnumOption {α : Type*} [FinEnum α] : FinEnum (Option α) :=
  FinEnum.ofList (none :: (FinEnum.toList α).map some) fun x => by cases x <;> simp

/-- Lemma `lemma semilinear` (constructive): given a DVPA `A` over `markedVPAlphabet V`, compute a
2-dimensional semilinear presentation of `P(L(A)) = {(|u|, |v|) | u # v ∈ L(A)}`. -/
def dvpaMarkedParikhRep {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] {V : VPAlphabet α}
    (A : DVPA (markedVPAlphabet V) Q Γ) : SemilinearRep 2 :=
  let wt : Option (α × Bool) → Fin 2 → ℕ := fun x j =>
    match x, j.val with
    | some (_, false), 0 => 1
    | some (_, true), 1 => 1
    | _, _ => 0
  let feSplit : FinEnum (Option (α × Bool)) :=
    @finEnumOption (α × Bool) (@FinEnum.prod α Bool _ finEnumBool)
  let feState : FinEnum (Option (Q × Bool)) :=
    @finEnumOption (Q × Bool) (@FinEnum.prod Q Bool _ finEnumBool)
  @dvpaParikhRep (Option (α × Bool)) (Option (Q × Bool)) Γ
    feSplit feState _ _ _ (splitMarkedVPAlphabet V) 2 (dvpaSplitMarked A) wt

/-- Lemma `lemma semilinear` (specification): `(dvpaMarkedParikhRep A).toSet` equals
`{ (![u.length, v.length]) | u.map some ++ [none] ++ v.map some ∈ A.language }`. -/
theorem dvpaMarkedParikhRep_spec {α Q Γ : Type} [FinEnum α]
    [FinEnum Q] [DecidableEq Q] [FinEnum Γ] [DecidableEq Γ] {V : VPAlphabet α}
    (A : DVPA (markedVPAlphabet V) Q Γ) :
    (dvpaMarkedParikhRep A).toSet =
      { p : Fin 2 → ℕ | ∃ u v : List α,
          u.map some ++ [none] ++ v.map some ∈ A.language ∧ p 0 = u.length ∧ p 1 = v.length } := by
  let wt : Option (α × Bool) → Fin 2 → ℕ := fun x j =>
    match x, j.val with
    | some (_, false), 0 => 1
    | some (_, true), 1 => 1
    | _, _ => 0
  have hwt_half0 : ∀ u : List α,
      wordWeight wt (u.map fun a => some (a, false)) =
        fun j => if j.val = 0 then u.length else 0 := by
    intro u
    induction u with
    | nil => ext j; simp
    | cons a u ih =>
      ext j
      simp only [List.map_cons, wordWeight_cons, ih, wt]
      fin_cases j
      · simp; omega
      · simp
  have hwt_half1 : ∀ v : List α,
      wordWeight wt (v.map fun a => some (a, true)) =
        fun j => if j.val = 1 then v.length else 0 := by
    intro v
    induction v with
    | nil => ext j; simp
    | cons a v ih =>
      ext j
      simp only [List.map_cons, wordWeight_cons, ih, wt]
      fin_cases j
      · simp
      · simp; omega
  let feSplit : FinEnum (Option (α × Bool)) :=
    @finEnumOption (α × Bool) (@FinEnum.prod α Bool _ finEnumBool)
  let feState : FinEnum (Option (Q × Bool)) :=
    @finEnumOption (Q × Bool) (@FinEnum.prod Q Bool _ finEnumBool)
  have hspec := @dvpaParikhRep_spec (Option (α × Bool)) (Option (Q × Bool)) Γ
    feSplit feState _ _ _ (splitMarkedVPAlphabet V) 2 (dvpaSplitMarked A) wt
  rw [dvpaMarkedParikhRep, hspec]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, v, rfl, huv⟩ := (dvpaSplitMarked_language A w).mp hw
    refine ⟨u, v, huv, ?_, ?_⟩
    · simp [wordWeight_append, hwt_half0, hwt_half1, wt]
    · simp [wordWeight_append, hwt_half0, hwt_half1, wt]
  · rintro ⟨u, v, huv, hp0, hp1⟩
    refine ⟨u.map (fun a => some (a, false)) ++ [none] ++ v.map (fun a => some (a, true)),
      (dvpaSplitMarked_language A _).mpr ⟨u, v, rfl, huv⟩, ?_⟩
    ext j
    fin_cases j
    · simp [wordWeight_append, hwt_half0, hwt_half1, wt, hp0]
    · simp [wordWeight_append, hwt_half0, hwt_half1, wt, hp1]

end Papers.arxiv_2302_13116

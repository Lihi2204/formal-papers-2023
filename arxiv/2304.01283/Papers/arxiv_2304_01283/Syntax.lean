module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Lewitzka, Vinícius Pinto, "Belief,
   knowledge and evidence", arXiv:2304.01283, https://arxiv.org/abs/2304.01283. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Basic

/-!
# Language and Calculus of `S5BKE`

Formalization of Section 2 and the syntactic theorems of Section 3 of Steffen Lewitzka and
Vinícius Pinto, *"Belief, knowledge and evidence"* (`arXiv:2304.01283`).

## Main definitions

* `Papers.arxiv_2304_01283.Formula`: formulas of `S5BKE` over propositional variables
  `V = {x_0, x_1, ...}` (`ℕ`), connectives `¬, →`, and operators `□, K, B`.
* `Papers.arxiv_2304_01283.Formula.IsClassicalTautology`: semantic characterization of formulas
  having the form of a classical propositional tautology.
* `Papers.arxiv_2304_01283.IsAxiom`: the ten axiom schemes (i)–(x) of `S5BKE`.
* `Papers.arxiv_2304_01283.IsDerivation` and `Papers.arxiv_2304_01283.Derivable`: finite
  sequence derivations with modus ponens (MP) and axiom necessitation (AN)
  (Definition 2.1).
* `Papers.arxiv_2304_01283.Formula.equiv`: propositional identity `φ ≡ ψ := □(φ ↔ ψ)`.

## Main results

* `Papers.arxiv_2304_01283.deduction_theorem`: deduction theorem for `S5BKE`.
* `Papers.arxiv_2304_01283.necessitation`: admissibility of full necessitation for theorems.
* `Papers.arxiv_2304_01283.substitution_principle`: the Substitution Principle
  (Theorem 3.6).
* `Papers.arxiv_2304_01283.box_iff_equiv_top` and
  `Papers.arxiv_2304_01283.box_equiv_equiv_top`: `⊢ □φ ↔ (φ ≡ ⊤)` and
  `⊢ □φ ≡ (φ ≡ ⊤)` (Theorem 3.7).
-/

public section

namespace Papers.arxiv_2304_01283

/-- Formulas of the epistemic-evidence logic `S5BKE` over propositional variables `V = ℕ`,
Boolean connectives `¬, →`, and modal/epistemic operators `□` (evidence), `K` (knowledge),
and `B` (belief). -/
inductive Formula : Type where
  /-- Propositional variable `x_n`. -/
  | var (n : ℕ)
  /-- Classical negation `¬φ`. -/
  | neg (φ : Formula)
  /-- Classical implication `φ → ψ`. -/
  | imp (φ ψ : Formula)
  /-- Evidence (certainty) operator `□φ`. -/
  | box (φ : Formula)
  /-- Knowledge operator `Kφ`. -/
  | know (φ : Formula)
  /-- Belief operator `Bφ`. -/
  | bel (φ : Formula)
  deriving DecidableEq

namespace Formula

/-- Derived truth constant `⊤ := x_0 → x_0`. -/
@[expose] def top : Formula := .imp (.var 0) (.var 0)

/-- Derived falsity constant `⊥ := ¬⊤`. -/
@[expose] def bot : Formula := .neg top

/-- Derived disjunction `φ ∨ ψ := ¬φ → ψ`. -/
@[expose] def or (φ ψ : Formula) : Formula := .imp (.neg φ) ψ

/-- Derived conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
@[expose] def and (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : Formula) : Formula := .and (.imp φ ψ) (.imp ψ φ)

/-- Derived possibility operator `◇φ := ¬□¬φ`. -/
@[expose] def diamond (φ : Formula) : Formula := .neg (.box (.neg φ))

/-- Propositional identity connective `φ ≡ ψ := □(φ ↔ ψ)`. -/
@[expose] def equiv (φ ψ : Formula) : Formula := .box (.iff φ ψ)

/-- Expansion of `Formula.top` in terms of primitive connectives. -/
theorem top_eq_imp : top = .imp (.var 0) (.var 0) := rfl

/-- Expansion of `Formula.bot` in terms of primitive connectives. -/
theorem bot_eq_neg : bot = .neg top := rfl

/-- Expansion of `Formula.or` in terms of primitive connectives. -/
theorem or_eq_imp (φ ψ : Formula) : φ.or ψ = .imp (.neg φ) ψ := rfl

/-- Expansion of `Formula.and` in terms of primitive connectives. -/
theorem and_eq_neg (φ ψ : Formula) : φ.and ψ = .neg (.imp φ (.neg ψ)) := rfl

/-- Expansion of `Formula.iff` in terms of `Formula.and` and `Formula.imp`. -/
theorem iff_eq_and (φ ψ : Formula) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Expansion of `Formula.equiv` in terms of `Formula.box` and `Formula.iff`. -/
theorem equiv_eq_box (φ ψ : Formula) : φ.equiv ψ = .box (.iff φ ψ) := rfl

/-- Uniform substitution `χ[x := ψ]`, replacing every occurrence of propositional variable `x`
in `χ` by `ψ`. -/
@[expose] def subst : Formula → ℕ → Formula → Formula
  | .var n, x, ψ => if n = x then ψ else .var n
  | .neg φ, x, ψ => .neg (subst φ x ψ)
  | .imp φ₁ φ₂, x, ψ => .imp (subst φ₁ x ψ) (subst φ₂ x ψ)
  | .box φ, x, ψ => .box (subst φ x ψ)
  | .know φ, x, ψ => .know (subst φ x ψ)
  | .bel φ, x, ψ => .bel (subst φ x ψ)

/-- Classical Boolean evaluation treating variables and modal/epistemic subformulas as atomic
propositions evaluated by `a`. -/
@[expose] def evalBool (a : Formula → Bool) : Formula → Bool
  | .neg φ => !(evalBool a φ)
  | .imp φ ψ => !(evalBool a φ) || evalBool a ψ
  | φ => a φ

/-- A formula has the form of a classical propositional tautology iff every Boolean truth
assignment respecting `¬` and `→` evaluates it to `true`. -/
def IsClassicalTautology (φ : Formula) : Prop :=
  ∀ a : Formula → Bool, φ.evalBool a = true

/-- Apply a classical tautology to any Boolean truth assignment `a`. -/
theorem IsClassicalTautology.evalBool_eq_true {φ : Formula}
    (h : φ.IsClassicalTautology) (a : Formula → Bool) :
    φ.evalBool a = true :=
  h a

/-- Construct a proof that `φ` is a classical tautology from its truth-table evaluation. -/
theorem IsClassicalTautology.of_evalBool {φ : Formula}
    (h : ∀ a : Formula → Bool, φ.evalBool a = true) :
    φ.IsClassicalTautology :=
  h

@[simp]
theorem evalBool_neg (a : Formula → Bool) (φ : Formula) :
    (neg φ).evalBool a = !(φ.evalBool a) :=
  rfl

@[simp]
theorem evalBool_imp (a : Formula → Bool) (φ ψ : Formula) :
    (imp φ ψ).evalBool a = (!(φ.evalBool a) || ψ.evalBool a) :=
  rfl

@[simp]
theorem evalBool_top (a : Formula → Bool) : top.evalBool a = true := by
  simp [top, evalBool]

@[simp]
theorem evalBool_bot (a : Formula → Bool) : bot.evalBool a = false := by
  simp [bot, top, evalBool]

@[simp]
theorem evalBool_or (a : Formula → Bool) (φ ψ : Formula) :
    (φ.or ψ).evalBool a = (φ.evalBool a || ψ.evalBool a) := by
  simp [or, evalBool]

@[simp]
theorem evalBool_and (a : Formula → Bool) (φ ψ : Formula) :
    (φ.and ψ).evalBool a = (φ.evalBool a && ψ.evalBool a) := by
  cases hφ : φ.evalBool a <;> cases hψ : ψ.evalBool a <;> simp [and, evalBool, hφ, hψ]

@[simp]
theorem evalBool_iff (a : Formula → Bool) (φ ψ : Formula) :
    (φ.iff ψ).evalBool a = (φ.evalBool a == ψ.evalBool a) := by
  cases hφ : φ.evalBool a <;> cases hψ : ψ.evalBool a <;> simp [iff, hφ, hψ]

end Formula

/-- The ten axiom schemes (i)–(x) of `S5BKE` (`main.tex:131-142`). -/
inductive IsAxiom : Formula → Prop where
  /-- (i) Every formula having the form of a classical tautology is an axiom. -/
  | taut {φ : Formula} (h : φ.IsClassicalTautology) : IsAxiom φ
  /-- (ii) Factivity of knowledge: `Kφ → φ`. -/
  | factivity (φ : Formula) : IsAxiom (.imp (.know φ) φ)
  /-- (iii) Knowledge implies belief: `Kφ → Bφ`. -/
  | knowImpBel (φ : Formula) : IsAxiom (.imp (.know φ) (.bel φ))
  /-- (iv) Positive introspection of evidence: `□φ → □□φ`. -/
  | boxFour (φ : Formula) : IsAxiom (.imp (.box φ) (.box (.box φ)))
  /-- (v) Negative introspection of evidence: `¬□φ → □¬□φ`. -/
  | boxFive (φ : Formula) : IsAxiom (.imp (.neg (.box φ)) (.box (.neg (.box φ))))
  /-- (vi) Evidence yields knowledge: `□φ → Kφ`. -/
  | boxImpKnow (φ : Formula) : IsAxiom (.imp (.box φ) (.know φ))
  /-- (vii) Distribution of knowledge: `K(φ → ψ) → (Kφ → Kψ)`. -/
  | knowDist (φ ψ : Formula) :
      IsAxiom (.imp (.know (.imp φ ψ)) (.imp (.know φ) (.know ψ)))
  /-- (viii) Distribution of belief: `B(φ → ψ) → (Bφ → Bψ)`. -/
  | belDist (φ ψ : Formula) :
      IsAxiom (.imp (.bel (.imp φ ψ)) (.imp (.bel φ) (.bel ψ)))
  /-- (ix) Distribution of evidence: `□(φ → ψ) → (□φ → □ψ)`. -/
  | boxDist (φ ψ : Formula) :
      IsAxiom (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- (x) Consistency of belief: `¬B⊥`. -/
  | belCons : IsAxiom (.neg (.bel .bot))

/-- A finite sequence `seq` of formulas is a derivation of `φ` from `Φ` in `S5BKE`
(Definition 2.1). -/
def IsDerivation (Φ : Set Formula) (seq : List Formula) (φ : Formula) : Prop :=
  seq.getLast? = some φ ∧
  ∀ (i : ℕ) (hi : i < seq.length),
    seq[i] ∈ Φ ∨
    IsAxiom seq[i] ∨
    (∃ (j k : ℕ) (hj : j < i) (hk : k < i),
      seq[k]'(Nat.lt_trans hk hi) = .imp (seq[j]'(Nat.lt_trans hj hi)) seq[i]) ∨
    (∃ (j : ℕ) (hj : j < i),
      IsAxiom (seq[j]'(Nat.lt_trans hj hi)) ∧ seq[i] = .box (seq[j]'(Nat.lt_trans hj hi)))

/-- Derivability `Φ ⊢ φ` in `S5BKE` (Definition 2.1): there exists a finite
derivation of `φ` from `Φ`. -/
def Derivable (Φ : Set Formula) (φ : Formula) : Prop :=
  ∃ seq : List Formula, IsDerivation Φ seq φ

/-- Provability `⊢ φ` in `S5BKE`, i.e., derivability from the empty set of premises
(Definition 2.1, "a theorem is a formula derivable from the empty set"). -/
abbrev Provable (φ : Formula) : Prop :=
  Derivable ∅ φ

/-- Inductive presentation of `S5BKE` derivability, proved equivalent to `Derivable` below. -/
inductive IndDerivable (Φ : Set Formula) : Formula → Prop where
  /-- Premise from `Φ`. -/
  | hyp {φ : Formula} (h : φ ∈ Φ) : IndDerivable Φ φ
  /-- Axiom of `S5BKE`. -/
  | ax {φ : Formula} (h : IsAxiom φ) : IndDerivable Φ φ
  /-- Modus ponens (MP). -/
  | mp {φ ψ : Formula} (h₁ : IndDerivable Φ (.imp φ ψ)) (h₂ : IndDerivable Φ φ) :
      IndDerivable Φ ψ
  /-- Axiom necessitation (AN): if `φ` is an axiom, infer `□φ`. -/
  | an {φ : Formula} (h : IsAxiom φ) : IndDerivable Φ (.box φ)

private lemma getElem_last_of_getLast?_eq_some {s : List Formula} {φ : Formula}
    (hlast : s.getLast? = some φ) :
    ∃ hpos : 0 < s.length, s[s.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = φ := by
  rcases List.getLast?_eq_some_iff.mp hlast with ⟨xs, rfl⟩
  exact ⟨by simp, by simp⟩

private lemma isDerivation_of_indDerivable {Φ : Set Formula} {φ : Formula}
    (h : IndDerivable Φ φ) : Derivable Φ φ := by
  induction h with
  | @hyp α hmem =>
    refine ⟨[α], rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact Or.inl hmem
  | @ax α hax =>
    refine ⟨[α], rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact Or.inr (Or.inl hax)
  | @an α hax =>
    refine ⟨[α, .box α], rfl, fun i hi => ?_⟩
    match i with
    | 0 => exact Or.inr (Or.inl hax)
    | 1 => exact Or.inr (Or.inr (Or.inr ⟨0, Nat.zero_lt_one, hax, rfl⟩))
  | @mp α β _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hlast₁, hstep₁⟩
    rcases ih₂ with ⟨s₂, hlast₂, hstep₂⟩
    rcases getElem_last_of_getLast?_eq_some hlast₁ with ⟨hpos₁, hget₁⟩
    rcases getElem_last_of_getLast?_eq_some hlast₂ with ⟨hpos₂, hget₂⟩
    let s := s₁ ++ (s₂ ++ [β])
    have hs_len : s.length = s₁.length + s₂.length + 1 := by simp [s, Nat.add_assoc]
    have hs_last : s.getLast? = some β := by simp [s]
    have hget_left : ∀ (n : ℕ) (hn : n < s₁.length),
        s[n]'(by omega) = s₁[n]'hn := fun n hn => by
      simp [s, List.getElem_append_left hn]
    have hget_mid : ∀ (n : ℕ) (hn : n < s₂.length),
        s[s₁.length + n]'(by omega) = s₂[n]'hn := fun n hn => by
      simp [s, List.getElem_append_right (Nat.le_add_right s₁.length n),
        List.getElem_append_left hn]
    refine ⟨s, hs_last, fun i hi => ?_⟩
    by_cases hi₁ : i < s₁.length
    · rw [hget_left i hi₁]
      rcases hstep₁ i hi₁ with h | h | ⟨j, k, hj, hk, heq⟩ | ⟨j, hj, hax, heq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left
        refine ⟨j, k, hj, hk, ?_⟩
        rw [hget_left k (Nat.lt_trans hk hi₁), hget_left j (Nat.lt_trans hj hi₁)]
        exact heq
      · right; right; right
        refine ⟨j, hj, ?_, ?_⟩
        · rw [hget_left j (Nat.lt_trans hj hi₁)]; exact hax
        · rw [hget_left j (Nat.lt_trans hj hi₁)]; exact heq
    · by_cases hi₂ : i < s₁.length + s₂.length
      · have hlt₂ : i - s₁.length < s₂.length := by omega
        have hi_eq : s₁.length + (i - s₁.length) = i := by omega
        have hgi : s[i]'hi = s₂[i - s₁.length]'hlt₂ := by
          have := hget_mid (i - s₁.length) hlt₂
          simpa [hi_eq] using this
        rw [hgi]
        rcases hstep₂ (i - s₁.length) hlt₂ with
          h | h | ⟨j, k, hj, hk, heq⟩ | ⟨j, hj, hax, heq⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; left
          refine ⟨s₁.length + j, s₁.length + k, by omega, by omega, ?_⟩
          rw [hget_mid k (Nat.lt_trans hk hlt₂), hget_mid j (Nat.lt_trans hj hlt₂)]
          exact heq
        · right; right; right
          refine ⟨s₁.length + j, by omega, ?_, ?_⟩
          · rw [hget_mid j (Nat.lt_trans hj hlt₂)]; exact hax
          · rw [hget_mid j (Nat.lt_trans hj hlt₂)]; exact heq
      · have hi_eq : i = s₁.length + s₂.length := by omega
        have hgi : s[i]'hi = β := by
          subst hi_eq
          simp [s, List.getElem_append_right (Nat.le_add_right s₁.length s₂.length)]
        rw [hgi]
        right; right; left
        refine ⟨s₁.length + (s₂.length - 1), s₁.length - 1, by omega, by omega, ?_⟩
        rw [hget_left (s₁.length - 1) (Nat.sub_lt hpos₁ Nat.zero_lt_one),
          hget_mid (s₂.length - 1) (Nat.sub_lt hpos₂ Nat.zero_lt_one), hget₁, hget₂]

private lemma indDerivable_of_isDerivation {Φ : Set Formula} {seq : List Formula} {φ : Formula}
    (h : IsDerivation Φ seq φ) : IndDerivable Φ φ := by
  rcases h with ⟨hlast, hstep⟩
  rcases getElem_last_of_getLast?_eq_some hlast with ⟨hpos, hget⟩
  have hAll : ∀ n (hn : n < seq.length), IndDerivable Φ seq[n] := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases hstep n hn with hmem | hax | ⟨j, k, hj, hk, heq⟩ | ⟨j, hj, hax, heq⟩
      · exact .hyp hmem
      · exact .ax hax
      · have hd₁ : IndDerivable Φ seq[k] := ih k hk (Nat.lt_trans hk hn)
        have hd₂ : IndDerivable Φ seq[j] := ih j hj (Nat.lt_trans hj hn)
        rw [heq] at hd₁
        exact .mp hd₁ hd₂
      · rw [heq]
        exact .an hax
  rw [← hget]
  exact hAll (seq.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)

/-- Finite-sequence derivability (`Derivable`) coincides with inductive derivability
(`IndDerivable`). -/
theorem derivable_iff_indDerivable {Φ : Set Formula} {φ : Formula} :
    Derivable Φ φ ↔ IndDerivable Φ φ :=
  ⟨fun ⟨_, h⟩ => indDerivable_of_isDerivation h, isDerivation_of_indDerivable⟩

/-- Every premise in `Φ` is derivable from `Φ`. -/
theorem derivable_hyp {Φ : Set Formula} {φ : Formula} (h : φ ∈ Φ) : Derivable Φ φ :=
  derivable_iff_indDerivable.mpr (.hyp h)

/-- Every axiom of `S5BKE` is derivable from any premise set `Φ`. -/
theorem derivable_ax {Φ : Set Formula} {φ : Formula} (h : IsAxiom φ) : Derivable Φ φ :=
  derivable_iff_indDerivable.mpr (.ax h)

/-- Every classical tautology is derivable from any premise set `Φ`. -/
theorem derivable_taut {Φ : Set Formula} {φ : Formula} (h : φ.IsClassicalTautology) :
    Derivable Φ φ :=
  derivable_ax (.taut h)

/-- Modus ponens for `Derivable`. -/
theorem derivable_mp {Φ : Set Formula} {φ ψ : Formula}
    (h₁ : Derivable Φ (.imp φ ψ)) (h₂ : Derivable Φ φ) : Derivable Φ ψ :=
  derivable_iff_indDerivable.mpr
    (.mp (derivable_iff_indDerivable.mp h₁) (derivable_iff_indDerivable.mp h₂))

/-- Axiom necessitation for `Derivable`. -/
theorem derivable_an {Φ : Set Formula} {φ : Formula} (h : IsAxiom φ) : Derivable Φ (.box φ) :=
  derivable_iff_indDerivable.mpr (.an h)

/-- Monotonicity of derivability with respect to premise sets. -/
theorem derivable_mono {Φ Ψ : Set Formula} {φ : Formula}
    (hsub : Φ ⊆ Ψ) (h : Derivable Φ φ) : Derivable Ψ φ := by
  rw [derivable_iff_indDerivable] at h ⊢
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | an hax => exact .an hax

/-- Every provable formula is derivable from any premise set `Φ`. -/
theorem derivable_of_provable {Φ : Set Formula} {φ : Formula} (h : Provable φ) :
    Derivable Φ φ :=
  derivable_mono (Set.empty_subset Φ) h

/-- Deduction theorem for `S5BKE`: `Φ ∪ {φ} ⊢ ψ` iff `Φ ⊢ φ → ψ`. -/
theorem deduction_theorem {Φ : Set Formula} {φ ψ : Formula} :
    Derivable (insert φ Φ) ψ ↔ Derivable Φ (.imp φ ψ) := by
  constructor
  · intro h
    rw [derivable_iff_indDerivable] at h
    induction h with
    | @hyp α hmem =>
      rcases Set.mem_insert_iff.mp hmem with rfl | hΦ
      · exact derivable_taut fun a => by
          simp only [Formula.evalBool_imp]; cases α.evalBool a <;> rfl
      · refine derivable_mp (φ := α) ?_ (derivable_hyp hΦ)
        exact derivable_taut fun a => by
          simp only [Formula.evalBool_imp]
          cases α.evalBool a <;> cases φ.evalBool a <;> rfl
    | @ax α hax =>
      refine derivable_mp (φ := α) ?_ (derivable_ax hax)
      exact derivable_taut fun a => by
        simp only [Formula.evalBool_imp]
        cases α.evalBool a <;> cases φ.evalBool a <;> rfl
    | @an α hax =>
      refine derivable_mp (φ := .box α) ?_ (derivable_an hax)
      exact derivable_taut fun a => by
        simp only [Formula.evalBool_imp]
        cases α.box.evalBool a <;> cases φ.evalBool a <;> rfl
    | @mp α β _ _ ih₁ ih₂ =>
      have hS : Derivable Φ (.imp (.imp φ (.imp α β)) (.imp (.imp φ α) (.imp φ β))) :=
        derivable_taut fun a => by
          simp only [Formula.evalBool_imp]
          cases φ.evalBool a <;> cases α.evalBool a <;> cases β.evalBool a <;> rfl
      exact derivable_mp (derivable_mp hS ih₁) ih₂
  · intro h
    exact derivable_mp (derivable_mono (Set.subset_insert φ Φ) h)
      (derivable_hyp (Set.mem_insert φ Φ))

/-- Admissibility of the full necessitation rule for provable formulas: `⊢ φ` implies `⊢ □φ`. -/
theorem necessitation {φ : Formula} (h : Provable φ) : Provable (.box φ) := by
  unfold Provable at h ⊢
  rw [derivable_iff_indDerivable] at h
  induction h with
  | hyp hmem => exact False.elim hmem
  | ax hax => exact derivable_an hax
  | @an α hax =>
    exact derivable_mp (derivable_ax (.boxFour α)) (derivable_an hax)
  | @mp α β _ _ ih₁ ih₂ =>
    exact derivable_mp (derivable_mp (derivable_ax (.boxDist α β)) ih₁) ih₂

/-- Distribution of `□` over implication as a derived rule. -/
theorem derivable_box_imp {Φ : Set Formula} {φ ψ : Formula}
    (h : Derivable Φ (.box (.imp φ ψ))) : Derivable Φ (.imp (.box φ) (.box ψ)) :=
  derivable_mp (derivable_ax (.boxDist φ ψ)) h

/-- Helper: transitivity of derivable implications. -/
private theorem provable_imp_trans {φ ψ χ : Formula}
    (h₁ : Provable (.imp φ ψ)) (h₂ : Provable (.imp ψ χ)) :
    Provable (.imp φ χ) := by
  have ht : Provable (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
    derivable_taut fun a => by
      simp only [Formula.evalBool_imp]
      cases φ.evalBool a <;> cases ψ.evalBool a <;> cases χ.evalBool a <;> rfl
  exact derivable_mp (derivable_mp ht h₁) h₂

/-- Helper: combine two implications from the same antecedent via a classical tautology. -/
private theorem provable_imp_combine {γ α β δ : Formula}
    (ht : (Formula.imp α (.imp β δ)).IsClassicalTautology)
    (h₁ : Provable (.imp γ α)) (h₂ : Provable (.imp γ β)) :
    Provable (.imp γ δ) := by
  have hc : Provable (.imp (.imp γ α) (.imp (.imp γ β) (.imp γ δ))) :=
    derivable_taut fun a => by
      have hta := ht a
      simp only [Formula.evalBool_imp] at hta ⊢
      cases hγ : γ.evalBool a <;> cases hα : α.evalBool a <;>
        cases hβ : β.evalBool a <;> cases hδ : δ.evalBool a <;>
        simp_all
  exact derivable_mp (derivable_mp hc h₁) h₂

/-- Evidence yields belief: `⊢ □φ → Bφ`. -/
theorem provable_box_imp_bel (φ : Formula) : Provable (.imp (.box φ) (.bel φ)) :=
  provable_imp_trans (derivable_ax (.boxImpKnow φ)) (derivable_ax (.knowImpBel φ))

/-- Evidence yields truth: `⊢ □φ → φ`. -/
theorem provable_box_imp_self (φ : Formula) : Provable (.imp (.box φ) φ) :=
  provable_imp_trans (derivable_ax (.boxImpKnow φ)) (derivable_ax (.factivity φ))

/-- Monotonicity of `□` on provable formulas: if `⊢ α → β` then `⊢ □α → □β`. -/
theorem provable_box_mono {α β : Formula} (h : Provable (.imp α β)) :
    Provable (.imp (.box α) (.box β)) :=
  derivable_box_imp (necessitation h)

/-- If `⊢ □α → β` then `⊢ □α → □β`. -/
theorem provable_box_imp_box {α β : Formula} (h : Provable (.imp (.box α) β)) :
    Provable (.imp (.box α) (.box β)) :=
  provable_imp_trans (derivable_ax (.boxFour α)) (provable_box_mono h)

/-- Congruence of propositional identity under negation: `⊢ (φ ≡ ψ) → (¬φ ≡ ¬ψ)`. -/
theorem provable_equiv_neg (φ ψ : Formula) :
    Provable (.imp (.equiv φ ψ) (.equiv (.neg φ) (.neg ψ))) :=
  provable_box_mono <| derivable_taut fun a => by
    simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_neg]
    cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl

/-- Congruence of propositional identity under implication:
`⊢ (φ₁ ≡ ψ₁) → ((φ₂ ≡ ψ₂) → ((φ₁ → φ₂) ≡ (ψ₁ → ψ₂)))`. -/
theorem provable_equiv_imp (φ₁ ψ₁ φ₂ ψ₂ : Formula) :
    Provable (.imp (.equiv φ₁ ψ₁) (.imp (.equiv φ₂ ψ₂) (.equiv (.imp φ₁ φ₂) (.imp ψ₁ ψ₂)))) := by
  have ht : Provable
      (.imp (.iff φ₁ ψ₁) (.imp (.iff φ₂ ψ₂) (.iff (.imp φ₁ φ₂) (.imp ψ₁ ψ₂)))) :=
    derivable_taut fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ₁.evalBool a <;> cases ψ₁.evalBool a <;>
        cases φ₂.evalBool a <;> cases ψ₂.evalBool a <;> rfl
  exact provable_imp_trans (provable_box_mono ht)
    (derivable_ax (.boxDist (.iff φ₂ ψ₂) (.iff (.imp φ₁ φ₂) (.imp ψ₁ ψ₂))))

/-- Congruence of propositional identity under `□`: `⊢ (φ ≡ ψ) → (□φ ≡ □ψ)`. -/
theorem provable_equiv_box (φ ψ : Formula) :
    Provable (.imp (.equiv φ ψ) (.equiv (.box φ) (.box ψ))) := by
  have hfwd : Provable (.imp (.equiv φ ψ) (.imp (.box φ) (.box ψ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (derivable_ax (.boxDist φ ψ))
  have hbwd : Provable (.imp (.equiv φ ψ) (.imp (.box ψ) (.box φ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (derivable_ax (.boxDist ψ φ))
  have hiff : Provable (.imp (.equiv φ ψ) (.iff (.box φ) (.box ψ))) :=
    provable_imp_combine (fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ.box.evalBool a <;> cases ψ.box.evalBool a <;> rfl) hfwd hbwd
  exact provable_box_imp_box hiff

/-- Congruence of propositional identity under `K`: `⊢ (φ ≡ ψ) → (Kφ ≡ Kψ)`. -/
theorem provable_equiv_know (φ ψ : Formula) :
    Provable (.imp (.equiv φ ψ) (.equiv (.know φ) (.know ψ))) := by
  have hfwd : Provable (.imp (.equiv φ ψ) (.imp (.know φ) (.know ψ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (provable_imp_trans (derivable_ax (.boxImpKnow (.imp φ ψ))) (derivable_ax (.knowDist φ ψ)))
  have hbwd : Provable (.imp (.equiv φ ψ) (.imp (.know ψ) (.know φ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (provable_imp_trans (derivable_ax (.boxImpKnow (.imp ψ φ))) (derivable_ax (.knowDist ψ φ)))
  have hiff : Provable (.imp (.equiv φ ψ) (.iff (.know φ) (.know ψ))) :=
    provable_imp_combine (fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ.know.evalBool a <;> cases ψ.know.evalBool a <;> rfl) hfwd hbwd
  exact provable_box_imp_box hiff

/-- Congruence of propositional identity under `B`: `⊢ (φ ≡ ψ) → (Bφ ≡ Bψ)`. -/
theorem provable_equiv_bel (φ ψ : Formula) :
    Provable (.imp (.equiv φ ψ) (.equiv (.bel φ) (.bel ψ))) := by
  have hfwd : Provable (.imp (.equiv φ ψ) (.imp (.bel φ) (.bel ψ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (provable_imp_trans (provable_box_imp_bel (.imp φ ψ)) (derivable_ax (.belDist φ ψ)))
  have hbwd : Provable (.imp (.equiv φ ψ) (.imp (.bel ψ) (.bel φ))) :=
    provable_imp_trans
      (provable_box_mono <| derivable_taut fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl)
      (provable_imp_trans (provable_box_imp_bel (.imp ψ φ)) (derivable_ax (.belDist ψ φ)))
  have hiff : Provable (.imp (.equiv φ ψ) (.iff (.bel φ) (.bel ψ))) :=
    provable_imp_combine (fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ.bel.evalBool a <;> cases ψ.bel.evalBool a <;> rfl) hfwd hbwd
  exact provable_box_imp_box hiff

/-- **Theorem 3.6 (`\label{640}`, Substitution Principle)**:
`⊢ (φ ≡ ψ) → (χ[x := φ] ≡ χ[x := ψ])` for all formulas `φ, ψ, χ` and variable `x`. -/
theorem substitution_principle (φ ψ χ : Formula) (x : ℕ) :
    Provable (.imp (.equiv φ ψ) (.equiv (χ.subst x φ) (χ.subst x ψ))) := by
  induction χ with
  | var n =>
    simp only [Formula.subst]
    split_ifs
    · exact derivable_taut fun a => by
        simp only [Formula.evalBool_imp]; cases (φ.equiv ψ).evalBool a <;> rfl
    · have hrefl : Provable (.equiv (.var n) (.var n)) :=
        necessitation <| derivable_taut fun a => by
          simp only [Formula.evalBool_iff]; cases (Formula.var n).evalBool a <;> rfl
      exact derivable_mp
        (derivable_taut fun a => by
          simp only [Formula.evalBool_imp]
          cases (Formula.equiv (.var n) (.var n)).evalBool a <;>
            cases (φ.equiv ψ).evalBool a <;> rfl)
        hrefl
  | neg χ ih =>
    exact provable_imp_trans ih (provable_equiv_neg _ _)
  | imp χ₁ χ₂ ih₁ ih₂ =>
    have hcomb := provable_equiv_imp (χ₁.subst x φ) (χ₁.subst x ψ) (χ₂.subst x φ) (χ₂.subst x ψ)
    have h1 := provable_imp_trans ih₁ hcomb
    have hS : Provable
        (.imp
          (.imp (.equiv φ ψ)
            (.imp (.equiv (χ₂.subst x φ) (χ₂.subst x ψ))
              (.equiv (.imp (χ₁.subst x φ) (χ₂.subst x φ))
                (.imp (χ₁.subst x ψ) (χ₂.subst x ψ)))))
          (.imp (.imp (.equiv φ ψ) (.equiv (χ₂.subst x φ) (χ₂.subst x ψ)))
            (.imp (.equiv φ ψ)
              (.equiv (.imp (χ₁.subst x φ) (χ₂.subst x φ))
                (.imp (χ₁.subst x ψ) (χ₂.subst x ψ)))))) :=
      derivable_taut fun a => by
        simp only [Formula.evalBool_imp]
        cases (φ.equiv ψ).evalBool a <;>
          cases ((χ₂.subst x φ).equiv (χ₂.subst x ψ)).evalBool a <;>
          cases (((χ₁.subst x φ).imp (χ₂.subst x φ)).equiv
            ((χ₁.subst x ψ).imp (χ₂.subst x ψ))).evalBool a <;> rfl
    exact derivable_mp (derivable_mp hS h1) ih₂
  | box χ ih =>
    exact provable_imp_trans ih (provable_equiv_box _ _)
  | know χ ih =>
    exact provable_imp_trans ih (provable_equiv_know _ _)
  | bel χ ih =>
    exact provable_imp_trans ih (provable_equiv_bel _ _)

/-- **Theorem 3.7**: `□φ ↔ (φ ≡ ⊤)` is a theorem of `S5BKE`. -/
theorem box_iff_equiv_top (φ : Formula) :
    Provable (.iff (.box φ) (.equiv φ .top)) := by
  have hfwd : Provable (.imp (.box φ) (.equiv φ .top)) :=
    provable_box_mono <| derivable_taut fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_top]
      cases φ.evalBool a <;> rfl
  have hbwd : Provable (.imp (.equiv φ .top) (.box φ)) :=
    provable_box_mono <| derivable_taut fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_top]
      cases φ.evalBool a <;> rfl
  have hcomb :
      Provable (.imp (.imp (.box φ) (.equiv φ .top))
        (.imp (.imp (.equiv φ .top) (.box φ)) (.iff (.box φ) (.equiv φ .top)))) :=
    derivable_taut fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ.box.evalBool a <;> cases (φ.equiv .top).evalBool a <;> rfl
  exact derivable_mp (derivable_mp hcomb hfwd) hbwd

/-- **Theorem 3.7 (`\label{650}`, strong form)**: `□φ ≡ (φ ≡ ⊤)` is a theorem of `S5BKE`. -/
theorem box_equiv_equiv_top (φ : Formula) :
    Provable (.equiv (.box φ) (.equiv φ .top)) :=
  necessitation (box_iff_equiv_top φ)

end Papers.arxiv_2304_01283

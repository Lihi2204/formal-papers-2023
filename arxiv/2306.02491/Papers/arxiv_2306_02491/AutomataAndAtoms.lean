module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2306_02491.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Automata, Atoms, and Quotient–Atom Relations

This module formalizes Sections 2, 3, and 4 of Bell, Smertnig, and Tamm,
*Duality of Lattices Associated to Left and Right Quotients* (`arXiv:2306.02491`), including:

## Main results

* `brzozowski_determinize_isMinimal` (Proposition 2, `thm:Brz`): if an NFA `N` has no empty
  states and `N.reverse` is deterministic, then its reachable subset-construction determinization
  `nfaDeterminize N` is a minimal DFA.
* `brzozowski_double_reversal_isMinimal`: Brzozowski's double-reversal minimization algorithm
  produces a minimal DFA equivalent to any NFA `N`.
* `dfaIsMinimal_iff_min_card`: for finite DFAs, minimality (`dfaIsMinimal`) is equivalent to having
  minimum state count among all finite DFAs accepting the same language.
* `rightQuotientEquivLeftAtom`, `leftQuotientEquivRightAtom`, `atoms_and_quotients_automata`
  (Proposition 3, `prop:atoms-rquot`): the four language characterizations of the minimal DFA and
  the átomaton `atomaton L`, together with `atomatonIsoMinDFARDR` (`𝒜 ≅ 𝒟^{RDR}`).
* `rightQuotient_eq_biSup_rightAtom`, `leftQuotient_eq_biSup_leftAtom`,
  `leftAtomOf_le_leftQuotient_iff` (Proposition 6, `prop:r-quot`).
* `biSup_rightQuotient_of_not_le`, `biInf_rightQuotient_of_le`,
  `biSup_leftQuotient_of_not_le`, `biInf_leftQuotient_of_le` (Lemma 7, `prop:U-V`).
-/

public section

namespace Papers.arxiv_2306_02491

universe u v

variable {α : Type u} {σ : Type v}

/-! ### Section 2: Subset Construction, Minimal DFAs, and Brzozowski's Theorem -/

/-- Evaluation of `nfaDeterminize N` from a reachable state tracks `N.evalFrom`. -/
@[simp]
theorem nfaDeterminize_evalFrom_val (N : NFA α σ) (S : Set.range N.eval) (w : List α) :
    ((nfaDeterminize N).evalFrom S w).val = N.evalFrom S.val w := by
  induction w generalizing S with
  | nil =>
    simp [DFA.evalFrom_nil, NFA.evalFrom_nil]
  | cons a ws ih =>
    rw [DFA.evalFrom_cons, NFA.evalFrom_cons, ih, nfaDeterminize_step_val]

/-- Evaluation of `nfaDeterminize N` from the start state equals `N.eval`. -/
@[simp]
theorem nfaDeterminize_eval_val (N : NFA α σ) (w : List α) :
    ((nfaDeterminize N).eval w).val = N.eval w := by
  rw [DFA.eval, nfaDeterminize_evalFrom_val, nfaDeterminize_start_val]
  rfl

/-- Every state of `nfaDeterminize N` is reachable. -/
theorem nfaDeterminize_surjective_eval (N : NFA α σ) :
    Function.Surjective (nfaDeterminize N).eval := by
  rintro ⟨S, w, hw⟩
  refine ⟨w, ?_⟩
  ext1
  simp [hw]

/-- The right language of a state `S` in `nfaDeterminize N` is `N.acceptsFrom S.val`. -/
@[simp]
theorem nfaDeterminize_acceptsFrom (N : NFA α σ) (S : Set.range N.eval) :
    (nfaDeterminize N).acceptsFrom S = N.acceptsFrom S.val := by
  ext w
  rw [DFA.mem_acceptsFrom, mem_nfaDeterminize_accept, nfaDeterminize_evalFrom_val,
    NFA.mem_acceptsFrom]
  constructor
  · rintro ⟨f, hf1, hf2⟩
    exact ⟨f, hf2, hf1⟩
  · rintro ⟨f, hf1, hf2⟩
    exact ⟨f, hf2, hf1⟩

/-- The determinization `nfaDeterminize N` accepts the same language as `N`. -/
@[simp]
theorem nfaDeterminize_accepts (N : NFA α σ) : (nfaDeterminize N).accepts = N.accepts := by
  rw [NFA.accepts_eq_acceptsFrom_start]
  simp [DFA.accepts]

/-- Reversing an NFA exchanges reachability from singletons along reversed words. -/
theorem mem_evalFrom_reverse_iff (N : NFA α σ) (q f : σ) (w : List α) :
    q ∈ N.reverse.evalFrom {f} w.reverse ↔ f ∈ N.evalFrom {q} w := by
  have h := N.disjoint_evalFrom_reverse_iff (x := w.reverse) (S := {q}) (S' := {f})
  rw [List.reverse_reverse, Set.disjoint_singleton_left, Set.disjoint_singleton_left] at h
  exact not_iff_not.mp h

/-- Stepping a subsingleton state set in a partially deterministic NFA preserves subsingleton. -/
theorem nfa_stepSet_subsingleton {N : NFA α σ} (hdet : nfaIsPartialDeterministic N)
    {S : Set σ} (hS : S.Subsingleton) (a : α) : (N.stepSet S a).Subsingleton := by
  rw [nfaIsPartialDeterministic_iff] at hdet
  intro q₁ hq₁ q₂ hq₂
  rw [NFA.mem_stepSet] at hq₁ hq₂
  rcases hq₁ with ⟨p₁, hp₁, hstep₁⟩
  rcases hq₂ with ⟨p₂, hp₂, hstep₂⟩
  have hp : p₁ = p₂ := hS hp₁ hp₂
  subst hp
  exact hdet.2 p₁ a hstep₁ hstep₂

/-- Evaluating a partially deterministic NFA from a subsingleton set produces a subsingleton set. -/
theorem nfa_evalFrom_subsingleton {N : NFA α σ} (hdet : nfaIsPartialDeterministic N)
    {S : Set σ} (hS : S.Subsingleton) (w : List α) : (N.evalFrom S w).Subsingleton := by
  induction w generalizing S with
  | nil =>
    simpa [NFA.evalFrom_nil] using hS
  | cons a ws ih =>
    rw [NFA.evalFrom_cons]
    exact ih (nfa_stepSet_subsingleton hdet hS a)

/-- Generalized Proposition 2 (`thm:Brz`): if `N` has no empty states and `N.reverse` is partially
deterministic, then `nfaDeterminize N` is a minimal DFA. -/
theorem brzozowski_determinize_isMinimal_of_partialDeterministic {N : NFA α σ}
    (hne : nfaHasNoEmptyStates N) (hdet : nfaIsPartialDeterministic N.reverse) :
    dfaIsMinimal (nfaDeterminize N) := by
  rw [dfaIsMinimal_iff]
  rw [nfaHasNoEmptyStates_iff] at hne
  have hstart : N.reverse.start.Subsingleton := (nfaIsPartialDeterministic_iff.mp hdet).1
  refine ⟨nfaDeterminize_surjective_eval N, ?_⟩
  intro S₁ S₂ hacc
  ext1
  have hacc' : N.acceptsFrom S₁.val = N.acceptsFrom S₂.val := by
    simpa [nfaDeterminize_acceptsFrom] using hacc
  have hsub : ∀ {A B : Set σ}, N.acceptsFrom A = N.acceptsFrom B → A ⊆ B := by
    intro A B hAB q hqA
    rcases hne q with ⟨w, hw⟩
    rw [mem_nfaRightLanguage] at hw
    rcases hw with ⟨f, hfacc, hfq⟩
    have hwA : w ∈ N.acceptsFrom A := by
      rw [NFA.mem_acceptsFrom]
      exact ⟨f, hfacc, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hqA, hfq⟩⟩
    rw [hAB, NFA.mem_acceptsFrom] at hwA
    rcases hwA with ⟨f', hf'acc, hB⟩
    rcases NFA.mem_evalFrom_iff_exists.mp hB with ⟨q', hq'B, hf'q'⟩
    have hq_rev : q ∈ N.reverse.evalFrom N.reverse.start w.reverse := by
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨f, hfacc, (mem_evalFrom_reverse_iff N q f w).mpr hfq⟩
    have hq'_rev : q' ∈ N.reverse.evalFrom N.reverse.start w.reverse := by
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨f', hf'acc, (mem_evalFrom_reverse_iff N q' f' w).mpr hf'q'⟩
    have hqq' : q = q' := nfa_evalFrom_subsingleton hdet hstart w.reverse hq_rev hq'_rev
    rwa [hqq']
  exact Set.Subset.antisymm (hsub hacc') (hsub hacc'.symm)

/-- **Proposition 2** (`thm:Brz`, `main.tex:392-396`): if an NFA `N` has no empty states and `N^R`
is deterministic, then `N^D` (`nfaDeterminize N`) is a minimal DFA. -/
theorem brzozowski_determinize_isMinimal {N : NFA α σ}
    (hne : nfaHasNoEmptyStates N) (hdet : nfaIsDeterministic N.reverse) :
    dfaIsMinimal (nfaDeterminize N) :=
  brzozowski_determinize_isMinimal_of_partialDeterministic hne
    (nfaIsPartialDeterministic_of_deterministic hdet)

/-- Every DFA viewed as an NFA via `DFA.toNFA` is deterministic. -/
theorem dfa_toNFA_isDeterministic (D : DFA α σ) : nfaIsDeterministic D.toNFA := by
  rw [nfaIsDeterministic_iff]
  exact ⟨⟨D.start, rfl⟩, fun q a ↦ ⟨D.step q a, rfl⟩⟩

/-- If every state of a DFA `D` is reachable, then `D.toNFA.reverse` has no empty states. -/
theorem dfa_toNFA_reverse_hasNoEmptyStates {D : DFA α σ} (hsurj : Function.Surjective D.eval) :
    nfaHasNoEmptyStates D.toNFA.reverse := by
  rw [nfaHasNoEmptyStates_iff]
  intro q
  rcases hsurj q with ⟨w, hw⟩
  refine ⟨w.reverse, ?_⟩
  rw [mem_nfaRightLanguage]
  refine ⟨D.start, rfl, ?_⟩
  have h1 : q ∈ D.toNFA.evalFrom {D.start} w := by
    rw [DFA.toNFA_evalFrom_match, Set.mem_singleton_iff]
    exact hw.symm
  exact (mem_evalFrom_reverse_iff D.toNFA D.start q w).mpr h1

/-- Brzozowski's double-reversal minimization (`main.tex:398-400`): for any NFA `N`,
`((N^R)^D)^R^D` is a minimal DFA equivalent to `N`. -/
theorem brzozowski_double_reversal_isMinimal (N : NFA α σ) :
    let D := nfaDeterminize (nfaDeterminize N.reverse).toNFA.reverse
    dfaIsMinimal D ∧ D.accepts = N.accepts := by
  dsimp only
  constructor
  · apply brzozowski_determinize_isMinimal
    · exact dfa_toNFA_reverse_hasNoEmptyStates (nfaDeterminize_surjective_eval N.reverse)
    · rw [NFA.reverse_reverse]
      exact dfa_toNFA_isDeterministic (nfaDeterminize N.reverse)
  · ext w
    rw [nfaDeterminize_accepts, NFA.mem_accepts_reverse, DFA.toNFA_correct,
      nfaDeterminize_accepts, NFA.mem_accepts_reverse, List.reverse_reverse]

/-- Evaluating `L.toDFA` on a word `w` reaches the left quotient `w⁻¹ L`. -/
@[simp]
theorem toDFA_eval_val (L : Language α) (w : List α) :
    (L.toDFA.eval w).val = L.leftQuotient w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [DFA.eval_append_singleton, Language.step_toDFA, ih, Language.leftQuotient_append]

/-- The right language of a state `s` in `L.toDFA` is `s.val`. -/
@[simp]
theorem toDFA_acceptsFrom (L : Language α) (s : LeftQuotient L) :
    L.toDFA.acceptsFrom s = s.val := by
  rcases s with ⟨K, w, hw⟩
  have hs : L.toDFA.eval w = ⟨K, w, hw⟩ := by
    ext1
    rw [toDFA_eval_val, hw]
  have h1 : L.toDFA.acceptsFrom (L.toDFA.eval w) = L.leftQuotient w := by
    rw [← Language.leftQuotient_accepts_apply, Language.accepts_toDFA]
  exact (congrArg L.toDFA.acceptsFrom hs.symm).trans (h1.trans hw)

/-- The canonical left-quotient DFA `L.toDFA` is minimal. -/
theorem toDFA_isMinimal (L : Language α) : dfaIsMinimal L.toDFA := by
  rw [dfaIsMinimal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, w, hw⟩
    exact ⟨w, by ext1; rw [toDFA_eval_val, hw]⟩
  · intro s₁ s₂ h
    ext1
    rwa [toDFA_acceptsFrom, toDFA_acceptsFrom] at h

/-- Any minimal DFA `D` accepting `L` is isomorphic to `L.toDFA` via `D.acceptsFrom`. -/
noncomputable def dfaIsMinimalEquivToDFA {D : DFA α σ} {L : Language α}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) : σ ≃ LeftQuotient L :=
  Equiv.ofBijective
    (fun q ↦ ⟨D.acceptsFrom q, by
      have hsurj : Function.Surjective D.eval := (dfaIsMinimal_iff.mp hmin).1
      rcases hsurj q with ⟨w, rfl⟩
      exact ⟨w, by rw [← hacc, Language.leftQuotient_accepts_apply]⟩⟩)
    ⟨fun q₁ q₂ h ↦ (dfaIsMinimal_iff.mp hmin).2 (congrArg Subtype.val h), fun ⟨K, w, hw⟩ ↦ by
      refine ⟨D.eval w, ?_⟩
      apply Subtype.ext
      change D.acceptsFrom (D.eval w) = K
      rw [← Language.leftQuotient_accepts_apply, hacc, hw]⟩

/-- Underlying language of `dfaIsMinimalEquivToDFA`. -/
@[simp]
theorem dfaIsMinimalEquivToDFA_val {D : DFA α σ} {L : Language α}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) (q : σ) :
    (dfaIsMinimalEquivToDFA hmin hacc q).val = D.acceptsFrom q := by
  rfl

/-- Reindexing a minimal DFA `D` accepting `L` by `dfaIsMinimalEquivToDFA` yields `L.toDFA`. -/
theorem dfaIsMinimal_reindex_eq_toDFA {D : DFA α σ} {L : Language α}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) :
    DFA.reindex (dfaIsMinimalEquivToDFA hmin hacc) D = L.toDFA := by
  let e := dfaIsMinimalEquivToDFA hmin hacc
  have he : ∀ q : σ, (e q).val = D.acceptsFrom q := dfaIsMinimalEquivToDFA_val hmin hacc
  have hstep :
      ∀ (q : σ) (a : α), D.acceptsFrom (D.step q a) = (D.acceptsFrom q).leftQuotient [a] := by
    intro q a
    ext x
    simp [DFA.mem_acceptsFrom, Language.mem_leftQuotient, DFA.evalFrom_cons]
  have hstep_eq :
      (fun s a ↦ e (D.step (e.symm s) a)) = L.toDFA.step := by
    funext s a
    ext1
    rw [he, hstep, Language.step_toDFA]
    have hsymm : (e (e.symm s)).val = s.val := by rw [e.apply_symm_apply]
    rw [he] at hsymm
    rw [hsymm]
  have hstart_eq : e D.start = L.toDFA.start := by
    ext1
    rw [he, Language.start_toDFA]
    exact hacc
  have haccept_eq : (e.symm ⁻¹' D.accept) = L.toDFA.accept := by
    ext s
    change e.symm s ∈ D.accept ↔ [] ∈ s.val
    have hsymm : (e (e.symm s)).val = s.val := by rw [e.apply_symm_apply]
    rw [he] at hsymm
    rw [← hsymm, DFA.mem_acceptsFrom, DFA.evalFrom_nil]
  change DFA.mk (fun s a ↦ e (D.step (e.symm s) a)) (e D.start) (e.symm ⁻¹' D.accept) =
    DFA.mk L.toDFA.step L.toDFA.start L.toDFA.accept
  rw [hstep_eq, hstart_eq, haccept_eq]

/-- For any finite DFA `D`, `Nat.card (LeftQuotient D.accepts) ≤ Nat.card σ`. -/
theorem card_leftQuotient_le_card_states [Finite σ] (D : DFA α σ) :
    Nat.card (LeftQuotient D.accepts) ≤ Nat.card σ := by
  classical
  let f : σ → LeftQuotient D.accepts := fun q ↦
    if h : ∃ w, D.eval w = q then
      ⟨D.acceptsFrom q, by
        rcases h with ⟨w, rfl⟩
        exact ⟨w, Language.leftQuotient_accepts_apply D w⟩⟩
    else ⟨D.accepts, [], Language.leftQuotient_nil _⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨K, w, hw⟩
    refine ⟨D.eval w, ?_⟩
    have hex : ∃ w', D.eval w' = D.eval w := ⟨w, rfl⟩
    apply Subtype.ext
    dsimp only [f]
    rw [dite_eq_left hex]
    dsimp only
    rw [← Language.leftQuotient_accepts_apply, hw]
  exact Nat.card_le_card_of_surjective f hsurj

/-- A finite DFA is minimal if and only if its state count equals
`Nat.card (LeftQuotient D.accepts)`. -/
theorem dfaIsMinimal_iff_card_eq_leftQuotient [Finite σ] (D : DFA α σ) :
    dfaIsMinimal D ↔ Nat.card σ = Nat.card (LeftQuotient D.accepts) := by
  classical
  have hreg : D.accepts.IsRegular := by
    have : Fintype σ := Fintype.ofFinite σ
    exact Language.isRegular_iff.mpr ⟨σ, this, D, rfl⟩
  have hfinQ : Finite (LeftQuotient D.accepts) := finite_leftQuotient hreg
  constructor
  · intro hmin
    exact Nat.card_congr (dfaIsMinimalEquivToDFA hmin rfl)
  · intro hcard
    rw [dfaIsMinimal_iff]
    have hsurj : Function.Surjective D.eval := by
      let f : Set.range D.eval → LeftQuotient D.accepts := fun s ↦
        ⟨D.acceptsFrom s.val, by
          rcases s.prop with ⟨w, hw⟩
          exact ⟨w, by rw [Language.leftQuotient_accepts_apply, hw]⟩⟩
      have hf : Function.Surjective f := by
        rintro ⟨K, w, hw⟩
        refine ⟨⟨D.eval w, Set.mem_range_self w⟩, ?_⟩
        apply Subtype.ext
        change D.acceptsFrom (D.eval w) = K
        rw [← Language.leftQuotient_accepts_apply, hw]
      have hle1 : Nat.card (LeftQuotient D.accepts) ≤ Nat.card (Set.range D.eval) :=
        Nat.card_le_card_of_surjective f hf
      have hle2 : Nat.card (Set.range D.eval) ≤ Nat.card σ :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have heq : Nat.card (Set.range D.eval) = Nat.card σ := le_antisymm hle2 (hcard ▸ hle1)
      have hfinS : Fintype σ := Fintype.ofFinite σ
      have hfinR : Fintype (Set.range D.eval) := Fintype.ofFinite _
      have hcard_eq : Fintype.card (Set.range D.eval) = Fintype.card σ := by
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heq
      have hbij : Function.Bijective (Subtype.val : Set.range D.eval → σ) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩
      intro q
      rcases hbij.2 q with ⟨⟨q', w, hw⟩, rfl⟩
      exact ⟨w, hw⟩
    have hinj : Function.Injective D.acceptsFrom := by
      let g : σ → LeftQuotient D.accepts := fun q ↦
        ⟨D.acceptsFrom q, by
          rcases hsurj q with ⟨w, rfl⟩
          exact ⟨w, Language.leftQuotient_accepts_apply D w⟩⟩
      have hg_surj : Function.Surjective g := by
        rintro ⟨K, w, hw⟩
        refine ⟨D.eval w, ?_⟩
        apply Subtype.ext
        change D.acceptsFrom (D.eval w) = K
        rw [← Language.leftQuotient_accepts_apply, hw]
      have hfinS : Fintype σ := Fintype.ofFinite σ
      have hfinQ' : Fintype (LeftQuotient D.accepts) := Fintype.ofFinite _
      have hcard_eq : Fintype.card σ = Fintype.card (LeftQuotient D.accepts) := by
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard_eq⟩
      intro q₁ q₂ h
      exact hg_bij.1 (Subtype.ext h)
    exact ⟨hsurj, hinj⟩

/-- A finite DFA is minimal if and only if it has the minimum number of states among all finite
DFAs accepting the same language. -/
theorem dfaIsMinimal_iff_min_card [Finite σ] (D : DFA α σ) :
    dfaIsMinimal D ↔
      ∀ (τ : Type u) [Finite τ] (D' : DFA α τ), D'.accepts = D.accepts →
        Nat.card σ ≤ Nat.card τ := by
  have hreg : D.accepts.IsRegular := by
    have : Fintype σ := Fintype.ofFinite σ
    exact Language.isRegular_iff.mpr ⟨σ, this, D, rfl⟩
  have hfinQ : Finite (LeftQuotient D.accepts) := finite_leftQuotient hreg
  rw [dfaIsMinimal_iff_card_eq_leftQuotient]
  constructor
  · intro hcard τ _ D' hacc
    rw [hcard, ← hacc]
    exact card_leftQuotient_le_card_states D'
  · intro hmin
    have hle1 : Nat.card σ ≤ Nat.card (LeftQuotient D.accepts) :=
      hmin (LeftQuotient D.accepts) D.accepts.toDFA (Language.accepts_toDFA D.accepts)
    exact le_antisymm hle1 (card_leftQuotient_le_card_states D)

/-! ### Section 3: Atoms, Congruences, and the Átomaton -/

/-- A word `x` belongs to `leftAtomOf L R` iff `R.val = rightQuotient L x`, which characterizes
`leftAtomOf L R` as an atomic intersection of left quotients. -/
theorem leftAtomOf_eq_leftAtomicInter (L : Language α) (R : RightQuotient L) :
    leftAtomOf L R = leftAtomicInter L { K : LeftQuotient L | leftAtomOf L R ≤ K.val } := by
  rcases R.prop with ⟨v, hv⟩
  have hvA : v ∈ leftAtomOf L R := mem_leftAtomOf.mpr hv
  ext x
  rw [mem_leftAtomOf, mem_leftAtomicInter]
  constructor
  · intro hx K
    rcases K.prop with ⟨u, hu⟩
    change x ∈ K.val ↔ leftAtomOf L R ≤ K.val
    constructor
    · intro hxK
      rw [language_le_iff]
      intro y hy
      rw [mem_leftAtomOf] at hy
      have huR : u ∈ R.val := by
        rw [← hx, mem_rightQuotient, ← Language.mem_leftQuotient, hu]
        exact hxK
      rw [← hy, mem_rightQuotient] at huR
      rw [← hu, Language.mem_leftQuotient]
      exact huR
    · intro hle
      exact language_le_iff.mp hle x (mem_leftAtomOf.mpr hx)
  · intro h
    rw [← hv]
    ext u
    rw [mem_rightQuotient, mem_rightQuotient]
    have hK := h ⟨L.leftQuotient u, u, rfl⟩
    change u ++ x ∈ L ↔ leftAtomOf L R ≤ L.leftQuotient u at hK
    rw [hK]
    constructor
    · intro hle
      exact language_le_iff.mp hle v hvA
    · intro huv
      rw [language_le_iff]
      intro y hy
      rw [mem_leftAtomOf] at hy
      rw [Language.mem_leftQuotient]
      have huR : u ∈ R.val := by
        rw [← hv, mem_rightQuotient]
        exact huv
      rwa [← hy, mem_rightQuotient] at huR

/-- Every canonical left atom `leftAtomOf L R` is nonempty. -/
theorem leftAtomOf_ne_bot (L : Language α) (R : RightQuotient L) : leftAtomOf L R ≠ ⊥ := by
  rw [language_ne_bot_iff]
  rcases R.prop with ⟨v, hv⟩
  exact ⟨v, mem_leftAtomOf.mpr hv⟩

/-- Every canonical left atom `leftAtomOf L R` belongs to `leftAtoms L`. -/
theorem leftAtomOf_mem_leftAtoms (L : Language α) (R : RightQuotient L) :
    leftAtomOf L R ∈ leftAtoms L :=
  mem_leftAtoms_iff.mpr
    ⟨{ K | leftAtomOf L R ≤ K.val }, leftAtomOf_eq_leftAtomicInter L R, leftAtomOf_ne_bot L R⟩

/-- Every left atom of `L` is `leftAtomOf L R` for some right quotient `R`. -/
theorem exists_rightQuotient_of_mem_leftAtoms {L : Language α} {A : Language α}
    (hA : A ∈ leftAtoms L) : ∃ R : RightQuotient L, leftAtomOf L R = A := by
  rcases mem_leftAtoms_iff.mp hA with ⟨S, rfl, hne⟩
  rcases language_ne_bot_iff.mp hne with ⟨v, hv⟩
  refine ⟨⟨rightQuotient L v, v, rfl⟩, ?_⟩
  ext x
  rw [mem_leftAtomOf, mem_leftAtomicInter]
  rw [mem_leftAtomicInter] at hv
  constructor
  · intro hxv K
    rcases K.prop with ⟨u, hu⟩
    rw [← hv K, ← hu, Language.mem_leftQuotient, Language.mem_leftQuotient]
    have hmem : u ∈ rightQuotient L x ↔ u ∈ rightQuotient L v := by rw [hxv]
    simpa [mem_rightQuotient] using hmem
  · intro hx
    ext u
    rw [mem_rightQuotient, mem_rightQuotient]
    have h1 := hx ⟨L.leftQuotient u, u, rfl⟩
    have h2 := hv ⟨L.leftQuotient u, u, rfl⟩
    simpa [Language.mem_leftQuotient] using h1.trans h2.symm

/-- Distinct right quotients yield disjoint left atoms. -/
theorem disjoint_leftAtomOf {L : Language α} {R₁ R₂ : RightQuotient L} (h : R₁ ≠ R₂) :
    Disjoint (leftAtomOf L R₁) (leftAtomOf L R₂) := by
  rw [language_disjoint_iff]
  intro w hw₁ hw₂
  have h1 : rightQuotient L w = R₁.val := mem_leftAtomOf.mp hw₁
  have h2 : rightQuotient L w = R₂.val := mem_leftAtomOf.mp hw₂
  apply h
  ext1
  exact h1.symm.trans h2

/-- `leftAtomOf L` is injective on `RightQuotient L`. -/
theorem leftAtomOf_injective (L : Language α) : Function.Injective (leftAtomOf L) := by
  intro R₁ R₂ h
  rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R₁) with ⟨w, hw⟩
  have hw₂ : w ∈ leftAtomOf L R₂ := by rwa [← h]
  have h1 : rightQuotient L w = R₁.val := mem_leftAtomOf.mp hw
  have h2 : rightQuotient L w = R₂.val := mem_leftAtomOf.mp hw₂
  ext1
  exact h1.symm.trans h2

/-- The canonical bijection between right quotients and left atoms of `L` (Proposition 3 /
Notation 4). -/
noncomputable def rightQuotientEquivLeftAtom (L : Language α) : RightQuotient L ≃ LeftAtom L :=
  Equiv.ofBijective (fun R ↦ ⟨leftAtomOf L R, leftAtomOf_mem_leftAtoms L R⟩)
    ⟨fun _ _ h ↦ leftAtomOf_injective L (congrArg Subtype.val h), fun ⟨A, hA⟩ ↦ by
      rcases exists_rightQuotient_of_mem_leftAtoms hA with ⟨R, hR⟩
      exact ⟨R, Subtype.ext hR⟩⟩

/-- Underlying language of `rightQuotientEquivLeftAtom L R`. -/
@[simp]
theorem rightQuotientEquivLeftAtom_val (L : Language α) (R : RightQuotient L) :
    (rightQuotientEquivLeftAtom L R).val = leftAtomOf L R := by
  rfl

/-- Right-sided analog: `rightAtomOf L K` is a right atomic intersection. -/
theorem rightAtomOf_eq_rightAtomicInter (L : Language α) (K : LeftQuotient L) :
    rightAtomOf L K = rightAtomicInter L { R : RightQuotient L | rightAtomOf L K ≤ R.val } := by
  rcases K.prop with ⟨u, hu⟩
  have huB : u ∈ rightAtomOf L K := mem_rightAtomOf.mpr hu
  ext x
  rw [mem_rightAtomOf, mem_rightAtomicInter]
  constructor
  · intro hx R
    rcases R.prop with ⟨v, hv⟩
    change x ∈ R.val ↔ rightAtomOf L K ≤ R.val
    constructor
    · intro hxR
      rw [language_le_iff]
      intro y hy
      rw [mem_rightAtomOf] at hy
      have hvK : v ∈ K.val := by
        rw [← hx, Language.mem_leftQuotient, ← mem_rightQuotient, hv]
        exact hxR
      rw [← hy, Language.mem_leftQuotient] at hvK
      rw [← hv, mem_rightQuotient]
      exact hvK
    · intro hle
      exact language_le_iff.mp hle x (mem_rightAtomOf.mpr hx)
  · intro h
    rw [← hu]
    ext v
    rw [Language.mem_leftQuotient, Language.mem_leftQuotient]
    have hR := h ⟨rightQuotient L v, v, rfl⟩
    rw [mem_rightQuotient] at hR
    change x ++ v ∈ L ↔ rightAtomOf L K ≤ rightQuotient L v at hR
    rw [hR]
    constructor
    · intro hle
      exact mem_rightQuotient.mp (language_le_iff.mp hle u huB)
    · intro huv
      rw [language_le_iff]
      intro y hy
      rw [mem_rightAtomOf] at hy
      rw [mem_rightQuotient]
      have hvK : v ∈ K.val := by
        rw [← hu, Language.mem_leftQuotient]
        exact huv
      rwa [← hy, Language.mem_leftQuotient] at hvK

/-- Every canonical right atom `rightAtomOf L K` is nonempty. -/
theorem rightAtomOf_ne_bot (L : Language α) (K : LeftQuotient L) : rightAtomOf L K ≠ ⊥ := by
  rw [language_ne_bot_iff]
  rcases K.prop with ⟨u, hu⟩
  exact ⟨u, mem_rightAtomOf.mpr hu⟩

/-- Every canonical right atom `rightAtomOf L K` belongs to `rightAtoms L`. -/
theorem rightAtomOf_mem_rightAtoms (L : Language α) (K : LeftQuotient L) :
    rightAtomOf L K ∈ rightAtoms L :=
  mem_rightAtoms_iff.mpr
    ⟨{ R | rightAtomOf L K ≤ R.val }, rightAtomOf_eq_rightAtomicInter L K, rightAtomOf_ne_bot L K⟩

/-- Every right atom of `L` is `rightAtomOf L K` for some left quotient `K`. -/
theorem exists_leftQuotient_of_mem_rightAtoms {L : Language α} {B : Language α}
    (hB : B ∈ rightAtoms L) : ∃ K : LeftQuotient L, rightAtomOf L K = B := by
  rcases mem_rightAtoms_iff.mp hB with ⟨T, rfl, hne⟩
  rcases language_ne_bot_iff.mp hne with ⟨u, hu⟩
  refine ⟨⟨L.leftQuotient u, u, rfl⟩, ?_⟩
  ext x
  rw [mem_rightAtomOf, mem_rightAtomicInter]
  rw [mem_rightAtomicInter] at hu
  constructor
  · intro hxu R
    rcases R.prop with ⟨v, hv⟩
    rw [← hu R, ← hv, mem_rightQuotient, mem_rightQuotient]
    have hmem : v ∈ L.leftQuotient x ↔ v ∈ L.leftQuotient u := by rw [hxu]
    simpa [Language.mem_leftQuotient] using hmem
  · intro hx
    ext v
    rw [Language.mem_leftQuotient, Language.mem_leftQuotient]
    have h1 := hx ⟨rightQuotient L v, v, rfl⟩
    have h2 := hu ⟨rightQuotient L v, v, rfl⟩
    simpa [mem_rightQuotient] using h1.trans h2.symm

/-- Distinct left quotients yield disjoint right atoms. -/
theorem disjoint_rightAtomOf {L : Language α} {K₁ K₂ : LeftQuotient L} (h : K₁ ≠ K₂) :
    Disjoint (rightAtomOf L K₁) (rightAtomOf L K₂) := by
  rw [language_disjoint_iff]
  intro w hw₁ hw₂
  have h1 : L.leftQuotient w = K₁.val := mem_rightAtomOf.mp hw₁
  have h2 : L.leftQuotient w = K₂.val := mem_rightAtomOf.mp hw₂
  apply h
  ext1
  exact h1.symm.trans h2

/-- `rightAtomOf L` is injective on `LeftQuotient L`. -/
theorem rightAtomOf_injective (L : Language α) : Function.Injective (rightAtomOf L) := by
  intro K₁ K₂ h
  rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K₁) with ⟨w, hw⟩
  have hw₂ : w ∈ rightAtomOf L K₂ := by rwa [← h]
  have h1 : L.leftQuotient w = K₁.val := mem_rightAtomOf.mp hw
  have h2 : L.leftQuotient w = K₂.val := mem_rightAtomOf.mp hw₂
  ext1
  exact h1.symm.trans h2

/-- The canonical bijection between left quotients and right atoms of `L` (Proposition 3 /
Notation 4). -/
noncomputable def leftQuotientEquivRightAtom (L : Language α) : LeftQuotient L ≃ RightAtom L :=
  Equiv.ofBijective (fun K ↦ ⟨rightAtomOf L K, rightAtomOf_mem_rightAtoms L K⟩)
    ⟨fun _ _ h ↦ rightAtomOf_injective L (congrArg Subtype.val h), fun ⟨B, hB⟩ ↦ by
      rcases exists_leftQuotient_of_mem_rightAtoms hB with ⟨K, hK⟩
      exact ⟨K, Subtype.ext hK⟩⟩

/-- Underlying language of `leftQuotientEquivRightAtom L K`. -/
@[simp]
theorem leftQuotientEquivRightAtom_val (L : Language α) (K : LeftQuotient L) :
    (leftQuotientEquivRightAtom L K).val = rightAtomOf L K := by
  rfl

/-- Left atoms partition `Σ*`. -/
theorem iSup_leftAtomOf (L : Language α) : (⨆ R : RightQuotient L, leftAtomOf L R) = ⊤ := by
  ext w
  simp only [Language.mem_iSup, mem_leftAtomOf, mem_top_language, iff_true]
  exact ⟨⟨rightQuotient L w, w, rfl⟩, rfl⟩

/-- Right atoms partition `Σ*`. -/
theorem iSup_rightAtomOf (L : Language α) : (⨆ K : LeftQuotient L, rightAtomOf L K) = ⊤ := by
  ext w
  simp only [Language.mem_iSup, mem_rightAtomOf, mem_top_language, iff_true]
  exact ⟨⟨L.leftQuotient w, w, rfl⟩, rfl⟩

/-- There is a unique final left atom of `L` (`main.tex:415`). -/
theorem existsUnique_finalLeftAtom (L : Language α) :
    ∃! A : LeftAtom L, IsFinalLeftAtom L A := by
  let Rf : RightQuotient L := ⟨L, [], rightQuotient_nil L⟩
  refine ⟨rightQuotientEquivLeftAtom L Rf, ?_, ?_⟩
  · dsimp only
    rw [isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf, rightQuotient_nil]
  · intro A hA
    rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
    rw [isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf,
      rightQuotient_nil] at hA
    congr 1
    exact Subtype.ext hA.symm

/-- Left atoms are the equivalence classes of the left congruence `${}_L{\equiv}`
(`main.tex:496-499`). -/
theorem leftAtomOf_eq_leftCongr_class (L : Language α) (x : List α) :
    leftAtomOf L ⟨rightQuotient L x, x, rfl⟩ =
      { y : List α | ∀ u : List α, u ++ y ∈ L ↔ u ++ x ∈ L } := by
  ext y
  rw [mem_leftAtomOf]
  change rightQuotient L y = rightQuotient L x ↔ ∀ u : List α, u ++ y ∈ L ↔ u ++ x ∈ L
  constructor
  · intro h u
    have := congrArg (fun M : Language α ↦ u ∈ M) h
    simpa [mem_rightQuotient] using this
  · intro h
    ext u
    rw [mem_rightQuotient, mem_rightQuotient]
    exact h u

/-- Right atoms are the equivalence classes of the Nerode right congruence `≡_L`
(`main.tex:492-495`). -/
theorem rightAtomOf_eq_nerodeCongr_class (L : Language α) (x : List α) :
    rightAtomOf L ⟨L.leftQuotient x, x, rfl⟩ =
      { y : List α | ∀ v : List α, y ++ v ∈ L ↔ x ++ v ∈ L } := by
  ext y
  rw [mem_rightAtomOf]
  change L.leftQuotient y = L.leftQuotient x ↔ ∀ v : List α, y ++ v ∈ L ↔ x ++ v ∈ L
  constructor
  · intro h v
    have := congrArg (fun M : Language α ↦ v ∈ M) h
    simpa [Language.mem_leftQuotient] using this
  · intro h
    ext v
    exact h v

/-! ### Átomaton Transitions and Proposition 3 (`prop:atoms-rquot`) -/

/-- Transitions in the átomaton `atomaton L` are characterized by right quotients:
`A_j ∈ α(A_i, a)` iff `R_j a⁻¹ = R_i`. -/
theorem atomaton_step_iff (L : Language α) (R₁ R₂ : RightQuotient L) (a : α) :
    rightQuotientEquivLeftAtom L R₂ ∈
      (atomaton L).step (rightQuotientEquivLeftAtom L R₁) a ↔
      rightQuotient R₂.val [a] = R₁.val := by
  rw [mem_atomaton_step_iff, rightQuotientEquivLeftAtom_val, rightQuotientEquivLeftAtom_val]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R₂) with ⟨w, hw⟩
    have haw : a :: w ∈ leftAtomOf L R₁ := by
      have := language_le_iff.mp hle w hw
      simpa [Language.mem_leftQuotient] using this
    rw [mem_leftAtomOf] at hw haw
    rw [← hw, ← haw]
    ext u
    simp [mem_rightQuotient, List.append_assoc]
  · intro heq
    rw [language_le_iff]
    intro w hw
    rw [mem_leftAtomOf] at hw
    rw [Language.mem_leftQuotient, mem_leftAtomOf, ← heq, ← hw]
    ext u
    simp [mem_rightQuotient, List.append_assoc]

/-- Extended transitions in the átomaton `atomaton L`: `A_j ∈ α(A_i, w)` iff `R_j w⁻¹ = R_i`. -/
theorem atomaton_evalFrom_iff (L : Language α) (R₁ R₂ : RightQuotient L) (w : List α) :
    rightQuotientEquivLeftAtom L R₂ ∈
      (atomaton L).evalFrom {rightQuotientEquivLeftAtom L R₁} w ↔
      rightQuotient R₂.val w = R₁.val := by
  induction w generalizing R₁ with
  | nil =>
    rw [NFA.evalFrom_nil, Set.mem_singleton_iff, rightQuotient_nil]
    constructor
    · intro h
      have hR := (rightQuotientEquivLeftAtom L).injective h
      exact congrArg Subtype.val hR
    · intro h
      exact congrArg (rightQuotientEquivLeftAtom L) (Subtype.ext h)
  | cons a ws ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨A, hAstep, hAws⟩
      rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨Rmid, rfl⟩
      rw [atomaton_step_iff] at hAstep
      rw [ih] at hAws
      rw [← hAstep, ← hAws]
      ext u
      simp [mem_rightQuotient, List.append_assoc]
    · intro h
      rcases R₂ with ⟨R₂val, v, hv⟩
      let Rmid : RightQuotient L := ⟨rightQuotient R₂val ws, ws ++ v, by
        rw [rightQuotient_append, hv]⟩
      refine ⟨rightQuotientEquivLeftAtom L Rmid, ?_, ?_⟩
      · rw [atomaton_step_iff]
        rw [← h]
        ext u
        simp [Rmid, mem_rightQuotient, List.append_assoc]
      · rw [ih]

/-- Initial states of `atomaton L` are precisely the left atoms whose corresponding right quotient
contains the empty word `[]`. -/
theorem atomaton_mem_start_iff (L : Language α) (R : RightQuotient L) :
    rightQuotientEquivLeftAtom L R ∈ (atomaton L).start ↔ [] ∈ R.val := by
  rw [mem_atomaton_start_iff, isInitialLeftAtom_iff, rightQuotientEquivLeftAtom_val]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨w, hw⟩
    have hwL : w ∈ L := language_le_iff.mp hle w hw
    rw [mem_leftAtomOf] at hw
    rw [← hw, mem_rightQuotient, List.nil_append]
    exact hwL
  · intro hnil
    rw [language_le_iff]
    intro w hw
    rw [mem_leftAtomOf] at hw
    rw [← hw, mem_rightQuotient, List.nil_append] at hnil
    exact hnil

/-- The right language of a state `A` in `atomaton L` is `A.val` (Proposition 3(ii)). -/
@[simp]
theorem atomaton_rightLanguage (L : Language α) (A : LeftAtom L) :
    nfaRightLanguage (atomaton L) A = A.val := by
  rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
  ext w
  rw [mem_nfaRightLanguage, rightQuotientEquivLeftAtom_val]
  let Rf : RightQuotient L := ⟨L, [], rightQuotient_nil L⟩
  have hRf_final : IsFinalLeftAtom L (rightQuotientEquivLeftAtom L Rf) := by
    rw [isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf, rightQuotient_nil]
  constructor
  · rintro ⟨Af, hAf, hpath⟩
    rcases (rightQuotientEquivLeftAtom L).surjective Af with ⟨R', rfl⟩
    rw [mem_atomaton_accept_iff] at hAf
    have hR' : R' = Rf :=
      (rightQuotientEquivLeftAtom L).injective ((existsUnique_finalLeftAtom L).unique hAf hRf_final)
    subst hR'
    rw [atomaton_evalFrom_iff] at hpath
    exact mem_leftAtomOf.mpr hpath
  · intro hw
    refine ⟨rightQuotientEquivLeftAtom L Rf, mem_atomaton_accept_iff.mpr hRf_final, ?_⟩
    rw [atomaton_evalFrom_iff]
    exact mem_leftAtomOf.mp hw

/-- The left language of a state `rightQuotientEquivLeftAtom L R` in `atomaton L` is `R.val`
(Proposition 3(iii)). -/
@[simp]
theorem atomaton_leftLanguage (L : Language α) (R : RightQuotient L) :
    nfaLeftLanguage (atomaton L) (rightQuotientEquivLeftAtom L R) = R.val := by
  ext w
  rw [mem_nfaLeftLanguage, NFA.eval, NFA.mem_evalFrom_iff_exists]
  constructor
  · rintro ⟨Ai, hAi, hpath⟩
    rcases (rightQuotientEquivLeftAtom L).surjective Ai with ⟨Ri, rfl⟩
    rw [atomaton_mem_start_iff] at hAi
    rw [atomaton_evalFrom_iff] at hpath
    rw [← hpath, mem_rightQuotient, List.nil_append] at hAi
    exact hAi
  · intro hw
    rcases R with ⟨Rval, v, hv⟩
    let Ri : RightQuotient L := ⟨rightQuotient Rval w, w ++ v, by
      rw [rightQuotient_append, hv]⟩
    refine ⟨rightQuotientEquivLeftAtom L Ri, ?_, ?_⟩
    · rw [atomaton_mem_start_iff]
      change [] ∈ rightQuotient Rval w
      rwa [mem_rightQuotient, List.nil_append]
    · rw [atomaton_evalFrom_iff]

/-- The átomaton of `L` accepts `L`. -/
@[simp]
theorem atomaton_accepts (L : Language α) : (atomaton L).accepts = L := by
  ext w
  rw [NFA.mem_accepts]
  let Rf : RightQuotient L := ⟨L, [], rightQuotient_nil L⟩
  have hRf_final : IsFinalLeftAtom L (rightQuotientEquivLeftAtom L Rf) := by
    rw [isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf, rightQuotient_nil]
  constructor
  · rintro ⟨Af, hAf, hmem⟩
    rcases (rightQuotientEquivLeftAtom L).surjective Af with ⟨R', rfl⟩
    rw [mem_atomaton_accept_iff] at hAf
    have hR' : R' = Rf :=
      (rightQuotientEquivLeftAtom L).injective ((existsUnique_finalLeftAtom L).unique hAf hRf_final)
    subst hR'
    have hw : w ∈ nfaLeftLanguage (atomaton L) (rightQuotientEquivLeftAtom L Rf) :=
      mem_nfaLeftLanguage.mpr hmem
    rw [atomaton_leftLanguage] at hw
    exact hw
  · intro hw
    refine ⟨rightQuotientEquivLeftAtom L Rf, mem_atomaton_accept_iff.mpr hRf_final, ?_⟩
    have hw' : w ∈ nfaLeftLanguage (atomaton L) (rightQuotientEquivLeftAtom L Rf) := by
      rw [atomaton_leftLanguage]
      exact hw
    exact mem_nfaLeftLanguage.mp hw'

/-- The reverse of the átomaton of `L` is deterministic (`main.tex:605`). -/
theorem atomaton_reverse_isDeterministic (L : Language α) :
    nfaIsDeterministic (atomaton L).reverse := by
  rw [nfaIsDeterministic_iff]
  let Rf : RightQuotient L := ⟨L, [], rightQuotient_nil L⟩
  have hRf_final : IsFinalLeftAtom L (rightQuotientEquivLeftAtom L Rf) := by
    rw [isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf, rightQuotient_nil]
  refine ⟨⟨rightQuotientEquivLeftAtom L Rf, ?_⟩, ?_⟩
  · ext A
    rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
    change rightQuotientEquivLeftAtom L R ∈ (atomaton L).accept ↔
      rightQuotientEquivLeftAtom L R = rightQuotientEquivLeftAtom L Rf
    rw [mem_atomaton_accept_iff]
    constructor
    · intro hA
      exact (existsUnique_finalLeftAtom L).unique hA hRf_final
    · intro h
      rwa [h]
  · intro A a
    rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
    rcases R with ⟨Rval, v, hv⟩
    let R' : RightQuotient L := ⟨rightQuotient Rval [a], [a] ++ v, by
      rw [rightQuotient_append, hv]⟩
    refine ⟨rightQuotientEquivLeftAtom L R', ?_⟩
    ext B
    rcases (rightQuotientEquivLeftAtom L).surjective B with ⟨Rb, rfl⟩
    change rightQuotientEquivLeftAtom L ⟨Rval, v, hv⟩ ∈
      (atomaton L).step (rightQuotientEquivLeftAtom L Rb) a ↔
      rightQuotientEquivLeftAtom L Rb = rightQuotientEquivLeftAtom L R'
    rw [atomaton_step_iff]
    constructor
    · intro h
      exact congrArg (rightQuotientEquivLeftAtom L) (Subtype.ext h.symm)
    · intro h
      exact (congrArg Subtype.val ((rightQuotientEquivLeftAtom L).injective h)).symm

/-- For any minimal DFA `D` accepting `L`, the right language of state `q` is a left quotient and
the left language of `q` is the corresponding right atom. -/
theorem minimalDFA_leftLanguage_eq_rightAtomOf {D : DFA α σ} {L : Language α}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) (q : σ) :
    dfaLeftLanguage D q = rightAtomOf L (dfaIsMinimalEquivToDFA hmin hacc q) := by
  ext w
  rw [mem_dfaLeftLanguage, mem_rightAtomOf, dfaIsMinimalEquivToDFA_val,
    ← hacc, Language.leftQuotient_accepts_apply]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (dfaIsMinimal_iff.mp hmin).2 h⟩

/-- The átomaton `𝒜` of `L` is isomorphic to `𝒟^{RDR}` for any minimal DFA `𝒟` accepting `L`
(proof of Proposition 3, `main.tex:600-603`). -/
noncomputable def atomatonIsoMinDFARDR {D : DFA α σ} {L : Language α}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) :
    NFAIso (atomaton L) (nfaDeterminize D.toNFA.reverse).toNFA.reverse := by
  have hsurj : Function.Surjective D.eval := (dfaIsMinimal_iff.mp hmin).1
  have heval_rev : ∀ (w : List α) (q : σ),
      q ∈ D.toNFA.reverse.eval w ↔ w.reverse ∈ D.acceptsFrom q := by
    intro w q
    rw [NFA.eval, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨f, hf, hmem⟩
      have hmem' : q ∈ D.toNFA.reverse.evalFrom {f} w.reverse.reverse := by
        simpa [List.reverse_reverse] using hmem
      have h1 : f ∈ D.toNFA.evalFrom {q} w.reverse :=
        (mem_evalFrom_reverse_iff D.toNFA q f w.reverse).mp hmem'
      rw [DFA.toNFA_evalFrom_match, Set.mem_singleton_iff] at h1
      rw [DFA.mem_acceptsFrom, ← h1]
      exact hf
    · intro hw
      rw [DFA.mem_acceptsFrom] at hw
      refine ⟨D.evalFrom q w.reverse, hw, ?_⟩
      have h1 : D.evalFrom q w.reverse ∈ D.toNFA.evalFrom {q} w.reverse := by
        rw [DFA.toNFA_evalFrom_match, Set.mem_singleton_iff]
      simpa [List.reverse_reverse] using
        (mem_evalFrom_reverse_iff D.toNFA q (D.evalFrom q w.reverse) w.reverse).mpr h1
  have hmem_set : ∀ (R : RightQuotient L) (v : List α), rightQuotient L v = R.val →
      { q : σ | leftAtomOf L R ≤ D.acceptsFrom q } = D.toNFA.reverse.eval v.reverse := by
    intro R v hv
    ext q
    rw [Set.mem_ofPred_eq, heval_rev, List.reverse_reverse]
    constructor
    · intro hle
      exact language_le_iff.mp hle v (mem_leftAtomOf.mpr hv)
    · intro hvq
      rw [language_le_iff]
      intro w hw
      rw [mem_leftAtomOf] at hw
      rcases hsurj q with ⟨u, rfl⟩
      rw [← Language.leftQuotient_accepts_apply, hacc, Language.mem_leftQuotient] at hvq ⊢
      have huR : u ∈ R.val := by
        rw [← hv, mem_rightQuotient]
        exact hvq
      rwa [← hw, mem_rightQuotient] at huR
  let toFun : LeftAtom L → Set.range D.toNFA.reverse.eval := fun A ↦
    let R := (rightQuotientEquivLeftAtom L).symm A
    ⟨{ q : σ | A.val ≤ D.acceptsFrom q }, by
      rcases R.prop with ⟨v, hv⟩
      refine ⟨v.reverse, ?_⟩
      have hAR : A.val = leftAtomOf L R := by
        change A.val = (rightQuotientEquivLeftAtom L R).val
        rw [Equiv.apply_symm_apply]
      rw [hAR]
      exact (hmem_set R v hv).symm⟩
  have htoFun_R : ∀ (R : RightQuotient L),
      (toFun (rightQuotientEquivLeftAtom L R)).val = { q : σ | leftAtomOf L R ≤ D.acceptsFrom q } :=
    fun _ ↦ rfl
  have hbij : Function.Bijective toFun := by
    constructor
    · intro A₁ A₂ h
      rcases (rightQuotientEquivLeftAtom L).surjective A₁ with ⟨R₁, rfl⟩
      rcases (rightQuotientEquivLeftAtom L).surjective A₂ with ⟨R₂, rfl⟩
      have hset : { q : σ | leftAtomOf L R₁ ≤ D.acceptsFrom q } =
          { q : σ | leftAtomOf L R₂ ≤ D.acceptsFrom q } := congrArg Subtype.val h
      congr 1
      rcases R₁.prop with ⟨v₁, hv₁⟩
      rcases R₂.prop with ⟨v₂, hv₂⟩
      ext1
      rw [← hv₁, ← hv₂]
      ext u
      rw [mem_rightQuotient, mem_rightQuotient]
      have hq := Set.ext_iff.mp hset (D.eval u)
      simp only [Set.mem_ofPred_eq, ← Language.leftQuotient_accepts_apply, hacc] at hq
      have h1 : leftAtomOf L R₁ ≤ L.leftQuotient u ↔ u ++ v₁ ∈ L := by
        constructor
        · intro hle
          exact language_le_iff.mp hle v₁ (mem_leftAtomOf.mpr hv₁)
        · intro huv₁
          rw [language_le_iff]
          intro w hw
          rw [mem_leftAtomOf] at hw
          rw [Language.mem_leftQuotient]
          have huR : u ∈ R₁.val := by rwa [← hv₁, mem_rightQuotient]
          rwa [← hw, mem_rightQuotient] at huR
      have h2 : leftAtomOf L R₂ ≤ L.leftQuotient u ↔ u ++ v₂ ∈ L := by
        constructor
        · intro hle
          exact language_le_iff.mp hle v₂ (mem_leftAtomOf.mpr hv₂)
        · intro huv₂
          rw [language_le_iff]
          intro w hw
          rw [mem_leftAtomOf] at hw
          rw [Language.mem_leftQuotient]
          have huR : u ∈ R₂.val := by rwa [← hv₂, mem_rightQuotient]
          rwa [← hw, mem_rightQuotient] at huR
      exact h1.symm.trans (hq.trans h2)
    · rintro ⟨S, w, hw⟩
      let R : RightQuotient L := ⟨rightQuotient L w.reverse, w.reverse, rfl⟩
      refine ⟨rightQuotientEquivLeftAtom L R, ?_⟩
      ext1
      rw [htoFun_R, hmem_set R w.reverse rfl, List.reverse_reverse, hw]
  refine ⟨Equiv.ofBijective toFun hbij, ?_, ?_, ?_⟩
  · intro A
    rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
    change toFun (rightQuotientEquivLeftAtom L R) ∈ (nfaDeterminize D.toNFA.reverse).accept ↔
      rightQuotientEquivLeftAtom L R ∈ (atomaton L).start
    rw [mem_nfaDeterminize_accept, htoFun_R, mem_atomaton_start_iff, isInitialLeftAtom_iff,
      rightQuotientEquivLeftAtom_val]
    have hDacc : D.toNFA.reverse.accept = {D.start} := rfl
    rw [hDacc]
    constructor
    · rintro ⟨q, hq1, hq2⟩
      rw [Set.mem_singleton_iff] at hq2
      subst hq2
      rw [Set.mem_ofPred_eq] at hq1
      exact hq1.trans (le_of_eq hacc)
    · intro hle
      refine ⟨D.start, ?_, Set.mem_singleton _⟩
      rw [Set.mem_ofPred_eq]
      exact hle.trans (le_of_eq hacc.symm)
  · intro A
    rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨R, rfl⟩
    change toFun (rightQuotientEquivLeftAtom L R) = (nfaDeterminize D.toNFA.reverse).start ↔
      rightQuotientEquivLeftAtom L R ∈ (atomaton L).accept
    rw [Subtype.ext_iff, htoFun_R, nfaDeterminize_start_val, mem_atomaton_accept_iff,
      isFinalLeftAtom_iff, rightQuotientEquivLeftAtom_val, mem_leftAtomOf, rightQuotient_nil]
    change { q : σ | leftAtomOf L R ≤ D.acceptsFrom q } = D.accept ↔ L = R.val
    constructor
    · intro h
      ext u
      have hq := Set.ext_iff.mp h (D.eval u)
      simp only [Set.mem_ofPred_eq] at hq
      have hacc_u : D.eval u ∈ D.accept ↔ u ∈ L := by
        rw [← hacc, DFA.mem_accepts]
      rw [hacc_u] at hq
      rcases R.prop with ⟨v, hv⟩
      have hle_iff : leftAtomOf L R ≤ D.acceptsFrom (D.eval u) ↔ u ∈ R.val := by
        rw [← Language.leftQuotient_accepts_apply, hacc]
        constructor
        · intro hle
          rw [← hv, mem_rightQuotient]
          exact language_le_iff.mp hle v (mem_leftAtomOf.mpr hv)
        · intro huR
          rw [language_le_iff]
          intro w hw
          rw [mem_leftAtomOf] at hw
          rw [Language.mem_leftQuotient]
          rwa [← hw, mem_rightQuotient] at huR
      exact hq.symm.trans hle_iff
    · intro hRL
      ext q
      rw [Set.mem_ofPred_eq]
      have hnil : [] ∈ leftAtomOf L R := by
        rw [mem_leftAtomOf, rightQuotient_nil]
        exact hRL
      constructor
      · intro hle
        have := language_le_iff.mp hle [] hnil
        rwa [DFA.mem_acceptsFrom, DFA.evalFrom_nil] at this
      · intro hq
        rw [language_le_iff]
        intro w hw
        rw [mem_leftAtomOf, ← hRL] at hw
        rcases hsurj q with ⟨u, rfl⟩
        rw [← Language.leftQuotient_accepts_apply, hacc, Language.mem_leftQuotient]
        have huL : u ∈ L := by rwa [← hacc, DFA.mem_accepts]
        rwa [← hw, mem_rightQuotient] at huL
  · intro A₁ A₂ a
    rcases (rightQuotientEquivLeftAtom L).surjective A₁ with ⟨R₁, rfl⟩
    rcases (rightQuotientEquivLeftAtom L).surjective A₂ with ⟨R₂, rfl⟩
    have hstep_iff :
        Equiv.ofBijective toFun hbij (rightQuotientEquivLeftAtom L R₂) ∈
          (nfaDeterminize D.toNFA.reverse).toNFA.reverse.step
            (Equiv.ofBijective toFun hbij (rightQuotientEquivLeftAtom L R₁)) a ↔
        (nfaDeterminize D.toNFA.reverse).step (toFun (rightQuotientEquivLeftAtom L R₂)) a =
          toFun (rightQuotientEquivLeftAtom L R₁) :=
      eq_comm
    rw [hstep_iff, atomaton_step_iff, Subtype.ext_iff, nfaDeterminize_step_val, htoFun_R, htoFun_R]
    rcases R₂.prop with ⟨v₂, hv₂⟩
    rcases R₁.prop with ⟨v₁, hv₁⟩
    rw [hmem_set R₂ v₂ hv₂, hmem_set R₁ v₁ hv₁, ← NFA.eval_append_singleton]
    let R₂a : RightQuotient L := ⟨rightQuotient R₂.val [a], a :: v₂, by
      rw [← List.singleton_append, rightQuotient_append, hv₂]⟩
    have heval_eq : D.toNFA.reverse.eval (v₂.reverse ++ [a]) =
        { q : σ | leftAtomOf L R₂a ≤ D.acceptsFrom q } := by
      have hset := hmem_set R₂a (a :: v₂) (by
        change rightQuotient L ([a] ++ v₂) = rightQuotient R₂.val [a]
        rw [rightQuotient_append, hv₂])
      simpa [List.reverse_cons] using hset.symm
    rw [heval_eq, ← hmem_set R₁ v₁ hv₁]
    constructor
    · intro h
      have hto : toFun (rightQuotientEquivLeftAtom L R₂a) =
          toFun (rightQuotientEquivLeftAtom L R₁) := Subtype.ext h
      have hinj := hbij.1 hto
      exact congrArg Subtype.val ((rightQuotientEquivLeftAtom L).injective hinj)
    · intro h
      have hR : R₂a = R₁ := Subtype.ext h
      rw [hR]

/-- **Proposition 3** (`prop:atoms-rquot`, `main.tex:581-595`):
For any regular language `L` and minimal DFA `D` accepting `L`:
(i) left quotients of `L` are precisely the right languages of `D`;
(ii) left atoms of `L` are precisely the right languages of `atomaton L`;
(iii) right quotients of `L` are precisely the left languages of `atomaton L`;
(iv) right atoms of `L` are precisely the left languages of `D`. -/
theorem atoms_and_quotients_automata {L : Language α} {D : DFA α σ}
    (hmin : dfaIsMinimal D) (hacc : D.accepts = L) :
    Set.range (dfaRightLanguage D) = Set.range L.leftQuotient ∧
    Set.range (nfaRightLanguage (atomaton L)) = leftAtoms L ∧
    Set.range (nfaLeftLanguage (atomaton L)) = Set.range (rightQuotient L) ∧
    Set.range (dfaLeftLanguage D) = rightAtoms L := by
  have hsurj : Function.Surjective D.eval := (dfaIsMinimal_iff.mp hmin).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext K
    constructor
    · rintro ⟨q, rfl⟩
      rcases hsurj q with ⟨w, rfl⟩
      exact ⟨w, by
        rw [dfaRightLanguage_eq_acceptsFrom, ← hacc, Language.leftQuotient_accepts_apply]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨D.eval w, by
        rw [dfaRightLanguage_eq_acceptsFrom, ← hacc, Language.leftQuotient_accepts_apply]⟩
  · ext A
    constructor
    · rintro ⟨s, rfl⟩
      rw [atomaton_rightLanguage]
      exact s.prop
    · intro hA
      exact ⟨⟨A, hA⟩, atomaton_rightLanguage L ⟨A, hA⟩⟩
  · ext R
    constructor
    · rintro ⟨A, rfl⟩
      rcases (rightQuotientEquivLeftAtom L).surjective A with ⟨Rq, rfl⟩
      rw [atomaton_leftLanguage]
      exact Rq.prop
    · intro hR
      exact ⟨rightQuotientEquivLeftAtom L ⟨R, hR⟩, atomaton_leftLanguage L ⟨R, hR⟩⟩
  · ext B
    constructor
    · rintro ⟨q, rfl⟩
      rw [minimalDFA_leftLanguage_eq_rightAtomOf hmin hacc q]
      exact rightAtomOf_mem_rightAtoms L _
    · intro hB
      rcases exists_leftQuotient_of_mem_rightAtoms hB with ⟨K, rfl⟩
      refine ⟨(dfaIsMinimalEquivToDFA hmin hacc).symm K, ?_⟩
      rw [minimalDFA_leftLanguage_eq_rightAtomOf hmin hacc, Equiv.apply_symm_apply]

/-! ### Section 4: Relationships Between Quotients and Atoms -/

/-- Inclusion of a left atom in a left quotient is equivalent to non-disjointness. -/
theorem leftAtomOf_le_leftQuotient_iff_exists {L : Language α}
    (R : RightQuotient L) (K : LeftQuotient L) :
    leftAtomOf L R ≤ K.val ↔ ∃ w ∈ leftAtomOf L R, w ∈ K.val := by
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨w, hw⟩
    exact ⟨w, hw, language_le_iff.mp hle w hw⟩
  · rintro ⟨w, hw, hwK⟩
    rw [language_le_iff]
    intro x hx
    rw [mem_leftAtomOf] at hw hx
    rcases K.prop with ⟨u, hu⟩
    rw [← hu, Language.mem_leftQuotient] at hwK ⊢
    have huR : u ∈ R.val := by rwa [← hw, mem_rightQuotient]
    rwa [← hx, mem_rightQuotient] at huR

/-- Inclusion of a right atom in a right quotient is equivalent to non-disjointness. -/
theorem rightAtomOf_le_rightQuotient_iff_exists {L : Language α}
    (K : LeftQuotient L) (R : RightQuotient L) :
    rightAtomOf L K ≤ R.val ↔ ∃ u ∈ rightAtomOf L K, u ∈ R.val := by
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    exact ⟨u, hu, language_le_iff.mp hle u hu⟩
  · rintro ⟨u, hu, huR⟩
    rw [language_le_iff]
    intro x hx
    rw [mem_rightAtomOf] at hu hx
    rcases R.prop with ⟨v, hv⟩
    rw [← hv, mem_rightQuotient] at huR ⊢
    have hvK : v ∈ K.val := by rwa [← hu, Language.mem_leftQuotient]
    rwa [← hx, Language.mem_leftQuotient] at hvK

/-- **Proposition 6 (equivalence)** (`prop:r-quot`, `main.tex:720`):
`A_i ⊆ L_j` if and only if `B_j ⊆ R_i`. -/
theorem leftAtomOf_le_leftQuotient_iff {L : Language α}
    (R : RightQuotient L) (K : LeftQuotient L) :
    leftAtomOf L R ≤ K.val ↔ rightAtomOf L K ≤ R.val := by
  rcases R.prop with ⟨v, hv⟩
  rcases K.prop with ⟨u, hu⟩
  rw [leftAtomOf_le_leftQuotient_iff_exists, rightAtomOf_le_rightQuotient_iff_exists]
  constructor
  · rintro ⟨w, hw, hwK⟩
    refine ⟨u, mem_rightAtomOf.mpr hu, ?_⟩
    rw [mem_leftAtomOf] at hw
    rw [← hu, Language.mem_leftQuotient] at hwK
    rwa [← hw, mem_rightQuotient]
  · rintro ⟨x, hx, hxR⟩
    refine ⟨v, mem_leftAtomOf.mpr hv, ?_⟩
    rw [mem_rightAtomOf] at hx
    rw [← hv, mem_rightQuotient] at hxR
    rwa [← hx, Language.mem_leftQuotient]

/-- **Proposition 6 (first identity)** (`prop:r-quot`, `main.tex:718`):
`R_i = ⋃_{k : A_i ⊆ L_k} B_k`. -/
theorem rightQuotient_eq_biSup_rightAtom (L : Language α) (R : RightQuotient L) :
    R.val = ⨆ (K : LeftQuotient L) (_ : leftAtomOf L R ≤ K.val), rightAtomOf L K := by
  ext u
  rw [mem_iSup_prop_language]
  constructor
  · intro hu
    let K : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
    refine ⟨K, ?_, mem_rightAtomOf.mpr rfl⟩
    rw [leftAtomOf_le_leftQuotient_iff]
    exact (rightAtomOf_le_rightQuotient_iff_exists K R).mpr ⟨u, mem_rightAtomOf.mpr rfl, hu⟩
  · rintro ⟨K, hle, hu⟩
    rw [leftAtomOf_le_leftQuotient_iff] at hle
    exact language_le_iff.mp hle u hu

/-- **Proposition 6 (second identity)** (`prop:r-quot`, `main.tex:719`):
`L_j = ⋃_{ℓ : B_j ⊆ R_ℓ} A_ℓ`. -/
theorem leftQuotient_eq_biSup_leftAtom (L : Language α) (K : LeftQuotient L) :
    K.val = ⨆ (R : RightQuotient L) (_ : rightAtomOf L K ≤ R.val), leftAtomOf L R := by
  ext v
  rw [mem_iSup_prop_language]
  constructor
  · intro hv
    let R : RightQuotient L := ⟨rightQuotient L v, v, rfl⟩
    refine ⟨R, ?_, mem_leftAtomOf.mpr rfl⟩
    rw [← leftAtomOf_le_leftQuotient_iff]
    exact (leftAtomOf_le_leftQuotient_iff_exists R K).mpr ⟨v, mem_leftAtomOf.mpr rfl, hv⟩
  · rintro ⟨R, hle, hv⟩
    rw [← leftAtomOf_le_leftQuotient_iff] at hle
    exact language_le_iff.mp hle v hv

/-! ### Unions of Atoms and Lemma 7 (`prop:U-V`) -/

/-- A union of left atoms contains a left atom iff it intersects it. -/
theorem IsUnionOfLeftAtoms.le_iff_exists {L : Language α} {X : Language α}
    (hX : IsUnionOfLeftAtoms L X) (R : RightQuotient L) :
    leftAtomOf L R ≤ X ↔ ∃ w ∈ leftAtomOf L R, w ∈ X := by
  rcases isUnionOfLeftAtoms_iff.mp hX with ⟨S, rfl⟩
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨w, hw⟩
    exact ⟨w, hw, language_le_iff.mp hle w hw⟩
  · rintro ⟨w, hw, hwS⟩
    rw [mem_biSup_language] at hwS
    rcases hwS with ⟨R', hR'S, hwR'⟩
    have h1 : rightQuotient L w = R.val := mem_leftAtomOf.mp hw
    have h2 : rightQuotient L w = R'.val := mem_leftAtomOf.mp hwR'
    have hRR' : R = R' := Subtype.ext (h1.symm.trans h2)
    subst hRR'
    exact le_iSup₂ (f := fun R (_ : R ∈ S) ↦ leftAtomOf L R) R hR'S

/-- A union of left atoms is equal to the union of all left atoms contained in it. -/
theorem IsUnionOfLeftAtoms.eq_biSup_le {L : Language α} {X : Language α}
    (hX : IsUnionOfLeftAtoms L X) :
    X = ⨆ (R : RightQuotient L) (_ : leftAtomOf L R ≤ X), leftAtomOf L R := by
  apply le_antisymm
  · rw [language_le_iff]
    intro w hw
    rw [mem_iSup_prop_language]
    let R : RightQuotient L := ⟨rightQuotient L w, w, rfl⟩
    exact ⟨R, (hX.le_iff_exists R).mpr ⟨w, mem_leftAtomOf.mpr rfl, hw⟩, mem_leftAtomOf.mpr rfl⟩
  · exact iSup₂_le fun _ hle ↦ hle

/-- A union of right atoms contains a right atom iff it intersects it. -/
theorem IsUnionOfRightAtoms.le_iff_exists {L : Language α} {Y : Language α}
    (hY : IsUnionOfRightAtoms L Y) (K : LeftQuotient L) :
    rightAtomOf L K ≤ Y ↔ ∃ u ∈ rightAtomOf L K, u ∈ Y := by
  rcases isUnionOfRightAtoms_iff.mp hY with ⟨T, rfl⟩
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    exact ⟨u, hu, language_le_iff.mp hle u hu⟩
  · rintro ⟨u, hu, huT⟩
    rw [mem_biSup_language] at huT
    rcases huT with ⟨K', hK'T, huK'⟩
    have h1 : L.leftQuotient u = K.val := mem_rightAtomOf.mp hu
    have h2 : L.leftQuotient u = K'.val := mem_rightAtomOf.mp huK'
    have hKK' : K = K' := Subtype.ext (h1.symm.trans h2)
    subst hKK'
    exact le_iSup₂ (f := fun K (_ : K ∈ T) ↦ rightAtomOf L K) K hK'T

/-- A union of right atoms is equal to the union of all right atoms contained in it. -/
theorem IsUnionOfRightAtoms.eq_biSup_le {L : Language α} {Y : Language α}
    (hY : IsUnionOfRightAtoms L Y) :
    Y = ⨆ (K : LeftQuotient L) (_ : rightAtomOf L K ≤ Y), rightAtomOf L K := by
  apply le_antisymm
  · rw [language_le_iff]
    intro u hu
    rw [mem_iSup_prop_language]
    let K : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
    exact ⟨K, (hY.le_iff_exists K).mpr ⟨u, mem_rightAtomOf.mpr rfl, hu⟩, mem_rightAtomOf.mpr rfl⟩
  · exact iSup₂_le fun _ hle ↦ hle

/-- Every left quotient is a union of left atoms. -/
theorem isUnionOfLeftAtoms_leftQuotient (L : Language α) (K : LeftQuotient L) :
    IsUnionOfLeftAtoms L K.val :=
  isUnionOfLeftAtoms_iff.mpr ⟨{ R | rightAtomOf L K ≤ R.val }, leftQuotient_eq_biSup_leftAtom L K⟩

/-- Every right quotient is a union of right atoms. -/
theorem isUnionOfRightAtoms_rightQuotient (L : Language α) (R : RightQuotient L) :
    IsUnionOfRightAtoms L R.val :=
  isUnionOfRightAtoms_iff.mpr
    ⟨{ K | leftAtomOf L R ≤ K.val }, rightQuotient_eq_biSup_rightAtom L R⟩

/-- Every element of `LeftUnionLattice L` is a union of left atoms. -/
theorem LeftUnionLattice.isUnionOfLeftAtoms {L : Language α} (X : LeftUnionLattice L) :
    IsUnionOfLeftAtoms L X.carrier := by
  rcases X.exists_biSup with ⟨S, hS⟩
  rw [isUnionOfLeftAtoms_iff]
  refine ⟨{ R : RightQuotient L | ∃ K ∈ S, leftAtomOf L R ≤ K.val }, ?_⟩
  ext w
  rw [hS, mem_biSup_language, mem_biSup_language]
  constructor
  · rintro ⟨K, hKS, hwK⟩
    let R : RightQuotient L := ⟨rightQuotient L w, w, rfl⟩
    exact ⟨R, ⟨K, hKS, (leftAtomOf_le_leftQuotient_iff_exists R K).mpr
      ⟨w, mem_leftAtomOf.mpr rfl, hwK⟩⟩, mem_leftAtomOf.mpr rfl⟩
  · rintro ⟨R, ⟨K, hKS, hle⟩, hwR⟩
    exact ⟨K, hKS, language_le_iff.mp hle w hwR⟩

/-- Every element of `RightUnionLattice L` is a union of right atoms. -/
theorem RightUnionLattice.isUnionOfRightAtoms {L : Language α} (Y : RightUnionLattice L) :
    IsUnionOfRightAtoms L Y.carrier := by
  rcases Y.exists_biSup with ⟨S, hS⟩
  rw [isUnionOfRightAtoms_iff]
  refine ⟨{ K : LeftQuotient L | ∃ R ∈ S, rightAtomOf L K ≤ R.val }, ?_⟩
  ext u
  rw [hS, mem_biSup_language, mem_biSup_language]
  constructor
  · rintro ⟨R, hRS, huR⟩
    let K : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
    exact ⟨K, ⟨R, hRS, (rightAtomOf_le_rightQuotient_iff_exists K R).mpr
      ⟨u, mem_rightAtomOf.mpr rfl, huR⟩⟩, mem_rightAtomOf.mpr rfl⟩
  · rintro ⟨K, ⟨R, hRS, hle⟩, huK⟩
    exact ⟨R, hRS, language_le_iff.mp hle u huK⟩

/-- Every element of `LeftInterLattice L` is a union of left atoms. -/
theorem LeftInterLattice.isUnionOfLeftAtoms {L : Language α} (X : LeftInterLattice L) :
    IsUnionOfLeftAtoms L X.carrier := by
  rcases X.exists_biInf with ⟨S, hS⟩
  rw [isUnionOfLeftAtoms_iff]
  refine ⟨{ R : RightQuotient L | ∀ K ∈ S, leftAtomOf L R ≤ K.val }, ?_⟩
  ext w
  rw [hS, mem_biInf_language, mem_biSup_language]
  constructor
  · intro hw
    let R : RightQuotient L := ⟨rightQuotient L w, w, rfl⟩
    refine ⟨R, fun K hKS ↦ ?_, mem_leftAtomOf.mpr rfl⟩
    exact (leftAtomOf_le_leftQuotient_iff_exists R K).mpr ⟨w, mem_leftAtomOf.mpr rfl, hw K hKS⟩
  · rintro ⟨R, hR, hwR⟩ K hKS
    exact language_le_iff.mp (hR K hKS) w hwR

/-- Every element of `RightInterLattice L` is a union of right atoms. -/
theorem RightInterLattice.isUnionOfRightAtoms {L : Language α} (Y : RightInterLattice L) :
    IsUnionOfRightAtoms L Y.carrier := by
  rcases Y.exists_biInf with ⟨S, hS⟩
  rw [isUnionOfRightAtoms_iff]
  refine ⟨{ K : LeftQuotient L | ∀ R ∈ S, rightAtomOf L K ≤ R.val }, ?_⟩
  ext u
  rw [hS, mem_biInf_language, mem_biSup_language]
  constructor
  · intro hu
    let K : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
    refine ⟨K, fun R hRS ↦ ?_, mem_rightAtomOf.mpr rfl⟩
    exact (rightAtomOf_le_rightQuotient_iff_exists K R).mpr ⟨u, mem_rightAtomOf.mpr rfl, hu R hRS⟩
  · rintro ⟨K, hK, huK⟩ R hRS
    exact language_le_iff.mp (hK R hRS) u huK

/-- **Lemma 7 (1)** (`prop:U-V`, `main.tex:738`; holds for every language `X`, generalizing unions
of left atoms): `⋃_{i : A_i ⊈ X} R_i = ⋃_{j : L_j ⊈ X} B_j`. -/
theorem biSup_rightQuotient_of_not_le (L : Language α) (X : Language α) :
    (⨆ (R : RightQuotient L) (_ : ¬ leftAtomOf L R ≤ X), R.val) =
      ⨆ (K : LeftQuotient L) (_ : ¬ K.val ≤ X), rightAtomOf L K := by
  ext u
  rw [mem_iSup_prop_language, mem_iSup_prop_language]
  let Ku : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
  constructor
  · rintro ⟨R, hRnX, huR⟩
    refine ⟨Ku, ?_, mem_rightAtomOf.mpr rfl⟩
    intro hKuX
    have hBK : rightAtomOf L Ku ≤ R.val :=
      (rightAtomOf_le_rightQuotient_iff_exists Ku R).mpr ⟨u, mem_rightAtomOf.mpr rfl, huR⟩
    have hAK : leftAtomOf L R ≤ Ku.val := (leftAtomOf_le_leftQuotient_iff R Ku).mpr hBK
    exact hRnX (hAK.trans hKuX)
  · rintro ⟨K, hKnX, huK⟩
    have hnot : ∃ w ∈ K.val, w ∉ X := by
      by_contra h
      push Not at h
      exact hKnX (language_le_iff.mpr h)
    rcases hnot with ⟨w, hwK, hwX⟩
    let Rw : RightQuotient L := ⟨rightQuotient L w, w, rfl⟩
    have hRwK : leftAtomOf L Rw ≤ K.val :=
      (leftAtomOf_le_leftQuotient_iff_exists Rw K).mpr ⟨w, mem_leftAtomOf.mpr rfl, hwK⟩
    have hBK : rightAtomOf L K ≤ Rw.val := (leftAtomOf_le_leftQuotient_iff Rw K).mp hRwK
    refine ⟨Rw, fun hle ↦ hwX (language_le_iff.mp hle w (mem_leftAtomOf.mpr rfl)),
      language_le_iff.mp hBK u huK⟩

/-- **Lemma 7 (2)** (`prop:U-V`, `main.tex:739`):
for any union `X` of left atoms of `L`,
`⋂_{j : A_j ⊆ X} R_j = ⋃_{i : X ⊆ L_i} B_i`. -/
theorem biInf_rightQuotient_of_le {L : Language α} {X : Language α}
    (hX : IsUnionOfLeftAtoms L X) :
    (⨅ (R : RightQuotient L) (_ : leftAtomOf L R ≤ X), R.val) =
      ⨆ (K : LeftQuotient L) (_ : X ≤ K.val), rightAtomOf L K := by
  ext u
  rw [mem_iInf_prop_language, mem_iSup_prop_language]
  let Ku : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
  constructor
  · intro hu
    refine ⟨Ku, ?_, mem_rightAtomOf.mpr rfl⟩
    rw [hX.eq_biSup_le]
    refine iSup₂_le fun R hRX ↦ ?_
    rw [leftAtomOf_le_leftQuotient_iff]
    exact (rightAtomOf_le_rightQuotient_iff_exists Ku R).mpr ⟨u, mem_rightAtomOf.mpr rfl, hu R hRX⟩
  · rintro ⟨K, hXK, huK⟩ R hRX
    have hBK : rightAtomOf L K ≤ R.val :=
      (leftAtomOf_le_leftQuotient_iff R K).mp (hRX.trans hXK)
    exact language_le_iff.mp hBK u huK

/-- **Lemma 7 (3)** (`prop:U-V`, `main.tex:741`; holds for every language `Y`, generalizing unions
of right atoms): `⋃_{i : B_i ⊈ Y} L_i = ⋃_{j : R_j ⊈ Y} A_j`. -/
theorem biSup_leftQuotient_of_not_le (L : Language α) (Y : Language α) :
    (⨆ (K : LeftQuotient L) (_ : ¬ rightAtomOf L K ≤ Y), K.val) =
      ⨆ (R : RightQuotient L) (_ : ¬ R.val ≤ Y), leftAtomOf L R := by
  ext v
  rw [mem_iSup_prop_language, mem_iSup_prop_language]
  let Rv : RightQuotient L := ⟨rightQuotient L v, v, rfl⟩
  constructor
  · rintro ⟨K, hKnY, hvK⟩
    refine ⟨Rv, ?_, mem_leftAtomOf.mpr rfl⟩
    intro hRvY
    have hAR : leftAtomOf L Rv ≤ K.val :=
      (leftAtomOf_le_leftQuotient_iff_exists Rv K).mpr ⟨v, mem_leftAtomOf.mpr rfl, hvK⟩
    have hBR : rightAtomOf L K ≤ Rv.val := (leftAtomOf_le_leftQuotient_iff Rv K).mp hAR
    exact hKnY (hBR.trans hRvY)
  · rintro ⟨R, hRnY, hvR⟩
    have hnot : ∃ u ∈ R.val, u ∉ Y := by
      by_contra h
      push Not at h
      exact hRnY (language_le_iff.mpr h)
    rcases hnot with ⟨u, huR, huY⟩
    let Ku : LeftQuotient L := ⟨L.leftQuotient u, u, rfl⟩
    have hKuR : rightAtomOf L Ku ≤ R.val :=
      (rightAtomOf_le_rightQuotient_iff_exists Ku R).mpr ⟨u, mem_rightAtomOf.mpr rfl, huR⟩
    have hAK : leftAtomOf L R ≤ Ku.val := (leftAtomOf_le_leftQuotient_iff R Ku).mpr hKuR
    refine ⟨Ku, fun hle ↦ huY (language_le_iff.mp hle u (mem_rightAtomOf.mpr rfl)),
      language_le_iff.mp hAK v hvR⟩

/-- **Lemma 7 (4)** (`prop:U-V`, `main.tex:742`):
for any union `Y` of right atoms of `L`,
`⋂_{j : B_j ⊆ Y} L_j = ⋃_{i : Y ⊆ R_i} A_i`. -/
theorem biInf_leftQuotient_of_le {L : Language α} {Y : Language α}
    (hY : IsUnionOfRightAtoms L Y) :
    (⨅ (K : LeftQuotient L) (_ : rightAtomOf L K ≤ Y), K.val) =
      ⨆ (R : RightQuotient L) (_ : Y ≤ R.val), leftAtomOf L R := by
  ext v
  rw [mem_iInf_prop_language, mem_iSup_prop_language]
  let Rv : RightQuotient L := ⟨rightQuotient L v, v, rfl⟩
  constructor
  · intro hv
    refine ⟨Rv, ?_, mem_leftAtomOf.mpr rfl⟩
    rw [hY.eq_biSup_le]
    refine iSup₂_le fun K hKY ↦ ?_
    rw [← leftAtomOf_le_leftQuotient_iff]
    exact (leftAtomOf_le_leftQuotient_iff_exists Rv K).mpr ⟨v, mem_leftAtomOf.mpr rfl, hv K hKY⟩
  · rintro ⟨R, hYR, hvR⟩ K hKY
    have hAK : leftAtomOf L R ≤ K.val :=
      (leftAtomOf_le_leftQuotient_iff R K).mpr (hKY.trans hYR)
    exact language_le_iff.mp hAK v hvR

end Papers.arxiv_2306_02491

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04087.IONormalize

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 2): Characterization of `𝓛_{PA, PA}^ω` by Leaf-Accepting SPBAs

This module proves direction `(1) ⇒ (2)` of **Theorem 5.1** (`thm:lpapa`, `main.tex:588-595`)
and combines it with `isLPAPA_of_hasLeafAccepting` to establish:
- `lpapa_characterization`: `𝓛_{PA, PA}^ω` is characterized by SPBAs with `HasLeafAccepting`;
- `lpapa_characterization_uniqueLeafEntry` (`main.tex:684`): the stronger property (a)
  (`HasUniqueLeafEntry`) characterizes the exact same class `𝓛_{PA, PA}^ω`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage
open scoped Pointwise

/-- Helper: every `U * V^ω` can be rewritten as `U' * V^ω` with `[] ∉ U'` and `U'`
Parikh-recognizable whenever `U, V` are Parikh-recognizable. -/
private theorem exists_nonempty_prefix_pa {α : Type*} [Inhabited α] {U V : Language α}
    (hU : IsParikhRecognizable U) (hV : IsParikhRecognizable V) :
    ∃ U' : Language α, IsParikhRecognizable U' ∧ [] ∉ U' ∧ U * V^ω = U' * V^ω := by
  by_cases hε : [] ∈ U
  · refine ⟨(U - 1) + (V - 1),
      isParikhRecognizable_union (isParikhRecognizable_sdiff_one hU)
        (isParikhRecognizable_sdiff_one hV),
      fun h ↦ by rcases h with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne rfl, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [ωLanguage.hmul_def, ωLanguage.hmul_def, ωLanguage.mem_def, ωLanguage.mem_def]
    constructor
    · rintro ⟨u, hu, z, hz, rfl⟩
      by_cases hu0 : u = []
      · subst hu0
        change z ∈ V^ω at hz
        rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
        rcases hz with ⟨vs, rfl, hvs⟩
        have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
        refine ⟨vs 0, Or.inr (hvs 0), (vs.tail).flatten,
          ⟨vs.tail, rfl, fun m ↦ hvs (m + 1)⟩, ?_⟩
        exact ωSequence.cons_flatten hpos
      · exact ⟨u, Or.inl ⟨hu, hu0⟩, z, hz, rfl⟩
    · rintro ⟨u, ⟨hu, _⟩ | ⟨hv, hvne⟩, z, hz, rfl⟩
      · exact ⟨u, hu, z, hz, rfl⟩
      · change z ∈ V^ω at hz
        rw [ωLanguage.omegaPow_def, ωLanguage.mem_def] at hz
        rcases hz with ⟨vs, rfl, hvs⟩
        have hpos : ∀ m, 0 < (vs m).length := fun m ↦ List.length_pos_of_ne_nil (hvs m).2
        let vs' : ωSequence (List α) := u ::ω vs
        have hpos' : ∀ m, 0 < (vs' m).length := by
          intro m; cases m with
          | zero => exact List.length_pos_of_ne_nil hvne
          | succ m => exact hpos m
        refine ⟨[], hε, vs'.flatten, ⟨vs', rfl, fun m ↦ ?_⟩, ?_⟩
        · cases m with
          | zero => exact ⟨hv, hvne⟩
          | succ m => exact hvs m
        · exact (ωSequence.cons_flatten hpos').symm
  · exact ⟨U, hU, hε, rfl⟩

/-- Empty-transitions SPBA witnessing `⊥` with `HasUniqueLeafEntry` and vacuous initial-edge
non-leaf condition. -/
private theorem empty_spba_uniqueLeafEntry (α : Type*) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.HasUniqueLeafEntry ∧
      (∀ t ∈ A.transitions, t.src = A.init →
        ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init)) ∧
      A.spbaLanguage = ⊥ := by
  let A : ParikhAutomaton Unit α 1 := {
    init := ()
    transitions := ∅
    finite_transitions := Set.finite_empty
    accept := ∅
    target := ∅
    semilinear_target := IsSemilinearSet.empty
  }
  refine ⟨Unit, inferInstance, 1, A,
    (ParikhAutomaton.hasUniqueLeafEntry_iff A).mpr
      ⟨(ParikhAutomaton.hasLeafAccepting_iff A).mpr ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩,
        fun _ _ _ _ h ↦ h.elim⟩,
    fun _ h _ ↦ h.elim, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_spbaLanguage_iff]
  simp only [ωLanguage.notMem_bot, iff_false, not_exists, not_and]
  intro r hr _
  exact hr.mem 0

/-- Single term `U * V^ω` with `U, V` Parikh-recognizable is recognized by an SPBA satisfying
`HasUniqueLeafEntry` whose initial state is NOT in a leaf SCC (unless `U * V^ω = ⊥`, handled
by the empty-transitions SPBA). -/
private theorem exists_spba_uniqueLeafEntry_term {α : Type*} [Inhabited α] {U V : Language α}
    (hU : IsParikhRecognizable U) (hV : IsParikhRecognizable V) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.HasUniqueLeafEntry ∧
      (∀ t ∈ A.transitions, t.src = A.init →
        ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init)) ∧
      A.spbaLanguage = U * V^ω := by
  classical
  by_cases hbot : U * V^ω = ⊥
  · rw [hbot]; exact empty_spba_uniqueLeafEntry α
  · rcases exists_nonempty_prefix_pa hU hV with ⟨U', hU', hε, hUV_eq⟩
    rw [hUV_eq]
    have hU'ne : ∃ u, u ∈ U' := by
      by_contra hnone
      push Not at hnone
      apply hbot
      rw [hUV_eq]
      apply ωLanguage.mem_ext
      intro w
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      simp only [ωLanguage.notMem_bot, iff_false]
      rintro ⟨u, hu, _, _, _⟩
      exact hnone u hu
    rw [isParikhRecognizable_iff] at hU' hV
    rcases hU' with ⟨Q₁, hQ₁, d₁, A₁, rfl⟩
    rcases hV with ⟨Q₂, hQ₂, d₂, A₂, rfl⟩
    rcases exists_ioNormalized A₂ with
      ⟨Q₂', hQ₂', AIO, hAIO_acc, hAIO_lang, _, hAIO_scc, hAIO_bit, hAIO_tgt⟩
    have hAIO_spba : AIO.spbaLanguage = (A₂.language)^ω :=
      spbaLanguage_of_ioNormalized AIO A₂.language hAIO_acc hAIO_lang hAIO_bit hAIO_tgt
    let d := d₁ + (d₂ + 1) + 1
    let vL (v : Fin d₁ → ℕ) (b : ℕ) : Fin d → ℕ :=
      Fin.append (Fin.append v (0 : Fin (d₂ + 1) → ℕ)) (fun _ : Fin 1 ↦ b)
    let vR (v : Fin (d₂ + 1) → ℕ) : Fin d → ℕ :=
      Fin.append (Fin.append (0 : Fin d₁ → ℕ) v) (fun _ : Fin 1 ↦ 0)
    let lift₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inl t.src, t.sym, vL t.vec 0, Sum.inl t.dst⟩
    let bridge (t : LabeledTransition Q₁ α d₁) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inl t.src, t.sym, vL t.vec 1, Sum.inr AIO.init⟩
    let lift₂ (t : LabeledTransition Q₂' α (d₂ + 1)) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inr t.src, t.sym, vR t.vec, Sum.inr t.dst⟩
    let Δ_raw : Set (LabeledTransition (Q₁ ⊕ Q₂') α d) :=
      (lift₁ '' A₁.transitions) ∪
      (bridge '' { t ∈ A₁.transitions | t.dst ∈ A₁.accept }) ∪
      (lift₂ '' AIO.transitions)
    have hΔ_raw_fin : Δ_raw.Finite :=
      ((A₁.finite_transitions.image lift₁).union
        ((A₁.finite_transitions.subset (Set.sep_subset _ _)).image bridge)).union
        (AIO.finite_transitions.image lift₂)
    let G_raw := transitionsDigraph Δ_raw
    -- Trim to states that can reach `Sum.inr AIO.init`
    let Qsub := { x : Q₁ ⊕ Q₂' // DigraphReaches G_raw x (Sum.inr AIO.init) }
    have hQsub_fin : Finite Qsub := inferInstance
    let nQ := Nat.card Qsub
    let eQ : Qsub ≃ Fin nQ := Finite.equivFin Qsub
    -- Show `Sum.inl A₁.init ∈ Qsub` (using `u ∈ A₁.language` with `u ≠ []`)
    have hinit_reach : DigraphReaches G_raw (Sum.inl A₁.init) (Sum.inr AIO.init) := by
      rcases hU'ne with ⟨u, hu⟩
      rw [ParikhAutomaton.mem_language_iff] at hu
      rcases hu with ⟨f, trs₁, hrun₁, hfacc, _⟩
      have hne : u ≠ [] := fun h0 ↦ hε (h0 ▸ (ParikhAutomaton.mem_language_iff A₁ _).mpr
        ⟨f, trs₁, hrun₁, hfacc, ‹_›⟩)
      have hgo : ∀ {p r : Q₁} {w : List α} {ts : List (LabeledTransition Q₁ α d₁)},
          FinRunFrom A₁.transitions p r w ts → r ∈ A₁.accept → w ≠ [] →
          DigraphReaches G_raw (Sum.inl p) (Sum.inr AIO.init) := by
        intro p r w ts h
        induction h with
        | nil _ => intro _ h0; exact (h0 rfl).elim
        | @cons p' q' _ a v w' ts' hmem hrest ih =>
          intro hr _
          cases hrest with
          | nil _ =>
            exact digraphReaches_single ((transitionsDigraph_adj Δ_raw _ _).mpr ⟨a, vL v 1,
              Or.inl (Or.inr ⟨⟨p', a, v, q'⟩, ⟨hmem, hr⟩, rfl⟩)⟩)
          | cons hmem₂ hrest₂ =>
            exact digraphReaches_trans
              (digraphReaches_single ((transitionsDigraph_adj Δ_raw _ _).mpr ⟨a, vL v 0,
                Or.inl (Or.inl ⟨⟨p', a, v, q'⟩, hmem, rfl⟩)⟩))
              (ih hr (List.cons_ne_nil _ _))
      exact hgo hrun₁ hfacc hne
    have hinr_lift_reach : ∀ {q₂ q₂' : Q₂'}, DigraphReaches AIO.underlyingDigraph q₂ q₂' →
        DigraphReaches G_raw (Sum.inr q₂) (Sum.inr q₂') := by
      intro q₂ q₂' hr
      rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hstep ih =>
        rcases (ParikhAutomaton.underlyingDigraph_adj AIO b c).mp hstep with ⟨a, v, hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((transitionsDigraph_adj Δ_raw _ _).mpr
            ⟨a, vR v, Or.inr ⟨_, hmem, rfl⟩⟩))
    have hinr_reach : ∀ q₂ : Q₂', DigraphReaches G_raw (Sum.inr q₂) (Sum.inr AIO.init) := fun q₂ ↦
      hinr_lift_reach
        ((digraphSameSCC_iff _ _ _).mp ((digraphIsSingleSCC_iff _).mp hAIO_scc q₂ AIO.init)).1
    let q₀_sub : Qsub := ⟨Sum.inl A₁.init, hinit_reach⟩
    let acc_sub : Qsub := ⟨Sum.inr AIO.init, digraphReaches_refl _ _⟩
    let Δ' : Set (LabeledTransition (Fin nQ) α d) :=
      { t | ⟨(eQ.symm t.src).1, t.sym, t.vec, (eQ.symm t.dst).1⟩ ∈ Δ_raw }
    have hΔ'_fin : Δ'.Finite := by
      let proj : LabeledTransition (Fin nQ) α d → LabeledTransition (Q₁ ⊕ Q₂') α d :=
        fun t ↦ ⟨(eQ.symm t.src).1, t.sym, t.vec, (eQ.symm t.dst).1⟩
      have hinj : Function.Injective proj := by
        intro t₁ t₂ h
        cases t₁; cases t₂
        simp only [proj, LabeledTransition.mk.injEq] at h
        rcases h with ⟨hs, rfl, rfl, hd⟩
        rw [eQ.symm.injective (Subtype.ext hs), eQ.symm.injective (Subtype.ext hd)]
      exact hΔ_raw_fin.preimage hinj.injOn
    let C₁ : Set (Fin d → ℕ) :=
      setVecConcat (setVecConcat A₁.target {0}) {fun _ : Fin 1 ↦ 1}
    let C₂ : Set (Fin d → ℕ) :=
      setVecConcat (setVecConcat {0} AIO.target) {fun _ : Fin 1 ↦ 0}
    have hC₁ : IsSemilinearSet C₁ :=
      isSemilinearSet_setVecConcat
        (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
        (IsSemilinearSet.singleton _)
    have hC₂ : IsSemilinearSet C₂ :=
      isSemilinearSet_setVecConcat
        (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) AIO.semilinear_target)
        (IsSemilinearSet.singleton _)
    let A : ParikhAutomaton (Fin nQ) α d := {
      init := eQ q₀_sub
      transitions := Δ'
      finite_transitions := hΔ'_fin
      accept := {eQ acc_sub}
      target := C₁ ∪ C₂
      semilinear_target := hC₁.union hC₂
    }
    -- Graph properties: no edge from inr to inl; every state reaches acc_sub; inr is single SCC
    have hno_back : ∀ x y : Q₁ ⊕ Q₂', DigraphReaches G_raw x y →
        (∃ q₂, x = Sum.inr q₂) → ∃ q₂', y = Sum.inr q₂' := by
      intro x y hxy
      rw [digraphReaches_iff] at hxy
      induction hxy with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro hx
        rcases ih hx with ⟨q₂, rfl⟩
        rcases (transitionsDigraph_adj Δ_raw _ _).mp hbc with
          ⟨a, v, (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩
        · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; exact ⟨t.dst, hteq.2.2.2.symm⟩
    have hlift_reach : ∀ {x y : Q₁ ⊕ Q₂'}, DigraphReaches G_raw x y →
        ∀ (hx : DigraphReaches G_raw x (Sum.inr AIO.init))
          (hy : DigraphReaches G_raw y (Sum.inr AIO.init)),
        DigraphReaches A.underlyingDigraph (eQ ⟨x, hx⟩) (eQ ⟨y, hy⟩) := by
      intro x y hxy
      rw [digraphReaches_iff] at hxy
      induction hxy with
      | refl => intro _ _; exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        intro hx hy
        have hb : DigraphReaches G_raw b (Sum.inr AIO.init) :=
          digraphReaches_trans (digraphReaches_single hbc) hy
        rcases (transitionsDigraph_adj Δ_raw _ _).mp hbc with ⟨a, v, hmem⟩
        exact digraphReaches_trans (ih hx hb)
          (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A _ _).mpr ⟨a, v, by
            change LabeledTransition.mk (eQ.symm (eQ ⟨b, hb⟩)).1 a v
              (eQ.symm (eQ ⟨c, hy⟩)).1 ∈ Δ_raw
            simpa using hmem⟩))
    have hproj_reach : ∀ {u v : Fin nQ}, DigraphReaches A.underlyingDigraph u v →
        DigraphReaches G_raw (eQ.symm u).1 (eQ.symm v).1 := by
      intro u v h
      rw [digraphReaches_iff] at h
      induction h with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        rcases (ParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with ⟨a, v', hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((transitionsDigraph_adj Δ_raw _ _).mpr ⟨a, v', hmem⟩))
    have hleaf_iff_inr : ∀ u : Fin nQ,
        DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph u) ↔
          ∃ q₂, (eQ.symm u).1 = Sum.inr q₂ := by
      intro u
      constructor
      · intro hleaf
        have hreach_acc : DigraphReaches A.underlyingDigraph u (eQ acc_sub) := by
          have := hlift_reach (eQ.symm u).2 (eQ.symm u).2 acc_sub.2
          simpa using this
        have hsame := (digraphSameSCC_iff _ _ _).mp
          (digraphIsLeafSCC_reaches_closed hleaf hreach_acc)
        have hback := hproj_reach hsame.2
        simp only [acc_sub, Equiv.symm_apply_apply] at hback
        exact hno_back (Sum.inr AIO.init) (eQ.symm u).1 hback ⟨AIO.init, rfl⟩
      · rintro ⟨q₂, hq₂⟩
        rw [digraphIsLeafSCC_mk_iff]
        intro v w huv hvw
        have huv' := (digraphSameSCC_iff _ _ _).mp huv
        have hv_inr : ∃ q₂', (eQ.symm v).1 = Sum.inr q₂' :=
          hno_back _ _ (hproj_reach huv'.1) ⟨q₂, hq₂⟩
        rcases hv_inr with ⟨q₂', hq₂'⟩
        have hw_inr : ∃ q₂'', (eQ.symm w).1 = Sum.inr q₂'' :=
          hno_back _ _ (hproj_reach (digraphReaches_single hvw)) ⟨q₂', hq₂'⟩
        rcases hw_inr with ⟨q₂'', hq₂''⟩
        have hwu_raw : DigraphReaches G_raw (eQ.symm w).1 (eQ.symm u).1 := by
          rw [hq₂'', hq₂]
          exact hinr_lift_reach
            ((digraphSameSCC_iff _ _ _).mp ((digraphIsSingleSCC_iff _).mp hAIO_scc q₂'' q₂)).1
        have hwu : DigraphReaches A.underlyingDigraph w u := by
          have := hlift_reach hwu_raw (eQ.symm w).2 (eQ.symm u).2
          simpa using this
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨digraphReaches_trans huv'.1 (digraphReaches_single hvw), hwu⟩
    have huniqLeaf : A.HasUniqueLeafEntry := by
      rw [ParikhAutomaton.hasUniqueLeafEntry_iff, ParikhAutomaton.hasLeafAccepting_iff]
      refine ⟨⟨fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ _ ↦ ?_⟩, fun p a v q hmem hqleaf hne ↦ ?_⟩
      · have hf' : f = eQ acc_sub := hf
        subst hf'
        exact (hleaf_iff_inr _).mpr ⟨AIO.init, by simp [acc_sub]⟩
      · have h1 : f₁ = eQ acc_sub := hf₁
        have h2 : f₂ = eQ acc_sub := hf₂
        exact h1.trans h2.symm
      · rcases (hleaf_iff_inr q).mp hqleaf with ⟨q₂, hq₂⟩
        have hp_inl : ∃ q₁, (eQ.symm p).1 = Sum.inl q₁ := by
          cases hp : (eQ.symm p).1 with
          | inl q₁ => exact ⟨q₁, rfl⟩
          | inr q₂' =>
            exfalso
            apply hne
            rw [digraphToSCC_eq_iff]
            have hpl : DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph p) :=
              (hleaf_iff_inr p).mpr ⟨q₂', hp⟩
            exact digraphIsLeafSCC_reaches_closed hpl
              (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A p q).mpr
                ⟨a, v, hmem⟩))
        rcases hp_inl with ⟨q₁, hq₁⟩
        change LabeledTransition.mk (eQ.symm p).1 a v (eQ.symm q).1 ∈ Δ_raw at hmem
        rw [hq₁, hq₂] at hmem
        rcases hmem with (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
        · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
        · simp only [bridge, LabeledTransition.mk.injEq] at hteq
          have hdst : Sum.inr AIO.init = Sum.inr q₂ := hteq.2.2.2
          have hsub : eQ.symm q = acc_sub := Subtype.ext (hq₂.trans hdst.symm)
          change q = eQ acc_sub
          calc q = eQ (eQ.symm q) := (eQ.apply_symm_apply q).symm
            _ = eQ acc_sub := by rw [hsub]
        · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
    have hinit_not_leaf :
        ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init) := by
      intro hl
      rcases (hleaf_iff_inr A.init).mp hl with ⟨q₂, hq₂⟩
      simp [A, q₀_sub] at hq₂
    -- Now prove A.spbaLanguage = A₁.language * (A₂.language)^ω = A₁.language * AIO.spbaLanguage
    have hpi_vR : ∀ {r : ωSequence (LabeledTransition (Fin nQ) α d)}
        {r₂ : ωSequence (LabeledTransition Q₂' α (d₂ + 1))} {a b len : ℕ},
        (∀ s < len, (r (a + s)).vec = vR (r₂ (b + s)).vec) →
        parikhImage (r.extract a (a + len)) = vR (parikhImage (r₂.extract b (b + len))) := by
      intro r r₂ a b len hvec
      induction len with
      | zero =>
        simp only [Nat.add_zero, extract_eq_nil, parikhImage_nil]
        ext c
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
        · refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j <;>
            simp [vR, Fin.append_left, Fin.append_right]
        · fin_cases j; simp [vR, Fin.append_right]
      | succ l ih =>
        rw [← Nat.add_assoc, parikhImage_extract_succ r _ _ (Nat.le_add_right _ _),
          ← Nat.add_assoc, parikhImage_extract_succ r₂ _ _ (Nat.le_add_right _ _),
          ih (fun s hs ↦ hvec s (Nat.lt_succ_of_lt hs)), hvec l (Nat.lt_succ_self l)]
        ext c
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
        · refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) j <;>
            simp [vR, Fin.append_left, Fin.append_right]
        · fin_cases j; simp [vR, Fin.append_right]
    have hspba_eq : A.spbaLanguage = A₁.language * (A₂.language)^ω := by
      rw [← hAIO_spba]
      apply ωLanguage.mem_ext
      intro w
      rw [ParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.hmul_def, ωLanguage.mem_def]
      simp_rw [ParikhAutomaton.spbaAccepts_iff]
      constructor
      · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
        have hk1pos : 0 < k 1 := by
          have := hkmono (Nat.succ_pos 0)
          rw [hk0] at this
          exact this
        have hst_k1 : runState r (k 1) = eQ acc_sub := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
        -- Before k 1, every state must be inl (since any edge inl → inr lands at acc_sub)
        have hpre_inl : ∀ i < k 1, ∃ q₁, (eQ.symm (runState r i)).1 = Sum.inl q₁ := by
          intro i hi
          induction i with
          | zero =>
            rw [hrun.runState_zero]
            exact ⟨A₁.init, by simp [A, q₀_sub]⟩
          | succ i ih =>
            rcases ih (by omega) with ⟨q₁, hq₁⟩
            have hmem : LabeledTransition.mk (eQ.symm (r i).src).1 (r i).sym (r i).vec
                (eQ.symm (r i).dst).1 ∈ Δ_raw := hrun.mem i
            rw [show (r i).src = runState r i from rfl, hq₁] at hmem
            rcases hmem with (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
            · simp only [lift₁, LabeledTransition.mk.injEq] at hteq
              exact ⟨t.dst, by rw [runState_apply, ← hrun.chain i]; exact hteq.2.2.2.symm⟩
            · simp only [bridge, LabeledTransition.mk.injEq] at hteq
              exfalso
              have hdst : (eQ.symm (runState r (i + 1))).1 = Sum.inr AIO.init := by
                rw [runState_apply, ← hrun.chain i]; exact hteq.2.2.2.symm
              have heq_acc : runState r (i + 1) = eQ acc_sub := by
                have hsub : eQ.symm (runState r (i + 1)) = acc_sub := Subtype.ext hdst
                calc runState r (i + 1) = eQ (eQ.symm (runState r (i + 1))) :=
                      (eQ.apply_symm_apply _).symm
                  _ = eQ acc_sub := by rw [hsub]
              rcases (hkacc (i + 1) (Nat.succ_pos i)).mp heq_acc with ⟨m, hm⟩
              have hge : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
              omega
            · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        -- Reconstruct finite run of A₁ on w.extract 0 (k 1)
        have hfin₁ : ∀ m < k 1, ∀ q₁, (eQ.symm (runState r m)).1 = Sum.inl q₁ →
            ∃ f₁ trs₁, FinRunFrom A₁.transitions q₁ f₁ (w.extract m (k 1)) trs₁ ∧
              f₁ ∈ A₁.accept ∧
              parikhImage (r.extract m (k 1)) = vL (parikhImage trs₁) 1 := by
          intro m hmk1
          obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k 1 by omega)
          induction len generalizing m with
          | zero =>
            intro q₁ hq₁
            have hm_eq : m + 1 = k 1 := by omega
            have hmem : LabeledTransition.mk (eQ.symm (r m).src).1 (r m).sym (r m).vec
                (eQ.symm (r m).dst).1 ∈ Δ_raw := hrun.mem m
            have hdst : (eQ.symm (r m).dst).1 = Sum.inr AIO.init := by
              rw [hrun.chain m, hm_eq, ← runState_apply, hst_k1]; simp [acc_sub]
            rw [show (r m).src = runState r m from rfl, hq₁, hdst] at hmem
            rcases hmem with (⟨t, _, hteq⟩ | ⟨t, ⟨ht, htacc⟩, hteq⟩) | ⟨t, _, hteq⟩
            · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
            · cases t with | mk s b u₀ d' =>
              simp only [bridge, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
              rcases hteq with ⟨rfl, hsym, hvec, _⟩
              have hw_ext : w.extract m (k 1) = [b] := by
                rw [← hm_eq, extract_succ_right le_rfl, extract_eq_nil, List.nil_append,
                  ← hrun.sym m, hsym]
              have hr_ext : r.extract m (k 1) = [r m] := by
                rw [← hm_eq, extract_succ_right le_rfl, extract_eq_nil, List.nil_append]
              refine ⟨d', [⟨s, b, u₀, d'⟩],
                by rw [hw_ext]; exact FinRunFrom.cons ht (FinRunFrom.nil d'), htacc, ?_⟩
              rw [hr_ext, parikhImage_singleton, parikhImage_singleton, ← hvec]
            · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          | succ len ih =>
            intro q₁ hq₁
            have hm1_lt : m + 1 < k 1 := by omega
            rcases hpre_inl (m + 1) hm1_lt with ⟨q₁', hq₁'⟩
            have hmem : LabeledTransition.mk (eQ.symm (r m).src).1 (r m).sym (r m).vec
                (eQ.symm (r m).dst).1 ∈ Δ_raw := hrun.mem m
            have hdst : (eQ.symm (r m).dst).1 = Sum.inl q₁' := by
              rw [hrun.chain m]; exact hq₁'
            rw [show (r m).src = runState r m from rfl, hq₁, hdst] at hmem
            rcases hmem with (⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
            · cases t with | mk s b u₀ d' =>
              simp only [lift₁, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
              rcases hteq with ⟨rfl, hsym, hvec, rfl⟩
              rcases ih (m + 1) hm1_lt (by omega) d' hq₁' with ⟨f₁, trs₁, hrun₁, hf₁, hpi₁⟩
              have hw_ext : w.extract m (k 1) = b :: w.extract (m + 1) (k 1) := by
                refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
                rw [get_extract (by simpa [length_extract] using hi₁)]
                cases i with
                | zero => simp [← hrun.sym m, hsym]
                | succ i =>
                  simp only [List.getElem_cons_succ]
                  rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
                  congr 1; omega
              have hr_ext : r.extract m (k 1) = r m :: r.extract (m + 1) (k 1) := by
                refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
                rw [get_extract (by simpa [length_extract] using hi₁)]
                cases i with
                | zero => simp
                | succ i =>
                  simp only [List.getElem_cons_succ]
                  rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
                  congr 1; omega
              refine ⟨f₁, ⟨s, b, u₀, d'⟩ :: trs₁,
                by rw [hw_ext]; exact FinRunFrom.cons ht hrun₁, hf₁, ?_⟩
              rw [hr_ext, parikhImage_cons, hpi₁, ← hvec, parikhImage_cons]
              ext c
              refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
              · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j <;>
                  simp [vL, Fin.append_left, Fin.append_right]
              · fin_cases j; simp [vL, Fin.append_right]
            · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
            · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        rcases hfin₁ 0 hk1pos A₁.init (by rw [hrun.runState_zero]; simp [A, q₀_sub]) with
          ⟨f₁, trs₁, hrun₁, hf₁, hpi₁⟩
        have hpi₁_mem : parikhImage trs₁ ∈ A₁.target := by
          have hk0_mem := hkpi 0
          rw [hk0, hpi₁] at hk0_mem
          rcases hk0_mem with hC₁m | hC₂m
          · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₁m
            exact hC₁m.1.1
          · rw [fin_append_mem_setVecConcat_iff] at hC₂m
            have h01 := congrFun hC₂m.2 0
            simp at h01
        -- Reconstruct SPBA-accepting run of AIO on w.drop (k 1)
        have hpost_lift : ∀ n, ∃ t ∈ AIO.transitions,
            LabeledTransition.mk (eQ.symm (r (n + k 1)).src).1 (r (n + k 1)).sym
              (r (n + k 1)).vec (eQ.symm (r (n + k 1)).dst).1 = lift₂ t := by
          intro n
          have hreach : DigraphReaches G_raw (Sum.inr AIO.init)
              (eQ.symm (runState r (n + k 1))).1 := by
            have h1 : DigraphReaches A.underlyingDigraph (runState r (k 1))
                (runState r (n + k 1)) := by
              rw [A.underlyingDigraph_eq]
              exact (hrun.extract_finRunFrom (show k 1 ≤ n + k 1 by omega)).reaches
            have := hproj_reach h1
            simpa [hst_k1, acc_sub] using this
          rcases hno_back _ _ hreach ⟨AIO.init, rfl⟩ with ⟨q₂, hq₂⟩
          have hmem : LabeledTransition.mk (eQ.symm (r (n + k 1)).src).1 (r (n + k 1)).sym
              (r (n + k 1)).vec (eQ.symm (r (n + k 1)).dst).1 ∈ Δ_raw := hrun.mem (n + k 1)
          rw [show (r (n + k 1)).src = runState r (n + k 1) from rfl, hq₂] at hmem
          rcases hmem with (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, ht, hteq⟩
          · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · exact ⟨t, ht, by rw [← runState_apply, hq₂]; exact hteq.symm⟩
        let r₂ : ωSequence (LabeledTransition Q₂' α (d₂ + 1)) :=
          ⟨fun n ↦ Classical.choose (hpost_lift n)⟩
        have hr₂_eq : ∀ n, LabeledTransition.mk (eQ.symm (r (n + k 1)).src).1 (r (n + k 1)).sym
            (r (n + k 1)).vec (eQ.symm (r (n + k 1)).dst).1 = lift₂ (r₂ n) :=
          fun n ↦ (Classical.choose_spec (hpost_lift n)).2
        have hr₂_run : OmegaRun AIO.transitions AIO.init (w.drop (k 1)) r₂ := by
          refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (Classical.choose_spec (hpost_lift n)).1⟩
          · have h0 := hr₂_eq 0
            simp only [Nat.zero_add, lift₂, LabeledTransition.mk.injEq] at h0
            have hs : (eQ.symm (r (k 1)).src).1 = Sum.inr AIO.init := by
              change (eQ.symm (runState r (k 1))).1 = _; rw [hst_k1]; simp [acc_sub]
            rw [hs] at h0
            exact (Sum.inr.inj h0.1).symm
          · have h1 := hr₂_eq n
            have h2 := hr₂_eq (n + 1)
            simp only [lift₂, LabeledTransition.mk.injEq] at h1 h2
            have hc : (r (n + k 1)).dst = (r (n + 1 + k 1)).src := by
              rw [Nat.add_right_comm]; exact hrun.chain (n + k 1)
            rw [hc] at h1
            exact Sum.inr.inj (h1.2.2.2.symm.trans h2.1)
          · have h1 := hr₂_eq n
            simp only [lift₂, LabeledTransition.mk.injEq] at h1
            rw [← h1.2.1, hrun.sym (n + k 1)]
            simp [ωSequence.drop]
        let k₂ : ℕ → ℕ := fun m ↦ k (m + 1) - k 1
        have hk₂0 : k₂ 0 = 0 := Nat.sub_self _
        have hk₂mono : StrictMono k₂ := by
          intro a b hab
          have h1 : k 1 ≤ k (a + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le a))
          have h2 : k (a + 1) < k (b + 1) := hkmono (Nat.succ_lt_succ hab)
          dsimp [k₂]; omega
        refine ⟨w.extract 0 (k 1), (ParikhAutomaton.mem_language_iff A₁ _).mpr
          ⟨f₁, trs₁, hrun₁, hf₁, hpi₁_mem⟩, w.drop (k 1), ?_, ωSequence.append_extract_drop⟩
        change w.drop (k 1) ∈ AIO.spbaLanguage
        rw [ParikhAutomaton.mem_spbaLanguage_iff]
        simp_rw [ParikhAutomaton.spbaAccepts_iff]
        refine ⟨r₂, hr₂_run, k₂, hk₂0, hk₂mono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
        · rw [hAIO_acc]
          have hsrc_eq : (eQ.symm (runState r (i + k 1))).1 = Sum.inr (runState r₂ i) := by
            have h1 := hr₂_eq i
            simp only [lift₂, LabeledTransition.mk.injEq] at h1
            exact h1.1
          have hiff_st : runState r₂ i = AIO.init ↔ runState r (i + k 1) = eQ acc_sub := by
            constructor
            · intro h
              have hsub : eQ.symm (runState r (i + k 1)) = acc_sub :=
                Subtype.ext (hsrc_eq.trans (by rw [h]))
              calc runState r (i + k 1) = eQ (eQ.symm (runState r (i + k 1))) :=
                    (eQ.apply_symm_apply _).symm
                _ = eQ acc_sub := by rw [hsub]
            · intro h
              rw [h] at hsrc_eq
              simp only [acc_sub, Equiv.symm_apply_apply] at hsrc_eq
              exact (Sum.inr.inj hsrc_eq).symm
          change runState r₂ i = AIO.init ↔ _
          rw [hiff_st]
          have hacc_i := hkacc (i + k 1) (by omega)
          change runState r (i + k 1) = eQ acc_sub ↔ _ at hacc_i
          rw [hacc_i]
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero => simp at hm; omega
            | succ m => exact ⟨m, by dsimp [k₂]; omega⟩
          · rintro ⟨m, hm⟩
            have h1 : k 1 ≤ k (m + 2) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
            refine ⟨m + 1, ?_⟩
            dsimp [k₂] at hm; omega
        · have h1 : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
          have h2 : k 1 ≤ k (m + 2) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
          have hle : k (m + 1) ≤ k (m + 2) := le_of_lt (hkmono (Nat.lt_succ_self (m + 1)))
          have hpi_rel : parikhImage (r.extract (k (m + 1)) (k (m + 2))) =
              vR (parikhImage (r₂.extract (k₂ m) (k₂ (m + 1)))) := by
            obtain ⟨len, hlen'⟩ := Nat.exists_eq_add_of_le hle
            have h2' : k₂ m + len = k₂ (m + 1) := by
              change k (m + 1) - k 1 + len = k (m + 2) - k 1; omega
            rw [hlen', ← h2']
            refine hpi_vR fun s _ ↦ ?_
            have hidx : k₂ m + s + k 1 = k (m + 1) + s := by dsimp [k₂]; omega
            have h := hr₂_eq (k₂ m + s)
            simp only [lift₂, LabeledTransition.mk.injEq] at h
            rw [← hidx]; exact h.2.2.1
          have hmem_m := hkpi (m + 1)
          rw [hpi_rel] at hmem_m
          rcases hmem_m with hC₁m | hC₂m
          · rw [fin_append_mem_setVecConcat_iff] at hC₁m
            have h01 := congrFun hC₁m.2 0
            simp at h01
          · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₂m
            exact hC₂m.1.2
      · rintro ⟨u, hu, z, hz, rfl⟩
        change u ∈ A₁.language at hu
        have hune : u ≠ [] := fun h0 ↦ hε (h0 ▸ hu)
        rw [ParikhAutomaton.mem_language_iff] at hu
        rcases hu with ⟨f₁, trs₁, hrun₁, hf₁, hpi₁⟩
        change z ∈ AIO.spbaLanguage at hz
        rw [ParikhAutomaton.mem_spbaLanguage_iff] at hz
        simp_rw [ParikhAutomaton.spbaAccepts_iff] at hz
        rcases hz with ⟨r₂, hr₂, k₂, hk₂0, hk₂mono, hk₂acc, hk₂pi⟩
        -- Lift `trs₁` to `FinRunFrom Δ' (eQ q₀_sub) (eQ acc_sub) u trs₁'`
        have hlift_pre : ∀ {p q_end : Q₁} {w' : List α} {ts : List (LabeledTransition Q₁ α d₁)},
            FinRunFrom A₁.transitions p q_end w' ts → q_end ∈ A₁.accept → w' ≠ [] →
            ∃ tsR, FinRunFrom Δ_raw (Sum.inl p) (Sum.inr AIO.init) w' tsR ∧
              parikhImage tsR = vL (parikhImage ts) 1 ∧
              ∀ (i : ℕ) (hi : i < tsR.length),
                tsR[i].dst = Sum.inr AIO.init ↔ i = tsR.length - 1 := by
          intro p q_end w' ts h
          induction h with
          | nil _ => intro _ h0; exact (h0 rfl).elim
          | @cons p' q' _ a v w₁ ts₁ hmem hrest ih =>
            intro hqacc _
            cases hrest with
            | nil _ =>
              refine ⟨[⟨Sum.inl p', a, vL v 1, Sum.inr AIO.init⟩],
                FinRunFrom.cons (Or.inl (Or.inr ⟨⟨p', a, v, q'⟩, ⟨hmem, hqacc⟩, rfl⟩))
                  (FinRunFrom.nil _), by simp [vL], fun i hi ↦ by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; simp⟩
            | cons hmem₂ hrest₂ =>
              rcases ih hqacc (List.cons_ne_nil _ _) with ⟨tsR, hrunR, hpiR, huniqR⟩
              refine ⟨⟨Sum.inl p', a, vL v 0, Sum.inl q'⟩ :: tsR,
                FinRunFrom.cons (Or.inl (Or.inl ⟨⟨p', a, v, q'⟩, hmem, rfl⟩)) hrunR, ?_,
                fun i hi ↦ ?_⟩
              · rw [parikhImage_cons, hpiR, parikhImage_cons]
                ext c
                refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
                · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j <;>
                    simp [vL, Fin.append_left, Fin.append_right]
                · fin_cases j; simp [vL, Fin.append_right]
              · cases i with
                | zero =>
                  have hposR : 0 < tsR.length := by rw [hrunR.length_eq]; simp
                  simp [show 0 ≠ tsR.length by omega]
                | succ i =>
                  have hi' : i < tsR.length := by simpa using hi
                  have hposR : 0 < tsR.length := by omega
                  simpa [Nat.add_sub_cancel, show i = tsR.length - 1 ↔ i + 1 = tsR.length by omega]
                    using huniqR i hi'
        rcases hlift_pre hrun₁ hf₁ hune with ⟨tsR, hrunR, hpiR, huniqR⟩
        -- Lift `tsR` from `Δ_raw` into `Δ'` (every state on `tsR` reaches `Sum.inr AIO.init`)
        have hlift_trim : ∀ {x y : Q₁ ⊕ Q₂'} {w' : List α}
            {ts : List (LabeledTransition (Q₁ ⊕ Q₂') α d)},
            FinRunFrom Δ_raw x y w' ts → y = Sum.inr AIO.init →
            ∀ (hx : DigraphReaches G_raw x (Sum.inr AIO.init)),
            ∃ ts', ∃ hlen : ts'.length = ts.length,
              FinRunFrom Δ' (eQ ⟨x, hx⟩) (eQ acc_sub) w' ts' ∧
              parikhImage ts' = parikhImage ts ∧
              ∀ (i : ℕ) (hi : i < ts'.length),
                (eQ.symm ts'[i].dst).1 = (ts[i]'(hlen ▸ hi)).dst := by
          intro x y w' ts h
          induction h with
          | nil _ =>
            rintro rfl _
            exact ⟨[], rfl, FinRunFrom.nil _, rfl, fun _ hi ↦ by simp at hi⟩
          | @cons p q _ a v w₁ ts₁ hmem hrest ih =>
            rintro rfl hp
            have hq : DigraphReaches G_raw q (Sum.inr AIO.init) := hrest.reaches
            rcases ih rfl hq with ⟨ts', hlen', hrun', hpi', hdst'⟩
            refine ⟨⟨eQ ⟨p, hp⟩, a, v, eQ ⟨q, hq⟩⟩ :: ts', by simp [hlen'],
              FinRunFrom.cons (by simpa [Δ'] using hmem) hrun', by simp [hpi'], fun i hi ↦ ?_⟩
            cases i with
            | zero => simp
            | succ i => exact hdst' i (by simpa using hi)
        rcases hlift_trim hrunR rfl hinit_reach with ⟨ts₁', hlen₁', hrun₁', hpi₁', hdst₁'⟩
        -- Lift `r₂` into `Δ'`
        let toQ₂ (q₂ : Q₂') : Fin nQ := eQ ⟨Sum.inr q₂, hinr_reach q₂⟩
        let r₂' : ωSequence (LabeledTransition (Fin nQ) α d) :=
          ⟨fun n ↦ ⟨toQ₂ (r₂ n).src, (r₂ n).sym, vR (r₂ n).vec, toQ₂ (r₂ n).dst⟩⟩
        have hr₂' : OmegaRun Δ' (eQ acc_sub) z r₂' := by
          refine ⟨?_, fun n ↦ ?_, fun n ↦ hr₂.sym n, fun n ↦ ?_⟩
          · change toQ₂ (r₂ 0).src = eQ acc_sub
            rw [hr₂.init]
          · change toQ₂ (r₂ n).dst = toQ₂ (r₂ (n + 1)).src
            rw [hr₂.chain n]
          · change LabeledTransition.mk (eQ.symm (toQ₂ (r₂ n).src)).1 (r₂ n).sym
                (vR (r₂ n).vec) (eQ.symm (toQ₂ (r₂ n).dst)).1 ∈ Δ_raw
            simp only [toQ₂, Equiv.symm_apply_apply]
            exact Or.inr ⟨r₂ n, hr₂.mem n, rfl⟩
        let r := ts₁' ++ω r₂'
        have hr : OmegaRun Δ' (eQ q₀_sub) (u ++ω z) r := hrun₁'.prepend_omegaRun hr₂'
        have hlen_pos : 0 < ts₁'.length := by
          rw [hrun₁'.length_eq]; exact List.length_pos_of_ne_nil hune
        let k : ℕ → ℕ := fun m ↦ match m with
          | 0 => 0
          | m + 1 => ts₁'.length + k₂ m
        have hkmono : StrictMono k := by
          refine strictMono_nat_of_lt_succ fun m ↦ ?_
          cases m with
          | zero => simp [k, hk₂0, hlen_pos]
          | succ m =>
            simp only [k, Nat.add_lt_add_iff_left]
            exact hk₂mono (Nat.lt_succ_self m)
        refine ⟨r, hr, k, rfl, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
        · change runState r i = eQ acc_sub ↔ _
          by_cases hle : i ≤ ts₁'.length
          · have hidx : i - 1 < ts₁'.length := by omega
            have hget : r (i - 1) = ts₁'[i - 1] :=
              ωSequence.get_append_left (i - 1) ts₁' r₂' hidx
            have hdst : runState r i = ts₁'[i - 1].dst := by
              conv_lhs => rw [show i = i - 1 + 1 by omega]
              rw [runState_apply, ← hr.chain (i - 1), hget]
            rw [hdst]
            constructor
            · intro heq
              have hraw : (tsR[i - 1]'(hlen₁' ▸ hidx)).dst = Sum.inr AIO.init := by
                rw [← hdst₁' (i - 1) hidx, heq]; simp [acc_sub]
              have hlast := (huniqR (i - 1) (hlen₁' ▸ hidx)).mp hraw
              exact ⟨0, by simp [k, hk₂0]; omega⟩
            · rintro ⟨m, hm⟩
              have hm0 : m = 0 := by
                by_contra hne
                have hk2pos : 0 < k₂ m := by
                  have := hk₂mono (Nat.pos_of_ne_zero hne); omega
                simp only [k] at hm; omega
              subst hm0
              simp only [k, hk₂0, Nat.add_zero] at hm
              have hlast : ts₁'[i - 1] = ts₁'[ts₁'.length - 1] := by congr 1; omega
              rw [hlast]
              exact hrun₁'.getElem_dst_last hlen_pos
          · have hgt : ts₁'.length < i := by omega
            have hget : r i = r₂' (i - ts₁'.length) :=
              ωSequence.get_append_right' (xl := ts₁') (xs := r₂') (by omega)
            rw [runState_apply, hget]
            change toQ₂ (runState r₂ (i - ts₁'.length)) = eQ acc_sub ↔ _
            have hiff_to : toQ₂ (runState r₂ (i - ts₁'.length)) = eQ acc_sub ↔
                runState r₂ (i - ts₁'.length) = AIO.init := by
              constructor
              · intro h
                have := congrArg (fun x ↦ (eQ.symm x).1) h
                simp only [toQ₂, acc_sub, Equiv.symm_apply_apply] at this
                exact Sum.inr.inj this
              · intro h; rw [h]
            rw [hiff_to]
            have hacc₂ := hk₂acc (i - ts₁'.length) (by omega)
            rw [hAIO_acc] at hacc₂
            change runState r₂ (i - ts₁'.length) = AIO.init ↔ _ at hacc₂
            rw [hacc₂]
            constructor
            · rintro ⟨m, hm⟩
              exact ⟨m + 1, by simp [k]; omega⟩
            · rintro ⟨m, hm⟩
              cases m with
              | zero => simp [k, hk₂0] at hm; omega
              | succ m => exact ⟨m, by simp [k] at hm; omega⟩
        · cases m with
          | zero =>
            simp only [k, hk₂0, Nat.add_zero]
            have hext : r.extract 0 ts₁'.length = ts₁' := by
              rw [extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil, List.append_nil]
            rw [hext, hpi₁', hpiR]
            refine Or.inl ?_
            rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
            exact ⟨⟨hpi₁, rfl⟩, rfl⟩
          | succ m =>
            simp only [k]
            have hext : r.extract (ts₁'.length + k₂ m) (ts₁'.length + k₂ (m + 1)) =
                r₂'.extract (k₂ m) (k₂ (m + 1)) := by
              rw [extract_append_right_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
            rw [hext]
            have hle : k₂ m ≤ k₂ (m + 1) := le_of_lt (hk₂mono (Nat.lt_succ_self m))
            have hpi_rel : parikhImage (r₂'.extract (k₂ m) (k₂ (m + 1))) =
                vR (parikhImage (r₂.extract (k₂ m) (k₂ (m + 1)))) := by
              obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le hle
              rw [hlen]
              exact hpi_vR fun _ _ ↦ rfl
            rw [hpi_rel]
            refine Or.inr ?_
            rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
            exact ⟨⟨rfl, hk₂pi m⟩, rfl⟩
    exact ⟨Fin nQ, inferInstance, d, A, huniqLeaf, fun _ _ _ ↦ hinit_not_leaf, hspba_eq⟩

/-- Binary union closure of SPBAs satisfying `HasUniqueLeafEntry` whose initial states do not
lie in leaf SCCs whenever they have an outgoing transition, placing the 2-bit component tag on
accepting-entering transitions so every SPBA reset segment carries its component tag. -/
private theorem spba_uniqueLeafEntry_sup {α : Type*} {L₁ L₂ : ωLanguage α}
    (h₁ : ∃ (Q₁ : Type) (_ : Finite Q₁) (d₁ : ℕ) (A₁ : ParikhAutomaton Q₁ α d₁),
      A₁.HasUniqueLeafEntry ∧
      (∀ t ∈ A₁.transitions, t.src = A₁.init →
        ¬ DigraphIsLeafSCC A₁.underlyingDigraph (digraphToSCC A₁.underlyingDigraph A₁.init)) ∧
      A₁.spbaLanguage = L₁)
    (h₂ : ∃ (Q₂ : Type) (_ : Finite Q₂) (d₂ : ℕ) (A₂ : ParikhAutomaton Q₂ α d₂),
      A₂.HasUniqueLeafEntry ∧
      (∀ t ∈ A₂.transitions, t.src = A₂.init →
        ¬ DigraphIsLeafSCC A₂.underlyingDigraph (digraphToSCC A₂.underlyingDigraph A₂.init)) ∧
      A₂.spbaLanguage = L₂) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.HasUniqueLeafEntry ∧
      (∀ t ∈ A.transitions, t.src = A.init →
        ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init)) ∧
      A.spbaLanguage = L₁ ⊔ L₂ := by
  classical
  rcases h₁ with ⟨Q₁, hQ₁, d₁, A₁, hU₁, hnl₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, d₂, A₂, hU₂, hnl₂, rfl⟩
  let Q := Option (Q₁ ⊕ Q₂)
  let d := d₁ + d₂ + 2
  let v₁ (v : Fin d₁ → ℕ) (acc : Prop) : Fin d → ℕ :=
    Fin.append (Fin.append v (0 : Fin d₂ → ℕ)) (fun i : Fin 2 ↦ if i = 0 ∧ acc then 1 else 0)
  let v₂ (v : Fin d₂ → ℕ) (acc : Prop) : Fin d → ℕ :=
    Fin.append (Fin.append (0 : Fin d₁ → ℕ) v) (fun i : Fin 2 ↦ if i = 1 ∧ acc then 1 else 0)
  let tr₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition Q α d :=
    ⟨some (Sum.inl t.src), t.sym, v₁ t.vec (t.dst ∈ A₁.accept), some (Sum.inl t.dst)⟩
  let tr₂ (t : LabeledTransition Q₂ α d₂) : LabeledTransition Q α d :=
    ⟨some (Sum.inr t.src), t.sym, v₂ t.vec (t.dst ∈ A₂.accept), some (Sum.inr t.dst)⟩
  let init₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition Q α d :=
    ⟨none, t.sym, v₁ t.vec (t.dst ∈ A₁.accept), some (Sum.inl t.dst)⟩
  let init₂ (t : LabeledTransition Q₂ α d₂) : LabeledTransition Q α d :=
    ⟨none, t.sym, v₂ t.vec (t.dst ∈ A₂.accept), some (Sum.inr t.dst)⟩
  let Δ : Set (LabeledTransition Q α d) :=
    (tr₁ '' A₁.transitions) ∪ (tr₂ '' A₂.transitions) ∪
      (init₁ '' { t ∈ A₁.transitions | t.src = A₁.init }) ∪
      (init₂ '' { t ∈ A₂.transitions | t.src = A₂.init })
  have hΔfin : Δ.Finite :=
    (((A₁.finite_transitions.image tr₁).union (A₂.finite_transitions.image tr₂)).union
      ((A₁.finite_transitions.subset (Set.sep_subset _ _)).image init₁)).union
      ((A₂.finite_transitions.subset (Set.sep_subset _ _)).image init₂)
  let e₀ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℕ := fun i ↦ if i = 1 then 1 else 0
  let C₁ : Set (Fin d → ℕ) := setVecConcat (setVecConcat A₁.target {0}) {e₀}
  let C₂ : Set (Fin d → ℕ) := setVecConcat (setVecConcat {0} A₂.target) {e₁}
  let acc : Set Q :=
    (fun q ↦ some (Sum.inl q)) '' A₁.accept ∪ (fun q ↦ some (Sum.inr q)) '' A₂.accept
  let A : ParikhAutomaton Q α d := {
    init := none
    transitions := Δ
    finite_transitions := hΔfin
    accept := acc
    target := C₁ ∪ C₂
    semilinear_target :=
      (isSemilinearSet_setVecConcat
        (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
        (IsSemilinearSet.singleton e₀)).union
      (isSemilinearSet_setVecConcat
        (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) A₂.semilinear_target)
        (IsSemilinearSet.singleton e₁))
  }
  -- Graph characterization: no edges enter `none`; components `inl` and `inr` are disjoint
  have hno_to_none : ∀ x y, DigraphReaches A.underlyingDigraph x y → x ≠ none → y ≠ none := by
    intro x y hxy
    rw [digraphReaches_iff] at hxy
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hx
      have _ := ih hx
      rcases (ParikhAutomaton.underlyingDigraph_adj A b c).mp hbc with
        ⟨a, v, ((⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩ <;>
        simp only [tr₁, tr₂, init₁, init₂, LabeledTransition.mk.injEq] at hteq <;>
        rw [← hteq.2.2.2] <;> simp
  have hreach_inl : ∀ q₁ : Q₁, ∀ y : Q,
      DigraphReaches A.underlyingDigraph (some (Sum.inl q₁)) y ↔
        ∃ q₁', y = some (Sum.inl q₁') ∧ DigraphReaches A₁.underlyingDigraph q₁ q₁' := by
    intro q₁ y
    constructor
    · intro h
      rw [digraphReaches_iff] at h
      generalize hx : (some (Sum.inl q₁) : Q) = x at h
      induction h with
      | refl => exact ⟨q₁, hx.symm, digraphReaches_refl _ _⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨q₁', rfl, hr⟩
        rcases (ParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with
          ⟨a, v, ((⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩
        · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
          have hs : t.src = q₁' := Sum.inl.inj (Option.some.inj hteq.1)
          rw [← hteq.2.2.2]
          exact ⟨t.dst, rfl, digraphReaches_trans hr
            (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A₁ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ ht⟩))⟩
        · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
    · rintro ⟨q₁', rfl, hr⟩
      rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        rcases (ParikhAutomaton.underlyingDigraph_adj A₁ _ _).mp hbc with ⟨a, v, hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₁ v (c ∈ A₁.accept),
              Or.inl (Or.inl (Or.inl ⟨⟨b, a, v, c⟩, hmem, rfl⟩))⟩))
  have hreach_inr : ∀ q₂ : Q₂, ∀ y : Q,
      DigraphReaches A.underlyingDigraph (some (Sum.inr q₂)) y ↔
        ∃ q₂', y = some (Sum.inr q₂') ∧ DigraphReaches A₂.underlyingDigraph q₂ q₂' := by
    intro q₂ y
    constructor
    · intro h
      rw [digraphReaches_iff] at h
      generalize hx : (some (Sum.inr q₂) : Q) = x at h
      induction h with
      | refl => exact ⟨q₂, hx.symm, digraphReaches_refl _ _⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨q₂', rfl, hr⟩
        rcases (ParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with
          ⟨a, v, ((⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩
        · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
          have hs : t.src = q₂' := Sum.inr.inj (Option.some.inj hteq.1)
          rw [← hteq.2.2.2]
          exact ⟨t.dst, rfl, digraphReaches_trans hr
            (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A₂ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ ht⟩))⟩
        · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
    · rintro ⟨q₂', rfl, hr⟩
      rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        rcases (ParikhAutomaton.underlyingDigraph_adj A₂ _ _).mp hbc with ⟨a, v, hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₂ v (c ∈ A₂.accept),
              Or.inl (Or.inl (Or.inr ⟨⟨b, a, v, c⟩, hmem, rfl⟩))⟩))
  have hleaf_inl : ∀ q₁ : Q₁,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph (some (Sum.inl q₁))) ↔
        DigraphIsLeafSCC A₁.underlyingDigraph (digraphToSCC A₁.underlyingDigraph q₁) := by
    intro q₁
    rw [digraphIsLeafSCC_mk_iff, digraphIsLeafSCC_mk_iff]
    constructor
    · intro h p r hqp hpr
      have hqp_pair := (digraphSameSCC_iff _ _ _).mp hqp
      have hqp' : DigraphSameSCC A.underlyingDigraph (some (Sum.inl q₁)) (some (Sum.inl p)) :=
        (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inl q₁ _).mpr ⟨p, rfl, hqp_pair.1⟩,
            (hreach_inl p _).mpr ⟨q₁, rfl, hqp_pair.2⟩⟩
      rcases (ParikhAutomaton.underlyingDigraph_adj A₁ _ _).mp hpr with ⟨a, v, hmem⟩
      have hpr' : A.underlyingDigraph.Adj (some (Sum.inl p)) (some (Sum.inl r)) :=
        (ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
          ⟨a, v₁ v (r ∈ A₁.accept), Or.inl (Or.inl (Or.inl ⟨⟨p, a, v, r⟩, hmem, rfl⟩))⟩
      have hqr' := (digraphSameSCC_iff _ _ _).mp (h _ _ hqp' hpr')
      rcases (hreach_inl q₁ _).mp hqr'.1 with ⟨r₁, hr₁, h1⟩
      rcases (hreach_inl r _).mp hqr'.2 with ⟨q₁', hq₁', h2⟩
      have hr_eq : r₁ = r := Sum.inl.inj (Option.some.inj hr₁.symm)
      have hq_eq : q₁' = q₁ := Sum.inl.inj (Option.some.inj hq₁'.symm)
      exact (digraphSameSCC_iff _ _ _).mpr ⟨hr_eq ▸ h1, hq_eq ▸ h2⟩
    · intro h v w hqv hvw
      have hqv_pair := (digraphSameSCC_iff _ _ _).mp hqv
      rcases (hreach_inl q₁ v).mp hqv_pair.1 with ⟨p, rfl, h1⟩
      rcases (hreach_inl p _).mp hqv_pair.2 with ⟨q₁', hq', h2⟩
      have hq_eq : q₁' = q₁ := Sum.inl.inj (Option.some.inj hq'.symm)
      rcases (hreach_inl p w).mp (digraphReaches_single hvw) with ⟨r, rfl, _⟩
      rcases (ParikhAutomaton.underlyingDigraph_adj A _ _).mp hvw with
        ⟨a, v', ((⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
        have hs : t.src = p := Sum.inl.inj (Option.some.inj hteq.1)
        have hd : t.dst = r := Sum.inl.inj (Option.some.inj hteq.2.2.2)
        have hsame := (digraphSameSCC_iff _ _ _).mp
          (h p r ((digraphSameSCC_iff _ _ _).mpr ⟨h1, hq_eq ▸ h2⟩)
            ((ParikhAutomaton.underlyingDigraph_adj A₁ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ hd ▸ ht⟩))
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inl q₁ _).mpr ⟨r, rfl, hsame.1⟩, (hreach_inl r _).mpr ⟨q₁, rfl, hsame.2⟩⟩
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  have hleaf_inr : ∀ q₂ : Q₂,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph (some (Sum.inr q₂))) ↔
        DigraphIsLeafSCC A₂.underlyingDigraph (digraphToSCC A₂.underlyingDigraph q₂) := by
    intro q₂
    rw [digraphIsLeafSCC_mk_iff, digraphIsLeafSCC_mk_iff]
    constructor
    · intro h p r hqp hpr
      have hqp_pair := (digraphSameSCC_iff _ _ _).mp hqp
      have hqp' : DigraphSameSCC A.underlyingDigraph (some (Sum.inr q₂)) (some (Sum.inr p)) :=
        (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inr q₂ _).mpr ⟨p, rfl, hqp_pair.1⟩,
            (hreach_inr p _).mpr ⟨q₂, rfl, hqp_pair.2⟩⟩
      rcases (ParikhAutomaton.underlyingDigraph_adj A₂ _ _).mp hpr with ⟨a, v, hmem⟩
      have hpr' : A.underlyingDigraph.Adj (some (Sum.inr p)) (some (Sum.inr r)) :=
        (ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
          ⟨a, v₂ v (r ∈ A₂.accept), Or.inl (Or.inl (Or.inr ⟨⟨p, a, v, r⟩, hmem, rfl⟩))⟩
      have hqr' := (digraphSameSCC_iff _ _ _).mp (h _ _ hqp' hpr')
      rcases (hreach_inr q₂ _).mp hqr'.1 with ⟨r₁, hr₁, h1⟩
      rcases (hreach_inr r _).mp hqr'.2 with ⟨q₂', hq₂', h2⟩
      have hr_eq : r₁ = r := Sum.inr.inj (Option.some.inj hr₁.symm)
      have hq_eq : q₂' = q₂ := Sum.inr.inj (Option.some.inj hq₂'.symm)
      exact (digraphSameSCC_iff _ _ _).mpr ⟨hr_eq ▸ h1, hq_eq ▸ h2⟩
    · intro h v w hqv hvw
      have hqv_pair := (digraphSameSCC_iff _ _ _).mp hqv
      rcases (hreach_inr q₂ v).mp hqv_pair.1 with ⟨p, rfl, h1⟩
      rcases (hreach_inr p _).mp hqv_pair.2 with ⟨q₂', hq', h2⟩
      have hq_eq : q₂' = q₂ := Sum.inr.inj (Option.some.inj hq'.symm)
      rcases (hreach_inr p w).mp (digraphReaches_single hvw) with ⟨r, rfl, _⟩
      rcases (ParikhAutomaton.underlyingDigraph_adj A _ _).mp hvw with
        ⟨a, v', ((⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
        have hs : t.src = p := Sum.inr.inj (Option.some.inj hteq.1)
        have hd : t.dst = r := Sum.inr.inj (Option.some.inj hteq.2.2.2)
        have hsame := (digraphSameSCC_iff _ _ _).mp
          (h p r ((digraphSameSCC_iff _ _ _).mpr ⟨h1, hq_eq ▸ h2⟩)
            ((ParikhAutomaton.underlyingDigraph_adj A₂ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ hd ▸ ht⟩))
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inr q₂ _).mpr ⟨r, rfl, hsame.1⟩, (hreach_inr r _).mpr ⟨q₂, rfl, hsame.2⟩⟩
      · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  have huniq : A.HasUniqueLeafEntry := by
    rw [ParikhAutomaton.hasUniqueLeafEntry_iff, ParikhAutomaton.hasLeafAccepting_iff] at hU₁ hU₂ ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro f (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩)
      · exact (hleaf_inl q₁).mpr (hU₁.1.1 q₁ hq₁)
      · exact (hleaf_inr q₂).mpr (hU₂.1.1 q₂ hq₂)
    · rintro f₁ (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩) f₂ (⟨q₁', hq₁', rfl⟩ | ⟨q₂', hq₂', rfl⟩) hscc
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inl q₁ _).mp hscc.1 with ⟨r₁, hr₁, h1⟩
        rcases (hreach_inl q₁' _).mp hscc.2 with ⟨r₂, hr₂, h2⟩
        have hr1 : r₁ = q₁' := Sum.inl.inj (Option.some.inj hr₁.symm)
        have hr2 : r₂ = q₁ := Sum.inl.inj (Option.some.inj hr₂.symm)
        have heq := hU₁.1.2 q₁ hq₁ q₁' hq₁'
          (digraphToSCC_eq_iff.mpr ((digraphSameSCC_iff _ _ _).mpr ⟨hr1 ▸ h1, hr2 ▸ h2⟩))
        rw [heq]
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inl q₁ _).mp hscc.1 with ⟨_, hbad, _⟩
        cases hbad
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inr q₂ _).mp hscc.1 with ⟨_, hbad, _⟩
        cases hbad
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inr q₂ _).mp hscc.1 with ⟨r₁, hr₁, h1⟩
        rcases (hreach_inr q₂' _).mp hscc.2 with ⟨r₂, hr₂, h2⟩
        have hr1 : r₁ = q₂' := Sum.inr.inj (Option.some.inj hr₁.symm)
        have hr2 : r₂ = q₂ := Sum.inr.inj (Option.some.inj hr₂.symm)
        have heq := hU₂.1.2 q₂ hq₂ q₂' hq₂'
          (digraphToSCC_eq_iff.mpr ((digraphSameSCC_iff _ _ _).mpr ⟨hr1 ▸ h1, hr2 ▸ h2⟩))
        rw [heq]
    · intro p a v q hmem hqleaf hne
      rcases hmem with ((⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩) | ⟨t, ⟨ht, htsrc⟩, hteq⟩) |
        ⟨t, ⟨ht, htsrc⟩, hteq⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have htl := (hleaf_inl t.dst).mp hqleaf
        have hne₁ : digraphToSCC A₁.underlyingDigraph t.src ≠
            digraphToSCC A₁.underlyingDigraph t.dst := by
          intro heq
          apply hne
          rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at heq ⊢
          exact ⟨(hreach_inl _ _).mpr ⟨_, rfl, heq.1⟩, (hreach_inl _ _).mpr ⟨_, rfl, heq.2⟩⟩
        exact Or.inl ⟨t.dst, hU₁.2 t.src t.sym t.vec t.dst ht htl hne₁, rfl⟩
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have htl := (hleaf_inr t.dst).mp hqleaf
        have hne₂ : digraphToSCC A₂.underlyingDigraph t.src ≠
            digraphToSCC A₂.underlyingDigraph t.dst := by
          intro heq
          apply hne
          rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at heq ⊢
          exact ⟨(hreach_inr _ _).mpr ⟨_, rfl, heq.1⟩, (hreach_inr _ _).mpr ⟨_, rfl, heq.2⟩⟩
        exact Or.inr ⟨t.dst, hU₂.2 t.src t.sym t.vec t.dst ht htl hne₂, rfl⟩
      · simp only [init₁, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have htl := (hleaf_inl t.dst).mp hqleaf
        have hne₁ : digraphToSCC A₁.underlyingDigraph t.src ≠
            digraphToSCC A₁.underlyingDigraph t.dst := by
          intro heq
          apply hnl₁ t ht htsrc
          rw [← htsrc, heq]
          exact htl
        exact Or.inl ⟨t.dst, hU₁.2 t.src t.sym t.vec t.dst ht htl hne₁, rfl⟩
      · simp only [init₂, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have htl := (hleaf_inr t.dst).mp hqleaf
        have hne₂ : digraphToSCC A₂.underlyingDigraph t.src ≠
            digraphToSCC A₂.underlyingDigraph t.dst := by
          intro heq
          apply hnl₂ t ht htsrc
          rw [← htsrc, heq]
          exact htl
        exact Or.inr ⟨t.dst, hU₂.2 t.src t.sym t.vec t.dst ht htl hne₂, rfl⟩
  have hnl : ∀ t ∈ A.transitions, t.src = A.init →
      ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init) := by
    intro t ht hsrc hleaf
    have hex : ∃ y, y ≠ none ∧ A.underlyingDigraph.Adj none y := by
      rcases ht with ((⟨t₀, _, rfl⟩ | ⟨t₀, _, rfl⟩) | ⟨t₀, ⟨ht₀, hsrc₀⟩, rfl⟩) |
        ⟨t₀, ⟨ht₀, hsrc₀⟩, rfl⟩
      · cases hsrc
      · cases hsrc
      · exact ⟨some (Sum.inl t₀.dst), by simp,
          (ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨t₀.sym, _, Or.inl (Or.inr ⟨t₀, ⟨ht₀, hsrc₀⟩, rfl⟩)⟩⟩
      · exact ⟨some (Sum.inr t₀.dst), by simp,
          (ParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨t₀.sym, _, Or.inr ⟨t₀, ⟨ht₀, hsrc₀⟩, rfl⟩⟩⟩
    rcases hex with ⟨y, hyne, hadj⟩
    have hsame := (digraphSameSCC_iff _ _ _).mp
      (digraphIsLeafSCC_reaches_closed hleaf (digraphReaches_single hadj))
    exact hno_to_none y none hsame.2 hyne rfl
  -- Segment Parikh image identities for lifted runs
  have hbit_sum : ∀ {Q₀ : Type} {d₀ : ℕ} {A₀ : ParikhAutomaton Q₀ α d₀}
      {r₀ : ωSequence (LabeledTransition Q₀ α d₀)} {w : ωSequence α}
      (hr₀ : OmegaRun A₀.transitions A₀.init w r₀) {k : ℕ → ℕ} (hkmono : StrictMono k)
      (_ : ∀ i > 0, runState r₀ i ∈ A₀.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ)
      {n : ℕ} (hn : n = k (m + 1) - k m),
      ∑ s : Fin n, (if (r₀ (k m + s.val)).dst ∈ A₀.accept then (1 : ℕ) else 0) = 1 := by
    intro Q₀ d₀ A₀ r₀ w hr₀ k hkmono hkacc₀ m n hn
    have hlt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
    let s₀ : Fin n := ⟨k (m + 1) - k m - 1, by omega⟩
    rw [Finset.sum_eq_single s₀]
    · have hdst : (r₀ (k m + s₀.val)).dst ∈ A₀.accept := by
        rw [hr₀.chain (k m + s₀.val)]
        change runState r₀ (k m + s₀.val + 1) ∈ A₀.accept
        rw [hkacc₀ (k m + s₀.val + 1) (by omega)]
        exact ⟨m, by dsimp [s₀]; omega⟩
      simp [hdst]
    · intro s _ hsne
      have hnotacc : (r₀ (k m + s.val)).dst ∉ A₀.accept := by
        intro hmem
        rw [hr₀.chain (k m + s.val)] at hmem
        change runState r₀ (k m + s.val + 1) ∈ A₀.accept at hmem
        rcases (hkacc₀ (k m + s.val + 1) (by omega)).mp hmem with ⟨m', hm'⟩
        have hm1 : m < m' + 1 := hkmono.lt_iff_lt.mp (by omega)
        have hm2 : m' + 1 ≤ m + 1 := hkmono.le_iff_le.mp (by omega)
        have hmeq : m' = m := by omega
        subst hmeq
        exact hsne (Fin.ext (by dsimp [s₀]; omega))
      simp [hnotacc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hseg_v₁ : ∀ (r₁ : ωSequence (LabeledTransition Q₁ α d₁)) (w : ωSequence α)
      (hr₁ : OmegaRun A₁.transitions A₁.init w r₁)
      (r : ωSequence (LabeledTransition Q α d))
      (hvec : ∀ j, (r j).vec = v₁ (r₁ j).vec ((r₁ j).dst ∈ A₁.accept))
      (k : ℕ → ℕ) (hkmono : StrictMono k)
      (hkacc₁ : ∀ i > 0, runState r₁ i ∈ A₁.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ),
      parikhImage (r.extract (k m) (k (m + 1))) =
        Fin.append (Fin.append (parikhImage (r₁.extract (k m) (k (m + 1)))) 0) e₀ := by
    intro r₁ w hr₁ r hvec k hkmono hkacc₁ m
    ext c
    rw [parikhImage_apply, list_sum_map_eq_sum_fin]
    have hlen_r : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
    have hlen_r₁ : (r₁.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
    · rw [Fin.append_left]
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
      · rw [Fin.append_left, parikhImage_apply, list_sum_map_eq_sum_fin]
        refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs, get_extract hs, hvec (k m + s.val)]
        simp [v₁, Fin.append_left]
      · rw [Fin.append_right]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₁, Fin.append_left, Fin.append_right]
    · rw [Fin.append_right]
      fin_cases j
      · simp only [e₀]
        refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hbit_sum hr₁ hkmono hkacc₁ m hlen_r)
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₁, Fin.append_right]
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₁, Fin.append_right]
  have hseg_v₂ : ∀ (r₂ : ωSequence (LabeledTransition Q₂ α d₂)) (w : ωSequence α)
      (hr₂ : OmegaRun A₂.transitions A₂.init w r₂)
      (r : ωSequence (LabeledTransition Q α d))
      (hvec : ∀ j, (r j).vec = v₂ (r₂ j).vec ((r₂ j).dst ∈ A₂.accept))
      (k : ℕ → ℕ) (hkmono : StrictMono k)
      (hkacc₂ : ∀ i > 0, runState r₂ i ∈ A₂.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ),
      parikhImage (r.extract (k m) (k (m + 1))) =
        Fin.append (Fin.append 0 (parikhImage (r₂.extract (k m) (k (m + 1))))) e₁ := by
    intro r₂ w hr₂ r hvec k hkmono hkacc₂ m
    ext c
    rw [parikhImage_apply, list_sum_map_eq_sum_fin]
    have hlen_r : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
    have hlen_r₂ : (r₂.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
    · rw [Fin.append_left]
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
      · rw [Fin.append_left]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₂, Fin.append_left]
      · rw [Fin.append_right, parikhImage_apply, list_sum_map_eq_sum_fin]
        refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs, get_extract hs, hvec (k m + s.val)]
        simp [v₂, Fin.append_left, Fin.append_right]
    · rw [Fin.append_right]
      fin_cases j
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₂, Fin.append_right]
      · simp only [e₁]
        refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hbit_sum hr₂ hkmono hkacc₂ m hlen_r)
        rw [get_extract (by omega), hvec (k m + s.val)]
        simp [v₂, Fin.append_right]
  have hacc_inl : ∀ q₁ : Q₁, some (Sum.inl q₁) ∈ acc ↔ q₁ ∈ A₁.accept := by
    intro q₁; constructor
    · rintro (⟨q, hq, heq⟩ | ⟨_, _, heq⟩)
      · exact (Sum.inl.inj (Option.some.inj heq)) ▸ hq
      · cases heq
    · intro h; exact Or.inl ⟨q₁, h, rfl⟩
  have hacc_inr : ∀ q₂ : Q₂, some (Sum.inr q₂) ∈ acc ↔ q₂ ∈ A₂.accept := by
    intro q₂; constructor
    · rintro (⟨_, _, heq⟩ | ⟨q, hq, heq⟩)
      · cases heq
      · exact (Sum.inr.inj (Option.some.inj heq)) ▸ hq
    · intro h; exact Or.inr ⟨q₂, h, rfl⟩
  have hlang : A.spbaLanguage = A₁.spbaLanguage ⊔ A₂.spbaLanguage := by
    apply ωLanguage.mem_ext
    intro w
    change w ∈ A.spbaLanguage ↔ w ∈ A₁.spbaLanguage ∨ w ∈ A₂.spbaLanguage
    rw [ParikhAutomaton.mem_spbaLanguage_iff, ParikhAutomaton.mem_spbaLanguage_iff,
      ParikhAutomaton.mem_spbaLanguage_iff]
    simp_rw [ParikhAutomaton.spbaAccepts_iff]
    constructor
    · rintro ⟨r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
      have h0mem := hrun.mem 0
      have h0src : (r 0).src = none := hrun.init
      rcases h0mem with ((⟨t₀, _, hteq⟩ | ⟨t₀, _, hteq⟩) | ⟨t₀, ⟨ht₀, hsrc₀⟩, hteq⟩) |
        ⟨t₀, ⟨ht₀, hsrc₀⟩, hteq⟩
      · rw [← hteq] at h0src; cases h0src
      · rw [← hteq] at h0src; cases h0src
      · left
        have hstep : ∀ n, ∃ t ∈ A₁.transitions,
            (n = 0 → t.src = A₁.init ∧ r 0 = init₁ t) ∧ (n ≠ 0 → r n = tr₁ t) := by
          intro n
          induction n with
          | zero =>
            exact ⟨t₀, ht₀, ⟨fun _ ↦ ⟨hsrc₀, hteq.symm⟩, fun h ↦ (h rfl).elim⟩⟩
          | succ n ih =>
            rcases ih with ⟨tp, _, htp0, htpn⟩
            have hdst_p : (r n).dst = some (Sum.inl tp.dst) := by
              by_cases hn : n = 0
              · subst hn; rw [(htp0 rfl).2]
              · rw [htpn hn]
            have hsrc_s : (r (n + 1)).src = some (Sum.inl tp.dst) :=
              (hrun.chain n).symm.trans hdst_p
            rcases hrun.mem (n + 1) with
              ((⟨t, ht, heq⟩ | ⟨t, _, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
            · exact ⟨t, ht, ⟨fun h ↦ (Nat.succ_ne_zero _ h).elim, fun _ ↦ heq.symm⟩⟩
            · rw [← heq] at hsrc_s; cases hsrc_s
            · rw [← heq] at hsrc_s; cases hsrc_s
            · rw [← heq] at hsrc_s; cases hsrc_s
        let r₁ : ωSequence (LabeledTransition Q₁ α d₁) :=
          ⟨fun n ↦ Classical.choose (hstep n)⟩
        have hr₁_mem : ∀ n, r₁ n ∈ A₁.transitions :=
          fun n ↦ (Classical.choose_spec (hstep n)).1
        have hr₁_0 : (r₁ 0).src = A₁.init ∧ r 0 = init₁ (r₁ 0) :=
          (Classical.choose_spec (hstep 0)).2.1 rfl
        have hr₁_succ : ∀ n, r (n + 1) = tr₁ (r₁ (n + 1)) :=
          fun n ↦ (Classical.choose_spec (hstep (n + 1))).2.2 (Nat.succ_ne_zero n)
        have hvec₁ : ∀ j, (r j).vec = v₁ (r₁ j).vec ((r₁ j).dst ∈ A₁.accept) := by
          intro j; cases j with
          | zero => rw [hr₁_0.2]
          | succ j => rw [hr₁_succ j]
        have hr₁_run : OmegaRun A₁.transitions A₁.init w r₁ := by
          refine ⟨hr₁_0.1, fun n ↦ ?_, fun n ↦ ?_, hr₁_mem⟩
          · have hc := hrun.chain n
            cases n with
            | zero =>
              rw [hr₁_0.2, hr₁_succ 0] at hc
              exact Sum.inl.inj (Option.some.inj hc)
            | succ n =>
              rw [hr₁_succ n, hr₁_succ (n + 1)] at hc
              exact Sum.inl.inj (Option.some.inj hc)
          · cases n with
            | zero => have := hrun.sym 0; rw [hr₁_0.2] at this; exact this
            | succ n => have := hrun.sym (n + 1); rw [hr₁_succ n] at this; exact this
        have hkacc₁ : ∀ i > 0, runState r₁ i ∈ A₁.accept ↔ ∃ m, i = k (m + 1) := by
          intro i hi
          cases i with
          | zero => omega
          | succ i =>
            rw [← hkacc (i + 1) hi, runState_apply, runState_apply, hr₁_succ i]
            exact (hacc_inl _).symm
        refine ⟨r₁, hr₁_run, k, hk0, hkmono, hkacc₁, fun m ↦ ?_⟩
        have hpi_m := hkpi m
        rw [hseg_v₁ r₁ w hr₁_run r hvec₁ k hkmono hkacc₁ m] at hpi_m
        rcases hpi_m with hC₁m | hC₂m
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₁m
          exact hC₁m.1.1
        · rw [fin_append_mem_setVecConcat_iff] at hC₂m
          have h01 := congrFun hC₂m.2 0
          simp [e₀, e₁] at h01
      · right
        have hstep : ∀ n, ∃ t ∈ A₂.transitions,
            (n = 0 → t.src = A₂.init ∧ r 0 = init₂ t) ∧ (n ≠ 0 → r n = tr₂ t) := by
          intro n
          induction n with
          | zero =>
            exact ⟨t₀, ht₀, ⟨fun _ ↦ ⟨hsrc₀, hteq.symm⟩, fun h ↦ (h rfl).elim⟩⟩
          | succ n ih =>
            rcases ih with ⟨tp, _, htp0, htpn⟩
            have hdst_p : (r n).dst = some (Sum.inr tp.dst) := by
              by_cases hn : n = 0
              · subst hn; rw [(htp0 rfl).2]
              · rw [htpn hn]
            have hsrc_s : (r (n + 1)).src = some (Sum.inr tp.dst) :=
              (hrun.chain n).symm.trans hdst_p
            rcases hrun.mem (n + 1) with
              ((⟨t, _, heq⟩ | ⟨t, ht, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
            · rw [← heq] at hsrc_s; cases hsrc_s
            · exact ⟨t, ht, ⟨fun h ↦ (Nat.succ_ne_zero _ h).elim, fun _ ↦ heq.symm⟩⟩
            · rw [← heq] at hsrc_s; cases hsrc_s
            · rw [← heq] at hsrc_s; cases hsrc_s
        let r₂ : ωSequence (LabeledTransition Q₂ α d₂) :=
          ⟨fun n ↦ Classical.choose (hstep n)⟩
        have hr₂_mem : ∀ n, r₂ n ∈ A₂.transitions :=
          fun n ↦ (Classical.choose_spec (hstep n)).1
        have hr₂_0 : (r₂ 0).src = A₂.init ∧ r 0 = init₂ (r₂ 0) :=
          (Classical.choose_spec (hstep 0)).2.1 rfl
        have hr₂_succ : ∀ n, r (n + 1) = tr₂ (r₂ (n + 1)) :=
          fun n ↦ (Classical.choose_spec (hstep (n + 1))).2.2 (Nat.succ_ne_zero n)
        have hvec₂ : ∀ j, (r j).vec = v₂ (r₂ j).vec ((r₂ j).dst ∈ A₂.accept) := by
          intro j; cases j with
          | zero => rw [hr₂_0.2]
          | succ j => rw [hr₂_succ j]
        have hr₂_run : OmegaRun A₂.transitions A₂.init w r₂ := by
          refine ⟨hr₂_0.1, fun n ↦ ?_, fun n ↦ ?_, hr₂_mem⟩
          · have hc := hrun.chain n
            cases n with
            | zero =>
              rw [hr₂_0.2, hr₂_succ 0] at hc
              exact Sum.inr.inj (Option.some.inj hc)
            | succ n =>
              rw [hr₂_succ n, hr₂_succ (n + 1)] at hc
              exact Sum.inr.inj (Option.some.inj hc)
          · cases n with
            | zero => have := hrun.sym 0; rw [hr₂_0.2] at this; exact this
            | succ n => have := hrun.sym (n + 1); rw [hr₂_succ n] at this; exact this
        have hkacc₂ : ∀ i > 0, runState r₂ i ∈ A₂.accept ↔ ∃ m, i = k (m + 1) := by
          intro i hi
          cases i with
          | zero => omega
          | succ i =>
            rw [← hkacc (i + 1) hi, runState_apply, runState_apply, hr₂_succ i]
            exact (hacc_inr _).symm
        refine ⟨r₂, hr₂_run, k, hk0, hkmono, hkacc₂, fun m ↦ ?_⟩
        have hpi_m := hkpi m
        rw [hseg_v₂ r₂ w hr₂_run r hvec₂ k hkmono hkacc₂ m] at hpi_m
        rcases hpi_m with hC₁m | hC₂m
        · rw [fin_append_mem_setVecConcat_iff] at hC₁m
          have h01 := congrFun hC₁m.2 0
          simp [e₀, e₁] at h01
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₂m
          exact hC₂m.1.2
    · rintro (⟨r₁, hr₁, k, hk0, hkmono, hkacc₁, hkpi₁⟩ |
        ⟨r₂, hr₂, k, hk0, hkmono, hkacc₂, hkpi₂⟩)
      · let r : ωSequence (LabeledTransition Q α d) :=
          ⟨fun n ↦ if n = 0 then init₁ (r₁ 0) else tr₁ (r₁ n)⟩
        have hvec₁ : ∀ j, (r j).vec = v₁ (r₁ j).vec ((r₁ j).dst ∈ A₁.accept) := by
          intro j; cases j <;> simp [r, init₁, tr₁]
        have hr_run : OmegaRun A.transitions none w r := by
          refine ⟨by simp [r, init₁], fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
          · cases n with
            | zero => simp [r, init₁, tr₁, hr₁.chain 0]
            | succ n => simp [r, tr₁, hr₁.chain (n + 1)]
          · cases n <;> simp [r, init₁, tr₁, hr₁.sym]
          · cases n with
            | zero =>
              change init₁ (r₁ 0) ∈ Δ
              exact Or.inl (Or.inr ⟨r₁ 0, ⟨hr₁.mem 0, hr₁.init⟩, rfl⟩)
            | succ n =>
              change tr₁ (r₁ (n + 1)) ∈ Δ
              exact Or.inl (Or.inl (Or.inl ⟨r₁ (n + 1), hr₁.mem (n + 1), rfl⟩))
        refine ⟨r, hr_run, k, hk0, hkmono, fun i hi ↦ ?_, fun m ↦ ?_⟩
        · cases i with
          | zero => omega
          | succ i =>
            rw [← hkacc₁ (i + 1) hi, runState_apply, runState_apply]
            exact hacc_inl (r₁ (i + 1)).src
        · rw [hseg_v₁ r₁ w hr₁ r hvec₁ k hkmono hkacc₁ m]
          refine Or.inl ?_
          rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
          exact ⟨⟨hkpi₁ m, rfl⟩, rfl⟩
      · let r : ωSequence (LabeledTransition Q α d) :=
          ⟨fun n ↦ if n = 0 then init₂ (r₂ 0) else tr₂ (r₂ n)⟩
        have hvec₂ : ∀ j, (r j).vec = v₂ (r₂ j).vec ((r₂ j).dst ∈ A₂.accept) := by
          intro j; cases j <;> simp [r, init₂, tr₂]
        have hr_run : OmegaRun A.transitions none w r := by
          refine ⟨by simp [r, init₂], fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
          · cases n with
            | zero => simp [r, init₂, tr₂, hr₂.chain 0]
            | succ n => simp [r, tr₂, hr₂.chain (n + 1)]
          · cases n <;> simp [r, init₂, tr₂, hr₂.sym]
          · cases n with
            | zero =>
              change init₂ (r₂ 0) ∈ Δ
              exact Or.inr ⟨r₂ 0, ⟨hr₂.mem 0, hr₂.init⟩, rfl⟩
            | succ n =>
              change tr₂ (r₂ (n + 1)) ∈ Δ
              exact Or.inl (Or.inl (Or.inr ⟨r₂ (n + 1), hr₂.mem (n + 1), rfl⟩))
        refine ⟨r, hr_run, k, hk0, hkmono, fun i hi ↦ ?_, fun m ↦ ?_⟩
        · cases i with
          | zero => omega
          | succ i =>
            rw [← hkacc₂ (i + 1) hi, runState_apply, runState_apply]
            exact hacc_inr (r₂ (i + 1)).src
        · rw [hseg_v₂ r₂ w hr₂ r hvec₂ k hkmono hkacc₂ m]
          refine Or.inr ?_
          rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
          exact ⟨⟨rfl, hkpi₂ m⟩, rfl⟩
  exact ⟨Q, inferInstance, d, A, huniq, hnl, hlang⟩

/-- Direction `(1) ⇒ (2)` of **Theorem 5.1** (`thm:lpapa`, `main.tex:588-595`), strengthened to
`HasUniqueLeafEntry` (property (a) of Theorem 5.2, `main.tex:684`): every `L ∈ 𝓛_{PA, PA}^ω` is
recognized by an SPBA satisfying `HasUniqueLeafEntry`. -/
theorem hasUniqueLeafEntry_of_isLPAPA {α : Type*} [Inhabited α] {L : ωLanguage α}
    (hL : IsLPAPA L) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.HasUniqueLeafEntry ∧ A.spbaLanguage = L := by
  rw [isLPAPA_iff, isBuchiForm_iff] at hL
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  suffices h : ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.HasUniqueLeafEntry ∧
      (∀ t ∈ A.transitions, t.src = A.init →
        ¬ DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph A.init)) ∧
      A.spbaLanguage = ⨆ i : Fin n, U i * (V i)^ω by
    rcases h with ⟨Q, hQ, d, A, hU', _, hlang⟩
    exact ⟨Q, hQ, d, A, hU', hlang⟩
  induction n with
  | zero =>
    have hbot : (⨆ i : Fin 0, U i * (V i)^ω) = ⊥ := by
      apply ωLanguage.mem_ext; intro w; simp
    rw [hbot]; exact empty_spba_uniqueLeafEntry α
  | succ n ih =>
    have h0 := exists_spba_uniqueLeafEntry_term (hUV 0).1 (hUV 0).2
    have hrest := ih (fun i ↦ U i.succ) (fun i ↦ V i.succ) (fun i ↦ hUV i.succ)
    rcases spba_uniqueLeafEntry_sup h0 hrest with ⟨Q, hQ, d, A, hU', hnl, hlang⟩
    refine ⟨Q, hQ, d, A, hU', hnl, ?_⟩
    rw [hlang]
    apply ωLanguage.mem_ext
    intro w
    change w ∈ U 0 * (V 0)^ω ∨ w ∈ ⨆ i : Fin n, U i.succ * (V i.succ)^ω ↔
      w ∈ ⨆ i : Fin (n + 1), U i * (V i)^ω
    rw [ωLanguage.mem_iSup, ωLanguage.mem_iSup]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      exact Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi

/-- **Theorem 5.1** (`thm:lpapa`, `main.tex:588-595`): An ω-language belongs to `𝓛_{PA, PA}^ω`
if and only if it is recognized by a strong-reset Parikh Büchi automaton whose accepting states
lie only in leaves of its condensation, with at most one accepting state per leaf. -/
theorem lpapa_characterization {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLPAPA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
        A.HasLeafAccepting ∧ A.spbaLanguage = L := by
  constructor
  · intro hL
    rcases hasUniqueLeafEntry_of_isLPAPA hL with ⟨Q, hQ, d, A, hU, hlang⟩
    exact ⟨Q, hQ, d, A, ((ParikhAutomaton.hasUniqueLeafEntry_iff A).mp hU).1, hlang⟩
  · rintro ⟨Q, hQ, d, A, hleaf, rfl⟩
    exact isLPAPA_of_hasLeafAccepting hleaf

/-- **Remark after Theorem 5.2** (`main.tex:684`): Strengthening `HasLeafAccepting` to
`HasUniqueLeafEntry` (property (a) of Theorem 5.2: every leaf SCC entered from outside is
entered solely through its unique accepting state) still characterizes `𝓛_{PA, PA}^ω`. -/
theorem lpapa_characterization_uniqueLeafEntry {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLPAPA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
        A.HasUniqueLeafEntry ∧ A.spbaLanguage = L := by
  constructor
  · exact hasUniqueLeafEntry_of_isLPAPA
  · rintro ⟨Q, hQ, d, A, hU, rfl⟩
    exact isLPAPA_of_hasLeafAccepting ((ParikhAutomaton.hasUniqueLeafEntry_iff A).mp hU).1

end Papers.arxiv_2302_04087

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

public import Papers.arxiv_2302_04087.StrongReset

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 3a): Forward Direction of `𝓛_{Reg, PA}^ω` Characterization (Theorem 5.2)

This module proves direction `(1) ⇒ (2)` (`multiInit_of_isLRegPA`) of the sharp
multi-initial-state characterization of `𝓛_{Reg, PA}^ω` (**Theorem 5.2**, `thm:lregpa`,
`main.tex:672-683`): every $\omega$-language in `𝓛_{Reg, PA}^ω` over a finite inhabited
alphabet is recognized by a multi-initial-state SPBA satisfying `HasUniqueLeafEntryOrInit`
and `HasLeafOnlyNonzeroVec`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Direction `(1) ⇒ (2)` for multi-initial-state SPBAs -/

private theorem empty_multiInit_good (α : Type*) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ (0 : Fin d → ℕ) ∈ A.target ∧
      A.spbaLanguage = ⊥ := by
  let A : MultiInitParikhAutomaton Unit α 1 := {
    init := ∅
    transitions := ∅
    finite_transitions := Set.finite_empty
    accept := ∅
    target := {0}
    semilinear_target := IsSemilinearSet.singleton 0
  }
  refine ⟨Unit, inferInstance, 1, A,
    (MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff A).mpr
      ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim, fun _ h ↦ h.elim⟩,
    (MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff A).mpr (fun _ h ↦ h.elim), rfl, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff]
  simp [A]

/-- Single term `U * V^ω` (`U` regular, `V` Parikh-recognizable) is recognized by a
multi-initial-state SPBA with `HasUniqueLeafEntryOrInit`, `HasLeafOnlyNonzeroVec`, and
`0 ∈ A.target`. -/
private theorem exists_multiInit_term {α : Type*} [Finite α] [Inhabited α] {U V : Language α}
    (hU : U.IsRegular) (hV : IsParikhRecognizable V) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ (0 : Fin d → ℕ) ∈ A.target ∧
      A.spbaLanguage = U * V^ω := by
  classical
  by_cases hbot : U * V^ω = ⊥
  · rw [hbot]; exact empty_multiInit_good α
  · rw [Cslib.Language.IsRegular.iff_dfa] at hU
    rcases hU with ⟨Q₁, hQ₁, ⟨⟨flts, q₀⟩, acc₁⟩, rfl⟩
    rw [isParikhRecognizable_iff] at hV
    rcases hV with ⟨Q₂, hQ₂, d₂, A₂, rfl⟩
    rcases exists_ioNormalized A₂ with
      ⟨Q₂', hQ₂', AIO, hAIO_acc, hAIO_lang, _, hAIO_scc, hAIO_bit, hAIO_tgt⟩
    have hAIO_spba : AIO.spbaLanguage = (A₂.language)^ω :=
      spbaLanguage_of_ioNormalized AIO A₂.language hAIO_acc hAIO_lang hAIO_bit hAIO_tgt
    let d := d₂ + 1
    let lift₁ (p : Q₁) (a : α) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inl p, a, 0, Sum.inl (flts.tr p a)⟩
    let bridge (p : Q₁) (a : α) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inl p, a, 0, Sum.inr AIO.init⟩
    let lift₂ (t : LabeledTransition Q₂' α d) : LabeledTransition (Q₁ ⊕ Q₂') α d :=
      ⟨Sum.inr t.src, t.sym, t.vec, Sum.inr t.dst⟩
    let Δ_raw : Set (LabeledTransition (Q₁ ⊕ Q₂') α d) :=
      (Set.range (fun pa : Q₁ × α ↦ lift₁ pa.1 pa.2)) ∪
      ((fun pa : Q₁ × α ↦ bridge pa.1 pa.2) '' { pa : Q₁ × α | flts.tr pa.1 pa.2 ∈ acc₁ }) ∪
      (lift₂ '' AIO.transitions)
    have hΔ_raw_fin : Δ_raw.Finite :=
      ((Set.finite_range _).union ((Set.toFinite _).image _)).union
        (AIO.finite_transitions.image lift₂)
    let G_raw := transitionsDigraph Δ_raw
    let Qsub := { x : Q₁ ⊕ Q₂' // DigraphReaches G_raw x (Sum.inr AIO.init) }
    have hQsub_fin : Finite Qsub := inferInstance
    let nQ := Nat.card Qsub
    let eQ : Qsub ≃ Fin nQ := Finite.equivFin Qsub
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
            ⟨a, v, Or.inr ⟨_, hmem, rfl⟩⟩))
    have hinr_reach : ∀ q₂ : Q₂', DigraphReaches G_raw (Sum.inr q₂) (Sum.inr AIO.init) := fun q₂ ↦
      hinr_lift_reach
        ((digraphSameSCC_iff _ _ _).mp ((digraphIsSingleSCC_iff _).mp hAIO_scc q₂ AIO.init)).1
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
    let initSet : Set (Fin nQ) :=
      { u | (eQ.symm u).1 = Sum.inl q₀ } ∪ (if q₀ ∈ acc₁ then {eQ acc_sub} else ∅)
    let A : MultiInitParikhAutomaton (Fin nQ) α d := {
      init := initSet
      transitions := Δ'
      finite_transitions := hΔ'_fin
      accept := {eQ acc_sub}
      target := AIO.target ∪ {0}
      semilinear_target := AIO.semilinear_target.union (IsSemilinearSet.singleton 0)
    }
    -- Graph properties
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
          ⟨a, v, (⟨⟨p, a'⟩, hteq⟩ | ⟨⟨p, a'⟩, _, hteq⟩) | ⟨t, _, hteq⟩⟩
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
          (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v, by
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
        rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with ⟨a, v', hmem⟩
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
        rcases hno_back _ _ (hproj_reach huv'.1) ⟨q₂, hq₂⟩ with ⟨q₂', hq₂'⟩
        rcases hno_back _ _ (hproj_reach (digraphReaches_single hvw)) ⟨q₂', hq₂'⟩ with ⟨q₂'', hq₂''⟩
        have hwu_raw : DigraphReaches G_raw (eQ.symm w).1 (eQ.symm u).1 := by
          rw [hq₂'', hq₂]
          exact hinr_lift_reach
            ((digraphSameSCC_iff _ _ _).mp ((digraphIsSingleSCC_iff _).mp hAIO_scc q₂'' q₂)).1
        have hwu : DigraphReaches A.underlyingDigraph w u := by
          have := hlift_reach hwu_raw (eQ.symm w).2 (eQ.symm u).2
          simpa using this
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨digraphReaches_trans huv'.1 (digraphReaches_single hvw), hwu⟩
    have huniq : A.HasUniqueLeafEntryOrInit := by
      rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff]
      refine ⟨fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ _ ↦ ?_,
        fun p a v q hmem hqleaf hne ↦ ?_, fun q hqinit hqleaf ↦ ?_⟩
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
            exact digraphIsLeafSCC_reaches_closed ((hleaf_iff_inr p).mpr ⟨q₂', hp⟩)
              (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A p q).mpr
                ⟨a, v, hmem⟩))
        rcases hp_inl with ⟨q₁, hq₁⟩
        change LabeledTransition.mk (eQ.symm p).1 a v (eQ.symm q).1 ∈ Δ_raw at hmem
        rw [hq₁, hq₂] at hmem
        rcases hmem with (⟨⟨p', a'⟩, hteq⟩ | ⟨⟨p', a'⟩, _, hteq⟩) | ⟨t, _, hteq⟩
        · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
        · simp only [bridge, LabeledTransition.mk.injEq] at hteq
          have hsub : eQ.symm q = acc_sub := Subtype.ext (hq₂.trans hteq.2.2.2.symm)
          change q = eQ acc_sub
          calc q = eQ (eQ.symm q) := (eQ.apply_symm_apply q).symm
            _ = eQ acc_sub := by rw [hsub]
        · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · rcases (hleaf_iff_inr q).mp hqleaf with ⟨q₂, hq₂⟩
        rcases hqinit with hqinl | hqacc
        · change (eQ.symm q).1 = Sum.inl q₀ at hqinl
          rw [hq₂] at hqinl; cases hqinl
        · split_ifs at hqacc with hacc0
          · exact hqacc
          · exact hqacc.elim
    have hleafVec : A.HasLeafOnlyNonzeroVec := by
      rw [MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff]
      intro t ht hne
      have ht_orig : t ∈ A.transitions := ht
      change LabeledTransition.mk (eQ.symm t.src).1 t.sym t.vec (eQ.symm t.dst).1 ∈ Δ_raw at ht
      rcases ht with (⟨⟨p, a⟩, hteq⟩ | ⟨⟨p, a⟩, _, hteq⟩) | ⟨t₀, _, hteq⟩
      · simp only [lift₁, LabeledTransition.mk.injEq] at hteq
        exact (hne hteq.2.2.1.symm).elim
      · simp only [bridge, LabeledTransition.mk.injEq] at hteq
        exact (hne hteq.2.2.1.symm).elim
      · simp only [lift₂, LabeledTransition.mk.injEq] at hteq
        have hsrc_leaf : DigraphIsLeafSCC A.underlyingDigraph
            (digraphToSCC A.underlyingDigraph t.src) :=
          (hleaf_iff_inr t.src).mpr ⟨t₀.src, hteq.1.symm⟩
        refine ⟨hsrc_leaf, digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hsrc_leaf
          (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A t.src t.dst).mpr
            ⟨t.sym, t.vec, ht_orig⟩)))⟩
    -- Helper: lift any suffix of an `A` run starting at `eQ acc_sub` into an SPBA run of `AIO`
    have hsuffix_AIO : ∀ {w' : ωSequence α} {r : ωSequence (LabeledTransition (Fin nQ) α d)}
        (hr : OmegaRun Δ' (eQ acc_sub) w' r) {k : ℕ → ℕ} (hk0 : k 0 = 0) (hkmono : StrictMono k)
        (hkacc : ∀ i > 0, runState r i = eQ acc_sub ↔ ∃ m, i = k (m + 1))
        (hkpi : ∀ m, parikhImage (r.extract (k m) (k (m + 1))) ∈ AIO.target ∪ {0}),
        w' ∈ AIO.spbaLanguage := by
      intro w' r hr k hk0 hkmono hkacc hkpi
      have hpost_lift : ∀ n, ∃ t ∈ AIO.transitions,
          LabeledTransition.mk (eQ.symm (r n).src).1 (r n).sym (r n).vec (eQ.symm (r n).dst).1 =
            lift₂ t := by
        intro n
        have h1 : DigraphReaches A.underlyingDigraph (runState r 0) (runState r n) := by
          rw [A.underlyingDigraph_eq]
          exact (hr.extract_finRunFrom (Nat.zero_le n)).reaches
        have hreach : DigraphReaches G_raw (Sum.inr AIO.init) (eQ.symm (runState r n)).1 := by
          have := hproj_reach h1
          simpa [hr.runState_zero, acc_sub] using this
        rcases hno_back _ _ hreach ⟨AIO.init, rfl⟩ with ⟨q₂, hq₂⟩
        have hmem : LabeledTransition.mk (eQ.symm (r n).src).1 (r n).sym (r n).vec
            (eQ.symm (r n).dst).1 ∈ Δ_raw := hr.mem n
        rw [← runState_apply, hq₂] at hmem
        rcases hmem with (⟨⟨p, a⟩, hteq⟩ | ⟨⟨p, a⟩, _, hteq⟩) | ⟨t, ht, hteq⟩
        · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · exact ⟨t, ht, by rw [← runState_apply, hq₂]; exact hteq.symm⟩
      let r₂ : ωSequence (LabeledTransition Q₂' α d) :=
        ⟨fun n ↦ Classical.choose (hpost_lift n)⟩
      have hr₂_eq : ∀ n, LabeledTransition.mk (eQ.symm (r n).src).1 (r n).sym (r n).vec
          (eQ.symm (r n).dst).1 = lift₂ (r₂ n) := fun n ↦ (Classical.choose_spec (hpost_lift n)).2
      have hr₂_run : OmegaRun AIO.transitions AIO.init w' r₂ := by
        refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (Classical.choose_spec (hpost_lift n)).1⟩
        · have h0 := hr₂_eq 0
          simp only [lift₂, LabeledTransition.mk.injEq] at h0
          rw [hr.init] at h0; simp only [acc_sub, Equiv.symm_apply_apply] at h0
          exact (Sum.inr.inj h0.1).symm
        · have h1 := hr₂_eq n
          have h2 := hr₂_eq (n + 1)
          simp only [lift₂, LabeledTransition.mk.injEq] at h1 h2
          rw [hr.chain n] at h1
          exact Sum.inr.inj (h1.2.2.2.symm.trans h2.1)
        · have h1 := hr₂_eq n
          simp only [lift₂, LabeledTransition.mk.injEq] at h1
          rw [← h1.2.1, hr.sym n]
      rw [ParikhAutomaton.mem_spbaLanguage_iff]
      simp_rw [ParikhAutomaton.spbaAccepts_iff]
      refine ⟨r₂, hr₂_run, k, hk0, hkmono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
      · rw [hAIO_acc]
        change runState r₂ i = AIO.init ↔ _
        rw [← hkacc i hipos]
        have h1 := hr₂_eq i
        simp only [lift₂, LabeledTransition.mk.injEq] at h1
        have hsrc : (eQ.symm (runState r i)).1 = Sum.inr (runState r₂ i) := h1.1
        constructor
        · intro h
          have hsub : eQ.symm (runState r i) = acc_sub := Subtype.ext (hsrc.trans (by rw [h]))
          calc runState r i = eQ (eQ.symm (runState r i)) := (eQ.apply_symm_apply _).symm
            _ = eQ acc_sub := by rw [hsub]
        · intro h
          rw [h] at hsrc; simp only [acc_sub, Equiv.symm_apply_apply] at hsrc
          exact (Sum.inr.inj hsrc).symm
      · have hpi_eq : parikhImage (r.extract (k m) (k (m + 1))) =
            parikhImage (r₂.extract (k m) (k (m + 1))) := by
          ext c
          rw [parikhImage_apply, parikhImage_apply, list_sum_map_eq_sum_fin,
            list_sum_map_eq_sum_fin]
          have hlen1 : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
          have hlen2 : (r₂.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
          refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
          have hs : s.val < k (m + 1) - k m := by omega
          rw [get_extract hs, get_extract hs]
          have h := hr₂_eq (k m + s.val)
          simp only [lift₂, LabeledTransition.mk.injEq] at h
          exact congrFun h.2.2.1 c
        have hmem_m := hkpi m
        rw [hpi_eq] at hmem_m
        rcases hmem_m with htgt | hzero
        · exact htgt
        · exfalso
          have hlt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
          have hlast_dst : (r₂ (k (m + 1) - 1)).dst = AIO.init := by
            have h1 := hr₂_eq (k (m + 1) - 1)
            simp only [lift₂, LabeledTransition.mk.injEq] at h1
            have hch : (r (k (m + 1) - 1)).dst = runState r (k (m + 1)) := by
              rw [hr.chain (k (m + 1) - 1), runState_apply, Nat.sub_add_cancel (by omega)]
            have hst : runState r (k (m + 1)) = eQ acc_sub :=
              (hkacc (k (m + 1)) (by omega)).mpr ⟨m, rfl⟩
            rw [hch, hst] at h1
            simp only [acc_sub, Equiv.symm_apply_apply] at h1
            exact (Sum.inr.inj h1.2.2.2).symm
          have hbit1 : (r₂ (k (m + 1) - 1)).vec (Fin.natAdd d₂ 0) = 1 :=
            (hAIO_bit _ (hr₂_run.mem (k (m + 1) - 1))).1 hlast_dst
          have hsum0 : parikhImage (r₂.extract (k m) (k (m + 1))) (Fin.natAdd d₂ 0) = 0 := by
            rw [hzero]; rfl
          have hlen_ext : (r₂.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
          rw [parikhImage_apply, list_sum_map_eq_sum_fin] at hsum0
          let s₀ : Fin (r₂.extract (k m) (k (m + 1))).length := ⟨k (m + 1) - k m - 1, by omega⟩
          have hle := Finset.single_le_sum (f := fun s : Fin _ ↦
              (r₂.extract (k m) (k (m + 1)))[s.val].vec (Fin.natAdd d₂ 0))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
          have hget : (r₂.extract (k m) (k (m + 1)))[s₀.val] = r₂ (k (m + 1) - 1) := by
            rw [get_extract (by dsimp [s₀]; omega)]
            congr 1; dsimp [s₀]; omega
          rw [hget, hbit1] at hle
          omega
    -- Prove A.spbaLanguage = Acceptor.language ⟨⟨flts, q₀⟩, acc₁⟩ * (A₂.language)^ω
    have hlang : A.spbaLanguage =
        Acceptor.language (DA.FinAcc.mk ⟨flts, q₀⟩ acc₁) * (A₂.language)^ω := by
      rw [← hAIO_spba]
      apply ωLanguage.mem_ext
      intro w
      rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff, ωLanguage.hmul_def, ωLanguage.mem_def]
      simp_rw [MultiInitParikhAutomaton.spbaAccepts_iff]
      constructor
      · rintro ⟨q_init, hq_init, r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
        rcases hq_init with hq_inl | hq_acc
        · -- Starts at `Sum.inl q₀`
          have hk1pos : 0 < k 1 := by have := hkmono (Nat.succ_pos 0); rw [hk0] at this; exact this
          have hst_k1 : runState r (k 1) = eQ acc_sub := (hkacc (k 1) hk1pos).mpr ⟨0, rfl⟩
          have hpre_inl : ∀ i < k 1, ∃ p, (eQ.symm (runState r i)).1 = Sum.inl p := by
            intro i hi
            induction i with
            | zero => rw [hrun.runState_zero]; exact ⟨q₀, hq_inl⟩
            | succ i ih =>
              rcases ih (by omega) with ⟨p, hp⟩
              have hmem : LabeledTransition.mk (eQ.symm (r i).src).1 (r i).sym (r i).vec
                  (eQ.symm (r i).dst).1 ∈ Δ_raw := hrun.mem i
              rw [← runState_apply, hp] at hmem
              rcases hmem with (⟨⟨p', a'⟩, hteq⟩ | ⟨⟨p', a'⟩, _, hteq⟩) | ⟨t, _, hteq⟩
              · simp only [lift₁, LabeledTransition.mk.injEq] at hteq
                exact ⟨flts.tr p' a', by rw [runState_apply, ← hrun.chain i]; exact hteq.2.2.2.symm⟩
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
          -- Track DFA state along `[0, k 1)`
          have hdfa_acc : ∀ m < k 1, ∀ p, (eQ.symm (runState r m)).1 = Sum.inl p →
              flts.mtr p (w.extract m (k 1)) ∈ acc₁ := by
            intro m hmk1
            obtain ⟨len, hlen⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ k 1 by omega)
            induction len generalizing m with
            | zero =>
              intro p hp
              have hm_eq : m + 1 = k 1 := by omega
              have hmem : LabeledTransition.mk (eQ.symm (r m).src).1 (r m).sym (r m).vec
                  (eQ.symm (r m).dst).1 ∈ Δ_raw := hrun.mem m
              have hdst : (eQ.symm (r m).dst).1 = Sum.inr AIO.init := by
                rw [hrun.chain m, hm_eq, ← runState_apply, hst_k1]; simp [acc_sub]
              rw [← runState_apply, hp, hdst] at hmem
              rcases hmem with (⟨⟨p', a'⟩, hteq⟩ | ⟨⟨p', a'⟩, hacc', hteq⟩) | ⟨t, _, hteq⟩
              · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
              · simp only [bridge, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
                rcases hteq with ⟨rfl, hsym, _, _⟩
                have hw_ext : w.extract m (k 1) = [a'] := by
                  rw [← hm_eq, extract_succ_right le_rfl, extract_eq_nil, List.nil_append,
                    ← hrun.sym m, hsym]
                rw [hw_ext]; exact hacc'
              · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
            | succ len ih =>
              intro p hp
              have hm1_lt : m + 1 < k 1 := by omega
              rcases hpre_inl (m + 1) hm1_lt with ⟨p₁, hp₁⟩
              have hmem : LabeledTransition.mk (eQ.symm (r m).src).1 (r m).sym (r m).vec
                  (eQ.symm (r m).dst).1 ∈ Δ_raw := hrun.mem m
              have hdst : (eQ.symm (r m).dst).1 = Sum.inl p₁ := by
                rw [hrun.chain m]; exact hp₁
              rw [← runState_apply, hp, hdst] at hmem
              rcases hmem with (⟨⟨p', a'⟩, hteq⟩ | ⟨⟨p', a'⟩, _, hteq⟩) | ⟨t, _, hteq⟩
              · simp only [lift₁, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
                rcases hteq with ⟨rfl, hsym, _, htr⟩
                have hw_ext : w.extract m (k 1) = a' :: w.extract (m + 1) (k 1) := by
                  refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
                  rw [get_extract (by simpa [length_extract] using hi₁)]
                  cases i with
                  | zero => simp [← hrun.sym m, hsym]
                  | succ i =>
                    simp only [List.getElem_cons_succ]
                    rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
                    congr 1; omega
                rw [hw_ext]
                change flts.mtr (flts.tr p' a') (w.extract (m + 1) (k 1)) ∈ acc₁
                rw [htr]
                exact ih (m + 1) hm1_lt (by omega) p₁ hp₁
              · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.2.2.2
              · simp only [lift₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          have hu_mem : w.extract 0 (k 1) ∈ Acceptor.language (DA.FinAcc.mk ⟨flts, q₀⟩ acc₁) :=
            hdfa_acc 0 hk1pos q₀ (by rw [hrun.runState_zero]; exact hq_inl)
          -- Suffix `fun n ↦ r (k 1 + n)` is an accepting run from `eQ acc_sub`
          let r_suf : ωSequence (LabeledTransition (Fin nQ) α d) := ⟨fun n ↦ r (k 1 + n)⟩
          have hr_suf : OmegaRun Δ' (eQ acc_sub) (w.drop (k 1)) r_suf := by
            refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ hrun.mem (k 1 + n)⟩
            · change (r (k 1 + 0)).src = eQ acc_sub
              rw [Nat.add_zero, ← runState_apply, hst_k1]
            · change (r (k 1 + n)).dst = (r (k 1 + (n + 1))).src
              rw [← Nat.add_assoc]; exact hrun.chain (k 1 + n)
            · change (r (k 1 + n)).sym = (w.drop (k 1)) n
              simpa [ωSequence.drop, Nat.add_comm] using hrun.sym (k 1 + n)
          let k₂ : ℕ → ℕ := fun m ↦ k (m + 1) - k 1
          have hk₂mono : StrictMono k₂ := by
            intro a b hab
            have h1 : k 1 ≤ k (a + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le a))
            have h2 : k (a + 1) < k (b + 1) := hkmono (Nat.succ_lt_succ hab)
            dsimp [k₂]; omega
          have hz_mem : w.drop (k 1) ∈ AIO.spbaLanguage := by
            refine hsuffix_AIO hr_suf (k := k₂) (Nat.sub_self _) hk₂mono
              (fun i hi ↦ ?_) (fun m ↦ ?_)
            · change runState r (k 1 + i) ∈ A.accept ↔ _
              rw [hkacc (k 1 + i) (by omega)]
              constructor
              · rintro ⟨m, hm⟩
                cases m with
                | zero => simp at hm; omega
                | succ m => exact ⟨m, by dsimp [k₂]; omega⟩
              · rintro ⟨m, hm⟩
                have h1 : k 1 ≤ k (m + 2) :=
                  hkmono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
                refine ⟨m + 1, ?_⟩; dsimp [k₂] at hm; omega
            · have h1 : k 1 ≤ k (m + 1) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
              have h2 : k 1 ≤ k (m + 2) := hkmono.monotone (Nat.succ_le_succ (Nat.zero_le (m + 1)))
              have hlt : k (m + 1) < k (m + 2) := hkmono (Nat.lt_succ_self (m + 1))
              have hext : r_suf.extract (k₂ m) (k₂ (m + 1)) =
                  r.extract (k (m + 1)) (k (m + 2)) := by
                have hlen_eq : k₂ (m + 1) - k₂ m = k (m + 2) - k (m + 1) := by
                  change k (m + 2) - k 1 - (k (m + 1) - k 1) = k (m + 2) - k (m + 1); omega
                refine List.ext_getElem (by simp [length_extract, hlen_eq]) fun i hi₁ hi₂ ↦ ?_
                rw [get_extract (by simpa [length_extract] using hi₁),
                  get_extract (by simpa [length_extract] using hi₂)]
                change r (k 1 + (k₂ m + i)) = r (k (m + 1) + i)
                congr 1; dsimp [k₂]; omega
              rw [hext]
              exact hkpi (m + 1)
          exact ⟨w.extract 0 (k 1), hu_mem, w.drop (k 1), hz_mem, ωSequence.append_extract_drop⟩
        · -- Starts at `eQ acc_sub` (so `q₀ ∈ acc₁`, hence `[] ∈ U`)
          split_ifs at hq_acc with hacc0
          · have hq_eq : q_init = eQ acc_sub := hq_acc
            subst hq_eq
            have hz_mem : w ∈ AIO.spbaLanguage := hsuffix_AIO hrun hk0 hkmono hkacc hkpi
            exact ⟨[], hacc0, w, hz_mem, by simp⟩
          · exact hq_acc.elim
      · rintro ⟨u, hu, z, hz, rfl⟩
        change z ∈ AIO.spbaLanguage at hz
        rw [ParikhAutomaton.mem_spbaLanguage_iff] at hz
        simp_rw [ParikhAutomaton.spbaAccepts_iff] at hz
        rcases hz with ⟨r₂, hr₂, k₂, hk₂0, hk₂mono, hk₂acc, hk₂pi⟩
        let toQ₂ (q₂ : Q₂') : Fin nQ := eQ ⟨Sum.inr q₂, hinr_reach q₂⟩
        let r₂' : ωSequence (LabeledTransition (Fin nQ) α d) :=
          ⟨fun n ↦ ⟨toQ₂ (r₂ n).src, (r₂ n).sym, (r₂ n).vec, toQ₂ (r₂ n).dst⟩⟩
        have hr₂' : OmegaRun Δ' (eQ acc_sub) z r₂' := by
          refine ⟨?_, fun n ↦ ?_, fun n ↦ hr₂.sym n, fun n ↦ ?_⟩
          · change toQ₂ (r₂ 0).src = eQ acc_sub; rw [hr₂.init]
          · change toQ₂ (r₂ n).dst = toQ₂ (r₂ (n + 1)).src; rw [hr₂.chain n]
          · change LabeledTransition.mk (eQ.symm (toQ₂ (r₂ n).src)).1 (r₂ n).sym
                (r₂ n).vec (eQ.symm (toQ₂ (r₂ n).dst)).1 ∈ Δ_raw
            simp only [toQ₂, Equiv.symm_apply_apply]
            exact Or.inr ⟨r₂ n, hr₂.mem n, rfl⟩
        have hiff_to : ∀ q₂, toQ₂ q₂ = eQ acc_sub ↔ q₂ = AIO.init := by
          intro q₂; constructor
          · intro h
            have := congrArg (fun x ↦ (eQ.symm x).1) h
            simp only [toQ₂, acc_sub, Equiv.symm_apply_apply] at this
            exact Sum.inr.inj this
          · intro h; rw [h]
        have hpi_r₂' : ∀ a b, parikhImage (r₂'.extract a b) = parikhImage (r₂.extract a b) := by
          intro a b
          ext c
          rw [parikhImage_apply, parikhImage_apply, list_sum_map_eq_sum_fin,
            list_sum_map_eq_sum_fin]
          have hl1 : (r₂'.extract a b).length = b - a := length_extract
          have hl2 : (r₂.extract a b).length = b - a := length_extract
          refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun x _ y _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun y _ ↦ ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
          have hs : s.val < b - a := by omega
          rw [get_extract hs, get_extract hs]; rfl
        by_cases hu0 : u = []
        · subst hu0
          have hacc0 : q₀ ∈ acc₁ := hu
          refine ⟨eQ acc_sub, Or.inr (by simp [hacc0]), r₂', by simpa using hr₂',
            k₂, hk₂0, hk₂mono, fun i hipos ↦ ?_, fun m ↦ ?_⟩
          · change toQ₂ (runState r₂ i) = eQ acc_sub ↔ _
            rw [hiff_to]
            have hacc₂ := hk₂acc i hipos
            rw [hAIO_acc] at hacc₂
            exact hacc₂
          · rw [hpi_r₂']; exact Or.inl (hk₂pi m)
        · -- `u ≠ []`: build `0`-vector DFA run ending with `bridge`
          have hlift_dfa : ∀ {p : Q₁} {w' : List α}, flts.mtr p w' ∈ acc₁ → w' ≠ [] →
              ∃ tsR, FinRunFrom Δ_raw (Sum.inl p) (Sum.inr AIO.init) w' tsR ∧
                parikhImage tsR = 0 ∧
                ∀ (i : ℕ) (hi : i < tsR.length),
                  tsR[i].dst = Sum.inr AIO.init ↔ i = tsR.length - 1 := by
            intro p w'
            induction w' generalizing p with
            | nil => intro _ hne; exact (hne rfl).elim
            | cons a w₁ ih =>
              intro hacc _
              cases w₁ with
              | nil =>
                refine ⟨[bridge p a],
                  FinRunFrom.cons (Or.inl (Or.inr ⟨(p, a), hacc, rfl⟩)) (FinRunFrom.nil _),
                  by simp [bridge], fun i hi ↦ by
                    have hi0 : i = 0 := by simp at hi; omega
                    subst hi0; simp [bridge]⟩
              | cons b w₂ =>
                rcases ih hacc (List.cons_ne_nil b w₂) with ⟨tsR, hrunR, hpiR, huniqR⟩
                refine ⟨lift₁ p a :: tsR,
                  FinRunFrom.cons (Or.inl (Or.inl ⟨(p, a), rfl⟩)) hrunR,
                  by rw [parikhImage_cons, hpiR]; simp [lift₁], fun i hi ↦ ?_⟩
                cases i with
                | zero =>
                  have hposR : 0 < tsR.length := by rw [hrunR.length_eq]; simp
                  simp [lift₁, show 0 ≠ tsR.length by omega]
                | succ i =>
                  have hi' : i < tsR.length := by simpa using hi
                  have hposR : 0 < tsR.length := by omega
                  simpa [Nat.add_sub_cancel, show i = tsR.length - 1 ↔ i + 1 = tsR.length by omega]
                    using huniqR i hi'
          rcases hlift_dfa hu hu0 with ⟨tsR, hrunR, hpiR, huniqR⟩
          have hinit_reach : DigraphReaches G_raw (Sum.inl q₀) (Sum.inr AIO.init) := hrunR.reaches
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
          let r := ts₁' ++ω r₂'
          have hr : OmegaRun Δ' (eQ ⟨Sum.inl q₀, hinit_reach⟩) (u ++ω z) r :=
            hrun₁'.prepend_omegaRun hr₂'
          have hlen_pos : 0 < ts₁'.length := by
            rw [hrun₁'.length_eq]; exact List.length_pos_of_ne_nil hu0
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
          refine ⟨eQ ⟨Sum.inl q₀, hinit_reach⟩, Or.inl (by simp), r, hr, k, rfl, hkmono,
            fun i hipos ↦ ?_, fun m ↦ ?_⟩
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
            · have hget : r i = r₂' (i - ts₁'.length) :=
                ωSequence.get_append_right' (xl := ts₁') (xs := r₂') (by omega)
              rw [runState_apply, hget]
              change toQ₂ (runState r₂ (i - ts₁'.length)) = eQ acc_sub ↔ _
              rw [hiff_to]
              have hacc₂ := hk₂acc (i - ts₁'.length) (by omega)
              rw [hAIO_acc] at hacc₂
              change runState r₂ (i - ts₁'.length) = AIO.init ↔ _ at hacc₂
              rw [hacc₂]
              constructor
              · rintro ⟨m, hm⟩; exact ⟨m + 1, by simp [k]; omega⟩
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
              exact Or.inr rfl
            | succ m =>
              simp only [k]
              have hext : r.extract (ts₁'.length + k₂ m) (ts₁'.length + k₂ (m + 1)) =
                  r₂'.extract (k₂ m) (k₂ (m + 1)) := by
                rw [extract_append_right_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
              rw [hext, hpi_r₂']
              exact Or.inl (hk₂pi m)
    exact ⟨Fin nQ, inferInstance, d, A, huniq, hleafVec, Or.inr rfl, hlang⟩

/-- Disjoint union of two multi-initial-state SPBAs preserving `HasUniqueLeafEntryOrInit`,
`HasLeafOnlyNonzeroVec`, and `0 ∈ target`, tagging leaf-internal accepting transitions so
every leaf segment identifies its component while non-leaf segments remain zero-valued. -/
private theorem multiInit_sup {α : Type*} {L₁ L₂ : ωLanguage α}
    (h₁ : ∃ (Q₁ : Type) (_ : Finite Q₁) (d₁ : ℕ) (A₁ : MultiInitParikhAutomaton Q₁ α d₁),
      A₁.HasUniqueLeafEntryOrInit ∧ A₁.HasLeafOnlyNonzeroVec ∧ (0 : Fin d₁ → ℕ) ∈ A₁.target ∧
      A₁.spbaLanguage = L₁)
    (h₂ : ∃ (Q₂ : Type) (_ : Finite Q₂) (d₂ : ℕ) (A₂ : MultiInitParikhAutomaton Q₂ α d₂),
      A₂.HasUniqueLeafEntryOrInit ∧ A₂.HasLeafOnlyNonzeroVec ∧ (0 : Fin d₂ → ℕ) ∈ A₂.target ∧
      A₂.spbaLanguage = L₂) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ (0 : Fin d → ℕ) ∈ A.target ∧
      A.spbaLanguage = L₁ ⊔ L₂ := by
  classical
  rcases h₁ with ⟨Q₁, hQ₁, d₁, A₁, hU₁, hLV₁, h0₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, d₂, A₂, hU₂, hLV₂, h0₂, rfl⟩
  let Q := Q₁ ⊕ Q₂
  let d := d₁ + d₂ + 2
  let isLeaf₁ (q : Q₁) : Prop :=
    DigraphIsLeafSCC A₁.underlyingDigraph (digraphToSCC A₁.underlyingDigraph q)
  let isLeaf₂ (q : Q₂) : Prop :=
    DigraphIsLeafSCC A₂.underlyingDigraph (digraphToSCC A₂.underlyingDigraph q)
  let v₁ (t : LabeledTransition Q₁ α d₁) : Fin d → ℕ :=
    if isLeaf₁ t.src then
      Fin.append (Fin.append t.vec (0 : Fin d₂ → ℕ))
        (fun i : Fin 2 ↦ if i = 0 ∧ t.dst ∈ A₁.accept then 1 else 0)
    else 0
  let v₂ (t : LabeledTransition Q₂ α d₂) : Fin d → ℕ :=
    if isLeaf₂ t.src then
      Fin.append (Fin.append (0 : Fin d₁ → ℕ) t.vec)
        (fun i : Fin 2 ↦ if i = 1 ∧ t.dst ∈ A₂.accept then 1 else 0)
    else 0
  let tr₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition Q α d :=
    ⟨Sum.inl t.src, t.sym, v₁ t, Sum.inl t.dst⟩
  let tr₂ (t : LabeledTransition Q₂ α d₂) : LabeledTransition Q α d :=
    ⟨Sum.inr t.src, t.sym, v₂ t, Sum.inr t.dst⟩
  let Δ : Set (LabeledTransition Q α d) := (tr₁ '' A₁.transitions) ∪ (tr₂ '' A₂.transitions)
  let e₀ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℕ := fun i ↦ if i = 1 then 1 else 0
  let C₁ : Set (Fin d → ℕ) := setVecConcat (setVecConcat A₁.target {0}) {e₀}
  let C₂ : Set (Fin d → ℕ) := setVecConcat (setVecConcat {0} A₂.target) {e₁}
  let A : MultiInitParikhAutomaton Q α d := {
    init := Sum.inl '' A₁.init ∪ Sum.inr '' A₂.init
    transitions := Δ
    finite_transitions := (A₁.finite_transitions.image tr₁).union (A₂.finite_transitions.image tr₂)
    accept := Sum.inl '' A₁.accept ∪ Sum.inr '' A₂.accept
    target := {0} ∪ C₁ ∪ C₂
    semilinear_target :=
      ((IsSemilinearSet.singleton 0).union
        (isSemilinearSet_setVecConcat
          (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
          (IsSemilinearSet.singleton e₀))).union
        (isSemilinearSet_setVecConcat
          (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) A₂.semilinear_target)
          (IsSemilinearSet.singleton e₁))
  }
  have hreach_inl : ∀ q₁ : Q₁, ∀ y : Q,
      DigraphReaches A.underlyingDigraph (Sum.inl q₁) y ↔
        ∃ q₁', y = Sum.inl q₁' ∧ DigraphReaches A₁.underlyingDigraph q₁ q₁' := by
    intro q₁ y; constructor
    · intro h; rw [digraphReaches_iff] at h
      generalize hx : (Sum.inl q₁ : Q) = x at h
      induction h with
      | refl => exact ⟨q₁, hx.symm, digraphReaches_refl _ _⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨q₁', rfl, hr⟩
        rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with
          ⟨a, v, ⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩⟩
        · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
          have hs : t.src = q₁' := Sum.inl.inj hteq.1
          rw [← hteq.2.2.2]
          exact ⟨t.dst, rfl, digraphReaches_trans hr
            (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A₁ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ ht⟩))⟩
        · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
    · rintro ⟨q₁', rfl, hr⟩; rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A₁ _ _).mp hbc with ⟨a, v, hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₁ ⟨b, a, v, c⟩, Or.inl ⟨⟨b, a, v, c⟩, hmem, rfl⟩⟩))
  have hreach_inr : ∀ q₂ : Q₂, ∀ y : Q,
      DigraphReaches A.underlyingDigraph (Sum.inr q₂) y ↔
        ∃ q₂', y = Sum.inr q₂' ∧ DigraphReaches A₂.underlyingDigraph q₂ q₂' := by
    intro q₂ y; constructor
    · intro h; rw [digraphReaches_iff] at h
      generalize hx : (Sum.inr q₂ : Q) = x at h
      induction h with
      | refl => exact ⟨q₂, hx.symm, digraphReaches_refl _ _⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨q₂', rfl, hr⟩
        rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mp hbc with
          ⟨a, v, ⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩⟩
        · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
        · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
          have hs : t.src = q₂' := Sum.inr.inj hteq.1
          rw [← hteq.2.2.2]
          exact ⟨t.dst, rfl, digraphReaches_trans hr
            (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A₂ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ ht⟩))⟩
    · rintro ⟨q₂', rfl, hr⟩; rw [digraphReaches_iff] at hr
      induction hr with
      | refl => exact digraphReaches_refl _ _
      | @tail b c _ hbc ih =>
        rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A₂ _ _).mp hbc with ⟨a, v, hmem⟩
        exact digraphReaches_trans ih
          (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₂ ⟨b, a, v, c⟩, Or.inr ⟨⟨b, a, v, c⟩, hmem, rfl⟩⟩))
  have hleaf_inl : ∀ q₁ : Q₁,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph (Sum.inl q₁)) ↔
        isLeaf₁ q₁ := by
    intro q₁; dsimp only [isLeaf₁]; rw [digraphIsLeafSCC_mk_iff, digraphIsLeafSCC_mk_iff]
    constructor
    · intro h p r hqp hpr
      have hqp_p := (digraphSameSCC_iff _ _ _).mp hqp
      rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A₁ _ _).mp hpr with ⟨a, v, hmem⟩
      have hqr' := (digraphSameSCC_iff _ _ _).mp
        (h (Sum.inl p) (Sum.inl r)
          ((digraphSameSCC_iff _ _ _).mpr
            ⟨(hreach_inl q₁ _).mpr ⟨p, rfl, hqp_p.1⟩, (hreach_inl p _).mpr ⟨q₁, rfl, hqp_p.2⟩⟩)
          ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₁ ⟨p, a, v, r⟩, Or.inl ⟨⟨p, a, v, r⟩, hmem, rfl⟩⟩))
      rcases (hreach_inl q₁ _).mp hqr'.1 with ⟨r₁, hr₁, h1⟩
      rcases (hreach_inl r _).mp hqr'.2 with ⟨q₁', hq₁', h2⟩
      exact (digraphSameSCC_iff _ _ _).mpr ⟨Sum.inl.inj hr₁.symm ▸ h1, Sum.inl.inj hq₁'.symm ▸ h2⟩
    · intro h v w hqv hvw
      have hqv_p := (digraphSameSCC_iff _ _ _).mp hqv
      rcases (hreach_inl q₁ v).mp hqv_p.1 with ⟨p, rfl, h1⟩
      rcases (hreach_inl p _).mp hqv_p.2 with ⟨q₁', hq', h2⟩
      rcases (hreach_inl p w).mp (digraphReaches_single hvw) with ⟨r, rfl, _⟩
      rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mp hvw with
        ⟨a, v', ⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
        have hs : t.src = p := Sum.inl.inj hteq.1
        have hd : t.dst = r := Sum.inl.inj hteq.2.2.2
        have hsame := (digraphSameSCC_iff _ _ _).mp
          (h p r ((digraphSameSCC_iff _ _ _).mpr ⟨h1, Sum.inl.inj hq'.symm ▸ h2⟩)
            ((MultiInitParikhAutomaton.underlyingDigraph_adj A₁ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ hd ▸ ht⟩))
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inl q₁ _).mpr ⟨r, rfl, hsame.1⟩, (hreach_inl r _).mpr ⟨q₁, rfl, hsame.2⟩⟩
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  have hleaf_inr : ∀ q₂ : Q₂,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph (Sum.inr q₂)) ↔
        isLeaf₂ q₂ := by
    intro q₂; dsimp only [isLeaf₂]; rw [digraphIsLeafSCC_mk_iff, digraphIsLeafSCC_mk_iff]
    constructor
    · intro h p r hqp hpr
      have hqp_p := (digraphSameSCC_iff _ _ _).mp hqp
      rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A₂ _ _).mp hpr with ⟨a, v, hmem⟩
      have hqr' := (digraphSameSCC_iff _ _ _).mp
        (h (Sum.inr p) (Sum.inr r)
          ((digraphSameSCC_iff _ _ _).mpr
            ⟨(hreach_inr q₂ _).mpr ⟨p, rfl, hqp_p.1⟩, (hreach_inr p _).mpr ⟨q₂, rfl, hqp_p.2⟩⟩)
          ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
            ⟨a, v₂ ⟨p, a, v, r⟩, Or.inr ⟨⟨p, a, v, r⟩, hmem, rfl⟩⟩))
      rcases (hreach_inr q₂ _).mp hqr'.1 with ⟨r₁, hr₁, h1⟩
      rcases (hreach_inr r _).mp hqr'.2 with ⟨q₂', hq₂', h2⟩
      exact (digraphSameSCC_iff _ _ _).mpr ⟨Sum.inr.inj hr₁.symm ▸ h1, Sum.inr.inj hq₂'.symm ▸ h2⟩
    · intro h v w hqv hvw
      have hqv_p := (digraphSameSCC_iff _ _ _).mp hqv
      rcases (hreach_inr q₂ v).mp hqv_p.1 with ⟨p, rfl, h1⟩
      rcases (hreach_inr p _).mp hqv_p.2 with ⟨q₂', hq', h2⟩
      rcases (hreach_inr p w).mp (digraphReaches_single hvw) with ⟨r, rfl, _⟩
      rcases (MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mp hvw with
        ⟨a, v', ⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
        have hs : t.src = p := Sum.inr.inj hteq.1
        have hd : t.dst = r := Sum.inr.inj hteq.2.2.2
        have hsame := (digraphSameSCC_iff _ _ _).mp
          (h p r ((digraphSameSCC_iff _ _ _).mpr ⟨h1, Sum.inr.inj hq'.symm ▸ h2⟩)
            ((MultiInitParikhAutomaton.underlyingDigraph_adj A₂ _ _).mpr
              ⟨t.sym, t.vec, hs ▸ hd ▸ ht⟩))
        exact (digraphSameSCC_iff _ _ _).mpr
          ⟨(hreach_inr q₂ _).mpr ⟨r, rfl, hsame.1⟩, (hreach_inr r _).mpr ⟨q₂, rfl, hsame.2⟩⟩
  have huniq : A.HasUniqueLeafEntryOrInit := by
    rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff] at hU₁ hU₂ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro f (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩)
      · exact (hleaf_inl q₁).mpr (hU₁.1 q₁ hq₁)
      · exact (hleaf_inr q₂).mpr (hU₂.1 q₂ hq₂)
    · rintro f₁ (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩) f₂ (⟨q₁', hq₁', rfl⟩ | ⟨q₂', hq₂', rfl⟩) hscc
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inl q₁ _).mp hscc.1 with ⟨r₁, hr₁, h1⟩
        rcases (hreach_inl q₁' _).mp hscc.2 with ⟨r₂, hr₂, h2⟩
        rw [hU₁.2.1 q₁ hq₁ q₁' hq₁' (digraphToSCC_eq_iff.mpr ((digraphSameSCC_iff _ _ _).mpr
          ⟨Sum.inl.inj hr₁.symm ▸ h1, Sum.inl.inj hr₂.symm ▸ h2⟩))]
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inl q₁ _).mp hscc.1 with ⟨_, hbad, _⟩; cases hbad
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inr q₂ _).mp hscc.1 with ⟨_, hbad, _⟩; cases hbad
      · rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at hscc
        rcases (hreach_inr q₂ _).mp hscc.1 with ⟨r₁, hr₁, h1⟩
        rcases (hreach_inr q₂' _).mp hscc.2 with ⟨r₂, hr₂, h2⟩
        rw [hU₂.2.1 q₂ hq₂ q₂' hq₂' (digraphToSCC_eq_iff.mpr ((digraphSameSCC_iff _ _ _).mpr
          ⟨Sum.inr.inj hr₁.symm ▸ h1, Sum.inr.inj hr₂.symm ▸ h2⟩))]
    · intro p a v q hmem hqleaf hne
      rcases hmem with ⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have hne₁ : digraphToSCC A₁.underlyingDigraph t.src ≠
            digraphToSCC A₁.underlyingDigraph t.dst := by
          intro heq; apply hne
          rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at heq ⊢
          exact ⟨(hreach_inl _ _).mpr ⟨_, rfl, heq.1⟩, (hreach_inl _ _).mpr ⟨_, rfl, heq.2⟩⟩
        exact Or.inl ⟨t.dst,
          hU₁.2.2.1 t.src t.sym t.vec t.dst ht ((hleaf_inl t.dst).mp hqleaf) hne₁, rfl⟩
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨rfl, _, _, rfl⟩
        have hne₂ : digraphToSCC A₂.underlyingDigraph t.src ≠
            digraphToSCC A₂.underlyingDigraph t.dst := by
          intro heq; apply hne
          rw [digraphToSCC_eq_iff, digraphSameSCC_iff] at heq ⊢
          exact ⟨(hreach_inr _ _).mpr ⟨_, rfl, heq.1⟩, (hreach_inr _ _).mpr ⟨_, rfl, heq.2⟩⟩
        exact Or.inr ⟨t.dst,
          hU₂.2.2.1 t.src t.sym t.vec t.dst ht ((hleaf_inr t.dst).mp hqleaf) hne₂, rfl⟩
    · rintro q (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩) hqleaf
      · exact Or.inl ⟨q₁, hU₁.2.2.2 q₁ hq₁ ((hleaf_inl q₁).mp hqleaf), rfl⟩
      · exact Or.inr ⟨q₂, hU₂.2.2.2 q₂ hq₂ ((hleaf_inr q₂).mp hqleaf), rfl⟩
  have hleafVec : A.HasLeafOnlyNonzeroVec := by
    rw [MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff]
    intro t ht hne
    rcases ht with ⟨t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, rfl⟩
    · have hl : isLeaf₁ t₀.src := by
        by_contra hnl; apply hne; simp [tr₁, v₁, hnl]
      have hsrc : DigraphIsLeafSCC A.underlyingDigraph
          (digraphToSCC A.underlyingDigraph (Sum.inl t₀.src)) := (hleaf_inl _).mpr hl
      exact ⟨hsrc, digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hsrc
        (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
          ⟨t₀.sym, v₁ t₀, Or.inl ⟨t₀, ht₀, rfl⟩⟩)))⟩
    · have hl : isLeaf₂ t₀.src := by
        by_contra hnl; apply hne; simp [tr₂, v₂, hnl]
      have hsrc : DigraphIsLeafSCC A.underlyingDigraph
          (digraphToSCC A.underlyingDigraph (Sum.inr t₀.src)) := (hleaf_inr _).mpr hl
      exact ⟨hsrc, digraphToSCC_eq_iff.mpr (digraphIsLeafSCC_reaches_closed hsrc
        (digraphReaches_single ((MultiInitParikhAutomaton.underlyingDigraph_adj A _ _).mpr
          ⟨t₀.sym, v₂ t₀, Or.inr ⟨t₀, ht₀, rfl⟩⟩)))⟩
  -- Shared segment helper: inside `[k m, k (m + 1))`, either all sources are in a leaf SCC or none
  have hseg_dichotomy : ∀ {Q₀ : Type} {d₀ : ℕ} {A₀ : MultiInitParikhAutomaton Q₀ α d₀}
      (_ : A₀.HasUniqueLeafEntryOrInit) {q₀ : Q₀} {w : ωSequence α}
      {r₀ : ωSequence (LabeledTransition Q₀ α d₀)} (hr₀ : OmegaRun A₀.transitions q₀ w r₀)
      {k : ℕ → ℕ} (hkmono : StrictMono k)
      (_ : ∀ i > 0, runState r₀ i ∈ A₀.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ),
      (∀ s < k (m + 1) - k m, DigraphIsLeafSCC A₀.underlyingDigraph
          (digraphToSCC A₀.underlyingDigraph (r₀ (k m + s)).src)) ∨
      (∀ s < k (m + 1) - k m, ¬ DigraphIsLeafSCC A₀.underlyingDigraph
          (digraphToSCC A₀.underlyingDigraph (r₀ (k m + s)).src)) := by
    intro Q₀ d₀ A₀ hU₀ q₀ w r₀ hr₀ k hkmono hkacc₀ m
    rw [MultiInitParikhAutomaton.hasUniqueLeafEntryOrInit_iff] at hU₀
    by_cases hstart : DigraphIsLeafSCC A₀.underlyingDigraph
        (digraphToSCC A₀.underlyingDigraph (runState r₀ (k m)))
    · left
      intro s _
      have hreach : DigraphReaches A₀.underlyingDigraph (runState r₀ (k m))
          (runState r₀ (k m + s)) := by
        rw [A₀.underlyingDigraph_eq]
        exact (hr₀.extract_finRunFrom (Nat.le_add_right (k m) s)).reaches
      have hsame := digraphIsLeafSCC_reaches_closed hstart hreach
      rw [← runState_apply, ← digraphToSCC_eq_iff.mpr hsame]
      exact hstart
    · right
      intro s hs hleaf_s
      have hlt : k m < k (m + 1) := hkmono (Nat.lt_succ_self m)
      -- Pick least `t ≤ s` with `runState r₀ (k m + t)` in a leaf SCC
      have hex : ∃ t, DigraphIsLeafSCC A₀.underlyingDigraph
          (digraphToSCC A₀.underlyingDigraph (runState r₀ (k m + t))) := ⟨s, hleaf_s⟩
      let t := Nat.find hex
      have ht_leaf : DigraphIsLeafSCC A₀.underlyingDigraph
          (digraphToSCC A₀.underlyingDigraph (runState r₀ (k m + t))) := Nat.find_spec hex
      have ht_le : t ≤ s := Nat.find_min' hex hleaf_s
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, Nat.add_zero] at ht_leaf
        exact hstart ht_leaf
      have hprev_not : ¬ DigraphIsLeafSCC A₀.underlyingDigraph
          (digraphToSCC A₀.underlyingDigraph (runState r₀ (k m + (t - 1)))) :=
        Nat.find_min hex (show t - 1 < t by omega)
      have htr := hr₀.mem (k m + (t - 1))
      have hdst_eq : (r₀ (k m + (t - 1))).dst = runState r₀ (k m + t) := by
        rw [hr₀.chain (k m + (t - 1)), runState_apply, Nat.add_assoc, Nat.sub_add_cancel ht_pos]
      have hsrc_eq : (r₀ (k m + (t - 1))).src = runState r₀ (k m + (t - 1)) := rfl
      have hne_scc : digraphToSCC A₀.underlyingDigraph (r₀ (k m + (t - 1))).src ≠
          digraphToSCC A₀.underlyingDigraph (r₀ (k m + (t - 1))).dst := by
        intro heq; apply hprev_not
        rw [← hsrc_eq, heq, hdst_eq]; exact ht_leaf
      have hacc_t : runState r₀ (k m + t) ∈ A₀.accept := by
        rw [← hdst_eq]
        exact hU₀.2.2.1 _ _ _ _ htr (hdst_eq ▸ ht_leaf) hne_scc
      rcases (hkacc₀ (k m + t) (by omega)).mp hacc_t with ⟨m', hm'⟩
      have hm1 : m < m' + 1 := hkmono.lt_iff_lt.mp (by omega)
      have hm2 : m' + 1 < m + 1 := hkmono.lt_iff_lt.mp (by omega)
      omega
  have hbit_sum : ∀ {Q₀ : Type} {d₀ : ℕ} {A₀ : MultiInitParikhAutomaton Q₀ α d₀}
      {q₀ : Q₀} {r₀ : ωSequence (LabeledTransition Q₀ α d₀)} {w : ωSequence α}
      (hr₀ : OmegaRun A₀.transitions q₀ w r₀) {k : ℕ → ℕ} (hkmono : StrictMono k)
      (_ : ∀ i > 0, runState r₀ i ∈ A₀.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ)
      {n : ℕ} (hn : n = k (m + 1) - k m),
      ∑ s : Fin n, (if (r₀ (k m + s.val)).dst ∈ A₀.accept then (1 : ℕ) else 0) = 1 := by
    intro Q₀ d₀ A₀ q₀ r₀ w hr₀ k hkmono hkacc₀ m n hn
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
  have hpi_iff₁ : ∀ {q₁ : Q₁} {w : ωSequence α} {r₁ : ωSequence (LabeledTransition Q₁ α d₁)}
      (hr₁ : OmegaRun A₁.transitions q₁ w r₁) {r : ωSequence (LabeledTransition Q α d)}
      (hr_eq : ∀ n, r n = tr₁ (r₁ n)) {k : ℕ → ℕ} (hkmono : StrictMono k)
      (hkacc₁ : ∀ i > 0, runState r₁ i ∈ A₁.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ),
      parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target ↔
        parikhImage (r₁.extract (k m) (k (m + 1))) ∈ A₁.target := by
    intro q₁ w r₁ hr₁ r hr_eq k hkmono hkacc₁ m
    rcases hseg_dichotomy hU₁ hr₁ hkmono hkacc₁ m with hall | hnone
    · have hpi_eq : parikhImage (r.extract (k m) (k (m + 1))) =
          Fin.append (Fin.append (parikhImage (r₁.extract (k m) (k (m + 1)))) 0) e₀ := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        have hlr₁ : (r₁.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
        · rw [Fin.append_left]
          refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
          · rw [Fin.append_left, parikhImage_apply, list_sum_map_eq_sum_fin]
            refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, get_extract hs, hr_eq (k m + s.val)]
            simp [tr₁, v₁, isLeaf₁, hall s.val hs, Fin.append_left]
          · rw [Fin.append_right]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₁, v₁, isLeaf₁, hall s.val hs, Fin.append_left, Fin.append_right]
        · rw [Fin.append_right]
          fin_cases j
          · simp only [e₀]
            refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hbit_sum hr₁ hkmono hkacc₁ m hlr)
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₁, v₁, isLeaf₁, hall s.val hs, Fin.append_right]
          · refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₁, v₁, isLeaf₁, hall s.val hs, Fin.append_right]
      rw [hpi_eq]
      constructor
      · rintro ((h0 | hC₁m) | hC₂m)
        · have := congrFun h0 (Fin.natAdd (d₁ + d₂) 0)
          simp [Fin.append_right, e₀] at this
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₁m
          exact hC₁m.1.1
        · rw [fin_append_mem_setVecConcat_iff] at hC₂m
          have := congrFun hC₂m.2 0; simp [e₀, e₁] at this
      · intro hmem
        refine Or.inl (Or.inr ?_)
        rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨hmem, rfl⟩, rfl⟩
    · have hzero_r : parikhImage (r.extract (k m) (k (m + 1))) = 0 := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs, hr_eq (k m + s.val)]
        simp [tr₁, v₁, isLeaf₁, hnone s.val hs]
      have hzero_r₁ : parikhImage (r₁.extract (k m) (k (m + 1))) = 0 := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr₁ : (r₁.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs]
        have hv0 : (r₁ (k m + s.val)).vec = 0 := by
          by_contra hne
          exact hnone s.val hs
            (((MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff A₁).mp hLV₁ _
              (hr₁.mem (k m + s.val)) hne).1)
        simp [hv0]
      rw [hzero_r, hzero_r₁]
      exact ⟨fun _ ↦ h0₁, fun _ ↦ Or.inl (Or.inl rfl)⟩
  have hpi_iff₂ : ∀ {q₂ : Q₂} {w : ωSequence α} {r₂ : ωSequence (LabeledTransition Q₂ α d₂)}
      (hr₂ : OmegaRun A₂.transitions q₂ w r₂) {r : ωSequence (LabeledTransition Q α d)}
      (hr_eq : ∀ n, r n = tr₂ (r₂ n)) {k : ℕ → ℕ} (hkmono : StrictMono k)
      (hkacc₂ : ∀ i > 0, runState r₂ i ∈ A₂.accept ↔ ∃ m, i = k (m + 1)) (m : ℕ),
      parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target ↔
        parikhImage (r₂.extract (k m) (k (m + 1))) ∈ A₂.target := by
    intro q₂ w r₂ hr₂ r hr_eq k hkmono hkacc₂ m
    rcases hseg_dichotomy hU₂ hr₂ hkmono hkacc₂ m with hall | hnone
    · have hpi_eq : parikhImage (r.extract (k m) (k (m + 1))) =
          Fin.append (Fin.append 0 (parikhImage (r₂.extract (k m) (k (m + 1))))) e₁ := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        have hlr₂ : (r₂.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
        · rw [Fin.append_left]
          refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
          · rw [Fin.append_left]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₂, v₂, isLeaf₂, hall s.val hs, Fin.append_left]
          · rw [Fin.append_right, parikhImage_apply, list_sum_map_eq_sum_fin]
            refine Finset.sum_bij (fun s _ ↦ ⟨s.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, get_extract hs, hr_eq (k m + s.val)]
            simp [tr₂, v₂, isLeaf₂, hall s.val hs, Fin.append_left, Fin.append_right]
        · rw [Fin.append_right]
          fin_cases j
          · refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₂, v₂, isLeaf₂, hall s.val hs, Fin.append_right]
          · simp only [e₁]
            refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (hbit_sum hr₂ hkmono hkacc₂ m hlr)
            have hs : s.val < k (m + 1) - k m := by omega
            rw [get_extract hs, hr_eq (k m + s.val)]
            simp [tr₂, v₂, isLeaf₂, hall s.val hs, Fin.append_right]
      rw [hpi_eq]
      constructor
      · rintro ((h0 | hC₁m) | hC₂m)
        · have := congrFun h0 (Fin.natAdd (d₁ + d₂) 1)
          simp [Fin.append_right, e₁] at this
        · rw [fin_append_mem_setVecConcat_iff] at hC₁m
          have := congrFun hC₁m.2 0; simp [e₀, e₁] at this
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₂m
          exact hC₂m.1.2
      · intro hmem
        refine Or.inr ?_
        rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨rfl, hmem⟩, rfl⟩
    · have hzero_r : parikhImage (r.extract (k m) (k (m + 1))) = 0 := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr : (r.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs, hr_eq (k m + s.val)]
        simp [tr₂, v₂, isLeaf₂, hnone s.val hs]
      have hzero_r₂ : parikhImage (r₂.extract (k m) (k (m + 1))) = 0 := by
        ext c
        rw [parikhImage_apply, list_sum_map_eq_sum_fin]
        have hlr₂ : (r₂.extract (k m) (k (m + 1))).length = k (m + 1) - k m := length_extract
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs : s.val < k (m + 1) - k m := by omega
        rw [get_extract hs]
        have hv0 : (r₂ (k m + s.val)).vec = 0 := by
          by_contra hne
          exact hnone s.val hs
            (((MultiInitParikhAutomaton.hasLeafOnlyNonzeroVec_iff A₂).mp hLV₂ _
              (hr₂.mem (k m + s.val)) hne).1)
        simp [hv0]
      rw [hzero_r, hzero_r₂]
      exact ⟨fun _ ↦ h0₂, fun _ ↦ Or.inl (Or.inl rfl)⟩
  have hacc_inl : ∀ q₁ : Q₁, Sum.inl q₁ ∈ A.accept ↔ q₁ ∈ A₁.accept := by
    intro q₁; constructor
    · rintro (⟨q, hq, heq⟩ | ⟨_, _, heq⟩)
      · exact (Sum.inl.inj heq) ▸ hq
      · cases heq
    · intro h; exact Or.inl ⟨q₁, h, rfl⟩
  have hacc_inr : ∀ q₂ : Q₂, Sum.inr q₂ ∈ A.accept ↔ q₂ ∈ A₂.accept := by
    intro q₂; constructor
    · rintro (⟨_, _, heq⟩ | ⟨q, hq, heq⟩)
      · cases heq
      · exact (Sum.inr.inj heq) ▸ hq
    · intro h; exact Or.inr ⟨q₂, h, rfl⟩
  have hlang : A.spbaLanguage = A₁.spbaLanguage ⊔ A₂.spbaLanguage := by
    apply ωLanguage.mem_ext
    intro w
    change w ∈ A.spbaLanguage ↔ w ∈ A₁.spbaLanguage ∨ w ∈ A₂.spbaLanguage
    rw [MultiInitParikhAutomaton.mem_spbaLanguage_iff,
      MultiInitParikhAutomaton.mem_spbaLanguage_iff,
      MultiInitParikhAutomaton.mem_spbaLanguage_iff]
    simp_rw [MultiInitParikhAutomaton.spbaAccepts_iff]
    constructor
    · rintro ⟨q₀, hq₀, r, hrun, k, hk0, hkmono, hkacc, hkpi⟩
      rcases hq₀ with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
      · left
        have hstep : ∀ n, ∃ t ∈ A₁.transitions, r n = tr₁ t := by
          intro n
          have hreach : DigraphReaches A.underlyingDigraph (Sum.inl q₁) (runState r n) := by
            rw [A.underlyingDigraph_eq, ← hrun.runState_zero]
            exact (hrun.extract_finRunFrom (Nat.zero_le n)).reaches
          rcases (hreach_inl q₁ _).mp hreach with ⟨p, hp, _⟩
          rcases hrun.mem n with ⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩
          · exact ⟨t, ht, hteq.symm⟩
          · have hsrc : (r n).src = Sum.inl p := hp
            rw [← hteq] at hsrc; cases hsrc
        let r₁ : ωSequence (LabeledTransition Q₁ α d₁) := ⟨fun n ↦ Classical.choose (hstep n)⟩
        have hr₁_eq : ∀ n, r n = tr₁ (r₁ n) := fun n ↦ (Classical.choose_spec (hstep n)).2
        have hr₁_run : OmegaRun A₁.transitions q₁ w r₁ := by
          refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (Classical.choose_spec (hstep n)).1⟩
          · have h0 := hrun.init; rw [hr₁_eq 0] at h0; exact Sum.inl.inj h0
          · have hc := hrun.chain n; rw [hr₁_eq n, hr₁_eq (n + 1)] at hc; exact Sum.inl.inj hc
          · have hs := hrun.sym n; rw [hr₁_eq n] at hs; exact hs
        have hkacc₁ : ∀ i > 0, runState r₁ i ∈ A₁.accept ↔ ∃ m, i = k (m + 1) := by
          intro i hi; rw [← hkacc i hi, runState_apply, runState_apply, hr₁_eq i]
          exact (hacc_inl _).symm
        exact ⟨q₁, hq₁, r₁, hr₁_run, k, hk0, hkmono, hkacc₁,
          fun m ↦ (hpi_iff₁ hr₁_run hr₁_eq hkmono hkacc₁ m).mp (hkpi m)⟩
      · right
        have hstep : ∀ n, ∃ t ∈ A₂.transitions, r n = tr₂ t := by
          intro n
          have hreach : DigraphReaches A.underlyingDigraph (Sum.inr q₂) (runState r n) := by
            rw [A.underlyingDigraph_eq, ← hrun.runState_zero]
            exact (hrun.extract_finRunFrom (Nat.zero_le n)).reaches
          rcases (hreach_inr q₂ _).mp hreach with ⟨p, hp, _⟩
          rcases hrun.mem n with ⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩
          · have hsrc : (r n).src = Sum.inr p := hp
            rw [← hteq] at hsrc; cases hsrc
          · exact ⟨t, ht, hteq.symm⟩
        let r₂ : ωSequence (LabeledTransition Q₂ α d₂) := ⟨fun n ↦ Classical.choose (hstep n)⟩
        have hr₂_eq : ∀ n, r n = tr₂ (r₂ n) := fun n ↦ (Classical.choose_spec (hstep n)).2
        have hr₂_run : OmegaRun A₂.transitions q₂ w r₂ := by
          refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (Classical.choose_spec (hstep n)).1⟩
          · have h0 := hrun.init; rw [hr₂_eq 0] at h0; exact Sum.inr.inj h0
          · have hc := hrun.chain n; rw [hr₂_eq n, hr₂_eq (n + 1)] at hc; exact Sum.inr.inj hc
          · have hs := hrun.sym n; rw [hr₂_eq n] at hs; exact hs
        have hkacc₂ : ∀ i > 0, runState r₂ i ∈ A₂.accept ↔ ∃ m, i = k (m + 1) := by
          intro i hi; rw [← hkacc i hi, runState_apply, runState_apply, hr₂_eq i]
          exact (hacc_inr _).symm
        exact ⟨q₂, hq₂, r₂, hr₂_run, k, hk0, hkmono, hkacc₂,
          fun m ↦ (hpi_iff₂ hr₂_run hr₂_eq hkmono hkacc₂ m).mp (hkpi m)⟩
    · rintro (⟨q₁, hq₁, r₁, hr₁, k, hk0, hkmono, hkacc₁, hkpi₁⟩ |
        ⟨q₂, hq₂, r₂, hr₂, k, hk0, hkmono, hkacc₂, hkpi₂⟩)
      · let r : ωSequence (LabeledTransition Q α d) := ⟨fun n ↦ tr₁ (r₁ n)⟩
        have hr : OmegaRun Δ (Sum.inl q₁) w r :=
          ⟨congrArg Sum.inl hr₁.init, fun n ↦ congrArg Sum.inl (hr₁.chain n),
            fun n ↦ hr₁.sym n, fun n ↦ Or.inl ⟨r₁ n, hr₁.mem n, rfl⟩⟩
        exact ⟨Sum.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, r, hr, k, hk0, hkmono,
          fun i hi ↦ by rw [← hkacc₁ i hi, runState_apply, runState_apply]; exact hacc_inl _,
          fun m ↦ (hpi_iff₁ hr₁ (fun _ ↦ rfl) hkmono hkacc₁ m).mpr (hkpi₁ m)⟩
      · let r : ωSequence (LabeledTransition Q α d) := ⟨fun n ↦ tr₂ (r₂ n)⟩
        have hr : OmegaRun Δ (Sum.inr q₂) w r :=
          ⟨congrArg Sum.inr hr₂.init, fun n ↦ congrArg Sum.inr (hr₂.chain n),
            fun n ↦ hr₂.sym n, fun n ↦ Or.inr ⟨r₂ n, hr₂.mem n, rfl⟩⟩
        exact ⟨Sum.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, r, hr, k, hk0, hkmono,
          fun i hi ↦ by rw [← hkacc₂ i hi, runState_apply, runState_apply]; exact hacc_inr _,
          fun m ↦ (hpi_iff₂ hr₂ (fun _ ↦ rfl) hkmono hkacc₂ m).mpr (hkpi₂ m)⟩
  exact ⟨Q, inferInstance, d, A, huniq, hleafVec, Or.inl (Or.inl rfl), hlang⟩


/-- Direction `(1) ⇒ (2)` of the sharp repair of **Theorem 5.2** (`thm:lregpa`,
`main.tex:672-683`): every ω-language in `𝓛_{Reg, PA}^ω` over a finite inhabited alphabet is
recognized by a multi-initial-state SPBA satisfying `HasUniqueLeafEntryOrInit` and
`HasLeafOnlyNonzeroVec`. -/
theorem multiInit_of_isLRegPA {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLRegPA L) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ A.spbaLanguage = L := by
  rw [isLRegPA_iff, isBuchiForm_iff] at hL
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  suffices h : ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : MultiInitParikhAutomaton Q α d),
      A.HasUniqueLeafEntryOrInit ∧ A.HasLeafOnlyNonzeroVec ∧ (0 : Fin d → ℕ) ∈ A.target ∧
      A.spbaLanguage = ⨆ i : Fin n, U i * (V i)^ω by
    rcases h with ⟨Q, hQ, d, A, hU, hLV, _, hlang⟩
    exact ⟨Q, hQ, d, A, hU, hLV, hlang⟩
  induction n with
  | zero =>
    have hbot : (⨆ i : Fin 0, U i * (V i)^ω) = ⊥ := by
      apply ωLanguage.mem_ext; intro w; simp
    rw [hbot]; exact empty_multiInit_good α
  | succ n ih =>
    have h0 := exists_multiInit_term (hUV 0).1 (hUV 0).2
    have hrest := ih (fun i ↦ U i.succ) (fun i ↦ V i.succ) (fun i ↦ hUV i.succ)
    rcases multiInit_sup h0 hrest with ⟨Q, hQ, d, A, hU, hLV, h0', hlang⟩
    refine ⟨Q, hQ, d, A, hU, hLV, h0', ?_⟩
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

end Papers.arxiv_2302_04087

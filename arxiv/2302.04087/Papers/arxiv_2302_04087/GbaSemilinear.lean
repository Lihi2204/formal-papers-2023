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

public import Papers.arxiv_2302_04087.BasicProps

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Generalized Büchi Automata and Semi-Linear Sets with Infinite Entries

This module establishes the two main auxiliary results of Section 4 of `arXiv:2302.04087`:
- GBA / BA equivalence (`isGBARecognizable_iff_isRegular`) and **Lemma 4.1** (`lem:GTBA-BA`,
  `gtba_iff_omegaRegular`): GTBA and BA have the same expressiveness;
- **Lemma 4.3** (`lem:semi-linear-inf`, `isSemilinearSet_replaceInfSub`) and its exact-infinity
  variant (`isSemilinearSet_replaceInfEq`): replacing `∞`-entries in a semi-linear subset of
  `(ℕ ∪ {∞})^d` by arbitrary natural numbers yields a semi-linear subset of `ℕ^d`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### GBA = BA and Lemma 4.1 (`lem:GTBA-BA`): GTBA = BA -/

private def nextFin {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-- Generalized Büchi automata (with finite acceptance family) have the exact same expressiveness
as Büchi automata (`main.tex:452`). -/
theorem isGBARecognizable_iff_isRegular {α : Type*} (L : ωLanguage α) :
    IsGBARecognizable L ↔ L.IsRegular := by
  classical
  rw [isGBARecognizable_iff]
  constructor
  · rintro ⟨Q, hQfin, A, hFfin, rfl⟩
    by_cases hEmpty : A.acceptSets = ∅
    · let na : NA.Buchi Q α := {
        Tr p a q := ⟨p, a, q⟩ ∈ A.transitions
        start := {A.init}
        accept := Set.univ
      }
      refine ⟨Q, hQfin, na, ?_⟩
      apply ωLanguage.mem_ext
      intro w
      rw [GeneralizedBuchiAutomaton.mem_language_iff]
      change (∃ ss, na.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ (Set.univ : Set Q)) ↔ _
      constructor
      · rintro ⟨ss, hrun, _⟩
        let r : ωSequence (Transition Q α) := ⟨fun n ↦ ⟨ss n, w n, ss (n + 1)⟩⟩
        have hr : UnlabeledOmegaRun A.transitions A.init w r :=
          ⟨hrun.start, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ hrun.trans n⟩
        refine ⟨r, hr, fun F hF ↦ ?_⟩
        rw [hEmpty] at hF
        exact hF.elim
      · rintro ⟨r, hr, _⟩
        let ss : ωSequence Q := ⟨fun n ↦ (r n).src⟩
        have hrun : na.Run w ss := by
          refine ⟨hr.init, fun n ↦ ?_⟩
          change Transition.mk (ss n) (w n) (ss (n + 1)) ∈ A.transitions
          have hEq : Transition.mk (ss n) (w n) (ss (n + 1)) = r n := by
            ext
            · rfl
            · exact (hr.sym n).symm
            · exact (hr.chain n).symm
          rw [hEq]
          exact hr.mem n
        exact ⟨ss, hrun, Filter.Frequently.of_forall fun _ ↦ trivial⟩
    · have hne : hFfin.toFinset.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hEmpty
        ext F
        simp only [mem_empty_iff_false, iff_false]
        intro hF
        have hmem : F ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr hF
        rw [hemp] at hmem
        exact Finset.notMem_empty F hmem
      have hcard_pos : 0 < hFfin.toFinset.card := Finset.card_pos.mpr hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
      let e : Fin (k + 1) ≃ hFfin.toFinset :=
        (finCongr hk.symm).trans hFfin.toFinset.equivFin.symm
      let Ffam : Fin (k + 1) → Set Q := fun i ↦ (e i).1
      have hFfam_mem : ∀ i, Ffam i ∈ A.acceptSets := fun i ↦
        hFfin.mem_toFinset.mp (e i).2
      have hFfam_surj : ∀ F ∈ A.acceptSets, ∃ i, Ffam i = F := by
        intro F hF
        let x : hFfin.toFinset := ⟨F, hFfin.mem_toFinset.mpr hF⟩
        refine ⟨e.symm x, ?_⟩
        simp [Ffam, x]
      let na : NA.Buchi (Q × Fin (k + 1)) α := {
        Tr p a q := ⟨p.1, a, q.1⟩ ∈ A.transitions ∧
          q.2 = if p.1 ∈ Ffam p.2 then nextFin p.2 else p.2
        start := {(A.init, 0)}
        accept := { p | p.2 = 0 ∧ p.1 ∈ Ffam 0 }
      }
      refine ⟨Q × Fin (k + 1), inferInstance, na, ?_⟩
      apply ωLanguage.mem_ext
      intro w
      rw [GeneralizedBuchiAutomaton.mem_language_iff]
      change (∃ ss, na.Run w ss ∧ ∃ᶠ n in atTop, (ss n).2 = 0 ∧ (ss n).1 ∈ Ffam 0) ↔ _
      constructor
      · rintro ⟨ss, hrun, hinf⟩
        let r : ωSequence (Transition Q α) := ⟨fun n ↦ ⟨(ss n).1, w n, (ss (n + 1)).1⟩⟩
        have hinit : (ss 0).1 = A.init := congrArg Prod.fst hrun.start
        have hr : UnlabeledOmegaRun A.transitions A.init w r :=
          ⟨hinit, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ (hrun.trans n).1⟩
        refine ⟨r, hr, fun F hF ↦ ?_⟩
        rcases hFfam_surj F hF with ⟨j, rfl⟩
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          subst hj
          rcases hinf (N + 1) with ⟨m, hm, _, hmF⟩
          cases m with
          | zero => omega
          | succ n => exact ⟨n, by omega, hmF⟩
        · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
          rcases hinf (N + 1) with ⟨M₁, hM₁, hM₁c, hM₁F⟩
          rcases hinf (M₁ + 1) with ⟨M₂, hM₂, hM₂c, _⟩
          have hstep : ∀ n, (ss (n + 1)).2 =
              if (ss n).1 ∈ Ffam (ss n).2 then nextFin (ss n).2 else (ss n).2 :=
            fun n ↦ (hrun.trans n).2
          have hM₁next : ((ss (M₁ + 1)).2).val = 1 := by
            have h1 := hstep M₁
            rw [hM₁c] at h1
            simp only [hM₁F, ↓reduceIte] at h1
            rw [h1]
            simp [nextFin, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
          have hex : ∃ m, M₁ + 1 ≤ m ∧ (((ss m).2).val = 0 ∨ j.val < ((ss m).2).val) :=
            ⟨M₂, hM₂, Or.inl (by simp [hM₂c])⟩
          let n := Nat.find hex
          have hn_spec : M₁ + 1 ≤ n ∧ (((ss n).2).val = 0 ∨ j.val < ((ss n).2).val) :=
            Nat.find_spec hex
          have hn_gt : M₁ + 1 < n := by
            by_contra hle
            have heq : n = M₁ + 1 := by omega
            have hcond := hn_spec.2
            rw [heq, hM₁next] at hcond
            omega
          obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hm_ge : M₁ + 1 ≤ m := by omega
          have hm_not : ¬ (((ss m).2).val = 0 ∨ j.val < ((ss m).2).val) := by
            intro hbad
            exact Nat.find_min hex (show m < n by omega) ⟨hm_ge, hbad⟩
          push Not at hm_not
          have hn_cond : ((ss (m + 1)).2).val = 0 ∨ j.val < ((ss (m + 1)).2).val := by
            rw [← hm_eq]; exact hn_spec.2
          have hm_ne : (ss (m + 1)).2 ≠ (ss m).2 := by
            intro heq
            rw [heq] at hn_cond
            omega
          have hmF : (ss m).1 ∈ Ffam (ss m).2 := by
            by_contra hnotF
            have hsame := hstep m
            simp only [hnotF, ↓reduceIte] at hsame
            exact hm_ne hsame
          have hnext : (ss (m + 1)).2 = nextFin (ss m).2 := by
            have hsame := hstep m
            simp only [hmF, ↓reduceIte] at hsame
            exact hsame
          have hcm_eq : (ss m).2 = j := by
            apply Fin.ext
            rw [hnext] at hn_cond
            dsimp [nextFin] at hn_cond
            by_cases hlt : ((ss m).2).val + 1 < k + 1
            · rw [Nat.mod_eq_of_lt hlt] at hn_cond
              omega
            · have hmax : ((ss m).2).val = k := by omega
              omega
          rw [hcm_eq] at hmF
          cases m with
          | zero => omega
          | succ m' => exact ⟨m', by omega, hmF⟩
      · rintro ⟨r, hr, hinf⟩
        let c : ℕ → Fin (k + 1) :=
          Nat.rec 0 fun n cur ↦ if (r n).src ∈ Ffam cur then nextFin cur else cur
        let ss : ωSequence (Q × Fin (k + 1)) := ⟨fun n ↦ ((r n).src, c n)⟩
        have hrun : na.Run w ss := by
          refine ⟨Prod.ext hr.init rfl, fun n ↦ ⟨?_, rfl⟩⟩
          change Transition.mk (r n).src (w n) (r (n + 1)).src ∈ A.transitions
          have hEq : Transition.mk (r n).src (w n) (r (n + 1)).src = r n := by
            ext
            · rfl
            · exact (hr.sym n).symm
            · exact (hr.chain n).symm
          rw [hEq]
          exact hr.mem n
        have hfreq_src : ∀ i : Fin (k + 1), ∃ᶠ n in atTop, (r n).src ∈ Ffam i := by
          intro i
          have hdst := hinf (Ffam i) (hFfam_mem i)
          rw [Filter.frequently_atTop] at hdst ⊢
          intro N
          rcases hdst N with ⟨m, hm, hmF⟩
          refine ⟨m + 1, by omega, ?_⟩
          rw [← hr.chain m]
          exact hmF
        have hadvance : ∀ (M : ℕ) (i : Fin (k + 1)), c M = i →
            ∃ M' ≥ M, c M' = i ∧ (r M').src ∈ Ffam i ∧ c (M' + 1) = nextFin i := by
          intro M i hcM
          have hex : ∃ m, M ≤ m ∧ (r m).src ∈ Ffam i :=
            (Filter.frequently_atTop.mp (hfreq_src i)) M
          let M' := Nat.find hex
          have hM'_spec : M ≤ M' ∧ (r M').src ∈ Ffam i := Nat.find_spec hex
          have hstay : ∀ d, M + d ≤ M' → c (M + d) = i := by
            intro d
            induction d with
            | zero => intro _; simpa using hcM
            | succ d ih =>
              intro hle
              have hlt : M + d < M' := by omega
              have hprev : c (M + d) = i := ih (by omega)
              have hnotF : (r (M + d)).src ∉ Ffam i := fun hmem ↦
                Nat.find_min hex hlt ⟨Nat.le_add_right M d, hmem⟩
              change (if (r (M + d)).src ∈ Ffam (c (M + d)) then nextFin (c (M + d))
                else c (M + d)) = i
              rw [hprev]
              simp only [hnotF, ↓reduceIte]
          have hcM' : c M' = i := by
            have := hstay (M' - M) (by omega)
            rwa [Nat.add_sub_of_le hM'_spec.1] at this
          have hnext : c (M' + 1) = nextFin i := by
            change (if (r M').src ∈ Ffam (c M') then nextFin (c M') else c M') = nextFin i
            rw [hcM']
            simp only [hM'_spec.2, ↓reduceIte]
          exact ⟨M', hM'_spec.1, hcM', hM'_spec.2, hnext⟩
        have hreach0 : ∀ d (M : ℕ), k + 1 - (c M).val ≤ d →
            ∃ M' ≥ M, c M' = 0 ∧ (r M').src ∈ Ffam 0 := by
          intro d
          induction d with
          | zero =>
            intro M hle
            have := (c M).isLt
            omega
          | succ d ih =>
            intro M hle
            rcases Classical.em (c M = 0) with hc0 | hc0
            · rcases hadvance M 0 hc0 with ⟨M', hMM', hcM', hF, _⟩
              exact ⟨M', hMM', hcM', hF⟩
            · rcases hadvance M (c M) rfl with ⟨M₁, hMM₁, _, _, hnext⟩
              rcases Classical.em (nextFin (c M) = 0) with hnext0 | hnext0
              · rcases hadvance (M₁ + 1) 0 (hnext.trans hnext0) with ⟨M', hM₁M', hcM', hF, _⟩
                exact ⟨M', by omega, hcM', hF⟩
              · have hlt : (c M).val + 1 < k + 1 := by
                  by_contra hge
                  have hmax : (c M).val + 1 = k + 1 := by omega
                  apply hnext0
                  apply Fin.ext
                  simp [nextFin, hmax]
                have hval : (c (M₁ + 1)).val = (c M).val + 1 := by
                  rw [hnext]
                  simp [nextFin, Nat.mod_eq_of_lt hlt]
                have hle' : k + 1 - (c (M₁ + 1)).val ≤ d := by omega
                rcases ih (M₁ + 1) hle' with ⟨M', hM', hcM', hF⟩
                exact ⟨M', by omega, hcM', hF⟩
        refine ⟨ss, hrun, ?_⟩
        rw [Filter.frequently_atTop]
        intro N
        rcases hreach0 (k + 1) N (Nat.sub_le _ _) with ⟨M', hM', hcM', hF⟩
        exact ⟨M', hM', hcM', hF⟩
  · rintro ⟨Q, hQfin, na, rfl⟩
    let transitions : Set (Transition (Option Q) α) :=
      { t | match t.src, t.dst with
        | some p, some q => na.Tr p t.sym q
        | none, some q => ∃ s ∈ na.start, na.Tr s t.sym q
        | _, none => False }
    let A : GeneralizedBuchiAutomaton (Option Q) α := {
      init := none
      transitions := transitions
      acceptSets := {some '' na.accept}
    }
    refine ⟨Option Q, inferInstance, A, Set.finite_singleton _, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [GeneralizedBuchiAutomaton.mem_language_iff]
    change (∃ r, UnlabeledOmegaRun transitions none w r ∧
        ∀ F ∈ ({some '' na.accept} : Set (Set (Option Q))), ∃ᶠ i in atTop, (r i).dst ∈ F) ↔
      ∃ ss, na.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept
    simp only [mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨r, hr, hinf⟩
      have h0 : r 0 ∈ transitions := hr.mem 0
      simp only [transitions, mem_ofPred_eq, hr.init] at h0
      cases hdst0 : (r 0).dst with
      | none => simp [hdst0] at h0
      | some q₁ =>
        simp only [hdst0] at h0
        rcases h0 with ⟨s₀, hs₀, htrs₀⟩
        have hsome : ∀ n, ∃ q, (r n).dst = some q := by
          intro n
          have hm := hr.mem n
          cases hsrc : (r n).src <;> cases hdst : (r n).dst
          · simp [transitions, hsrc, hdst] at hm
          · exact ⟨_, rfl⟩
          · simp [transitions, hsrc, hdst] at hm
          · exact ⟨_, rfl⟩
        let ss : ωSequence Q := ⟨fun n ↦ match n with
          | 0 => s₀
          | n + 1 => ((r n).dst).getD s₀⟩
        have hss_succ : ∀ n, some (ss (n + 1)) = (r n).dst := by
          intro n
          rcases hsome n with ⟨q, hq⟩
          simp [ss, hq]
        refine ⟨ss, ⟨hs₀, fun n ↦ ?_⟩, ?_⟩
        · cases n with
          | zero =>
            have hq₁ : ss 1 = q₁ := by simp [ss, hdst0]
            rw [hq₁, ← hr.sym 0]
            exact htrs₀
          | succ n =>
            have hm := hr.mem (n + 1)
            have hsrc' : (r (n + 1)).src = some (ss (n + 1)) := by
              rw [← hr.chain n, hss_succ n]
            have hdst' : (r (n + 1)).dst = some (ss (n + 2)) := (hss_succ (n + 1)).symm
            simpa [transitions, hsrc', hdst', hr.sym (n + 1)] using hm
        · rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          rcases hinf N with ⟨m, hm, q, hq, hqeq⟩
          rw [← hss_succ m] at hqeq
          have hq' : q = ss (m + 1) := Option.some.inj hqeq
          exact ⟨m + 1, by omega, hq' ▸ hq⟩
    · rintro ⟨ss, hrun, hinf⟩
      let r : ωSequence (Transition (Option Q) α) :=
        ⟨fun n ↦ match n with
          | 0 => ⟨none, w 0, some (ss 1)⟩
          | n + 1 => ⟨some (ss (n + 1)), w (n + 1), some (ss (n + 2))⟩⟩
      have hr : UnlabeledOmegaRun transitions none w r := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n <;> rfl
        · cases n <;> rfl
        · cases n with
          | zero => exact ⟨ss 0, hrun.start, hrun.trans 0⟩
          | succ n => exact hrun.trans (n + 1)
      refine ⟨r, hr, ?_⟩
      rw [Filter.frequently_atTop] at hinf ⊢
      intro N
      rcases hinf (N + 1) with ⟨k, hk, hkacc⟩
      cases k with
      | zero => omega
      | succ m =>
        refine ⟨m, by omega, ss (m + 1), hkacc, ?_⟩
        cases m <;> rfl

/-- **Lemma 4.1** (`lem:GTBA-BA`, `main.tex:456-472`): GTBA and BA have the same expressiveness. -/
theorem gtba_iff_omegaRegular {α : Type*} [Finite α] (L : ωLanguage α) :
    IsGTBARecognizable L ↔ L.IsRegular := by
  rw [← isGBARecognizable_iff_isRegular, isGTBARecognizable_iff, isGBARecognizable_iff]
  constructor
  · rintro ⟨Q, hQfin, A, hTfin, hFfin, rfl⟩
    have : Finite { t // t ∈ A.transitions } := hTfin.to_subtype
    let nT := Nat.card { t // t ∈ A.transitions }
    let eT : { t // t ∈ A.transitions } ≃ Fin nT := Finite.equivFin _
    let transitions' : Set (Transition (Option (Fin nT)) α) :=
      { e | match e.src, e.dst with
        | none, some idx => (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = e.sym
        | some i₁, some i₂ =>
            (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧ (eT.symm i₂).1.sym = e.sym
        | _, none => False }
    let liftSet (T : Set (Transition Q α)) : Set (Option (Fin nT)) :=
      { x | ∃ idx, x = some idx ∧ (eT.symm idx).1 ∈ T }
    let A' : GeneralizedBuchiAutomaton (Option (Fin nT)) α := {
      init := none
      transitions := transitions'
      acceptSets := liftSet '' A.acceptTransSets
    }
    refine ⟨Option (Fin nT), inferInstance, A', hFfin.image liftSet, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [GeneralizedBuchiAutomaton.mem_language_iff,
      GeneralizedTransitionBuchiAutomaton.mem_language_iff]
    constructor
    · rintro ⟨r', hr', hinf'⟩
      have hsome : ∀ n, ∃ idx : Fin nT, (r' n).dst = some idx := by
        intro n
        have hm : match (r' n).src, (r' n).dst with
            | none, some idx => (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = (r' n).sym
            | some i₁, some i₂ =>
                (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧ (eT.symm i₂).1.sym = (r' n).sym
            | _, none => False := hr'.mem n
        cases hsrc : (r' n).src <;> cases hdst : (r' n).dst
        · rw [hsrc, hdst] at hm; exact hm.elim
        · exact ⟨_, rfl⟩
        · rw [hsrc, hdst] at hm; exact hm.elim
        · exact ⟨_, rfl⟩
      let idxOf : ℕ → Fin nT := fun n ↦ Classical.choose (hsome n)
      have hrdst : ∀ n, (r' n).dst = some (idxOf n) := fun n ↦ Classical.choose_spec (hsome n)
      let r : ωSequence (Transition Q α) := ⟨fun n ↦ (eT.symm (idxOf n)).1⟩
      have hr : UnlabeledOmegaRun A.transitions A.init w r := by
        refine ⟨?_, ?_, ?_, fun n ↦ (eT.symm (idxOf n)).2⟩
        · have h0 : match (r' 0).src, (r' 0).dst with
            | none, some idx => (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = (r' 0).sym
            | some i₁, some i₂ =>
                (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧ (eT.symm i₂).1.sym = (r' 0).sym
            | _, none => False := hr'.mem 0
          rw [hr'.init, hrdst 0] at h0
          exact h0.1
        · intro n
          have hm : match (r' (n + 1)).src, (r' (n + 1)).dst with
            | none, some idx =>
                (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = (r' (n + 1)).sym
            | some i₁, some i₂ =>
                (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧
                  (eT.symm i₂).1.sym = (r' (n + 1)).sym
            | _, none => False := hr'.mem (n + 1)
          have hsrc : (r' (n + 1)).src = some (idxOf n) := (hr'.chain n).symm.trans (hrdst n)
          rw [hsrc, hrdst (n + 1)] at hm
          exact hm.1
        · intro n
          cases n with
          | zero =>
            have h0 : match (r' 0).src, (r' 0).dst with
              | none, some idx => (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = (r' 0).sym
              | some i₁, some i₂ =>
                  (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧ (eT.symm i₂).1.sym = (r' 0).sym
              | _, none => False := hr'.mem 0
            rw [hr'.init, hrdst 0, hr'.sym 0] at h0
            exact h0.2
          | succ n =>
            have hm : match (r' (n + 1)).src, (r' (n + 1)).dst with
              | none, some idx =>
                  (eT.symm idx).1.src = A.init ∧ (eT.symm idx).1.sym = (r' (n + 1)).sym
              | some i₁, some i₂ =>
                  (eT.symm i₁).1.dst = (eT.symm i₂).1.src ∧
                    (eT.symm i₂).1.sym = (r' (n + 1)).sym
              | _, none => False := hr'.mem (n + 1)
            have hsrc : (r' (n + 1)).src = some (idxOf n) := (hr'.chain n).symm.trans (hrdst n)
            rw [hsrc, hrdst (n + 1), hr'.sym (n + 1)] at hm
            exact hm.2
      refine ⟨r, hr, fun T hT ↦ ?_⟩
      have hfreq := hinf' (liftSet T) ⟨T, hT, rfl⟩
      refine hfreq.mono fun i hi ↦ ?_
      rcases hi with ⟨idx, hidx, hidxT⟩
      rw [hrdst i] at hidx
      have heq : idx = idxOf i := (Option.some.inj hidx).symm
      change (eT.symm (idxOf i)).1 ∈ T
      rw [← heq]
      exact hidxT
    · rintro ⟨r, hr, hinf⟩
      let idxOf : ℕ → Fin nT := fun n ↦ eT ⟨r n, hr.mem n⟩
      let r' : ωSequence (Transition (Option (Fin nT)) α) :=
        ⟨fun n ↦ match n with
          | 0 => ⟨none, w 0, some (idxOf 0)⟩
          | n + 1 => ⟨some (idxOf n), w (n + 1), some (idxOf (n + 1))⟩⟩
      have hr' : UnlabeledOmegaRun transitions' none w r' := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n <;> rfl
        · cases n <;> rfl
        · cases n with
          | zero =>
            change (eT.symm (idxOf 0)).1.src = A.init ∧ (eT.symm (idxOf 0)).1.sym = w 0
            simp [idxOf, hr.init, hr.sym 0]
          | succ n =>
            change (eT.symm (idxOf n)).1.dst = (eT.symm (idxOf (n + 1))).1.src ∧
              (eT.symm (idxOf (n + 1))).1.sym = w (n + 1)
            simp [idxOf, hr.chain n, hr.sym (n + 1)]
      refine ⟨r', hr', ?_⟩
      rintro _ ⟨T, hT, rfl⟩
      refine (hinf T hT).mono fun i hi ↦ ?_
      refine ⟨idxOf i, ?_, by simpa [idxOf] using hi⟩
      cases i <;> rfl
  · rintro ⟨Q, hQfin, A, hFfin, rfl⟩
    have hTfin : A.transitions.Finite := by
      have : Finite (Q × α × Q) := inferInstance
      let f : Q × α × Q → Transition Q α := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨p, a, q⟩ _
      exact ⟨(p, a, q), rfl⟩
    let liftF (F : Set Q) : Set (Transition Q α) := { t | t.dst ∈ F }
    let G : GeneralizedTransitionBuchiAutomaton Q α := {
      init := A.init
      transitions := A.transitions
      acceptTransSets := liftF '' A.acceptSets
    }
    refine ⟨Q, hQfin, G, hTfin, hFfin.image liftF, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [GeneralizedTransitionBuchiAutomaton.mem_language_iff,
      GeneralizedBuchiAutomaton.mem_language_iff]
    constructor
    · rintro ⟨r, hr, hinf⟩
      exact ⟨r, hr, fun F hF ↦ hinf (liftF F) ⟨F, hF, rfl⟩⟩
    · rintro ⟨r, hr, hinf⟩
      refine ⟨r, hr, ?_⟩
      rintro _ ⟨F, hF, rfl⟩
      exact hinf F hF

/-! ### Lemma 4.3 (`lem:semi-linear-inf`): replacing `∞`-entries preserves semi-linearity -/

/-- The set `C_D ⊆ ℕ^d` of Lemma 4.3 (`lem:semi-linear-inf`, `main.tex:505-513`): keep all
vectors `v ∈ C` whose `∞`-coordinates lie in `D`, and replace each `∞`-entry by arbitrary
natural numbers. -/
def replaceInfSub {d : ℕ} (C : Set (Fin d → ℕ∞)) (D : Set (Fin d)) : Set (Fin d → ℕ) :=
  { w | ∃ v ∈ C, (∀ i, v i = ⊤ → i ∈ D) ∧ ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i }

theorem mem_replaceInfSub_iff {d : ℕ} {C : Set (Fin d → ℕ∞)} {D : Set (Fin d)}
    {w : Fin d → ℕ} :
    w ∈ replaceInfSub C D ↔
      ∃ v ∈ C, (∀ i, v i = ⊤ → i ∈ D) ∧ ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i :=
  Iff.rfl

/-- Exact-infinity variant `C_{=D} ⊆ ℕ^d` used in Lemma 4.4: keep vectors `v ∈ C` whose
set of `∞`-coordinates is *exactly* `D`, and replace all coordinates in `D` by arbitrary
natural numbers. -/
def replaceInfEq {d : ℕ} (C : Set (Fin d → ℕ∞)) (D : Set (Fin d)) : Set (Fin d → ℕ) :=
  { w | ∃ v ∈ C, (∀ i, v i = ⊤ ↔ i ∈ D) ∧ ∀ i, i ∉ D → (w i : ℕ∞) = v i }

theorem mem_replaceInfEq_iff {d : ℕ} {C : Set (Fin d → ℕ∞)} {D : Set (Fin d)}
    {w : Fin d → ℕ} :
    w ∈ replaceInfEq C D ↔
      ∃ v ∈ C, (∀ i, v i = ⊤ ↔ i ∈ D) ∧ ∀ i, i ∉ D → (w i : ℕ∞) = v i :=
  Iff.rfl

private theorem enat_nsmul_ne_top {n : ℕ} {x : ℕ∞} (hx : x ≠ ⊤) : n • x ≠ ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact WithTop.add_ne_top.mpr ⟨ih, hx⟩

private theorem finset_sum_enat_ne_top {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact WithTop.add_ne_top.mpr
      ⟨hf a (Finset.mem_insert_self a s),
       ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))⟩

private theorem mem_closure_finset_iff {M : Type*} [AddCommMonoid M]
    (t : Finset M) (x : M) :
    x ∈ (AddSubmonoid.closure (t : Set M) : Set M) ↔
      ∃ c : M → ℕ, x = ∑ b ∈ t, c b • b := by
  classical
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      have hyt : y ∈ t := Finset.mem_coe.mp hy
      refine ⟨fun b ↦ if b = y then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq', hyt]
    | zero =>
      exact ⟨fun _ ↦ 0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      refine ⟨fun b ↦ c₁ b + c₂ b, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ (add_nsmul b (c₁ b) (c₂ b)).symm
  · rintro ⟨c, rfl⟩
    exact sum_mem fun b hb ↦ nsmul_mem (AddSubmonoid.subset_closure hb) (c b)

/-- Core linear-set decomposition for Lemma 4.3: for any predicate `P : Set (Fin d) → Prop`
on the exact infinity set, filtering `C` by `P {i | v i = ⊤}` and replacing all `∞`-entries
by arbitrary natural numbers preserves semi-linearity. -/
private theorem isSemilinearSet_replaceInf_filter {d : ℕ} {C : Set (Fin d → ℕ∞)}
    (hC : IsSemilinearSet C) (P : Set (Fin d) → Prop) :
    IsSemilinearSet { w : Fin d → ℕ | ∃ v ∈ C, P { i | v i = ⊤ } ∧
      ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i } := by
  classical
  rcases hC with ⟨S, hSfin, hSlin, rfl⟩
  have hcomm : { w : Fin d → ℕ | ∃ v ∈ ⋃₀ S, P { i | v i = ⊤ } ∧
        ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i } =
      ⋃ s ∈ S, { w : Fin d → ℕ | ∃ v ∈ s, P { i | v i = ⊤ } ∧
        ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i } := by
    ext w
    simp only [mem_ofPred_eq, mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨v, ⟨s, hs, hvs⟩, hP, hfin⟩
      exact ⟨s, hs, v, hvs, hP, hfin⟩
    · rintro ⟨s, hs, v, hvs, hP, hfin⟩
      exact ⟨v, ⟨s, hs, hvs⟩, hP, hfin⟩
  rw [hcomm]
  refine IsSemilinearSet.biUnion hSfin fun s hs ↦ ?_
  rcases isLinearSet_iff.mp (hSlin s hs) with ⟨a, t, rfl⟩
  let infSet (J : Finset (Fin d → ℕ∞)) : Set (Fin d) :=
    { i | (a + ∑ b ∈ J, b) i = ⊤ }
  let zeroOn (I : Set (Fin d)) (v : Fin d → ℕ∞) : Fin d → ℕ :=
    fun i ↦ if i ∈ I then 0 else (v i).toNat
  let baseJ (J : Finset (Fin d → ℕ∞)) : Fin d → ℕ :=
    zeroOn (infSet J) (a + ∑ b ∈ J, b)
  let gensJ (J : Finset (Fin d → ℕ∞)) : Set (Fin d → ℕ) :=
    (zeroOn (infSet J) '' (J : Set (Fin d → ℕ∞))) ∪
      ((fun i : Fin d ↦ Pi.single i (1 : ℕ)) '' infSet J)
  let linJ (J : Finset (Fin d → ℕ∞)) : Set (Fin d → ℕ) :=
    baseJ J +ᵥ (AddSubmonoid.closure (gensJ J) : Set (Fin d → ℕ))
  have hlinJ : ∀ J : Finset (Fin d → ℕ∞), IsSemilinearSet (linJ J) := by
    intro J
    refine IsLinearSet.isSemilinearSet ⟨baseJ J, gensJ J, ?_, rfl⟩
    exact (J.finite_toSet.image _).union ((Set.toFinite (infSet J)).image _)
  have hsum_ne_top : ∀ {J : Finset (Fin d → ℕ∞)} {i : Fin d},
      i ∉ infSet J → a i ≠ ⊤ ∧ ∀ b ∈ J, b i ≠ ⊤ := by
    intro J i hi
    simp only [infSet, mem_ofPred_eq, Pi.add_apply, Finset.sum_apply] at hi
    constructor
    · intro ha
      apply hi
      rw [ha, top_add]
    · intro b hb hbi
      apply hi
      have hsum : (∑ b' ∈ J, b' i) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ hb, hbi, top_add]
      rw [hsum, add_top]
  have heq : { w : Fin d → ℕ | ∃ v ∈ a +ᵥ (AddSubmonoid.closure (t : Set (Fin d → ℕ∞)) :
          Set (Fin d → ℕ∞)), P { i | v i = ⊤ } ∧ ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i } =
      ⋃ J ∈ t.powerset.filter (fun J ↦ P (infSet J)), linJ J := by
    ext w
    simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add, mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨v, ⟨x, hx, rfl⟩, hP, hfin⟩
      rcases (mem_closure_finset_iff t x).mp hx with ⟨c, rfl⟩
      let J : Finset (Fin d → ℕ∞) := t.filter (fun b ↦ c b ≠ 0)
      have hJt : J ⊆ t := Finset.filter_subset _ _
      have hsum_eq : ∑ b ∈ t, c b • b = ∑ b ∈ J, c b • b := by
        symm
        apply Finset.sum_subset hJt
        intro b hbt hbJ
        have hc0 : c b = 0 := by
          by_contra hne
          exact hbJ (Finset.mem_filter.mpr ⟨hbt, hne⟩)
        simp [hc0]
      have hsplit : ∑ b ∈ J, c b • b = (∑ b ∈ J, b) + ∑ b ∈ J, (c b - 1) • b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hpos : 1 ≤ c b := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2
        conv_lhs => rw [show c b = 1 + (c b - 1) by omega]
        rw [add_nsmul, one_nsmul]
      have hv_eq : a + ∑ b ∈ t, c b • b =
          (a + ∑ b ∈ J, b) + ∑ b ∈ J, (c b - 1) • b := by
        rw [hsum_eq, hsplit, add_assoc]
      have hinf_eq : { i | (a + ∑ b ∈ t, c b • b) i = ⊤ } = infSet J := by
        ext i
        rw [hv_eq]
        simp only [infSet, mem_ofPred_eq, Pi.add_apply]
        constructor
        · intro htop
          by_contra hnot
          rcases hsum_ne_top hnot with ⟨_, hbfin⟩
          have htail : (∑ b ∈ J, (c b - 1) • b) i ≠ ⊤ := by
            rw [Finset.sum_apply]
            exact finset_sum_enat_ne_top J _ fun b hb ↦ by
              rw [Pi.smul_apply]; exact enat_nsmul_ne_top (hbfin b hb)
          exact WithTop.add_ne_top.mpr ⟨hnot, htail⟩ htop
        · intro htop
          rw [htop, top_add]
      rw [hinf_eq] at hP
      refine ⟨J, ⟨hJt, hP⟩, ?_⟩
      let u : Fin d → ℕ :=
        (∑ b ∈ J, (c b - 1) • zeroOn (infSet J) b) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ infSet J), w i • Pi.single i (1 : ℕ)
      have hu_mem : u ∈ AddSubmonoid.closure (gensJ J) :=
        add_mem
          (sum_mem fun b hb ↦ nsmul_mem
            (AddSubmonoid.subset_closure (Or.inl ⟨b, hb, rfl⟩)) _)
          (sum_mem fun i hi ↦ nsmul_mem
            (AddSubmonoid.subset_closure (Or.inr ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)) _)
      refine ⟨u, hu_mem, ?_⟩
      dsimp only
      rw [vadd_eq_add]
      ext i
      simp only [u, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ infSet J
      · have h1 : baseJ J i = 0 := by simp [baseJ, zeroOn, hi]
        have h2 : ∑ b ∈ J, (c b - 1) * zeroOn (infSet J) b i = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [zeroOn, hi]
        have h3 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ infSet J),
            w j * (Pi.single j (1 : ℕ) : Fin d → ℕ) i = w i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        rw [h1, h2, h3, zero_add, zero_add]
      · have hvne : (a + ∑ b ∈ t, c b • b) i ≠ ⊤ := by
          intro htop
          have : i ∈ { j | (a + ∑ b ∈ t, c b • b) j = ⊤ } := htop
          rw [hinf_eq] at this
          exact hi this
        have hwi := hfin i hvne
        rw [hv_eq] at hwi
        have h3 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ infSet J),
            w j * (Pi.single j (1 : ℕ) : Fin d → ℕ) i = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : j ≠ i := fun heq ↦ hi (heq ▸ (Finset.mem_filter.mp hj).2)
          simp [Pi.single_eq_of_ne (Ne.symm hji)]
        rw [h3, add_zero]
        apply Nat.cast_injective (R := ℕ∞)
        have hbase_cast : ((baseJ J i : ℕ) : ℕ∞) = (a + ∑ b ∈ J, b) i := by
          simp only [baseJ, zeroOn, hi, ↓reduceIte]
          exact ENat.natCast_toNat hi
        rw [hwi, Nat.cast_add, Nat.cast_sum, Pi.add_apply (a + ∑ b ∈ J, b), hbase_cast]
        congr 1
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbfin : b i ≠ ⊤ := (hsum_ne_top hi).2 b hb
        simp only [zeroOn, hi, ↓reduceIte, Nat.cast_mul, ENat.natCast_toNat hbfin,
          Pi.smul_apply, nsmul_eq_mul]
    · rintro ⟨J, ⟨hJt, hP⟩, x, hx, hwx⟩
      have hwx' : baseJ J + x = w := by simpa [vadd_eq_add] using hwx
      subst hwx'
      have hdecomp : ∀ y ∈ (AddSubmonoid.closure (gensJ J) : Set (Fin d → ℕ)),
          ∃ c : (Fin d → ℕ∞) → ℕ, ∀ i ∉ infSet J,
            y i = ∑ b ∈ J, c b * (b i).toNat := by
        intro y hy
        induction hy using AddSubmonoid.closure_induction with
        | mem z hz =>
          rcases hz with ⟨b₀, hb₀, rfl⟩ | ⟨i₀, hi₀, rfl⟩
          · have hb₀J : b₀ ∈ J := Finset.mem_coe.mp hb₀
            refine ⟨fun b ↦ if b = b₀ then 1 else 0, fun i hi ↦ ?_⟩
            simp [zeroOn, hi, Finset.sum_ite_eq', hb₀J]
          · refine ⟨fun _ ↦ 0, fun i hi ↦ ?_⟩
            have hne : i ≠ i₀ := fun heq ↦ hi (heq ▸ hi₀)
            simp [Pi.single_eq_of_ne hne]
        | zero => exact ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨c₁, hc₁⟩
          rcases ih₂ with ⟨c₂, hc₂⟩
          refine ⟨fun b ↦ c₁ b + c₂ b, fun i hi ↦ ?_⟩
          simp only [Pi.add_apply, hc₁ i hi, hc₂ i hi, ← Finset.sum_add_distrib, add_mul]
      rcases hdecomp x hx with ⟨c, hc⟩
      let v : Fin d → ℕ∞ := (a + ∑ b ∈ J, b) + ∑ b ∈ J, c b • b
      have hv_mem : v ∈ a +ᵥ (AddSubmonoid.closure (t : Set (Fin d → ℕ∞)) :
          Set (Fin d → ℕ∞)) := by
        refine ⟨(∑ b ∈ J, b) + ∑ b ∈ J, c b • b, ?_, by simp only [vadd_eq_add, v, add_assoc]⟩
        exact add_mem
          (sum_mem fun b hb ↦ AddSubmonoid.subset_closure (hJt hb))
          (sum_mem fun b hb ↦ nsmul_mem (AddSubmonoid.subset_closure (hJt hb)) (c b))
      have hv_inf : { i | v i = ⊤ } = infSet J := by
        ext i
        simp only [v, infSet, mem_ofPred_eq, Pi.add_apply]
        constructor
        · intro htop
          by_contra hnot
          rcases hsum_ne_top hnot with ⟨_, hbfin⟩
          have htail : (∑ b ∈ J, c b • b) i ≠ ⊤ := by
            rw [Finset.sum_apply]
            exact finset_sum_enat_ne_top J _ fun b hb ↦ by
              rw [Pi.smul_apply]; exact enat_nsmul_ne_top (hbfin b hb)
          exact WithTop.add_ne_top.mpr ⟨hnot, htail⟩ htop
        · intro htop; rw [htop, top_add]
      refine ⟨v, hv_mem, hv_inf ▸ hP, fun i hne ↦ ?_⟩
      have hi : i ∉ infSet J := by
        intro hmem
        have : i ∈ { j | v j = ⊤ } := hv_inf ▸ hmem
        exact hne this
      simp only [Pi.add_apply, Nat.cast_add, v, Finset.sum_apply]
      have hbase_cast : ((baseJ J i : ℕ) : ℕ∞) = (a + ∑ b ∈ J, b) i := by
        simp only [baseJ, zeroOn, hi, ↓reduceIte]
        exact ENat.natCast_toNat hi
      rw [hbase_cast, Pi.add_apply, Finset.sum_apply, hc i hi, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbfin : b i ≠ ⊤ := (hsum_ne_top hi).2 b hb
      simp only [Nat.cast_mul, ENat.natCast_toNat hbfin, Pi.smul_apply, nsmul_eq_mul]
  rw [heq]
  exact IsSemilinearSet.biUnion_finset fun J _ ↦ hlinJ J

/-- **Lemma 4.3** (`lem:semi-linear-inf`, `main.tex:505-523`): if `C ⊆ (ℕ ∪ {∞})^d` is
semi-linear and `D ⊆ {1, …, d}`, then `C_D = replaceInfSub C D ⊆ ℕ^d` is semi-linear. -/
theorem isSemilinearSet_replaceInfSub {d : ℕ} {C : Set (Fin d → ℕ∞)}
    (hC : IsSemilinearSet C) (D : Set (Fin d)) :
    IsSemilinearSet (replaceInfSub C D) :=
  isSemilinearSet_replaceInf_filter hC (fun I ↦ I ⊆ D)

/-- Exact-infinity version of Lemma 4.3 used in Lemma 4.4: `replaceInfEq C D ⊆ ℕ^d` is
semi-linear whenever `C ⊆ (ℕ ∪ {∞})^d` is semi-linear. -/
theorem isSemilinearSet_replaceInfEq {d : ℕ} {C : Set (Fin d → ℕ∞)}
    (hC : IsSemilinearSet C) (D : Set (Fin d)) :
    IsSemilinearSet (replaceInfEq C D) := by
  have heq : replaceInfEq C D =
      { w : Fin d → ℕ | ∃ v ∈ C, { i | v i = ⊤ } = D ∧
        ∀ i, v i ≠ ⊤ → (w i : ℕ∞) = v i } := by
    ext w
    rw [mem_replaceInfEq_iff]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hiff, hfin⟩
      refine ⟨v, hv, Set.ext hiff, fun i hne ↦ hfin i (fun hiD ↦ hne ((hiff i).mpr hiD))⟩
    · rintro ⟨v, hv, hset, hfin⟩
      refine ⟨v, hv, fun i ↦ by rw [← hset]; rfl, fun i hiD ↦
        hfin i (fun htop ↦ hiD (hset ▸ htop))⟩
  rw [heq]
  exact isSemilinearSet_replaceInf_filter hC (fun I ↦ I = D)

end Papers.arxiv_2302_04087

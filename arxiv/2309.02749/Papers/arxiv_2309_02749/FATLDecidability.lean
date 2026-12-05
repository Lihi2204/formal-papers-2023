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

public import Papers.arxiv_2309_02749.FATLDefs
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 2): Deterministic FATLs and Decidability of Bounded Jumping

Lemma `constant3` (`main.tex:583-585`) and the bounded-jumping decidability theorem for
deterministic FATLs (`main.tex:589-592`) from Section 5 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.CounterState` and `counterDFATL`: deterministic FATL counting up to
  `c + 1` jumping steps of a given `DFATL`, accepting `{w ∈ L(M) | jc_M(w) > c}`.
* `Papers.arxiv_2309_02749.FinDFATL`: finite primitive-codable encoding of deterministic FATLs.

## Main results

* `exists_dfatl_jc_ge_one` (Lemma `constant3`, `main.tex:583-585`): for any deterministic FATL `M`,
  there exists a deterministic FATL `M'` with `L(M') = {w ∈ L(M) | jc_M(w) ≥ 1}`.
* `FinDFATL.computablePred_dfatl_jc_le` (Theorem, `main.tex:589-592`): it is algorithmically
  decidable whether the jumping complexity of a deterministic FATL `M` is bounded by `c`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Determinism of `DFATL` -/

namespace DFATL

variable {Q V : Type*}

private lemma first_non_translucent_unique {P : V → Prop} {x₁ x₂ y₁ y₂ : List V} {a₁ a₂ : V}
    (heq : x₁ ++ a₁ :: y₁ = x₂ ++ a₂ :: y₂)
    (hx₁ : ∀ b ∈ x₁, P b) (ha₁ : ¬ P a₁)
    (hx₂ : ∀ b ∈ x₂, P b) (ha₂ : ¬ P a₂) :
    x₁ = x₂ ∧ a₁ = a₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons b x₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ hx₂ b List.mem_cons_self) ha₁
  | cons b₁ x₁' ih =>
    cases x₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ hx₁ b₁ List.mem_cons_self) ha₂
    | cons b₂ x₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      rcases ih hrest (fun b hb ↦ hx₁ b (List.mem_cons_of_mem _ hb))
        (fun b hb ↦ hx₂ b (List.mem_cons_of_mem _ hb)) with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

/-- Every configuration of a deterministic FATL has at most one successor configuration. -/
theorem step_unique (M : DFATL Q V) {c c₁ c₂ : Q × List V}
    (h₁ : M.toFATL.Step c c₁) (h₂ : M.toFATL.Step c c₂) : c₁ = c₂ := by
  rw [FATL.step_iff, FATL.regStep_iff, FATL.jumpStep_iff] at h₁ h₂
  rcases h₁ with ⟨a₁, y₁, hw₁, ht₁, hu₁⟩ | ⟨x₁, a₁, y₁, hx₁, hw₁, ht₁, htr₁, hu₁⟩ <;>
    rcases h₂ with ⟨a₂, y₂, hw₂, ht₂, hu₂⟩ | ⟨x₂, a₂, y₂, hx₂, hw₂, ht₂, htr₂, hu₂⟩
  · rw [hw₁] at hw₂
    simp only [List.cons.injEq] at hw₂
    rcases hw₂ with ⟨rfl, rfl⟩
    rw [M.mem_toFATL_trans] at ht₁ ht₂
    exact Prod.ext (Option.some.inj (ht₁.symm.trans ht₂)) (hu₁.trans hu₂.symm)
  · cases x₂ with
    | nil => exact absurd rfl hx₂
    | cons b x₂' =>
      rw [hw₁] at hw₂
      simp only [List.cons_append, List.cons.injEq] at hw₂
      rcases hw₂ with ⟨rfl, _⟩
      exact absurd ht₁ ((M.toFATL.isTranslucent_iff _ _).mp (htr₂ a₁ List.mem_cons_self) c₁.1)
  · cases x₁ with
    | nil => exact absurd rfl hx₁
    | cons b x₁' =>
      rw [hw₂] at hw₁
      simp only [List.cons_append, List.cons.injEq] at hw₁
      rcases hw₁ with ⟨rfl, _⟩
      exact absurd ht₂ ((M.toFATL.isTranslucent_iff _ _).mp (htr₁ a₂ List.mem_cons_self) c₂.1)
  · have ha₁ : ¬ M.toFATL.IsTranslucent c.1 a₁ :=
      fun h ↦ (M.toFATL.isTranslucent_iff _ _).mp h c₁.1 ht₁
    have ha₂ : ¬ M.toFATL.IsTranslucent c.1 a₂ :=
      fun h ↦ (M.toFATL.isTranslucent_iff _ _).mp h c₂.1 ht₂
    rcases first_non_translucent_unique (hw₁.symm.trans hw₂) htr₁ ha₁ htr₂ ha₂ with
      ⟨rfl, rfl, rfl⟩
    rw [M.mem_toFATL_trans] at ht₁ ht₂
    exact Prod.ext (Option.some.inj (ht₁.symm.trans ht₂)) (hu₁.trans hu₂.symm)

/-- A deterministic FATL has at most one terminating run from any configuration `(q, w)`. -/
theorem run_unique (M : DFATL Q V) {q f₁ f₂ : Q} {w : List V} {k₁ k₂ : ℕ}
    (h₁ : M.toFATL.Run (q, w) (f₁, []) k₁) (h₂ : M.toFATL.Run (q, w) (f₂, []) k₂) :
    f₁ = f₂ ∧ k₁ = k₂ := by
  generalize hc₁ : (q, w) = c₁ at h₁ h₂
  generalize hcf₁ : (f₁, ([] : List V)) = cf₁ at h₁
  induction h₁ generalizing q w f₂ k₂ with
  | refl c =>
    rw [← hc₁] at hcf₁
    rcases Prod.mk.inj hcf₁ with ⟨rfl, rfl⟩
    cases h₂ with
    | refl => exact ⟨(Prod.mk.inj hc₁).1, rfl⟩
    | reg hr _ =>
      rw [FATL.regStep_iff] at hr
      rcases hr with ⟨_, _, hw, _, _⟩
      rw [← hc₁] at hw; cases hw
    | jump hj _ =>
      rw [FATL.jumpStep_iff] at hj
      rcases hj with ⟨x, _, _, hx, hw, _, _, _⟩
      rw [← hc₁] at hw
      cases x with | nil => exact absurd rfl hx | cons _ _ => cases hw
  | @reg _ c₂' _ k₁' hr₁ _ ih =>
    subst hc₁
    cases h₂ with
    | refl =>
      rw [FATL.regStep_iff] at hr₁
      rcases hr₁ with ⟨_, _, hw, _, _⟩; cases hw
    | @reg _ c₂'' _ k₂' hr₂ hrest₂ =>
      have hc2 : c₂' = c₂'' :=
        M.step_unique ((M.toFATL.step_iff _ _).mpr (Or.inl hr₁))
          ((M.toFATL.step_iff _ _).mpr (Or.inl hr₂))
      subst hc2
      exact ih Prod.mk.eta.symm (by simpa using hrest₂) hcf₁
    | @jump _ c₂'' _ k₂' hj₂ _ =>
      have hc2 : c₂' = c₂'' :=
        M.step_unique ((M.toFATL.step_iff _ _).mpr (Or.inl hr₁))
          ((M.toFATL.step_iff _ _).mpr (Or.inr hj₂))
      subst hc2
      exact absurd ⟨hr₁, hj₂⟩ M.toFATL.not_regStep_and_jumpStep
  | @jump _ c₂' _ k₁' hj₁ _ ih =>
    subst hc₁
    cases h₂ with
    | refl =>
      rw [FATL.jumpStep_iff] at hj₁
      rcases hj₁ with ⟨x, _, _, hx, hw, _, _, _⟩
      cases x with | nil => exact absurd rfl hx | cons _ _ => cases hw
    | @reg _ c₂'' _ k₂' hr₂ _ =>
      have hc2 : c₂' = c₂'' :=
        M.step_unique ((M.toFATL.step_iff _ _).mpr (Or.inr hj₁))
          ((M.toFATL.step_iff _ _).mpr (Or.inl hr₂))
      subst hc2
      exact absurd ⟨hr₂, hj₁⟩ M.toFATL.not_regStep_and_jumpStep
    | @jump _ c₂'' _ k₂' hj₂ hrest₂ =>
      have hc2 : c₂' = c₂'' :=
        M.step_unique ((M.toFATL.step_iff _ _).mpr (Or.inr hj₁))
          ((M.toFATL.step_iff _ _).mpr (Or.inr hj₂))
      subst hc2
      rcases ih Prod.mk.eta.symm (by simpa using hrest₂) hcf₁ with ⟨rf, rk⟩
      exact ⟨rf, congrArg Nat.succ rk⟩

/-- For a deterministic FATL, every accepting run on `w` has the exact jump count `jc_M(w)`. -/
theorem jcWord_eq_of_run (M : DFATL Q V) {f : Q} {w : List V} {k : ℕ}
    (hf : f ∈ M.accept) (hr : M.toFATL.Run (M.start, w) (f, []) k) :
    M.toFATL.jcWord w = k := by
  have hw : w ∈ M.toFATL.language :=
    (M.toFATL.mem_language_iff w).mpr ⟨f, by simpa using hf, k, by simpa using hr⟩
  rcases M.toFATL.exists_run_jcWord hw with ⟨f', _, hr'⟩
  rw [DFATL.toFATL_start] at hr'
  exact (M.run_unique hr' hr).2

end DFATL

/-! ### Jump-counting deterministic FATL (`counterDFATL`) and Lemma `constant3` -/

/-- State space of the jump-counting deterministic FATL `counterDFATL M c`:
either `plain q k` (at configuration `(q, w)` with `k` jumps seen, capped at `c + 1`) or
`held q a k` (at configuration `(q, a :: w)` with `a` translucent for `q` and `k` jumps seen). -/
inductive CounterState (Q V : Type*) (c : ℕ)
  | plain (q : Q) (k : Fin (c + 2))
  | held (q : Q) (a : V) (k : Fin (c + 2))
deriving DecidableEq

/-- Finiteness of `CounterState Q V c` when `Q` and `V` are finite. -/
instance {Q V : Type*} {c : ℕ} [Finite Q] [Finite V] : Finite (CounterState Q V c) := by
  refine Finite.of_injective
    (fun s : CounterState Q V c ↦ match s with
      | .plain q k => Sum.inl (q, k)
      | .held q a k => Sum.inr (q, a, k)) ?_
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> cases h
  · rfl
  · rfl

/-- Saturating increment on `Fin (c + 2)`. -/
def satInc {c : ℕ} (k : Fin (c + 2)) : Fin (c + 2) :=
  if h : k.val + 1 < c + 2 then ⟨k.val + 1, h⟩ else ⟨c + 1, Nat.lt_succ_self _⟩

/-- The saturating increment computes `min (k + 1) (c + 1)`. -/
theorem satInc_val {c : ℕ} (k : Fin (c + 2)) :
    (satInc k).val = min (k.val + 1) (c + 1) := by
  unfold satInc
  split_ifs with h <;> dsimp only <;> omega

/-- Given a deterministic FATL `M` and threshold `c`, `counterDFATL M c` is a deterministic FATL
accepting `{w ∈ L(M) | jc_M(w) > c}`. -/
def counterDFATL {Q V : Type*} (M : DFATL Q V) (c : ℕ) : DFATL (CounterState Q V c) V where
  start := .plain M.start ⟨0, Nat.zero_lt_succ _⟩
  accept := { s | ∃ q ∈ M.accept, s = .plain q ⟨c + 1, Nat.lt_succ_self _⟩ }
  trans
    | .plain q k, a =>
      match M.trans q a with
      | some q' => some (.plain q' k)
      | none => some (.held q a k)
    | .held q a k, b =>
      match M.trans q b with
      | none => none
      | some q' =>
        match M.trans q' a with
        | some q'' => some (.plain q'' (satInc k))
        | none => some (.held q' a (satInc k))

section CounterProof

variable {Q V : Type*}

private lemma satInc_add {c : ℕ} (k : Fin (c + 2)) (m : ℕ) :
    min ((satInc k).val + m) (c + 1) = min (k.val + (m + 1)) (c + 1) := by
  rw [satInc_val]; omega

private lemma counterDFATL_complete_aux (M : DFATL Q V) (c : ℕ) {q f : Q} {w : List V} {m : ℕ}
    (hf : f ∈ M.accept) (hr : M.toFATL.Run (q, w) (f, []) m) :
    ∀ k : Fin (c + 2), min (k.val + m) (c + 1) = c + 1 →
      ∃ sf ∈ (counterDFATL M c).accept,
        Relation.ReflTransGen (counterDFATL M c).toFATL.Step (.plain q k, w) (sf, []) := by
  suffices hboth : ∀ n (q : Q) (w : List V) (m : ℕ) (k : Fin (c + 2)),
      w.length = n → M.toFATL.Run (q, w) (f, []) m →
      min (k.val + m) (c + 1) = c + 1 →
      (∃ sf ∈ (counterDFATL M c).accept,
        Relation.ReflTransGen (counterDFATL M c).toFATL.Step (.plain q k, w) (sf, [])) ∧
      (∀ a y, w = a :: y → M.trans q a = none →
        ∃ sf ∈ (counterDFATL M c).accept,
          Relation.ReflTransGen (counterDFATL M c).toFATL.Step (.held q a k, y) (sf, [])) by
    intro k hk
    exact (hboth w.length q w m k rfl hr hk).1
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q w m k hlen hr hmin
    have hheld : ∀ a y, w = a :: y → M.trans q a = none →
        ∃ sf ∈ (counterDFATL M c).accept,
          Relation.ReflTransGen (counterDFATL M c).toFATL.Step (.held q a k, y) (sf, []) := by
      intro a y hw hqa
      subst hw
      cases hr with
      | @reg _ c₂ _ _ hreg _ =>
        rw [FATL.regStep_iff] at hreg
        rcases hreg with ⟨a', y', h1, ha', _⟩
        simp only [List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [M.mem_toFATL_trans] at ha'
        rw [hqa] at ha'; cases ha'
      | @jump _ c₂ _ m' hjmp hrest =>
        rcases c₂ with ⟨q', u'⟩
        rw [FATL.jumpStep_iff] at hjmp
        rcases hjmp with ⟨x, b, y', hxne, h1, hb, htr, h2⟩
        simp only at h1 h2; subst h2
        cases x with
        | nil => exact absurd rfl hxne
        | cons a' x' =>
          simp only [List.cons_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rw [M.mem_toFATL_trans] at hb
          have htr_held : ∀ d ∈ x', (counterDFATL M c).toFATL.IsTranslucent (.held q a k) d := by
            intro d hd
            rw [FATL.isTranslucent_iff]
            intro s hs
            rw [DFATL.mem_toFATL_trans] at hs
            have htd := (M.toFATL.isTranslucent_iff _ _).mp (htr d (List.mem_cons_of_mem _ hd))
            simp only [counterDFATL] at hs
            cases hqd : M.trans q d with
            | none => rw [hqd] at hs; cases hs
            | some q₁ => exact htd q₁ ((M.mem_toFATL_trans).mpr hqd)
          cases hq'a : M.trans q' a with
          | some q'' =>
            have hstep_b : (counterDFATL M c).toFATL.Step (.held q a k, x' ++ b :: y')
                (.plain q'' (satInc k), x' ++ y') := by
              have htb : (.plain q'' (satInc k)) ∈
                  (counterDFATL M c).toFATL.trans (.held q a k) b := by
                rw [DFATL.mem_toFATL_trans]; simp [counterDFATL, hb, hq'a]
              rw [FATL.step_iff, FATL.regStep_iff, FATL.jumpStep_iff]
              cases x' with
              | nil => exact Or.inl ⟨b, y', rfl, htb, rfl⟩
              | cons d x'' =>
                exact Or.inr ⟨d :: x'', b, y', List.cons_ne_nil _ _, rfl, htb, htr_held, rfl⟩
            cases hrest with
            | @reg _ c₃ _ _ hreg₂ hrest₂ =>
              rcases c₃ with ⟨q₃, u₃⟩
              rw [FATL.regStep_iff] at hreg₂
              rcases hreg₂ with ⟨a₂, y₂, h1', ha₂, h2'⟩
              simp only at h1' h2'
              rcases List.cons.inj h1' with ⟨rfl, rfl⟩
              subst h2'
              rw [M.mem_toFATL_trans] at ha₂
              have hq3 : q₃ = q'' := Option.some.inj (ha₂.symm.trans hq'a)
              subst hq3
              have hlen' : (x' ++ y').length < n := by
                rw [← hlen]; simp only [List.length_cons, List.length_append]; omega
              have hmin' : min ((satInc k).val + m') (c + 1) = c + 1 := by
                rw [satInc_add]; exact hmin
              rcases (ih (x' ++ y').length hlen' q₃ (x' ++ y') m' (satInc k) rfl hrest₂ hmin').1
                with ⟨sf, hsf, hpath⟩
              exact ⟨sf, hsf, Relation.ReflTransGen.head hstep_b hpath⟩
            | @jump _ c₃ _ _ hjmp₂ _ =>
              rw [FATL.jumpStep_iff] at hjmp₂
              rcases hjmp₂ with ⟨x₂, _, _, hx₂, h1', _, htr₂, _⟩
              cases x₂ with
              | nil => exact absurd rfl hx₂
              | cons a₂ x₂' =>
                simp only [List.cons_append, List.cons.injEq] at h1'
                rcases h1' with ⟨rfl, _⟩
                exact absurd ((M.mem_toFATL_trans).mpr hq'a)
                  ((M.toFATL.isTranslucent_iff _ _).mp (htr₂ a List.mem_cons_self) q'')
          | none =>
            have hstep_b : (counterDFATL M c).toFATL.Step (.held q a k, x' ++ b :: y')
                (.held q' a (satInc k), x' ++ y') := by
              have htb : (.held q' a (satInc k)) ∈
                  (counterDFATL M c).toFATL.trans (.held q a k) b := by
                rw [DFATL.mem_toFATL_trans]; simp [counterDFATL, hb, hq'a]
              rw [FATL.step_iff, FATL.regStep_iff, FATL.jumpStep_iff]
              cases x' with
              | nil => exact Or.inl ⟨b, y', rfl, htb, rfl⟩
              | cons d x'' =>
                exact Or.inr ⟨d :: x'', b, y', List.cons_ne_nil _ _, rfl, htb, htr_held, rfl⟩
            have hlen' : (a :: (x' ++ y')).length < n := by
              rw [← hlen]; simp only [List.length_cons, List.length_append]; omega
            have hmin' : min ((satInc k).val + m') (c + 1) = c + 1 := by
              rw [satInc_add]; exact hmin
            rcases (ih (a :: (x' ++ y')).length hlen' q' (a :: (x' ++ y')) m' (satInc k)
              rfl hrest hmin').2 a (x' ++ y') rfl hq'a with ⟨sf, hsf, hpath⟩
            exact ⟨sf, hsf, Relation.ReflTransGen.head hstep_b hpath⟩
    refine ⟨?_, hheld⟩
    cases w with
    | nil =>
      cases hr with
      | refl =>
        have hklt := k.isLt
        have hkval : k = ⟨c + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        subst hkval
        exact ⟨.plain f ⟨c + 1, Nat.lt_succ_self _⟩, ⟨f, hf, rfl⟩, Relation.ReflTransGen.refl⟩
      | reg h => rw [FATL.regStep_iff] at h; rcases h with ⟨_, _, h1, _, _⟩; cases h1
      | jump h =>
        rw [FATL.jumpStep_iff] at h
        rcases h with ⟨x, _, _, hx, h1, _, _, _⟩
        cases x with | nil => exact absurd rfl hx | cons _ _ => cases h1
    | cons a y =>
      cases hqa : M.trans q a with
      | none =>
        have hstep_a : (counterDFATL M c).toFATL.Step (.plain q k, a :: y) (.held q a k, y) := by
          rw [FATL.step_iff, FATL.regStep_iff]
          left; refine ⟨a, y, rfl, ?_, rfl⟩
          rw [DFATL.mem_toFATL_trans]; simp [counterDFATL, hqa]
        rcases hheld a y rfl hqa with ⟨sf, hsf, hpath⟩
        exact ⟨sf, hsf, Relation.ReflTransGen.head hstep_a hpath⟩
      | some q' =>
        have hstep_a : (counterDFATL M c).toFATL.Step (.plain q k, a :: y) (.plain q' k, y) := by
          rw [FATL.step_iff, FATL.regStep_iff]
          left; refine ⟨a, y, rfl, ?_, rfl⟩
          rw [DFATL.mem_toFATL_trans]; simp [counterDFATL, hqa]
        cases hr with
        | @reg _ c₂ _ _ hreg hrest =>
          rcases c₂ with ⟨q₂, u₂⟩
          rw [FATL.regStep_iff] at hreg
          rcases hreg with ⟨a', y', h1, ha', h2⟩
          simp only [List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          simp only at h2; subst h2
          rw [M.mem_toFATL_trans] at ha'
          have hq2 : q₂ = q' := Option.some.inj (ha'.symm.trans hqa)
          subst hq2
          have hlen' : u₂.length < n := by rw [← hlen]; simp
          rcases (ih u₂.length hlen' q₂ u₂ m k rfl hrest hmin).1 with ⟨sf, hsf, hpath⟩
          exact ⟨sf, hsf, Relation.ReflTransGen.head hstep_a hpath⟩
        | @jump _ c₂ _ _ hjmp _ =>
          rw [FATL.jumpStep_iff] at hjmp
          rcases hjmp with ⟨x, _, _, hx, h1, _, htr, _⟩
          cases x with
          | nil => exact absurd rfl hx
          | cons a' x' =>
            simp only [List.cons_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, _⟩
            exact absurd ((M.mem_toFATL_trans).mpr hqa)
              ((M.toFATL.isTranslucent_iff _ _).mp (htr a List.mem_cons_self) q')

private lemma counterDFATL_sound_aux (M : DFATL Q V) (c : ℕ)
    {c₁ c₂ : CounterState Q V c × List V} {sf : CounterState Q V c}
    (hsf : sf ∈ (counterDFATL M c).accept)
    (hpath : Relation.ReflTransGen (counterDFATL M c).toFATL.Step c₁ c₂) :
    ∀ s u, c₁ = (s, u) → c₂ = (sf, []) →
      match s with
      | .plain q k => ∃ f ∈ M.accept, ∃ m, M.toFATL.Run (q, u) (f, []) m ∧
          min (k.val + m) (c + 1) = c + 1
      | .held q a k => M.trans q a = none →
          ∃ f ∈ M.accept, ∃ m, M.toFATL.Run (q, a :: u) (f, []) m ∧
            min (k.val + m) (c + 1) = c + 1 := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro s u hc₁ hc₂
    rw [hc₁] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
    rcases hsf with ⟨q, hq, rfl⟩
    exact ⟨q, hq, 0, FATL.Run.refl _, by simp⟩
  | @head c₁' c₂' hstep _ ih =>
    intro s u hc₁ hc₂
    subst hc₁
    rcases c₂' with ⟨s₂, u₂⟩
    have ih' := ih s₂ u₂ rfl hc₂
    rw [FATL.step_iff, FATL.regStep_iff, FATL.jumpStep_iff] at hstep
    cases s with
    | plain q k =>
      rcases hstep with ⟨a, y, h1, ht, h2⟩ | ⟨x, _, _, hx, _, _, htr, _⟩
      · simp only at h1 h2; subst h1; subst h2
        rw [DFATL.mem_toFATL_trans] at ht
        simp only [counterDFATL] at ht
        cases hqa : M.trans q a with
        | some q' =>
          rw [hqa] at ht; cases ht
          rcases ih' with ⟨f, hf, m, hr, hmin⟩
          have hreg : M.toFATL.RegStep (q, a :: u₂) (q', u₂) :=
            (M.toFATL.regStep_iff _ _).mpr ⟨a, u₂, rfl, (M.mem_toFATL_trans).mpr hqa, rfl⟩
          exact ⟨f, hf, m, FATL.Run.reg hreg hr, hmin⟩
        | none =>
          rw [hqa] at ht; cases ht
          exact ih' hqa
      · cases x with
        | nil => exact absurd rfl hx
        | cons a x' =>
          have htr_a := (FATL.isTranslucent_iff _ _ _).mp (htr a List.mem_cons_self)
          exfalso
          cases hqa : M.trans q a with
          | some q' =>
            exact htr_a (.plain q' k) ((DFATL.mem_toFATL_trans _).mpr (by simp [counterDFATL, hqa]))
          | none =>
            exact htr_a (.held q a k) ((DFATL.mem_toFATL_trans _).mpr (by simp [counterDFATL, hqa]))
    | held q a k =>
      intro hqa
      have hsplit : ∃ x b y, u = x ++ b :: y ∧
          (∀ d ∈ x, M.toFATL.IsTranslucent q d) ∧
          (counterDFATL M c).trans (.held q a k) b = some s₂ ∧ u₂ = x ++ y := by
        rcases hstep with ⟨b, y, h1, ht, h2⟩ | ⟨x, b, y, _, h1, ht, htr, h2⟩
        · exact ⟨[], b, y, h1, (fun _ h ↦ by cases h), (DFATL.mem_toFATL_trans _).mp ht, h2⟩
        · refine ⟨x, b, y, h1, fun d hd ↦ ?_, (DFATL.mem_toFATL_trans _).mp ht, h2⟩
          rw [FATL.isTranslucent_iff]
          intro p hp
          rw [M.mem_toFATL_trans] at hp
          have htr_d := (FATL.isTranslucent_iff _ _ _).mp (htr d hd)
          cases hpa : M.trans p a with
          | some q'' =>
            exact htr_d (.plain q'' (satInc k))
              ((DFATL.mem_toFATL_trans _).mpr (by simp [counterDFATL, hp, hpa]))
          | none =>
            exact htr_d (.held p a (satInc k))
              ((DFATL.mem_toFATL_trans _).mpr (by simp [counterDFATL, hp, hpa]))
      rcases hsplit with ⟨x, b, y, hu, htr_x, ht, hu₂⟩
      subst hu; subst hu₂
      simp only [counterDFATL] at ht
      cases hqb : M.trans q b with
      | none => rw [hqb] at ht; cases ht
      | some q' =>
        simp only [hqb] at ht
        have htr_ax : ∀ d ∈ a :: x, M.toFATL.IsTranslucent q d := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · rw [FATL.isTranslucent_iff]
            intro p hp; rw [M.mem_toFATL_trans] at hp; rw [hqa] at hp; cases hp
          · exact htr_x d hd'
        have hjmp : M.toFATL.JumpStep (q, a :: (x ++ b :: y)) (q', a :: (x ++ y)) :=
          (M.toFATL.jumpStep_iff _ _).mpr
            ⟨a :: x, b, y, List.cons_ne_nil _ _, rfl, (M.mem_toFATL_trans).mpr hqb, htr_ax, rfl⟩
        cases hq'a : M.trans q' a with
        | some q'' =>
          simp only [hq'a] at ht; cases ht
          rcases ih' with ⟨f, hf, m, hr, hmin⟩
          have hreg : M.toFATL.RegStep (q', a :: (x ++ y)) (q'', x ++ y) :=
            (M.toFATL.regStep_iff _ _).mpr ⟨a, x ++ y, rfl, (M.mem_toFATL_trans).mpr hq'a, rfl⟩
          refine ⟨f, hf, m + 1, FATL.Run.jump hjmp (FATL.Run.reg hreg hr), ?_⟩
          rw [← satInc_add]; exact hmin
        | none =>
          simp only [hq'a] at ht; cases ht
          rcases ih' hq'a with ⟨f, hf, m, hr, hmin⟩
          refine ⟨f, hf, m + 1, FATL.Run.jump hjmp hr, ?_⟩
          rw [← satInc_add]; exact hmin

/-- The exact language accepted by `counterDFATL M c` is `{w ∈ L(M) | c < jc_M(w)}`. -/
theorem counterDFATL_language (M : DFATL Q V) (c : ℕ) :
    (counterDFATL M c).toFATL.language =
      { w | w ∈ M.toFATL.language ∧ c < M.toFATL.jcWord w } := by
  ext w
  rw [FATL.mem_language_step_iff]
  simp only [DFATL.toFATL_start, DFATL.toFATL_accept]
  constructor
  · rintro ⟨sf, hsf, hpath⟩
    rcases counterDFATL_sound_aux M c hsf hpath _ w rfl rfl with ⟨f, hf, m, hr, hmin⟩
    have hmem : w ∈ M.toFATL.language :=
      (M.toFATL.mem_language_iff w).mpr ⟨f, by simpa using hf, m, by simpa using hr⟩
    have hjc : M.toFATL.jcWord w = m := M.jcWord_eq_of_run hf hr
    dsimp only at hmin
    exact ⟨hmem, by omega⟩
  · rintro ⟨hmem, hgt⟩
    rcases (M.toFATL.mem_language_iff w).mp hmem with ⟨f, hf, m, hr⟩
    rw [DFATL.toFATL_accept] at hf
    rw [DFATL.toFATL_start] at hr
    have hjc : M.toFATL.jcWord w = m := M.jcWord_eq_of_run hf hr
    have hmin : min (0 + m) (c + 1) = c + 1 := by omega
    exact counterDFATL_complete_aux M c hf hr ⟨0, Nat.zero_lt_succ _⟩ hmin

end CounterProof

/-- **Lemma `constant3` (`main.tex:583-585`)**: Given a deterministic FATL `M`, there exists a
deterministic FATL `M'` such that `L(M') = {w ∈ L(M) | jc_M(w) ≥ 1}`. -/
theorem exists_dfatl_jc_ge_one.{u, v} {Q : Type u} {V : Type v} [Finite Q] [Finite V]
    (M : DFATL Q V) :
    ∃ (Q' : Type (max u v)) (_ : Finite Q') (M' : DFATL Q' V),
      M'.toFATL.language = { w | w ∈ M.toFATL.language ∧ 1 ≤ M.toFATL.jcWord w } := by
  refine ⟨CounterState Q V 0, inferInstance, counterDFATL M 0, ?_⟩
  rw [counterDFATL_language]
  ext w; simp [Nat.succ_le_iff]

/-! ### Decidability of `jc_M(n) ≤ c` for deterministic FATLs (`main.tex:589-592`) -/

/-- Effective finite encoding of a deterministic FATL with `numStates + 1` states and
`numAlpha` alphabet symbols. -/
structure FinDFATL where
  /-- Number of states minus 1 (so state space `Fin (numStates + 1)` is always nonempty). -/
  numStates : ℕ
  /-- Alphabet size (alphabet `Fin numAlpha`). -/
  numAlpha : ℕ
  /-- Start state index (taken modulo `numStates + 1`). -/
  start : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Deterministic transitions `(q, a, q')` (first match for `(q, a)` wins). -/
  trans : List (ℕ × ℕ × ℕ)
deriving DecidableEq

/-- Equivalence between `FinDFATL` and its tuple representation. -/
def finDFATLEquiv : FinDFATL ≃ ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ) where
  toFun M := (M.numStates, M.numAlpha, M.start, M.accept, M.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl

/-- `Primcodable` instance for `FinDFATL`. -/
instance : Primcodable FinDFATL :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) finDFATLEquiv

namespace FinDFATL

/-- Look up the deterministic transition `(q, a) ↦ Option q'` in a `FinDFATL`. -/
def lookupTrans (M : FinDFATL) (q a : ℕ) : Option ℕ :=
  (M.trans.filter (fun t ↦ decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < M.numStates + 1))).head?.map
    (fun t ↦ t.2.2)

/-- The `DFATL` over `Fin (M.numStates + 1)` and `Fin M.numAlpha` denoted by `M : FinDFATL`. -/
def toDFATL (M : FinDFATL) : DFATL (Fin (M.numStates + 1)) (Fin M.numAlpha) where
  start := ⟨M.start % (M.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := { q | q.val ∈ M.accept }
  trans q a :=
    match M.lookupTrans q.val a.val with
    | none => none
    | some q' =>
      if hlt : q' < M.numStates + 1 then some ⟨q', hlt⟩ else none

private def encPlain (c q k : ℕ) : ℕ := q * (c + 2) + k

private def encHeld (M : FinDFATL) (c q a k : ℕ) : ℕ :=
  (M.numStates + 1) * (c + 2) + ((q * M.numAlpha + a) * (c + 2) + k)

private def totalStates (M : FinDFATL) (c : ℕ) : ℕ :=
  (M.numStates + 1) * (c + 2) + (M.numStates + 1) * M.numAlpha * (c + 2)

private def encState (M : FinDFATL) (c : ℕ) :
    CounterState (Fin (M.numStates + 1)) (Fin M.numAlpha) c → ℕ
  | .plain q k => encPlain c q.val k.val
  | .held q a k => encHeld M c q.val a.val k.val

private lemma encState_lt (M : FinDFATL) (c : ℕ)
    (s : CounterState (Fin (M.numStates + 1)) (Fin M.numAlpha) c) :
    encState M c s < totalStates M c := by
  cases s with
  | plain q k =>
    simp only [encState, encPlain, totalStates]
    have h1 : q.val * (c + 2) + k.val < (M.numStates + 1) * (c + 2) := by
      have : (q.val + 1) * (c + 2) ≤ (M.numStates + 1) * (c + 2) :=
        Nat.mul_le_mul_right _ q.isLt
      nlinarith [k.isLt]
    omega
  | held q a k =>
    simp only [encState, encHeld, totalStates]
    have hqa : q.val * M.numAlpha + a.val < (M.numStates + 1) * M.numAlpha := by
      have : (q.val + 1) * M.numAlpha ≤ (M.numStates + 1) * M.numAlpha :=
        Nat.mul_le_mul_right _ q.isLt
      nlinarith [a.isLt]
    have h1 : (q.val * M.numAlpha + a.val) * (c + 2) + k.val <
        (M.numStates + 1) * M.numAlpha * (c + 2) := by
      have : (q.val * M.numAlpha + a.val + 1) * (c + 2) ≤
          (M.numStates + 1) * M.numAlpha * (c + 2) :=
        Nat.mul_le_mul_right _ hqa
      nlinarith [k.isLt]
    omega

private lemma encState_injective (M : FinDFATL) (c : ℕ) :
    Function.Injective (encState M c) := by
  intro s₁ s₂ heq
  cases s₁ with
  | plain q₁ k₁ =>
    cases s₂ with
    | plain q₂ k₂ =>
      simp only [encState, encPlain] at heq
      have hk : k₁.val = k₂.val := by
        have h1 := congrArg (· % (c + 2)) heq
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₁.isLt,
          Nat.mod_eq_of_lt k₂.isLt] at h1
        exact h1
      have hq : q₁.val = q₂.val := by nlinarith
      rw [Fin.ext hq, Fin.ext hk]
    | held q₂ a₂ k₂ =>
      simp only [encState, encPlain, encHeld] at heq
      have h1 : q₁.val * (c + 2) + k₁.val < (M.numStates + 1) * (c + 2) := by
        have : (q₁.val + 1) * (c + 2) ≤ (M.numStates + 1) * (c + 2) :=
          Nat.mul_le_mul_right _ q₁.isLt
        nlinarith [k₁.isLt]
      omega
  | held q₁ a₁ k₁ =>
    cases s₂ with
    | plain q₂ k₂ =>
      simp only [encState, encPlain, encHeld] at heq
      have h2 : q₂.val * (c + 2) + k₂.val < (M.numStates + 1) * (c + 2) := by
        have : (q₂.val + 1) * (c + 2) ≤ (M.numStates + 1) * (c + 2) :=
          Nat.mul_le_mul_right _ q₂.isLt
        nlinarith [k₂.isLt]
      omega
    | held q₂ a₂ k₂ =>
      simp only [encState, encHeld] at heq
      have hsub : (q₁.val * M.numAlpha + a₁.val) * (c + 2) + k₁.val =
          (q₂.val * M.numAlpha + a₂.val) * (c + 2) + k₂.val := by omega
      have hk : k₁.val = k₂.val := by
        have h1 := congrArg (· % (c + 2)) hsub
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₁.isLt,
          Nat.mod_eq_of_lt k₂.isLt] at h1
        exact h1
      have hqa : q₁.val * M.numAlpha + a₁.val = q₂.val * M.numAlpha + a₂.val := by nlinarith
      have ha : a₁.val = a₂.val := by
        have h1 := congrArg (· % M.numAlpha) hqa
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₁.isLt,
          Nat.mod_eq_of_lt a₂.isLt] at h1
        exact h1
      have hpos : 0 < M.numAlpha := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
      have hq : q₁.val = q₂.val := by nlinarith
      rw [Fin.ext hq, Fin.ext ha, Fin.ext hk]

private def counterEdges (M : FinDFATL) (c : ℕ) : List (ℕ × ℕ) :=
  let plainEdges :=
    (List.range (M.numStates + 1)).flatMap fun q ↦
      (List.range (c + 2)).flatMap fun k ↦
        (List.range M.numAlpha).map fun a ↦
          match M.lookupTrans q a with
          | some q' => (encPlain c q k, encPlain c q' k)
          | none => (encPlain c q k, encHeld M c q a k)
  let heldEdges :=
    (List.range (M.numStates + 1)).flatMap fun q ↦
      (List.range M.numAlpha).flatMap fun a ↦
        (List.range (c + 2)).flatMap fun k ↦
          (List.range M.numAlpha).filterMap fun b ↦
            match M.lookupTrans q b with
            | none => none
            | some q' =>
              let k' := min (k + 1) (c + 1)
              match M.lookupTrans q' a with
              | some q'' => some (encHeld M c q a k, encPlain c q'' k')
              | none => some (encHeld M c q a k, encHeld M c q' a k')
  plainEdges ++ heldEdges

private lemma lookupTrans_lt {M : FinDFATL} {q a q' : ℕ} (h : M.lookupTrans q a = some q') :
    q' < M.numStates + 1 := by
  unfold lookupTrans at h
  cases hf : (M.trans.filter fun t ↦ decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < M.numStates + 1)) with
  | nil => rw [hf] at h; cases h
  | cons t ts =>
    rw [hf] at h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    subst h
    have ht : t ∈ M.trans.filter
        fun t ↦ decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < M.numStates + 1) := by
      rw [hf]; exact List.mem_cons_self
    exact (of_decide_eq_true (List.mem_filter.mp ht).2).2.2

private lemma mem_counterEdges_iff (M : FinDFATL) (c : ℕ) (e : ℕ × ℕ) :
    e ∈ counterEdges M c ↔
      ∃ s₁ s₂ : CounterState (Fin (M.numStates + 1)) (Fin M.numAlpha) c,
        e = (encState M c s₁, encState M c s₂) ∧
        ∃ a : Fin M.numAlpha, s₂ ∈ (counterDFATL M.toDFATL c).toFATL.trans s₁ a := by
  constructor
  · intro he
    simp only [counterEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filterMap] at he
    rcases he with ⟨q, hq, k, hk, a, ha, he⟩ | ⟨q, hq, a, ha, k, hk, b, hb, he⟩
    · cases htr : M.lookupTrans q a with
      | some q' =>
        rw [htr] at he
        have hq' : q' < M.numStates + 1 := lookupTrans_lt htr
        refine ⟨.plain ⟨q, hq⟩ ⟨k, hk⟩, .plain ⟨q', hq'⟩ ⟨k, hk⟩, he.symm, ⟨a, ha⟩, ?_⟩
        rw [DFATL.mem_toFATL_trans]
        simp only [counterDFATL, toDFATL, htr, hq', ↓reduceDIte]
      | none =>
        rw [htr] at he
        refine ⟨.plain ⟨q, hq⟩ ⟨k, hk⟩, .held ⟨q, hq⟩ ⟨a, ha⟩ ⟨k, hk⟩, he.symm, ⟨a, ha⟩, ?_⟩
        rw [DFATL.mem_toFATL_trans]
        simp only [counterDFATL, toDFATL, htr]
    · cases htb : M.lookupTrans q b with
      | none => rw [htb] at he; cases he
      | some q' =>
        rw [htb] at he
        dsimp only at he
        have hq' : q' < M.numStates + 1 := lookupTrans_lt htb
        cases hta : M.lookupTrans q' a with
        | some q'' =>
          rw [hta] at he; cases he
          have hq'' : q'' < M.numStates + 1 := lookupTrans_lt hta
          refine ⟨.held ⟨q, hq⟩ ⟨a, ha⟩ ⟨k, hk⟩, .plain ⟨q'', hq''⟩ (satInc ⟨k, hk⟩),
            by simp [encState, encPlain, satInc_val], ⟨b, hb⟩, ?_⟩
          rw [DFATL.mem_toFATL_trans]
          simp only [counterDFATL, toDFATL, htb, hq', hta, hq'', ↓reduceDIte]
        | none =>
          rw [hta] at he; cases he
          refine ⟨.held ⟨q, hq⟩ ⟨a, ha⟩ ⟨k, hk⟩, .held ⟨q', hq'⟩ ⟨a, ha⟩ (satInc ⟨k, hk⟩),
            by simp [encState, encHeld, satInc_val], ⟨b, hb⟩, ?_⟩
          rw [DFATL.mem_toFATL_trans]
          simp only [counterDFATL, toDFATL, htb, hq', hta, ↓reduceDIte]
  · rintro ⟨s₁, s₂, rfl, a, ha⟩
    rw [DFATL.mem_toFATL_trans] at ha
    simp only [counterEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filterMap]
    cases s₁ with
    | plain q k =>
      left
      refine ⟨q.val, q.isLt, k.val, k.isLt, a.val, a.isLt, ?_⟩
      simp only [counterDFATL, toDFATL] at ha
      cases htr : M.lookupTrans q.val a.val with
      | none => rw [htr] at ha; cases ha; rfl
      | some q' =>
        have hq' : q' < M.numStates + 1 := lookupTrans_lt htr
        simp only [htr, hq', ↓reduceDIte] at ha; cases ha; rfl
    | held q x k =>
      right
      refine ⟨q.val, q.isLt, x.val, x.isLt, k.val, k.isLt, a.val, a.isLt, ?_⟩
      simp only [counterDFATL, toDFATL] at ha
      cases htb : M.lookupTrans q.val a.val with
      | none => rw [htb] at ha; cases ha
      | some q' =>
        have hq' : q' < M.numStates + 1 := lookupTrans_lt htb
        simp only [htb, hq', ↓reduceDIte] at ha
        cases hta : M.lookupTrans q' x.val with
        | none =>
          simp only [hta] at ha; cases ha; simp [encState, encHeld, satInc_val, hta]
        | some q'' =>
          have hq'' : q'' < M.numStates + 1 := lookupTrans_lt hta
          simp only [hta, hq'', ↓reduceDIte] at ha; cases ha
          simp [encState, encPlain, satInc_val, hta]

private lemma jc_le_iff_not_reachable (M : FinDFATL) (c : ℕ) :
    (∀ n, M.toDFATL.toFATL.jc n ≤ c) ↔
      ¬ (∃ q ∈ M.accept, q < M.numStates + 1 ∧
        encPlain c q (c + 1) ∈
          listReachable (counterEdges M c)
            [encPlain c (M.start % (M.numStates + 1)) 0]
            (totalStates M c)) := by
  have hall : (∀ n, M.toDFATL.toFATL.jc n ≤ c) ↔
      ¬ (counterDFATL M.toDFATL c).toFATL.language.Nonempty := by
    rw [counterDFATL_language]
    constructor
    · rintro hle ⟨w, _, hgt⟩
      have := (M.toDFATL.toFATL.jc_le_iff w.length c).mp (hle w.length) w rfl
      omega
    · intro hno n
      rw [M.toDFATL.toFATL.jc_le_iff]
      intro w _
      by_cases hw : w ∈ M.toDFATL.toFATL.language
      · by_contra hgt
        exact hno ⟨w, hw, Nat.lt_of_not_ge hgt⟩
      · rw [M.toDFATL.toFATL.jcWord_eq_zero_of_not_mem hw]
        exact Nat.zero_le _
  rw [hall, FATL.language_nonempty_iff]
  apply not_congr
  have hinit_eq : encState M c (counterDFATL M.toDFATL c).start =
      encPlain c (M.start % (M.numStates + 1)) 0 := rfl
  have hreach_iff : ∀ s : CounterState (Fin (M.numStates + 1)) (Fin M.numAlpha) c,
      Relation.ReflTransGen (fun s₁ s₂ ↦ ∃ a, s₂ ∈ (counterDFATL M.toDFATL c).toFATL.trans s₁ a)
        (counterDFATL M.toDFATL c).start s ↔
      encState M c s ∈ listReachable (counterEdges M c)
        [encPlain c (M.start % (M.numStates + 1)) 0] (totalStates M c) := by
    intro s
    rw [← hinit_eq]
    constructor
    · intro hr
      have hrt : Relation.ReflTransGen (fun u v ↦ (u, v) ∈ counterEdges M c)
          (encState M c (counterDFATL M.toDFATL c).start) (encState M c s) := by
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          exact ih.tail ((mem_counterEdges_iff M c _).mpr ⟨_, _, rfl, hstep⟩)
      refine mem_listReachable_bound (counterEdges M c)
        [encState M c (counterDFATL M.toDFATL c).start] (totalStates M c) ?_ ?_
        (List.mem_singleton_self _) hrt
      · intro x hx
        rcases List.mem_singleton.mp hx with rfl
        exact encState_lt M c _
      · intro e he
        rcases (mem_counterEdges_iff M c e).mp he with ⟨s₁, s₂, rfl, _⟩
        exact ⟨encState_lt M c s₁, encState_lt M c s₂⟩
    · intro hmem
      rcases mem_listReachable_imp_reflTransGen (counterEdges M c)
          [encState M c (counterDFATL M.toDFATL c).start] (totalStates M c) _ hmem with
        ⟨s₀, hs₀, hrt⟩
      rcases List.mem_singleton.mp hs₀ with rfl
      have hlift : ∀ x,
          Relation.ReflTransGen (fun u v ↦ (u, v) ∈ counterEdges M c)
            (encState M c (counterDFATL M.toDFATL c).start) x →
          ∃ s', encState M c s' = x ∧
            Relation.ReflTransGen
              (fun s₁ s₂ ↦ ∃ a, s₂ ∈ (counterDFATL M.toDFATL c).toFATL.trans s₁ a)
              (counterDFATL M.toDFATL c).start s' := by
        intro x h
        induction h with
        | refl => exact ⟨_, rfl, Relation.ReflTransGen.refl⟩
        | tail _ he ih =>
          rcases ih with ⟨sy, hsy, hry⟩
          rcases (mem_counterEdges_iff M c _).mp he with ⟨s₁, s₂, heq, hstep⟩
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          have hs1 : sy = s₁ := encState_injective M c (hsy.trans h1)
          subst hs1
          exact ⟨s₂, h2.symm, hry.tail hstep⟩
      rcases hlift _ hrt with ⟨s', hs', hr'⟩
      have hss : s' = s := encState_injective M c hs'
      subst hss; exact hr'
  simp only [DFATL.toFATL_start, DFATL.toFATL_accept]
  constructor
  · rintro ⟨sf, hsf, hr⟩
    rcases hsf with ⟨q, hq, rfl⟩
    exact ⟨q.val, hq, q.isLt, (hreach_iff _).mp hr⟩
  · rintro ⟨q, hq, hlt, hmem⟩
    refine ⟨.plain ⟨q, hlt⟩ ⟨c + 1, Nat.lt_succ_self _⟩, ⟨⟨q, hlt⟩, hq, rfl⟩, ?_⟩
    exact (hreach_iff _).mpr hmem

private abbrev RawDFATL := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

private def lookupTransRaw (numStates : ℕ) (trans : List (ℕ × ℕ × ℕ)) (q a : ℕ) : Option ℕ :=
  (trans.filter (fun t ↦ decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < numStates + 1))).head?.map
    (fun t ↦ t.2.2)

private lemma lookupTrans_eq_raw (M : FinDFATL) (q a : ℕ) :
    M.lookupTrans q a = lookupTransRaw M.numStates M.trans q a := rfl

private lemma primrec_lookupTransRaw :
    Primrec (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ ↦
      lookupTransRaw p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hrel : PrimrecRel (fun (t : ℕ × ℕ × ℕ) (p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ) ↦
      t.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧ t.2.2 < p.1.1 + 1) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
    ((PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).and
     (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  have hfilt : Primrec (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ ↦
      p.1.2.filter fun t ↦ decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧ t.2.2 < p.1.1 + 1)) :=
    (PrimrecRel.listFilter hrel).comp (Primrec.snd.comp Primrec.fst) Primrec.id
  have hhd : Primrec (List.head? : List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)) :=
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
  exact (Primrec.option_map₁ (Primrec.snd.comp Primrec.snd)).comp (hhd.comp hfilt)

private def encHeldRaw (numStates numAlpha c q a k : ℕ) : ℕ :=
  (numStates + 1) * (c + 2) + ((q * numAlpha + a) * (c + 2) + k)

private def plainEdgeRaw (numStates numAlpha c : ℕ) (trans : List (ℕ × ℕ × ℕ)) (q k a : ℕ) :
    ℕ × ℕ :=
  match lookupTransRaw numStates trans q a with
  | some q' => (encPlain c q k, encPlain c q' k)
  | none => (encPlain c q k, encHeldRaw numStates numAlpha c q a k)

private def heldEdgeRaw (numStates numAlpha c : ℕ) (trans : List (ℕ × ℕ × ℕ)) (q a k b : ℕ) :
    Option (ℕ × ℕ) :=
  match lookupTransRaw numStates trans q b with
  | none => none
  | some q' =>
    let k' := min (k + 1) (c + 1)
    match lookupTransRaw numStates trans q' a with
    | some q'' => some (encHeldRaw numStates numAlpha c q a k, encPlain c q'' k')
    | none => some (encHeldRaw numStates numAlpha c q a k,
        encHeldRaw numStates numAlpha c q' a k')

private def counterEdgesRaw (numStates numAlpha c : ℕ) (trans : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  ((List.range (numStates + 1)).flatMap fun q ↦
    (List.range (c + 2)).flatMap fun k ↦
      (List.range numAlpha).map fun a ↦ plainEdgeRaw numStates numAlpha c trans q k a) ++
  ((List.range (numStates + 1)).flatMap fun q ↦
    (List.range numAlpha).flatMap fun a ↦
      (List.range (c + 2)).flatMap fun k ↦
        (List.range numAlpha).filterMap fun b ↦ heldEdgeRaw numStates numAlpha c trans q a k b)

private lemma counterEdges_eq_raw (M : FinDFATL) (c : ℕ) :
    counterEdges M c = counterEdgesRaw M.numStates M.numAlpha c M.trans := rfl

private lemma primrec_encPlain : Primrec (fun t : ℕ × ℕ × ℕ ↦ encPlain t.1 t.2.1 t.2.2) := by
  unfold encPlain
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
    (Primrec.snd.comp Primrec.snd)

private lemma primrec_encHeldRaw :
    Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦
      encHeldRaw t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold encHeldRaw
  have hn : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.1.1) := Primrec.fst.comp Primrec.fst
  have hα : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hc2 := Primrec.nat_add.comp hc (Primrec.const 2)
  have hbase := Primrec.nat_mul.comp (Primrec.succ.comp hn) hc2
  have hqa := Primrec.nat_add.comp (Primrec.nat_mul.comp hq hα) ha
  exact Primrec.nat_add.comp hbase (Primrec.nat_add.comp (Primrec.nat_mul.comp hqa hc2) hk)

private abbrev RawCtx := (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)

private lemma primrec_plainEdgeRaw :
    Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦
      plainEdgeRaw t.1.1.1.1 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2 t.1.2.1 t.1.2.2 t.2) := by
  have hctx : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.1) := Primrec.fst.comp Primrec.fst
  have hns : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.1.1) := Primrec.fst.comp hctx
  have hn : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.1.1.1) := Primrec.fst.comp hns
  have hc : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hns)
  have htr : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.1.2) := Primrec.snd.comp hctx
  have hq : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ t.2) := Primrec.snd
  have hopt := primrec_lookupTransRaw.comp ((hn.pair htr).pair (hq.pair ha))
  have hisSome : PrimrecPred (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦
      (lookupTransRaw t.1.1.1.1 t.1.1.2 t.1.2.1 t.2).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hopt) (Primrec.const true)
  have hq' := Primrec.option_getD.comp hopt (Primrec.const 0)
  have hsrc := primrec_encPlain.comp (hc.pair (hq.pair hk))
  have hthen := hsrc.pair (primrec_encPlain.comp (hc.pair (hq'.pair hk)))
  have helse := hsrc.pair (primrec_encHeldRaw.comp (hns.pair (hq.pair (ha.pair hk))))
  refine (Primrec.ite hisSome hthen helse).of_eq fun t ↦ ?_
  unfold plainEdgeRaw
  cases lookupTransRaw t.1.1.1.1 t.1.1.2 t.1.2.1 t.2 <;> simp

private lemma primrec_heldEdgeRaw :
    Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦
      heldEdgeRaw u.1.1.1.1.1 u.1.1.1.1.2.1 u.1.1.1.1.2.2 u.1.1.1.2
        u.1.1.2.1 u.1.1.2.2 u.1.2 u.2) := by
  have hctx : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hns : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1.1) := Primrec.fst.comp hctx
  have hn : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1.1.1) := Primrec.fst.comp hns
  have hc : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hns)
  have htr : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.1.2) := Primrec.snd.comp hctx
  have hq : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ha : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hk : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦ u.2) := Primrec.snd
  have ho1 := primrec_lookupTransRaw.comp ((hn.pair htr).pair (hq.pair hb))
  have his1 : PrimrecPred (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦
      (lookupTransRaw u.1.1.1.1.1 u.1.1.1.2 u.1.1.2.1 u.2).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho1) (Primrec.const true)
  have hq' := Primrec.option_getD.comp ho1 (Primrec.const 0)
  have ho2 := primrec_lookupTransRaw.comp ((hn.pair htr).pair (hq'.pair ha))
  have his2 : PrimrecPred (fun u : ((RawCtx × ℕ × ℕ) × ℕ) × ℕ ↦
      (lookupTransRaw u.1.1.1.1.1 u.1.1.1.2
        ((lookupTransRaw u.1.1.1.1.1 u.1.1.1.2 u.1.1.2.1 u.2).getD 0) u.1.1.2.2).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho2) (Primrec.const true)
  have hq'' := Primrec.option_getD.comp ho2 (Primrec.const 0)
  have hk' := Primrec.nat_min.comp (Primrec.succ.comp hk) (Primrec.succ.comp hc)
  have hsrc := primrec_encHeldRaw.comp (hns.pair (hq.pair (ha.pair hk)))
  have hdst1 := primrec_encPlain.comp (hc.pair (hq''.pair hk'))
  have hdst2 := primrec_encHeldRaw.comp (hns.pair (hq'.pair (ha.pair hk')))
  have hinner := Primrec.option_some.comp (hsrc.pair (Primrec.ite his2 hdst1 hdst2))
  refine (Primrec.ite his1 hinner (Primrec.const none)).of_eq fun u ↦ ?_
  unfold heldEdgeRaw
  cases h1 : lookupTransRaw u.1.1.1.1.1 u.1.1.1.2 u.1.1.2.1 u.2 with
  | none => simp
  | some q' =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    cases lookupTransRaw u.1.1.1.1.1 u.1.1.1.2 q' u.1.1.2.2 <;> simp

private def plainEdgesA (ctx : RawCtx) (q k : ℕ) : List (ℕ × ℕ) :=
  (List.range ctx.1.2.1).map fun a ↦ plainEdgeRaw ctx.1.1 ctx.1.2.1 ctx.1.2.2 ctx.2 q k a

private def plainEdgesK (ctx : RawCtx) (q : ℕ) : List (ℕ × ℕ) :=
  (List.range (ctx.1.2.2 + 2)).flatMap fun k ↦ plainEdgesA ctx q k

private def heldEdgesB (ctx : RawCtx) (q a k : ℕ) : List (ℕ × ℕ) :=
  (List.range ctx.1.2.1).filterMap fun b ↦ heldEdgeRaw ctx.1.1 ctx.1.2.1 ctx.1.2.2 ctx.2 q a k b

private def heldEdgesK (ctx : RawCtx) (q a : ℕ) : List (ℕ × ℕ) :=
  (List.range (ctx.1.2.2 + 2)).flatMap fun k ↦ heldEdgesB ctx q a k

private def heldEdgesA (ctx : RawCtx) (q : ℕ) : List (ℕ × ℕ) :=
  (List.range ctx.1.2.1).flatMap fun a ↦ heldEdgesK ctx q a

private lemma primrec_counterEdgesRaw :
    Primrec (fun ctx : RawCtx ↦ counterEdgesRaw ctx.1.1 ctx.1.2.1 ctx.1.2.2 ctx.2) := by
  have hn : Primrec (fun ctx : RawCtx ↦ ctx.1.1) := Primrec.fst.comp Primrec.fst
  have hα : Primrec (fun ctx : RawCtx ↦ ctx.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun ctx : RawCtx ↦ ctx.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp_a : Primrec (fun t : RawCtx × ℕ × ℕ ↦ plainEdgesA t.1 t.2.1 t.2.2) :=
    Primrec.list_map (Primrec.list_range.comp (hα.comp Primrec.fst)) primrec_plainEdgeRaw
  have hp_k : Primrec (fun t : RawCtx × ℕ ↦ plainEdgesK t.1 t.2) := by
    have h1 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    have h2 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
    have h3 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.2) := Primrec.snd
    have hg : Primrec₂ (fun (t : RawCtx × ℕ) (k : ℕ) ↦ plainEdgesA t.1 t.2 k) :=
      (hp_a.comp (h1.pair (h2.pair h3))).of_eq fun _ ↦ rfl
    have hmap := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_add.comp (hc.comp Primrec.fst) (Primrec.const 2))) hg
    exact (Primrec.list_flatten.comp hmap).of_eq fun t ↦ by simp [plainEdgesK, List.flatMap]
  have hplain : Primrec (fun ctx : RawCtx ↦
      (List.range (ctx.1.1 + 1)).flatMap fun q ↦ plainEdgesK ctx q) := by
    have hmap := Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hn)) hp_k
    exact (Primrec.list_flatten.comp hmap).of_eq fun ctx ↦ by simp [List.flatMap]
  have hh_b : Primrec (fun t : (RawCtx × ℕ × ℕ) × ℕ ↦ heldEdgesB t.1.1 t.1.2.1 t.1.2.2 t.2) := by
    have hg : Primrec₂ (fun (t : (RawCtx × ℕ × ℕ) × ℕ) (b : ℕ) ↦
        (heldEdgeRaw t.1.1.1.1 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2 t.1.2.1 t.1.2.2 t.2 b).toList) :=
      (Primrec.optionToList.comp primrec_heldEdgeRaw).of_eq fun _ ↦ rfl
    have hmap := Primrec.list_map
      (Primrec.list_range.comp (hα.comp (Primrec.fst.comp Primrec.fst))) hg
    refine (Primrec.list_flatten.comp hmap).of_eq fun t ↦ ?_
    change ((List.range t.1.1.1.2.1).map fun b ↦
      (heldEdgeRaw t.1.1.1.1 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2
        t.1.2.1 t.1.2.2 t.2 b).toList).flatten =
      (List.range t.1.1.1.2.1).filterMap fun b ↦
        heldEdgeRaw t.1.1.1.1 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2 t.1.2.1 t.1.2.2 t.2 b
    generalize List.range t.1.1.1.2.1 = l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.filterMap_cons]
      cases heldEdgeRaw t.1.1.1.1 t.1.1.1.2.1 t.1.1.1.2.2 t.1.1.2 t.1.2.1 t.1.2.2 t.2 x <;>
        simp [ih]
  have hh_k : Primrec (fun t : RawCtx × ℕ × ℕ ↦ heldEdgesK t.1 t.2.1 t.2.2) := by
    have hg : Primrec₂ (fun (t : RawCtx × ℕ × ℕ) (k : ℕ) ↦ heldEdgesB t.1 t.2.1 t.2.2 k) :=
      hh_b.of_eq fun _ ↦ rfl
    have hmap := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_add.comp (hc.comp Primrec.fst) (Primrec.const 2))) hg
    exact (Primrec.list_flatten.comp hmap).of_eq fun t ↦ by simp [heldEdgesK, List.flatMap]
  have hh_a : Primrec (fun t : RawCtx × ℕ ↦ heldEdgesA t.1 t.2) := by
    have h1 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    have h2 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
    have h3 : Primrec (fun p : (RawCtx × ℕ) × ℕ ↦ p.2) := Primrec.snd
    have hg : Primrec₂ (fun (t : RawCtx × ℕ) (a : ℕ) ↦ heldEdgesK t.1 t.2 a) :=
      (hh_k.comp (h1.pair (h2.pair h3))).of_eq fun _ ↦ rfl
    have hmap := Primrec.list_map (Primrec.list_range.comp (hα.comp Primrec.fst)) hg
    exact (Primrec.list_flatten.comp hmap).of_eq fun t ↦ by simp [heldEdgesA, List.flatMap]
  have hheld : Primrec (fun ctx : RawCtx ↦
      (List.range (ctx.1.1 + 1)).flatMap fun q ↦ heldEdgesA ctx q) := by
    have hmap := Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hn)) hh_a
    exact (Primrec.list_flatten.comp hmap).of_eq fun ctx ↦ by simp [List.flatMap]
  exact (Primrec.list_append.comp hplain hheld).of_eq fun ctx ↦ rfl

private def reachListRaw (p : RawDFATL × ℕ) : List ℕ :=
  let numStates := p.1.1
  let numAlpha := p.1.2.1
  let start := p.1.2.2.1
  let trans := p.1.2.2.2.2
  let c := p.2
  let tot := (numStates + 1) * (c + 2) + (numStates + 1) * numAlpha * (c + 2)
  listReachable (counterEdgesRaw numStates numAlpha c trans)
    [encPlain c (start % (numStates + 1)) 0] tot

private lemma primrec_reachListRaw : Primrec reachListRaw := by
  have hn : Primrec (fun p : RawDFATL × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hα : Primrec (fun p : RawDFATL × ℕ ↦ p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hst : Primrec (fun p : RawDFATL × ℕ ↦ p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have htr : Primrec (fun p : RawDFATL × ℕ ↦ p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hc : Primrec (fun p : RawDFATL × ℕ ↦ p.2) := Primrec.snd
  have hedges := primrec_counterEdgesRaw.comp ((hn.pair (hα.pair hc)).pair htr)
  have hinit := Primrec.list_cons.comp
    (primrec_encPlain.comp (hc.pair
      ((Primrec.nat_mod.comp hst (Primrec.succ.comp hn)).pair (Primrec.const 0))))
    (Primrec.const [])
  have h1 := Primrec.succ.comp hn
  have h2 := Primrec.nat_add.comp hc (Primrec.const 2)
  have htot := Primrec.nat_add.comp (Primrec.nat_mul.comp h1 h2)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 hα) h2)
  exact primrec_listReachable.comp ((hedges.pair hinit).pair htot)

/-- **Theorem (`main.tex:589-592`)**: Given a finite deterministic FATL `M` and an integer `c`,
it is algorithmically decidable (indeed primitive recursive) whether `jc_M(n) ≤ c` for all `n`. -/
theorem computablePred_dfatl_jc_le :
    ComputablePred (fun p : FinDFATL × ℕ ↦ ∀ n, p.1.toDFATL.toFATL.jc n ≤ p.2) := by
  have hmem_reach : PrimrecRel (fun (x : ℕ) (l : List ℕ) ↦ x ∈ l) := by
    have h2 := PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))
    refine (h2.comp Primrec.snd Primrec.fst).of_eq ?_
    intro ⟨x, l⟩
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hpred_q : PrimrecRel (fun (q : ℕ) (p : RawDFATL × ℕ) ↦
      q < p.1.1 + 1 ∧ encPlain p.2 q (p.2 + 1) ∈ reachListRaw p) := by
    have hlt : PrimrecRel (fun (q : ℕ) (p : RawDFATL × ℕ) ↦ q < p.1.1 + 1) :=
      PrimrecRel.comp Primrec.nat_lt Primrec.fst
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    have hq : Primrec (fun t : ℕ × RawDFATL × ℕ ↦ t.1) := Primrec.fst
    have hc : Primrec (fun t : ℕ × RawDFATL × ℕ ↦ t.2.2) := Primrec.snd.comp Primrec.snd
    have henc : Primrec (fun t : ℕ × RawDFATL × ℕ ↦ encPlain t.2.2 t.1 (t.2.2 + 1)) :=
      (primrec_encPlain.comp (hc.pair (hq.pair (Primrec.succ.comp hc)))).of_eq fun _ ↦ rfl
    have hmem : PrimrecRel (fun (q : ℕ) (p : RawDFATL × ℕ) ↦
        encPlain p.2 q (p.2 + 1) ∈ reachListRaw p) :=
      hmem_reach.comp henc (primrec_reachListRaw.comp Primrec.snd)
    exact PrimrecPred.and hlt hmem
  have hacc : Primrec (fun p : RawDFATL × ℕ ↦ p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hex_raw : PrimrecPred (fun p : RawDFATL × ℕ ↦
      ∃ q ∈ p.1.2.2.2.1, q < p.1.1 + 1 ∧ encPlain p.2 q (p.2 + 1) ∈ reachListRaw p) :=
    (PrimrecRel.exists_mem_list hpred_q).comp hacc Primrec.id
  have htoRaw : Primrec (fun p : FinDFATL × ℕ ↦ (finDFATLEquiv p.1, p.2)) :=
    ((Primrec.of_equiv (e := finDFATLEquiv)).comp Primrec.fst).pair Primrec.snd
  have hex : PrimrecPred (fun p : FinDFATL × ℕ ↦
      ∃ q ∈ p.1.accept, q < p.1.numStates + 1 ∧
        encPlain p.2 q (p.2 + 1) ∈ reachListRaw (finDFATLEquiv p.1, p.2)) :=
    hex_raw.comp htoRaw
  have hpp : PrimrecPred (fun p : FinDFATL × ℕ ↦ ∀ n, p.1.toDFATL.toFATL.jc n ≤ p.2) :=
    hex.not.of_eq fun p ↦ (jc_le_iff_not_reachable p.1 p.2).symm
  rcases hpp with ⟨inst, hpr⟩
  exact ⟨inst, hpr.to_comp⟩

end FinDFATL

end Papers.arxiv_2309_02749

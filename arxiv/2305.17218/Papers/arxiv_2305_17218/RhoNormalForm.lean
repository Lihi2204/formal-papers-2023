module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.RhoCalculus
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Normal-Form Characterization and Step Inversion for the ρ-Calculus Target

This module proves a complete normal-form characterization (`scopeView` / `reconstruct`) of
structural congruence `RhoCong` and exact step inversion (`rhoStep_scopeStep`) for ρ-calculus
processes restricting at most one private synchronization channel `s`.

## Main definitions

- `RhoProc.NoOtherNew` / `RhoProc.NoDeepOtherNew`: restriction-scope hygiene invariants.
- `RhoProc.bindSync` / `RhoProc.scopeView` / `RhoProc.reconstruct`: canonical `(freeAtoms,
  syncBundles)` normal form for `RhoCong`.
- `RhoProc.BaseStep` / `RhoProc.ScopeStep`: atomic reduction steps and their exact action on
  `scopeView`.

## Main results

- `RhoProc.scopeView_of_cong` and `RhoProc.cong_reconstruct`: soundness and completeness of
  `scopeView` modulo `RhoCong`.
- `RhoProc.rhoStep_scopeStep`: every `RhoStep` induces a `ScopeStep` on `scopeView`.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

namespace RhoProc

section NoOtherNewSection

variable {Chan : Type u} {Z : Type v} {ProcId : Type w}

/-- A process is atomic if it is neither `nil`, nor `par`, nor `new`. -/
@[expose]
def IsAtomic : RhoProc Chan Z ProcId → Prop
  | .nil | .par _ _ | .new _ _ => False
  | .ground _ | .var _ | .send _ _ | .drop _ | .choice _ | .ite _ _ _ | .call _ => True

/-- A process contains syntactically no `new x` binder with `x ≠ s` anywhere inside it. -/
@[expose]
def NoOtherNew (s : Chan) : RhoProc Chan Z ProcId → Prop
  | .nil | .ground _ | .var _ | .call _ => True
  | .send _ m => NoOtherNew s m
  | .drop p => NoOtherNew s p
  | .par p q => NoOtherNew s p ∧ NoOtherNew s q
  | .ite _ p q => NoOtherNew s p ∧ NoOtherNew s q
  | .new x p => x = s ∧ NoOtherNew s p
  | .choice bs => NoOtherNewBranches s bs
where
  /-- Absence of non-`s` restrictions inside a linear-join guard list. -/
  NoOtherNewGuard (s : Chan) : List (Chan × Option (RhoProc Chan Z ProcId)) → Prop
    | [] => True
    | (_, none) :: rest => NoOtherNewGuard s rest
    | (_, some p) :: rest => NoOtherNew s p ∧ NoOtherNewGuard s rest
  /-- Absence of non-`s` restrictions across guarded summation branches. -/
  NoOtherNewBranches (s : Chan) :
      List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId) → Prop
    | [] => True
    | (g, body) :: rest =>
        NoOtherNewGuard s g ∧ NoOtherNew s body ∧ NoOtherNewBranches s rest

theorem noOtherNew_parList {s : Chan} {ps : List (RhoProc Chan Z ProcId)}
    (h : ∀ p ∈ ps, NoOtherNew s p) : NoOtherNew s (parList ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨h p (by simp), ih (fun q hq ↦ h q (by simp [hq]))⟩

theorem noOtherNew_parSends {s : Chan} {sends : List (Chan × RhoProc Chan Z ProcId)}
    (h : ∀ e ∈ sends, NoOtherNew s e.2) : NoOtherNew s (parSends sends) := by
  induction sends with
  | nil => trivial
  | cons e rest ih =>
      rcases e with ⟨c, m⟩
      exact ⟨h (c, m) (by simp), ih (fun e' he' ↦ h e' (by simp [he']))⟩

theorem noOtherNew_sendVars (s c : Chan) :
    ∀ (start n : ℕ), NoOtherNew (Z := Z) (ProcId := ProcId) s (sendVars c start n)
  | _, 0 => trivial
  | start, n + 1 => ⟨trivial, noOtherNew_sendVars s c (start + 1) n⟩

theorem noOtherNew_mem_branches {s : Chan}
    {bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)}
    (hbs : NoOtherNew.NoOtherNewBranches s bs) {g body} (hmem : (g, body) ∈ bs) :
    NoOtherNew s body := by
  induction bs with
  | nil => cases hmem
  | cons b rest ih =>
      rcases b with ⟨g', body'⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hmem'
      · cases hEq; exact hbs.2.1
      · exact ih hbs.2.2 hmem'

mutual
  theorem noOtherNew_substAt {s : Chan} {depth : ℕ} {env : List (RhoProc Chan Z ProcId)}
      (p : RhoProc Chan Z ProcId) (hp : NoOtherNew s p)
      (henv : ∀ m ∈ env, NoOtherNew s m) :
      NoOtherNew s (substAt depth env p) := by
    cases p with
    | nil | ground _ | call _ => trivial
    | var idx =>
        simp only [substAt]
        split_ifs with hlt
        · trivial
        · cases hget : env[idx - depth]? with
          | none => trivial
          | some m => exact henv m (List.mem_of_getElem? hget)
    | send _ m => exact noOtherNew_substAt m hp henv
    | drop p' => exact noOtherNew_substAt p' hp henv
    | par p₁ p₂ => exact ⟨noOtherNew_substAt p₁ hp.1 henv, noOtherNew_substAt p₂ hp.2 henv⟩
    | ite _ p₁ p₂ => exact ⟨noOtherNew_substAt p₁ hp.1 henv, noOtherNew_substAt p₂ hp.2 henv⟩
    | new x p' => exact ⟨hp.1, noOtherNew_substAt p' hp.2 henv⟩
    | choice bs => exact noOtherNew_substBranches bs hp henv
  termination_by sizeOf p

  private theorem noOtherNew_substGuard {s : Chan} {depth : ℕ}
      {env : List (RhoProc Chan Z ProcId)} :
      ∀ (g : List (Chan × Option (RhoProc Chan Z ProcId))),
        NoOtherNew.NoOtherNewGuard s g → (∀ m ∈ env, NoOtherNew s m) →
        NoOtherNew.NoOtherNewGuard s (substAt.substGuard depth env g)
    | [], _, _ => trivial
    | (_, none) :: rest, hg, henv => noOtherNew_substGuard rest hg henv
    | (_, some p) :: rest, hg, henv =>
        ⟨noOtherNew_substAt p hg.1 henv, noOtherNew_substGuard rest hg.2 henv⟩
  termination_by g => sizeOf g

  private theorem noOtherNew_substBranches {s : Chan} {depth : ℕ}
      {env : List (RhoProc Chan Z ProcId)} :
      ∀ (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)),
        NoOtherNew.NoOtherNewBranches s bs → (∀ m ∈ env, NoOtherNew s m) →
        NoOtherNew.NoOtherNewBranches s (substAt.substBranches depth env bs)
    | [], _, _ => trivial
    | (g, body) :: rest, hbs, henv =>
        ⟨noOtherNew_substGuard g hbs.1 henv, noOtherNew_substAt body hbs.2.1 henv,
          noOtherNew_substBranches rest hbs.2.2 henv⟩
  termination_by bs => sizeOf bs
end

end NoOtherNewSection

section ScopeNormalForm

variable {Chan : Type u} {Z : Type v} {ProcId : Type w} [DecidableEq Chan]

/-- Top-level `RhoCong`-invariant relaxation of `NoOtherNew`: top-level `new x p` with `x ≠ s`
must be inactive (`x ∉ freeChans p`), while subterms under `send`/`drop`/`ite`/`choice` satisfy
`NoOtherNew s`. -/
@[expose]
def NoDeepOtherNew (callFree : ProcId → Finset Chan) (s : Chan) :
    RhoProc Chan Z ProcId → Prop
  | .nil | .ground _ | .var _ | .call _ => True
  | .send _ m => NoOtherNew s m
  | .drop p => NoOtherNew s p
  | .par p q => NoDeepOtherNew callFree s p ∧ NoDeepOtherNew callFree s q
  | .ite _ p q => NoOtherNew s p ∧ NoOtherNew s q
  | .new x p => (x = s ∨ x ∉ freeChans callFree p) ∧ NoDeepOtherNew callFree s p
  | .choice bs => NoOtherNew.NoOtherNewBranches s bs

theorem NoOtherNew.toNoDeepOtherNew {callFree : ProcId → Finset Chan} {s : Chan}
    {p : RhoProc Chan Z ProcId} (h : NoOtherNew s p) :
    NoDeepOtherNew callFree s p := by
  cases p with
  | nil | ground _ | var _ | call _ => trivial
  | send _ _ | drop _ | choice _ => exact h
  | ite _ _ _ => exact h
  | par p q => exact ⟨NoOtherNew.toNoDeepOtherNew h.1, NoOtherNew.toNoDeepOtherNew h.2⟩
  | new x p => exact ⟨Or.inl h.1, NoOtherNew.toNoDeepOtherNew h.2⟩

theorem noOtherNew_env_of_matchGuard {callFree : ProcId → Finset Chan} {s : Chan}
    {g : List (Chan × Option (RhoProc Chan Z ProcId))}
    {sends : List (Chan × RhoProc Chan Z ProcId)}
    {env : List (RhoProc Chan Z ProcId)}
    (hm : MatchGuard g sends env)
    (hsends : NoDeepOtherNew callFree s (parSends sends)) :
    ∀ m ∈ env, NoOtherNew s m := by
  induction hm with
  | nil => intro m hm; cases hm
  | exact _ ih => exact ih hsends.2
  | bind _ ih =>
      intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hsends.1
      · exact ih hsends.2 m hm'

theorem noDeepOtherNew_of_cong {callFree : ProcId → Finset Chan} {s : Chan}
    {p q : RhoProc Chan Z ProcId} (h : RhoCong callFree p q) :
    NoDeepOtherNew callFree s p ↔ NoDeepOtherNew callFree s q := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_congr _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | new_congr hc ih =>
      simp only [NoDeepOtherNew, freeChans_of_cong hc, ih]
  | par_comm _ _ => exact and_comm
  | par_assoc _ _ _ => exact and_assoc
  | par_nil _ => simp [NoDeepOtherNew]
  | new_nil _ => simp [NoDeepOtherNew]
  | new_idem x p =>
      simp only [NoDeepOtherNew, freeChans_new, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, not_false_eq_true, or_true, true_and]
  | new_swap x y p =>
      simp only [NoDeepOtherNew, freeChans_new, Finset.mem_erase]
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hxs : x = s <;> by_cases hys : y = s
        · simp [hxs, hys]
        · simp [hxs, hys]
        · simp [hxs, hys]
        · simp [hxs, hys, hxy, Ne.symm hxy]; tauto
  | new_extrude hx =>
      rename_i x p q
      simp only [NoDeepOtherNew, freeChans_par, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hxs | hxp, hp⟩, hq⟩
        · exact ⟨Or.inl hxs, hp, hq⟩
        · exact ⟨Or.inr ⟨hxp, hx⟩, hp, hq⟩
      · rintro ⟨hxs | ⟨hxp, _⟩, hp, hq⟩
        · exact ⟨⟨Or.inl hxs, hp⟩, hq⟩
        · exact ⟨⟨Or.inr hxp, hp⟩, hq⟩

/-- Bind all `s`-bearing free atoms into a single `new s` bundle if any exist. -/
@[expose]
def bindSync (callFree : ProcId → Finset Chan) (s : Chan)
    (view : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))) :
    Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId)) :=
  let hasS := view.1.filter (fun a ↦ s ∈ freeChans callFree a)
  let noS := view.1.filter (fun a ↦ s ∉ freeChans callFree a)
  if hasS.card = 0 then (noS, view.2) else (noS, hasS ::ₘ view.2)

/-- Canonical `s`-scoped normal form of a process with no active non-`s` restrictions:
returns `(freeAtoms, syncBundles)` where `freeAtoms` are atoms outside `new s` and each
`B ∈ syncBundles` is a nonempty multiset of `s`-bearing atoms under one `new s` scope. -/
@[expose]
def scopeView (callFree : ProcId → Finset Chan) (s : Chan) :
    RhoProc Chan Z ProcId →
      Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))
  | .nil => (0, 0)
  | .par p q =>
      let vp := scopeView callFree s p
      let vq := scopeView callFree s q
      (vp.1 + vq.1, vp.2 + vq.2)
  | .new x p =>
      if x = s then bindSync callFree s (scopeView callFree s p)
      else scopeView callFree s p
  | p => ({p}, 0)

theorem scopeView_atomic {callFree : ProcId → Finset Chan} {s : Chan}
    {p : RhoProc Chan Z ProcId} (h : IsAtomic p) :
    scopeView callFree s p = ({p}, 0) := by
  cases p <;> simp_all [IsAtomic, scopeView]

theorem scopeView_parList (callFree : ProcId → Finset Chan) (s : Chan)
    (ps : List (RhoProc Chan Z ProcId)) (hat : ∀ p ∈ ps, IsAtomic p) :
    scopeView callFree s (parList ps) = ((ps : Multiset _), 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hp := hat p (by simp)
      have hps := ih (fun q hq ↦ hat q (by simp [hq]))
      simp only [parList_cons, scopeView, scopeView_atomic hp, hps]
      exact Prod.ext (Multiset.singleton_add p (ps : Multiset _)) (add_zero _)

theorem scopeView_parSends (callFree : ProcId → Finset Chan) (s : Chan)
    (sends : List (Chan × RhoProc Chan Z ProcId)) :
    scopeView callFree s (parSends sends) =
      (((sends.map fun e ↦ RhoProc.send e.1 e.2) : Multiset _), 0) := by
  rw [parSends_eq_parList]
  exact scopeView_parList callFree s _ (by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
    trivial)

theorem mem_freeChans_sync_iff_scopeView {callFree : ProcId → Finset Chan} {s : Chan}
    {p : RhoProc Chan Z ProcId} (hno : NoDeepOtherNew callFree s p) :
    s ∈ freeChans callFree p ↔ ∃ a ∈ (scopeView callFree s p).1, s ∈ freeChans callFree a := by
  cases p with
  | nil => simp [scopeView]
  | ground _ | var _ | send _ _ | drop _ | choice _ | ite _ _ _ | call _ =>
      simp [scopeView]
  | par p q =>
      simp only [freeChans_par, Finset.mem_union, scopeView, Multiset.mem_add]
      rw [mem_freeChans_sync_iff_scopeView hno.1, mem_freeChans_sync_iff_scopeView hno.2]
      exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hs⟩ ↦ ⟨a, Or.inl ha, hs⟩)
          (fun ⟨a, ha, hs⟩ ↦ ⟨a, Or.inr ha, hs⟩),
        fun ⟨a, ha, hs⟩ ↦ ha.elim (fun hp ↦ Or.inl ⟨a, hp, hs⟩) (fun hq ↦ Or.inr ⟨a, hq, hs⟩)⟩
  | new x p =>
      simp only [freeChans_new, Finset.mem_erase, scopeView]
      by_cases hxs : x = s
      · subst x
        simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff, not_exists,
          not_and]
        intro a ha
        simp only [bindSync] at ha
        split_ifs at ha <;> exact (Multiset.mem_filter.mp ha).2
      · simp only [hxs, ↓reduceIte, ne_eq, Ne.symm hxs, not_false_eq_true, true_and]
        exact mem_freeChans_sync_iff_scopeView hno.2

theorem scopeView_of_cong {callFree : ProcId → Finset Chan} {s : Chan}
    {p q : RhoProc Chan Z ProcId} (hno : NoDeepOtherNew callFree s p)
    (h : RhoCong callFree p q) :
    scopeView callFree s p = scopeView callFree s q := by
  induction h with
  | refl _ => rfl
  | symm hc ih => exact (ih ((noDeepOtherNew_of_cong hc).mpr hno)).symm
  | trans hc₁ _ ih₁ ih₂ =>
      exact (ih₁ hno).trans (ih₂ ((noDeepOtherNew_of_cong hc₁).mp hno))
  | par_congr _ _ ih₁ ih₂ =>
      simp only [scopeView, ih₁ hno.1, ih₂ hno.2]
  | new_congr _ ih =>
      simp only [scopeView, ih hno.2]
  | par_comm _ _ =>
      simp only [scopeView]
      exact Prod.ext (add_comm _ _) (add_comm _ _)
  | par_assoc _ _ _ =>
      simp only [scopeView]
      exact Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  | par_nil _ =>
      simp only [scopeView, add_zero]
  | new_nil x =>
      simp only [scopeView]
      split_ifs <;> simp [bindSync]
  | new_idem x p =>
      simp only [scopeView]
      by_cases hxs : x = s
      · subst x
        simp only [↓reduceIte, bindSync]
        split_ifs with h1 h2 h3
        · congr 1
          rw [Multiset.filter_filter]
          congr 1; ext a; simp
        · exfalso
          rw [Multiset.filter_filter] at h2
          simp at h2
        · congr 1
          rw [Multiset.filter_filter]
          congr 1; ext a; simp
        · exfalso
          rw [Multiset.filter_filter] at h3
          simp at h3
      · simp [hxs]
  | new_swap x y p =>
      simp only [scopeView]
      by_cases hxs : x = s <;> by_cases hys : y = s <;> simp [hxs, hys]
  | new_extrude hx =>
      rename_i x p q
      simp only [scopeView]
      by_cases hxs : x = s
      · subst x
        have hqno : ∀ a ∈ (scopeView callFree s q).1, s ∉ freeChans callFree a := by
          intro a ha hs
          exact hx ((mem_freeChans_sync_iff_scopeView hno.2).mpr ⟨a, ha, hs⟩)
        have hqHas : (scopeView callFree s q).1.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
          Multiset.filter_eq_nil.mpr hqno
        have hqNo : (scopeView callFree s q).1.filter (fun a ↦ s ∉ freeChans callFree a) =
            (scopeView callFree s q).1 :=
          Multiset.filter_eq_self.mpr hqno
        simp only [↓reduceIte, bindSync, Multiset.filter_add, hqHas, hqNo, add_zero]
        by_cases hcard :
            ((scopeView callFree s p).1.filter (fun a ↦ s ∈ freeChans callFree a)).card = 0
        · simp [hcard]
        · simp [hcard, Multiset.cons_add]
      · simp [hxs]

/-- Parallel composition of a multiset of processes (well-defined up to `RhoCong`). -/
noncomputable def parOfMultiset (m : Multiset (RhoProc Chan Z ProcId)) :
    RhoProc Chan Z ProcId :=
  parList m.toList

theorem cong_parOfMultiset_coe {callFree : ProcId → Finset Chan}
    (l : List (RhoProc Chan Z ProcId)) :
    RhoCong callFree (parOfMultiset (l : Multiset _)) (parList l) := by
  exact RhoCong.parList_perm (Multiset.coe_eq_coe.mp
    (Multiset.coe_toList (l : Multiset (RhoProc Chan Z ProcId))))

theorem cong_parOfMultiset_zero {callFree : ProcId → Finset Chan} :
    RhoCong callFree (parOfMultiset (0 : Multiset (RhoProc Chan Z ProcId))) .nil :=
  cong_parOfMultiset_coe []

theorem cong_parOfMultiset_singleton {callFree : ProcId → Finset Chan}
    (a : RhoProc Chan Z ProcId) :
    RhoCong callFree (parOfMultiset ({a} : Multiset _)) a :=
  .trans (cong_parOfMultiset_coe [a]) (.par_nil a)

theorem cong_parOfMultiset_add {callFree : ProcId → Finset Chan}
    (m₁ m₂ : Multiset (RhoProc Chan Z ProcId)) :
    RhoCong callFree (parOfMultiset (m₁ + m₂)) (.par (parOfMultiset m₁) (parOfMultiset m₂)) := by
  induction m₁ using Multiset.induction_on with
  | empty =>
      rw [zero_add]
      exact .symm (.trans (.par_congr cong_parOfMultiset_zero (.refl _)) (.nil_par _))
  | cons a m₁ ih =>
      have h1 : RhoCong callFree (parOfMultiset (a ::ₘ m₁)) (.par a (parOfMultiset m₁)) := by
        obtain ⟨l, hl⟩ := Quotient.exists_rep m₁
        rw [← hl]
        exact .trans (cong_parOfMultiset_coe (a :: l))
          (.par_congr (.refl a) (.symm (cong_parOfMultiset_coe l)))
      have h2 : RhoCong callFree (parOfMultiset (a ::ₘ (m₁ + m₂)))
          (.par a (parOfMultiset (m₁ + m₂))) := by
        obtain ⟨l, hl⟩ := Quotient.exists_rep (m₁ + m₂)
        rw [← hl]
        exact .trans (cong_parOfMultiset_coe (a :: l))
          (.par_congr (.refl a) (.symm (cong_parOfMultiset_coe l)))
      rw [Multiset.cons_add]
      exact .trans h2 (.trans (.par_congr (.refl a) ih)
        (.trans (.symm (.par_assoc a (parOfMultiset m₁) (parOfMultiset m₂)))
          (.par_congr (.symm h1) (.refl _))))

theorem cong_parOfMultiset_cons {callFree : ProcId → Finset Chan}
    (a : RhoProc Chan Z ProcId) (m : Multiset (RhoProc Chan Z ProcId)) :
    RhoCong callFree (parOfMultiset (a ::ₘ m)) (.par a (parOfMultiset m)) := by
  rw [← Multiset.singleton_add]
  exact .trans (cong_parOfMultiset_add {a} m)
    (.par_congr (cong_parOfMultiset_singleton a) (.refl _))

omit [DecidableEq Chan] in
theorem noOtherNew_parOfMultiset {s : Chan} (m : Multiset (RhoProc Chan Z ProcId))
    (h : ∀ a ∈ m, NoOtherNew s a) : NoOtherNew s (parOfMultiset m) := by
  refine noOtherNew_parList fun a ha ↦ h a ?_
  rw [← Multiset.coe_toList m]
  exact Multiset.mem_coe.mpr ha

theorem scopeView_parOfMultiset_atomic (callFree : ProcId → Finset Chan) (s : Chan)
    (m : Multiset (RhoProc Chan Z ProcId))
    (h : ∀ a ∈ m, scopeView callFree s a = ({a}, 0)) :
    scopeView callFree s (parOfMultiset m) = (m, 0) := by
  suffices ∀ l : List (RhoProc Chan Z ProcId),
      (∀ a ∈ l, scopeView callFree s a = ({a}, 0)) →
      scopeView callFree s (parList l) = ((l : Multiset _), 0) by
    rw [parOfMultiset, this m.toList fun a ha ↦ h a (by
      rw [← Multiset.coe_toList m]; exact Multiset.mem_coe.mpr ha), Multiset.coe_toList]
  intro l hl
  induction l with
  | nil => simp [scopeView]
  | cons a as ih =>
      simp only [parList_cons, scopeView, hl a (by simp), ih (fun q hq ↦ hl q (by simp [hq])),
        add_zero, Multiset.cons_coe, Multiset.singleton_add]

theorem bindSync_of_all_sync (callFree : ProcId → Finset Chan) (s : Chan)
    (B : Multiset (RhoProc Chan Z ProcId)) (hne : B ≠ 0)
    (hall : ∀ a ∈ B, s ∈ freeChans callFree a) :
    bindSync callFree s (B, 0) = (0, {B}) := by
  have h1 : B.filter (fun a ↦ s ∈ freeChans callFree a) = B :=
    Multiset.filter_eq_self.mpr hall
  have h2 : B.filter (fun a ↦ s ∉ freeChans callFree a) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha hnot ↦ hnot (hall a ha)
  have hcard : B.card ≠ 0 := mt Multiset.card_eq_zero.mp hne
  simp only [bindSync, h1, h2, hcard, ↓reduceIte, Multiset.cons_zero]

theorem bindSync_of_no_sync (callFree : ProcId → Finset Chan) (s : Chan)
    (F : Multiset (RhoProc Chan Z ProcId))
    (hno : ∀ a ∈ F, s ∉ freeChans callFree a) :
    bindSync callFree s (F, 0) = (F, 0) := by
  have h1 : F.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
    Multiset.filter_eq_nil.mpr hno
  have h2 : F.filter (fun a ↦ s ∉ freeChans callFree a) = F :=
    Multiset.filter_eq_self.mpr hno
  have hcard : (F.filter (fun a ↦ s ∈ freeChans callFree a)).card = 0 := by
    rw [h1, Multiset.card_zero]
  simp only [bindSync, hcard, ↓reduceIte, h2]

theorem bindSync_split (callFree : ProcId → Finset Chan) (s : Chan)
    (F B : Multiset (RhoProc Chan Z ProcId))
    (hF : ∀ a ∈ F, s ∉ freeChans callFree a)
    (hB : ∀ a ∈ B, s ∈ freeChans callFree a) (hne : B ≠ 0) :
    bindSync callFree s (F + B, 0) = (F, {B}) := by
  have h1 : (F + B).filter (fun a ↦ s ∈ freeChans callFree a) = B := by
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hF, Multiset.filter_eq_self.mpr hB,
      zero_add]
  have h2 : (F + B).filter (fun a ↦ s ∉ freeChans callFree a) = F := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hF,
      Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hB a ha)), add_zero]
  have hcard : B.card ≠ 0 := mt Multiset.card_eq_zero.mp hne
  simp only [bindSync, h1, h2, hcard, ↓reduceIte, Multiset.cons_zero]

theorem freeChans_parOfMultiset {callFree : ProcId → Finset Chan}
    (m : Multiset (RhoProc Chan Z ProcId)) {x : Chan} :
    x ∈ freeChans callFree (parOfMultiset m) ↔ ∃ a ∈ m, x ∈ freeChans callFree a := by
  induction m using Multiset.induction_on with
  | empty =>
      rw [freeChans_of_cong cong_parOfMultiset_zero]
      simp
  | cons a m ih =>
      rw [freeChans_of_cong (cong_parOfMultiset_cons a m)]
      simp only [freeChans_par, Finset.mem_union, ih, Multiset.mem_cons, exists_eq_or_imp]

/-- Reconstruct a canonical `RhoProc` representative from a `scopeView` normal form. -/
noncomputable def reconstruct (s : Chan)
    (view : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))) :
    RhoProc Chan Z ProcId :=
  .par (parOfMultiset view.1) (parOfMultiset (view.2.map fun b ↦ .new s (parOfMultiset b)))

theorem freeChans_reconstruct_bundles_not_mem {callFree : ProcId → Finset Chan} (s : Chan)
    (S : Multiset (Multiset (RhoProc Chan Z ProcId))) :
    s ∉ freeChans callFree (parOfMultiset (S.map fun b ↦ .new s (parOfMultiset b))) := by
  rw [freeChans_parOfMultiset]
  rintro ⟨a, ha, hs⟩
  rcases Multiset.mem_map.mp ha with ⟨b, _, rfl⟩
  simp at hs

theorem cong_reconstruct {callFree : ProcId → Finset Chan} {s : Chan}
    {p : RhoProc Chan Z ProcId} (hno : NoDeepOtherNew callFree s p) :
    RhoCong callFree p (reconstruct s (scopeView callFree s p)) := by
  cases p with
  | nil =>
      exact .symm (.trans (.par_congr cong_parOfMultiset_zero cong_parOfMultiset_zero) (.par_nil _))
  | ground _ | var _ | send _ _ | drop _ | choice _ | ite _ _ _ | call _ =>
      simp only [scopeView, reconstruct, Multiset.map_zero]
      exact .symm (.trans (.par_congr (cong_parOfMultiset_singleton _) cong_parOfMultiset_zero)
        (.par_nil _))
  | par p q =>
      simp only [scopeView, reconstruct, Multiset.map_add]
      have hp := cong_reconstruct hno.1
      have hq := cong_reconstruct hno.2
      refine .trans (.par_congr hp hq) ?_
      refine .trans ?_ (.par_congr (.symm (cong_parOfMultiset_add _ _))
        (.symm (cong_parOfMultiset_add _ _)))
      exact .trans (.par_assoc _ _ _)
        (.trans (.par_congr (.refl _)
            (.trans (.symm (.par_assoc _ _ _))
              (.trans (.par_congr (.par_comm _ _) (.refl _)) (.par_assoc _ _ _))))
          (.symm (.par_assoc _ _ _)))
  | new x p =>
      by_cases hxs : x = s
      · subst x
        simp only [scopeView]
        have hp := cong_reconstruct hno.2
        set F := (scopeView callFree s p).1
        set S := (scopeView callFree s p).2
        set hasS := F.filter (fun a ↦ s ∈ freeChans callFree a)
        set noS := F.filter (fun a ↦ s ∉ freeChans callFree a)
        have hF : (scopeView callFree s p).1 = noS + hasS := by
          have h := (Multiset.filter_add_not (fun a ↦ s ∈ freeChans callFree a) F).symm
          rw [add_comm] at h
          exact h
        have hnoS_free : s ∉ freeChans callFree (parOfMultiset noS) := by
          rw [freeChans_parOfMultiset]
          rintro ⟨a, ha, hs⟩
          exact (Multiset.mem_filter.mp ha).2 hs
        have hS_free : s ∉ freeChans callFree
            (parOfMultiset (S.map fun b ↦ .new s (parOfMultiset b))) :=
          freeChans_reconstruct_bundles_not_mem s S
        have hstep1 : RhoCong callFree (.new s p)
            (.new s (.par (parOfMultiset hasS)
              (.par (parOfMultiset noS)
                (parOfMultiset (S.map fun b ↦ .new s (parOfMultiset b)))))) := by
          refine .new_congr (.trans hp ?_)
          rw [reconstruct, hF]
          exact .trans (.par_congr (cong_parOfMultiset_add noS hasS) (.refl _))
            (.trans (.par_congr (.par_comm _ _) (.refl _)) (.par_assoc _ _ _))
        have hfreeTail : s ∉ freeChans callFree
            (.par (parOfMultiset noS)
              (parOfMultiset (S.map fun b ↦ .new s (parOfMultiset b)))) := by
          simp [hnoS_free, hS_free]
        have hstep2 : RhoCong callFree (.new s p)
            (.par (.new s (parOfMultiset hasS))
              (.par (parOfMultiset noS)
                (parOfMultiset (S.map fun b ↦ .new s (parOfMultiset b))))) :=
          .trans hstep1 (.symm (.new_extrude hfreeTail))
        simp only [↓reduceIte, bindSync]
        split_ifs with hcard
        · have hzero : hasS = 0 := Multiset.card_eq_zero.mp hcard
          have hnew0 : RhoCong callFree (.new s (parOfMultiset hasS)) .nil := by
            rw [hzero]
            exact .trans (.new_congr cong_parOfMultiset_zero) (.new_nil s)
          exact .trans hstep2 (.trans (.par_congr hnew0 (.refl _)) (.nil_par _))
        · simp only [reconstruct, Multiset.map_cons]
          refine .trans hstep2 (.trans (.symm (.par_assoc _ _ _))
            (.trans (.par_congr (.par_comm _ _) (.refl _))
              (.trans (.par_assoc _ _ _)
                (.par_congr (.refl _) (.symm (cong_parOfMultiset_cons _ _))))))
      · simp only [scopeView, hxs, ↓reduceIte]
        have hnotfree : x ∉ freeChans callFree p := hno.1.resolve_left hxs
        exact .trans (RhoCong.new_unused hnotfree) (cong_reconstruct hno.2)

theorem cong_of_scopeView_eq {callFree : ProcId → Finset Chan} {s : Chan}
    {p q : RhoProc Chan Z ProcId}
    (hnop : NoDeepOtherNew callFree s p) (hnoq : NoDeepOtherNew callFree s q)
    (heq : scopeView callFree s p = scopeView callFree s q) :
    RhoCong callFree p q := by
  have h1 := cong_reconstruct hnop
  have h2 := cong_reconstruct hnoq
  rw [heq] at h1
  exact .trans h1 (.symm h2)

private theorem scopeView_free_atomic (callFree : ProcId → Finset Chan) (s : Chan)
    (p : RhoProc Chan Z ProcId) :
    ∀ a ∈ (scopeView callFree s p).1, IsAtomic a := by
  cases p with
  | nil => intro a ha; simp [scopeView] at ha
  | ground _ | var _ | send _ _ | drop _ | choice _ | ite _ _ _ | call _ =>
      intro a ha
      simp only [scopeView, Multiset.mem_singleton] at ha
      subst ha; trivial
  | par p₁ p₂ =>
      intro a ha
      simp only [scopeView, Multiset.mem_add] at ha
      exact ha.elim (scopeView_free_atomic callFree s p₁ a)
        (scopeView_free_atomic callFree s p₂ a)
  | new x p =>
      intro a ha
      simp only [scopeView] at ha
      split_ifs at ha
      · simp only [bindSync] at ha
        split_ifs at ha <;> exact scopeView_free_atomic callFree s p a (Multiset.mem_filter.mp ha).1
      · exact scopeView_free_atomic callFree s p a ha

private theorem scopeView_bundles_inv (callFree : ProcId → Finset Chan) (s : Chan)
    (p : RhoProc Chan Z ProcId) :
    ∀ b ∈ (scopeView callFree s p).2,
      ∀ a ∈ b, IsAtomic a ∧ s ∈ freeChans callFree a := by
  cases p with
  | nil | ground _ | var _ | send _ _ | drop _ | choice _ | ite _ _ _ | call _ =>
      intro b hb; simp [scopeView] at hb
  | par p₁ p₂ =>
      intro b hb
      simp only [scopeView, Multiset.mem_add] at hb
      exact hb.elim (scopeView_bundles_inv callFree s p₁ b)
        (scopeView_bundles_inv callFree s p₂ b)
  | new x p =>
      intro b hb
      simp only [scopeView] at hb
      split_ifs at hb with hxs
      · simp only [bindSync] at hb
        split_ifs at hb with hcard
        · exact scopeView_bundles_inv callFree s p b hb
        · simp only [Multiset.mem_cons] at hb
          rcases hb with rfl | hb'
          · intro a ha
            have hfa := Multiset.mem_filter.mp ha
            exact ⟨scopeView_free_atomic callFree s p a hfa.1, hfa.2⟩
          · exact scopeView_bundles_inv callFree s p b hb'
      · exact scopeView_bundles_inv callFree s p b hb

theorem exposedSends_parOfMultiset {callFree : ProcId → Finset Chan}
    (m : Multiset (RhoProc Chan Z ProcId)) {c : Chan} {v : RhoProc Chan Z ProcId} :
    (c, v) ∈ exposedSends callFree (parOfMultiset m) ↔
      ∃ a ∈ m, (c, v) ∈ exposedSends callFree a := by
  induction m using Multiset.induction_on with
  | empty =>
      rw [exposedSends_of_cong cong_parOfMultiset_zero]
      simp
  | cons a m ih =>
      rw [exposedSends_of_cong (cong_parOfMultiset_cons a m)]
      simp only [exposedSends_par, Multiset.mem_add, ih, Multiset.mem_cons, exists_eq_or_imp]

theorem exposedSends_eq_of_scopeView {callFree : ProcId → Finset Chan} {s : Chan}
    {p : RhoProc Chan Z ProcId} (hno : NoDeepOtherNew callFree s p)
    {c : Chan} {v : RhoProc Chan Z ProcId} :
    (c, v) ∈ exposedSends callFree p ↔ .send c v ∈ (scopeView callFree s p).1 := by
  rw [exposedSends_of_cong (cong_reconstruct hno)]
  simp only [reconstruct, exposedSends_par, Multiset.mem_add]
  have hbundles : (c, v) ∉ exposedSends callFree
      (parOfMultiset ((scopeView callFree s p).2.map fun b ↦ .new s (parOfMultiset b))) := by
    rw [exposedSends_parOfMultiset]
    rintro ⟨q, hq, hcv⟩
    rcases Multiset.mem_map.mp hq with ⟨b, hb, rfl⟩
    simp only [exposedSends_new, Multiset.mem_filter, exposedSends_parOfMultiset] at hcv
    rcases hcv.1 with ⟨a, ha, hcv'⟩
    have haS := scopeView_bundles_inv callFree s p b hb a ha
    cases a with
    | nil | par _ _ | new _ _ => exact haS.1
    | ground _ | var _ | drop _ | choice _ | ite _ _ _ | call _ =>
        simp at hcv'
    | send c' v' =>
        simp only [exposedSends_send, Multiset.mem_singleton, Prod.mk.injEq] at hcv'
        rcases hcv' with ⟨rfl, rfl⟩
        exact hcv.2 haS.2
  have hat_free := scopeView_free_atomic callFree s p
  simp only [hbundles, or_false, exposedSends_parOfMultiset]
  constructor
  · rintro ⟨a, ha, hcv⟩
    have haAt := hat_free a ha
    cases a with
    | nil | par _ _ | new _ _ => exact False.elim haAt
    | ground _ | var _ | drop _ | choice _ | ite _ _ _ | call _ =>
        simp at hcv
    | send c' v' =>
        simp only [exposedSends_send, Multiset.mem_singleton, Prod.mk.injEq] at hcv
        rcases hcv with ⟨rfl, rfl⟩
        exact ha
  · intro hmem
    exact ⟨.send c v, hmem, by simp⟩

/-- Atomic local reduction step on a multiset of atomic redexes. -/
inductive BaseStep (defs : ProcId → RhoProc Chan Z ProcId) :
    Multiset (RhoProc Chan Z ProcId) → RhoProc Chan Z ProcId → Prop where
  | comm {branches g body sends env} :
      (g, body) ∈ branches →
      MatchGuard g sends env →
      BaseStep defs
        (((sends.map fun e ↦ RhoProc.send e.1 e.2) : Multiset _) +
          ({RhoProc.choice branches} : Multiset _))
        (substAt 0 env body)
  | iteTrue (p q) : BaseStep defs {RhoProc.ite true p q} p
  | iteFalse (p q) : BaseStep defs {RhoProc.ite false p q} q
  | callUnfold (id) : BaseStep defs {RhoProc.call id} (defs id)
  | dropQuote (p) : BaseStep defs {RhoProc.drop p} p

theorem freeChans_baseStep_subset {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} (hclosed : ClosedDefs defs callFree)
    {lhs : Multiset (RhoProc Chan Z ProcId)} {rhs : RhoProc Chan Z ProcId}
    (h : BaseStep defs lhs rhs) {x : Chan} (hx : x ∈ freeChans callFree rhs) :
    ∃ a ∈ lhs, x ∈ freeChans callFree a := by
  cases h with
  | comm hmem hm =>
      rename_i branches g body sends env
      rcases freeChans_substAt_subset callFree 0 env body hx with hbody | ⟨m, hm_env, hxm⟩
      · exact ⟨.choice branches, by simp, freeChans_mem_of_mem_branches hmem hbody⟩
      · have hps := freeChans_env_of_matchGuard hm m hm_env hxm
        rw [freeChans_parSends] at hps
        rcases hps with ⟨e, he, hxe⟩
        refine ⟨.send e.1 e.2, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨e, he, rfl⟩))), ?_⟩
        simpa using hxe
  | iteTrue =>
      rename_i q
      exact ⟨.ite true rhs q, by simp, Finset.mem_union_left _ hx⟩
  | iteFalse =>
      rename_i p
      exact ⟨.ite false p rhs, by simp, Finset.mem_union_right _ hx⟩
  | callUnfold id =>
      exact ⟨.call id, by simp, hclosed id hx⟩
  | dropQuote =>
      exact ⟨.drop rhs, by simp, hx⟩

/-- Exact effect of a `RhoStep` on the `scopeView` normal form `(F, S)`. -/
inductive ScopeStep (defs : ProcId → RhoProc Chan Z ProcId)
    (callFree : ProcId → Finset Chan) (s : Chan) :
    Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId)) →
    Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId)) → Prop where
  /-- A local reduction fired at the outer (unrestricted) level. -/
  | free {lhs rhs F_rem S_rem} :
      BaseStep defs lhs rhs →
      ScopeStep defs callFree s
        (lhs + F_rem, S_rem)
        ((scopeView callFree s rhs).1 + F_rem, (scopeView callFree s rhs).2 + S_rem)
  /-- A local reduction fired inside one `new s` bundle `B`, optionally drawing `s`-free
  atoms `F_used` into the scope via scope extrusion. -/
  | inScope {lhs rhs B F_used M_rem F_rem S_rem} :
      BaseStep defs lhs rhs →
      (∀ a ∈ F_used, s ∉ freeChans callFree a) →
      (∀ a ∈ M_rem, s ∈ freeChans callFree a) →
      B + F_used = lhs + M_rem →
      ScopeStep defs callFree s
        (F_used + F_rem, B ::ₘ S_rem)
        ((bindSync callFree s (M_rem + (scopeView callFree s rhs).1,
            (scopeView callFree s rhs).2)).1 + F_rem,
         (bindSync callFree s (M_rem + (scopeView callFree s rhs).1,
            (scopeView callFree s rhs).2)).2 + S_rem)

theorem ScopeStep.add_right {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} {s : Chan}
    {v₁ v₂ : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))}
    (h : ScopeStep defs callFree s v₁ v₂)
    (F_ext : Multiset (RhoProc Chan Z ProcId))
    (S_ext : Multiset (Multiset (RhoProc Chan Z ProcId))) :
    ScopeStep defs callFree s (v₁.1 + F_ext, v₁.2 + S_ext) (v₂.1 + F_ext, v₂.2 + S_ext) := by
  cases h with
  | free hb =>
      rename_i lhs rhs F_rem S_rem
      simpa only [add_assoc] using
        ScopeStep.free (callFree := callFree) (s := s) (F_rem := F_rem + F_ext)
          (S_rem := S_rem + S_ext) hb
  | inScope hb hFu hMr hEq =>
      rename_i lhs rhs B F_used M_rem F_rem S_rem
      have hcons : B ::ₘ S_rem + S_ext = B ::ₘ (S_rem + S_ext) := Multiset.cons_add B S_rem S_ext
      rw [hcons]
      simpa only [add_assoc] using
        ScopeStep.inScope (callFree := callFree) (s := s) (F_rem := F_rem + F_ext)
          (S_rem := S_rem + S_ext) hb hFu hMr hEq

private theorem filter_s_bindSync_fst (callFree : ProcId → Finset Chan) (s : Chan)
    (v : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))) :
    ∀ a ∈ (bindSync callFree s v).1, s ∉ freeChans callFree a := by
  intro a ha
  simp only [bindSync] at ha
  split_ifs at ha <;> exact (Multiset.mem_filter.mp ha).2

theorem mem_freeChans_sync_of_mem_scopeView_fst (callFree : ProcId → Finset Chan)
    (s : Chan) (q : RhoProc Chan Z ProcId) :
    ∀ a' ∈ (scopeView callFree s q).1, s ∈ freeChans callFree a' → s ∈ freeChans callFree q := by
  cases q with
  | nil => intro a' ha'; simp [scopeView] at ha'
  | ground _ | var _ | send _ _ | drop _ | choice _ | ite _ _ _ | call _ =>
      intro a' ha' hs'
      simp only [scopeView, Multiset.mem_singleton] at ha'
      exact ha' ▸ hs'
  | par q₁ q₂ =>
      intro a' ha' hs'
      simp only [scopeView, Multiset.mem_add] at ha'
      simp only [freeChans_par, Finset.mem_union]
      exact ha'.elim
        (fun h₁ ↦ Or.inl (mem_freeChans_sync_of_mem_scopeView_fst callFree s q₁ a' h₁ hs'))
        (fun h₂ ↦ Or.inr (mem_freeChans_sync_of_mem_scopeView_fst callFree s q₂ a' h₂ hs'))
  | new x q =>
      intro a' ha' hs'
      simp only [scopeView] at ha'
      split_ifs at ha' with hxs
      · exact False.elim ((filter_s_bindSync_fst callFree s _ a' ha') hs')
      · simp only [freeChans_new, Finset.mem_erase]
        exact ⟨Ne.symm hxs, mem_freeChans_sync_of_mem_scopeView_fst callFree s q a' ha' hs'⟩

theorem ScopeStep.bindSync_step {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} {s : Chan}
    (hclosed : ClosedDefs defs callFree)
    {v₁ v₂ : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))}
    (h : ScopeStep defs callFree s v₁ v₂) :
    ScopeStep defs callFree s (bindSync callFree s v₁) (bindSync callFree s v₂) := by
  cases h with
  | free hb =>
      rename_i lhs rhs F_rem S_rem
      by_cases hcard :
          ((lhs + F_rem).filter (fun a ↦ s ∈ freeChans callFree a)).card = 0
      · have hcardSplit :
            (lhs.filter (fun a ↦ s ∈ freeChans callFree a)).card +
              (F_rem.filter (fun a ↦ s ∈ freeChans callFree a)).card = 0 := by
          rw [← Multiset.card_add, ← Multiset.filter_add]
          exact hcard
        have hlhs0 : lhs.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
          Multiset.card_eq_zero.mp (by omega)
        have hFrem0 : F_rem.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
          Multiset.card_eq_zero.mp (by omega)
        have hrhs0 :
            (scopeView callFree s rhs).1.filter (fun a ↦ s ∈ freeChans callFree a) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro a ha hs
          have hfree_rhs := mem_freeChans_sync_of_mem_scopeView_fst callFree s rhs a ha hs
          obtain ⟨a₀, ha₀, hs₀⟩ := freeChans_baseStep_subset hclosed hb hfree_rhs
          exact Multiset.filter_eq_nil.mp hlhs0 a₀ ha₀ hs₀
        have hlhs_no : lhs.filter (fun a ↦ s ∉ freeChans callFree a) = lhs :=
          Multiset.filter_eq_self.mpr (Multiset.filter_eq_nil.mp hlhs0)
        have hFrem_no : F_rem.filter (fun a ↦ s ∉ freeChans callFree a) = F_rem :=
          Multiset.filter_eq_self.mpr (Multiset.filter_eq_nil.mp hFrem0)
        have hrhs_no :
            (scopeView callFree s rhs).1.filter (fun a ↦ s ∉ freeChans callFree a) =
              (scopeView callFree s rhs).1 :=
          Multiset.filter_eq_self.mpr (Multiset.filter_eq_nil.mp hrhs0)
        have hcard2 :
            (((scopeView callFree s rhs).1 + F_rem).filter
              (fun a ↦ s ∈ freeChans callFree a)).card = 0 := by
          rw [Multiset.filter_add, hrhs0, hFrem0, add_zero, Multiset.card_zero]
        have hv1 : bindSync callFree s (lhs + F_rem, S_rem) = (lhs + F_rem, S_rem) := by
          rw [bindSync]
          dsimp only
          simp only [hcard, ↓reduceIte]
          simp only [Multiset.filter_add, hlhs_no, hFrem_no]
        have hv2 : bindSync callFree s
              ((scopeView callFree s rhs).1 + F_rem, (scopeView callFree s rhs).2 + S_rem) =
            ((scopeView callFree s rhs).1 + F_rem, (scopeView callFree s rhs).2 + S_rem) := by
          rw [bindSync]
          dsimp only
          simp only [hcard2, ↓reduceIte]
          simp only [Multiset.filter_add, hrhs_no, hFrem_no]
        rw [hv1, hv2]
        exact ScopeStep.free hb
      · set B := (lhs + F_rem).filter (fun a ↦ s ∈ freeChans callFree a)
        set F_used := lhs.filter (fun a ↦ s ∉ freeChans callFree a)
        set M_rem := F_rem.filter (fun a ↦ s ∈ freeChans callFree a)
        set F_rem' := F_rem.filter (fun a ↦ s ∉ freeChans callFree a)
        have hFu : ∀ a ∈ F_used, s ∉ freeChans callFree a :=
          fun a ha ↦ (Multiset.mem_filter.mp ha).2
        have hMr : ∀ a ∈ M_rem, s ∈ freeChans callFree a :=
          fun a ha ↦ (Multiset.mem_filter.mp ha).2
        have hEq : B + F_used = lhs + M_rem := by
          have hlhs_split := Multiset.filter_add_not (fun a ↦ s ∈ freeChans callFree a) lhs
          calc B + F_used
              = (lhs.filter (fun a ↦ s ∈ freeChans callFree a) + M_rem) + F_used := by
                  simp [B, M_rem, Multiset.filter_add]
            _ = (lhs.filter (fun a ↦ s ∈ freeChans callFree a) + F_used) + M_rem := by ac_rfl
            _ = lhs + M_rem := by rw [hlhs_split]
        have hsc := ScopeStep.inScope (S_rem := S_rem) (F_rem := F_rem') hb hFu hMr hEq
        have hv1 : bindSync callFree s (lhs + F_rem, S_rem) = (F_used + F_rem', B ::ₘ S_rem) := by
          rw [bindSync]
          dsimp only
          have hcard' :
              ((lhs + F_rem).filter (fun a ↦ s ∈ freeChans callFree a)).card ≠ 0 := hcard
          simp only [hcard', ↓reduceIte]
          simp only [B, F_used, F_rem', Multiset.filter_add]
        have hFrem'_p : F_rem'.filter (fun a ↦ s ∈ freeChans callFree a) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro a ha
          exact (Multiset.mem_filter.mp ha).2
        have hFrem'_np : F_rem'.filter (fun a ↦ s ∉ freeChans callFree a) = F_rem' := by
          rw [Multiset.filter_eq_self]
          intro a ha
          exact (Multiset.mem_filter.mp ha).2
        have hFrem_split : F_rem = M_rem + F_rem' :=
          (Multiset.filter_add_not (fun a ↦ s ∈ freeChans callFree a) F_rem).symm
        have hMrem_np : M_rem.filter (fun a ↦ s ∉ freeChans callFree a) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro a ha hnot
          exact hnot (hMr a ha)
        have hv2 : bindSync callFree s ((scopeView callFree s rhs).1 + F_rem,
              (scopeView callFree s rhs).2 + S_rem) =
            ((bindSync callFree s (M_rem + (scopeView callFree s rhs).1,
                (scopeView callFree s rhs).2)).1 + F_rem',
             (bindSync callFree s (M_rem + (scopeView callFree s rhs).1,
                (scopeView callFree s rhs).2)).2 + S_rem) := by
          have hp_eq : ((scopeView callFree s rhs).1 + F_rem).filter
                (fun a ↦ s ∈ freeChans callFree a) =
              (M_rem + (scopeView callFree s rhs).1).filter
                (fun a ↦ s ∈ freeChans callFree a) := by
            rw [hFrem_split, Multiset.filter_add, Multiset.filter_add, hFrem'_p, add_zero,
              Multiset.filter_add, add_comm]
          have hnp_eq : ((scopeView callFree s rhs).1 + F_rem).filter
                (fun a ↦ s ∉ freeChans callFree a) =
              (M_rem + (scopeView callFree s rhs).1).filter
                (fun a ↦ s ∉ freeChans callFree a) + F_rem' := by
            rw [hFrem_split, Multiset.filter_add, Multiset.filter_add, hFrem'_np, hMrem_np,
              zero_add, Multiset.filter_add, hMrem_np, zero_add]
          rw [bindSync, bindSync]
          dsimp only
          rw [hp_eq, hnp_eq]
          split_ifs
          · rfl
          · exact Prod.ext rfl (Multiset.cons_add _ _ _).symm
        rw [hv1, hv2]
        exact hsc
  | inScope hb hFu hMr hEq =>
      rename_i lhs rhs B F_used M_rem F_rem S_rem
      set out := bindSync callFree s (M_rem + (scopeView callFree s rhs).1,
        (scopeView callFree s rhs).2)
      have hFu_p : F_used.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
        Multiset.filter_eq_nil.mpr hFu
      have hFu_np : F_used.filter (fun a ↦ s ∉ freeChans callFree a) = F_used :=
        Multiset.filter_eq_self.mpr hFu
      have hOut_no : ∀ a ∈ out.1, s ∉ freeChans callFree a :=
        filter_s_bindSync_fst callFree s _
      have hOut_p : out.1.filter (fun a ↦ s ∈ freeChans callFree a) = 0 :=
        Multiset.filter_eq_nil.mpr hOut_no
      have hOut_np : out.1.filter (fun a ↦ s ∉ freeChans callFree a) = out.1 :=
        Multiset.filter_eq_self.mpr hOut_no
      have hcard_eq1 :
          ((F_used + F_rem).filter (fun a ↦ s ∈ freeChans callFree a)).card =
            (F_rem.filter (fun a ↦ s ∈ freeChans callFree a)).card := by
        rw [Multiset.filter_add, hFu_p, zero_add]
      have hcard_eq2 :
          ((out.1 + F_rem).filter (fun a ↦ s ∈ freeChans callFree a)).card =
            (F_rem.filter (fun a ↦ s ∈ freeChans callFree a)).card := by
        rw [Multiset.filter_add, hOut_p, zero_add]
      by_cases hcard : (F_rem.filter (fun a ↦ s ∈ freeChans callFree a)).card = 0
      · have hv1 : bindSync callFree s (F_used + F_rem, B ::ₘ S_rem) =
            (F_used + F_rem.filter (fun a ↦ s ∉ freeChans callFree a), B ::ₘ S_rem) := by
          rw [bindSync]
          dsimp only
          rw [hcard_eq1]
          simp only [hcard, ↓reduceIte, Multiset.filter_add, hFu_np]
        have hv2 : bindSync callFree s (out.1 + F_rem, out.2 + S_rem) =
            (out.1 + F_rem.filter (fun a ↦ s ∉ freeChans callFree a), out.2 + S_rem) := by
          rw [bindSync]
          dsimp only
          rw [hcard_eq2]
          simp only [hcard, ↓reduceIte, Multiset.filter_add, hOut_np]
        rw [hv1, hv2]
        exact ScopeStep.inScope (F_rem := F_rem.filter (fun a ↦ s ∉ freeChans callFree a))
          (S_rem := S_rem) hb hFu hMr hEq
      · have hv1 : bindSync callFree s (F_used + F_rem, B ::ₘ S_rem) =
            (F_used + F_rem.filter (fun a ↦ s ∉ freeChans callFree a),
             B ::ₘ (F_rem.filter (fun a ↦ s ∈ freeChans callFree a) ::ₘ S_rem)) := by
          rw [bindSync]
          dsimp only
          rw [hcard_eq1]
          simp only [hcard, ↓reduceIte, Multiset.filter_add, hFu_p, hFu_np, zero_add]
          exact Prod.ext rfl (Multiset.cons_swap _ B S_rem)
        have hv2 : bindSync callFree s (out.1 + F_rem, out.2 + S_rem) =
            (out.1 + F_rem.filter (fun a ↦ s ∉ freeChans callFree a),
             out.2 + (F_rem.filter (fun a ↦ s ∈ freeChans callFree a) ::ₘ S_rem)) := by
          rw [bindSync]
          dsimp only
          rw [hcard_eq2]
          simp only [hcard, ↓reduceIte, Multiset.filter_add, hOut_p, hOut_np, zero_add]
          exact Prod.ext rfl (Multiset.add_cons _ _ _).symm
        rw [hv1, hv2]
        exact ScopeStep.inScope (F_rem := F_rem.filter (fun a ↦ s ∉ freeChans callFree a))
          (S_rem := F_rem.filter (fun a ↦ s ∈ freeChans callFree a) ::ₘ S_rem) hb hFu hMr hEq

theorem noDeepOtherNew_of_step {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} {s : Chan}
    (hclosed : ClosedDefs defs callFree)
    (hdefs : ∀ id, NoOtherNew s (defs id))
    {p q : RhoProc Chan Z ProcId}
    (hno : NoDeepOtherNew callFree s p)
    (hstep : RhoStep defs callFree p q) :
    NoDeepOtherNew callFree s q := by
  induction hstep with
  | comm hmem hm =>
      have hbody : NoOtherNew s _ := noOtherNew_mem_branches hno.2 hmem
      have henv := noOtherNew_env_of_matchGuard hm hno.1
      exact (noOtherNew_substAt _ hbody henv).toNoDeepOtherNew
  | iteTrue _ _ => exact hno.1.toNoDeepOtherNew
  | iteFalse _ _ => exact hno.2.toNoDeepOtherNew
  | callUnfold id => exact (hdefs id).toNoDeepOtherNew
  | dropQuote _ => exact hno.toNoDeepOtherNew
  | par _ ih => exact ⟨ih hno.1, hno.2⟩
  | new hst ih =>
      rename_i x p₁ p₂
      refine ⟨?_, ih hno.2⟩
      rcases hno.1 with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr fun hx ↦ hnot (freeChans_subset_of_step hclosed hst hx)
  | struct hc₁ _ hc₂ ih =>
      exact (noDeepOtherNew_of_cong hc₂).mp (ih ((noDeepOtherNew_of_cong hc₁).mp hno))

/-- Exact step inversion on `scopeView`: every `RhoStep` on a process with `NoDeepOtherNew`
induces a `ScopeStep` on its `scopeView`. -/
theorem rhoStep_scopeStep {defs : ProcId → RhoProc Chan Z ProcId}
    {callFree : ProcId → Finset Chan} {s : Chan}
    (hclosed : ClosedDefs defs callFree)
    (hdefs : ∀ id, NoOtherNew s (defs id))
    {p q : RhoProc Chan Z ProcId}
    (hnop : NoDeepOtherNew callFree s p)
    (hstep : RhoStep defs callFree p q) :
    ScopeStep defs callFree s (scopeView callFree s p) (scopeView callFree s q) := by
  have hnoq : NoDeepOtherNew callFree s q := noDeepOtherNew_of_step hclosed hdefs hnop hstep
  induction hstep with
  | comm hmem hm =>
      rename_i branches g body sends env
      have h1 : scopeView callFree s (.par (parSends sends) (.choice branches)) =
          ((((sends.map fun e ↦ RhoProc.send e.1 e.2) : Multiset _) +
            ({RhoProc.choice branches} : Multiset _)) + 0, 0) := by
        simp only [scopeView, scopeView_parSends, add_zero]
      have h2 : scopeView callFree s (substAt 0 env body) =
          ((scopeView callFree s (substAt 0 env body)).1 + 0,
           (scopeView callFree s (substAt 0 env body)).2 + 0) := by
        simp
      rw [h1, h2]
      exact ScopeStep.free (BaseStep.comm hmem hm)
  | iteTrue p q =>
      simpa [scopeView] using ScopeStep.free (callFree := callFree) (s := s)
        (F_rem := 0) (S_rem := 0) (BaseStep.iteTrue (defs := defs) p q)
  | iteFalse p q =>
      simpa [scopeView] using ScopeStep.free (callFree := callFree) (s := s)
        (F_rem := 0) (S_rem := 0) (BaseStep.iteFalse (defs := defs) p q)
  | callUnfold id =>
      simpa [scopeView] using ScopeStep.free (callFree := callFree) (s := s)
        (F_rem := 0) (S_rem := 0) (BaseStep.callUnfold (defs := defs) id)
  | dropQuote p =>
      simpa [scopeView] using ScopeStep.free (callFree := callFree) (s := s)
        (F_rem := 0) (S_rem := 0) (BaseStep.dropQuote (defs := defs) p)
  | par hst ih =>
      exact (ih hnop.1 (noDeepOtherNew_of_step hclosed hdefs hnop.1 hst)).add_right _ _
  | new hst ih =>
      rename_i x p p'
      simp only [scopeView]
      by_cases hxs : x = s
      · subst x
        simp only [↓reduceIte]
        exact (ih hnop.2 (noDeepOtherNew_of_step hclosed hdefs hnop.2 hst)).bindSync_step hclosed
      · simp only [hxs, ↓reduceIte]
        exact ih hnop.2 (noDeepOtherNew_of_step hclosed hdefs hnop.2 hst)
  | struct hc₁ hst hc₂ ih =>
      have hnop' := (noDeepOtherNew_of_cong hc₁).mp hnop
      have hnoq' := (noDeepOtherNew_of_cong hc₂).mpr hnoq
      rw [scopeView_of_cong hnop hc₁, ← scopeView_of_cong hnoq' hc₂]
      exact ih hnop' hnoq'

section NormalFormAPI

@[simp] theorem scopeView_nil (callFree : ProcId → Finset Chan) (s : Chan) :
    scopeView (Z := Z) callFree s .nil = (0, 0) := rfl
@[simp] theorem scopeView_ground (callFree : ProcId → Finset Chan) (s : Chan) (z : Z) :
    scopeView callFree s (.ground z : RhoProc Chan Z ProcId) = ({.ground z}, 0) := rfl
@[simp] theorem scopeView_var (callFree : ProcId → Finset Chan) (s : Chan) (idx : ℕ) :
    scopeView (Z := Z) callFree s (.var idx) = ({.var idx}, 0) := rfl
@[simp] theorem scopeView_send (callFree : ProcId → Finset Chan) (s : Chan)
    (c : Chan) (m : RhoProc Chan Z ProcId) :
    scopeView callFree s (.send c m) = ({.send c m}, 0) := rfl
@[simp] theorem scopeView_drop (callFree : ProcId → Finset Chan) (s : Chan)
    (p : RhoProc Chan Z ProcId) :
    scopeView callFree s (.drop p) = ({.drop p}, 0) := rfl
@[simp] theorem scopeView_choice (callFree : ProcId → Finset Chan) (s : Chan)
    (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    scopeView callFree s (.choice bs) = ({.choice bs}, 0) := rfl
@[simp] theorem scopeView_ite (callFree : ProcId → Finset Chan) (s : Chan)
    (b : Bool) (p q : RhoProc Chan Z ProcId) :
    scopeView callFree s (.ite b p q) = ({.ite b p q}, 0) := rfl
@[simp] theorem scopeView_call (callFree : ProcId → Finset Chan) (s : Chan) (id : ProcId) :
    scopeView (Z := Z) callFree s (.call id) = ({.call id}, 0) := rfl
@[simp] theorem scopeView_forOne (callFree : ProcId → Finset Chan) (s : Chan)
    (c : Chan) (pat : Option (RhoProc Chan Z ProcId)) (body : RhoProc Chan Z ProcId) :
    scopeView callFree s (forOne c pat body) = ({forOne c pat body}, 0) := rfl
@[simp] theorem scopeView_forJoin (callFree : ProcId → Finset Chan) (s : Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId) :
    scopeView callFree s (forJoin g body) = ({forJoin g body}, 0) := rfl
@[simp] theorem scopeView_par (callFree : ProcId → Finset Chan) (s : Chan)
    (p q : RhoProc Chan Z ProcId) :
    scopeView callFree s (.par p q) =
      ((scopeView callFree s p).1 + (scopeView callFree s q).1,
       (scopeView callFree s p).2 + (scopeView callFree s q).2) := rfl
@[simp] theorem scopeView_new_self (callFree : ProcId → Finset Chan) (s : Chan)
    (p : RhoProc Chan Z ProcId) :
    scopeView callFree s (.new s p) = bindSync callFree s (scopeView callFree s p) := by
  simp [scopeView]

theorem bindSync_mem_fst {callFree : ProcId → Finset Chan} {s : Chan}
    {v : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))}
    {a : RhoProc Chan Z ProcId} (ha : a ∈ (bindSync callFree s v).1) : a ∈ v.1 := by
  dsimp only [bindSync] at ha
  split_ifs at ha <;> exact (Multiset.mem_filter.mp ha).1

theorem bindSync_mem_snd {callFree : ProcId → Finset Chan} {s : Chan}
    {v : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))}
    {B : Multiset (RhoProc Chan Z ProcId)} (hB : B ∈ (bindSync callFree s v).2)
    {a : RhoProc Chan Z ProcId} (ha : a ∈ B) :
    a ∈ v.1 ∨ ∃ B' ∈ v.2, a ∈ B' := by
  dsimp only [bindSync] at hB
  split_ifs at hB
  · exact Or.inr ⟨B, hB, ha⟩
  · rcases Multiset.mem_cons.mp hB with rfl | hB'
    · exact Or.inl (Multiset.mem_filter.mp ha).1
    · exact Or.inr ⟨B, hB', ha⟩

end NormalFormAPI

end ScopeNormalForm

section NoOtherNewAPI

variable {Chan : Type u} {Z : Type v} {ProcId : Type w}

@[simp] theorem noOtherNew_nil (s : Chan) :
    NoOtherNew (Z := Z) (ProcId := ProcId) s .nil := trivial
@[simp] theorem noOtherNew_ground (s : Chan) (z : Z) :
    NoOtherNew (ProcId := ProcId) s (.ground z) := trivial
@[simp] theorem noOtherNew_var (s : Chan) (idx : ℕ) :
    NoOtherNew (Z := Z) (ProcId := ProcId) s (.var idx) := trivial
@[simp] theorem noOtherNew_call (s : Chan) (id : ProcId) :
    NoOtherNew (Z := Z) s (.call id) := trivial
@[simp] theorem noOtherNew_send (s : Chan) (c : Chan) (m : RhoProc Chan Z ProcId) :
    NoOtherNew s (.send c m) ↔ NoOtherNew s m := Iff.rfl
theorem noOtherNew_par (s : Chan) (p q : RhoProc Chan Z ProcId) :
    NoOtherNew s (.par p q) ↔ NoOtherNew s p ∧ NoOtherNew s q := Iff.rfl
theorem noOtherNew_ite (s : Chan) (b : Bool) (p q : RhoProc Chan Z ProcId) :
    NoOtherNew s (.ite b p q) ↔ NoOtherNew s p ∧ NoOtherNew s q := Iff.rfl
theorem noOtherNew_new (s x : Chan) (p : RhoProc Chan Z ProcId) :
    NoOtherNew s (.new x p) ↔ x = s ∧ NoOtherNew s p := Iff.rfl
@[simp] theorem noOtherNew_choice (s : Chan)
    (bs : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    NoOtherNew s (.choice bs) ↔ NoOtherNew.NoOtherNewBranches s bs := Iff.rfl
@[simp] theorem noOtherNewBranches_nil (s : Chan) :
    NoOtherNew.NoOtherNewBranches (Z := Z) (ProcId := ProcId) s [] := trivial
theorem noOtherNewBranches_cons (s : Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId)
    (rest : List (List (Chan × Option (RhoProc Chan Z ProcId)) × RhoProc Chan Z ProcId)) :
    NoOtherNew.NoOtherNewBranches s ((g, body) :: rest) ↔
      NoOtherNew.NoOtherNewGuard s g ∧ NoOtherNew s body ∧
        NoOtherNew.NoOtherNewBranches s rest := Iff.rfl
@[simp] theorem noOtherNewGuard_nil (s : Chan) :
    NoOtherNew.NoOtherNewGuard (Z := Z) (ProcId := ProcId) s [] := trivial
@[simp] theorem noOtherNewGuard_cons_none (s c : Chan)
    (rest : List (Chan × Option (RhoProc Chan Z ProcId))) :
    NoOtherNew.NoOtherNewGuard s ((c, none) :: rest) ↔
      NoOtherNew.NoOtherNewGuard s rest := Iff.rfl
theorem noOtherNewGuard_cons_some (s c : Chan) (p : RhoProc Chan Z ProcId)
    (rest : List (Chan × Option (RhoProc Chan Z ProcId))) :
    NoOtherNew.NoOtherNewGuard s ((c, some p) :: rest) ↔
      NoOtherNew s p ∧ NoOtherNew.NoOtherNewGuard s rest := Iff.rfl
theorem noOtherNew_forJoin (s : Chan)
    (g : List (Chan × Option (RhoProc Chan Z ProcId))) (body : RhoProc Chan Z ProcId) :
    NoOtherNew s (forJoin g body) ↔ NoOtherNew.NoOtherNewGuard s g ∧ NoOtherNew s body := by
  simp [forJoin_eq_choice, noOtherNewBranches_cons]
theorem noOtherNew_forOne_some (s c : Chan) (p body : RhoProc Chan Z ProcId) :
    NoOtherNew s (forOne c (some p) body) ↔ NoOtherNew s p ∧ NoOtherNew s body := by
  simp [forOne_eq_choice, noOtherNewBranches_cons, noOtherNewGuard_cons_some]
@[simp] theorem noOtherNew_forOne_none (s c : Chan) (body : RhoProc Chan Z ProcId) :
    NoOtherNew s (forOne c none body) ↔ NoOtherNew s body := by
  simp [forOne_eq_choice, noOtherNewBranches_cons]

end NoOtherNewAPI

end RhoProc

end Papers.arxiv_2305_17218

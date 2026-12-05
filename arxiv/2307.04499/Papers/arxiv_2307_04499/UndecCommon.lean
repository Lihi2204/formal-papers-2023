module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04499.Defs
public import Papers.arxiv_2307_04499.Minsky
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Shared Infrastructure for Undecidability Reductions

This module provides shared building blocks used across the reductions from two-counter Minsky
machine halting to `PartSynth(FO^2[~, +1])`, `PartSynth(FO^2[~, <])`, and `SharedSynth(FO^2[~])`:

* `InFrag`: compositional two-variable fragment membership predicate (`freeVars`, `atoms`,
  `varBound ≤ 2`) with closure lemmas for all connectives and data-word atomic formulas.
* Polymorphic `Primrec` combinators for `RawFormula` data-word atoms and `MinskyMachine` fields
  (including `primrec_disj` and `primrec_list_map_range`).
* `extendPureSys`: deterministic completion of any prefix-compatible history with pure-System
  moves yielding a `Compatible` and `Fair` execution.
* `validRun_exists_process_schedule` and `halts_of_process_schedule`: bidirectional bridge
  between valid Minsky runs and process-stamped transition schedules.
-/

public section

namespace Papers.arxiv_2307_04499

open Cslib.Logic.FO

/-! ### Compositional two-variable fragment membership (`InFrag`) -/

/-- A raw formula `φ` belongs to the two-variable fragment with vocabulary `(allowLt, allowSucc)`
over alphabet `(aS, aE)` and free variables contained in `fv`. -/
def InFrag (allowLt allowSucc : Bool) (aS aE : ℕ) (fv : Set ℕ) (φ : RawFormula) : Prop :=
  (∀ x ∈ φ.freeVars, x ∈ fv) ∧
  (∀ a ∈ φ.atoms, a ∈ vocabSet aS aE allowLt allowSucc) ∧
  φ.varBound ≤ 2

theorem InFrag.toIsFOtwoeq {aS aE : ℕ} {φ : RawFormula} (h : InFrag false false aS aE ∅ φ) :
    IsFOtwoeq aS aE φ := by
  rw [isFOtwoeq_iff, checkFrag_eq_true_iff]
  exact ⟨⟨List.eq_nil_iff_forall_not_mem.mpr h.1, h.2.1⟩, h.2.2⟩

theorem InFrag.toIsFOtwoeqord {aS aE : ℕ} {φ : RawFormula} (h : InFrag true false aS aE ∅ φ) :
    IsFOtwoeqord aS aE φ := by
  rw [isFOtwoeqord_iff, checkFrag_eq_true_iff]
  exact ⟨⟨List.eq_nil_iff_forall_not_mem.mpr h.1, h.2.1⟩, h.2.2⟩

theorem InFrag.toIsFOtwoeqplusone {aS aE : ℕ} {φ : RawFormula} (h : InFrag false true aS aE ∅ φ) :
    IsFOtwoeqplusone aS aE φ := by
  rw [isFOtwoeqplusone_iff, checkFrag_eq_true_iff]
  exact ⟨⟨List.eq_nil_iff_forall_not_mem.mpr h.1, h.2.1⟩, h.2.2⟩

theorem InFrag.mono_fv {l s : Bool} {aS aE : ℕ} {fv₁ fv₂ : Set ℕ} {φ : RawFormula}
    (hsub : ∀ x, x ∈ fv₁ → x ∈ fv₂) (h : InFrag l s aS aE fv₁ φ) : InFrag l s aS aE fv₂ φ :=
  ⟨fun x hx => hsub x (h.1 x hx), h.2.1, h.2.2⟩

theorem InFrag.falsum {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} :
    InFrag l s aS aE fv .falsum := by
  refine ⟨?_, ?_, by decide⟩
  · intro _ h; cases h
  · intro _ h; cases h

theorem InFrag.verum {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} :
    InFrag l s aS aE fv .verum :=
  ⟨fun _ h => by simp [RawFormula.verum, RawFormula.neg, RawFormula.freeVars] at h,
   fun _ h => by simp [RawFormula.verum, RawFormula.neg, RawFormula.atoms] at h,
   by simp [RawFormula.verum, RawFormula.neg, RawFormula.varBound]⟩

theorem InFrag.equal {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {x y : ℕ}
    (hx : x < 2) (hy : y < 2) (hxf : x ∈ fv) (hyf : y ∈ fv) :
    InFrag l s aS aE fv (.equal x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [RawFormula.freeVars, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  · intro _ h; cases h
  · simp only [RawFormula.varBound]; omega

private lemma inFrag_rel1 {l s : Bool} {aS aE r x : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hxf : x ∈ fv) (hr : (r, 1) ∈ vocabSet aS aE l s) :
    InFrag l s aS aE fv (.rel r [x]) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_, ?_⟩
  · simp only [RawFormula.freeVars, List.mem_singleton] at hz; subst hz; exact hxf
  · simp only [RawFormula.atoms, List.length_singleton, List.mem_singleton] at ha
    subst ha; exact hr
  · simp only [RawFormula.varBound, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega

private lemma inFrag_rel2 {l s : Bool} {aS aE r x y : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hy : y < 2) (hxf : x ∈ fv) (hyf : y ∈ fv)
    (hr : (r, 2) ∈ vocabSet aS aE l s) :
    InFrag l s aS aE fv (.rel r [x, y]) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_, ?_⟩
  · simp only [RawFormula.freeVars, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  · simp only [RawFormula.atoms, List.length_cons, List.length_nil, List.mem_singleton] at ha
    subst ha; exact hr
  · simp only [RawFormula.varBound, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega

theorem InFrag.sim {l s : Bool} {aS aE x y : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hy : y < 2) (hxf : x ∈ fv) (hyf : y ∈ fv) :
    InFrag l s aS aE fv (fSim x y) :=
  inFrag_rel2 hx hy hxf hyf (by rw [mem_vocabSet_iff]; exact Or.inl ⟨rfl, rfl⟩)

theorem InFrag.lt {s : Bool} {aS aE x y : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hy : y < 2) (hxf : x ∈ fv) (hyf : y ∈ fv) :
    InFrag true s aS aE fv (fLt x y) :=
  inFrag_rel2 hx hy hxf hyf (by rw [mem_vocabSet_iff]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem InFrag.succ {l : Bool} {aS aE x y : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hy : y < 2) (hxf : x ∈ fv) (hyf : y ∈ fv) :
    InFrag l true aS aE fv (fSucc x y) :=
  inFrag_rel2 hx hy hxf hyf
    (by rw [mem_vocabSet_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

theorem InFrag.procS {l s : Bool} {aS aE x : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hxf : x ∈ fv) : InFrag l s aS aE fv (fProcS x) :=
  inFrag_rel1 hx hxf
    (by rw [mem_vocabSet_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem InFrag.procE {l s : Bool} {aS aE x : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hxf : x ∈ fv) : InFrag l s aS aE fv (fProcE x) :=
  inFrag_rel1 hx hxf
    (by rw [mem_vocabSet_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

theorem InFrag.procSE {l s : Bool} {aS aE x : ℕ} {fv : Set ℕ}
    (hx : x < 2) (hxf : x ∈ fv) : InFrag l s aS aE fv (fProcSE x) :=
  inFrag_rel1 hx hxf
    (by rw [mem_vocabSet_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

theorem InFrag.actS {l s : Bool} {aS aE a x : ℕ} {fv : Set ℕ}
    (ha : a < aS) (hx : x < 2) (hxf : x ∈ fv) : InFrag l s aS aE fv (fActS a x) :=
  inFrag_rel1 hx hxf (by
    rw [mem_vocabSet_iff]
    right; right; right; right; right; right; left
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [DataWord.relActS_eq] <;> omega)

theorem InFrag.actE {l s : Bool} {aS aE a x : ℕ} {fv : Set ℕ}
    (ha : a < aE) (hx : x < 2) (hxf : x ∈ fv) : InFrag l s aS aE fv (fActE a x) :=
  inFrag_rel1 hx hxf (by
    rw [mem_vocabSet_iff]
    right; right; right; right; right; right; right
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [DataWord.relActE_eq] <;> omega)

theorem InFrag.imp {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {φ ψ : RawFormula}
    (hφ : InFrag l s aS aE fv φ) (hψ : InFrag l s aS aE fv ψ) :
    InFrag l s aS aE fv (.imp φ ψ) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp hz with h | h
    · exact hφ.1 z h
    · exact hψ.1 z h
  · rcases List.mem_append.mp ha with h | h
    · exact hφ.2.1 a h
    · exact hψ.2.1 a h
  · exact Nat.max_le.mpr ⟨hφ.2.2, hψ.2.2⟩

theorem InFrag.neg {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {φ : RawFormula}
    (hφ : InFrag l s aS aE fv φ) : InFrag l s aS aE fv φ.neg :=
  hφ.imp .falsum

theorem InFrag.disj {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {φ ψ : RawFormula}
    (hφ : InFrag l s aS aE fv φ) (hψ : InFrag l s aS aE fv ψ) :
    InFrag l s aS aE fv (φ.disj ψ) :=
  hφ.neg.imp hψ

theorem InFrag.conj {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {φ ψ : RawFormula}
    (hφ : InFrag l s aS aE fv φ) (hψ : InFrag l s aS aE fv ψ) :
    InFrag l s aS aE fv (φ.conj ψ) :=
  (hφ.imp hψ.neg).neg

theorem InFrag.iff {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {φ ψ : RawFormula}
    (hφ : InFrag l s aS aE fv φ) (hψ : InFrag l s aS aE fv ψ) :
    InFrag l s aS aE fv (φ.iff ψ) :=
  (hφ.imp hψ).conj (hψ.imp hφ)

theorem InFrag.all {l s : Bool} {aS aE x : ℕ} {fv : Set ℕ} {φ : RawFormula}
    (hx : x < 2) (hφ : InFrag l s aS aE (insert x fv) φ) :
    InFrag l s aS aE fv (.all x φ) := by
  refine ⟨fun z hz => ?_, hφ.2.1, ?_⟩
  · obtain ⟨hz1, hne⟩ := RawFormula.mem_freeVars_all.mp hz
    rcases hφ.1 z hz1 with rfl | hmem
    · exact absurd rfl hne
    · exact hmem
  · exact Nat.max_le.mpr ⟨by omega, hφ.2.2⟩

theorem InFrag.ex {l s : Bool} {aS aE x : ℕ} {fv : Set ℕ} {φ : RawFormula}
    (hx : x < 2) (hφ : InFrag l s aS aE (insert x fv) φ) :
    InFrag l s aS aE fv (.ex x φ) :=
  (hφ.neg.all hx).neg

theorem InFrag.bigDisj {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {L : List RawFormula}
    (hL : ∀ φ ∈ L, InFrag l s aS aE fv φ) :
    InFrag l s aS aE fv (bigDisj L) := by
  induction L with
  | nil => rw [bigDisj_nil]; exact .falsum
  | cons φ L ih =>
    rw [bigDisj_cons]
    exact (hL φ (by simp)).disj (ih fun ψ hψ => hL ψ (by simp [hψ]))

theorem InFrag.bigConj {l s : Bool} {aS aE : ℕ} {fv : Set ℕ} {L : List RawFormula}
    (hL : ∀ φ ∈ L, InFrag l s aS aE fv φ) :
    InFrag l s aS aE fv (.bigConj L) := by
  induction L with
  | nil => exact .verum
  | cons φ L ih =>
    exact (hL φ (by simp)).conj (ih fun ψ hψ => hL ψ (by simp [hψ]))

/-! ### Polymorphic `Primrec` combinators for formulas and Minsky machines -/

theorem primrec_fSim {α : Type*} [Primcodable α] {fx fy : α → ℕ}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => fSim (fx a) (fy a) :=
  RawFormula.primrec_rel (Primrec.const DataWord.relSim)
    (Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.const [])))

theorem primrec_fLt {α : Type*} [Primcodable α] {fx fy : α → ℕ}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => fLt (fx a) (fy a) :=
  RawFormula.primrec_rel (Primrec.const DataWord.relLt)
    (Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.const [])))

theorem primrec_fSucc {α : Type*} [Primcodable α] {fx fy : α → ℕ}
    (hx : Primrec fx) (hy : Primrec fy) : Primrec fun a => fSucc (fx a) (fy a) :=
  RawFormula.primrec_rel (Primrec.const DataWord.relSucc)
    (Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.const [])))

theorem primrec_fProcE {α : Type*} [Primcodable α] {fx : α → ℕ} (hx : Primrec fx) :
    Primrec fun a => fProcE (fx a) :=
  RawFormula.primrec_rel (Primrec.const DataWord.relProcE)
    (Primrec.list_cons.comp hx (Primrec.const []))

theorem primrec_fProcSE {α : Type*} [Primcodable α] {fx : α → ℕ} (hx : Primrec fx) :
    Primrec fun a => fProcSE (fx a) :=
  RawFormula.primrec_rel (Primrec.const DataWord.relProcSE)
    (Primrec.list_cons.comp hx (Primrec.const []))

theorem primrec_fActS {α : Type*} [Primcodable α] {fa fx : α → ℕ}
    (ha : Primrec fa) (hx : Primrec fx) : Primrec fun a => fActS (fa a) (fx a) :=
  (RawFormula.primrec_rel
    (Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 2) ha))
    (Primrec.list_cons.comp hx (Primrec.const []))).of_eq fun a => by
      simp [fActS_eq, DataWord.relActS_eq]

theorem primrec_fActE {α : Type*} [Primcodable α] {fa fx : α → ℕ}
    (ha : Primrec fa) (hx : Primrec fx) : Primrec fun a => fActE (fa a) (fx a) :=
  (RawFormula.primrec_rel
    (Primrec.nat_add.comp (Primrec.const 7) (Primrec.nat_mul.comp (Primrec.const 2) ha))
    (Primrec.list_cons.comp hx (Primrec.const []))).of_eq fun a => by
      simp [fActE_eq, DataWord.relActE_eq]

theorem primrec_disj {α : Type*} [Primcodable α] {f g : α → RawFormula}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).disj (g a) :=
  RawFormula.primrec_imp (RawFormula.primrec_neg hf) hg

theorem primrec_list_map_range {α β : Type*} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fg : α → ℕ → β} (hn : Primrec fn)
    (hg : Primrec fun p : α × ℕ => fg p.1 p.2) :
    Primrec fun a => (List.range (fn a)).map (fg a) :=
  Primrec.list_map (Primrec.list_range.comp hn) hg.to₂

theorem primrec_match_trans {α β : Type*} [Primcodable α] [Primcodable β]
    {fM : α → MinskyMachine} {fk : α → ℕ} {fnone : α → β} {fsome : α → MinskyTrans → β}
    (hM : Primrec fM) (hk : Primrec fk) (hnone : Primrec fnone)
    (hsome : Primrec fun p : α × MinskyTrans => fsome p.1 p.2) :
    Primrec fun a =>
      match (fM a).trans[fk a]? with
      | some t => fsome a t
      | none => fnone a := by
  have hget : Primrec fun a => (fM a).trans[fk a]? :=
    Primrec.list_getElem?.comp (MinskyMachine.primrec_trans.comp hM) hk
  exact (Primrec.option_casesOn hget hnone hsome.to₂).of_eq fun a => by
    cases (fM a).trans[fk a]? <;> rfl

/-! ### Shared atomic formula realization lemmas -/

theorem realize_fActS_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) (a v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (fActS a v) env ↔
      ∃ (i : w.Pos) (a' : Fin aS) (p : Fin nS ⊕ Fin nSE),
        x = .inl i ∧ w.eventAt i = .inl (a', p) ∧ a'.val = a := by
  simp only [fActS_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m, _ | _⟩
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      subst hms
      rw [DataWord.interp_actS] at hint
      obtain ⟨i, rfl, a', p, hev, ha⟩ := hint
      exact ⟨i, a', p, rfl, hev, ha⟩
    · cases hms
  · rintro ⟨i, a', p, rfl, hev, ha⟩
    exact ⟨[.inl i], rfl, by rw [DataWord.interp_actS]; exact ⟨i, rfl, a', p, hev, ha⟩⟩

theorem realize_fActE_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) (a v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (fActE a v) env ↔
      ∃ (i : w.Pos) (a' : Fin aE) (p : Fin nE ⊕ Fin nSE),
        x = .inl i ∧ w.eventAt i = .inr (a', p) ∧ a'.val = a := by
  simp only [fActE_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m, _ | _⟩
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      subst hms
      rw [DataWord.interp_actE] at hint
      obtain ⟨i, rfl, a', p, hev, ha⟩ := hint
      exact ⟨i, a', p, rfl, hev, ha⟩
    · cases hms
  · rintro ⟨i, a', p, rfl, hev, ha⟩
    exact ⟨[.inl i], rfl, by rw [DataWord.interp_actE]; exact ⟨i, rfl, a', p, hev, ha⟩⟩

theorem realize_fSucc_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) {u v : ℕ}
    (env : ℕ → Option w.Dom) {x y : w.Dom} (hx : env u = some x) (hy : env v = some y) :
    realizeOpt w.interp (fSucc u v) env ↔
      ∃ (i j : w.Pos), x = .inl i ∧ y = .inl j ∧ DataWord.posIdx i = DataWord.posIdx j + 1 := by
  simp only [fSucc_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx, hy]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m1, _ | ⟨m2, _ | _⟩⟩
    · cases hms
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      rcases hms with ⟨rfl, rfl⟩
      cases x with
      | inr p => simp at hint
      | inl i =>
        cases y with
        | inr p => simp at hint
        | inl j => rw [DataWord.interp_succ_inl] at hint; exact ⟨i, j, rfl, rfl, hint⟩
    · cases hms
  · rintro ⟨i, j, rfl, rfl, hij⟩
    exact ⟨[.inl i, .inl j], rfl, by rw [DataWord.interp_succ_inl]; exact hij⟩

theorem realize_fLt_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) {u v : ℕ}
    (env : ℕ → Option w.Dom) {x y : w.Dom} (hx : env u = some x) (hy : env v = some y) :
    realizeOpt w.interp (fLt u v) env ↔
      ∃ (i j : w.Pos), x = .inl i ∧ y = .inl j ∧ DataWord.posIdx i < DataWord.posIdx j := by
  simp only [fLt_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx, hy]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m1, _ | ⟨m2, _ | _⟩⟩
    · cases hms
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      rcases hms with ⟨rfl, rfl⟩
      cases x with
      | inr p => simp at hint
      | inl i =>
        cases y with
        | inr p => simp at hint
        | inl j => rw [DataWord.interp_lt_inl] at hint; exact ⟨i, j, rfl, rfl, hint⟩
    · cases hms
  · rintro ⟨i, j, rfl, rfl, hij⟩
    exact ⟨[.inl i, .inl j], rfl, by rw [DataWord.interp_lt_inl]; exact hij⟩

theorem realize_fSim_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) {u v : ℕ}
    (env : ℕ → Option w.Dom) {x y : w.Dom} (hx : env u = some x) (hy : env v = some y) :
    realizeOpt w.interp (fSim u v) env ↔ w.domProc x = w.domProc y := by
  simp only [fSim_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx, hy]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m1, _ | ⟨m2, _ | _⟩⟩
    · cases hms
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      rcases hms with ⟨rfl, rfl⟩
      rwa [DataWord.interp_sim] at hint
    · cases hms
  · intro h; exact ⟨[x, y], rfl, by rwa [DataWord.interp_sim]⟩

theorem realize_fProcSE_at_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) (v : ℕ)
    (env : ℕ → Option w.Dom) {x : w.Dom} (hx : env v = some x) :
    realizeOpt w.interp (fProcSE v) env ↔ ∃ p : Fin nSE, x = .inr (.inr (.inr p)) := by
  simp only [fProcSE_eq, realizeOpt_rel, List.map_cons, List.map_nil, hx]
  constructor
  · rintro ⟨ms, hms, hint⟩
    rcases ms with _ | ⟨m, _ | _⟩
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      subst hms
      rwa [DataWord.interp_procSE] at hint
    · cases hms
  · rintro ⟨p, rfl⟩
    exact ⟨[.inr (.inr (.inr p))], rfl, by rw [DataWord.interp_procSE]; exact ⟨p, rfl⟩⟩

theorem realize_hasEnvProc_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) :
    w.Models (RawFormula.ex 0 (fProcE 0)) ↔ 0 < nE := by
  rw [DataWord.models_iff, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    simp only [fProcE_eq, realizeOpt_rel, List.map_cons, List.map_nil, Function.update_self] at hm
    obtain ⟨ms, hms, hint⟩ := hm
    rcases ms with _ | ⟨m', _ | _⟩
    · cases hms
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hms
      subst hms
      rw [DataWord.interp_procE] at hint
      obtain ⟨p, _⟩ := hint
      exact Nat.pos_of_ne_zero (Fin.pos p).ne'
    · cases hms
  · intro hnE
    refine ⟨.inr (.inr (.inl ⟨0, hnE⟩)), ?_⟩
    simp only [fProcE_eq, realizeOpt_rel, List.map_cons, List.map_nil, Function.update_self]
    exact ⟨[.inr (.inr (.inl ⟨0, hnE⟩))], rfl, by rw [DataWord.interp_procE]; exact ⟨⟨0, hnE⟩, rfl⟩⟩

theorem realize_hasSharedProc_gen {aS aE nS nE nSE : ℕ} (w : DataWord aS aE nS nE nSE) :
    w.Models (RawFormula.ex 0 (fProcSE 0)) ↔ 0 < nSE := by
  rw [DataWord.models_iff, realizeOpt_ex]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨p, _⟩ := (realize_fProcSE_at_gen w 0 _ (x := m) (by simp)).mp hm
    exact Nat.pos_of_ne_zero (Fin.pos p).ne'
  · intro hnSE
    exact ⟨.inr (.inr (.inr ⟨0, hnSE⟩)),
      (realize_fProcSE_at_gen w 0 _ (by simp)).mpr ⟨⟨0, hnSE⟩, rfl⟩⟩

/-! ### Extending a prefix-compatible history by pure-System moves -/

/-- Prefix compatibility: every System event in `h` agrees with `σ` on its strict prefix. -/
@[expose] def PrefixCompatible {aS aE nS nE nSE : ℕ} (σ : Strategy aS aE nS nE nSE)
    (h : List (Event aS aE nS nE nSE)) : Prop :=
  ∀ (i : Fin h.length) (s : SysEvent aS nS nSE),
    h[i.val] = .inl s → σ (h.take i.val) = some s

theorem prefixCompatible_nil {aS aE nS nE nSE : ℕ} (σ : Strategy aS aE nS nE nSE) :
    PrefixCompatible σ [] := fun i => Fin.elim0 i

theorem prefixCompatible_append_inr {aS aE nS nE nSE : ℕ} {σ : Strategy aS aE nS nE nSE}
    {h : List (Event aS aE nS nE nSE)} (hh : PrefixCompatible σ h) (e : EnvEvent aE nE nSE) :
    PrefixCompatible σ (h ++ [.inr e]) := by
  intro i s hi
  by_cases hlt : i.val < h.length
  · rw [List.getElem_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hh ⟨i.val, hlt⟩ s hi
  · have heq : i.val = h.length := by
      have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
    simp [heq] at hi

theorem prefixCompatible_append_inl {aS aE nS nE nSE : ℕ} {σ : Strategy aS aE nS nE nSE}
    {h : List (Event aS aE nS nE nSE)} (hh : PrefixCompatible σ h)
    {s₀ : SysEvent aS nS nSE} (hs : σ h = some s₀) :
    PrefixCompatible σ (h ++ [.inl s₀]) := by
  intro i s hi
  by_cases hlt : i.val < h.length
  · rw [List.getElem_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hh ⟨i.val, hlt⟩ s hi
  · have heq : i.val = h.length := by
      have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
    simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      Sum.inl.injEq] at hi
    subst hi
    simp [heq, hs]

theorem prefixCompatible_take {aS aE nS nE nSE : ℕ} {σ : Strategy aS aE nS nE nSE}
    {h : List (Event aS aE nS nE nSE)} (hh : PrefixCompatible σ h) (k : ℕ) :
    PrefixCompatible σ (h.take k) := by
  intro i s hi
  have hlen_t : (h.take k).length = min k h.length := List.length_take
  have hi_lt : i.val < (h.take k).length := i.isLt
  have hlt_h : i.val < h.length := by omega
  have hlt_k : i.val < k := by omega
  rw [List.getElem_take] at hi
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt_k)]
  exact hh ⟨i.val, hlt_h⟩ s hi

/-- Any prefix-compatible history `h₀` can be completed by pure-System moves into a `σ`-compatible
fair data word extending `h₀` (finite if `σ` ever returns `none`, infinite otherwise). -/
theorem extendPureSys {aS aE nS nE nSE : ℕ} (σ : Strategy aS aE nS nE nSE)
    (h₀ : List (Event aS aE nS nE nSE)) (hh₀ : PrefixCompatible σ h₀) :
    ∃ w : DataWord aS aE nS nE nSE,
      Compatible σ w ∧ Fair σ w ∧
      w.takePrefix h₀.length = h₀ ∧
      (∀ i : w.Pos, h₀.length ≤ DataWord.posIdx i → (w.eventAt i).isLeft) ∧
      (∀ l, w = .fin l → h₀.length ≤ l.length) := by
  let pref : ℕ → List (Event aS aE nS nE nSE) :=
    Nat.rec h₀ (fun _ h => match σ h with | some s => h ++ [.inl s] | none => h)
  have hstep_gen : ∀ m, (∀ j < m, (σ (pref j)).isSome) →
      (pref m).length = h₀.length + m ∧
      (pref m).take h₀.length = h₀ ∧
      PrefixCompatible σ (pref m) ∧
      (∀ i : Fin (pref m).length, h₀.length ≤ i.val → ((pref m)[i.val]).isLeft) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [pref], by simp [pref], hh₀, fun i hi => ?_⟩
      have hi0 : i.val < (pref 0).length := i.isLt
      have h0len : (pref 0).length = h₀.length := rfl
      omega
    | succ m ih =>
      obtain ⟨hlen, htake, hpc, hleft⟩ := ih fun j hj => hm j (Nat.lt_succ_of_lt hj)
      have hsome := hm m (Nat.lt_succ_self m)
      cases hs : σ (pref m) with
      | none => simp [hs] at hsome
      | some s₀ =>
        have hpm : pref (m + 1) = pref m ++ [.inl s₀] := by simp [pref, hs]
        refine ⟨by simp [hpm, hlen]; omega, ?_, ?_, fun i hi => ?_⟩
        · rw [hpm, List.take_append_of_le_length (by omega)]; exact htake
        · rw [hpm]; exact prefixCompatible_append_inl hpc hs
        · have hlen1 : (pref (m + 1)).length = (pref m).length + 1 := by simp [hpm]
          have hi_lt : i.val < (pref (m + 1)).length := i.isLt
          by_cases him : i.val < (pref m).length
          · have hget : (pref (m + 1))[i.val] = (pref m)[i.val] := by
              simp [hpm, List.getElem_append_left him]
            rw [hget]; exact hleft ⟨i.val, him⟩ hi
          · have hieq : i.val = (pref m).length := by omega
            have hget : (pref (m + 1))[i.val] = .inl s₀ := by simp [hpm, hieq]
            simp [hget]
  by_cases hfin : ∃ k : ℕ, σ (pref k) = none
  · classical
    let k := Nat.find hfin
    have hmin : σ (pref k) = none := Nat.find_spec hfin
    have hlt : ∀ j < k, (σ (pref j)).isSome := by
      intro j hj
      have hne : σ (pref j) ≠ none := Nat.find_min hfin hj
      cases h : σ (pref j) with
      | none => exact absurd h hne
      | some _ => rfl
    obtain ⟨hlen, htake, hpc, hleft⟩ := hstep_gen k hlt
    refine ⟨.fin (pref k), compatible_fin_iff.mpr ⟨hpc, hmin⟩, fair_fin σ _, ?_, ?_, fun l hl => ?_⟩
    · rw [DataWord.takePrefix_fin]; exact htake
    · intro i hi
      dsimp only [DataWord.pos_fin] at i
      rw [DataWord.posIdx_fin] at hi
      rw [DataWord.eventAt_fin]
      exact hleft i hi
    · cases hl; omega
  · push Not at hfin
    have hall : ∀ m, (σ (pref m)).isSome := fun m => by
      have hne := hfin m
      cases h : σ (pref m) with
      | none => exact absurd h hne
      | some _ => rfl
    have hgen : ∀ m, (pref m).length = h₀.length + m ∧ (pref m).take h₀.length = h₀ ∧
        PrefixCompatible σ (pref m) ∧
        (∀ i : Fin (pref m).length, h₀.length ≤ i.val → ((pref m)[i.val]).isLeft) :=
      fun m => hstep_gen m fun j _ => hall j
    let f : ℕ → Event aS aE nS nE nSE := fun i =>
      (pref (i + 1))[i]'(by rw [(hgen (i + 1)).1]; omega)
    have hpref_sub : ∀ m₁ m₂ (hle : m₁ ≤ m₂) i (hi1 : i < (pref m₁).length),
        (pref m₂)[i]'(by rw [(hgen m₁).1] at hi1; rw [(hgen m₂).1]; omega) = (pref m₁)[i] := by
      intro m₁ m₂ hle
      induction m₂, hle using Nat.le_induction with
      | base => intro _ _; rfl
      | succ m₂ hle ih =>
        intro i hi1
        have hlt2 : i < (pref m₂).length := by
          rw [(hgen m₁).1] at hi1; rw [(hgen m₂).1]; omega
        cases hs : σ (pref m₂) with
        | none => exact absurd hs (hfin m₂)
        | some s₀ =>
          have hpm : pref (m₂ + 1) = pref m₂ ++ [.inl s₀] := by simp [pref, hs]
          simp only [hpm, List.getElem_append_left hlt2]
          exact ih i hi1
    have hmap_le : ∀ n, (List.range n).map f = (pref n).take n := by
      intro n
      refine List.ext_getElem (by simp [(hgen n).1]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      have hle : i + 1 ≤ n := by simp at hi1; omega
      exact (hpref_sub (i + 1) n hle i (by rw [(hgen (i + 1)).1]; omega)).symm
    have hmap_ge : ∀ m, (List.range (h₀.length + m)).map f = pref m := by
      intro m
      rw [hmap_le]
      refine List.ext_getElem (by simp [(hgen (h₀.length + m)).1, (hgen m).1])
        fun i hi1 hi2 => ?_
      rw [List.getElem_take]
      exact hpref_sub m (h₀.length + m) (by omega) i hi2
    have hcomp : Compatible σ (.inf f) := by
      rw [compatible_inf_iff]
      intro i s hfi
      by_cases hlt0 : i < h₀.length
      · have h1 := hpref_sub 0 (i + 1) (Nat.zero_le _) i (by change i < h₀.length; exact hlt0)
        have hf0 : f i = h₀[i] := h1
        rw [hf0] at hfi
        have htake_eq : (List.range i).map f = h₀.take i := by
          rw [hmap_le]
          refine List.ext_getElem (by simp [(hgen i).1]; omega) fun j hj1 hj2 => ?_
          rw [List.getElem_take, List.getElem_take]
          exact hpref_sub 0 i (Nat.zero_le _) j (by simp [pref]; simp at hj1; omega)
        rw [htake_eq]
        exact hh₀ ⟨i, hlt0⟩ s hfi
      · obtain ⟨d, rfl⟩ : ∃ d, i = h₀.length + d := ⟨i - h₀.length, by omega⟩
        rw [hmap_ge d]
        cases hs : σ (pref d) with
        | none => exact absurd hs (hfin d)
        | some s₀ =>
          have hpm : pref (d + 1) = pref d ++ [.inl s₀] := by simp [pref, hs]
          have hfi' : f (h₀.length + d) = .inl s₀ := by
            dsimp only [f]
            have h1 := hpref_sub (d + 1) (h₀.length + d + 1) (by omega) (h₀.length + d)
              (by rw [(hgen (d + 1)).1]; omega)
            rw [h1]
            have hld := (hgen d).1
            simp [hpm, hld]
          rw [hfi'] at hfi; cases hfi; rfl
    have hleft_inf : ∀ i : ℕ, h₀.length ≤ i → (f i).isLeft := by
      intro i hi
      dsimp only [f]
      exact (hgen (i + 1)).2.2.2 ⟨i, by rw [(hgen (i + 1)).1]; omega⟩ hi
    have hfair : Fair σ (.inf f) :=
      fair_inf_iff.mpr fun _ N => ⟨max N h₀.length, le_max_left _ _, hleft_inf _ (le_max_right _ _)⟩
    have htake0 : (DataWord.inf f).takePrefix h₀.length = h₀ := by
      rw [DataWord.takePrefix_inf]
      simpa [pref] using hmap_ge 0
    refine ⟨.inf f, hcomp, hfair, htake0, fun i hi => ?_, fun _ h => by cases h⟩
    dsimp only [DataWord.pos_inf] at i
    rw [DataWord.posIdx_inf] at hi; rw [DataWord.eventAt_inf]; exact hleft_inf i hi

/-! ### Process-stamped Minsky counter schedules -/

/-- A process schedule `assign : Fin ts.length → Fin nS` for a transition list `ts` satisfies:
unique process per `inc c`, unique process per `dec c`, every `dec c` preceded by an `inc c` on
the same process, and every `zero c` preceded by matching `dec c` for every earlier `inc c`. -/
@[expose]
def ValidProcessSchedule {nS : ℕ} (ts : List MinskyTrans) (assign : Fin ts.length → Fin nS) :
    Prop :=
  (∀ (c : Bool) (i j : Fin ts.length),
    ts[i.val].op = .inc c → ts[j.val].op = .inc c → assign i = assign j → i = j) ∧
  (∀ (c : Bool) (i j : Fin ts.length),
    ts[i.val].op = .dec c → ts[j.val].op = .dec c → assign i = assign j → i = j) ∧
  (∀ (c : Bool) (i : Fin ts.length), ts[i.val].op = .dec c →
    ∃ j : Fin ts.length, j.val < i.val ∧ ts[j.val].op = .inc c ∧ assign j = assign i) ∧
  (∀ (c : Bool) (i : Fin ts.length), ts[i.val].op = .zero c →
    ∀ j : Fin ts.length, j.val < i.val → ts[j.val].op = .inc c →
      ∃ k : Fin ts.length, k.val < i.val ∧ ts[k.val].op = .dec c ∧ assign k = assign j)

/-- Forward counter schedule: every valid Minsky run admits a `ValidProcessSchedule` on
`nS = ts.length + 1` processes (so `0 < nS`). -/
theorem validRun_exists_process_schedule (M : MinskyMachine) (ts : List MinskyTrans)
    (hrun : M.ValidRun ts) :
    ∃ assign : Fin ts.length → Fin (ts.length + 1), ValidProcessSchedule ts assign := by
  rw [MinskyMachine.validRun_iff] at hrun
  obtain ⟨v₀, v₁, hrf⟩ := hrun
  -- Stronger invariant by induction on prefix length: active sets `A₀, A₁ ⊆ Fin (ts.length + 1)`
  -- have cardinalities equal to current counter values, and every used process for `inc c`
  -- is `< r`.
  suffices hgen : ∀ (L : List MinskyTrans) (q v0 v1 : ℕ),
      M.RunFrom (M.initState, 0, 0) L (q, v0, v1) →
      ∃ (assign : Fin L.length → Fin (L.length + 1))
        (act : Bool → Finset (Fin (L.length + 1))),
        ValidProcessSchedule L assign ∧
        (act false).card = v0 ∧ (act true).card = v1 ∧
        (∀ c p, p ∈ act c ↔
          (∃ j : Fin L.length, L[j.val].op = .inc c ∧ assign j = p) ∧
          ¬ ∃ k : Fin L.length, L[k.val].op = .dec c ∧ assign k = p) ∧
        (∀ c (j : Fin L.length), L[j.val].op = .inc c → (assign j).val < L.length) by
    obtain ⟨assign, _, hsched, _⟩ := hgen ts M.haltState v₀ v₁ hrf
    exact ⟨assign, hsched⟩
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro q v0 v1 h
    simp only [MinskyMachine.runFrom_nil, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    refine ⟨fun i => Fin.elim0 i, fun _ => ∅, ?_, rfl, rfl, fun c p => ?_, fun _ i => Fin.elim0 i⟩
    · exact ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
        fun _ i => Fin.elim0 i⟩
    · simp
  | append_singleton L t ih =>
    intro q v0 v1 h
    have hsplit : ∃ cm, M.RunFrom (M.initState, 0, 0) L cm ∧ MinskyStep M t cm (q, v0, v1) := by
      have haux : ∀ (A : List MinskyTrans) (c c' : MinskyConfig),
          M.RunFrom c (A ++ [t]) c' → ∃ cm, M.RunFrom c A cm ∧ MinskyStep M t cm c' := by
        intro A
        induction A with
        | nil =>
          intro c c' h0; simp only [List.nil_append, MinskyMachine.runFrom_cons,
            MinskyMachine.runFrom_nil] at h0
          obtain ⟨cm, hs, rfl⟩ := h0; exact ⟨c, by rw [MinskyMachine.runFrom_nil], hs⟩
        | cons a A ihA =>
          intro c c' h0; simp only [List.cons_append, MinskyMachine.runFrom_cons] at h0
          obtain ⟨c1, hs1, hr1⟩ := h0
          obtain ⟨cm, hrm, hsm⟩ := ihA c1 c' hr1
          exact ⟨cm, (MinskyMachine.runFrom_cons ..).mpr ⟨c1, hs1, hrm⟩, hsm⟩
      exact haux L _ _ h
    obtain ⟨⟨qm, u0, u1⟩, hrm, hst⟩ := hsplit
    obtain ⟨assign₀, act₀, hsched₀, hcard0, hcard1, hact, hlt_inc⟩ := ih qm u0 u1 hrm
    let lift : Fin (L.length + 1) → Fin ((L ++ [t]).length + 1) := fun p =>
      ⟨p.val, by simp; omega⟩
    have hlift_inj : Function.Injective lift := fun a b hab =>
      Fin.ext (by simpa [lift] using congrArg Fin.val hab)
    let actL : Bool → Finset (Fin ((L ++ [t]).length + 1)) := fun c =>
      (act₀ c).map ⟨lift, hlift_inj⟩
    let fresh : Fin ((L ++ [t]).length + 1) := ⟨L.length, by simp; omega⟩
    have hfresh_ne : ∀ (c : Bool) (j : Fin L.length), L[j.val].op = .inc c →
        lift (assign₀ j) ≠ fresh := fun c j hj heq => by
      have h1 := congrArg Fin.val heq
      have h2 := hlt_inc c j hj
      dsimp only [lift, fresh] at h1; omega
    -- Choose process `p_new` for the final step `t`.
    have hex_p : ∃ (p_new : Fin ((L ++ [t]).length + 1))
        (act1 : Bool → Finset (Fin ((L ++ [t]).length + 1))),
        (match t.op with
          | .inc c => p_new = fresh ∧ act1 c = insert fresh (actL c) ∧ act1 (!c) = actL (!c)
          | .dec c => p_new ∈ actL c ∧ act1 c = (actL c).erase p_new ∧ act1 (!c) = actL (!c)
          | .zero c => actL c = ∅ ∧ act1 false = actL false ∧ act1 true = actL true) ∧
        (act1 false).card = v0 ∧ (act1 true).card = v1 := by
      rw [minskyStep_iff] at hst
      rcases hst with ⟨_, _, _, hop⟩
      cases ht : t.op with
      | inc c =>
        rw [ht] at hop
        have hnotmem : fresh ∉ actL c := by
          simp only [actL, Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro ⟨p, hp, hpf⟩
          obtain ⟨⟨j, hj, rfl⟩, _⟩ := (hact c p).mp hp
          exact hfresh_ne c j hj hpf
        refine ⟨fresh, fun b => if b = c then insert fresh (actL c) else actL b, ?_, ?_, ?_⟩
        · cases c <;> simp
        · cases c <;> dsimp only at hop <;>
            simp [actL, Finset.card_insert_of_notMem hnotmem, hcard0, hop.1]
        · cases c <;> dsimp only at hop <;>
            simp [actL, Finset.card_insert_of_notMem hnotmem, hcard1, hop.2]
      | dec c =>
        rw [ht] at hop
        have hne : (actL c).Nonempty := by
          rw [← Finset.card_pos]
          cases c <;> dsimp only at hop <;> simp [actL, hcard0, hcard1] <;> omega
        obtain ⟨p, hp⟩ := hne
        refine ⟨p, fun b => if b = c then (actL c).erase p else actL b, ?_, ?_, ?_⟩
        · cases c <;> simp [hp]
        · cases c <;> dsimp only at hop
          · simp only [↓reduceIte, Finset.card_erase_of_mem hp, actL, Finset.card_map, hcard0]
            omega
          · simp [actL, hcard0, hop.1]
        · cases c <;> dsimp only at hop
          · simp [actL, hcard1, hop.2]
          · simp only [↓reduceIte, Finset.card_erase_of_mem hp, actL, Finset.card_map, hcard1]
            omega
      | zero c =>
        rw [ht] at hop
        have hemp : actL c = ∅ := by
          rw [← Finset.card_eq_zero]
          cases c <;> dsimp only at hop <;> simp [actL, hcard0, hcard1, hop.1]
        refine ⟨fresh, actL, ?_, ?_, ?_⟩
        · exact ⟨hemp, rfl, rfl⟩
        · cases c <;> dsimp only at hop <;> simp [actL, hcard0, hop.1, hop.2.1]
        · cases c <;> dsimp only at hop <;> simp [actL, hcard1, hop.1, hop.2.2]
    obtain ⟨p_new, act1, hspec, hc0, hc1⟩ := hex_p
    let assign1 : Fin (L ++ [t]).length → Fin ((L ++ [t]).length + 1) := fun i =>
      if hlt : i.val < L.length then lift (assign₀ ⟨i.val, hlt⟩) else p_new
    have hget_lt : ∀ (i : Fin (L ++ [t]).length) (hlt : i.val < L.length),
        (L ++ [t])[i.val] = L[i.val] := fun i hlt => List.getElem_append_left hlt
    have hget_last : ∀ (i : Fin (L ++ [t]).length), ¬ i.val < L.length →
        i.val = L.length ∧ (L ++ [t])[i.val] = t := fun i hge => by
      have hi : i.val = L.length := by have := i.isLt; simp at this; omega
      exact ⟨hi, by simp [hi]⟩
    have hass_lt : ∀ (i : Fin (L ++ [t]).length) (hlt : i.val < L.length),
        assign1 i = lift (assign₀ ⟨i.val, hlt⟩) := fun i hlt => by
      simp only [assign1, hlt, ↓reduceDIte]
    have hass_last : ∀ (i : Fin (L ++ [t]).length), ¬ i.val < L.length →
        assign1 i = p_new := fun i hge => by simp only [assign1, hge, ↓reduceDIte]
    refine ⟨assign1, act1, ?_, hc0, hc1, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · -- Unique `inc c`
        intro c i j hi hj heq
        by_cases hilt : i.val < L.length <;> by_cases hjlt : j.val < L.length
        · rw [hget_lt i hilt] at hi; rw [hget_lt j hjlt] at hj
          rw [hass_lt i hilt, hass_lt j hjlt] at heq
          have hfe := hsched₀.1 c ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hi hj (hlift_inj heq)
          exact Fin.ext (by simpa using congrArg Fin.val hfe)
        · rw [hget_lt i hilt] at hi; obtain ⟨_, hjt⟩ := hget_last j hjlt; rw [hjt] at hj
          rw [hass_lt i hilt, hass_last j hjlt] at heq
          rw [hj] at hspec; rw [hspec.1] at heq
          exact False.elim (hfresh_ne c ⟨i.val, hilt⟩ hi heq)
        · rw [hget_lt j hjlt] at hj; obtain ⟨_, hit⟩ := hget_last i hilt; rw [hit] at hi
          rw [hass_last i hilt, hass_lt j hjlt] at heq
          rw [hi] at hspec; rw [hspec.1] at heq
          exact False.elim (hfresh_ne c ⟨j.val, hjlt⟩ hj heq.symm)
        · obtain ⟨hie, _⟩ := hget_last i hilt; obtain ⟨hje, _⟩ := hget_last j hjlt
          exact Fin.ext (by omega)
      · -- Unique `dec c`
        intro c i j hi hj heq
        by_cases hilt : i.val < L.length <;> by_cases hjlt : j.val < L.length
        · rw [hget_lt i hilt] at hi; rw [hget_lt j hjlt] at hj
          rw [hass_lt i hilt, hass_lt j hjlt] at heq
          have hfe := hsched₀.2.1 c ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hi hj (hlift_inj heq)
          exact Fin.ext (by simpa using congrArg Fin.val hfe)
        · rw [hget_lt i hilt] at hi; obtain ⟨_, hjt⟩ := hget_last j hjlt; rw [hjt] at hj
          rw [hass_lt i hilt, hass_last j hjlt] at heq
          rw [hj] at hspec
          have hp := hspec.1
          simp only [actL, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
          obtain ⟨p₀, hp₀, hp₀eq⟩ := hp
          have hne := ((hact c p₀).mp hp₀).2
          exact False.elim (hne ⟨⟨i.val, hilt⟩, hi, hlift_inj (heq.trans hp₀eq.symm)⟩)
        · rw [hget_lt j hjlt] at hj; obtain ⟨_, hit⟩ := hget_last i hilt; rw [hit] at hi
          rw [hass_last i hilt, hass_lt j hjlt] at heq
          rw [hi] at hspec
          have hp := hspec.1
          simp only [actL, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
          obtain ⟨p₀, hp₀, hp₀eq⟩ := hp
          have hne := ((hact c p₀).mp hp₀).2
          exact False.elim (hne ⟨⟨j.val, hjlt⟩, hj, hlift_inj (heq.symm.trans hp₀eq.symm)⟩)
        · obtain ⟨hie, _⟩ := hget_last i hilt; obtain ⟨hje, _⟩ := hget_last j hjlt
          exact Fin.ext (by omega)
      · -- Every `dec c` preceded by `inc c`
        intro c i hi
        by_cases hilt : i.val < L.length
        · rw [hget_lt i hilt] at hi
          obtain ⟨j, hji, hjop, hjeq⟩ := hsched₀.2.2.1 c ⟨i.val, hilt⟩ hi
          refine ⟨⟨j.val, by simp; omega⟩, hji, ?_, ?_⟩
          · rw [List.getElem_append_left j.isLt]; exact hjop
          · rw [hass_lt ⟨j.val, _⟩ j.isLt, hass_lt i hilt, hjeq]
        · obtain ⟨hie, hit⟩ := hget_last i hilt; rw [hit] at hi
          rw [hi] at hspec
          have hp := hspec.1
          simp only [actL, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
          obtain ⟨p₀, hp₀, hp₀eq⟩ := hp
          obtain ⟨⟨j, hjop, hjeq⟩, _⟩ := (hact c p₀).mp hp₀
          refine ⟨⟨j.val, by simp; omega⟩, by dsimp only; omega, ?_, ?_⟩
          · rw [List.getElem_append_left j.isLt]; exact hjop
          · rw [hass_lt ⟨j.val, _⟩ j.isLt, hass_last i hilt, hjeq, hp₀eq]
      · -- Every `zero c` has all earlier `inc c` matched by earlier `dec c`
        intro c i hi j hji hjop
        by_cases hilt : i.val < L.length
        · have hjlt : j.val < L.length := by omega
          rw [hget_lt i hilt] at hi; rw [hget_lt j hjlt] at hjop
          obtain ⟨k, hki, hkop, hkeq⟩ := hsched₀.2.2.2 c ⟨i.val, hilt⟩ hi ⟨j.val, hjlt⟩ hji hjop
          refine ⟨⟨k.val, by simp; omega⟩, hki, ?_, ?_⟩
          · rw [List.getElem_append_left k.isLt]; exact hkop
          · rw [hass_lt ⟨k.val, _⟩ k.isLt, hass_lt j hjlt, hkeq]
        · obtain ⟨hie, hit⟩ := hget_last i hilt; rw [hit] at hi
          have hjlt : j.val < L.length := by omega
          rw [hget_lt j hjlt] at hjop
          rw [hi] at hspec
          have hnot : assign₀ ⟨j.val, hjlt⟩ ∉ act₀ c := by
            intro hmem
            have : lift (assign₀ ⟨j.val, hjlt⟩) ∈ actL c :=
              Finset.mem_map.mpr ⟨_, hmem, rfl⟩
            rw [hspec.1] at this; exact Finset.notMem_empty _ this
          have hdec : ∃ k : Fin L.length, L[k.val].op = .dec c ∧
              assign₀ k = assign₀ ⟨j.val, hjlt⟩ := by
            by_contra hno
            exact hnot ((hact c _).mpr ⟨⟨⟨j.val, hjlt⟩, hjop, rfl⟩, hno⟩)
          obtain ⟨k, hkop, hkeq⟩ := hdec
          refine ⟨⟨k.val, by simp; omega⟩, by dsimp only; omega, ?_, ?_⟩
          · rw [List.getElem_append_left k.isLt]; exact hkop
          · rw [hass_lt ⟨k.val, _⟩ k.isLt, hass_lt j hjlt, hkeq]
    · -- Characterization of `act1`
      intro c p
      have hactL_iff : ∀ c p, p ∈ actL c ↔
          (∃ j : Fin L.length, L[j.val].op = .inc c ∧ lift (assign₀ j) = p) ∧
          ¬ ∃ k : Fin L.length, L[k.val].op = .dec c ∧ lift (assign₀ k) = p := by
        intro c p; constructor
        · intro hp
          simp only [actL, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
          obtain ⟨p₀, hp₀, rfl⟩ := hp
          obtain ⟨⟨j, hj, hje⟩, hno⟩ := (hact c p₀).mp hp₀
          exact ⟨⟨j, hj, congrArg lift hje⟩, fun ⟨k, hk, hke⟩ => hno ⟨k, hk, hlift_inj hke⟩⟩
        · rintro ⟨⟨j, hj, rfl⟩, hno⟩
          refine Finset.mem_map.mpr ⟨assign₀ j, (hact c _).mpr ⟨⟨j, hj, rfl⟩, ?_⟩, rfl⟩
          rintro ⟨k, hk, hke⟩; exact hno ⟨k, hk, congrArg lift hke⟩
      have hex_inc_iff : ∀ c p,
          (∃ j : Fin (L ++ [t]).length, (L ++ [t])[j.val].op = .inc c ∧ assign1 j = p) ↔
            (∃ j : Fin L.length, L[j.val].op = .inc c ∧ lift (assign₀ j) = p) ∨
            (t.op = .inc c ∧ p_new = p) := by
        intro c p; constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hlt : j.val < L.length
          · left; rw [hget_lt j hlt] at hj; rw [hass_lt j hlt]; exact ⟨⟨j.val, hlt⟩, hj, rfl⟩
          · right; obtain ⟨_, hjt⟩ := hget_last j hlt; rw [hjt] at hj; rw [hass_last j hlt]
            exact ⟨hj, rfl⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨ht, rfl⟩)
          · refine ⟨⟨j.val, by simp; omega⟩, ?_, hass_lt _ j.isLt⟩
            rw [List.getElem_append_left j.isLt]; exact hj
          · refine ⟨⟨L.length, by simp⟩, ?_, hass_last _ (by dsimp only; omega)⟩
            simp [ht]
      have hex_dec_iff : ∀ c p,
          (∃ k : Fin (L ++ [t]).length, (L ++ [t])[k.val].op = .dec c ∧ assign1 k = p) ↔
            (∃ k : Fin L.length, L[k.val].op = .dec c ∧ lift (assign₀ k) = p) ∨
            (t.op = .dec c ∧ p_new = p) := by
        intro c p; constructor
        · rintro ⟨k, hk, rfl⟩
          by_cases hlt : k.val < L.length
          · left; rw [hget_lt k hlt] at hk; rw [hass_lt k hlt]; exact ⟨⟨k.val, hlt⟩, hk, rfl⟩
          · right; obtain ⟨_, hkt⟩ := hget_last k hlt; rw [hkt] at hk; rw [hass_last k hlt]
            exact ⟨hk, rfl⟩
        · rintro (⟨k, hk, rfl⟩ | ⟨ht, rfl⟩)
          · refine ⟨⟨k.val, by simp; omega⟩, ?_, hass_lt _ k.isLt⟩
            rw [List.getElem_append_left k.isLt]; exact hk
          · refine ⟨⟨L.length, by simp⟩, ?_, hass_last _ (by dsimp only; omega)⟩
            simp [ht]
      rw [hex_inc_iff, hex_dec_iff]
      cases ht : t.op with
      | inc c₀ =>
        rw [ht] at hspec
        by_cases hcc : c = c₀
        · subst hcc
          rw [hspec.2.1, Finset.mem_insert, hactL_iff]
          have hno_dec_fresh : ¬ ∃ k : Fin L.length, L[k.val].op = .dec c ∧
              lift (assign₀ k) = fresh := by
            rintro ⟨k, hk, hkf⟩
            obtain ⟨j, _, hjop, hjeq⟩ := hsched₀.2.2.1 c k hk
            exact hfresh_ne c j hjop (by rw [hjeq]; exact hkf)
          rcases eq_or_ne p fresh with rfl | hne
          · simp [hspec.1, hno_dec_fresh]
          · simp [hne, hspec.1, Ne.symm hne]
        · have hnot : c = !c₀ := by cases c <;> cases c₀ <;> simp_all
          subst hnot
          rw [hspec.2.2, hactL_iff]
          have hne_op : MinskyOp.inc c₀ ≠ MinskyOp.inc (!c₀) := by cases c₀ <;> simp
          simp [hne_op]
      | dec c₀ =>
        rw [ht] at hspec
        by_cases hcc : c = c₀
        · subst hcc
          rw [hspec.2.1, Finset.mem_erase, hactL_iff]
          simp only [reduceCtorEq, false_and, or_false, true_and, not_or]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, Ne.symm h1⟩,
            fun ⟨h2, h3, h1⟩ => ⟨Ne.symm h1, h2, h3⟩⟩
        · have hnot : c = !c₀ := by cases c <;> cases c₀ <;> simp_all
          subst hnot
          rw [hspec.2.2, hactL_iff]
          have hne_op : MinskyOp.dec c₀ ≠ MinskyOp.dec (!c₀) := by cases c₀ <;> simp
          simp [hne_op]
      | zero c₀ =>
        rw [ht] at hspec
        cases c
        · rw [hspec.2.1, hactL_iff]; simp
        · rw [hspec.2.2, hactL_iff]; simp
    · -- Bound `(assign1 j).val < (L ++ [t]).length` for all `inc c`
      intro c j hj
      by_cases hlt : j.val < L.length
      · rw [hget_lt j hlt] at hj; rw [hass_lt j hlt]
        have := hlt_inc c ⟨j.val, hlt⟩ hj; simp [lift]
      · obtain ⟨_, hjt⟩ := hget_last j hlt; rw [hjt] at hj
        rw [hass_last j hlt]
        rw [hj] at hspec; rw [hspec.1]; simp [fresh]

/-- Reverse counter schedule: any transition sequence `ts` with chained states from `M.initState`
to `M.haltState` and a `ValidProcessSchedule` yields `M.Halts`. -/
theorem halts_of_process_schedule {nS : ℕ} (M : MinskyMachine) (ts : List MinskyTrans)
    (qs : Fin (ts.length + 1) → ℕ) (assign : Fin ts.length → Fin nS)
    (hmem : ∀ i : Fin ts.length, ts[i.val] ∈ M.trans)
    (hinit : qs ⟨0, by omega⟩ = M.initState)
    (hhalt : qs ⟨ts.length, by omega⟩ = M.haltState)
    (hsrc : ∀ i : Fin ts.length, ts[i.val].src = qs ⟨i.val, by omega⟩)
    (hdst : ∀ i : Fin ts.length, ts[i.val].dst = qs ⟨i.val + 1, by omega⟩)
    (hsched : ValidProcessSchedule ts assign) :
    M.Halts := by
  classical
  let active (k : ℕ) (c : Bool) : Finset (Fin nS) :=
    Finset.univ.filter fun p =>
      (∃ j : Fin ts.length, j.val < k ∧ ts[j.val].op = .inc c ∧ assign j = p) ∧
      ¬ ∃ j : Fin ts.length, j.val < k ∧ ts[j.val].op = .dec c ∧ assign j = p
  have hreach : ∀ k (hk : k ≤ ts.length),
      Relation.ReflTransGen (fun x y => ∃ t, MinskyStep M t x y)
        (M.initState, 0, 0) (qs ⟨k, by omega⟩, (active k false).card, (active k true).card) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : active 0 false = ∅ := by ext p; simp [active]
      have h1 : active 0 true = ∅ := by ext p; simp [active]
      rw [hinit, h0, h1, Finset.card_empty]
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      refine Relation.ReflTransGen.tail ihk ⟨ts[k]'(by omega), ?_⟩
      let ik : Fin ts.length := ⟨k, by omega⟩
      rw [minskyStep_iff]
      refine ⟨hmem ik, (hsrc ik).symm, (hdst ik).symm, ?_⟩
      have hsame : ∀ c, ts[k].op ≠ .inc c → ts[k].op ≠ .dec c →
          active (k + 1) c = active k c := by
        intro c hni hnd
        ext p; simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_inc : (∃ j : Fin ts.length, j.val < k + 1 ∧ ts[j.val].op = .inc c ∧ assign j = p) ↔
            (∃ j : Fin ts.length, j.val < k ∧ ts[j.val].op = .inc c ∧ assign j = p) := by
          constructor
          · rintro ⟨j, hj, hop, ha⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact ⟨j, hlt, hop, ha⟩
            · simp only [heq] at hop; exact absurd hop hni
          · rintro ⟨j, hj, hop, ha⟩; exact ⟨j, by omega, hop, ha⟩
        have heq_dec : (∃ j : Fin ts.length, j.val < k + 1 ∧ ts[j.val].op = .dec c ∧ assign j = p) ↔
            (∃ j : Fin ts.length, j.val < k ∧ ts[j.val].op = .dec c ∧ assign j = p) := by
          constructor
          · rintro ⟨j, hj, hop, ha⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact ⟨j, hlt, hop, ha⟩
            · simp only [heq] at hop; exact absurd hop hnd
          · rintro ⟨j, hj, hop, ha⟩; exact ⟨j, by omega, hop, ha⟩
        rw [heq_inc, heq_dec]
      cases hop : ts[k].op with
      | inc c =>
        have hnotmem : assign ik ∉ active k c := by
          simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          rintro ⟨j, hj, hjop, hja⟩ _
          have := hsched.1 c j ik hjop hop hja
          have : j.val = k := congrArg Fin.val this
          omega
        have hno_dec_k : ¬ ∃ j : Fin ts.length, j.val < k ∧ ts[j.val].op = .dec c ∧
            assign j = assign ik := by
          rintro ⟨j, hj, hjop, hja⟩
          obtain ⟨j', hj'lt, hj'op, hj'a⟩ := hsched.2.2.1 c j hjop
          have := hsched.1 c j' ik hj'op hop (hj'a.trans hja)
          have : j'.val = k := congrArg Fin.val this
          omega
        have hins : active (k + 1) c = insert (assign ik) (active k c) := by
          ext p; simp only [active, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hj, hjop, rfl⟩, hnd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · right; exact ⟨⟨j, hlt, hjop, rfl⟩, fun ⟨m, hm, hmop, hma⟩ =>
                hnd ⟨m, by omega, hmop, hma⟩⟩
            · left; exact congrArg assign (Fin.ext heq)
          · rintro (rfl | ⟨⟨j, hj, hjop, rfl⟩, hnd⟩)
            · refine ⟨⟨ik, by dsimp [ik]; omega, hop, rfl⟩, fun ⟨m, hm, hmop, hma⟩ => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
              · exact hno_dec_k ⟨m, hlt, hmop, hma⟩
              · simp only [heq, hop] at hmop; cases hmop
            · refine ⟨⟨j, by omega, hjop, rfl⟩, fun ⟨m, hm, hmop, hma⟩ => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
              · exact hnd ⟨m, hlt, hmop, hma⟩
              · simp only [heq, hop] at hmop; cases hmop
        have hother := hsame (!c) (by rw [hop]; cases c <;> simp) (by rw [hop]; cases c <;> simp)
        cases c
        · simp only [Bool.not_false] at hother
          exact ⟨by dsimp only; rw [hins, Finset.card_insert_of_notMem hnotmem],
            by dsimp only; rw [hother]⟩
        · simp only [Bool.not_true] at hother
          exact ⟨by dsimp only; rw [hother],
            by dsimp only; rw [hins, Finset.card_insert_of_notMem hnotmem]⟩
      | dec c =>
        have hmem_k : assign ik ∈ active k c := by
          simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, fun ⟨j, hj, hjop, hja⟩ => ?_⟩
          · obtain ⟨j, hjlt, hjop, hja⟩ := hsched.2.2.1 c ik hop
            exact ⟨j, hjlt, hjop, hja⟩
          · have := hsched.2.1 c j ik hjop hop hja
            have : j.val = k := congrArg Fin.val this; omega
        have herase : active (k + 1) c = (active k c).erase (assign ik) := by
          ext p; simp only [active, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hj, hjop, rfl⟩, hnd⟩
            have hne : assign j ≠ assign ik := fun heq =>
              hnd ⟨ik, by dsimp [ik]; omega, hop, heq.symm⟩
            refine ⟨hne, ⟨j, ?_, hjop, rfl⟩, fun ⟨m, hm, hmop, hma⟩ =>
              hnd ⟨m, by omega, hmop, hma⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hlt
            · simp only [heq, hop] at hjop; cases hjop
          · rintro ⟨hne, ⟨j, hj, hjop, rfl⟩, hnd⟩
            refine ⟨⟨j, by omega, hjop, rfl⟩, fun ⟨m, hm, hmop, hma⟩ => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
            · exact hnd ⟨m, hlt, hmop, hma⟩
            · exact hne (hma.symm.trans (congrArg assign (Fin.ext heq)))
        have hother := hsame (!c) (by rw [hop]; cases c <;> simp) (by rw [hop]; cases c <;> simp)
        have hcard_er := Finset.card_erase_add_one hmem_k
        cases c
        · simp only [Bool.not_false] at hother
          exact ⟨by dsimp only; rw [herase]; omega, by dsimp only; rw [hother]⟩
        · simp only [Bool.not_true] at hother
          exact ⟨by dsimp only; rw [hother], by dsimp only; rw [herase]; omega⟩
      | zero c =>
        have hemp : active k c = ∅ := by
          ext p; simp only [active, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and, not_not]
          rintro ⟨j, hj, hjop, rfl⟩
          obtain ⟨m, hmlt, hmop, hma⟩ := hsched.2.2.2 c ik hop j hj hjop
          exact ⟨m, hmlt, hmop, hma⟩
        have hsame0 := hsame false (by rw [hop]; simp) (by rw [hop]; simp)
        have hsame1 := hsame true (by rw [hop]; simp) (by rw [hop]; simp)
        cases c
        · exact ⟨by dsimp only; rw [hemp, Finset.card_empty],
            by dsimp only; rw [hsame0, hemp, Finset.card_empty],
            by dsimp only; rw [hsame1]⟩
        · exact ⟨by dsimp only; rw [hemp, Finset.card_empty],
            by dsimp only; rw [hsame0],
            by dsimp only; rw [hsame1, hemp, Finset.card_empty]⟩
  have hr := hreach ts.length le_rfl
  rw [hhalt] at hr
  rw [MinskyMachine.halts_iff]
  exact ⟨(active ts.length false).card, (active ts.length true).card, hr⟩

/-- From any valid halting run `ts` of a valid Minsky machine `M`, extract the sequence of visited
states `qs : Fin (ts.length + 1) → ℕ` and transition indices
`tidx : Fin ts.length → Fin M.trans.length`. -/
theorem validRun_exists_seq (M : MinskyMachine) (hM : M.Valid) (ts : List MinskyTrans)
    (hvalid : M.ValidRun ts) :
    ∃ (qs : Fin (ts.length + 1) → ℕ) (tidx : Fin ts.length → Fin M.trans.length),
      qs ⟨0, by omega⟩ = M.initState ∧
      qs ⟨ts.length, by omega⟩ = M.haltState ∧
      (∀ i : Fin (ts.length + 1), qs i < M.numStates) ∧
      ∀ i : Fin ts.length,
        M.trans[(tidx i).val] = ts[i.val] ∧
        ts[i.val].src = qs ⟨i.val, by omega⟩ ∧
        ts[i.val].dst = qs ⟨i.val + 1, by omega⟩ := by
  rw [MinskyMachine.valid_iff] at hM
  rw [MinskyMachine.validRun_iff] at hvalid
  obtain ⟨v0, v1, hrf⟩ := hvalid
  have hgen : ∀ (L : List MinskyTrans) (c c' : MinskyConfig), M.RunFrom c L c' →
      c.1 < M.numStates →
      ∃ (qs : Fin (L.length + 1) → ℕ) (tidx : Fin L.length → Fin M.trans.length),
        qs ⟨0, by omega⟩ = c.1 ∧
        qs ⟨L.length, by omega⟩ = c'.1 ∧
        (∀ i : Fin (L.length + 1), qs i < M.numStates) ∧
        ∀ i : Fin L.length,
          M.trans[(tidx i).val] = L[i.val] ∧
          L[i.val].src = qs ⟨i.val, by omega⟩ ∧
          L[i.val].dst = qs ⟨i.val + 1, by omega⟩ := by
    intro L
    induction L with
    | nil =>
      intro c c' hrun hc
      rw [MinskyMachine.runFrom_nil] at hrun
      subst hrun
      exact ⟨fun _ => c.1, fun i => Fin.elim0 i, rfl, rfl, fun _ => hc, fun i => Fin.elim0 i⟩
    | cons t L ih =>
      intro c c' hrun hc
      rw [MinskyMachine.runFrom_cons] at hrun
      obtain ⟨c1, hstep, hr⟩ := hrun
      rw [minskyStep_iff] at hstep
      obtain ⟨htmem, hsrc, hdst, _⟩ := hstep
      obtain ⟨k, hk, htk⟩ := List.getElem_of_mem htmem
      have hc1 : c1.1 < M.numStates := by
        rw [hdst]; exact (hM.2.2.2 t htmem).2.1
      obtain ⟨qs', tidx', h0', hl', hlt', hstep'⟩ := ih c1 c' hr hc1
      have hlen_c : (t :: L).length = L.length + 1 := rfl
      let qs : Fin ((t :: L).length + 1) → ℕ := fun i =>
        if hi : i.val = 0 then c.1 else qs' ⟨i.val - 1, by have := i.isLt; omega⟩
      let tidx : Fin (t :: L).length → Fin M.trans.length := fun i =>
        if hi : i.val = 0 then ⟨k, hk⟩ else tidx' ⟨i.val - 1, by have := i.isLt; omega⟩
      refine ⟨qs, tidx, by simp [qs], ?_, ?_, ?_⟩
      · have hne : (t :: L).length ≠ 0 := by omega
        simp only [qs, hne, ↓reduceDIte]
        have heq : (⟨(t :: L).length - 1, by omega⟩ : Fin (L.length + 1)) =
            ⟨L.length, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, hl']
      · intro i
        by_cases hi : i.val = 0
        · simp only [qs, hi, ↓reduceDIte]; exact hc
        · simp only [qs, hi, ↓reduceDIte]; exact hlt' _
      · intro i
        have hi_lt := i.isLt
        by_cases hi : i.val = 0
        · simp only [tidx, qs, hi, ↓reduceDIte, List.getElem_cons_zero]
          refine ⟨htk, hsrc.symm, ?_⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          rw [h0', hdst]
        · have hi1 : i.val - 1 < L.length := by omega
          have h1ne : i.val + 1 ≠ 0 := by omega
          have hget : (t :: L)[i.val] = L[i.val - 1] := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
            simp [hm]
          obtain ⟨ht1, hs1, hd1⟩ := hstep' ⟨i.val - 1, hi1⟩
          have heq_a : (⟨i.val - 1, by omega⟩ : Fin (L.length + 1)) =
              ⟨(⟨i.val - 1, hi1⟩ : Fin L.length).val, by omega⟩ := rfl
          have heq_b : (⟨i.val + 1 - 1, by omega⟩ : Fin (L.length + 1)) =
              ⟨(⟨i.val - 1, hi1⟩ : Fin L.length).val + 1, by dsimp only; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp only [tidx, qs, hi, h1ne, ↓reduceDIte, hget]
          rw [heq_a, heq_b]
          exact ⟨ht1, hs1, hd1⟩
  exact hgen ts (M.initState, 0, 0) (M.haltState, v0, v1) hrf hM.1

end Papers.arxiv_2307_04499

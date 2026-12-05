module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.Closure
public import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Computable Finite Encodings of Freezing 1-Tag Systems with States

This module defines `FinFr1TASS`, a concrete `Primcodable` representation of finite freezing 1-tag
systems with states over canonical alphabets `Fin M.numAlpha`, tape symbols `Fin M.numTape`
(ordered by `<`), and state sets `Fin M.numStates`, together with:

* `FinFr1TASS.WellFormed` and `FinFr1TASS.toFr1TASS`: faithful embedding into `Fr1TASS`.
* `fr1tass_langAS_eq_of_iso`: language invariance under state/tape isomorphism.
* Primitive-recursive constructions `emptyFinFr1TASS`, `finToTotalNonErasing`,
  `finToStickyAccept`, and `finInter`, proved faithful via bisimulation to `NormalForms.lean` and
  `Closure.lean`.

## Main definitions

* `FinFr1TASS`: concrete finite table encoding of a freezing 1-tag system with states.
* `FinFr1TASS.WellFormed`, `FinFr1TASS.toFr1TASS`, `FinFr1TASS.lang`, `FinFr1TASS.SameLang`.
* `emptyFinFr1TASS`, `finToTotalNonErasing`, `finToStickyAccept`, `finInter`.

## Main results

* `emptyFinFr1TASS_lang`, `finToTotalNonErasing_lang`, `finInter_lang`: computable empty machine,
  total non-erasing normal form, and intersection preserve exact language semantics.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Universal bisimulation and input-reindexing lemmas for `Fr1TASS` -/

/-- Two `Fr1TASS` systems over the same input alphabet connected by tape and state bijections
preserving `embed`, `start`, `accept`, `acceptEmpty`, and `delta` accept the exact same language. -/
theorem fr1tass_langAS_eq_of_iso {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (eΓ : Γ₁ ≃ Γ₂) (eQ : Q₁ ≃ Q₂)
    (hembed : ∀ a, eΓ (A.embed a) = B.embed a)
    (hstart : eQ A.start = B.start)
    (haccept : ∀ q, q ∈ A.accept ↔ eQ q ∈ B.accept)
    (haccEmpty : A.acceptEmpty = B.acceptEmpty)
    (hdelta : ∀ q x,
      (A.delta q x).map (fun p => (eQ p.1, p.2.map eΓ)) = B.delta (eQ q) (eΓ x)) :
    A.langAS = B.langAS := by
  have hstep : ∀ (c : Fr1TASS.Config Q₁ Γ₁),
      (A.step? c).map (fun d => (⟨eQ d.state, d.tape.map eΓ⟩ : Fr1TASS.Config Q₂ Γ₂)) =
      B.step? ⟨eQ c.state, c.tape.map eΓ⟩ := by
    rintro ⟨q, u⟩
    cases u with
    | nil => simp [Fr1TASS.step?_nil]
    | cons x rest =>
      dsimp only
      rw [List.map_cons]
      have hd := hdelta q x
      cases hA : A.delta q x with
      | none =>
        rw [hA] at hd
        simp only [Option.map_none] at hd
        rw [Fr1TASS.step?_cons_none hA, Fr1TASS.step?_cons_none hd.symm]
        rfl
      | some val =>
        rcases val with ⟨q', opt⟩
        rw [hA] at hd
        cases opt with
        | none =>
          simp only [Option.map_some, Option.map_none] at hd
          rw [Fr1TASS.step?_cons_erase hA, Fr1TASS.step?_cons_erase hd.symm]
          rfl
        | some y =>
          simp only [Option.map_some] at hd
          rw [Fr1TASS.step?_cons_write hA, Fr1TASS.step?_cons_write hd.symm]
          simp [List.map_append]
  have hrun : ∀ n (c : Fr1TASS.Config Q₁ Γ₁),
      (A.run n c).map (fun d => (⟨eQ d.state, d.tape.map eΓ⟩ : Fr1TASS.Config Q₂ Γ₂)) =
      B.run n ⟨eQ c.state, c.tape.map eΓ⟩ := by
    intro n
    induction n with
    | zero => intro c; simp [Fr1TASS.run_zero]
    | succ n ih =>
      intro c
      rw [Fr1TASS.run_succ, Fr1TASS.run_succ, ← hstep c]
      cases h : A.step? c with
      | none => simp
      | some d =>
        simp only [Option.bind_some, Option.map_some]
        exact ih d
  ext w
  rw [Fr1TASS.mem_langAS, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff, Fr1TASS.acceptsAS_iff,
    haccEmpty]
  have hinit : (⟨eQ (A.initial w).state, (A.initial w).tape.map eΓ⟩ : Fr1TASS.Config Q₂ Γ₂) =
      B.initial w := by
    simp only [Fr1TASS.initial_eq, hstart, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact hembed a
  constructor
  · rintro (h | ⟨q, hq, u, hst⟩)
    · exact Or.inl h
    · right
      obtain ⟨n, hn⟩ := Fr1TASS.exists_run_of_steps hst
      have hb := hrun n (A.initial w)
      rw [hn, hinit] at hb
      exact ⟨eQ q, (haccept q).mp hq, u.map eΓ, Fr1TASS.steps_of_run hb.symm⟩
  · rintro (h | ⟨q₂, hq₂, u₂, hst⟩)
    · exact Or.inl h
    · right
      obtain ⟨n, hn⟩ := Fr1TASS.exists_run_of_steps hst
      have hb := hrun n (A.initial w)
      rw [hinit, hn] at hb
      cases hA : A.run n (A.initial w) with
      | none => simp [hA] at hb
      | some d =>
        simp only [hA, Option.map_some, Option.some.injEq] at hb
        have hq_eq : eQ d.state = q₂ := congrArg Fr1TASS.Config.state hb
        exact ⟨d.state, (haccept d.state).mpr (hq_eq ▸ hq₂), d.tape, Fr1TASS.steps_of_run hA⟩

/-- Pull back a `Fr1TASS` along an input-alphabet equivalence. -/
def Fr1TASS.comapAlpha {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) : Fr1TASS α Γ Q where
  ord := A.ord
  embed := e.toEmbedding.trans A.embed
  start := A.start
  accept := A.accept
  delta := A.delta
  freezing := A.freezing
  acceptEmpty := A.acceptEmpty

theorem Fr1TASS.comapAlpha_embed {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) (a : α) :
    (A.comapAlpha e).embed a = A.embed (e a) := by rfl

theorem Fr1TASS.comapAlpha_start {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) :
    (A.comapAlpha e).start = A.start := by rfl

theorem Fr1TASS.comapAlpha_accept {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) :
    (A.comapAlpha e).accept = A.accept := by rfl

theorem Fr1TASS.comapAlpha_acceptEmpty {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) :
    (A.comapAlpha e).acceptEmpty = A.acceptEmpty := by rfl

theorem Fr1TASS.comapAlpha_delta {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β) (q : Q) (x : Γ) :
    (A.comapAlpha e).delta q x = A.delta q x := by rfl

theorem Fr1TASS.mem_comapAlpha_langAS {α β Γ Q : Type*} (A : Fr1TASS β Γ Q) (e : α ≃ β)
    (w : List α) : w ∈ (A.comapAlpha e).langAS ↔ w.map e ∈ A.langAS := by
  simp only [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff, Fr1TASS.comapAlpha, Fr1TASS.initial_eq,
    List.map_eq_nil_iff, List.map_map]
  rfl

/-! ### Concrete `Primcodable` representation `FinFr1TASS` -/

/-- Concrete finite table representation of a freezing 1-tag system with states over input alphabet
`Fin numAlpha`, tape alphabet `Fin numTape` (ordered by `<`), and state set `Fin numStates`. -/
structure FinFr1TASS where
  /-- Size of the input alphabet `Σ = Fin numAlpha`. -/
  numAlpha : ℕ
  /-- Size of the tape alphabet `Γ = Fin numTape`. -/
  numTape : ℕ
  /-- Size of the state set `Q = Fin numStates`. -/
  numStates : ℕ
  /-- Injective embedding `Σ ↪ Γ` given as a list of length `numAlpha`. -/
  embed : List ℕ
  /-- Initial state index `< numStates`. -/
  start : ℕ
  /-- Accepting state indices. -/
  accept : List ℕ
  /-- Transition table `delta[q][x] : Option (ℕ × Option ℕ)` of dimensions `numStates × numTape`. -/
  delta : List (List (Option (ℕ × Option ℕ)))
  /-- Whether the empty word `[]` is accepted. -/
  acceptEmpty : Bool
  deriving DecidableEq

/-- Raw nested-tuple encoding type for `FinFr1TASS`. -/
abbrev FinFr1TASSRaw :=
  ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × List (List (Option (ℕ × Option ℕ))) × Bool

/-- Equivalence between `FinFr1TASS` and its raw tuple encoding. -/
def finFr1TASSEquiv : FinFr1TASS ≃ FinFr1TASSRaw where
  toFun M :=
    (M.numAlpha, M.numTape, M.numStates, M.embed, M.start, M.accept, M.delta, M.acceptEmpty)
  invFun t :=
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv M := by cases M; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _⟩; rfl

instance : Primcodable FinFr1TASS :=
  Primcodable.ofEquiv FinFr1TASSRaw finFr1TASSEquiv

private theorem primrec_finFr1TASSEquiv : Primrec finFr1TASSEquiv :=
  Primrec.of_equiv (e := finFr1TASSEquiv)

private theorem primrec_finFr1TASSEquiv_symm : Primrec finFr1TASSEquiv.symm :=
  Primrec.of_equiv_symm (e := finFr1TASSEquiv)

theorem primrec_finFr1TASS_mk {α : Type*} [Primcodable α]
    {fA fT fS fSt : α → ℕ} {fE fAcc : α → List ℕ}
    {fD : α → List (List (Option (ℕ × Option ℕ)))} {fEmp : α → Bool}
    (hA : Primrec fA) (hT : Primrec fT) (hS : Primrec fS) (hE : Primrec fE)
    (hSt : Primrec fSt) (hAcc : Primrec fAcc) (hD : Primrec fD) (hEmp : Primrec fEmp) :
    Primrec (fun a => (⟨fA a, fT a, fS a, fE a, fSt a, fAcc a, fD a, fEmp a⟩ : FinFr1TASS)) := by
  have hraw : Primrec (fun a =>
      (fA a, fT a, fS a, fE a, fSt a, fAcc a, fD a, fEmp a)) :=
    hA.pair (hT.pair (hS.pair (hE.pair (hSt.pair (hAcc.pair (hD.pair hEmp))))))
  exact primrec_finFr1TASSEquiv_symm.comp hraw

theorem primrec_numAlpha : Primrec FinFr1TASS.numAlpha :=
  Primrec.fst.comp primrec_finFr1TASSEquiv

theorem primrec_numTape : Primrec FinFr1TASS.numTape :=
  Primrec.fst.comp (Primrec.snd.comp primrec_finFr1TASSEquiv)

theorem primrec_numStates : Primrec FinFr1TASS.numStates :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_finFr1TASSEquiv))

theorem primrec_embed : Primrec FinFr1TASS.embed :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    primrec_finFr1TASSEquiv)))

theorem primrec_start : Primrec FinFr1TASS.start :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    primrec_finFr1TASSEquiv))))

theorem primrec_accept : Primrec FinFr1TASS.accept :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp primrec_finFr1TASSEquiv)))))

theorem primrec_delta : Primrec FinFr1TASS.delta :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp primrec_finFr1TASSEquiv))))))

theorem primrec_acceptEmpty : Primrec FinFr1TASS.acceptEmpty :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp primrec_finFr1TASSEquiv))))))

/-- Safe lookup in a `FinFr1TASS` transition table. -/
def FinFr1TASS.lookup (M : FinFr1TASS) (q x : ℕ) : Option (ℕ × Option ℕ) :=
  (M.delta[q]?.getD [])[x]?.join

theorem primrec_lookup {α : Type*} [Primcodable α] {fM : α → FinFr1TASS} {fq fx : α → ℕ}
    (hM : Primrec fM) (hq : Primrec fq) (hx : Primrec fx) :
    Primrec (fun a => (fM a).lookup (fq a) (fx a)) := by
  have hrow : Primrec (fun a => ((fM a).delta[fq a]?).getD []) :=
    (Primrec.option_casesOn (Primrec.list_getElem?.comp (primrec_delta.comp hM) hq)
      (Primrec.const []) Primrec₂.right).of_eq fun a => by
        cases (fM a).delta[fq a]? <;> rfl
  have hcell : Primrec (fun a => (((fM a).delta[fq a]?).getD [])[fx a]?) :=
    Primrec.list_getElem?.comp hrow hx
  exact (Primrec.option_casesOn hcell (Primrec.const none) Primrec₂.right).of_eq fun a => by
    simp only [FinFr1TASS.lookup]
    cases (((fM a).delta[fq a]?).getD [])[fx a]? <;> rfl

/-- Well-formedness of a `FinFr1TASS`: valid bounds, injective embedding, rectangular transition
table, in-bounds accepting/target states and symbols, and the freezing condition `y ≤ x`. -/
structure FinFr1TASS.WellFormed (M : FinFr1TASS) : Prop where
  numStates_pos : 1 ≤ M.numStates
  start_lt : M.start < M.numStates
  accept_lt : ∀ q ∈ M.accept, q < M.numStates
  embed_len : M.embed.length = M.numAlpha
  embed_nodup : M.embed.Nodup
  embed_lt : ∀ x ∈ M.embed, x < M.numTape
  delta_len : M.delta.length = M.numStates
  delta_row_len : ∀ row ∈ M.delta, row.length = M.numTape
  delta_valid : ∀ q < M.numStates, ∀ x < M.numTape, ∀ q' opt,
    M.lookup q x = some (q', opt) → q' < M.numStates ∧ ∀ y, opt = some y → y ≤ x

/-- Convert a well-formed `FinFr1TASS` into a canonical `Fr1TASS` over `Fin M.numAlpha`,
`Fin M.numTape`, and `Fin M.numStates`. -/
def FinFr1TASS.toFr1TASS (M : FinFr1TASS) (h : M.WellFormed) :
    Fr1TASS (Fin M.numAlpha) (Fin M.numTape) (Fin M.numStates) where
  ord := inferInstance
  embed :=
    ⟨fun a => ⟨M.embed[a.val]'(by rw [h.embed_len]; exact a.2),
        h.embed_lt _ (List.getElem_mem _)⟩,
      fun a b hab => by
        have hval : M.embed[a.val]'(by rw [h.embed_len]; exact a.2) =
            M.embed[b.val]'(by rw [h.embed_len]; exact b.2) := congrArg Fin.val hab
        have hfin : (⟨a.val, by rw [h.embed_len]; exact a.2⟩ : Fin M.embed.length) =
            ⟨b.val, by rw [h.embed_len]; exact b.2⟩ :=
          List.nodup_iff_injective_getElem.mp h.embed_nodup hval
        exact Fin.ext (congrArg (Fin.val : Fin M.embed.length → ℕ) hfin)⟩
  start := ⟨M.start, h.start_lt⟩
  accept := { q | q.val ∈ M.accept }
  delta q x :=
    match hd : M.lookup q.val x.val with
    | none => none
    | some (q', none) =>
      some (⟨q', (h.delta_valid q.val q.2 x.val x.2 q' none hd).1⟩, none)
    | some (q', some y) =>
      have hv := h.delta_valid q.val q.2 x.val x.2 q' (some y) hd
      some (⟨q', hv.1⟩, some ⟨y, lt_of_le_of_lt (hv.2 y rfl) x.2⟩)
  freezing := by
    intro q x q' y hd
    split at hd
    · cases hd
    · cases hd
    · rename_i q₀ y₀ hlk
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      have hy : y.val = y₀ := (congrArg Fin.val hd.2).symm
      have hle := (h.delta_valid q.val q.2 x.val x.2 q₀ (some y₀) hlk).2 y₀ rfl
      exact Fin.le_iff_val_le_val.mpr (by omega)
  acceptEmpty := M.acceptEmpty

theorem FinFr1TASS.toFr1TASS_start {M : FinFr1TASS} (h : M.WellFormed) :
    (M.toFr1TASS h).start = ⟨M.start, h.start_lt⟩ := by rfl

theorem FinFr1TASS.toFr1TASS_mem_accept {M : FinFr1TASS} (h : M.WellFormed) (q : Fin M.numStates) :
    q ∈ (M.toFr1TASS h).accept ↔ q.val ∈ M.accept := by rfl

theorem FinFr1TASS.toFr1TASS_acceptEmpty {M : FinFr1TASS} (h : M.WellFormed) :
    (M.toFr1TASS h).acceptEmpty = M.acceptEmpty := by rfl

theorem FinFr1TASS.toFr1TASS_embed_val {M : FinFr1TASS} (h : M.WellFormed) (a : Fin M.numAlpha) :
    ((M.toFr1TASS h).embed a).val = M.embed[a.val]'(by rw [h.embed_len]; exact a.2) := by rfl

theorem FinFr1TASS.toFr1TASS_delta_none {M : FinFr1TASS} (h : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} (hlk : M.lookup q.val x.val = none) :
    (M.toFr1TASS h).delta q x = none := by
  unfold FinFr1TASS.toFr1TASS
  dsimp only
  split
  · rfl
  · rename_i h'; rw [hlk] at h'; cases h'
  · rename_i h'; rw [hlk] at h'; cases h'

theorem FinFr1TASS.toFr1TASS_delta_erase {M : FinFr1TASS} (h : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} {q' : ℕ}
    (hlk : M.lookup q.val x.val = some (q', none)) :
    (M.toFr1TASS h).delta q x =
      some (⟨q', (h.delta_valid q.val q.2 x.val x.2 q' none hlk).1⟩, none) := by
  unfold FinFr1TASS.toFr1TASS
  dsimp only
  split
  · rename_i h'; rw [hlk] at h'; cases h'
  · rename_i q₀ h'; rw [hlk] at h'; cases h'; rfl
  · rename_i h'; rw [hlk] at h'; cases h'

theorem FinFr1TASS.toFr1TASS_delta_write {M : FinFr1TASS} (h : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} {q' y : ℕ}
    (hlk : M.lookup q.val x.val = some (q', some y)) :
    have hv := h.delta_valid q.val q.2 x.val x.2 q' (some y) hlk
    (M.toFr1TASS h).delta q x = some (⟨q', hv.1⟩, some ⟨y, lt_of_le_of_lt (hv.2 y rfl) x.2⟩) := by
  unfold FinFr1TASS.toFr1TASS
  dsimp only
  split
  · rename_i h'; rw [hlk] at h'; cases h'
  · rename_i h'; rw [hlk] at h'; cases h'
  · rename_i q₀ y₀ h'; rw [hlk] at h'; cases h'; rfl

/-- Total language semantics of a `FinFr1TASS` (`(M.toFr1TASS h).langAS` when well-formed,
`0` otherwise). -/
noncomputable def FinFr1TASS.lang (M : FinFr1TASS) : Language (Fin M.numAlpha) := by
  classical
  exact if h : M.WellFormed then (M.toFr1TASS h).langAS else 0

theorem FinFr1TASS.lang_eq_of_wf {M : FinFr1TASS} (h : M.WellFormed) :
    M.lang = (M.toFr1TASS h).langAS := by
  simp [FinFr1TASS.lang, h]

theorem FinFr1TASS.nil_mem_lang_iff {M : FinFr1TASS} (h : M.WellFormed) :
    ([] : List (Fin M.numAlpha)) ∈ M.lang ↔ M.acceptEmpty = true ∨ M.start ∈ M.accept := by
  rw [FinFr1TASS.lang_eq_of_wf h, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_nil_iff]
  rfl

/-- Language equivalence relation between two `FinFr1TASS` machines (same input alphabet size and
identical accepted words). -/
def FinFr1TASS.SameLang (M₁ M₂ : FinFr1TASS) : Prop :=
  ∃ h : M₁.numAlpha = M₂.numAlpha,
    ∀ w : List (Fin M₁.numAlpha), w ∈ M₁.lang ↔ w.map (Fin.cast h) ∈ M₂.lang

theorem FinFr1TASS.sameLang_iff {M₁ M₂ : FinFr1TASS} :
    M₁.SameLang M₂ ↔ ∃ h : M₁.numAlpha = M₂.numAlpha,
      ∀ w : List (Fin M₁.numAlpha), w ∈ M₁.lang ↔ w.map (Fin.cast h) ∈ M₂.lang := by rfl

theorem FinFr1TASS.SameLang.symm {M₁ M₂ : FinFr1TASS} (h : M₁.SameLang M₂) : M₂.SameLang M₁ := by
  rcases h with ⟨hA, hw⟩
  refine ⟨hA.symm, fun w => ?_⟩
  have h1 := hw (w.map (Fin.cast hA.symm))
  have h2 : (w.map (Fin.cast hA.symm)).map (Fin.cast hA) = w := by
    rw [List.map_map]
    have hc : Fin.cast hA ∘ Fin.cast hA.symm = id := by funext i; exact Fin.ext rfl
    rw [hc, List.map_id]
  rw [h2] at h1
  exact h1.symm

theorem FinFr1TASS.SameLang.trans {M₁ M₂ M₃ : FinFr1TASS}
    (h₁ : M₁.SameLang M₂) (h₂ : M₂.SameLang M₃) : M₁.SameLang M₃ := by
  rcases h₁ with ⟨hA₁, hw₁⟩
  rcases h₂ with ⟨hA₂, hw₂⟩
  refine ⟨hA₁.trans hA₂, fun w => ?_⟩
  rw [hw₁ w, hw₂ (w.map (Fin.cast hA₁)), List.map_map]
  have hc : Fin.cast hA₂ ∘ Fin.cast hA₁ = Fin.cast (hA₁.trans hA₂) := by
    funext i; exact Fin.ext rfl
  rw [hc]

/-! ### Computable empty `FinFr1TASS` -/

/-- Canonical empty-language `FinFr1TASS` over alphabet `Fin n`. -/
def emptyFinFr1TASS (n : ℕ) : FinFr1TASS where
  numAlpha := n
  numTape := n
  numStates := 1
  embed := List.range n
  start := 0
  accept := []
  delta := [List.replicate n none]
  acceptEmpty := false

theorem emptyFinFr1TASS_numAlpha (n : ℕ) : (emptyFinFr1TASS n).numAlpha = n := by rfl

theorem primrec_emptyFinFr1TASS : Primrec emptyFinFr1TASS := by
  have hrep : Primrec (fun n : ℕ =>
      [(List.range n).map (fun _ => (none : Option (ℕ × Option ℕ)))]) :=
    Primrec.list_cons.comp
      (Primrec.list_map Primrec.list_range (Primrec.const none)) (Primrec.const [])
  have heq : (fun n : ℕ => [List.replicate n (none : Option (ℕ × Option ℕ))]) =
      (fun n : ℕ => [(List.range n).map (fun _ => none)]) := by
    funext n; simp
  refine primrec_finFr1TASS_mk Primrec.id Primrec.id (Primrec.const 1)
    Primrec.list_range (Primrec.const 0) (Primrec.const []) (heq ▸ hrep) (Primrec.const false)

theorem emptyFinFr1TASS_wf (n : ℕ) : (emptyFinFr1TASS n).WellFormed where
  numStates_pos := le_rfl
  start_lt := Nat.zero_lt_one
  accept_lt _ hq := nomatch hq
  embed_len := List.length_range
  embed_nodup := List.nodup_range
  embed_lt x hx := List.mem_range.mp hx
  delta_len := rfl
  delta_row_len row hrow := by
    simp only [emptyFinFr1TASS, List.mem_singleton] at hrow
    subst hrow; exact List.length_replicate
  delta_valid q hq x hx q' opt hlk := by
    have hq0 : q = 0 := by simp [emptyFinFr1TASS] at hq; omega
    have hx' : x < n := hx
    subst hq0
    simp [FinFr1TASS.lookup, emptyFinFr1TASS, hx'] at hlk

theorem emptyFinFr1TASS_lang (n : ℕ) : (emptyFinFr1TASS n).lang = 0 := by
  rw [FinFr1TASS.lang_eq_of_wf (emptyFinFr1TASS_wf n)]
  ext w
  change w ∈ ((emptyFinFr1TASS n).toFr1TASS (emptyFinFr1TASS_wf n)).langAS ↔ False
  rw [Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  simp only [iff_false, not_or]
  refine ⟨by simp [FinFr1TASS.toFr1TASS, emptyFinFr1TASS], ?_⟩
  rintro ⟨q, hq, _, _⟩
  exact nomatch hq

/-! ### `Primrec` helpers and table builders -/

theorem primrec_mem_list {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → List ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun a => f a ∈ g a) := by
  have hany : Primrec (fun a => (g a).any (fun x => decide (x = f a))) :=
    Primrec.list_any hg (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst)).decide
  refine Primrec.primrecPred (hany.of_eq fun a => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨f a, h, rfl⟩

/-- Build a rectangular `rows × cols` transition table. -/
def mkTable (rows cols : ℕ) (f : ℕ → ℕ → Option (ℕ × Option ℕ)) :
    List (List (Option (ℕ × Option ℕ))) :=
  (List.range rows).map (fun q => (List.range cols).map (fun x => f q x))

theorem mkTable_len (rows cols : ℕ) (f : ℕ → ℕ → Option (ℕ × Option ℕ)) :
    (mkTable rows cols f).length = rows := by
  simp [mkTable]

theorem mkTable_row_len (rows cols : ℕ) (f : ℕ → ℕ → Option (ℕ × Option ℕ))
    {row} (hrow : row ∈ mkTable rows cols f) : row.length = cols := by
  simp only [mkTable, List.mem_map] at hrow
  rcases hrow with ⟨q, _, rfl⟩
  simp

theorem mkTable_lookup (rows cols : ℕ) (f : ℕ → ℕ → Option (ℕ × Option ℕ))
    {q x : ℕ} (hq : q < rows) (hx : x < cols) :
    ((mkTable rows cols f)[q]?.getD [])[x]?.join = f q x := by
  simp [mkTable, hq, hx]

theorem FinFr1TASS.lookup_mkTable {M : FinFr1TASS} {rows cols : ℕ}
    {f : ℕ → ℕ → Option (ℕ × Option ℕ)} (hd : M.delta = mkTable rows cols f)
    {q x : ℕ} (hq : q < rows) (hx : x < cols) :
    M.lookup q x = f q x := by
  simp only [FinFr1TASS.lookup, hd]
  exact mkTable_lookup rows cols f hq hx

theorem primrec_mkTable {α : Type*} [Primcodable α]
    {fR fC : α → ℕ} {f : α × ℕ × ℕ → Option (ℕ × Option ℕ)}
    (hR : Primrec fR) (hC : Primrec fC) (hf : Primrec f) :
    Primrec (fun a => mkTable (fR a) (fC a) (fun q x => f (a, q, x))) := by
  refine Primrec.list_map (Primrec.list_range.comp hR) ?_
  refine Primrec.list_map (Primrec.list_range.comp (hC.comp Primrec.fst)) ?_
  exact hf.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ### Computable `finToTotalNonErasing` and `finToStickyAccept` -/

/-- Computable total non-erasing normal form of a `FinFr1TASS`, mirroring
`Fr1TASS.toTotalNonErasing` (`NormalForms.lean`). Tape symbol `0` is `⊥` (blank) and `x + 1` is
`some x`; state `M.numStates` is `none` (sink) and `q < M.numStates` is `some q`. -/
def finToTotalNonErasing (M : FinFr1TASS) : FinFr1TASS where
  numAlpha := M.numAlpha
  numTape := M.numTape + 1
  numStates := M.numStates + 1
  embed := M.embed.map (· + 1)
  start := M.start
  accept := M.accept
  delta := mkTable (M.numStates + 1) (M.numTape + 1) fun q x =>
    if q < M.numStates then
      if x = 0 then some (q, some 0)
      else
        match M.lookup q (x - 1) with
        | some (q', some y) => some (q', some (y + 1))
        | some (q', none) => some (q', some 0)
        | none => some (M.numStates, some x)
    else some (M.numStates, some x)
  acceptEmpty := M.acceptEmpty

theorem finToTotalNonErasing_numAlpha (M : FinFr1TASS) :
    (finToTotalNonErasing M).numAlpha = M.numAlpha := by rfl

private def shiftCell (sink x : ℕ) (c : Option (ℕ × Option ℕ)) : Option (ℕ × Option ℕ) :=
  match c with
  | some (q', some y) => some (q', some (y + 1))
  | some (q', none) => some (q', some 0)
  | none => some (sink, some x)

private theorem primrec_shiftCell :
    Primrec (fun u : (ℕ × ℕ) × Option (ℕ × Option ℕ) => shiftCell u.1.1 u.1.2 u.2) := by
  have hnone : Primrec (fun u : (ℕ × ℕ) × Option (ℕ × Option ℕ) =>
      some (u.1.1, some u.1.2)) :=
    Primrec.option_some.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)))
  have hsome1 : Primrec (fun p : ℕ × Option ℕ =>
      match p.2 with
      | none => some (p.1, some 0)
      | some y => some (p.1, some (y + 1))) :=
    (Primrec.option_casesOn Primrec.snd
      (Primrec.option_some.comp (Primrec.fst.pair (Primrec.const (some 0))))
      (Primrec.to₂ <| Primrec.option_some.comp
        ((Primrec.fst.comp Primrec.fst).pair
          (Primrec.option_some.comp
            (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))).of_eq fun p => by
      cases p.2 <;> rfl
  exact (Primrec.option_casesOn Primrec.snd hnone
    (Primrec.to₂ (hsome1.comp Primrec.snd))).of_eq fun u => by
    cases u.2 with
    | none => rfl
    | some p => rcases p with ⟨q', oy⟩; cases oy <;> rfl

theorem primrec_finToTotalNonErasing : Primrec finToTotalNonErasing := by
  refine primrec_finFr1TASS_mk primrec_numAlpha
    (Primrec.nat_add.comp primrec_numTape (Primrec.const 1))
    (Primrec.nat_add.comp primrec_numStates (Primrec.const 1))
    (Primrec.list_map primrec_embed (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    primrec_start primrec_accept ?_ primrec_acceptEmpty
  have hlt : PrimrecPred (fun t : FinFr1TASS × ℕ × ℕ => t.2.1 < t.1.numStates) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (primrec_numStates.comp Primrec.fst)
  have hx0 : PrimrecPred (fun t : FinFr1TASS × ℕ × ℕ => t.2.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
  have hlk : Primrec (fun t : FinFr1TASS × ℕ × ℕ => t.1.lookup t.2.1 (t.2.2 - 1)) :=
    primrec_lookup Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.pred.comp (Primrec.snd.comp Primrec.snd))
  have hsink : Primrec (fun t : FinFr1TASS × ℕ × ℕ => some (t.1.numStates, some t.2.2)) :=
    Primrec.option_some.comp
      ((primrec_numStates.comp Primrec.fst).pair
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))
  have hbranch : Primrec (fun t : FinFr1TASS × ℕ × ℕ =>
      shiftCell t.1.numStates t.2.2 (t.1.lookup t.2.1 (t.2.2 - 1))) :=
    primrec_shiftCell.comp
      (((primrec_numStates.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)).pair hlk)
  have hinner := Primrec.ite hx0
    (Primrec.option_some.comp ((Primrec.fst.comp Primrec.snd).pair (Primrec.const (some 0))))
    hbranch
  have hbody := Primrec.ite hlt hinner hsink
  exact (primrec_mkTable
    (Primrec.nat_add.comp primrec_numStates (Primrec.const 1))
    (Primrec.nat_add.comp primrec_numTape (Primrec.const 1)) hbody).of_eq fun _ => rfl

theorem finToTotalNonErasing_wf {M : FinFr1TASS} (h : M.WellFormed) :
    (finToTotalNonErasing M).WellFormed where
  numStates_pos := by simp [finToTotalNonErasing]
  start_lt := by simp [finToTotalNonErasing]; have := h.start_lt; omega
  accept_lt q hq := by simp only [finToTotalNonErasing] at hq ⊢; have := h.accept_lt q hq; omega
  embed_len := by simp [finToTotalNonErasing, h.embed_len]
  embed_nodup := by
    simp only [finToTotalNonErasing]
    exact h.embed_nodup.map (fun _ _ heq => by omega)
  embed_lt x hx := by
    simp only [finToTotalNonErasing, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have := h.embed_lt y hy; simp [finToTotalNonErasing]; omega
  delta_len := mkTable_len ..
  delta_row_len _ hrow := mkTable_row_len _ _ _ hrow
  delta_valid q hq x hx q' opt hlk := by
    have hq' : q < M.numStates + 1 := hq
    have hx' : x < M.numTape + 1 := hx
    change ((mkTable (M.numStates + 1) (M.numTape + 1) _)[q]?.getD [])[x]?.join =
      some (q', opt) at hlk
    rw [mkTable_lookup (M.numStates + 1) (M.numTape + 1) _ hq' hx'] at hlk
    change q' < M.numStates + 1 ∧ ∀ y, opt = some y → y ≤ x
    by_cases hqM : q < M.numStates
    · simp only [hqM, ↓reduceIte] at hlk
      by_cases hx0 : x = 0
      · simp only [hx0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
        rcases hlk with ⟨rfl, rfl⟩
        exact ⟨by omega, fun y hy => by cases hy; omega⟩
      · simp only [hx0, ↓reduceIte] at hlk
        cases hlu : M.lookup q (x - 1) with
        | none =>
          rw [hlu] at hlk
          simp only [Option.some.injEq, Prod.mk.injEq] at hlk
          rcases hlk with ⟨rfl, rfl⟩
          exact ⟨by omega, fun y hy => by cases hy; exact le_rfl⟩
        | some val =>
          rcases val with ⟨q₀, oy⟩
          rw [hlu] at hlk
          have hv := h.delta_valid q hqM (x - 1) (by omega) q₀ oy hlu
          cases oy with
          | none =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hlk
            rcases hlk with ⟨rfl, rfl⟩
            exact ⟨by omega, fun y hy => by cases hy; omega⟩
          | some y₀ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hlk
            rcases hlk with ⟨rfl, rfl⟩
            have hy := hv.2 y₀ rfl
            exact ⟨by omega, fun y hy' => by cases hy'; omega⟩
    · simp only [hqM, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
      rcases hlk with ⟨rfl, rfl⟩
      exact ⟨by omega, fun y hy => by cases hy; exact le_rfl⟩

/-- Helper equivalence `WithBot (Fin n) ≃ Fin (n + 1)` sending `⊥ ↦ 0` and `some x ↦ x + 1`. -/
private def withBotFinEquiv (n : ℕ) : WithBot (Fin n) ≃ Fin (n + 1) where
  toFun
    | ⊥ => ⟨0, Nat.zero_lt_succ n⟩
    | (x : Fin n) => ⟨x.val + 1, Nat.succ_lt_succ x.2⟩
  invFun i := if h : i.val = 0 then ⊥ else WithBot.some ⟨i.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | bot => rfl
    | coe a => simp
  right_inv i := by
    by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; have := i.2; omega

/-- Helper equivalence `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ n` and `some q ↦ q`. -/
private def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => ⟨n, Nat.lt_succ_self n⟩
    | some q => ⟨q.val, Nat.lt_succ_of_lt q.2⟩
  invFun i := if h : i.val < n then some ⟨i.val, h⟩ else none
  left_inv q := by cases q <;> simp
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; have := i.2; omega

private theorem finToTotalNonErasing_iso {M : FinFr1TASS} (h : M.WellFormed) :
    let A := M.toFr1TASS h
    let B := (finToTotalNonErasing M).toFr1TASS (finToTotalNonErasing_wf h)
    (∀ a, withBotFinEquiv M.numTape (A.toTotalNonErasing.embed a) = B.embed a) ∧
    optionFinEquiv M.numStates A.toTotalNonErasing.start = B.start ∧
    (∀ q, q ∈ A.toTotalNonErasing.accept ↔ optionFinEquiv M.numStates q ∈ B.accept) ∧
    A.toTotalNonErasing.acceptEmpty = B.acceptEmpty ∧
    (∀ q x,
      (A.toTotalNonErasing.delta q x).map
        (fun p => (optionFinEquiv M.numStates p.1, p.2.map (withBotFinEquiv M.numTape))) =
      B.delta (optionFinEquiv M.numStates q) (withBotFinEquiv M.numTape x)) := by
  intro A B
  refine ⟨fun a => ?_, ?_, fun q => ?_, ?_, fun q x => ?_⟩
  · apply Fin.ext
    rw [Fr1TASS.toTotalNonErasing_embed]
    simp only [A, B, FinFr1TASS.toFr1TASS, finToTotalNonErasing, withBotFinEquiv, Equiv.coe_fn_mk,
      List.getElem_map]
    rfl
  · apply Fin.ext
    rw [Fr1TASS.toTotalNonErasing_start]
    simp [A, B, FinFr1TASS.toFr1TASS, finToTotalNonErasing, optionFinEquiv]
  · rw [Fr1TASS.toTotalNonErasing_mem_accept]
    cases q with
    | none =>
      simp only [B, FinFr1TASS.toFr1TASS, finToTotalNonErasing, optionFinEquiv, Equiv.coe_fn_mk,
        reduceCtorEq, and_false, exists_false, false_iff]
      intro hmem
      have := h.accept_lt M.numStates hmem
      omega
    | some q₀ =>
      simp only [A, B, FinFr1TASS.toFr1TASS, finToTotalNonErasing, optionFinEquiv, Equiv.coe_fn_mk,
        Option.some.injEq]
      exact ⟨fun ⟨q, hq, hqq⟩ => hqq ▸ hq, fun hq => ⟨q₀, hq, rfl⟩⟩
  · rw [Fr1TASS.toTotalNonErasing_acceptEmpty]
    rfl
  · cases q with
    | none =>
      rw [Fr1TASS.toTotalNonErasing_delta_none]
      have hlk : (finToTotalNonErasing M).lookup (optionFinEquiv M.numStates none).val
          (withBotFinEquiv M.numTape x).val =
          some (M.numStates, some (withBotFinEquiv M.numTape x).val) := by
        simp only [FinFr1TASS.lookup, finToTotalNonErasing, optionFinEquiv, Equiv.coe_fn_mk]
        rw [mkTable_lookup (M.numStates + 1) (M.numTape + 1) _
          (Nat.lt_succ_self M.numStates) (withBotFinEquiv M.numTape x).2]
        simp
      rw [FinFr1TASS.toFr1TASS_delta_write (finToTotalNonErasing_wf h) hlk]
      rfl
    | some q₀ =>
      cases x with
      | bot =>
        rw [Fr1TASS.toTotalNonErasing_delta_some_bot]
        have hlk : (finToTotalNonErasing M).lookup (optionFinEquiv M.numStates (some q₀)).val
            (withBotFinEquiv M.numTape ⊥).val = some (q₀.val, some 0) := by
          simp only [FinFr1TASS.lookup, finToTotalNonErasing, optionFinEquiv, withBotFinEquiv,
            Equiv.coe_fn_mk]
          rw [mkTable_lookup (M.numStates + 1) (M.numTape + 1) _
            (Nat.lt_succ_of_lt q₀.2) (Nat.zero_lt_succ M.numTape)]
          simp [q₀.2]
        rw [FinFr1TASS.toFr1TASS_delta_write (finToTotalNonErasing_wf h) hlk]
        rfl
      | coe x₀ =>
        rw [Fr1TASS.toTotalNonErasing_delta_some_coe]
        have hlk_base : (finToTotalNonErasing M).lookup
            (optionFinEquiv M.numStates (some q₀)).val
            (withBotFinEquiv M.numTape (x₀ : WithBot (Fin M.numTape))).val =
            match M.lookup q₀.val x₀.val with
            | some (q', some y) => some (q', some (y + 1))
            | some (q', none) => some (q', some 0)
            | none => some (M.numStates, some (x₀.val + 1)) := by
          simp only [FinFr1TASS.lookup, finToTotalNonErasing, optionFinEquiv, withBotFinEquiv,
            Equiv.coe_fn_mk]
          rw [mkTable_lookup (M.numStates + 1) (M.numTape + 1) _
            (Nat.lt_succ_of_lt q₀.2) (Nat.succ_lt_succ x₀.2)]
          simp [q₀.2]
        cases hlu : M.lookup q₀.val x₀.val with
        | none =>
          rw [FinFr1TASS.toFr1TASS_delta_none h hlu]
          rw [hlu] at hlk_base
          rw [FinFr1TASS.toFr1TASS_delta_write (finToTotalNonErasing_wf h) hlk_base]
          rfl
        | some val =>
          rcases val with ⟨q', oy⟩
          cases oy with
          | none =>
            rw [FinFr1TASS.toFr1TASS_delta_erase h hlu]
            rw [hlu] at hlk_base
            rw [FinFr1TASS.toFr1TASS_delta_write (finToTotalNonErasing_wf h) hlk_base]
            rfl
          | some y =>
            rw [FinFr1TASS.toFr1TASS_delta_write h hlu]
            rw [hlu] at hlk_base
            rw [FinFr1TASS.toFr1TASS_delta_write (finToTotalNonErasing_wf h) hlk_base]
            rfl

theorem finToTotalNonErasing_lang {M : FinFr1TASS} (h : M.WellFormed)
    (w : List (Fin (finToTotalNonErasing M).numAlpha)) :
    w ∈ (finToTotalNonErasing M).lang ↔
      w.map (Fin.cast (finToTotalNonErasing_numAlpha M)) ∈ M.lang := by
  have hwf := finToTotalNonErasing_wf h
  rw [FinFr1TASS.lang_eq_of_wf hwf, FinFr1TASS.lang_eq_of_wf h]
  obtain ⟨he, hs, ha, hae, hd⟩ := finToTotalNonErasing_iso h
  have heq : (M.toFr1TASS h).toTotalNonErasing.langAS =
      ((finToTotalNonErasing M).toFr1TASS hwf).langAS :=
    fr1tass_langAS_eq_of_iso _ _ (withBotFinEquiv M.numTape) (optionFinEquiv M.numStates)
      he hs ha hae hd
  rw [Fr1TASS.toTotalNonErasing_langAS] at heq
  let w' : List (Fin M.numAlpha) := w.map (Fin.cast (finToTotalNonErasing_numAlpha M))
  have hw : w' = w := by
    dsimp only [w']; change w.map id = w; exact List.map_id w
  change w ∈ ((finToTotalNonErasing M).toFr1TASS hwf).langAS ↔ w' ∈ (M.toFr1TASS h).langAS
  rw [hw, ← heq]
  exact Iff.rfl

theorem finToTotalNonErasing_total {M : FinFr1TASS} (h : M.WellFormed)
    (q : Fin (finToTotalNonErasing M).numStates) (x : Fin (finToTotalNonErasing M).numTape) :
    ∃ q' y, ((finToTotalNonErasing M).toFr1TASS (finToTotalNonErasing_wf h)).delta q x =
      some (q', some y) := by
  obtain ⟨_, _, _, _, hd⟩ := finToTotalNonErasing_iso h
  let q₀ := (optionFinEquiv M.numStates).symm q
  let x₀ := (withBotFinEquiv M.numTape).symm x
  obtain ⟨q₁, y₁, hA⟩ := (M.toFr1TASS h).toTotalNonErasing_total q₀ x₀
  have hhd := hd q₀ x₀
  have hqq : optionFinEquiv M.numStates q₀ = q := Equiv.apply_symm_apply _ q
  have hxx : withBotFinEquiv M.numTape x₀ = x := Equiv.apply_symm_apply _ x
  rw [hqq, hxx, hA] at hhd
  exact ⟨optionFinEquiv M.numStates q₁, withBotFinEquiv M.numTape y₁, hhd.symm⟩

/-- Computable sticky-accepting transformation of a `FinFr1TASS`, mirroring
`Fr1TASS.toStickyAccept` (`NormalForms.lean`). -/
def finToStickyAccept (M : FinFr1TASS) : FinFr1TASS where
  numAlpha := M.numAlpha
  numTape := M.numTape
  numStates := M.numStates
  embed := M.embed
  start := M.start
  accept := M.accept
  delta := mkTable M.numStates M.numTape fun q x =>
    if q ∈ M.accept then some (q, some x) else M.lookup q x
  acceptEmpty := M.acceptEmpty

theorem primrec_finToStickyAccept : Primrec finToStickyAccept := by
  refine primrec_finFr1TASS_mk primrec_numAlpha primrec_numTape primrec_numStates
    primrec_embed primrec_start primrec_accept ?_ primrec_acceptEmpty
  have hmem : PrimrecPred (fun t : FinFr1TASS × ℕ × ℕ => t.2.1 ∈ t.1.accept) :=
    primrec_mem_list (Primrec.fst.comp Primrec.snd) (primrec_accept.comp Primrec.fst)
  have hbody := Primrec.ite hmem
    (Primrec.option_some.comp
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))))
    (primrec_lookup Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (primrec_mkTable primrec_numStates primrec_numTape hbody).of_eq fun _ => rfl

theorem finToStickyAccept_wf {M : FinFr1TASS} (h : M.WellFormed) :
    (finToStickyAccept M).WellFormed where
  numStates_pos := h.numStates_pos
  start_lt := h.start_lt
  accept_lt := h.accept_lt
  embed_len := h.embed_len
  embed_nodup := h.embed_nodup
  embed_lt := h.embed_lt
  delta_len := mkTable_len ..
  delta_row_len _ hrow := mkTable_row_len _ _ _ hrow
  delta_valid q hq x hx q' opt hlk := by
    have hq' : q < M.numStates := hq
    have hx' : x < M.numTape := hx
    simp only [FinFr1TASS.lookup, finToStickyAccept] at hlk ⊢
    rw [mkTable_lookup M.numStates M.numTape _ hq' hx'] at hlk
    by_cases hmem : q ∈ M.accept
    · simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
      rcases hlk with ⟨rfl, rfl⟩
      exact ⟨hq', fun y hy => by cases hy; exact le_rfl⟩
    · simp only [hmem, ↓reduceIte] at hlk
      exact h.delta_valid q hq' x hx' q' opt hlk

private theorem finToTotalSticky_iso {M : FinFr1TASS} (h : M.WellFormed) :
    let A := (M.toFr1TASS h).toTotalNonErasing.toStickyAccept
    let T := finToStickyAccept (finToTotalNonErasing M)
    let B := T.toFr1TASS (finToStickyAccept_wf (finToTotalNonErasing_wf h))
    (∀ a, withBotFinEquiv M.numTape (A.embed a) = B.embed a) ∧
    optionFinEquiv M.numStates A.start = B.start ∧
    (∀ q, q ∈ A.accept ↔ optionFinEquiv M.numStates q ∈ B.accept) ∧
    A.acceptEmpty = B.acceptEmpty ∧
    (∀ q x,
      (A.delta q x).map
        (fun p => (optionFinEquiv M.numStates p.1, p.2.map (withBotFinEquiv M.numTape))) =
      B.delta (optionFinEquiv M.numStates q) (withBotFinEquiv M.numTape x)) := by
  intro A T B
  obtain ⟨he, hs, ha, hae, hd⟩ := finToTotalNonErasing_iso h
  refine ⟨fun a => ?_, ?_, fun q => ?_, ?_, fun q x => ?_⟩
  · rw [Fr1TASS.toStickyAccept_embed]; exact he a
  · rw [Fr1TASS.toStickyAccept_start]; exact hs
  · rw [Fr1TASS.toStickyAccept_accept]; exact ha q
  · rw [Fr1TASS.toStickyAccept_acceptEmpty]; exact hae
  · by_cases hq : q ∈ (M.toFr1TASS h).toTotalNonErasing.accept
    · rw [Fr1TASS.toStickyAccept_delta_of_mem hq]
      have hq' : (optionFinEquiv M.numStates q).val ∈ (finToTotalNonErasing M).accept :=
        (ha q).mp hq
      have hlk : T.lookup (optionFinEquiv M.numStates q).val (withBotFinEquiv M.numTape x).val =
          some ((optionFinEquiv M.numStates q).val, some (withBotFinEquiv M.numTape x).val) := by
        simp only [FinFr1TASS.lookup, T, finToStickyAccept]
        rw [mkTable_lookup (finToTotalNonErasing M).numStates (finToTotalNonErasing M).numTape _
          (optionFinEquiv M.numStates q).2 (withBotFinEquiv M.numTape x).2]
        simp [hq']
      rw [FinFr1TASS.toFr1TASS_delta_write (finToStickyAccept_wf (finToTotalNonErasing_wf h)) hlk]
      rfl
    · rw [Fr1TASS.toStickyAccept_delta_of_not_mem hq]
      have hq' : (optionFinEquiv M.numStates q).val ∉ (finToTotalNonErasing M).accept := by
        intro hm; exact hq ((ha q).mpr hm)
      have hlk_eq : T.lookup (optionFinEquiv M.numStates q).val (withBotFinEquiv M.numTape x).val =
          (finToTotalNonErasing M).lookup (optionFinEquiv M.numStates q).val
            (withBotFinEquiv M.numTape x).val := by
        simp only [FinFr1TASS.lookup, T, finToStickyAccept]
        rw [mkTable_lookup (finToTotalNonErasing M).numStates (finToTotalNonErasing M).numTape _
          (optionFinEquiv M.numStates q).2 (withBotFinEquiv M.numTape x).2]
        simp [hq']
      rw [hd q x]
      cases hlu : (finToTotalNonErasing M).lookup
          (optionFinEquiv M.numStates q).val (withBotFinEquiv M.numTape x).val with
      | none =>
        rw [FinFr1TASS.toFr1TASS_delta_none _ hlu,
          FinFr1TASS.toFr1TASS_delta_none _ (hlk_eq.trans hlu)]
        rfl
      | some val =>
        rcases val with ⟨q', oy⟩
        cases oy with
        | none =>
          rw [FinFr1TASS.toFr1TASS_delta_erase _ hlu,
            FinFr1TASS.toFr1TASS_delta_erase _ (hlk_eq.trans hlu)]
          rfl
        | some y =>
          rw [FinFr1TASS.toFr1TASS_delta_write _ hlu,
            FinFr1TASS.toFr1TASS_delta_write _ (hlk_eq.trans hlu)]
          rfl

/-! ### Computable intersection `finInter` -/

/-- Helper equivalence `Fin A × Fin B ≃ Fin (A * B)` via `(i, j) ↦ i * B + j`. -/
private def prodFinEquiv (A B : ℕ) : Fin A × Fin B ≃ Fin (A * B) where
  toFun p := ⟨p.1.val * B + p.2.val, by
    calc p.1.val * B + p.2.val < p.1.val * B + B := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.val + 1) * B := by ring
      _ ≤ A * B := Nat.mul_le_mul_right B p.1.2⟩
  invFun k :=
    have hB : 0 < B := Nat.pos_of_ne_zero fun h =>
      Nat.not_lt_zero k.val (lt_of_lt_of_eq k.2 (by rw [h, Nat.mul_zero]))
    (⟨k.val / B, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (Nat.mul_comm A B))⟩,
     ⟨k.val % B, Nat.mod_lt k.val hB⟩)
  left_inv p := by
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.2
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.2, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    have hB : 0 < B := Nat.pos_of_ne_zero fun h =>
      Nat.not_lt_zero k.val (lt_of_lt_of_eq k.2 (by rw [h, Nat.mul_zero]))
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm (k.val / B) B]
    exact Nat.div_add_mod k.val B

/-- Helper combining two transition-table cells for `finInter`. -/
private def combineCell (st₂ tape₂ : ℕ) (c₁ c₂ : Option (ℕ × Option ℕ)) :
    Option (ℕ × Option ℕ) :=
  c₁.bind fun p₁ => p₁.2.bind fun y₁ =>
    c₂.bind fun p₂ => p₂.2.map fun y₂ =>
      (p₁.1 * st₂ + p₂.1, some (y₁ * tape₂ + y₂))

private theorem primrec_combineCell :
    Primrec (fun u : (ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ) =>
      combineCell u.1.1 u.1.2 u.2.1 u.2.2) := by
  unfold combineCell
  refine Primrec.option_bind (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.option_bind (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) ?_
  refine Primrec.option_map (Primrec.snd.comp Primrec.snd) ?_
  have hst₂ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.1.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have ht₂ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.1.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hq₁ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hy₁ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hq₂ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy₂ : Primrec (fun v : (((((ℕ × ℕ) × Option (ℕ × Option ℕ) × Option (ℕ × Option ℕ)) ×
      (ℕ × Option ℕ)) × ℕ) × (ℕ × Option ℕ)) × ℕ => v.2) :=
    Primrec.snd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hq₁ hst₂) hq₂).pair
    (Primrec.option_some.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hy₁ ht₂) hy₂))

/-- Computable intersection of two `FinFr1TASS` machines over the same input alphabet, mirroring
`Fr1TASS.productFr1TASS` (`Closure.lean`). -/
def finInter (M₁ M₂ : FinFr1TASS) : FinFr1TASS :=
  let T₁ := finToStickyAccept (finToTotalNonErasing M₁)
  let T₂ := finToStickyAccept (finToTotalNonErasing M₂)
  { numAlpha := M₁.numAlpha
    numTape := T₁.numTape * T₂.numTape
    numStates := T₁.numStates * T₂.numStates
    embed := (List.range M₁.numAlpha).map fun a =>
      T₁.embed.getD a 0 * T₂.numTape + T₂.embed.getD a 0
    start := T₁.start * T₂.numStates + T₂.start
    accept := (List.range (T₁.numStates * T₂.numStates)).filterMap fun q =>
      if q / T₂.numStates ∈ T₁.accept ∧ q % T₂.numStates ∈ T₂.accept then some q else none
    delta := mkTable (T₁.numStates * T₂.numStates) (T₁.numTape * T₂.numTape) fun q x =>
      combineCell T₂.numStates T₂.numTape
        (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
        (T₂.lookup (q % T₂.numStates) (x % T₂.numTape))
    acceptEmpty :=
      (M₁.acceptEmpty || decide (M₁.start ∈ M₁.accept)) &&
      (M₂.acceptEmpty || decide (M₂.start ∈ M₂.accept)) }

theorem finInter_numAlpha (M₁ M₂ : FinFr1TASS) :
    (finInter M₁ M₂).numAlpha = M₁.numAlpha := by rfl

theorem primrec₂_finInter : Primrec₂ finInter := by
  have hT₁ : Primrec (fun p : FinFr1TASS × FinFr1TASS =>
      finToStickyAccept (finToTotalNonErasing p.1)) :=
    primrec_finToStickyAccept.comp (primrec_finToTotalNonErasing.comp Primrec.fst)
  have hT₂ : Primrec (fun p : FinFr1TASS × FinFr1TASS =>
      finToStickyAccept (finToTotalNonErasing p.2)) :=
    primrec_finToStickyAccept.comp (primrec_finToTotalNonErasing.comp Primrec.snd)
  have hTape₁ := primrec_numTape.comp hT₁
  have hTape₂ := primrec_numTape.comp hT₂
  have hSt₁ := primrec_numStates.comp hT₁
  have hSt₂ := primrec_numStates.comp hT₂
  refine primrec_finFr1TASS_mk (primrec_numAlpha.comp Primrec.fst)
    (Primrec.nat_mul.comp hTape₁ hTape₂)
    (Primrec.nat_mul.comp hSt₁ hSt₂) ?_ ?_ ?_ ?_ ?_
  · refine Primrec.list_map (Primrec.list_range.comp (primrec_numAlpha.comp Primrec.fst)) ?_
    have he₁ := (Primrec.list_getD 0).comp (primrec_embed.comp (hT₁.comp Primrec.fst)) Primrec.snd
    have he₂ := (Primrec.list_getD 0).comp (primrec_embed.comp (hT₂.comp Primrec.fst)) Primrec.snd
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp he₁ (hTape₂.comp Primrec.fst)) he₂
  · exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_start.comp hT₁) hSt₂) (primrec_start.comp hT₂)
  · refine Primrec.listFilterMap (Primrec.list_range.comp (Primrec.nat_mul.comp hSt₁ hSt₂)) ?_
    have hq₁ := Primrec.nat_div.comp Primrec.snd (hSt₂.comp Primrec.fst)
    have hq₂ := Primrec.nat_mod.comp Primrec.snd (hSt₂.comp Primrec.fst)
    have hm₁ := primrec_mem_list hq₁ (primrec_accept.comp (hT₁.comp Primrec.fst))
    have hm₂ := primrec_mem_list hq₂ (primrec_accept.comp (hT₂.comp Primrec.fst))
    exact Primrec.ite (hm₁.and hm₂) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  · have hq₁ : Primrec (fun t : (FinFr1TASS × FinFr1TASS) × ℕ × ℕ =>
        t.2.1 / (finToStickyAccept (finToTotalNonErasing t.1.2)).numStates) :=
      Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) (hSt₂.comp Primrec.fst)
    have hq₂ : Primrec (fun t : (FinFr1TASS × FinFr1TASS) × ℕ × ℕ =>
        t.2.1 % (finToStickyAccept (finToTotalNonErasing t.1.2)).numStates) :=
      Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (hSt₂.comp Primrec.fst)
    have hx₁ : Primrec (fun t : (FinFr1TASS × FinFr1TASS) × ℕ × ℕ =>
        t.2.2 / (finToStickyAccept (finToTotalNonErasing t.1.2)).numTape) :=
      Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (hTape₂.comp Primrec.fst)
    have hx₂ : Primrec (fun t : (FinFr1TASS × FinFr1TASS) × ℕ × ℕ =>
        t.2.2 % (finToStickyAccept (finToTotalNonErasing t.1.2)).numTape) :=
      Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) (hTape₂.comp Primrec.fst)
    have hl₁ := primrec_lookup (hT₁.comp Primrec.fst) hq₁ hx₁
    have hl₂ := primrec_lookup (hT₂.comp Primrec.fst) hq₂ hx₂
    have hbody := primrec_combineCell.comp
      (((hSt₂.comp Primrec.fst).pair (hTape₂.comp Primrec.fst)).pair (hl₁.pair hl₂))
    exact (primrec_mkTable (Primrec.nat_mul.comp hSt₁ hSt₂)
      (Primrec.nat_mul.comp hTape₁ hTape₂) hbody).of_eq fun _ => rfl
  · have hm₁ := (primrec_mem_list (α := FinFr1TASS × FinFr1TASS)
      (primrec_start.comp Primrec.fst) (primrec_accept.comp Primrec.fst)).decide
    have hm₂ := (primrec_mem_list (α := FinFr1TASS × FinFr1TASS)
      (primrec_start.comp Primrec.snd) (primrec_accept.comp Primrec.snd)).decide
    exact Primrec.and.comp
      (Primrec.or.comp (primrec_acceptEmpty.comp Primrec.fst) hm₁)
      (Primrec.or.comp (primrec_acceptEmpty.comp Primrec.snd) hm₂)

theorem finInter_wf {M₁ M₂ : FinFr1TASS} (h₁ : M₁.WellFormed) (h₂ : M₂.WellFormed)
    (hα : M₁.numAlpha = M₂.numAlpha) : (finInter M₁ M₂).WellFormed := by
  let T₁ := finToStickyAccept (finToTotalNonErasing M₁)
  let T₂ := finToStickyAccept (finToTotalNonErasing M₂)
  have hT₁ : T₁.WellFormed := finToStickyAccept_wf (finToTotalNonErasing_wf h₁)
  have hT₂ : T₂.WellFormed := finToStickyAccept_wf (finToTotalNonErasing_wf h₂)
  have hT₁S_pos : 0 < T₁.numStates := Nat.lt_of_lt_of_le Nat.zero_lt_one hT₁.numStates_pos
  have hT₂S_pos : 0 < T₂.numStates := Nat.lt_of_lt_of_le Nat.zero_lt_one hT₂.numStates_pos
  have hT₂T_pos : 0 < T₂.numTape := by simp [T₂, finToStickyAccept, finToTotalNonErasing]
  have hE₁ : ∀ a < M₁.numAlpha, T₁.embed.getD a 0 < T₁.numTape := by
    intro a ha
    have ha' : a < T₁.embed.length := by rw [hT₁.embed_len]; exact ha
    rw [list_getD_eq_getElem _ _ _ ha']
    exact hT₁.embed_lt _ (List.getElem_mem ha')
  have hE₂ : ∀ a < M₁.numAlpha, T₂.embed.getD a 0 < T₂.numTape := by
    intro a ha
    have ha' : a < T₂.embed.length := by rw [hT₂.embed_len]; exact hα ▸ ha
    rw [list_getD_eq_getElem _ _ _ ha']
    exact hT₂.embed_lt _ (List.getElem_mem ha')
  refine
    { numStates_pos := Nat.mul_pos hT₁S_pos hT₂S_pos
      start_lt := by
        dsimp only [finInter]
        calc T₁.start * T₂.numStates + T₂.start
            < T₁.start * T₂.numStates + T₂.numStates := Nat.add_lt_add_left hT₂.start_lt _
          _ = (T₁.start + 1) * T₂.numStates := by ring
          _ ≤ T₁.numStates * T₂.numStates := Nat.mul_le_mul_right _ hT₁.start_lt
      accept_lt := fun q hq => by
        simp only [finInter, List.mem_filterMap, List.mem_range] at hq
        rcases hq with ⟨a, ha, hsome⟩
        split_ifs at hsome with hc
        cases hsome; exact ha
      embed_len := by simp [finInter]
      embed_nodup := by
        dsimp only [finInter]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb heq
        rw [List.mem_range] at ha hb
        have h1 : T₁.embed.getD a 0 = T₁.embed.getD b 0 := by
          have hda := congrArg (· / T₂.numTape) heq
          rw [Nat.mul_comm (T₁.embed.getD a 0) T₂.numTape,
            Nat.mul_comm (T₁.embed.getD b 0) T₂.numTape,
            Nat.mul_add_div hT₂T_pos, Nat.mul_add_div hT₂T_pos,
            Nat.div_eq_of_lt (hE₂ a ha), Nat.div_eq_of_lt (hE₂ b hb)] at hda
          omega
        have ha' : a < T₁.embed.length := by rw [hT₁.embed_len]; exact ha
        have hb' : b < T₁.embed.length := by rw [hT₁.embed_len]; exact hb
        rw [list_getD_eq_getElem _ _ _ ha', list_getD_eq_getElem _ _ _ hb'] at h1
        have hfin : (⟨a, ha'⟩ : Fin T₁.embed.length) = ⟨b, hb'⟩ :=
          List.nodup_iff_injective_getElem.mp hT₁.embed_nodup h1
        exact congrArg Fin.val hfin
      embed_lt := fun x hx => by
        simp only [finInter, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨a, ha, rfl⟩
        calc T₁.embed.getD a 0 * T₂.numTape + T₂.embed.getD a 0
            < T₁.embed.getD a 0 * T₂.numTape + T₂.numTape := Nat.add_lt_add_left (hE₂ a ha) _
          _ = (T₁.embed.getD a 0 + 1) * T₂.numTape := by ring
          _ ≤ T₁.numTape * T₂.numTape := Nat.mul_le_mul_right _ (hE₁ a ha)
      delta_len := mkTable_len ..
      delta_row_len := fun _ hrow => mkTable_row_len _ _ _ hrow
      delta_valid := fun q hq x hx q' opt hlk => by
        have hq' : q < T₁.numStates * T₂.numStates := hq
        have hx' : x < T₁.numTape * T₂.numTape := hx
        change ((mkTable (T₁.numStates * T₂.numStates) (T₁.numTape * T₂.numTape) _)[q]?.getD
          [])[x]?.join = some (q', opt) at hlk
        rw [mkTable_lookup (T₁.numStates * T₂.numStates) (T₁.numTape * T₂.numTape) _ hq' hx'] at hlk
        change q' < T₁.numStates * T₂.numStates ∧ ∀ y, opt = some y → y ≤ x
        have hq₁ : q / T₂.numStates < T₁.numStates :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq')
        have hq₂ : q % T₂.numStates < T₂.numStates := Nat.mod_lt q hT₂S_pos
        have hx₁ : x / T₂.numTape < T₁.numTape :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx')
        have hx₂ : x % T₂.numTape < T₂.numTape := Nat.mod_lt x hT₂T_pos
        cases hl₁ : T₁.lookup (q / T₂.numStates) (x / T₂.numTape) with
        | none =>
          change combineCell T₂.numStates T₂.numTape
            (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
            (T₂.lookup (q % T₂.numStates) (x % T₂.numTape)) = _ at hlk
          simp [combineCell, hl₁] at hlk
        | some v₁ =>
          rcases v₁ with ⟨q₁', oy₁⟩
          cases oy₁ with
          | none =>
            change combineCell T₂.numStates T₂.numTape
              (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
              (T₂.lookup (q % T₂.numStates) (x % T₂.numTape)) = _ at hlk
            simp [combineCell, hl₁] at hlk
          | some y₁ =>
            cases hl₂ : T₂.lookup (q % T₂.numStates) (x % T₂.numTape) with
            | none =>
              change combineCell T₂.numStates T₂.numTape
                (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
                (T₂.lookup (q % T₂.numStates) (x % T₂.numTape)) = _ at hlk
              simp [combineCell, hl₁, hl₂] at hlk
            | some v₂ =>
              rcases v₂ with ⟨q₂', oy₂⟩
              cases oy₂ with
              | none =>
                change combineCell T₂.numStates T₂.numTape
                  (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
                  (T₂.lookup (q % T₂.numStates) (x % T₂.numTape)) = _ at hlk
                simp [combineCell, hl₁, hl₂] at hlk
              | some y₂ =>
                change combineCell T₂.numStates T₂.numTape
                  (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
                  (T₂.lookup (q % T₂.numStates) (x % T₂.numTape)) = _ at hlk
                simp only [combineCell, hl₁, hl₂, Option.bind_some, Option.map_some,
                  Option.some.injEq, Prod.mk.injEq] at hlk
                rcases hlk with ⟨rfl, rfl⟩
                have hv₁ := hT₁.delta_valid _ hq₁ _ hx₁ _ _ hl₁
                have hv₂ := hT₂.delta_valid _ hq₂ _ hx₂ _ _ hl₂
                have hy₁ : y₁ ≤ x / T₂.numTape := hv₁.2 y₁ rfl
                have hy₂ : y₂ ≤ x % T₂.numTape := hv₂.2 y₂ rfl
                refine ⟨?_, fun y hy => ?_⟩
                · calc q₁' * T₂.numStates + q₂'
                      < q₁' * T₂.numStates + T₂.numStates := Nat.add_lt_add_left hv₂.1 _
                    _ = (q₁' + 1) * T₂.numStates := by ring
                    _ ≤ T₁.numStates * T₂.numStates := Nat.mul_le_mul_right _ hv₁.1
                · cases hy
                  have hdiv : x / T₂.numTape * T₂.numTape + x % T₂.numTape = x := by
                    rw [Nat.mul_comm]; exact Nat.div_add_mod x T₂.numTape
                  have hmul : y₁ * T₂.numTape ≤ x / T₂.numTape * T₂.numTape :=
                    Nat.mul_le_mul_right T₂.numTape hy₁
                  omega }

theorem FinFr1TASS.lookup_of_delta_write {M : FinFr1TASS} (h : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} {q' : Fin M.numStates} {y : Fin M.numTape}
    (hd : (M.toFr1TASS h).delta q x = some (q', some y)) :
    M.lookup q.val x.val = some (q'.val, some y.val) := by
  cases hlu : M.lookup q.val x.val with
  | none => rw [FinFr1TASS.toFr1TASS_delta_none h hlu] at hd; cases hd
  | some v =>
    rcases v with ⟨qa, oy⟩
    cases oy with
    | none => rw [FinFr1TASS.toFr1TASS_delta_erase h hlu] at hd; cases hd
    | some ya =>
      rw [FinFr1TASS.toFr1TASS_delta_write h hlu] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      have h1 : qa = q'.val := congrArg Fin.val hd.1
      have h2 : ya = y.val := congrArg Fin.val hd.2
      subst h1 h2; rfl

theorem finInter_lang {M₁ M₂ : FinFr1TASS} (h₁ : M₁.WellFormed) (h₂ : M₂.WellFormed)
    (hα : M₁.numAlpha = M₂.numAlpha) (w : List (Fin (finInter M₁ M₂).numAlpha)) :
    w ∈ (finInter M₁ M₂).lang ↔
      w.map (Fin.cast (finInter_numAlpha M₁ M₂)) ∈ M₁.lang ∧
      w.map (Fin.cast ((finInter_numAlpha M₁ M₂).trans hα)) ∈ M₂.lang := by
  classical
  let A₁ := M₁.toFr1TASS h₁
  let A₂ := (M₂.toFr1TASS h₂).comapAlpha (finCongr hα)
  let acc : Set (Option (Fin M₁.numStates) × Option (Fin M₂.numStates)) :=
    { p | p.1 ∈ A₁.toTotalNonErasing.toStickyAccept.accept ∧
          p.2 ∈ A₂.toTotalNonErasing.toStickyAccept.accept }
  let accNil :=
    @decide (([] : List (Fin M₁.numAlpha)) ∈ A₁.langAS ∧
      ([] : List (Fin M₁.numAlpha)) ∈ A₂.langAS) (Classical.propDecidable _)
  let P := Fr1TASS.productFr1TASS A₁ A₂ acc accNil
  let T₁ := finToStickyAccept (finToTotalNonErasing M₁)
  let T₂ := finToStickyAccept (finToTotalNonErasing M₂)
  have hT₁ : T₁.WellFormed := finToStickyAccept_wf (finToTotalNonErasing_wf h₁)
  have hT₂ : T₂.WellFormed := finToStickyAccept_wf (finToTotalNonErasing_wf h₂)
  let eΓ : WithBot (Fin M₁.numTape) × WithBot (Fin M₂.numTape) ≃
      Fin (finInter M₁ M₂).numTape :=
    (Equiv.prodCongr (withBotFinEquiv M₁.numTape) (withBotFinEquiv M₂.numTape)).trans
      (prodFinEquiv (M₁.numTape + 1) (M₂.numTape + 1))
  let eQ : Option (Fin M₁.numStates) × Option (Fin M₂.numStates) ≃
      Fin (finInter M₁ M₂).numStates :=
    (Equiv.prodCongr (optionFinEquiv M₁.numStates) (optionFinEquiv M₂.numStates)).trans
      (prodFinEquiv (M₁.numStates + 1) (M₂.numStates + 1))
  obtain ⟨he₁, hs₁, ha₁, _, hd₁⟩ := finToTotalSticky_iso h₁
  obtain ⟨he₂, hs₂, ha₂, _, hd₂⟩ := finToTotalSticky_iso h₂
  have hA₂_acc : ∀ q₂, q₂ ∈ A₂.toTotalNonErasing.toStickyAccept.accept ↔
      q₂ ∈ (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.accept := fun q₂ => by
    rw [Fr1TASS.toStickyAccept_accept, Fr1TASS.toTotalNonErasing_mem_accept,
      Fr1TASS.toStickyAccept_accept, Fr1TASS.toTotalNonErasing_mem_accept]; rfl
  have hP_eq : P.langAS = ((finInter M₁ M₂).toFr1TASS (finInter_wf h₁ h₂ hα)).langAS := by
    refine fr1tass_langAS_eq_of_iso P ((finInter M₁ M₂).toFr1TASS (finInter_wf h₁ h₂ hα))
      eΓ eQ ?_ ?_ ?_ ?_ ?_
    · intro a
      apply Fin.ext
      rw [Fr1TASS.productFr1TASS_embed]
      have ha1 : a.val < T₁.embed.length := by rw [hT₁.embed_len]; exact a.2
      have ha2 : a.val < T₂.embed.length := by rw [hT₂.embed_len]; exact hα ▸ a.2
      have h1v := congrArg Fin.val (he₁ a)
      have h2v := congrArg Fin.val (he₂ (finCongr hα a))
      have hA₂_emb : A₂.toTotalNonErasing.toStickyAccept.embed a =
          (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.embed (finCongr hα a) := by
        rw [Fr1TASS.toStickyAccept_embed, Fr1TASS.toTotalNonErasing_embed,
          Fr1TASS.toStickyAccept_embed, Fr1TASS.toTotalNonErasing_embed]; rfl
      rw [hA₂_emb]
      change (withBotFinEquiv M₁.numTape (A₁.toTotalNonErasing.toStickyAccept.embed a)).val *
          (M₂.numTape + 1) +
        (withBotFinEquiv M₂.numTape
          ((M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.embed (finCongr hα a))).val =
        (((finInter M₁ M₂).toFr1TASS (finInter_wf h₁ h₂ hα)).embed a).val
      rw [h1v, h2v]
      simp only [FinFr1TASS.toFr1TASS, finInter, List.getElem_map, List.getElem_range]
      change T₁.embed[a.val]'(ha1) * T₂.numTape + T₂.embed[a.val]'(ha2) =
        T₁.embed.getD a.val 0 * T₂.numTape + T₂.embed.getD a.val 0
      rw [list_getD_eq_getElem _ _ _ ha1, list_getD_eq_getElem _ _ _ ha2]
    · apply Fin.ext
      rw [Fr1TASS.productFr1TASS_start]
      have h1s := congrArg Fin.val hs₁
      have h2s := congrArg Fin.val hs₂
      have hA₂_st : A₂.toTotalNonErasing.toStickyAccept.start =
          (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.start := by
        rw [Fr1TASS.toStickyAccept_start, Fr1TASS.toTotalNonErasing_start,
          Fr1TASS.toStickyAccept_start, Fr1TASS.toTotalNonErasing_start]; rfl
      rw [hA₂_st]
      change (optionFinEquiv M₁.numStates A₁.toTotalNonErasing.toStickyAccept.start).val *
          (M₂.numStates + 1) +
        (optionFinEquiv M₂.numStates
          (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.start).val =
        ((finInter M₁ M₂).toFr1TASS (finInter_wf h₁ h₂ hα)).start.val
      rw [h1s, h2s]; rfl
    · rintro ⟨q₁, q₂⟩
      rw [Fr1TASS.productFr1TASS_accept, FinFr1TASS.toFr1TASS_mem_accept]
      have hq2_lt := (optionFinEquiv M₂.numStates q₂).2
      have hpos : 0 < M₂.numStates + 1 := Nat.zero_lt_succ _
      have hdiv : (eQ (q₁, q₂)).val / (M₂.numStates + 1) =
          (optionFinEquiv M₁.numStates q₁).val := by
        change ((optionFinEquiv M₁.numStates q₁).val * (M₂.numStates + 1) +
          (optionFinEquiv M₂.numStates q₂).val) / (M₂.numStates + 1) = _
        rw [Nat.mul_comm _ (M₂.numStates + 1), Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hq2_lt, Nat.add_zero]
      have hmod : (eQ (q₁, q₂)).val % (M₂.numStates + 1) =
          (optionFinEquiv M₂.numStates q₂).val := by
        change ((optionFinEquiv M₁.numStates q₁).val * (M₂.numStates + 1) +
          (optionFinEquiv M₂.numStates q₂).val) % (M₂.numStates + 1) = _
        rw [Nat.mul_comm _ (M₂.numStates + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hq2_lt]
      change (q₁ ∈ A₁.toTotalNonErasing.toStickyAccept.accept ∧
          q₂ ∈ A₂.toTotalNonErasing.toStickyAccept.accept) ↔ _
      rw [hA₂_acc q₂, ha₁ q₁, ha₂ q₂]
      simp only [finInter, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨hm1, hm2⟩
        refine ⟨(eQ (q₁, q₂)).val, (eQ (q₁, q₂)).2, ?_⟩
        have hcond : (eQ (q₁, q₂)).val / T₂.numStates ∈ T₁.accept ∧
            (eQ (q₁, q₂)).val % T₂.numStates ∈ T₂.accept := by
          change (eQ (q₁, q₂)).val / (M₂.numStates + 1) ∈ T₁.accept ∧
            (eQ (q₁, q₂)).val % (M₂.numStates + 1) ∈ T₂.accept
          rw [hdiv, hmod]
          exact ⟨hm1, hm2⟩
        change (if (eQ (q₁, q₂)).val / T₂.numStates ∈ T₁.accept ∧
            (eQ (q₁, q₂)).val % T₂.numStates ∈ T₂.accept then some (eQ (q₁, q₂)).val else none) =
          some (eQ (q₁, q₂)).val
        simp [hcond]
      · rintro ⟨k, _, hsome⟩
        split_ifs at hsome with hcond
        cases hsome
        have hcond' : (eQ (q₁, q₂)).val / (M₂.numStates + 1) ∈ T₁.accept ∧
            (eQ (q₁, q₂)).val % (M₂.numStates + 1) ∈ T₂.accept := hcond
        rw [hdiv, hmod] at hcond'
        exact hcond'
    · rw [Fr1TASS.productFr1TASS_acceptEmpty, FinFr1TASS.toFr1TASS_acceptEmpty]
      have h1nil : ([] : List (Fin M₁.numAlpha)) ∈ A₁.langAS ↔
          M₁.acceptEmpty = true ∨ M₁.start ∈ M₁.accept := by
        rw [← FinFr1TASS.lang_eq_of_wf h₁, FinFr1TASS.nil_mem_lang_iff h₁]
      have h2nil : ([] : List (Fin M₁.numAlpha)) ∈ A₂.langAS ↔
          M₂.acceptEmpty = true ∨ M₂.start ∈ M₂.accept := by
        rw [Fr1TASS.mem_comapAlpha_langAS, List.map_nil, ← FinFr1TASS.lang_eq_of_wf h₂,
          FinFr1TASS.nil_mem_lang_iff h₂]
      simp [accNil, finInter, h1nil, h2nil]
    · rintro ⟨q₁, q₂⟩ ⟨x₁, x₂⟩
      rw [Fr1TASS.productFr1TASS_delta]
      have hq2_iff : q₂ ∈ A₂.toTotalNonErasing.accept ↔
          q₂ ∈ (M₂.toFr1TASS h₂).toTotalNonErasing.accept := by
        rw [Fr1TASS.toTotalNonErasing_mem_accept, Fr1TASS.toTotalNonErasing_mem_accept]; rfl
      have hA₂_d : A₂.toTotalNonErasing.toStickyAccept.delta q₂ x₂ =
          (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.delta q₂ x₂ := by
        by_cases hq2 : q₂ ∈ (M₂.toFr1TASS h₂).toTotalNonErasing.accept
        · have hq2' : q₂ ∈ A₂.toTotalNonErasing.accept := hq2_iff.mpr hq2
          rw [Fr1TASS.toStickyAccept_delta_of_mem hq2', Fr1TASS.toStickyAccept_delta_of_mem hq2]
        · have hq2' : q₂ ∉ A₂.toTotalNonErasing.accept := fun hm => hq2 (hq2_iff.mp hm)
          rw [Fr1TASS.toStickyAccept_delta_of_not_mem hq2',
            Fr1TASS.toStickyAccept_delta_of_not_mem hq2]
          cases q₂ with
          | none => rw [Fr1TASS.toTotalNonErasing_delta_none, Fr1TASS.toTotalNonErasing_delta_none]
          | some q₂₀ =>
            cases x₂ with
            | bot =>
              rw [Fr1TASS.toTotalNonErasing_delta_some_bot,
                Fr1TASS.toTotalNonErasing_delta_some_bot]
            | coe x₂₀ =>
              rw [Fr1TASS.toTotalNonErasing_delta_some_coe,
                Fr1TASS.toTotalNonErasing_delta_some_coe]; rfl
      rw [hA₂_d]
      have htot₁ : ∃ q₁' y₁,
          A₁.toTotalNonErasing.toStickyAccept.delta q₁ x₁ = some (q₁', some y₁) := by
        by_cases hq : q₁ ∈ A₁.toTotalNonErasing.accept
        · exact ⟨q₁, x₁, Fr1TASS.toStickyAccept_delta_of_mem hq x₁⟩
        · obtain ⟨q₁', y₁, hd⟩ := A₁.toTotalNonErasing_total q₁ x₁
          exact ⟨q₁', y₁, (Fr1TASS.toStickyAccept_delta_of_not_mem hq x₁).trans hd⟩
      have htot₂ : ∃ q₂' y₂,
          (M₂.toFr1TASS h₂).toTotalNonErasing.toStickyAccept.delta q₂ x₂ = some (q₂', some y₂) := by
        by_cases hq : q₂ ∈ (M₂.toFr1TASS h₂).toTotalNonErasing.accept
        · exact ⟨q₂, x₂, Fr1TASS.toStickyAccept_delta_of_mem hq x₂⟩
        · obtain ⟨q₂', y₂, hd⟩ := (M₂.toFr1TASS h₂).toTotalNonErasing_total q₂ x₂
          exact ⟨q₂', y₂, (Fr1TASS.toStickyAccept_delta_of_not_mem hq x₂).trans hd⟩
      obtain ⟨q₁', y₁, hδ₁⟩ := htot₁
      obtain ⟨q₂', y₂, hδ₂⟩ := htot₂
      rw [hδ₁, hδ₂]
      have hT₁_d := hd₁ q₁ x₁
      rw [hδ₁, Option.map_some, Option.map_some] at hT₁_d
      have hT₂_d := hd₂ q₂ x₂
      rw [hδ₂, Option.map_some, Option.map_some] at hT₂_d
      have hlu₁ : T₁.lookup (optionFinEquiv M₁.numStates q₁).val
          (withBotFinEquiv M₁.numTape x₁).val =
          some ((optionFinEquiv M₁.numStates q₁').val, some (withBotFinEquiv M₁.numTape y₁).val) :=
        FinFr1TASS.lookup_of_delta_write hT₁ hT₁_d.symm
      have hlu₂ : T₂.lookup (optionFinEquiv M₂.numStates q₂).val
          (withBotFinEquiv M₂.numTape x₂).val =
          some ((optionFinEquiv M₂.numStates q₂').val, some (withBotFinEquiv M₂.numTape y₂).val) :=
        FinFr1TASS.lookup_of_delta_write hT₂ hT₂_d.symm
      have hposQ : 0 < M₂.numStates + 1 := Nat.zero_lt_succ _
      have hposT : 0 < M₂.numTape + 1 := Nat.zero_lt_succ _
      have hdivQ : (eQ (q₁, q₂)).val / T₂.numStates = (optionFinEquiv M₁.numStates q₁).val := by
        change ((optionFinEquiv M₁.numStates q₁).val * (M₂.numStates + 1) +
          (optionFinEquiv M₂.numStates q₂).val) / (M₂.numStates + 1) = _
        rw [Nat.mul_comm _ (M₂.numStates + 1), Nat.mul_add_div hposQ,
          Nat.div_eq_of_lt (optionFinEquiv M₂.numStates q₂).2, Nat.add_zero]
      have hmodQ : (eQ (q₁, q₂)).val % T₂.numStates = (optionFinEquiv M₂.numStates q₂).val := by
        change ((optionFinEquiv M₁.numStates q₁).val * (M₂.numStates + 1) +
          (optionFinEquiv M₂.numStates q₂).val) % (M₂.numStates + 1) = _
        rw [Nat.mul_comm _ (M₂.numStates + 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (optionFinEquiv M₂.numStates q₂).2]
      have hdivT : (eΓ (x₁, x₂)).val / T₂.numTape = (withBotFinEquiv M₁.numTape x₁).val := by
        change ((withBotFinEquiv M₁.numTape x₁).val * (M₂.numTape + 1) +
          (withBotFinEquiv M₂.numTape x₂).val) / (M₂.numTape + 1) = _
        rw [Nat.mul_comm _ (M₂.numTape + 1), Nat.mul_add_div hposT,
          Nat.div_eq_of_lt (withBotFinEquiv M₂.numTape x₂).2, Nat.add_zero]
      have hmodT : (eΓ (x₁, x₂)).val % T₂.numTape = (withBotFinEquiv M₂.numTape x₂).val := by
        change ((withBotFinEquiv M₁.numTape x₁).val * (M₂.numTape + 1) +
          (withBotFinEquiv M₂.numTape x₂).val) % (M₂.numTape + 1) = _
        rw [Nat.mul_comm _ (M₂.numTape + 1), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (withBotFinEquiv M₂.numTape x₂).2]
      have hlk_inter : (finInter M₁ M₂).lookup (eQ (q₁, q₂)).val (eΓ (x₁, x₂)).val =
          some ((eQ (q₁', q₂')).val, some (eΓ (y₁, y₂)).val) := by
        change ((mkTable (T₁.numStates * T₂.numStates) (T₁.numTape * T₂.numTape)
          (fun q x => combineCell T₂.numStates T₂.numTape
            (T₁.lookup (q / T₂.numStates) (x / T₂.numTape))
            (T₂.lookup (q % T₂.numStates) (x % T₂.numTape))))[(eQ (q₁, q₂)).val]?.getD
          [])[(eΓ (x₁, x₂)).val]?.join = _
        rw [mkTable_lookup (T₁.numStates * T₂.numStates) (T₁.numTape * T₂.numTape) _
          (eQ (q₁, q₂)).2 (eΓ (x₁, x₂)).2, hdivQ, hmodQ, hdivT, hmodT, hlu₁, hlu₂]
        rfl
      have hdw := FinFr1TASS.toFr1TASS_delta_write (finInter_wf h₁ h₂ hα)
        (q := eQ (q₁, q₂)) (x := eΓ (x₁, x₂)) hlk_inter
      rw [hdw]
      rfl
  rw [FinFr1TASS.lang_eq_of_wf (finInter_wf h₁ h₂ hα)]
  let w₁ : List (Fin M₁.numAlpha) := w.map (Fin.cast (finInter_numAlpha M₁ M₂))
  have hw₁ : w₁ = w := by dsimp only [w₁]; change w.map id = w; exact List.map_id w
  have hcast₂ : w.map (Fin.cast ((finInter_numAlpha M₁ M₂).trans hα)) = w₁.map (Fin.cast hα) := by
    dsimp only [w₁]; rw [List.map_map]; rfl
  change w ∈ ((finInter M₁ M₂).toFr1TASS (finInter_wf h₁ h₂ hα)).langAS ↔
    w₁ ∈ M₁.lang ∧ w.map (Fin.cast ((finInter_numAlpha M₁ M₂).trans hα)) ∈ M₂.lang
  rw [hcast₂, ← hw₁, ← hP_eq, Fr1TASS.productFr1TASS_langAS_inter A₁ A₂]
  change w₁ ∈ A₁.langAS ∧ w₁ ∈ A₂.langAS ↔ w₁ ∈ M₁.lang ∧ w₁.map (Fin.cast hα) ∈ M₂.lang
  rw [Fr1TASS.mem_comapAlpha_langAS (M₂.toFr1TASS h₂) (finCongr hα) w₁,
    FinFr1TASS.lang_eq_of_wf h₁, FinFr1TASS.lang_eq_of_wf h₂]
  rfl

end Papers.arxiv_2309_02753

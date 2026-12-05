module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CoherenceGeometry
public import Papers.arxiv_2303_06963.CoherentFormula

/-!
# Local Reduction of `FP(Ł, Ł)` to Łukasiewicz Calculus and Computable Decidability

Formalizes Section 4 of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz
logic and MV-algebras*, `arXiv:2303.06963`) under standard Lean axioms:
- Translation maps `translateBullet` and `translateBulletFin` sending atomic modal formulas `P(φ)`
  to propositional variables, together with outer modal substitutions `outerSubst`.
- Counterexample to unrestricted structurality (`remarkProbsub`) and probabilistic substitutions
  (`IsProbSubstitution`).
- Local reduction theorem (`thmRed1`, `thmRed1_eventForm`) equating `FP(Ł, Ł)` derivability,
  Łukasiewicz derivability from a defining formula of the coherent set, coherent-set inclusion, and
  MV-algebra quasiequations.
- Computable decision procedures `decideFPDerivable` and `decideFPProvable` (via `computeChi` and
  `LukasiewiczLogic.decideLukDerivable`), computable `Decidable` instances
  `instDecidableFPDerivable`, `instDecidableFPProvable`, `corDecidableFPDerivable`, and the local
  deduction theorem (`fpLocalDeduction`).

## Main declarations

- `Papers.arxiv_2303_06963.translateBullet`, `Papers.arxiv_2303_06963.translateBulletFin`,
  `Papers.arxiv_2303_06963.outerSubst`
- `Papers.arxiv_2303_06963.remarkProbsub`, `Papers.arxiv_2303_06963.IsProbSubstitution`,
  `Papers.arxiv_2303_06963.isProbSubstitution_innerSubst`
- `Papers.arxiv_2303_06963.thmRed1`, `Papers.arxiv_2303_06963.thmRed1_eventForm`
- `Papers.arxiv_2303_06963.modalVarList`, `Papers.arxiv_2303_06963.decideFPDerivable`,
  `Papers.arxiv_2303_06963.decideFPProvable`,
  `Papers.arxiv_2303_06963.decideFPDerivable_eq_true_iff`,
  `Papers.arxiv_2303_06963.decideFPProvable_eq_true_iff`,
  `Papers.arxiv_2303_06963.instDecidableFPDerivable`,
  `Papers.arxiv_2303_06963.instDecidableFPProvable`,
  `Papers.arxiv_2303_06963.corDecidableFPDerivable`
- `Papers.arxiv_2303_06963.fpLocalDeduction`, `Papers.arxiv_2303_06963.fpLocalDeduction'`

## Source correspondence

- Section 4 translation `(·)•` (`main.tex:709-722`): `translateBullet`, `translateBulletFin`,
  `outerSubst`.
- Remark 4.1 (, , `main.tex:724-741`): `remarkProbsub`.
- Definition 4.2 (, `main.tex:743`): `IsProbSubstitution`,
  `isProbSubstitution_innerSubst`.
- Theorem 4.3 (, `main.tex:750`): `thmRed1`, `thmRed1_eventForm`.
- Corollary 4.4 (`main.tex:786`): `decideLukDerivable_eq_true_iff_fpDerivable`, `modalVarList`,
  `decideFPDerivable`, `decideFPProvable`, `decideFPDerivable_eq_true_iff`,
  `decideFPProvable_eq_true_iff`, `instDecidableFPDerivable`, `instDecidableFPProvable`,
  `corDecidableFPDerivable`.
- Corollary 4.5 (`main.tex:794`): `fpLocalDeduction`, `fpLocalDeduction'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section TranslationAndSubstitutions

/-- Translation `(·)• : ModalForm → MVTerm EventForm` mapping each atomic modal formula `P(φ)` to
the propositional variable `p_φ` (`EventForm`). -/
def translateBullet (Φ : ModalForm) : MVTerm EventForm :=
  Φ.bind fun φ ↦ .var φ

/-- Definitional unfolding of `translateBullet`. -/
theorem translateBullet_def (Φ : ModalForm) : translateBullet Φ = Φ.bind fun φ ↦ .var φ := rfl

/-- Syntactic identity `translateBullet Φ = Φ`. -/
theorem translateBullet_eq_self (Φ : ModalForm) : translateBullet Φ = Φ := by
  induction Φ with
  | var _ => rfl
  | zero => rfl
  | neg _ ih => exact congrArg MVTerm.neg ih
  | add _ _ ih1 ih2 => exact congrArg₂ MVTerm.add ih1 ih2

@[simp] theorem translateBullet_zero : translateBullet (.zero : ModalForm) = .zero := rfl

@[simp] theorem translateBullet_one : translateBullet (.one : ModalForm) = .one := rfl

@[simp] theorem translateBullet_p (φ : EventForm) : translateBullet (P φ) = .var φ := rfl

@[simp] theorem translateBullet_neg (Φ : ModalForm) :
    translateBullet (.neg Φ) = .neg (translateBullet Φ) := rfl

@[simp] theorem translateBullet_add (Φ Ψ : ModalForm) :
    translateBullet (.add Φ Ψ) = .add (translateBullet Φ) (translateBullet Ψ) := rfl

@[simp] theorem translateBullet_imp (Φ Ψ : ModalForm) :
    translateBullet (MVTerm.imp Φ Ψ) = MVTerm.imp (translateBullet Φ) (translateBullet Ψ) := rfl

@[simp] theorem translateBullet_mul (Φ Ψ : ModalForm) :
    translateBullet (MVTerm.mul Φ Ψ) = MVTerm.mul (translateBullet Φ) (translateBullet Ψ) := rfl

@[simp] theorem translateBullet_sup (Φ Ψ : ModalForm) :
    translateBullet (MVTerm.sup Φ Ψ) = MVTerm.sup (translateBullet Φ) (translateBullet Ψ) := rfl

@[simp] theorem translateBullet_inf (Φ Ψ : ModalForm) :
    translateBullet (MVTerm.inf Φ Ψ) = MVTerm.inf (translateBullet Φ) (translateBullet Ψ) := rfl

@[simp] theorem translateBullet_equiv (Φ Ψ : ModalForm) :
    translateBullet (MVTerm.equiv Φ Ψ) = MVTerm.equiv (translateBullet Φ) (translateBullet Ψ) :=
  rfl

@[simp] theorem translateBullet_pow (Φ : ModalForm) (n : ℕ) :
    translateBullet (MVTerm.pow Φ n) = MVTerm.pow (translateBullet Φ) n := by
  simp [translateBullet_eq_self]

/-- Finite-context translation `Φ• : MVTerm (Fin es.length)` indexing `P(φ)` by `es.idxOf φ`. -/
def translateBulletFin (es : List EventForm) (Φ : ModalForm) : MVTerm (Fin es.length) :=
  Φ.bind fun φ ↦
    if h : φ ∈ es then .var ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr h⟩ else .zero

/-- Definitional unfolding of `translateBulletFin`. -/
theorem translateBulletFin_def (es : List EventForm) (Φ : ModalForm) :
    translateBulletFin es Φ = Φ.bind fun φ ↦
      if h : φ ∈ es then .var ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr h⟩ else .zero := rfl

@[simp] theorem translateBulletFin_zero (es : List EventForm) :
    translateBulletFin es (.zero : ModalForm) = .zero := rfl

@[simp] theorem translateBulletFin_one (es : List EventForm) :
    translateBulletFin es (.one : ModalForm) = .one := rfl

@[simp] theorem translateBulletFin_p {es : List EventForm} {φ : EventForm} (h : φ ∈ es) :
    translateBulletFin es (P φ) = .var ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr h⟩ := by
  change (P φ).bind _ = _
  rw [P_def, MVTerm.bind_var]
  simp only [h, ↓reduceDIte]

@[simp] theorem translateBulletFin_neg (es : List EventForm) (Φ : ModalForm) :
    translateBulletFin es (.neg Φ) = .neg (translateBulletFin es Φ) := rfl

@[simp] theorem translateBulletFin_add (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (.add Φ Ψ) =
      .add (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_imp (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (MVTerm.imp Φ Ψ) =
      MVTerm.imp (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_mul (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (MVTerm.mul Φ Ψ) =
      MVTerm.mul (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_sup (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (MVTerm.sup Φ Ψ) =
      MVTerm.sup (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_inf (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (MVTerm.inf Φ Ψ) =
      MVTerm.inf (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_equiv (es : List EventForm) (Φ Ψ : ModalForm) :
    translateBulletFin es (MVTerm.equiv Φ Ψ) =
      MVTerm.equiv (translateBulletFin es Φ) (translateBulletFin es Ψ) := rfl

@[simp] theorem translateBulletFin_pow (es : List EventForm) (Φ : ModalForm) (n : ℕ) :
    translateBulletFin es (MVTerm.pow Φ n) = MVTerm.pow (translateBulletFin es Φ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MVTerm.pow_succ, translateBulletFin_mul, ih, MVTerm.pow_succ]

theorem translateBulletFin_bind (es : List EventForm) {V : Type*} (t : MVTerm V)
    (σ : V → ModalForm) :
    translateBulletFin es (t.bind σ) = t.bind fun i ↦ translateBulletFin es (σ i) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | neg _ ih => simp [translateBulletFin_neg, ih]
  | add _ _ ih1 ih2 => simp [translateBulletFin_add, ih1, ih2]

theorem eval_translateBulletFin {A : Type*} [MVAlgebra A] (es : List EventForm)
    (v : Fin es.length → A) (Φ : ModalForm) (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ es) :
    (translateBulletFin es Φ).eval v =
      Φ.eval fun φ ↦ if h : φ ∈ es then v ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr h⟩
        else MVAlgebra.mvZero := by
  induction Φ with
  | var φ =>
    have hmem : φ ∈ es := hΦ φ (by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _)
    rw [← P_def, translateBulletFin_p hmem, MVTerm.eval_var, P_def, MVTerm.eval_var]
    simp only [hmem, ↓reduceDIte]
  | zero => rfl
  | neg _ ih =>
    rw [translateBulletFin_neg, MVTerm.eval_neg, MVTerm.eval_neg,
      ih fun φ hφ ↦ hΦ φ (by simpa using hφ)]
  | add _ _ ih1 ih2 =>
    rw [translateBulletFin_add, MVTerm.eval_add, MVTerm.eval_add,
      ih1 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ]),
      ih2 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ])]

theorem map_get_translateBulletFin (es : List EventForm) (Φ : ModalForm)
    (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ es) :
    (translateBulletFin es Φ).map es.get = translateBullet Φ := by
  rw [translateBullet_eq_self]
  induction Φ with
  | var φ =>
    have hmem : φ ∈ es := hΦ φ (by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _)
    rw [← P_def, translateBulletFin_p hmem, MVTerm.map_var]
    simp only [P_def, List.get_eq_getElem, List.getElem_idxOf]
  | zero => rfl
  | neg _ ih =>
    rw [translateBulletFin_neg, MVTerm.map_neg, ih fun φ hφ ↦ hΦ φ (by simpa using hφ)]
  | add _ _ ih1 ih2 =>
    rw [translateBulletFin_add, MVTerm.map_add,
      ih1 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ]),
      ih2 fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ])]

/-- Outer substitution on modal formulas replacing each atomic `P(φ)` by `σ φ`. -/
def outerSubst (σ : EventForm → ModalForm) (Φ : ModalForm) : ModalForm :=
  Φ.bind σ

/-- Definitional unfolding of `outerSubst`. -/
theorem outerSubst_def (σ : EventForm → ModalForm) (Φ : ModalForm) :
    outerSubst σ Φ = Φ.bind σ := rfl

@[simp] theorem outerSubst_p (σ : EventForm → ModalForm) (φ : EventForm) :
    outerSubst σ (P φ) = σ φ := rfl

@[simp] theorem outerSubst_zero (σ : EventForm → ModalForm) :
    outerSubst σ (.zero : ModalForm) = .zero := rfl

@[simp] theorem outerSubst_one (σ : EventForm → ModalForm) :
    outerSubst σ (.one : ModalForm) = .one := rfl

@[simp] theorem outerSubst_neg (σ : EventForm → ModalForm) (Φ : ModalForm) :
    outerSubst σ (.neg Φ) = .neg (outerSubst σ Φ) := rfl

@[simp] theorem outerSubst_add (σ : EventForm → ModalForm) (Φ Ψ : ModalForm) :
    outerSubst σ (.add Φ Ψ) = .add (outerSubst σ Φ) (outerSubst σ Ψ) := rfl

@[simp] theorem outerSubst_imp (σ : EventForm → ModalForm) (Φ Ψ : ModalForm) :
    outerSubst σ (MVTerm.imp Φ Ψ) = MVTerm.imp (outerSubst σ Φ) (outerSubst σ Ψ) := rfl

@[simp] theorem outerSubst_mul (σ : EventForm → ModalForm) (Φ Ψ : ModalForm) :
    outerSubst σ (MVTerm.mul Φ Ψ) = MVTerm.mul (outerSubst σ Φ) (outerSubst σ Ψ) := rfl

@[simp] theorem outerSubst_sup (σ : EventForm → ModalForm) (Φ Ψ : ModalForm) :
    outerSubst σ (MVTerm.sup Φ Ψ) = MVTerm.sup (outerSubst σ Φ) (outerSubst σ Ψ) := rfl

@[simp] theorem outerSubst_equiv (σ : EventForm → ModalForm) (Φ Ψ : ModalForm) :
    outerSubst σ (MVTerm.equiv Φ Ψ) = MVTerm.equiv (outerSubst σ Φ) (outerSubst σ Ψ) := rfl

@[simp] theorem outerSubst_id (Φ : ModalForm) : outerSubst P Φ = Φ := by
  induction Φ with
  | var _ => rfl
  | zero => rfl
  | neg _ ih => exact congrArg MVTerm.neg ih
  | add _ _ ih1 ih2 => exact congrArg₂ MVTerm.add ih1 ih2

theorem outerSubst_comp (σ₁ σ₂ : EventForm → ModalForm) (Φ : ModalForm) :
    outerSubst σ₁ (outerSubst σ₂ Φ) = outerSubst (fun φ ↦ outerSubst σ₁ (σ₂ φ)) Φ := by
  induction Φ with
  | var _ => rfl
  | zero => rfl
  | neg _ ih => exact congrArg MVTerm.neg ih
  | add _ _ ih1 ih2 => exact congrArg₂ MVTerm.add ih1 ih2

private lemma modalEvents_mul (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.mul Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  have hm : MVTerm.mul Φ Ψ = .neg (.add (.neg Φ) (.neg Ψ)) := rfl
  rw [hm, modalEvents_neg, modalEvents_add, modalEvents_neg, modalEvents_neg]

private lemma modalEvents_one : modalEvents (.one : ModalForm) = ∅ := by
  rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero]

private lemma modalEvents_imp (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.imp Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  rw [MVTerm.imp_def, modalEvents_add, modalEvents_neg]

private lemma modalEvents_equiv (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.equiv Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  rw [MVTerm.equiv_def, modalEvents_mul, modalEvents_imp, modalEvents_imp, Finset.union_comm
    (modalEvents Ψ), Finset.union_self]

private lemma modalEvents_sup (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.sup Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  have hs : MVTerm.sup Φ Ψ = .add (.neg (.add (.neg Φ) Ψ)) Ψ := rfl
  rw [hs, modalEvents_add, modalEvents_neg, modalEvents_add, modalEvents_neg, Finset.union_assoc,
    Finset.union_self]

private lemma modalVars_neg (Φ : ModalForm) : modalVars (.neg Φ) = modalVars Φ := by
  change (modalEvents (.neg Φ)).biUnion eventVars = (modalEvents Φ).biUnion eventVars
  rw [modalEvents_neg]

private lemma modalVars_add (Φ Ψ : ModalForm) :
    modalVars (.add Φ Ψ) = modalVars Φ ∪ modalVars Ψ := by
  change (modalEvents (.add Φ Ψ)).biUnion eventVars =
    (modalEvents Φ).biUnion eventVars ∪ (modalEvents Ψ).biUnion eventVars
  rw [modalEvents_add, Finset.union_biUnion]

private lemma modalVars_imp (Φ Ψ : ModalForm) :
    modalVars (MVTerm.imp Φ Ψ) = modalVars Φ ∪ modalVars Ψ := by
  rw [MVTerm.imp_def, modalVars_add, modalVars_neg]

private lemma modalVars_mul (Φ Ψ : ModalForm) :
    modalVars (MVTerm.mul Φ Ψ) = modalVars Φ ∪ modalVars Ψ := by
  have hm : MVTerm.mul Φ Ψ = .neg (.add (.neg Φ) (.neg Ψ)) := rfl
  rw [hm, modalVars_neg, modalVars_add, modalVars_neg, modalVars_neg]

private lemma modalVars_equiv (Φ Ψ : ModalForm) :
    modalVars (MVTerm.equiv Φ Ψ) = modalVars Φ ∪ modalVars Ψ := by
  rw [MVTerm.equiv_def, modalVars_mul, modalVars_imp, modalVars_imp, Finset.union_comm
    (modalVars Ψ), Finset.union_self]

private lemma modalVars_p (φ : EventForm) : modalVars (P φ) = eventVars φ := by
  change (modalEvents (P φ)).biUnion eventVars = eventVars φ
  rw [modalEvents_p, Finset.singleton_biUnion]

private lemma modalVars_sup (Φ Ψ : ModalForm) :
    modalVars (MVTerm.sup Φ Ψ) = modalVars Φ ∪ modalVars Ψ := by
  have hs : MVTerm.sup Φ Ψ = .add (.neg (.add (.neg Φ) Ψ)) Ψ := rfl
  rw [hs, modalVars_add, modalVars_neg, modalVars_add, modalVars_neg, Finset.union_assoc,
    Finset.union_self]

private lemma eventVars_var (k : ℕ) : eventVars (.var k) = {k} := by
  change ([k] : List ℕ).toFinset = {k}
  simp

/-- Failure of unrestricted structurality under outer maps `σ : EventForm → ModalForm`:
`⊢_FP (P(x ∨ ¬x))² ↔ (¬P(x ∨ ¬x))² ∨ (P(x ∨ ¬x))²` holds, yet substituting `P(x ∨ ¬x) ↦ P(y)`
yields an invalid equivalence. -/
theorem remarkProbsub :
    let x : EventForm := .var 0
    let y : EventForm := .var 1
    let ex : EventForm := MVTerm.sup x (.neg x)
    let Φ : ModalForm := MVTerm.mul (P ex) (P ex)
    let Ψ : ModalForm := MVTerm.sup (MVTerm.mul (.neg (P ex)) (.neg (P ex))) Φ
    let σ : EventForm → ModalForm := fun φ ↦ if φ = ex then P y else P φ
    FP.Provable (MVTerm.equiv Φ Ψ) ∧
      ¬ FP.Provable (MVTerm.equiv (outerSubst σ Φ) (outerSubst σ Ψ)) := by
  classical
  intro x y ex Φ Ψ σ
  refine ⟨?_, ?_⟩
  · have hder : FP.Derivable {(.one : ModalForm)} (MVTerm.equiv Φ Ψ) →
        FP.Provable (MVTerm.equiv Φ Ψ) := fun hd ↦
      hd.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸
        FP.Provable.ofLuk LukasiewiczLogic.derivable_one
    apply hder
    have hws_eq : modalVars (.one : ModalForm) ∪ modalVars (MVTerm.equiv Φ Ψ) = {0} := by
      have h1 : modalVars (.one : ModalForm) = ∅ := by
        change (modalEvents (.one : ModalForm)).biUnion eventVars = ∅
        rw [modalEvents_one, Finset.biUnion_empty]
      have hm_eq : modalVars (MVTerm.equiv Φ Ψ) = eventVars ex := by
        simp only [Φ, Ψ, modalVars_equiv, modalVars_sup, modalVars_mul, modalVars_neg,
          modalVars_p, Finset.union_self]
      have hevx : eventVars ex = {0} := by
        have hsup : ex = .add (.neg (.add (.neg (.var 0)) (.neg (.var 0)))) (.neg (.var 0)) := rfl
        rw [hsup]
        simp only [eventVars_add, eventVars_neg, eventVars_var, Finset.union_self]
      rw [h1, Finset.empty_union, hm_eq, hevx]
    have hws : ∀ k ∈ modalVars (.one : ModalForm) ∪ modalVars (MVTerm.equiv Φ Ψ),
        k ∈ ([0] : List ℕ) := by
      rw [hws_eq]
      exact fun k hk ↦ List.mem_singleton.mpr (Finset.mem_singleton.mp hk)
    rw [thmCompl2_of_subset .one (MVTerm.equiv Φ Ψ) (ws := [0]) hws]
    intro s _
    have hs_ge : (1 / 2 : ℝ) ≤ (s (freeOfEvent [0] ex) : ℝ) := by
      have hm : (fun _ : Fin 1 ↦ ((s (freeOfEvent [0] ex) : unitInterval) : ℝ)) ∈
          coherentSet (fun _ : Fin 1 ↦ freeOfEvent [0] ex) :=
        ((thmCoheGeo (fun _ : Fin 1 ↦ freeOfEvent [0] ex)).2.2 _).mp
          ((thmMund1 (fun _ : Fin 1 ↦ freeOfEvent [0] ex) _).mpr ⟨s, fun _ ↦ rfl⟩)
      change (fun _ : Fin 1 ↦ ((s (freeOfEvent [0] ex) : unitInterval) : ℝ)) ∈
        convexHull ℝ (Set.range (tupleEvalCube (fun _ : Fin 1 ↦ freeOfEvent [0] ex))) at hm
      have hsub : Set.range (tupleEvalCube (fun _ : Fin 1 ↦ freeOfEvent [0] ex)) ⊆
          {p : Fin 1 → ℝ | 1 / 2 ≤ p 0} := by
        rintro _ ⟨v, rfl⟩
        have hv0 : varInFree [0] 0 = MVAlgebra.FreeMVAlgebra.var (0 : Fin 1) := rfl
        have hfe : freeOfEvent [0] ex =
            MVAlgebra.mvSup (MVAlgebra.FreeMVAlgebra.var (0 : Fin 1))
              (MVAlgebra.mvNeg (MVAlgebra.FreeMVAlgebra.var (0 : Fin 1))) := by
          change (MVTerm.sup (.var 0) (.neg (.var 0))).eval (varInFree [0]) = _
          rw [MVTerm.eval_sup, MVTerm.eval_neg, MVTerm.eval_var, hv0]
        have heval : (MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent [0] ex) v : ℝ) =
            max ((v 0 : ℝ)) (1 - (v 0 : ℝ)) := by
          rw [hfe, MVAlgebra.FreeMVAlgebra.evalCube_mvSup,
            MVAlgebra.FreeMVAlgebra.evalCube_mvNeg, MVAlgebra.FreeMVAlgebra.evalCube_var,
            coe_mvSup_icc, coe_mvNeg_icc]
        change (1 / 2 : ℝ) ≤ (MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent [0] ex) v : ℝ)
        rw [heval]
        linarith [le_max_left (v 0 : ℝ) (1 - (v 0 : ℝ)),
          le_max_right (v 0 : ℝ) (1 - (v 0 : ℝ))]
      have hconv : Convex ℝ {p : Fin 1 → ℝ | 1 / 2 ≤ p 0} := fun p hp q hq a b ha hb _ ↦ by
        change 1 / 2 ≤ a * p 0 + b * q 0
        have hp' : (1 / 2 : ℝ) ≤ p 0 := hp
        have hq' : (1 / 2 : ℝ) ≤ q 0 := hq
        nlinarith
      exact convexHull_min hsub hconv hm
    change (MVTerm.equiv Φ Ψ).eval (fun φ ↦ s (freeOfEvent [0] φ)) = MVAlgebra.mvOne
    rw [MVTerm.eval_equiv_eq_one_iff]
    change (MVTerm.mul (P ex) (P ex)).eval (fun φ ↦ s (freeOfEvent [0] φ)) =
      (MVTerm.sup (MVTerm.mul (.neg (P ex)) (.neg (P ex)))
        (MVTerm.mul (P ex) (P ex))).eval (fun φ ↦ s (freeOfEvent [0] φ))
    rw [MVTerm.eval_sup, MVTerm.eval_mul, MVTerm.eval_mul, MVTerm.eval_neg, P_def,
      MVTerm.eval_var]
    apply Subtype.ext
    rw [coe_mvSup_icc, coe_mvMul_icc, coe_mvMul_icc, coe_mvNeg_icc]
    have h1 : (1 - (s (freeOfEvent [0] ex) : ℝ)) ≤ (s (freeOfEvent [0] ex) : ℝ) := by linarith
    exact (sup_eq_right.mpr (max_le_max (by linarith) le_rfl)).symm
  · intro hthm
    let s : MVState (MVAlgebra.FreeMVAlgebra (Fin [1].length)) :=
      GroupState.ofMVHom (MVAlgebra.FreeMVAlgebra.lift (fun _ ↦ MVAlgebra.mvZero))
    have h1 := FP.Provable.evalGroupState_eq_one hthm [1] s
    have hzero : s (freeOfEvent [1] y) = MVAlgebra.mvZero := by
      have hv1 : varInFree [1] 1 = MVAlgebra.FreeMVAlgebra.var (0 : Fin 1) := rfl
      change (MVAlgebra.FreeMVAlgebra.lift (fun _ ↦ MVAlgebra.mvZero))
        ((MVTerm.var 1).eval (varInFree [1])) = MVAlgebra.mvZero
      rw [MVTerm.eval_var, hv1, MVAlgebra.FreeMVAlgebra.lift_var]
    have hsσ : σ ex = P y := by dsimp only [σ]; simp only [↓reduceIte]
    change (outerSubst σ (MVTerm.equiv Φ Ψ)).eval (fun φ ↦ s (freeOfEvent [1] φ)) =
      MVAlgebra.mvOne at h1
    rw [outerSubst_equiv, MVTerm.eval_equiv_eq_one_iff] at h1
    change (outerSubst σ (MVTerm.mul (P ex) (P ex))).eval (fun φ ↦ s (freeOfEvent [1] φ)) =
      (outerSubst σ (.sup (MVTerm.mul (.neg (P ex)) (.neg (P ex)))
        (MVTerm.mul (P ex) (P ex)))).eval (fun φ ↦ s (freeOfEvent [1] φ)) at h1
    rw [outerSubst_mul, outerSubst_sup, outerSubst_mul, outerSubst_neg, outerSubst_p, hsσ,
      MVTerm.eval_sup, MVTerm.eval_mul, MVTerm.eval_mul, MVTerm.eval_neg, P_def,
      MVTerm.eval_var, hzero, ← MVAlgebra.mvOne_def, MVAlgebra.mvMul_zero, MVAlgebra.mvMul_one,
      MVAlgebra.mvSup_comm MVAlgebra.mvOne _,
      MVAlgebra.mvSup_eq_right_of_mvLe (MVAlgebra.mvLe_one _)] at h1
    exact absurd (congrArg Subtype.val h1) (by norm_num [coe_mvZero_icc, coe_mvOne_icc])

/-- A map `σ : EventForm → ModalForm` is a *probabilistic substitution* on `E : Finset EventForm`
if for all `Φ, Ψ` over atomic events `E`, `⊢_FP Φ ↔ Ψ` implies `⊢_FP σ(Φ) ↔ σ(Ψ)`. -/
def IsProbSubstitution (E : Finset EventForm) (σ : EventForm → ModalForm) : Prop :=
  ∀ Φ Ψ : ModalForm, modalEvents Φ ⊆ E → modalEvents Ψ ⊆ E →
    FP.Provable (MVTerm.equiv Φ Ψ) →
      FP.Provable (MVTerm.equiv (outerSubst σ Φ) (outerSubst σ Ψ))

/-- Definitional unfolding of `IsProbSubstitution`. -/
theorem isProbSubstitution_def (E : Finset EventForm) (σ : EventForm → ModalForm) :
    IsProbSubstitution E σ = (∀ Φ Ψ : ModalForm, modalEvents Φ ⊆ E → modalEvents Ψ ⊆ E →
      FP.Provable (MVTerm.equiv Φ Ψ) →
        FP.Provable (MVTerm.equiv (outerSubst σ Φ) (outerSubst σ Ψ))) := rfl

theorem isProbSubstitution_id (E : Finset EventForm) : IsProbSubstitution E P := by
  intro Φ Ψ _ _ h
  simpa [outerSubst_id] using h

theorem isProbSubstitution_mono {E₁ E₂ : Finset EventForm} (hsub : E₁ ⊆ E₂)
    {σ : EventForm → ModalForm} (hσ : IsProbSubstitution E₂ σ) : IsProbSubstitution E₁ σ :=
  fun Φ Ψ hΦ hΨ h ↦ hσ Φ Ψ (hΦ.trans hsub) (hΨ.trans hsub) h

theorem modalEvents_outerSubst_subset {E F : Finset EventForm} {σ : EventForm → ModalForm}
    (hσ : ∀ φ ∈ E, modalEvents (σ φ) ⊆ F) {Φ : ModalForm} (hΦ : modalEvents Φ ⊆ E) :
    modalEvents (outerSubst σ Φ) ⊆ F := by
  induction Φ with
  | var φ =>
    rw [← P_def, outerSubst_p]
    exact hσ φ (hΦ (by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _))
  | zero => simp [outerSubst_zero]
  | neg _ ih => exact ih (by simpa using hΦ)
  | add _ _ ih1 ih2 =>
    rw [outerSubst_add, modalEvents_add]
    rw [modalEvents_add, Finset.union_subset_iff] at hΦ
    exact Finset.union_subset (ih1 hΦ.1) (ih2 hΦ.2)

theorem isProbSubstitution_comp {E F : Finset EventForm} {σ₁ σ₂ : EventForm → ModalForm}
    (hσ₁ : IsProbSubstitution E σ₁) (hσ₂ : IsProbSubstitution F σ₂)
    (himg : ∀ φ ∈ E, modalEvents (σ₁ φ) ⊆ F) :
    IsProbSubstitution E (fun φ ↦ outerSubst σ₂ (σ₁ φ)) := by
  intro Φ Ψ hΦ hΨ h
  have h1 := hσ₁ Φ Ψ hΦ hΨ h
  have h2 := hσ₂ (outerSubst σ₁ Φ) (outerSubst σ₁ Ψ)
    (modalEvents_outerSubst_subset himg hΦ) (modalEvents_outerSubst_subset himg hΨ) h1
  simpa only [outerSubst_comp] using h2

/-- Example witness of a genuine `IsProbSubstitution`: uniform inner substitution `φ ↦ P(φ.bind ρ)`
is always a probabilistic substitution (`⊢_FP` preserves inner Łukasiewicz substitutions). -/
theorem isProbSubstitution_innerSubst (E : Finset EventForm) (ρ : ℕ → EventForm) :
    IsProbSubstitution E (fun φ ↦ P (φ.bind ρ)) := by
  intro Φ Ψ _ _ h
  refine (thmCompl2_theorem _).mpr fun s ↦ ?_
  let vs' := sortedVars (modalVars (MVTerm.equiv (outerSubst (fun φ ↦ P (φ.bind ρ)) Φ)
    (outerSubst (fun φ ↦ P (φ.bind ρ)) Ψ)))
  let vs := sortedVars (modalVars (MVTerm.equiv Φ Ψ))
  let hom : MVHom (MVAlgebra.FreeMVAlgebra (Fin vs.length))
      (MVAlgebra.FreeMVAlgebra (Fin vs'.length)) :=
    MVAlgebra.FreeMVAlgebra.lift fun i ↦ (ρ (vs.get i)).eval (varInFree vs')
  let s0 : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) := s.compMVHom hom
  have h0 : evalMVState vs s0 (MVTerm.equiv Φ Ψ) = MVAlgebra.mvOne :=
    (thmCompl2_theorem (MVTerm.equiv Φ Ψ)).mp h s0
  have hev_free (φ : EventForm) (hφ : ∀ k ∈ eventVars φ, k ∈ vs) :
      hom (freeOfEvent vs φ) = freeOfEvent vs' (φ.bind ρ) := by
    induction φ with
    | var k =>
      have hk : k ∈ vs := hφ k (mem_eventVars_var k)
      have hv_in : varInFree vs k =
          MVAlgebra.FreeMVAlgebra.var ⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr hk⟩ := by
        change (if h' : k ∈ vs then _ else _) = _
        simp only [hk, ↓reduceDIte]
      change hom ((MVTerm.var k).eval (varInFree vs)) = (ρ k).eval (varInFree vs')
      rw [MVTerm.eval_var, hv_in]
      simp only [hom, MVAlgebra.FreeMVAlgebra.lift_var, List.get_eq_getElem, List.getElem_idxOf]
    | zero =>
      change hom MVAlgebra.mvZero = MVAlgebra.mvZero
      exact hom.map_mvZero
    | neg ψ ih =>
      rw [freeOfEvent_neg, hom.map_mvNeg, ih (by simpa [eventVars_neg] using hφ)]
      rfl
    | add a b iha ihb =>
      rw [freeOfEvent_add, hom.map_mvAdd,
        iha fun k hk ↦ hφ k (by simp [eventVars_add, hk]),
        ihb fun k hk ↦ hφ k (by simp [eventVars_add, hk])]
      rfl
  have hev_mod (X : ModalForm) (hX : ∀ k ∈ modalVars X, k ∈ vs) :
      (outerSubst (fun φ ↦ P (φ.bind ρ)) X).eval (fun φ ↦ s (freeOfEvent vs' φ)) =
        X.eval (fun φ ↦ s0 (freeOfEvent vs φ)) := by
    induction X with
    | var φ =>
      rw [MVTerm.eval_var, ← P_def, outerSubst_p, P_def, MVTerm.eval_var]
      change s (freeOfEvent vs' (φ.bind ρ)) = s (hom (freeOfEvent vs φ))
      rw [hev_free φ fun k hk ↦ hX k (Finset.mem_biUnion.mpr
        ⟨φ, by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _, hk⟩)]
    | zero => rfl
    | neg _ ih =>
      rw [outerSubst_neg, MVTerm.eval_neg, MVTerm.eval_neg]
      congr 1; exact ih fun k hk ↦ hX k (by rwa [modalVars_neg])
    | add _ _ ih1 ih2 =>
      rw [outerSubst_add, MVTerm.eval_add, MVTerm.eval_add]
      rw [modalVars_add] at hX
      rw [ih1 fun k hk ↦ hX k (Finset.mem_union_left _ hk),
        ih2 fun k hk ↦ hX k (Finset.mem_union_right _ hk)]
  have heqv : ∀ k ∈ modalVars (MVTerm.equiv Φ Ψ), k ∈ vs := fun _ hk ↦ mem_sortedVars.mpr hk
  rw [modalVars_equiv] at heqv
  change (MVTerm.equiv (outerSubst (fun φ ↦ P (φ.bind ρ)) Φ)
    (outerSubst (fun φ ↦ P (φ.bind ρ)) Ψ)).eval (fun φ ↦ s (freeOfEvent vs' φ)) = MVAlgebra.mvOne
  change (MVTerm.equiv Φ Ψ).eval (fun φ ↦ s0 (freeOfEvent vs φ)) = MVAlgebra.mvOne at h0
  rw [MVTerm.eval_equiv_eq_one_iff] at h0 ⊢
  rw [hev_mod Φ fun k hk ↦ heqv k (Finset.mem_union_left _ hk),
    hev_mod Ψ fun k hk ↦ heqv k (Finset.mem_union_right _ hk), h0]

end TranslationAndSubstitutions

section LocalReductionAndConsequences

/-- Local reduction of `FP(Ł, Ł)` entailment `Φ ⊢_FP Ψ` to Łukasiewicz entailment
`(χ_ℰ, Φ• ⊢_Ł Ψ•)`, oneset inclusion `𝒞_ℰ ∩ O(Φ•) ⊆ O(Ψ•)`, and quasiequational validity across
all MV-algebras `A : Type u`. -/
theorem thmRed1.{u} (Φ Ψ : ModalForm) {vs : List ℕ} {es : List EventForm}
    (hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs)
    (hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es)
    {χ : MVTerm (Fin es.length)}
    (hχ : χ.oneset = coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))) :
    let Φb := translateBulletFin es Φ
    let Ψb := translateBulletFin es Ψ
    (FP.Derivable {Φ} Ψ ↔ LukasiewiczLogic.Derivable {χ, Φb} Ψb) ∧
    (LukasiewiczLogic.Derivable {χ, Φb} Ψb ↔
      coherentSetCube (fun i ↦ freeOfEvent vs (es.get i)) ∩ Φb.oneset ⊆ Ψb.oneset) ∧
    (LukasiewiczLogic.Derivable {χ, Φb} Ψb ↔
      ∀ (A : Type u) [MVAlgebra A] (v : Fin es.length → A),
        χ.eval v = MVAlgebra.mvOne → Φb.eval v = MVAlgebra.mvOne →
          Ψb.eval v = MVAlgebra.mvOne) := by
  intro Φb Ψb
  let f : Fin es.length → MVAlgebra.FreeMVAlgebra (Fin vs.length) :=
    fun i ↦ freeOfEvent vs (es.get i)
  have hctx : ({χ, Φb} : Set (MVTerm (Fin es.length))) =
      ↑({χ, Φb} : Finset (MVTerm (Fin es.length))) := by
    simp [Finset.coe_insert, Finset.coe_singleton]
  have h23 : LukasiewiczLogic.Derivable {χ, Φb} Ψb ↔
      coherentSetCube f ∩ Φb.oneset ⊆ Ψb.oneset := by
    rw [hctx, LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one]
    constructor
    · intro h v ⟨hvC, hvΦ⟩
      have hvχ : χ.eval v = MVAlgebra.mvOne := by
        change v ∈ χ.oneset; rw [hχ]; exact hvC
      exact h v fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hψ'
        · exact hvχ
        · rw [Finset.mem_singleton.mp hψ']; exact hvΦ
    · intro h v hv
      have hvχ : χ.eval v = MVAlgebra.mvOne := hv χ (Finset.mem_insert_self _ _)
      have hvΦ : Φb.eval v = MVAlgebra.mvOne :=
        hv Φb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hvC : v ∈ coherentSetCube f := by
        rw [← hχ]; exact hvχ
      exact h ⟨hvC, hvΦ⟩
  have hbook (β : Fin es.length → unitInterval) :
      (bookEval es rfl β Φ = MVAlgebra.mvOne ↔ β ∈ Φb.oneset) ∧
      (bookEval es rfl β Ψ = MVAlgebra.mvOne ↔ β ∈ Ψb.oneset) := by
    have hev (X : ModalForm) (hX : ∀ φ ∈ modalEvents X, φ ∈ es) :
        bookEval es rfl β X = (translateBulletFin es X).eval β := by
      rw [eval_translateBulletFin es β X hX]; rfl
    exact ⟨by rw [hev Φ fun φ hφ ↦ hes φ (Finset.mem_union_left _ hφ)]; rfl,
      by rw [hev Ψ fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ)]; rfl⟩
  have h13 : FP.Derivable {Φ} Ψ ↔ coherentSetCube f ∩ Φb.oneset ⊆ Ψb.oneset := by
    have hcb := corComplCoherBooks Φ Ψ hvs hes
    dsimp only at hcb
    rw [hcb]
    constructor
    · intro h β ⟨hβC, hβΦ⟩
      exact (hbook β).2.mp (h β hβC ((hbook β).1.mpr hβΦ))
    · intro h β hβC hβΦ
      exact (hbook β).2.mpr (h ⟨hβC, (hbook β).1.mp hβΦ⟩)
  have h24 : LukasiewiczLogic.Derivable {χ, Φb} Ψb ↔
      ∀ (A : Type u) [MVAlgebra A] (v : Fin es.length → A),
        χ.eval v = MVAlgebra.mvOne → Φb.eval v = MVAlgebra.mvOne → Ψb.eval v = MVAlgebra.mvOne := by
    rw [hctx, LukasiewiczLogic.derivable_finset_iff_forall_mvAlgebra.{u}]
    constructor
    · intro h A _ v hχv hΦv
      exact h A v fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with rfl | hψ'
        · exact hχv
        · rw [Finset.mem_singleton.mp hψ']; exact hΦv
    · intro h A _ v hv
      exact h A v (hv χ (Finset.mem_insert_self _ _))
        (hv Φb (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact ⟨h13.trans h23.symm, h23, h24⟩

/-- Event-variable (`EventForm`) formulation of the local reduction equivalence using
`translateBullet`. -/
theorem thmRed1_eventForm.{u} (Φ Ψ : ModalForm) {vs : List ℕ} {es : List EventForm}
    (hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs)
    (hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es)
    (hnd : es.Nodup) {χ : MVTerm (Fin es.length)}
    (hχ : χ.oneset = coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))) :
    (FP.Derivable {Φ} Ψ ↔
      LukasiewiczLogic.Derivable {χ.map es.get, translateBullet Φ} (translateBullet Ψ)) ∧
    (LukasiewiczLogic.Derivable {χ.map es.get, translateBullet Φ} (translateBullet Ψ) ↔
      ∀ (A : Type u) [MVAlgebra A] (v : EventForm → A),
        (χ.map es.get).eval v = MVAlgebra.mvOne →
          (translateBullet Φ).eval v = MVAlgebra.mvOne →
          (translateBullet Ψ).eval v = MVAlgebra.mvOne) := by
  have hbase := thmRed1.{0} Φ Ψ hvs hes hχ
  dsimp only at hbase
  have hΦm : (translateBulletFin es Φ).map es.get = translateBullet Φ :=
    map_get_translateBulletFin es Φ fun φ hφ ↦ hes φ (Finset.mem_union_left _ hφ)
  have hΨm : (translateBulletFin es Ψ).map es.get = translateBullet Ψ :=
    map_get_translateBulletFin es Ψ fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ)
  have hfin : ({χ.map es.get, translateBullet Φ} : Set (MVTerm EventForm)) =
      ↑({χ.map es.get, translateBullet Φ} : Finset (MVTerm EventForm)) := by
    simp [Finset.coe_insert, Finset.coe_singleton]
  have hset : ({χ, translateBulletFin es Φ} : Set (MVTerm (Fin es.length))) =
      ↑({χ, translateBulletFin es Φ} : Finset (MVTerm (Fin es.length))) := by
    simp [Finset.coe_insert, Finset.coe_singleton]
  have hder_eq : LukasiewiczLogic.Derivable {χ.map es.get, translateBullet Φ} (translateBullet Ψ) ↔
      LukasiewiczLogic.Derivable {χ, translateBulletFin es Φ} (translateBulletFin es Ψ) := by
    rw [hfin, hset, LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one,
      LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one]
    constructor
    · intro h v hv
      let v' : EventForm → unitInterval := fun φ ↦
        if hmem : φ ∈ es then v ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr hmem⟩
        else MVAlgebra.mvZero
      have hv'_get : (fun i : Fin es.length ↦ v' (es.get i)) = v := by
        funext i
        have hi : es.get i ∈ es := List.get_mem _ _
        simp only [v', hi, ↓reduceDIte]
        have hidx : List.idxOf (es.get i) es = i.1 := by
          rw [List.get_eq_getElem]; exact hnd.idxOf_getElem i.1 i.2
        exact congrArg v
          (Fin.ext (a := ⟨List.idxOf (es.get i) es, List.idxOf_lt_length_iff.mpr hi⟩)
            (b := i) hidx)
      have hres := h v' fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with hψ_eq | hψ'
        · rw [hψ_eq, MVTerm.eval_map]
          change MVTerm.eval (fun i ↦ v' (es.get i)) χ = _
          rw [hv'_get]
          exact hv χ (Finset.mem_insert_self _ _)
        · rw [Finset.mem_singleton.mp hψ', ← hΦm, MVTerm.eval_map]
          change MVTerm.eval (fun i ↦ v' (es.get i)) (translateBulletFin es Φ) = _
          rw [hv'_get]
          exact hv (translateBulletFin es Φ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [← hΨm, MVTerm.eval_map] at hres
      change MVTerm.eval (fun i ↦ v' (es.get i)) (translateBulletFin es Ψ) = _ at hres
      rwa [hv'_get] at hres
    · intro h v hv
      have hres := h (v ∘ es.get) fun ψ hψ ↦ by
        rcases Finset.mem_insert.mp hψ with hψ_eq | hψ'
        · rw [hψ_eq]
          have hm := hv (MVTerm.map es.get χ) (Finset.mem_insert_self _ _)
          rwa [MVTerm.eval_map] at hm
        · rw [Finset.mem_singleton.mp hψ']
          have hm := hv (translateBullet Φ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rwa [← hΦm, MVTerm.eval_map] at hm
      rwa [← hΨm, MVTerm.eval_map]
  refine ⟨hbase.1.trans hder_eq.symm, ?_⟩
  rw [hfin, LukasiewiczLogic.derivable_finset_iff_forall_mvAlgebra.{u}]
  constructor
  · intro h A _ v hχv hΦv
    exact h A v fun ψ hψ ↦ by
      rcases Finset.mem_insert.mp hψ with rfl | hψ'
      · exact hχv
      · rw [Finset.mem_singleton.mp hψ']; exact hΦv
  · intro h A _ v hv
    exact h A v (hv (χ.map es.get) (Finset.mem_insert_self _ _))
      (hv (translateBullet Φ) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Algorithmic reduction of `Φ ⊢_FP Ψ` to `LukasiewiczLogic.decideLukDerivable` given any
defining formula `χ` of `𝒞_ℰ`. -/
theorem decideLukDerivable_eq_true_iff_fpDerivable (Φ Ψ : ModalForm) {vs : List ℕ}
    {es : List EventForm} (hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs)
    (hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es)
    {χ : MVTerm (Fin es.length)}
    (hχ : χ.oneset = coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))) :
    LukasiewiczLogic.decideLukDerivable [χ, translateBulletFin es Φ] (translateBulletFin es Ψ) =
      true ↔ FP.Derivable {Φ} Ψ := by
  have hdec := LukasiewiczLogic.decideLukDerivable_eq_true_iff
    [χ, translateBulletFin es Φ] (translateBulletFin es Ψ)
  have hctx : ({ψ | ψ ∈ [χ, translateBulletFin es Φ]} : Set (MVTerm (Fin es.length))) =
      {χ, translateBulletFin es Φ} := by
    ext ψ; simp
  rw [hctx] at hdec
  exact hdec.trans (thmRed1.{0} Φ Ψ hvs hes hχ).1.symm

/-- Computable deduplicated list of inner Łukasiewicz variables occurring in `Φ`. -/
def modalVarList (Φ : ModalForm) : List ℕ :=
  ((modalEventsRaw Φ).flatMap eventVarList).dedup

/-- Definitional unfolding of `modalVarList`. -/
theorem modalVarList_def (Φ : ModalForm) :
    modalVarList Φ = ((modalEventsRaw Φ).flatMap eventVarList).dedup := rfl

/-- Membership in `modalVarList Φ` coincides with `modalVars Φ`. -/
@[simp] theorem mem_modalVarList_iff {Φ : ModalForm} {x : ℕ} :
    x ∈ modalVarList Φ ↔ x ∈ modalVars Φ := by
  rw [modalVarList_def]
  change x ∈ ((modalEventsRaw Φ).flatMap eventVarList).dedup ↔
    x ∈ ((modalEventsRaw Φ).toFinset).biUnion (fun φ ↦ (eventVarList φ).toFinset)
  simp [List.mem_dedup, List.mem_flatMap, Finset.mem_biUnion, List.mem_toFinset]

private lemma mem_modalEventsList_iff {Φ : ModalForm} {φ : EventForm} :
    φ ∈ modalEventsList Φ ↔ φ ∈ modalEvents Φ := by
  change φ ∈ (modalEventsRaw Φ).dedup ↔ φ ∈ (modalEventsRaw Φ).toFinset
  simp [List.mem_dedup, List.mem_toFinset]

/-- Computable decision procedure for single-premise `FP(Ł, Ł)` derivability `Φ ⊢_FP Ψ`. -/
def decideFPDerivable (Φ Ψ : ModalForm) : Bool :=
  let vs := (modalVarList Φ ++ modalVarList Ψ).dedup
  let es := (modalEventsList Φ ++ modalEventsList Ψ).dedup
  LukasiewiczLogic.decideLukDerivable
    [computeChi vs es, translateBulletFin es Φ] (translateBulletFin es Ψ)

/-- Definitional unfolding of `decideFPDerivable`. -/
theorem decideFPDerivable_def (Φ Ψ : ModalForm) :
    decideFPDerivable Φ Ψ =
      let vs := (modalVarList Φ ++ modalVarList Ψ).dedup
      let es := (modalEventsList Φ ++ modalEventsList Ψ).dedup
      LukasiewiczLogic.decideLukDerivable
        [computeChi vs es, translateBulletFin es Φ] (translateBulletFin es Ψ) := rfl

/-- Computable decision procedure for `FP(Ł, Ł)` theoremhood `⊢_FP Φ`. -/
def decideFPProvable (Φ : ModalForm) : Bool :=
  decideFPDerivable .one Φ

/-- Definitional unfolding of `decideFPProvable`. -/
theorem decideFPProvable_def (Φ : ModalForm) :
    decideFPProvable Φ = decideFPDerivable .one Φ := rfl

/-- `decideFPDerivable Φ Ψ = true` if and only if `FP.Derivable {Φ} Ψ`. -/
theorem decideFPDerivable_eq_true_iff (Φ Ψ : ModalForm) :
    decideFPDerivable Φ Ψ = true ↔ FP.Derivable {Φ} Ψ := by
  rw [decideFPDerivable_def]
  dsimp only
  let vs := (modalVarList Φ ++ modalVarList Ψ).dedup
  let es := (modalEventsList Φ ++ modalEventsList Ψ).dedup
  have hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs := by
    intro x hx
    simp only [vs, List.mem_dedup, List.mem_append, mem_modalVarList_iff]
    exact Finset.mem_union.mp hx
  have hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es := by
    intro φ hφ
    simp only [es, List.mem_dedup, List.mem_append, mem_modalEventsList_iff]
    exact Finset.mem_union.mp hφ
  exact decideLukDerivable_eq_true_iff_fpDerivable Φ Ψ hvs hes (computeChi_oneset vs es)

/-- `decideFPProvable Φ = true` if and only if `FP.Provable Φ`. -/
theorem decideFPProvable_eq_true_iff (Φ : ModalForm) :
    decideFPProvable Φ = true ↔ FP.Provable Φ := by
  rw [decideFPProvable_def, decideFPDerivable_eq_true_iff, FP.provable_def]
  exact ⟨fun h ↦ h.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸
      FP.Provable.ofLuk LukasiewiczLogic.derivable_one,
    fun h ↦ h.mono (Set.empty_subset _)⟩

/-- Computable `Decidable` instance for single-premise `FP(Ł, Ł)` derivability. -/
instance instDecidableFPDerivable (Φ Ψ : ModalForm) : Decidable (FP.Derivable {Φ} Ψ) :=
  decidable_of_iff (decideFPDerivable Φ Ψ = true) (decideFPDerivable_eq_true_iff Φ Ψ)

/-- Computable `Decidable` instance for `FP(Ł, Ł)` theoremhood. -/
instance instDecidableFPProvable (Φ : ModalForm) : Decidable (FP.Provable Φ) :=
  decidable_of_iff (decideFPProvable Φ = true) (decideFPProvable_eq_true_iff Φ)

/-- Computable `DecidableRel` witness for single-premise `FP(Ł, Ł)` derivability. -/
@[instance_reducible]
def corDecidableFPDerivable : DecidableRel (fun Φ Ψ : ModalForm ↦ FP.Derivable {Φ} Ψ) :=
  instDecidableFPDerivable

private lemma modalEvents_pow_succ (Φ : ModalForm) (n : ℕ) :
    modalEvents (MVTerm.pow Φ (n + 1)) = modalEvents Φ := by
  induction n with
  | zero => rw [MVTerm.pow_one, modalEvents_mul, modalEvents_one, Finset.empty_union]
  | succ n ih => rw [MVTerm.pow_succ, modalEvents_mul, ih, Finset.union_self]

private lemma fp_derivable_pow_of_mem {Γ : Set ModalForm} {Φ : ModalForm} (h : Φ ∈ Γ) (n : ℕ) :
    FP.Derivable Γ (MVTerm.pow Φ n) := by
  induction n with
  | zero => rw [MVTerm.pow_zero]; exact FP.Derivable.ofLuk LukasiewiczLogic.derivable_one
  | succ n ih =>
    have hmul : LukasiewiczLogic.IsTheorem (MVTerm.imp Φ (MVTerm.imp (MVTerm.pow Φ n)
        (MVTerm.pow Φ (n + 1)))) := by
      rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one]
      intro v
      rw [MVTerm.eval_imp, MVTerm.eval_imp, MVTerm.eval_pow, MVTerm.eval_pow,
        ← MVAlgebra.mvLe_iff_mvImp_eq_one, MVAlgebra.mvPow_succ]
      exact MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp.mp
        (by rw [MVAlgebra.mvMul_comm]; exact MVAlgebra.mvLe_refl _)
    exact .mp ih (.mp (.premise h) (FP.Derivable.ofLuk (hmul.mono (Set.empty_subset _))))

/-- Local deduction theorem for `FP(Ł, Ł)`: `Φ ⊢_FP Ψ` if and only if `∃ n ≥ 1, ⊢_FP Φⁿ → Ψ`. -/
theorem fpLocalDeduction (Φ Ψ : ModalForm) :
    FP.Derivable {Φ} Ψ ↔ ∃ n : ℕ, 1 ≤ n ∧ FP.Provable (MVTerm.imp (MVTerm.pow Φ n) Ψ) := by
  constructor
  · intro hder
    let vs := sortedVars (modalVars Φ ∪ modalVars Ψ)
    let es := (modalEvents Φ ∪ modalEvents Ψ).toList
    have hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs := fun _ h ↦ mem_sortedVars.mpr h
    have hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es :=
      fun _ h ↦ Finset.mem_toList.mpr h
    obtain ⟨χ, hχ⟩ := remAlgo (fun i : Fin es.length ↦ freeOfEvent vs (es.get i))
    have hred := (thmRed1.{0} Φ Ψ hvs hes hχ).1.mp hder
    have hins : insert (translateBulletFin es Φ) ({χ} : Set (MVTerm (Fin es.length))) =
        {χ, translateBulletFin es Φ} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
    rw [← hins, LukasiewiczLogic.derivable_insert_iff_exists_pow_imp] at hred
    obtain ⟨n, hn1, hpow⟩ := hred
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn1)
    let Χ : ModalForm := MVTerm.imp (MVTerm.pow Φ (k + 1)) Ψ
    have hme_X : modalEvents Χ = modalEvents Φ ∪ modalEvents Ψ := by
      have himp : modalEvents (MVTerm.imp (MVTerm.pow Φ (k + 1)) Ψ) =
          modalEvents (MVTerm.pow Φ (k + 1)) ∪ modalEvents Ψ := by
        rw [MVTerm.imp_def, modalEvents_add, modalEvents_neg]
      rw [show Χ = MVTerm.imp (MVTerm.pow Φ (k + 1)) Ψ from rfl, himp, modalEvents_pow_succ]
    have hmv_X : modalVars Χ = modalVars Φ ∪ modalVars Ψ := by
      change (modalEvents Χ).biUnion eventVars = _
      rw [hme_X, Finset.union_biUnion]
      rfl
    have hmv_1 : modalVars (.one : ModalForm) = ∅ := by
      change (modalEvents (.one : ModalForm)).biUnion eventVars = ∅
      rw [modalEvents_one, Finset.biUnion_empty]
    have hme_1 : modalEvents (.one : ModalForm) = ∅ := modalEvents_one
    have hvs_1 : ∀ x ∈ modalVars (.one : ModalForm) ∪ modalVars Χ, x ∈ vs := by
      intro x hx; rw [hmv_1, Finset.empty_union, hmv_X] at hx; exact hvs x hx
    have hes_1 : ∀ φ ∈ modalEvents (.one : ModalForm) ∪ modalEvents Χ, φ ∈ es := by
      intro φ hφ; rw [hme_1, Finset.empty_union, hme_X] at hφ; exact hes φ hφ
    have hred_back := (thmRed1.{0} .one Χ hvs_1 hes_1 hχ).1
    have hctx : LukasiewiczLogic.Derivable {χ, translateBulletFin es .one}
        (translateBulletFin es Χ) := by
      have hsub : LukasiewiczLogic.Derivable {χ} (translateBulletFin es Χ) := by
        simpa only [Χ, translateBulletFin_imp, translateBulletFin_pow] using hpow
      exact hsub.mono (Set.subset_insert _ _) |>.mono (by
        intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | h'
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · rw [Set.mem_singleton_iff.mp h']; exact Set.mem_insert _ _)
    have hfp1 : FP.Derivable {(.one : ModalForm)} Χ := hred_back.mpr hctx
    refine ⟨k + 1, hn1, ?_⟩
    exact hfp1.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸
      FP.Provable.ofLuk LukasiewiczLogic.derivable_one
  · rintro ⟨n, _, hthm⟩
    exact .mp (fp_derivable_pow_of_mem (Set.mem_singleton _) n) hthm.derivable

/-- Unconstrained-exponent form of the local deduction theorem (`∃ n : ℕ, ⊢_FP Φⁿ → Ψ`). -/
theorem fpLocalDeduction' (Φ Ψ : ModalForm) :
    FP.Derivable {Φ} Ψ ↔ ∃ n : ℕ, FP.Provable (MVTerm.imp (MVTerm.pow Φ n) Ψ) :=
  ⟨fun h ↦ let ⟨n, _, hn⟩ := (fpLocalDeduction Φ Ψ).mp h; ⟨n, hn⟩,
    fun ⟨n, hthm⟩ ↦ .mp (fp_derivable_pow_of_mem (Set.mem_singleton _) n) hthm.derivable⟩

end LocalReductionAndConsequences

end Papers.arxiv_2303_06963

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import Papers.arxiv_2309_11634.ZFFormulas
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# First-Order ZFC Theory, Language Bridges, and Countable Transitive Models

First-order `zfTheory` and `acSentence` in `Language.setTheory`, language bridges to `Language.set`,
model reflection (`ZFClass.IsZFModel` / `IsZFCModel`), `exists_countable_transitive_isZFCModel`,
and internal combinators for models of `zfTheory` (`conway_dividing.tex`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

universe u w

/-! ### 1. Internal Set-Theoretic Predicates -/

section InternalPredicates
variable {M : Type*} [Language.setTheory.Structure M]

/-- Internal membership relation `x ∈ y` in a `Language.setTheory`-structure `M`. -/
def RelMem (x y : M) : Prop := Structure.RelMap Language.setTheory.memSymb ![x, y]
theorem relMem_iff (x y : M) :
    RelMem x y ↔ Structure.RelMap Language.setTheory.memSymb ![x, y] := by rfl
@[simp] theorem relMem_zfset_iff (x y : ZFSet.{u}) : RelMem x y ↔ x ∈ y := by rfl
@[simp] theorem relMem_classSubstructure_iff {C : Set ZFSet.{u}} (x y : ZFSet.classSubstructure C) :
    RelMem x y ↔ (x : ZFSet.{u}) ∈ (y : ZFSet.{u}) := by rfl
/-- Internal subset relation `x ⊆ y` in `M`. -/
def SubsetM (x y : M) : Prop := ∀ z, RelMem z x → RelMem z y
@[simp] theorem subsetM_iff (x y : M) : SubsetM x y ↔ ∀ z, RelMem z x → RelMem z y := by rfl
/-- Internal empty-set predicate `e = ∅` in `M`. -/
def EmptyM (e : M) : Prop := ∀ z, ¬ RelMem z e
@[simp] theorem emptyM_iff (e : M) : EmptyM e ↔ ∀ z, ¬ RelMem z e := by rfl
/-- Internal unordered-pair predicate `p = {a, b}` in `M`. -/
def UpairM (a b p : M) : Prop := ∀ z, RelMem z p ↔ z = a ∨ z = b
@[simp] theorem upairM_iff (a b p : M) : UpairM a b p ↔ ∀ z, RelMem z p ↔ z = a ∨ z = b := by rfl
/-- Internal singleton predicate `s = {a}` in `M`. -/
def SingM (a s : M) : Prop := ∀ z, RelMem z s ↔ z = a
@[simp] theorem singM_iff (a s : M) : SingM a s ↔ ∀ z, RelMem z s ↔ z = a := by rfl
/-- Internal Kuratowski ordered-pair predicate `p = ⟨a, b⟩` in `M`. -/
def PairM (a b p : M) : Prop := ∃ u v : M, SingM a u ∧ UpairM a b v ∧ UpairM u v p
@[simp] theorem pairM_iff (a b p : M) : PairM a b p ↔ ∃ u v : M, (∀ z, RelMem z u ↔ z = a) ∧
    (∀ z, RelMem z v ↔ z = a ∨ z = b) ∧ (∀ z, RelMem z p ↔ z = u ∨ z = v) := by rfl
theorem pairM_iff_realize (a b p : M) :
    PairM a b p ↔ isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] :=
  (realize_isKuratowskiPairFormula_iff a b p).symm
/-- Internal unary-union predicate `u = ⋃₀ x` in `M`. -/
def SUnionM (x u : M) : Prop := ∀ z, RelMem z u ↔ ∃ y, RelMem y x ∧ RelMem z y
@[simp] theorem sUnionM_iff (x u : M) :
    SUnionM x u ↔ ∀ z, RelMem z u ↔ ∃ y, RelMem y x ∧ RelMem z y := by rfl
/-- Internal binary-union predicate `u = a ∪ b` in `M`. -/
def BinUnionM (a b u : M) : Prop := ∀ z, RelMem z u ↔ RelMem z a ∨ RelMem z b
@[simp] theorem binUnionM_iff (a b u : M) :
    BinUnionM a b u ↔ ∀ z, RelMem z u ↔ RelMem z a ∨ RelMem z b := by rfl
/-- Internal successor predicate `s = a ∪ {a}` in `M`. -/
def SuccM (a s : M) : Prop := ∀ z, RelMem z s ↔ RelMem z a ∨ z = a
@[simp] theorem succM_iff (a s : M) : SuccM a s ↔ ∀ z, RelMem z s ↔ RelMem z a ∨ z = a := by rfl
/-- Internal powerset predicate `p = 𝒫(x)` in `M`. -/
def PowersetM (x p : M) : Prop := ∀ z, RelMem z p ↔ SubsetM z x
@[simp] theorem powersetM_iff (x p : M) :
    PowersetM x p ↔ ∀ z, RelMem z p ↔ ∀ w, RelMem w z → RelMem w x := by rfl
/-- Internal inductive-set predicate in `M`. -/
def IsInductiveM (x : M) : Prop :=
  (∃ e, EmptyM e ∧ RelMem e x) ∧ (∀ y, RelMem y x → ∃ s, SuccM y s ∧ RelMem s x)
@[simp] theorem isInductiveM_iff (x : M) : IsInductiveM x ↔
    (∃ e, (∀ z, ¬ RelMem z e) ∧ RelMem e x) ∧
      (∀ y, RelMem y x → ∃ s, (∀ z, RelMem z s ↔ RelMem z y ∨ z = y) ∧ RelMem s x) := by rfl

end InternalPredicates

/-! ### 2. Language Bridge (`Language.set` ↔ `Language.setTheory`) -/

section LanguageBridge

/-- Language homomorphism mapping `FirstOrder.Language.setTheory` to `FirstOrder.Language.set`. -/
def setTheoryToSet : Language.setTheory →ᴸ Language.set :=
  ⟨fun _ f ↦ Empty.elim f, fun {n} R ↦ match n, R with | 2, .mem => Language.memSymb⟩
theorem setTheoryToSet_def : setTheoryToSet =
    ⟨fun _ f ↦ Empty.elim f, fun {n} R ↦ match n, R with | 2, .mem => Language.memSymb⟩ := by rfl
/-- Language homomorphism mapping `FirstOrder.Language.set` to `FirstOrder.Language.setTheory`. -/
def setToSetTheory : Language.set →ᴸ Language.setTheory :=
  ⟨fun _ f ↦ Empty.elim f, fun {n} R ↦ match n, R with | 2, .mem => Language.setTheory.memSymb⟩
theorem setToSetTheory_def : setToSetTheory = ⟨fun _ f ↦ Empty.elim f,
    fun {n} R ↦ match n, R with | 2, .mem => Language.setTheory.memSymb⟩ := by rfl
@[simp] theorem setToSetTheory_comp_setTheoryToSet :
    setToSetTheory.comp setTheoryToSet = LHom.id Language.setTheory :=
  LHom.funext (funext fun _ ↦ funext fun f ↦ f.elim) (funext fun _ ↦ funext fun R ↦ by cases R; rfl)
@[simp] theorem setTheoryToSet_comp_setToSetTheory :
    setTheoryToSet.comp setToSetTheory = LHom.id Language.set :=
  LHom.funext (funext fun _ ↦ funext fun f ↦ f.elim) (funext fun _ ↦ funext fun R ↦ by cases R; rfl)

private lemma realize_lhom_iff {L₁ L₂ : Language} (f : L₁ →ᴸ L₂)
    (hfn : ∀ {n}, L₁.Functions n → False) {M₁ M₂ : Type*} [L₁.Structure M₁] [L₂.Structure M₂]
    (e : M₁ ≃ M₂) (hrel : ∀ {n} (R : L₁.Relations n) (xs : Fin n → M₁),
      Structure.RelMap (f.onRelation R) (e ∘ xs) ↔ Structure.RelMap R xs)
    {α : Type*} {n : ℕ} (φ : L₁.BoundedFormula α n) (v : α → M₁) (xs : Fin n → M₁) :
    (f.onBoundedFormula φ).Realize (e ∘ v) (e ∘ xs) ↔ φ.Realize v xs := by
  have hterm {k} (t : L₁.Term (α ⊕ Fin k)) (ys : Fin k → M₁) :
      (f.onTerm t).realize (Sum.elim (e ∘ v) (e ∘ ys)) = e (t.realize (Sum.elim v ys)) := by
    cases t with | var x => rcases x with a | i <;> rfl | func g _ => exact (hfn g).elim
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change ((f.onTerm t₁).bdEqual (f.onTerm t₂)).Realize _ _ ↔ (t₁.bdEqual t₂).Realize _ _
    simp only [BoundedFormula.realize_bdEqual, hterm, e.injective.eq_iff]
  | rel R ts =>
    change Structure.RelMap (f.onRelation R) (fun i ↦ (f.onTerm (ts i)).realize _) ↔
      Structure.RelMap R _
    rw [show (fun i ↦ (f.onTerm (ts i)).realize (Sum.elim (e ∘ v) (e ∘ xs))) = e ∘ fun i ↦
        (ts i).realize (Sum.elim v xs) from funext fun i ↦ hterm _ _, hrel]
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih =>
    change (∀ b : M₂, (f.onBoundedFormula _).Realize _ (Fin.snoc (e ∘ xs) b)) ↔
      ∀ a : M₁, BoundedFormula.Realize _ v (Fin.snoc xs a)
    refine ⟨fun h b ↦ (ih (Fin.snoc xs b)).1 (Fin.comp_snoc e xs b ▸ h (e b)), fun h b ↦ ?_⟩
    simpa [Fin.comp_snoc] using (ih (Fin.snoc xs (e.symm b))).2 (h (e.symm b))

private def classEquivSubstructure (M : ZFClass.{u}) :
    M ≃ ZFSet.classSubstructure (M : Set ZFSet.{u}) :=
  ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Realizing `setToSetTheory.onBoundedFormula φ` in `ZFSet.classSubstructure M` matches `M`. -/
theorem realize_setToSetTheory_classSubstructure_iff {M : ZFClass.{u}} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (setToSetTheory.onBoundedFormula φ).Realize
      (fun a ↦ (⟨(v a).1, (v a).2⟩ : ZFSet.classSubstructure (M : Set ZFSet.{u})))
      (fun i ↦ ⟨(xs i).1, (xs i).2⟩) ↔ φ.Realize v xs :=
  realize_lhom_iff setToSetTheory (fun g ↦ Empty.elim g) (classEquivSubstructure M)
    (fun R _ ↦ by cases R; rfl) φ v xs
/-- Realizing `setTheoryToSet.onBoundedFormula φ` in `M` matches `ZFSet.classSubstructure M`. -/
theorem realize_setTheoryToSet_classSubstructure_iff {M : ZFClass.{u}} {α : Type*} {n : ℕ}
    (φ : Language.setTheory.BoundedFormula α n)
    (v : α → ZFSet.classSubstructure (M : Set ZFSet.{u}))
    (xs : Fin n → ZFSet.classSubstructure (M : Set ZFSet.{u})) :
    (setTheoryToSet.onBoundedFormula φ).Realize
      (fun a ↦ (⟨(v a).1, (v a).2⟩ : M)) (fun i ↦ ⟨(xs i).1, (xs i).2⟩) ↔ φ.Realize v xs :=
  realize_lhom_iff setTheoryToSet (fun g ↦ Empty.elim g) (classEquivSubstructure M).symm
    (fun R _ ↦ by cases R; rfl) φ v xs
/-- Realizing `setToSetTheory.onBoundedFormula φ` in `ZFSet.{u}` matches `Language.set`. -/
theorem realize_setToSetTheory_zfset_iff {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (setToSetTheory.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs :=
  realize_lhom_iff setToSetTheory (fun g ↦ Empty.elim g) (.refl _)
    (fun R _ ↦ by cases R; rfl) φ v xs
/-- Realizing `setTheoryToSet.onBoundedFormula φ` in `ZFSet.{u}` matches `Language.setTheory`. -/
theorem realize_setTheoryToSet_zfset_iff {α : Type*} {n : ℕ}
    (φ : Language.setTheory.BoundedFormula α n) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    (setTheoryToSet.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs :=
  realize_lhom_iff setTheoryToSet (fun g ↦ Empty.elim g) (.refl _)
    (fun R _ ↦ by cases R; rfl) φ v xs

end LanguageBridge

/-! ### 3. Canonical `ZF` Theory and Choice Sentence (`Language.setTheory`) -/

section ZFAxioms

private lemma fin_snoc0 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
private lemma fin_snoc1 {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc2 {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc3 {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl
private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl
private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1) (t : Language.setTheory.Term (Empty ⊕ Fin k))
    (xs : Fin k → M) : (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <| congrArg _ (funext fun i ↦ by fin_cases i; rfl)
private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

/-- Power Set axiom of $\mathrm{ZF}$: `∀ x, ∃ p, ∀ z, z ∈ p ↔ z ⊆ x`. -/
def zfPowerset : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (memFormula (&2) (&1) ⇔ subsetFormula.substBound ![&2, &0])
theorem zfPowerset_def : zfPowerset =
    ∀' ∃' ∀' (memFormula (&2) (&1) ⇔ subsetFormula.substBound ![&2, &0]) := by rfl
@[simp] theorem realize_zfPowerset_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfPowerset) ↔ ∀ x : M, ∃ p : M, ∀ z : M,
      Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ ∀ w : M,
        Structure.RelMap Language.setTheory.memSymb ![w, z] →
          Structure.RelMap Language.setTheory.memSymb ![w, x] := by
  rw [zfPowerset_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, fin_snoc0, realize_memFormula, realize_subst2,
    realize_subsetFormula_iff, fin_snoc1, fin_snoc2, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Axiom of Infinity of $\mathrm{ZF}$: existence of an inductive set. -/
def zfInfinity : Language.setTheory.Sentence := ∃' (bdExMem (&0)
  (isEmptyFormula.substBound ![&1]) ⊓ bdAllMem (&0) (bdExMem (&0)
    (isSuccFormula.substBound ![&1, &2])))
theorem zfInfinity_def : zfInfinity = ∃' (bdExMem (&0) (isEmptyFormula.substBound ![&1]) ⊓
    bdAllMem (&0) (bdExMem (&0) (isSuccFormula.substBound ![&1, &2]))) := by rfl
@[simp] theorem realize_zfInfinity_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfInfinity) ↔ ∃ x : M,
      (∃ e : M, Structure.RelMap Language.setTheory.memSymb ![e, x] ∧
        ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) ∧
      (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] → ∃ s : M,
        Structure.RelMap Language.setTheory.memSymb ![s, x] ∧ ∀ z : M,
          Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
            Structure.RelMap Language.setTheory.memSymb ![z, y] ∨ z = y) := by
  rw [zfInfinity_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bdExMem, realize_bdAllMem, realize_subst1, realize_subst2, realize_isEmptyFormula_iff,
    realize_isSuccFormula_iff, fin_snoc0, fin_snoc1, fin_snoc2, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- Axiom of Foundation of $\mathrm{ZF}$: every nonempty set has an `∈`-disjoint element. -/
def zfFoundation : Language.setTheory.Sentence :=
  ∀' (bdExMem (&0) ⊤ ⟹ bdExMem (&0) (bdAllMem (&1) (∼(memFormula (&2) (&0)))))
theorem zfFoundation_def : zfFoundation =
    ∀' (bdExMem (&0) ⊤ ⟹ bdExMem (&0) (bdAllMem (&1) (∼(memFormula (&2) (&0))))) := by rfl
@[simp] theorem realize_zfFoundation_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ zfFoundation) ↔ ∀ x : M,
      (∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x]) → ∃ y : M,
        Structure.RelMap Language.setTheory.memSymb ![y, x] ∧ ∀ z : M,
          Structure.RelMap Language.setTheory.memSymb ![z, y] →
            ¬ Structure.RelMap Language.setTheory.memSymb ![z, x] := by
  rw [zfFoundation_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_bdExMem, fin_snoc0, fin_snoc1, BoundedFormula.realize_top, and_true, realize_bdAllMem,
    BoundedFormula.realize_not, realize_memFormula, fin_snoc2, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Replacement axiom schema instance of $\mathrm{ZF}$ for `φ` with `k` extra parameters. -/
def zfReplacementSentence (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    Language.setTheory.Sentence := (∀' (bdAllMem (&(Fin.last k)) (∃' (φ ⊓ ∀' (φ.substBound
    (Fin.snoc (fun i : Fin (k + 2) ↦ &(i.castSucc.castSucc)) (&(Fin.last (k + 3)))) ⟹
    (&(Fin.last (k + 3)) =' &(Fin.last (k + 2)).castSucc)))) ⟹ ∃' ∀' (memFormula
    (&(Fin.last (k + 2))) (&(Fin.last (k + 1)).castSucc) ⇔ bdExMem (&(Fin.last k).castSucc.castSucc)
    (φ.substBound (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc.castSucc))
    (&(Fin.last (k + 3)))) (&(Fin.last (k + 2)).castSucc)))))).alls
theorem zfReplacementSentence_def (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    zfReplacementSentence k φ = (∀' (bdAllMem (&(Fin.last k)) (∃' (φ ⊓ ∀' (φ.substBound
    (Fin.snoc (fun i : Fin (k + 2) ↦ &(i.castSucc.castSucc)) (&(Fin.last (k + 3)))) ⟹
    (&(Fin.last (k + 3)) =' &(Fin.last (k + 2)).castSucc)))) ⟹ ∃' ∀' (memFormula
    (&(Fin.last (k + 2))) (&(Fin.last (k + 1)).castSucc) ⇔ bdExMem (&(Fin.last k).castSucc.castSucc)
    (φ.substBound (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ &(i.castSucc.castSucc.castSucc))
    (&(Fin.last (k + 3)))) (&(Fin.last (k + 2)).castSucc)))))).alls := by rfl
@[simp] theorem realize_zfReplacementSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)) :
    (M ⊨ zfReplacementSentence k φ) ↔ ∀ (p : Fin k → M) (a : M),
      (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
        ∃! y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) →
      ∃ b : M, ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, b] ↔
        ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] ∧
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) z) := by
  rw [zfReplacementSentence_def, Sentence.Realize, BoundedFormula.realize_alls,
    Subsingleton.elim (default : Empty → M) Empty.elim]; refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_bdAllMem,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_iff, realize_memFormula, realize_bdExMem, realize_substBound,
    realize_bvar_M, Fin.snoc_last, Fin.snoc_castSucc]
  refine forall_congr' fun a ↦ imp_congr (forall₂_congr fun x _ ↦ exists_congr fun y ↦
      and_congr_right fun _ ↦ forall_congr' fun y' ↦ imp_congr (iff_of_eq (congrArg _ ?_)) Iff.rfl)
    (exists_congr fun b ↦ forall_congr' fun z ↦ iff_congr Iff.rfl (exists_congr fun x ↦
      and_congr_right fun _ ↦ iff_of_eq (congrArg _ ?_)))
  · ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  · ext i; exact Fin.lastCases (by simp) (Fin.lastCases (by simp) (fun j ↦ by simp)) i

/-- First-order Zermelo–Fraenkel set theory $\mathrm{ZF}$ in `Language.setTheory`. -/
def zfTheory : Language.setTheory.Theory :=
  ({kpExtensionality, kpEmptySet, kpPairing, kpUnion, zfPowerset, zfInfinity, zfFoundation} :
    Set Language.setTheory.Sentence) ∪ {σ | ∃ (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)), σ = kpSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      σ = zfReplacementSentence k φ}
theorem zfTheory_def : zfTheory =
    ({kpExtensionality, kpEmptySet, kpPairing, kpUnion, zfPowerset, zfInfinity, zfFoundation} :
      Set Language.setTheory.Sentence) ∪ {σ | ∃ (k : ℕ)
      (φ : Language.setTheory.BoundedFormula Empty (k + 2)), σ = kpSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      σ = zfReplacementSentence k φ} := by rfl

/-- Axiom of Choice sentence in `Language.setTheory`, matching `ZFClass.SatisfiesChoice`. -/
def acSentence : Language.setTheory.Sentence :=
  ∀' ((∼(bdExMem (&0) (isEmptyFormula.substBound ![&1]))) ⟹
    ∃' (bdAllMem (&1) (bdExMem (&0) (bdExMem (&3) (isKuratowskiPairFormula.substBound
      ![&3, &4, &2]))) ⊓ bdAllMem (&0) (∃' (hasPairFormula.substBound ![&1, &2, &3] ⊓
      ∀' (hasPairFormula.substBound ![&1, &2, &4] ⟹ (&4 =' &3))))))
theorem acSentence_def : acSentence = ∀' ((∼(bdExMem (&0) (isEmptyFormula.substBound ![&1]))) ⟹
    ∃' (bdAllMem (&1) (bdExMem (&0) (bdExMem (&3) (isKuratowskiPairFormula.substBound
      ![&3, &4, &2]))) ⊓ bdAllMem (&0) (∃' (hasPairFormula.substBound ![&1, &2, &3] ⊓
      ∀' (hasPairFormula.substBound ![&1, &2, &4] ⟹ (&4 =' &3)))))) := by rfl
@[simp] theorem realize_acSentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ acSentence) ↔
      ∀ x : M, (¬ ∃ e : M, Structure.RelMap Language.setTheory.memSymb ![e, x] ∧
        ∀ w : M, ¬ Structure.RelMap Language.setTheory.memSymb ![w, e]) → ∃ c : M,
        (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, c] →
          ∃ a : M, Structure.RelMap Language.setTheory.memSymb ![a, x] ∧
          ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, a] ∧
            ∃ u v : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔ z = a) ∧
              (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, v] ↔ z = a ∨ z = y) ∧
              (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = u ∨ z = v)) ∧
        (∀ a : M, Structure.RelMap Language.setTheory.memSymb ![a, x] →
          ∃! y : M, ∃ p : M, Structure.RelMap Language.setTheory.memSymb ![p, c] ∧
            ∃ u v : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔ z = a) ∧
              (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, v] ↔ z = a ∨ z = y) ∧
              (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = u ∨ z = v)) := by
  rw [acSentence_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_bdExMem, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_bdAllMem, realize_subst1, realize_subst3,
    realize_isEmptyFormula_iff, BoundedFormula.realize_bdEqual, realize_bvar_M, fin_snoc0,
    fin_snoc1, fin_snoc2, fin_snoc3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ExistsUnique,
    realize_isKuratowskiPairFormula_iff, realize_hasPairFormula_iff]; rfl

end ZFAxioms

/-! ### 4. Parameter Factoring, Soundness, and Reflection Theorems -/

section ReflectionAndModels

private lemma realize_kpExt_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpExtensionality) ↔ ∀ x y : M, (∀ z : M, RelMem z x ↔ RelMem z y) → x = y := by
  rw [kpExtensionality_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_memFormula, BoundedFormula.realize_bdEqual, fin_snoc0,
    fin_snoc1, fin_snoc2, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, relMem_iff]
private lemma realize_kpEmpty_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpEmptySet) ↔ ∃ x : M, ∀ y : M, ¬ RelMem y x := by
  rw [kpEmptySet_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_not, realize_memFormula, fin_snoc0, fin_snoc1, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, relMem_iff]
private lemma realize_kpPair_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpPairing) ↔ ∀ x y : M, ∃ p : M, ∀ z : M, RelMem z p ↔ z = x ∨ z = y := by
  rw [kpPairing_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_memFormula, fin_snoc0, fin_snoc1, fin_snoc2, fin_snoc3, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, relMem_iff]
private lemma realize_kpUni_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ kpUnion) ↔ ∀ x : M, ∃ u : M, ∀ z : M, RelMem z u ↔ ∃ y : M, RelMem y x ∧ RelMem z y := by
  rw [kpUnion_def]; simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim
    (default : Empty → M) Empty.elim, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_memFormula, fin_snoc0,
    fin_snoc1, fin_snoc2, fin_snoc3, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, relMem_iff]
private lemma realize_kpSep_iff (M : Type*) [Language.setTheory.Structure M]
    (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)) :
    (M ⊨ kpSeparationSentence k φ) ↔ ∀ (p : Fin k → M) (a : M), ∃ b : M, ∀ z : M,
      RelMem z b ↔ RelMem z a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) := by
  rw [kpSeparationSentence_def, Sentence.Realize, BoundedFormula.realize_alls,
    Subsingleton.elim (default : Empty → M) Empty.elim]; refine forall_congr' fun p ↦ ?_
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memFormula, realize_bvar_M, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftAt_one (Nat.le_succ (k + 1)), relMem_iff]
  refine forall_congr' fun a ↦ exists_congr fun b ↦ forall_congr' fun z ↦
    iff_congr Iff.rfl (and_congr_right fun _ ↦ iff_of_eq (congrArg _ ?_))
  ext i; exact Fin.lastCases (by simp) (Fin.lastCases (by simp) (by simp)) i

/-- Any `L.BoundedFormula α n` factors through finitely many parameters `p : Fin k → α` and a
parameter-free formula `ψ : L.BoundedFormula Empty (k + n)`. -/
theorem boundedFormula_factor_params {L : Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∃ (k : ℕ) (p : Fin k → α) (ψ : L.BoundedFormula Empty (k + n)),
      ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize Empty.elim (Fin.append (v ∘ p) xs) ↔ φ.Realize v xs := by
  classical
  let e : Fin φ.freeVarFinset.card ≃ φ.freeVarFinset :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe φ.freeVarFinset).symm)).trans
      (Fintype.equivFin φ.freeVarFinset).symm
  refine ⟨_, fun i ↦ (e i).1, (φ.restrictFreeVar id).relabel fun s ↦ Sum.inr (e.symm s),
    fun {M} _ v xs ↦ ?_⟩
  rw [BoundedFormula.realize_relabel, show (Sum.elim Empty.elim (Fin.append
      (v ∘ fun i ↦ (e i).1) xs ∘ Fin.castAdd n) ∘ fun s ↦ Sum.inr (e.symm s)) = v ∘ Subtype.val by
      ext s; simp [Fin.append_left], show Fin.append (v ∘ fun i ↦ (e i).1) xs ∘ Fin.natAdd _ =
      xs by ext i; exact Fin.append_right ..]
  exact BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) v fun _ ↦ rfl

private lemma realize_isKuratowskiPairFormula_class_iff {M : Set ZFSet.{u}}
    [ZFSet.IsTransitiveClass M] (a b p : ZFSet.classSubstructure M) :
    isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] ↔
      (p : ZFSet.{u}) = ZFSet.pair (a : ZFSet.{u}) (b : ZFSet.{u}) := by
  rw [realize_isKuratowskiPairFormula_iff]; refine ⟨fun ⟨u, v, hu, hv, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [(ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := M) u.2 v.2 p.2).1
        fun w hw ↦ (hp ⟨w, hw⟩).trans (by simp only [Subtype.ext_iff]),
      (ZFSet.IsTransitiveClass.forall_mem_iff_eq_iff_eq_singleton (M := M) a.2 u.2).1
        fun w hw ↦ (hu ⟨w, hw⟩).trans (by simp only [Subtype.ext_iff]),
      (ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := M) a.2 b.2 v.2).1
        fun w hw ↦ (hv ⟨w, hw⟩).trans (by simp only [Subtype.ext_iff]), ZFSet.pair]
  · refine ⟨⟨_, ZFSet.IsTransitiveClass.mem_of_mem (M := M) (h ▸ p.2) (ZFSet.mem_insert _ _)⟩,
      ⟨_, ZFSet.IsTransitiveClass.mem_of_mem (M := M) (h ▸ p.2)
        (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))⟩,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZFSet.mem_singleton, h, ZFSet.pair, ZFSet.mem_insert_iff, Subtype.ext_iff]

private lemma realize_hasPairFormula_class_iff {M : Set ZFSet.{u}} [ZFSet.IsTransitiveClass M]
    (f a y : ZFSet.classSubstructure M) : hasPairFormula.Realize Empty.elim ![f, a, y] ↔
      ZFSet.pair (a : ZFSet.{u}) (y : ZFSet.{u}) ∈ (f : ZFSet.{u}) := by
  rw [realize_hasPairFormula_iff]
  refine ⟨fun ⟨p, hpf, hkp⟩ ↦ (realize_isKuratowskiPairFormula_class_iff a y p).1 hkp ▸ hpf,
    fun h ↦ let hpM := ZFSet.IsTransitiveClass.mem_of_mem (M := M) f.2 h
      ⟨⟨_, hpM⟩, h, (realize_isKuratowskiPairFormula_class_iff a y ⟨_, hpM⟩).2 rfl⟩⟩

private lemma realize_substEmpty {M : ZFClass.{u}} {n d : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty n)
    (σ : Fin n → Language.set.Term (M ⊕ Fin d)) (xs : Fin d → M) :
    (((setTheoryToSet.onBoundedFormula φ).relabel (Empty.elim : Empty → M ⊕ Fin 0)).substBound
        (σ ∘ Fin.cast (Nat.zero_add n))).Realize id xs ↔ φ.Realize Empty.elim (fun i ↦
      (⟨((σ i).realize (Sum.elim id xs)).1, ((σ i).realize (Sum.elim id xs)).2⟩ :
        ZFSet.classSubstructure (M : Set ZFSet.{u}))) := by
  rw [realize_substBound, BoundedFormula.realize_relabel]
  refine Iff.trans (iff_of_eq ?_) (realize_setTheoryToSet_classSubstructure_iff φ Empty.elim _)
  exact congr (congrArg _ (funext fun e ↦ e.elim))
    (funext fun i ↦ congrArg (fun j ↦ (σ j).realize (Sum.elim id xs)) (Fin.ext (Nat.zero_add _)))

/-- Every transitive `ZF`-model class `M` yields `ZFSet.classSubstructure M ⊨ zfTheory`. -/
theorem zfClass_models_zfTheory_of_isZFModel {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ zfTheory := by
  have htr := hM.isTransitiveClass; have hrud := hM.isRudimentaryClosed
  let S := ZFSet.classSubstructure (M : Set ZFSet.{u}); let toS : M → S := fun a ↦ ⟨a.1, a.2⟩
  rw [zfTheory_def, Theory.model_iff]; rintro σ ((h | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realize_kpExt_iff]; exact fun x y h ↦ Subtype.ext <| ZFSet.ext fun z ↦
        ⟨fun hz ↦ (h ⟨z, htr x.2 hz⟩).1 hz, fun hz ↦ (h ⟨z, htr y.2 hz⟩).2 hz⟩
    · rw [realize_kpEmpty_iff]; exact ⟨⟨∅, hrud.empty_mem⟩, fun y hy ↦ ZFSet.notMem_empty y.1 hy⟩
    · rw [realize_kpPair_iff]; exact fun x y ↦ ⟨⟨{x.1, y.1}, hrud.upair_mem x.2 y.2⟩,
        fun _ ↦ by simp only [relMem_classSubstructure_iff, ZFSet.mem_pair, Subtype.ext_iff]⟩
    · rw [realize_kpUni_iff]; refine fun x ↦ ⟨⟨x.1.sUnion, hrud.sUnion_mem x.2⟩, fun z ↦ ?_⟩
      simp only [relMem_classSubstructure_iff, ZFSet.mem_sUnion]
      exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨⟨y, htr x.2 hyx⟩, hyx, hzy⟩, fun ⟨y, h⟩ ↦ ⟨y.1, h⟩⟩
    · rw [realize_zfPowerset_iff]; refine fun x ↦
        ⟨⟨x.1.powerset.sep (· ∈ M), hM.satisfiesPowerset x.1 x.2⟩, fun z ↦ ?_⟩
      simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZFSet.mem_sep, ZFSet.mem_powerset]
      exact ⟨fun ⟨hzx, _⟩ w hw ↦ hzx hw, fun h ↦ ⟨fun w hw ↦ h ⟨w, htr z.2 hw⟩ hw, z.2⟩⟩
    · rw [realize_zfInfinity_iff]; refine ⟨⟨ZFSet.omega, hrud.omega_mem⟩,
        ⟨⟨∅, hrud.empty_mem⟩, ZFSet.omega_zero, fun z hz ↦ ZFSet.notMem_empty z.1 hz⟩, fun y hy ↦
        ⟨⟨insert y.1 y.1, htr hrud.omega_mem (ZFSet.omega_succ hy)⟩, ZFSet.omega_succ hy, fun _ ↦ by
          simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
            ZFSet.mem_insert_iff, Subtype.ext_iff, or_comm]⟩⟩
    · rw [realize_zfFoundation_iff]; exact fun x ⟨z, hz⟩ ↦
        ⟨⟨_, htr x.2 (WellFounded.min_mem ZFSet.mem_wf _ ⟨z.1, hz⟩)⟩, WellFounded.min_mem
          ZFSet.mem_wf _ ⟨z.1, hz⟩, fun w hm hx ↦ WellFounded.not_lt_min ZFSet.mem_wf _ hx hm⟩
  · rw [realize_kpSep_iff]; intro p a
    let σ : Fin (k + 2) → Language.set.Term (M ⊕ Fin 1) :=
      Fin.snoc (Fin.snoc (fun i ↦ .var (.inl ⟨(p i).1, (p i).2⟩)) (.var (.inl ⟨a.1, a.2⟩))) &0
    let ψ := ((setTheoryToSet.onBoundedFormula φ).relabel
      (Empty.elim : Empty → M ⊕ Fin 0)).substBound (σ ∘ Fin.cast (Nat.zero_add _))
    have hψ (z : M) : ψ.Realize id ![z] ↔ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) (toS z)) :=
      (realize_substEmpty φ σ ![z]).trans <| iff_of_eq <| congrArg _ <| by
        ext i; exact Fin.lastCases (by simp [σ, toS]) (Fin.lastCases (by simp [σ]) (by simp [σ])) i
    refine ⟨⟨a.1.sep (fun z ↦ ∃ hz : z ∈ M, ψ.Realize id ![⟨z, hz⟩]),
        hM.satisfiesComprehension.sep_boundedFormula_mem a.2 ψ⟩, fun z ↦ ?_⟩
    simp only [relMem_classSubstructure_iff, ZFSet.mem_sep]
    exact ⟨fun ⟨h1, hm, h2⟩ ↦ ⟨h1, (hψ ⟨z.1, hm⟩).1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, z.2, (hψ _).2 h2⟩⟩
  · rw [realize_zfReplacementSentence_iff]; intro p a huniq
    let σ : Fin (k + 3) → Language.set.Term (M ⊕ Fin 2) := Fin.snoc (Fin.snoc (Fin.snoc
      (fun i ↦ .var (.inl ⟨(p i).1, (p i).2⟩)) (.var (.inl ⟨a.1, a.2⟩))) &0) &1
    let ψ := ((setTheoryToSet.onBoundedFormula φ).relabel
      (Empty.elim : Empty → M ⊕ Fin 0)).substBound (σ ∘ Fin.cast (Nat.zero_add _))
    have hψ (x y : M) : ψ.Realize id ![x, y] ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) (toS x)) (toS y)) :=
      (realize_substEmpty φ σ ![x, y]).trans <| iff_of_eq <| congrArg _ <| by
        ext i; exact Fin.lastCases (by simp [σ, toS]) (Fin.lastCases (by simp [σ, toS])
          (Fin.lastCases (by simp [σ]) (by simp [σ]))) i
    obtain ⟨b, hbM, hb⟩ := ZFClass.satisfiesReplacement_iff_boundedFormula.mp
      hM.satisfiesReplacement a.1 a.2 ψ fun x hx ↦ by
        obtain ⟨y, hy, hyu⟩ := huniq (toS x) hx
        exact ⟨⟨y.1, y.2⟩, (hψ x ⟨y.1, y.2⟩).2 hy, fun y' hy' ↦
          Subtype.ext (congrArg Subtype.val (hyu (toS y') ((hψ x y').1 hy')))⟩
    refine ⟨⟨b, hbM⟩, fun z ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, hb]
    exact ⟨fun ⟨_, x, hxa, h1⟩ ↦ ⟨toS x, hxa, (hψ x ⟨z.1, z.2⟩).1 h1⟩,
      fun ⟨x, hxa, h2⟩ ↦ ⟨z.2, ⟨x.1, x.2⟩, hxa, (hψ ⟨x.1, x.2⟩ ⟨z.1, z.2⟩).2 h2⟩⟩

private lemma zfClass_models_acSentence_of_satisfiesChoice {M : ZFClass.{u}}
    (htr : M.IsTransitiveClass) (hac : M.SatisfiesChoice) :
    ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ acSentence := by
  have instTr : ZFSet.IsTransitiveClass (M : Set ZFSet.{u}) := ⟨htr⟩
  simp only [realize_acSentence_iff, ← realize_isKuratowskiPairFormula_iff,
    ← realize_hasPairFormula_iff]
  intro x hne; obtain ⟨c, hcM, hcFunc, hca⟩ := hac x.1 x.2 fun h0 ↦
    hne ⟨⟨∅, htr x.2 h0⟩, h0, fun w hw ↦ ZFSet.notMem_empty w.1 hw⟩
  refine ⟨⟨c, hcM⟩, fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, hax, b, _, hpair⟩ := ZFSet.mem_prod.mp (hcFunc.1 hp)
    have haM := htr x.2 hax; have hbM := htr haM (hca a hax b (hpair ▸ hp))
    exact ⟨⟨a, haM⟩, hax, ⟨b, hbM⟩, hca a hax b (hpair ▸ hp),
      (realize_isKuratowskiPairFormula_class_iff ⟨a, haM⟩ ⟨b, hbM⟩ p).2 hpair⟩
  · obtain ⟨y, hyc, hyu⟩ := hcFunc.2 a.1 ha; have hyM := htr a.2 (hca a.1 ha y hyc)
    exact ⟨⟨y, hyM⟩, (realize_hasPairFormula_class_iff ⟨c, hcM⟩ a ⟨y, hyM⟩).2 hyc,
      fun y' hy' ↦ Subtype.ext (hyu y'.1 ((realize_hasPairFormula_class_iff ⟨c, hcM⟩ a y').1 hy'))⟩

private def equivUnivClassSubstructure :
    ZFSet.classSubstructure (Set.univ : Set ZFSet.{u}) ≃[Language.setTheory] ZFSet.{u} :=
  ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun f _ ↦ Empty.elim f, fun {n} R _ ↦ by cases R; rfl⟩
/-- The ambient universe `ZFSet.{u}` models `zfTheory`. -/
theorem zfSet_models_zfTheory : ZFSet.{u} ⊨ zfTheory :=
  (Theory.model_iff zfTheory).2 fun σ hσ ↦
    (StrongHomClass.realize_sentence equivUnivClassSubstructure.{u} σ).1
      ((zfClass_models_zfTheory_of_isZFModel ZFClass.isZFModel_univ).realize_of_mem σ hσ)

private lemma satisfiesChoice_univ : ZFClass.SatisfiesChoice (Set.univ : ZFClass.{u}) := by
  refine ZFClass.satisfiesChoice_iff.mpr fun x _ hne ↦ ?_
  have hex : ∀ a : x, ∃ y, y ∈ a.1 := fun a ↦ by by_contra! h; exact hne ((ZFSet.ext fun y ↦
    ⟨fun hy ↦ (h y hy).elim, fun hy ↦ (ZFSet.notMem_empty y hy).elim⟩) ▸ a.2)
  let c := ZFSet.iUnion fun a : x ↦ {ZFSet.pair a.1 (Classical.choose (hex a))}
  have hmem : ∀ {p}, p ∈ c → ∃ a : x, p = ZFSet.pair a.1 (Classical.choose (hex a)) := by simp [c]
  refine ⟨c, trivial, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a _ y hp ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hmem hp; exact ZFSet.pair_mem_prod.2
      ⟨a.2, ZFSet.mem_sUnion.2 ⟨a.1, a.2, Classical.choose_spec (hex a)⟩⟩
  · refine ⟨Classical.choose (hex ⟨a, ha⟩),
      ZFSet.mem_iUnion.2 ⟨⟨a, ha⟩, ZFSet.mem_singleton.2 rfl⟩, fun b hb ↦ ?_⟩
    obtain ⟨a', hEq⟩ := hmem hb; obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    exact h2.trans (congrArg (fun z : x ↦ Classical.choose (hex z)) (Subtype.ext h1.symm))
  · obtain ⟨a', hEq⟩ := hmem hp; obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
    exact h2 ▸ h1 ▸ Classical.choose_spec (hex a')

/-- The ambient universe `ZFSet.{u}` models `acSentence`. -/
theorem zfSet_models_acSentence : ZFSet.{u} ⊨ acSentence :=
  (StrongHomClass.realize_sentence equivUnivClassSubstructure.{u} acSentence).1
    (zfClass_models_acSentence_of_satisfiesChoice ZFClass.isTransitiveClass_univ
      satisfiesChoice_univ)

private lemma realize_isFiniteOrdinalFormula_zfset_iff (z : ZFSet.{u}) :
    isFiniteOrdinalFormula.Realize Empty.elim ![z] ↔ z ∈ ZFSet.omega := by
  constructor
  · intro hz; obtain ⟨hord, hz0, hmem⟩ := (realize_isFiniteOrdinalFormula_iff z).1 hz
    simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz0 hmem
    rw [isOrdinalFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_inf] at hord
    have htr : ∀ y w : ZFSet.{u}, y ∈ z → w ∈ y → w ∈ z := by
      simpa only [realize_isTransitiveFormula_iff, ZFSet.relMap_setTheory_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hord.1.1
    have htr_m : ∀ y ∈ z, ∀ a b : ZFSet.{u}, a ∈ y → b ∈ a → b ∈ y := by
      simpa only [realize_bdAllMem, realize_subst1, realize_isTransitiveFormula_iff, fin_snoc1,
        ZFSet.relMap_setTheory_memSymb, realize_bvar_M, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hord.1.2
    have hord_z : z.IsOrdinal := ZFSet.isOrdinal_iff_isTrans.2
      ⟨ZFSet.isTransitive_iff_mem_trans.2 fun hwy hyx ↦ htr _ _ hyx hwy,
       ⟨fun ⟨a, _⟩ ⟨b, _⟩ ⟨c, hc⟩ hab hbc ↦ htr_m c hc b a hbc hab⟩⟩
    have not_omega {P : ZFSet.{u} → Prop} : ((∀ w : ZFSet.{u}, w ∉ ZFSet.omega) ∨
        ∃ k : ZFSet.{u}, P k ∧ isSuccFormula.Realize Empty.elim ![k, ZFSet.omega]) →
        False := by
      rintro (h0 | ⟨k, _, hk⟩); · exact absurd ZFSet.omega_zero (h0 ∅)
      rw [realize_isSuccFormula_iff] at hk
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1
        (ZFSet.omega_eq_toZFSet_omega0 ▸ (hk k).2 (.inr rfl))
      have hms := (hk (o + 1).toZFSet).1 (ZFSet.omega_eq_toZFSet_omega0 ▸
        Ordinal.toZFSet_mem_toZFSet_iff.2
          (Order.succ_eq_add_one o ▸ Ordinal.isSuccLimit_omega0.succ_lt ho))
      simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Ordinal.toZFSet_add_one] at hms
      exact hms.elim (fun h1 ↦ ZFSet.mem_asymm h1 (ZFSet.mem_insert _ _))
        (fun h2 ↦ ZFSet.mem_irrefl _ (h2 ▸ ZFSet.mem_insert _ _))
    rw [← hord_z.toZFSet_rank_eq]; by_cases hlt : z.rank < Ordinal.omega0
    · exact ZFSet.omega_eq_toZFSet_omega0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
    · rcases eq_or_lt_of_le (not_lt.1 hlt) with heq | hgt
      · exact (not_omega <| (show z = ZFSet.omega by rw [← hord_z.toZFSet_rank_eq, ← heq,
          ZFSet.omega_eq_toZFSet_omega0]) ▸ hz0).elim
      · exact (not_omega <| hmem ZFSet.omega (ZFSet.omega_eq_toZFSet_omega0 ▸
          hord_z.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hgt)).elim
  · intro hz; rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff] at hz
    obtain ⟨o, ho, rfl⟩ := hz; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho; clear ho
    induction n with
    | zero => exact (Nat.cast_zero (R := Ordinal.{u})).symm ▸ Ordinal.toZFSet_zero ▸
        isFiniteOrdinal_empty fun w hw ↦ ZFSet.notMem_empty w hw
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      exact isFiniteOrdinal_succ ih ((realize_isSuccFormula_iff _ _).2 fun _ ↦ by
        simp [ZFSet.mem_insert_iff, or_comm])

private lemma realize_isFiniteOrdinalFormula_class_iff {M : Set ZFSet.{u}}
    [ZFSet.IsTransitiveClass M] (z : ZFSet.classSubstructure M) :
    isFiniteOrdinalFormula.Realize Empty.elim ![z] ↔ (z : ZFSet.{u}) ∈ ZFSet.omega := by
  have htr : ∀ {a b : ZFSet.{u}}, a ∈ M → b ∈ a → b ∈ M :=
    fun ha hb ↦ ZFSet.IsTransitiveClass.mem_of_mem (M := M) ha hb
  have hempty (x : ZFSet.classSubstructure M) :
      (∀ w : ZFSet.classSubstructure M,
        ¬ Structure.RelMap Language.setTheory.memSymb ![w, x]) ↔
        ∀ w : ZFSet.{u}, w ∉ (x : ZFSet.{u}) :=
    ⟨fun h w hw ↦ h ⟨w, htr x.2 hw⟩ hw, fun h w hw ↦ h w.1 hw⟩
  have hsucc (x s : ZFSet.classSubstructure M) :
      isSuccFormula.Realize Empty.elim ![x, s] ↔
        isSuccFormula.Realize Empty.elim ![x.1, s.1] := by
    simp only [realize_isSuccFormula_iff, ZFSet.relMap_substructure_memSymb,
      ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h w ↦ ⟨fun hw ↦ ((h ⟨w, htr s.2 hw⟩).1 hw).imp id (congrArg Subtype.val),
        fun hw ↦ (h ⟨w, hw.elim (htr x.2) (· ▸ x.2)⟩).2 (hw.imp id Subtype.ext)⟩,
      fun h w ↦ (h w.1).trans (or_congr_right Subtype.ext_iff.symm)⟩
  have hord (x : ZFSet.classSubstructure M) :
      isOrdinalFormula.Realize Empty.elim ![x] ↔
        isOrdinalFormula.Realize Empty.elim ![x.1] := by
    simp only [realize_isOrdinalFormula_iff, ZFSet.relMap_substructure_memSymb,
      ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr
      ⟨fun h a b ha hb ↦ h ⟨a, htr x.2 ha⟩ ⟨b, htr (htr x.2 ha) hb⟩ ha hb,
       fun h a b ha hb ↦ h a.1 b.1 ha hb⟩
      (and_congr
        ⟨fun h a b c ha hb hc ↦ h ⟨a, htr x.2 ha⟩ ⟨b, htr (htr x.2 ha) hb⟩
            ⟨c, htr (htr (htr x.2 ha) hb) hc⟩ ha hb hc,
         fun h a b c ha hb hc ↦ h a.1 b.1 c.1 ha hb hc⟩
        ⟨fun h a b ha hb ↦ (h ⟨a, htr x.2 ha⟩ ⟨b, htr x.2 hb⟩ ha hb).imp id
            (Or.imp (congrArg Subtype.val) id),
         fun h a b ha hb ↦ (h a.1 b.1 ha hb).imp id (Or.imp Subtype.ext id)⟩)
  have hfin : isFiniteOrdinalFormula.Realize Empty.elim ![z] ↔
      isFiniteOrdinalFormula.Realize Empty.elim ![z.1] := by
    simp only [realize_isFiniteOrdinalFormula_iff, ZFSet.relMap_substructure_memSymb,
      ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, hord z]
    refine and_congr_right fun _ ↦ and_congr (or_congr (hempty z)
        ⟨fun ⟨y, hy, hs⟩ ↦ ⟨y.1, hy, (hsucc y z).1 hs⟩,
         fun ⟨y, hy, hs⟩ ↦ ⟨⟨y, htr z.2 hy⟩, hy, (hsucc ⟨y, htr z.2 hy⟩ z).2 hs⟩⟩)
      ⟨fun h y hy ↦ (h ⟨y, htr z.2 hy⟩ hy).imp (hempty _).1
          fun ⟨k, hk, hs⟩ ↦ ⟨k.1, hk, (hsucc k _).1 hs⟩,
       fun h y hy ↦ (h y.1 hy).imp (hempty _).2
          fun ⟨k, hk, hs⟩ ↦ ⟨⟨k, htr z.2 hk⟩, hk, (hsucc ⟨k, htr z.2 hk⟩ y).2 hs⟩⟩
  exact hfin.trans (realize_isFiniteOrdinalFormula_zfset_iff z.1)

private lemma factor_class_lift {M : ZFClass.{u}} {d : ℕ} (φ : Language.set.BoundedFormula M d)
    (x : ZFSet.classSubstructure (M : Set ZFSet.{u})) :
    ∃ (k : ℕ) (q : Fin k → ZFSet.classSubstructure (M : Set ZFSet.{u}))
      (θ' : Language.setTheory.BoundedFormula Empty (k + 1 + d)),
      ∀ xs : Fin d → M,
        θ'.Realize Empty.elim (Fin.append (Fin.snoc q x) fun i ↦ ⟨(xs i).1, (xs i).2⟩) ↔
          φ.Realize id xs := by
  obtain ⟨k, p, ψ, hψ⟩ := boundedFormula_factor_params φ
  let toS : M → ZFSet.classSubstructure (M : Set ZFSet.{u}) := fun a ↦ ⟨a.1, a.2⟩
  refine ⟨k, toS ∘ p, (Nat.add_right_comm k d 1) ▸ (setToSetTheory.onBoundedFormula ψ).liftAt 1 k,
    fun xs ↦ ?_⟩
  have hcast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Language.setTheory.BoundedFormula Empty m₁)
      (ys : Fin m₂ → ZFSet.classSubstructure (M : Set ZFSet.{u})) :
      (h ▸ f).Realize Empty.elim ys ↔ f.Realize Empty.elim (ys ∘ Fin.cast h) := by subst h; rfl
  rw [hcast (Nat.add_right_comm k d 1) _ _, BoundedFormula.realize_liftAt_one (by omega)]
  have hxs : ((Fin.append (Fin.snoc (toS ∘ p) x) fun i ↦ toS (xs i)) ∘
      Fin.cast (Nat.add_right_comm k d 1)) ∘
      (fun i : Fin (k + d) ↦ if i.val < k then i.castSucc else i.succ) =
      fun i ↦ toS (Fin.append p xs i) := by
    ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · have hj : (Fin.castAdd d j).val < k := j.isLt
      simp only [Function.comp_apply, hj, ↓reduceIte]
      rw [show Fin.cast (Nat.add_right_comm k d 1) (Fin.castAdd d j).castSucc =
          Fin.castAdd d j.castSucc from Fin.ext rfl, Fin.append_left, Fin.append_left,
        Fin.snoc_castSucc]; rfl
    · have hj : ¬ (Fin.natAdd k j).val < k := by simp
      simp only [Function.comp_apply, hj, ↓reduceIte]
      rw [show Fin.cast (Nat.add_right_comm k d 1) (Fin.natAdd k j).succ =
          Fin.natAdd (k + 1) j from Fin.ext (by simp; omega), Fin.append_right, Fin.append_right]
  have hres := realize_setToSetTheory_classSubstructure_iff ψ Empty.elim (Fin.append p xs)
  rw [show (fun a : Empty ↦ (⟨(Empty.elim a : M).1, (Empty.elim a : M).2⟩ :
      ZFSet.classSubstructure (M : Set ZFSet.{u}))) = Empty.elim from
      funext fun e ↦ e.elim] at hres
  exact (hxs ▸ hres).trans (hψ id xs)

private lemma fin_append_snoc1 {α : Type*} {k : ℕ} (q : Fin k → α) (z : α) :
    Fin.append q ![z] = Fin.snoc q z := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd 1 j = j.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Fin.append_right, show Fin.natAdd k 0 = Fin.last k from Fin.ext rfl, Fin.snoc_last]; rfl

private lemma fin_append_snoc2 {α : Type*} {k : ℕ} (q : Fin k → α) (a b : α) :
    Fin.append q ![a, b] = Fin.snoc (Fin.snoc q a) b := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, show Fin.castAdd 2 j = j.castSucc.castSucc from Fin.ext rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc]
  · match j with
    | ⟨0, _⟩ => rw [Fin.append_right, show Fin.natAdd k ⟨0, _⟩ = (Fin.last k).castSucc from
        Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_last]; rfl
    | ⟨1, _⟩ => rw [Fin.append_right, show Fin.natAdd k ⟨1, _⟩ = Fin.last (k + 1) from
        Fin.ext rfl, Fin.snoc_last]; rfl

/-- Every transitive class whose `ZFSet.classSubstructure` models `zfTheory` satisfies
`ZFClass.IsZFModel`. -/
theorem isZFModel_of_transitive_models_zfTheory {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    (hmod : ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ zfTheory) : M.IsZFModel := by
  let S := ZFSet.classSubstructure (M : Set ZFSet.{u}); let toS : M → S := fun a ↦ ⟨a.1, a.2⟩
  have instTr : ZFSet.IsTransitiveClass (M : Set ZFSet.{u}) := ⟨htr⟩
  have instTrS : ZFSet.IsTransitiveClass (S : Set ZFSet.{u}) := ⟨htr⟩
  have hEmpty : (∅ : ZFSet.{u}) ∈ M := by
    obtain ⟨e, he⟩ := (realize_kpEmpty_iff S).1
      (hmod.realize_of_mem _ (.inl (.inl (.inr (.inl rfl)))))
    exact ((ZFSet.IsTransitiveClass.forall_mem_notMem_iff_eq_empty (M := M) e.2).1
      fun w _ hw ↦ he ⟨w, htr e.2 hw⟩ hw) ▸ e.2
  have hUpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M := fun x y hx hy ↦ by
    obtain ⟨p, hp⟩ := (realize_kpPair_iff S).1
      (hmod.realize_of_mem _ (.inl (.inl (.inr (.inr (.inl rfl)))))) ⟨x, hx⟩ ⟨y, hy⟩
    exact ((ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair (M := M) hx hy p.2).1
      fun w hw ↦ (hp ⟨w, hw⟩).trans (by simp only [Subtype.ext_iff])).symm ▸ p.2
  have hSing : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ({x} : ZFSet.{u}) ∈ M := fun x hx ↦
    (show ({x, x} : ZFSet.{u}) = {x} by ext; simp) ▸ hUpair hx hx
  have hSUnion : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M := fun x hx ↦ by
    obtain ⟨u, hu⟩ := (realize_kpUni_iff S).1
      (hmod.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inl rfl))))))) ⟨x, hx⟩
    exact ((ZFSet.IsTransitiveClass.forall_mem_iff_exists_mem_iff_eq_sUnion (M := M) hx u.2).1
      fun w hw ↦ (hu ⟨w, hw⟩).trans ⟨fun ⟨y, hyx, hwy⟩ ↦ ⟨y.1, y.2, hyx, hwy⟩,
        fun ⟨y, hyM, hyx, hwy⟩ ↦ ⟨⟨y, hyM⟩, hyx, hwy⟩⟩).symm ▸ u.2
  have hOmega : ZFSet.omega ∈ M := by
    obtain ⟨I, ⟨e, heI, he0⟩, hind⟩ := (realize_zfInfinity_iff S).1
      (hmod.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    have h0I : (∅ : ZFSet.{u}) ∈ I.1 := ((ZFSet.IsTransitiveClass.forall_mem_notMem_iff_eq_empty
      (M := M) e.2).1 fun w _ hw ↦ he0 ⟨w, htr e.2 hw⟩ hw) ▸ heI
    have hnatI : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ I.1 := fun n ↦ by
      induction n with
      | zero => simpa [Ordinal.toZFSet_zero] using h0I
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
        obtain ⟨s, hsI, hs⟩ := hind ⟨_, htr I.2 ih⟩ ih
        have hs_eq : s.1 = insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet :=
          ZFSet.ext fun w ↦ by
            rw [ZFSet.mem_insert_iff, or_comm]
            refine ⟨fun hws ↦ ?_, fun hw ↦ ?_⟩
            · simpa only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero,
                Matrix.cons_val_one, Subtype.ext_iff] using (hs ⟨w, htr s.2 hws⟩).1 hws
            · exact (hs ⟨w, hw.elim (htr (htr I.2 ih) ·) (· ▸ htr I.2 ih)⟩).2
                (hw.elim Or.inl (fun h ↦ Or.inr (Subtype.ext h)))
        exact hs_eq ▸ hsI
    obtain ⟨ω', hω'⟩ := (realize_kpSep_iff S 0 (isFiniteOrdinalFormula.substBound ![&1])).1
      (hmod.realize_of_mem _ (.inl (.inr ⟨0, isFiniteOrdinalFormula.substBound ![&1], rfl⟩)))
      default I
    have hω_eq : ω'.1 = ZFSet.omega := ZFSet.ext fun z ↦ ⟨fun hz ↦ by
        have hzM := htr ω'.2 hz; have hfin := ((hω' ⟨z, hzM⟩).1 hz).2
        rw [realize_subst1, realize_bvar_M, fin_snoc0, fin_snoc1] at hfin
        exact (realize_isFiniteOrdinalFormula_class_iff ⟨z, hzM⟩).1 hfin,
      fun hz ↦ by
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (ZFSet.omega_eq_toZFSet_omega0 ▸ hz)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho; have hzI := hnatI n; have hzM := htr I.2 hzI
        refine (hω' ⟨_, hzM⟩).2 ⟨hzI, ?_⟩; rw [realize_subst1, realize_bvar_M, fin_snoc0, fin_snoc1]
        exact (realize_isFiniteOrdinalFormula_class_iff ⟨_, hzM⟩).2
          (ZFSet.omega_eq_toZFSet_omega0 ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 ho)⟩
    exact hω_eq ▸ ω'.2
  have hPow : M.SatisfiesPowerset := fun x hx ↦ by
    obtain ⟨p, hp⟩ := (realize_zfPowerset_iff S).1
      (hmod.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))) ⟨x, hx⟩
    have hp_eq : p.1 = x.powerset.sep (· ∈ M) := ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep, ZFSet.mem_powerset]
      exact ⟨fun hzp ↦ ⟨fun w hwz ↦ ((hp ⟨z, htr p.2 hzp⟩).1 hzp) ⟨w, htr (htr p.2 hzp) hwz⟩ hwz,
        htr p.2 hzp⟩, fun ⟨hzx, hzM⟩ ↦ (hp ⟨z, hzM⟩).2 fun w hwz ↦ hzx hwz⟩
    exact hp_eq ▸ p.2
  have hComp : M.SatisfiesComprehension := by
    rw [ZFClass.satisfiesComprehension_iff_boundedFormula]; intro x hx φ
    obtain ⟨k, q, θ', hθ'⟩ := factor_class_lift φ ⟨x, hx⟩
    have hθ'' (z : M) : θ'.Realize Empty.elim (Fin.snoc (Fin.snoc q ⟨x, hx⟩) (toS z)) ↔
        φ.Realize id ![z] := by
      have h := hθ' ![z]
      rw [show (fun i : Fin 1 ↦ (⟨(![z] i).1, (![z] i).2⟩ : S)) = ![toS z] from
        funext fun i ↦ by fin_cases i; rfl, fin_append_snoc1] at h; exact h
    obtain ⟨b, hb⟩ := (realize_kpSep_iff S k θ').1
      (hmod.realize_of_mem _ (.inl (.inr ⟨k, θ', rfl⟩))) q ⟨x, hx⟩
    have hb_eq : b.1 = x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) :=
      ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun hzb ↦ let hzM := htr b.2 hzb; let h := (hb ⟨z, hzM⟩).1 hzb
          ⟨h.1, hzM, (hθ'' ⟨z, hzM⟩).1 h.2⟩,
          fun ⟨hzx, hzM, hφ⟩ ↦ (hb ⟨z, hzM⟩).2 ⟨hzx, (hθ'' ⟨z, hzM⟩).2 hφ⟩⟩
    exact hb_eq ▸ b.2
  have hSdiff : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M := fun x y hx hy ↦
    (show x.sep (fun z ↦ z ∉ y) = x \ y by ext; simp [ZFSet.mem_sdiff]) ▸
      ((ZFClass.IsClassDefinable.of_mem_const 0 ⟨y, hy⟩).not.sep_mem htr hComp hx)
  have hProd : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M := fun x y hx hy ↦ by
    have h_eq : (((x ∪ y).powerset.sep (· ∈ M)).powerset.sep (· ∈ M)).sep
        (fun z ↦ ∃ a b : M, a.1 ∈ x ∧ b.1 ∈ y ∧ z = ZFSet.pair a.1 b.1) = ZFSet.prod x y := by
      ext z; simp only [ZFSet.mem_sep, ZFSet.mem_powerset, ZFSet.mem_prod]
      refine ⟨fun ⟨_, a, b, ha, hb, hz⟩ ↦ ⟨a.1, ha, b.1, hb, hz⟩, ?_⟩
      rintro ⟨a, ha, b, hb, rfl⟩; have haM := htr hx ha; have hbM := htr hy hb
      refine ⟨⟨fun w hw ↦ ?_, hUpair (hSing haM) (hUpair haM hbM)⟩, ⟨a, haM⟩, ⟨b, hbM⟩, ha, hb, rfl⟩
      rw [ZFSet.mem_sep, ZFSet.mem_powerset]
      rcases (ZFSet.mem_insert_iff.1 hw) with rfl | hw
      · exact ⟨fun t ht ↦ ZFSet.mem_union.2 (.inl (ZFSet.mem_singleton.1 ht ▸ ha)), hSing haM⟩
      · rw [ZFSet.mem_singleton] at hw; subst hw; exact ⟨fun t ht ↦ ZFSet.mem_union.2
          ((ZFSet.mem_pair.1 ht).elim (· ▸ .inl ha) (· ▸ .inr hb)), hUpair haM hbM⟩
    exact h_eq ▸ (ZFClass.IsClassDefinable.congr (fun xs ↦ by simp [Matrix.cons_val])
      (ZFClass.IsClassDefinable.ex <| ZFClass.IsClassDefinable.ex <|
        (ZFClass.IsClassDefinable.of_mem_const 1 ⟨x, hx⟩).and
          ((ZFClass.IsClassDefinable.of_mem_const 0 ⟨y, hy⟩).and
            ((ZFClass.isClassDefinable_isPair htr).relabel ![1, 0, 2])))).sep_mem htr hComp
      (hPow _ (hPow _ (ZFSet.sUnion_pair x y ▸ hSUnion (hUpair hx hy))))
  have hRepl : M.SatisfiesReplacement := by
    rw [ZFClass.satisfiesReplacement_iff_boundedFormula]; intro x hx ψ huniq
    obtain ⟨k, q, θ', hθ'⟩ := factor_class_lift ψ ⟨x, hx⟩
    have hθ'' (a b : M) : θ'.Realize Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc q (toS ⟨x, hx⟩)) (toS a)) (toS b)) ↔
        ψ.Realize id ![a, b] := by
      have h := hθ' ![a, b]
      rw [show (fun i : Fin 2 ↦ (⟨(![a, b] i).1, (![a, b] i).2⟩ : S)) = ![toS a, toS b] from
        funext fun i ↦ by fin_cases i <;> rfl, fin_append_snoc2] at h; exact h
    obtain ⟨b, hb⟩ := (realize_zfReplacementSentence_iff S k θ').1
      (hmod.realize_of_mem _ (.inr ⟨k, θ', rfl⟩)) q ⟨x, hx⟩ fun a ha ↦ by
        obtain ⟨b, hb, hbu⟩ := huniq ⟨a.1, a.2⟩ ha
        exact ⟨toS b, (hθ'' ⟨a.1, a.2⟩ b).2 hb, fun b' hb' ↦ Subtype.ext (congrArg Subtype.val
          (hbu ⟨b'.1, b'.2⟩ ((hθ'' ⟨a.1, a.2⟩ ⟨b'.1, b'.2⟩).1 hb')))⟩
    refine ⟨b.1, b.2, fun z ↦ ⟨fun hz ↦ ?_, fun ⟨hzM, a, hax, hψ⟩ ↦ ?_⟩⟩
    · have hzM := htr b.2 hz; obtain ⟨a, hax, h1⟩ := (hb ⟨z, hzM⟩).1 hz
      exact ⟨hzM, ⟨a.1, a.2⟩, hax, (hθ'' ⟨a.1, a.2⟩ ⟨z, hzM⟩).1 h1⟩
    · exact (hb ⟨z, hzM⟩).2 ⟨toS a, hax, (hθ'' a ⟨z, hzM⟩).2 hψ⟩
  exact ⟨htr, ⟨hEmpty, hOmega, hUpair, hSUnion, hSdiff, hProd⟩, hPow, hComp, hRepl⟩

/-- Every transitive class whose `ZFSet.classSubstructure` models `acSentence` satisfies
`ZFClass.SatisfiesChoice`. -/
theorem satisfiesChoice_of_transitive_models_acSentence {M : ZFClass.{u}}
    (htr : M.IsTransitiveClass)
    (hac : ZFSet.classSubstructure (M : Set ZFSet.{u}) ⊨ acSentence) : M.SatisfiesChoice := by
  have instTr : ZFSet.IsTransitiveClass (M : Set ZFSet.{u}) := ⟨htr⟩
  simp only [realize_acSentence_iff, ← realize_isKuratowskiPairFormula_iff,
    ← realize_hasPairFormula_iff] at hac
  intro x hxM hx0; obtain ⟨c, hc1, hc2⟩ := hac ⟨x, hxM⟩ fun ⟨e, hex, he⟩ ↦ hx0
    (((ZFSet.IsTransitiveClass.forall_mem_notMem_iff_eq_empty (M := M) e.2).1
      fun w _ hw ↦ he ⟨w, htr e.2 hw⟩ hw) ▸ hex)
  have hpair_mem {p : ZFSet.{u}} (hp : p ∈ c.1) : ∃ a ∈ x, ∃ y ∈ a, p = ZFSet.pair a y := by
    obtain ⟨a, hax, y, hya, hkp⟩ := hc1 ⟨p, htr c.2 hp⟩ hp
    exact ⟨a.1, hax, y.1, hya, (realize_isKuratowskiPairFormula_class_iff a y _).1 hkp⟩
  refine ⟨c.1, c.2, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a _ y hp ↦ ?_⟩
  · obtain ⟨a, hax, y, hya, rfl⟩ := hpair_mem hp
    exact ZFSet.pair_mem_prod.2 ⟨hax, ZFSet.mem_sUnion.2 ⟨a, hax, hya⟩⟩
  · obtain ⟨y, hy, hyu⟩ := hc2 ⟨a, htr hxM ha⟩ ha
    refine ⟨y.1, (realize_hasPairFormula_class_iff c ⟨a, htr hxM ha⟩ y).1 hy, fun y' hy'c ↦ ?_⟩
    obtain ⟨a', _, w', hw'a, hpair⟩ := hpair_mem hy'c; obtain ⟨h1, h2⟩ := ZFSet.pair_injective hpair
    have hy'M : y' ∈ M := h2 ▸ htr (htr hxM ha) (h1 ▸ hw'a)
    exact congrArg Subtype.val
      (hyu ⟨y', hy'M⟩ ((realize_hasPairFormula_class_iff c ⟨a, htr hxM ha⟩ ⟨y', hy'M⟩).2 hy'c))
  · obtain ⟨a', _, y', hy'a, hpair⟩ := hpair_mem hp; obtain ⟨h1, h2⟩ := ZFSet.pair_injective hpair
    exact h2 ▸ h1 ▸ hy'a

/-- There exists a countable transitive set `M : ZFSet.{0}` of cardinality `ℵ₀` whose class
`(M : ZFClass.{0})` is a transitive `ZFC`-model class. -/
theorem exists_countable_transitive_isZFCModel :
    ∃ M : ZFSet.{0}, M.IsTransitive ∧ M.card = Cardinal.aleph0 ∧
      ZFClass.IsZFCModel (M : ZFClass.{0}) ∧ Set.Countable (M : ZFClass.{0}) := by
  obtain ⟨M, htr, hcard, _, heq⟩ := ZFSet.exists_countable_transitive_elementarilyEquivalent.{0}
  have hmod_zf : ZFSet.classSubstructure (M : Set ZFSet.{0}) ⊨ zfTheory :=
    (Theory.model_iff zfTheory).2 fun σ hσ ↦ (ZFSet.toSubstructure_def M) ▸
      (heq.realize_sentence σ).2 (zfSet_models_zfTheory.realize_of_mem σ hσ)
  have hmod_ac : ZFSet.classSubstructure (M : Set ZFSet.{0}) ⊨ acSentence :=
    (ZFSet.toSubstructure_def M) ▸ (heq.realize_sentence acSentence).2 zfSet_models_acSentence
  have htr_class : ZFClass.IsTransitiveClass (M : ZFClass.{0}) :=
    fun _ hx _ hy ↦ htr.mem_trans hy hx
  have hcnt : Set.Countable (M : ZFClass.{0}) := by
    rw [Set.Countable, ← Cardinal.mk_le_aleph0_iff]; simp [ZFSet.cardinalMk_coe_sort, hcard]
  exact ⟨M, htr, hcard, ⟨isZFModel_of_transitive_models_zfTheory htr_class hmod_zf,
    satisfiesChoice_of_transitive_models_acSentence htr_class hmod_ac⟩, hcnt⟩

end ReflectionAndModels

/-! ### 5. Internal Combinators in Models of `zfTheory` -/

section ZFCombinators
variable {M : Type*} [Language.setTheory.Structure M] [hM : M ⊨ zfTheory]

/-- Extensionality in any model of `zfTheory`. -/
theorem zf_ext {x y : M} (h : ∀ z : M, RelMem z x ↔ RelMem z y) : x = y :=
  (realize_kpExt_iff M).1 (hM.realize_of_mem _ (.inl (.inl (.inl rfl)))) x y h
/-- Existence of an empty set in any model of `zfTheory`. -/
theorem zf_empty : ∃ e : M, EmptyM e :=
  (realize_kpEmpty_iff M).1 (hM.realize_of_mem _ (.inl (.inl (.inr (.inl rfl)))))
/-- Unordered pairing in any model of `zfTheory`. -/
theorem zf_upair (x y : M) : ∃ p : M, UpairM x y p :=
  (realize_kpPair_iff M).1 (hM.realize_of_mem _ (.inl (.inl (.inr (.inr (.inl rfl)))))) x y
/-- Singletons in any model of `zfTheory`. -/
theorem zf_sing (x : M) : ∃ s : M, SingM x s :=
  let ⟨s, hs⟩ := zf_upair x x; ⟨s, fun z ↦ (hs z).trans (iff_of_eq (or_self _))⟩
/-- Kuratowski ordered pairs in any model of `zfTheory`. -/
theorem zf_pair (x y : M) : ∃ p : M, PairM x y p :=
  let ⟨u, hu⟩ := zf_sing x; let ⟨v, hv⟩ := zf_upair x y; let ⟨p, hp⟩ := zf_upair u v
  ⟨p, u, v, hu, hv, hp⟩
/-- Injectivity of Kuratowski ordered pairs in any model of `zfTheory`. -/
theorem zf_pair_inj {a₁ b₁ a₂ b₂ p : M} (h₁ : PairM a₁ b₁ p) (h₂ : PairM a₂ b₂ p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := h₁; obtain ⟨u₂, v₂, hu₂, hv₂, hp₂⟩ := h₂
  have ha : a₁ = a₂ := by
    rcases (hp₂ u₁).1 ((hp₁ u₁).2 (.inl rfl)) with rfl | rfl
    · exact (hu₂ a₁).1 ((hu₁ a₁).2 rfl)
    · exact ((hu₁ a₂).1 ((hv₂ a₂).2 (.inl rfl))).symm
  refine ⟨ha, ?_⟩; subst ha; have hu : u₁ = u₂ := zf_ext fun z ↦ (hu₁ z).trans (hu₂ z).symm
  subst hu; rcases (hp₂ v₁).1 ((hp₁ v₁).2 (.inr rfl)) with rfl | rfl
  · rcases (hp₁ v₂).1 ((hp₂ v₂).2 (.inr rfl)) with h21 | h21 <;>
      exact ((hu₁ b₁).1 ((hv₁ b₁).2 (.inr rfl))).trans
        ((hu₁ b₂).1 (h21 ▸ (hv₂ b₂).2 (.inr rfl))).symm
  · rcases (hv₂ b₁).1 ((hv₁ b₁).2 (.inr rfl)) with rfl | hbb
    · exact ((hv₁ b₂).1 ((hv₂ b₂).2 (.inr rfl))).elim (·.symm) (·.symm)
    · exact hbb
/-- Unary union `⋃₀ x` in any model of `zfTheory`. -/
theorem zf_sUnion (x : M) : ∃ u : M, SUnionM x u :=
  (realize_kpUni_iff M).1 (hM.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inl rfl))))))) x
/-- Binary union `x ∪ y` in any model of `zfTheory`. -/
theorem zf_binUnion (x y : M) : ∃ u : M, BinUnionM x y u :=
  let ⟨p, hp⟩ := zf_upair x y; let ⟨u, hu⟩ := zf_sUnion p
  ⟨u, fun z ↦ (hu z).trans ⟨fun ⟨w, hw, hzw⟩ ↦ ((hp w).1 hw).elim (· ▸ .inl hzw) (· ▸ .inr hzw),
    fun h ↦ h.elim (fun hz ↦ ⟨x, (hp x).2 (.inl rfl), hz⟩) (fun hz ↦ ⟨y, (hp y).2 (.inr rfl), hz⟩)⟩⟩
/-- Set-theoretic successor `x ∪ {x}` in any model of `zfTheory`. -/
theorem zf_succ (x : M) : ∃ s : M, SuccM x s :=
  let ⟨sg, hsg⟩ := zf_sing x; let ⟨s, hs⟩ := zf_binUnion x sg
  ⟨s, fun z ↦ (hs z).trans (or_congr_right (hsg z))⟩
/-- Powerset `𝒫(x)` in any model of `zfTheory`. -/
theorem zf_powerset (x : M) : ∃ p : M, PowersetM x p :=
  (realize_zfPowerset_iff M).1
    (hM.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))) x
/-- Existence of an inductive set in any model of `zfTheory`. -/
theorem zf_infinity : ∃ x : M, IsInductiveM x :=
  let ⟨x, ⟨e, hex, he⟩, hind⟩ := (realize_zfInfinity_iff M).1
    (hM.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  ⟨x, ⟨e, he, hex⟩, fun y hy ↦ let ⟨s, hsx, hs⟩ := hind y hy; ⟨s, hs, hsx⟩⟩
/-- Set-level foundation in any model of `zfTheory`. -/
theorem zf_foundation {x : M} (hne : ∃ z : M, RelMem z x) :
    ∃ y : M, RelMem y x ∧ ∀ z : M, RelMem z y → ¬ RelMem z x :=
  (realize_zfFoundation_iff M).1
    (hM.realize_of_mem _ (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))) x hne
/-- Full separation schema in any model of `zfTheory`. -/
theorem zf_sep {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty (k + 2))
    (p : Fin k → M) (a : M) : ∃ b : M, ∀ z : M, RelMem z b ↔
      RelMem z a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z) :=
  (realize_kpSep_iff M k φ).1 (hM.realize_of_mem _ (.inl (.inr ⟨k, φ, rfl⟩))) p a
/-- Replacement schema in any model of `zfTheory`. -/
theorem zf_repl {k : ℕ} (φ : Language.setTheory.BoundedFormula Empty (k + 3))
    (p : Fin k → M) (a : M) (huniq : ∀ x : M, RelMem x a →
      ∃! y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)) :
    ∃ b : M, ∀ z : M, RelMem z b ↔
      ∃ x : M, RelMem x a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) z) :=
  (realize_zfReplacementSentence_iff M k φ).1 (hM.realize_of_mem _ (.inr ⟨k, φ, rfl⟩)) p a huniq
/-- Irreflexivity of `RelMem` in any model of `zfTheory`. -/
theorem zf_mem_irrefl (x : M) : ¬ RelMem x x := fun hxx ↦ by
  obtain ⟨s, hs⟩ := zf_sing x; obtain ⟨y, hy, hdisj⟩ := zf_foundation ⟨x, (hs x).2 rfl⟩
  have hyx : y = x := (hs y).1 hy; subst hyx; exact hdisj y hxx ((hs y).2 rfl)
/-- Asymmetry of `RelMem` in any model of `zfTheory`. -/
theorem zf_mem_asym {x y : M} (hxy : RelMem x y) : ¬ RelMem y x := fun hyx ↦ by
  obtain ⟨p, hp⟩ := zf_upair x y; obtain ⟨w, hw, hdisj⟩ := zf_foundation ⟨x, (hp x).2 (.inl rfl)⟩
  rcases (hp w).1 hw with rfl | rfl
  · exact hdisj y hyx ((hp y).2 (.inr rfl))
  · exact hdisj x hxy ((hp x).2 (.inl rfl))

end ZFCombinators

end Papers.arxiv_2309_11634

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

public import Papers.arxiv_2309_11634.ZFTheory

/-!
# First-Order Statements of Shoe Division, Sock Division, Sock Bundles, and Divisibility

Syntactic `Language.setTheory` formulas and sentences (along with semantic predicates and
`realize_*_iff` equivalences) formalizing every first-order claim and open question in Patrick
Lutz, *"Conway and Doyle Can Divide by Three, But I Can't"* (`arXiv:2309.11634`):

- **Set-theoretic building blocks**: ordered pairs (`HasPairM`), Cartesian products (`ProdM`),
  functions (`FuncOnM`), bijections (`BijectionM`), equinumerosity (`EquinM`), finite ordinals
  (`NatM`, `OmegaM`), sock bundles (`SockBundleM`), indexed unions (`FamilyUnionM`),
  trivializability (`TrivializableSockBundleM`), and linear orders (`LinearOrderM`).
- **Sentences**: `shoeDivisionSentence`, `shoeDivisionOmegaSentence`, `sockDivisionSentence`,
  `mulEqRepeatedAddSentence`, `countableChoiceForSizeSentence`,
  `allSockBundlesTrivializableSentence`, `linearOrderSockBundleTrivializableSentence`,
  `strongImpWeakDivisibleSentence`, `weakImpStrongDivisibleSentence`,
  `strongIffWeakDivisibleSentence`, `SockGeometryQuestionZF`, and `DivisibilityQuestionZF`.

## Source correspondence

- `conway_dividing.tex`:
  - Theorem 1 (`thm-shoe_division`, lines 55–58, 95–97): `shoeDivisionSentence`,
    `shoeDivisionOmegaSentence`.
  - §2 Definition & Theorem 2 (`thm-sock_division`, lines 99–114): `sockDivisionSentence`,
    `countableChoiceForSizeSentence`.
  - §3 Definition & Theorem 3 (`thm-sock_multiplication`, lines 190–199):
    `mulEqRepeatedAddSentence`.
  - §3 Sock Geometry (lines 224–255): `allSockBundlesTrivializableSentence`,
    `linearOrderSockBundleTrivializableSentence`, `SockGeometryQuestionZF`.
  - §3 Divisibility (lines 262–273): `strongImpWeakDivisibleSentence`,
    `weakImpStrongDivisibleSentence`, `strongIffWeakDivisibleSentence`, `DivisibilityQuestionZF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-! ### 1. Realization Helpers for Bounded Substitution -/

section SubstHelpers

private lemma fin_snoc0 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
private lemma fin_snoc1 {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc2 {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc3 {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc7 {α : Type*} (a b c d e f g h : α) :
    Fin.snoc ![a, b, c, d, e, f, g] h = ![a, b, c, d, e, f, g, h] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc8 {α : Type*} (a b c d e f g h i₀ : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h] i₀ = ![a, b, c, d, e, f, g, h, i₀] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc9 {α : Type*} (a b c d e f g h i₀ j : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i₀] j = ![a, b, c, d, e, f, g, h, i₀, j] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc10 {α : Type*} (a b c d e f g h i₀ j k : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i₀, j] k = ![a, b, c, d, e, f, g, h, i₀, j, k] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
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

private lemma vec_eq_empty_elim {M : Type*} : (default : Empty → M) = Empty.elim :=
  Subsingleton.elim _ _

end SubstHelpers

/-! ### 2. Semantic Set-Theoretic Predicates in `Language.setTheory` Structures -/

section SemanticPredicates
variable {M : Type*} [Language.setTheory.Structure M]

/-- Membership of the Kuratowski pair `⟨x, y⟩` inside relation `f`. -/
def HasPairM (f x y : M) : Prop := ∃ p : M, RelMem p f ∧ PairM x y p
@[simp] theorem hasPairM_iff (f x y : M) :
    HasPairM f x y ↔ ∃ p : M, RelMem p f ∧ PairM x y p := by rfl
theorem hasPairM_iff_realize (f x y : M) :
    HasPairM f x y ↔ hasPairFormula.Realize Empty.elim ![f, x, y] := by
  simp only [HasPairM, relMem_iff, pairM_iff_realize, realize_hasPairFormula_iff]

/-- Internal Cartesian product `P = A × B`. -/
def ProdM (A B P : M) : Prop :=
  (∀ a : M, RelMem a A → ∀ b : M, RelMem b B → HasPairM P a b) ∧
    (∀ z : M, RelMem z P → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b z)
@[simp] theorem prodM_iff (A B P : M) :
    ProdM A B P ↔ (∀ a : M, RelMem a A → ∀ b : M, RelMem b B → HasPairM P a b) ∧
      (∀ z : M, RelMem z P → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b z) := by rfl

/-- Internal function `f : A → B` on domain `A` into codomain `B`. -/
def FuncOnM (A B f : M) : Prop :=
  (∀ p : M, RelMem p f → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b p) ∧
  (∀ a : M, RelMem a A → ∃ b : M, RelMem b B ∧ HasPairM f a b) ∧
  (∀ a : M, RelMem a A → ∀ b₁ : M, RelMem b₁ B → ∀ b₂ : M, RelMem b₂ B →
    HasPairM f a b₁ → HasPairM f a b₂ → b₁ = b₂)
@[simp] theorem funcOnM_iff (A B f : M) :
    FuncOnM A B f ↔
      (∀ p : M, RelMem p f → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b B ∧ PairM a b p) ∧
      (∀ a : M, RelMem a A → ∃ b : M, RelMem b B ∧ HasPairM f a b) ∧
      (∀ a : M, RelMem a A → ∀ b₁ : M, RelMem b₁ B → ∀ b₂ : M, RelMem b₂ B →
        HasPairM f a b₁ → HasPairM f a b₂ → b₁ = b₂) := by rfl

/-- Internal bijection `f : A ≃ B`. -/
def BijectionM (A B f : M) : Prop :=
  FuncOnM A B f ∧
  (∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → ∀ b : M, RelMem b B →
    HasPairM f a₁ b → HasPairM f a₂ b → a₁ = a₂) ∧
  (∀ b : M, RelMem b B → ∃ a : M, RelMem a A ∧ HasPairM f a b)
@[simp] theorem bijectionM_iff (A B f : M) :
    BijectionM A B f ↔
      FuncOnM A B f ∧
      (∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → ∀ b : M, RelMem b B →
        HasPairM f a₁ b → HasPairM f a₂ b → a₁ = a₂) ∧
      (∀ b : M, RelMem b B → ∃ a : M, RelMem a A ∧ HasPairM f a b) := by rfl

/-- Internal equinumerosity `|A| = |B|`. -/
def EquinM (A B : M) : Prop := ∃ f : M, BijectionM A B f
@[simp] theorem equinM_iff (A B : M) : EquinM A B ↔ ∃ f : M, BijectionM A B f := by rfl

/-- Internal natural number predicate `NatM n x` (`x` is the finite von Neumann ordinal `n`). -/
def NatM : ℕ → M → Prop
  | 0, x => EmptyM x
  | n + 1, x => ∃ y : M, NatM n y ∧ SuccM y x
@[simp] theorem natM_zero_iff (x : M) : NatM 0 x ↔ EmptyM x := by rfl
@[simp] theorem natM_succ_iff (n : ℕ) (x : M) :
    NatM (n + 1) x ↔ ∃ y : M, NatM n y ∧ SuccM y x := by rfl

/-- Internal finite-ordinal predicate (`isFiniteOrdinalFormula`). -/
def IsFiniteOrdinalM (x : M) : Prop := isFiniteOrdinalFormula.Realize Empty.elim ![x]
theorem isFiniteOrdinalM_def (x : M) :
    IsFiniteOrdinalM x = isFiniteOrdinalFormula.Realize Empty.elim ![x] := by rfl

/-- Internal von Neumann `ω` predicate (`ω` consists precisely of all finite ordinals). -/
def OmegaM (ω : M) : Prop := ∀ z : M, RelMem z ω ↔ IsFiniteOrdinalM z
@[simp] theorem omegaM_iff (ω : M) : OmegaM ω ↔ ∀ z : M, RelMem z ω ↔ IsFiniteOrdinalM z := by rfl

/-- Internal `nM`-sock bundle `X = {X_a}_{a ∈ A}` of pairwise disjoint sets of size `nM`. -/
def SockBundleM (nM A X : M) : Prop :=
  (∀ p : M, RelMem p X → ∃ a : M, RelMem a A ∧ ∃ x : M, PairM a x p) ∧
  (∀ a : M, RelMem a A → ∃ x : M, HasPairM X a x) ∧
  (∀ a : M, RelMem a A → ∀ x₁ x₂ : M, HasPairM X a x₁ → HasPairM X a x₂ → x₁ = x₂) ∧
  (∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → a₁ ≠ a₂ →
    ∀ x₁ x₂ : M, HasPairM X a₁ x₁ → HasPairM X a₂ x₂ → ∀ z : M, RelMem z x₁ → ¬ RelMem z x₂) ∧
  (∀ a : M, RelMem a A → ∀ x : M, HasPairM X a x → EquinM x nM)
@[simp] theorem sockBundleM_iff (nM A X : M) : SockBundleM nM A X ↔
    (∀ p : M, RelMem p X → ∃ a : M, RelMem a A ∧ ∃ x : M, PairM a x p) ∧
    (∀ a : M, RelMem a A → ∃ x : M, HasPairM X a x) ∧
    (∀ a : M, RelMem a A → ∀ x₁ x₂ : M, HasPairM X a x₁ → HasPairM X a x₂ → x₁ = x₂) ∧
    (∀ a₁ : M, RelMem a₁ A → ∀ a₂ : M, RelMem a₂ A → a₁ ≠ a₂ →
      ∀ x₁ x₂ : M, HasPairM X a₁ x₁ → HasPairM X a₂ x₂ → ∀ z : M, RelMem z x₁ → ¬ RelMem z x₂) ∧
    (∀ a : M, RelMem a A → ∀ x : M, HasPairM X a x → EquinM x nM) := by rfl

/-- Internal indexed union `U = ⋃_{a ∈ A} X_a` of a family `X` over `A`. -/
def FamilyUnionM (A X U : M) : Prop :=
  ∀ z : M, RelMem z U ↔ ∃ a : M, RelMem a A ∧ ∃ x : M, HasPairM X a x ∧ RelMem z x
@[simp] theorem familyUnionM_iff (A X U : M) : FamilyUnionM A X U ↔
    ∀ z : M, RelMem z U ↔ ∃ a : M, RelMem a A ∧ ∃ x : M, HasPairM X a x ∧ RelMem z x := by rfl

/-- Internal trivializability of an `nM`-sock bundle `X` over `A`. -/
def TrivializableSockBundleM (nM A X : M) : Prop :=
  ∃ U P f : M, FamilyUnionM A X U ∧ ProdM A nM P ∧ BijectionM U P f ∧
    ∀ a : M, RelMem a A → ∀ x : M, ∀ z : M, RelMem z x → HasPairM X a x →
      ∃ k : M, RelMem k nM ∧ ∃ p : M, PairM a k p ∧ HasPairM f z p
@[simp] theorem trivializableSockBundleM_iff (nM A X : M) : TrivializableSockBundleM nM A X ↔
    ∃ U P f : M, FamilyUnionM A X U ∧ ProdM A nM P ∧ BijectionM U P f ∧
      ∀ a : M, RelMem a A → ∀ x : M, ∀ z : M, RelMem z x → HasPairM X a x →
        ∃ k : M, RelMem k nM ∧ ∃ p : M, PairM a k p ∧ HasPairM f z p := by rfl

/-- Internal non-strict linear order relation `R ⊆ A × A` on `A`. -/
def LinearOrderM (A R : M) : Prop :=
  (∀ p : M, RelMem p R → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b A ∧ PairM a b p) ∧
  (∀ a : M, RelMem a A → HasPairM R a a) ∧
  (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → HasPairM R a b → HasPairM R b a → a = b) ∧
  (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → ∀ c : M, RelMem c A →
    HasPairM R a b → HasPairM R b c → HasPairM R a c) ∧
  (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → HasPairM R a b ∨ HasPairM R b a)
@[simp] theorem linearOrderM_iff (A R : M) : LinearOrderM A R ↔
    (∀ p : M, RelMem p R → ∃ a : M, RelMem a A ∧ ∃ b : M, RelMem b A ∧ PairM a b p) ∧
    (∀ a : M, RelMem a A → HasPairM R a a) ∧
    (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → HasPairM R a b → HasPairM R b a → a = b) ∧
    (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → ∀ c : M, RelMem c A →
      HasPairM R a b → HasPairM R b c → HasPairM R a c) ∧
    (∀ a : M, RelMem a A → ∀ b : M, RelMem b A → HasPairM R a b ∨ HasPairM R b a) := by rfl

/-- Internal strong divisibility of `A` by `nM`. -/
def IsStronglyDivisibleM (nM A : M) : Prop := ∃ B P : M, ProdM B nM P ∧ EquinM A P
@[simp] theorem isStronglyDivisibleM_iff (nM A : M) :
    IsStronglyDivisibleM nM A ↔ ∃ B P : M, ProdM B nM P ∧ EquinM A P := by rfl

/-- Internal weak divisibility of `A` by `nM`. -/
def IsWeaklyDivisibleM (nM A : M) : Prop :=
  ∃ B X U : M, SockBundleM nM B X ∧ FamilyUnionM B X U ∧ EquinM A U
@[simp] theorem isWeaklyDivisibleM_iff (nM A : M) : IsWeaklyDivisibleM nM A ↔
    ∃ B X U : M, SockBundleM nM B X ∧ FamilyUnionM B X U ∧ EquinM A U := by rfl

end SemanticPredicates

/-! ### 3. Syntactic Building-Block Formulas in `Language.setTheory` -/

section SyntacticFormulas

/-- Formula `isProdFormula` (`![A, B, P]`) asserting `P = A × B`. -/
def isProdFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdAllMem (&0) (bdAllMem (&1) (bdExMem (&2)
    (isKuratowskiPairFormula.substBound ![&3, &4, &5]))) ⊓
  bdAllMem (&2) (bdExMem (&0) (bdExMem (&1)
    (isKuratowskiPairFormula.substBound ![&4, &5, &3])))

theorem isProdFormula_def : isProdFormula =
    bdAllMem (&0) (bdAllMem (&1) (bdExMem (&2)
      (isKuratowskiPairFormula.substBound ![&3, &4, &5]))) ⊓
    bdAllMem (&2) (bdExMem (&0) (bdExMem (&1)
      (isKuratowskiPairFormula.substBound ![&4, &5, &3]))) := by rfl

@[simp] theorem realize_isProdFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A B P : M) : isProdFormula.Realize Empty.elim ![A, B, P] ↔ ProdM A B P := by
  simp only [isProdFormula, BoundedFormula.realize_inf, realize_bdAllMem, realize_bdExMem,
    realize_subst3, fin_snoc3, fin_snoc4, fin_snoc5, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← relMem_iff, prodM_iff,
    hasPairM_iff]

/-- Formula `isFuncOnFormula` (`![A, B, f]`) asserting `f : A → B`. -/
def isFuncOnFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdAllMem (&2) (bdExMem (&0) (bdExMem (&1)
    (isKuratowskiPairFormula.substBound ![&4, &5, &3]))) ⊓
  bdAllMem (&0) (bdExMem (&1) (hasPairFormula.substBound ![&2, &3, &4])) ⊓
  bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&1)
    ((hasPairFormula.substBound ![&2, &3, &4] ⊓ hasPairFormula.substBound ![&2, &3, &5]) ⟹
      (&4 =' &5))))

theorem isFuncOnFormula_def : isFuncOnFormula =
    bdAllMem (&2) (bdExMem (&0) (bdExMem (&1)
      (isKuratowskiPairFormula.substBound ![&4, &5, &3]))) ⊓
    bdAllMem (&0) (bdExMem (&1) (hasPairFormula.substBound ![&2, &3, &4])) ⊓
    bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&1)
      ((hasPairFormula.substBound ![&2, &3, &4] ⊓ hasPairFormula.substBound ![&2, &3, &5]) ⟹
        (&4 =' &5)))) := by rfl

@[simp] theorem realize_isFuncOnFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A B f : M) : isFuncOnFormula.Realize Empty.elim ![A, B, f] ↔ FuncOnM A B f := by
  simp only [isFuncOnFormula, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, realize_bdAllMem, realize_bdExMem, realize_subst3,
    fin_snoc3, fin_snoc4, fin_snoc5, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize,
    ← relMem_iff, funcOnM_iff, and_assoc, and_imp]

/-- Formula `isBijectionFormula` (`![A, B, f]`) asserting `f : A ≃ B`. -/
def isBijectionFormula : Language.setTheory.BoundedFormula Empty 3 :=
  isFuncOnFormula ⊓
  bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1)
    ((hasPairFormula.substBound ![&2, &3, &5] ⊓ hasPairFormula.substBound ![&2, &4, &5]) ⟹
      (&3 =' &4)))) ⊓
  bdAllMem (&1) (bdExMem (&0) (hasPairFormula.substBound ![&2, &4, &3]))

theorem isBijectionFormula_def : isBijectionFormula =
    isFuncOnFormula ⊓
    bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1)
      ((hasPairFormula.substBound ![&2, &3, &5] ⊓ hasPairFormula.substBound ![&2, &4, &5]) ⟹
        (&3 =' &4)))) ⊓
    bdAllMem (&1) (bdExMem (&0) (hasPairFormula.substBound ![&2, &4, &3])) := by rfl

@[simp] theorem realize_isBijectionFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A B f : M) : isBijectionFormula.Realize Empty.elim ![A, B, f] ↔ BijectionM A B f := by
  simp only [isBijectionFormula, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, realize_isFuncOnFormula_iff, realize_bdAllMem,
    realize_bdExMem, realize_subst3, fin_snoc3, fin_snoc4, fin_snoc5, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hasPairM_iff_realize,
    ← relMem_iff, bijectionM_iff, and_assoc, and_imp]

/-- Formula `equinFormula` (`![A, B]`) asserting `|A| = |B|`. -/
def equinFormula : Language.setTheory.BoundedFormula Empty 2 := isBijectionFormula.ex
theorem equinFormula_def : equinFormula = isBijectionFormula.ex := by rfl
@[simp] theorem realize_equinFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A B : M) : equinFormula.Realize Empty.elim ![A, B] ↔ EquinM A B := by
  simp only [equinFormula, BoundedFormula.realize_ex, fin_snoc2, realize_isBijectionFormula_iff,
    equinM_iff]

/-- Formula `isNatFormula n` (`![x]`) asserting `x` represents natural number `n`. -/
def isNatFormula : ℕ → Language.setTheory.BoundedFormula Empty 1
  | 0 => isEmptyFormula
  | n + 1 => ((isNatFormula n).substBound ![&1] ⊓ isSuccFormula.substBound ![&1, &0]).ex

@[simp] theorem realize_isNatFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (n : ℕ) (x : M) : (isNatFormula n).Realize Empty.elim ![x] ↔ NatM n x := by
  induction n generalizing x with
  | zero =>
    simp only [isNatFormula, realize_isEmptyFormula_iff, natM_zero_iff, emptyM_iff, relMem_iff]
  | succ n ih =>
    simp only [isNatFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_subst1, realize_subst2, fin_snoc1, realize_bvar_M, Matrix.cons_val_zero,
      Matrix.cons_val_one, realize_isSuccFormula_iff, ih, natM_succ_iff, succM_iff, relMem_iff]

/-- Formula `isOmegaFormula` (`![ω]`) asserting `ω` is the set of finite ordinals. -/
def isOmegaFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' (memFormula (&1) (&0) ⇔ isFiniteOrdinalFormula.substBound ![&1])
theorem isOmegaFormula_def :
    isOmegaFormula = ∀' (memFormula (&1) (&0) ⇔ isFiniteOrdinalFormula.substBound ![&1]) := by
  rfl
@[simp] theorem realize_isOmegaFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (ω : M) : isOmegaFormula.Realize Empty.elim ![ω] ↔ OmegaM ω := by
  simp only [isOmegaFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memFormula, realize_subst1, fin_snoc1, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, omegaM_iff, relMem_iff, isFiniteOrdinalM_def]

/-- Formula `isSockBundleFormula` (`![nM, A, X]`) asserting `X` is an `nM`-sock bundle over `A`. -/
def isSockBundleFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdAllMem (&2) (bdExMem (&1) (∃' (isKuratowskiPairFormula.substBound ![&4, &5, &3]))) ⊓
  bdAllMem (&1) (∃' (hasPairFormula.substBound ![&2, &3, &4])) ⊓
  bdAllMem (&1) (∀' ∀'
    ((hasPairFormula.substBound ![&2, &3, &4] ⊓ hasPairFormula.substBound ![&2, &3, &5]) ⟹
      (&4 =' &5))) ⊓
  bdAllMem (&1) (bdAllMem (&1) ((∼(&3 =' &4)) ⟹ ∀' ∀'
    ((hasPairFormula.substBound ![&2, &3, &5] ⊓ hasPairFormula.substBound ![&2, &4, &6]) ⟹
      bdAllMem (&5) (∼(memFormula (&7) (&6)))))) ⊓
  bdAllMem (&1) (∀' (hasPairFormula.substBound ![&2, &3, &4] ⟹
    equinFormula.substBound ![&4, &0]))

@[simp] theorem realize_isSockBundleFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (nM A X : M) : isSockBundleFormula.Realize Empty.elim ![nM, A, X] ↔ SockBundleM nM A X := by
  simp only [isSockBundleFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_bdAllMem, realize_bdExMem, realize_memFormula,
    realize_subst2, realize_subst3, fin_snoc3, fin_snoc4, fin_snoc5, fin_snoc6, fin_snoc7,
    realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← pairM_iff_realize, ← hasPairM_iff_realize, realize_equinFormula_iff, SockBundleM,
    ← relMem_iff, and_assoc, and_imp]

/-- Formula `isFamilyUnionFormula` (`![A, X, U]`) asserting `U = ⋃_{a ∈ A} X_a`. -/
def isFamilyUnionFormula : Language.setTheory.BoundedFormula Empty 3 :=
  ∀' (memFormula (&3) (&2) ⇔ bdExMem (&0) (∃'
    (hasPairFormula.substBound ![&1, &4, &5] ⊓ memFormula (&3) (&5))))

@[simp] theorem realize_isFamilyUnionFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A X U : M) : isFamilyUnionFormula.Realize Empty.elim ![A, X, U] ↔ FamilyUnionM A X U := by
  simp only [isFamilyUnionFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst3, fin_snoc3, fin_snoc4, fin_snoc5, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← hasPairM_iff_realize, familyUnionM_iff, relMem_iff]

/-- Formula `isTrivializableSockBundleFormula` (`![nM, A, X]`). -/
def isTrivializableSockBundleFormula : Language.setTheory.BoundedFormula Empty 3 :=
  ∃' ∃' ∃'
    (isFamilyUnionFormula.substBound ![&1, &2, &3] ⊓
     isProdFormula.substBound ![&1, &0, &4] ⊓
     isBijectionFormula.substBound ![&3, &4, &5] ⊓
     bdAllMem (&1) (∀' (bdAllMem (&7) (hasPairFormula.substBound ![&2, &6, &7] ⟹
       bdExMem (&0) (∃' (isKuratowskiPairFormula.substBound ![&6, &9, &10] ⊓
         hasPairFormula.substBound ![&5, &8, &10]))))))

@[simp] theorem realize_isTrivializableSockBundleFormula_iff {M : Type*}
    [Language.setTheory.Structure M] (nM A X : M) :
    isTrivializableSockBundleFormula.Realize Empty.elim ![nM, A, X] ↔
      TrivializableSockBundleM nM A X := by
  simp only [isTrivializableSockBundleFormula, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_bdAllMem, realize_bdExMem, realize_subst3, fin_snoc3, fin_snoc4, fin_snoc5, fin_snoc6,
    fin_snoc7, fin_snoc8, fin_snoc9, fin_snoc10, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realize_isFamilyUnionFormula_iff,
    realize_isProdFormula_iff, realize_isBijectionFormula_iff, ← pairM_iff_realize,
    ← hasPairM_iff_realize, TrivializableSockBundleM, ← relMem_iff, and_assoc]

/-- Formula `isLinearOrderFormula` (`![A, R]`) asserting `R` is a non-strict linear order on `A`. -/
def isLinearOrderFormula : Language.setTheory.BoundedFormula Empty 2 :=
  bdAllMem (&1) (bdExMem (&0) (bdExMem (&0)
    (isKuratowskiPairFormula.substBound ![&3, &4, &2]))) ⊓
  bdAllMem (&0) (hasPairFormula.substBound ![&1, &2, &2]) ⊓
  bdAllMem (&0) (bdAllMem (&0)
    ((hasPairFormula.substBound ![&1, &2, &3] ⊓ hasPairFormula.substBound ![&1, &3, &2]) ⟹
      (&2 =' &3))) ⊓
  bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&0)
    ((hasPairFormula.substBound ![&1, &2, &3] ⊓ hasPairFormula.substBound ![&1, &3, &4]) ⟹
      hasPairFormula.substBound ![&1, &2, &4]))) ⊓
  bdAllMem (&0) (bdAllMem (&0)
    (hasPairFormula.substBound ![&1, &2, &3] ⊔ hasPairFormula.substBound ![&1, &3, &2]))

@[simp] theorem realize_isLinearOrderFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A R : M) : isLinearOrderFormula.Realize Empty.elim ![A, R] ↔ LinearOrderM A R := by
  simp only [isLinearOrderFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_bdAllMem, realize_bdExMem,
    realize_subst3, fin_snoc2, fin_snoc3, fin_snoc4, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← pairM_iff_realize, ← hasPairM_iff_realize,
    ← relMem_iff, LinearOrderM, and_assoc, and_imp]

/-- Formula `isStronglyDivisibleFormula` (`![nM, A]`). -/
def isStronglyDivisibleFormula : Language.setTheory.BoundedFormula Empty 2 :=
  ∃' ∃' (isProdFormula.substBound ![&2, &0, &3] ⊓ equinFormula.substBound ![&1, &3])

@[simp] theorem realize_isStronglyDivisibleFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (nM A : M) : isStronglyDivisibleFormula.Realize Empty.elim ![nM, A] ↔
      IsStronglyDivisibleM nM A := by
  simp only [isStronglyDivisibleFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst3, realize_subst2, fin_snoc2, fin_snoc3, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realize_isProdFormula_iff, realize_equinFormula_iff,
    IsStronglyDivisibleM]

/-- Formula `isWeaklyDivisibleFormula` (`![nM, A]`). -/
def isWeaklyDivisibleFormula : Language.setTheory.BoundedFormula Empty 2 :=
  ∃' ∃' ∃' (isSockBundleFormula.substBound ![&0, &2, &3] ⊓
    isFamilyUnionFormula.substBound ![&2, &3, &4] ⊓ equinFormula.substBound ![&1, &4])

@[simp] theorem realize_isWeaklyDivisibleFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (nM A : M) : isWeaklyDivisibleFormula.Realize Empty.elim ![nM, A] ↔
      IsWeaklyDivisibleM nM A := by
  simp only [isWeaklyDivisibleFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst3, realize_subst2, fin_snoc2, fin_snoc3, fin_snoc4, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, realize_isSockBundleFormula_iff,
    realize_isFamilyUnionFormula_iff, realize_equinFormula_iff, IsWeaklyDivisibleM, and_assoc]

end SyntacticFormulas

/-! ### 4. First-Order Sentences and Realization Equivalences -/

section Sentences

/-- Formula `shoeDivisionAtFormula` (`![nM]`): shoe division at size `nM`. -/
def shoeDivisionAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' ∀' ∀'
    ((isProdFormula.substBound ![&1, &0, &3] ⊓ isProdFormula.substBound ![&2, &0, &4] ⊓
      equinFormula.substBound ![&3, &4]) ⟹ equinFormula.substBound ![&1, &2])

theorem realize_shoeDivisionAtFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (nM : M) : shoeDivisionAtFormula.Realize Empty.elim ![nM] ↔
      ∀ A B PA PB : M, ProdM A nM PA → ProdM B nM PB → EquinM PA PB → EquinM A B := by
  simp only [shoeDivisionAtFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_subst3, realize_subst2, fin_snoc1, fin_snoc2, fin_snoc3,
    fin_snoc4, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    realize_isProdFormula_iff, realize_equinFormula_iff, and_imp]

/-- First-order sentence expressing shoe division by fixed natural number `n`. -/
def shoeDivisionSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ shoeDivisionAtFormula)

theorem realize_shoeDivisionSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (n : ℕ) : (M ⊨ shoeDivisionSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A B PA PB : M, ProdM A nM PA → ProdM B nM PB → EquinM PA PB → EquinM A B := by
  simp only [shoeDivisionSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0, realize_isNatFormula_iff,
    realize_shoeDivisionAtFormula_iff]

/-- Universal internal statement of **Theorem 1** (`thm-shoe_division`): shoe division for every
nonzero finite ordinal `n ∈ ω`. -/
def shoeDivisionOmegaSentence : Language.setTheory.Sentence :=
  ∀' ((isFiniteOrdinalFormula ⊓ ∼isEmptyFormula) ⟹ shoeDivisionAtFormula)

theorem realize_shoeDivisionOmegaSentence_iff (M : Type*)
    [Language.setTheory.Structure M] : (M ⊨ shoeDivisionOmegaSentence) ↔
      ∀ nM : M, IsFiniteOrdinalM nM → ¬ EmptyM nM →
        ∀ A B PA PB : M, ProdM A nM PA → ProdM B nM PB → EquinM PA PB → EquinM A B := by
  simp only [shoeDivisionOmegaSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, fin_snoc0, realize_isEmptyFormula_iff,
    realize_shoeDivisionAtFormula_iff, isFiniteOrdinalM_def, emptyM_iff, relMem_iff, and_imp]

/-- Formula `sockDivisionAtFormula` (`![nM]`): sock division at size `nM`. -/
def sockDivisionAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' ∀' ∀' ∀' ∀'
    ((isSockBundleFormula.substBound ![&0, &1, &3] ⊓
      isSockBundleFormula.substBound ![&0, &2, &4] ⊓
      isFamilyUnionFormula.substBound ![&1, &3, &5] ⊓
      isFamilyUnionFormula.substBound ![&2, &4, &6] ⊓
      equinFormula.substBound ![&5, &6]) ⟹ equinFormula.substBound ![&1, &2])

theorem realize_sockDivisionAtFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (nM : M) : sockDivisionAtFormula.Realize Empty.elim ![nM] ↔
      ∀ A B X Y UX UY : M, SockBundleM nM A X → SockBundleM nM B Y →
        FamilyUnionM A X UX → FamilyUnionM B Y UY → EquinM UX UY → EquinM A B := by
  simp only [sockDivisionAtFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_subst3, realize_subst2, fin_snoc1, fin_snoc2, fin_snoc3,
    fin_snoc4, fin_snoc5, fin_snoc6, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, realize_isSockBundleFormula_iff, realize_isFamilyUnionFormula_iff,
    realize_equinFormula_iff, and_imp]

/-- First-order sentence expressing **sock division by `n`**. -/
def sockDivisionSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ sockDivisionAtFormula)

theorem realize_sockDivisionSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (n : ℕ) : (M ⊨ sockDivisionSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A B X Y UX UY : M, SockBundleM nM A X → SockBundleM nM B Y →
        FamilyUnionM A X UX → FamilyUnionM B Y UY → EquinM UX UY → EquinM A B := by
  simp only [sockDivisionSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0, realize_isNatFormula_iff,
    realize_sockDivisionAtFormula_iff]

/-- Formula `mulEqRepeatedAddAtFormula` (`![nM]`). -/
def mulEqRepeatedAddAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' ∀' ∀'
    ((isSockBundleFormula.substBound ![&0, &1, &2] ⊓
      isFamilyUnionFormula.substBound ![&1, &2, &3] ⊓
      isProdFormula.substBound ![&1, &0, &4]) ⟹ equinFormula.substBound ![&3, &4])

theorem realize_mulEqRepeatedAddAtFormula_iff {M : Type*}
    [Language.setTheory.Structure M] (nM : M) :
    mulEqRepeatedAddAtFormula.Realize Empty.elim ![nM] ↔
      ∀ A X UX P : M, SockBundleM nM A X → FamilyUnionM A X UX → ProdM A nM P → EquinM UX P := by
  simp only [mulEqRepeatedAddAtFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_subst3, realize_subst2, fin_snoc1, fin_snoc2, fin_snoc3,
    fin_snoc4, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    realize_isSockBundleFormula_iff, realize_isFamilyUnionFormula_iff, realize_isProdFormula_iff,
    realize_equinFormula_iff, and_imp]

/-- First-order sentence expressing that **multiplication by `n` equals repeated addition**. -/
def mulEqRepeatedAddSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ mulEqRepeatedAddAtFormula)

theorem realize_mulEqRepeatedAddSentence_iff (M : Type*) [Language.setTheory.Structure M]
    (n : ℕ) : (M ⊨ mulEqRepeatedAddSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A X UX P : M, SockBundleM nM A X → FamilyUnionM A X UX → ProdM A nM P → EquinM UX P := by
  simp only [mulEqRepeatedAddSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0, realize_isNatFormula_iff,
    realize_mulEqRepeatedAddAtFormula_iff]

/-- Formula `countableChoiceForSizeAtFormula` (`![nM]`). -/
def countableChoiceForSizeAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' ((isOmegaFormula.substBound ![&1] ⊓ isSockBundleFormula.substBound ![&0, &1, &2]) ⟹
    ∃' (isFunctionFormula.substBound ![&3] ⊓
      bdAllMem (&1) (∃' (hasPairFormula.substBound ![&3, &4, &5] ⊓
        ∀' (hasPairFormula.substBound ![&2, &4, &6] ⟹ memFormula (&5) (&6))))))

theorem realize_countableChoiceForSizeAtFormula_iff {M : Type*}
    [Language.setTheory.Structure M] (nM : M) :
    countableChoiceForSizeAtFormula.Realize Empty.elim ![nM] ↔
      ∀ ω X : M, OmegaM ω → SockBundleM nM ω X → ∃ c : M,
        isFunctionFormula.Realize Empty.elim ![c] ∧
        ∀ i : M, RelMem i ω → ∃ y : M, HasPairM c i y ∧
          ∀ x : M, HasPairM X i x → RelMem y x := by
  simp only [countableChoiceForSizeAtFormula, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllMem, realize_memFormula, realize_subst1, realize_subst3, fin_snoc1, fin_snoc2,
    fin_snoc3, fin_snoc4, fin_snoc5, fin_snoc6, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, realize_isOmegaFormula_iff,
    realize_isSockBundleFormula_iff, ← hasPairM_iff_realize, ← relMem_iff, and_imp]

/-- First-order sentence expressing **countable choice for disjoint families of size `n`**. -/
def countableChoiceForSizeSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ countableChoiceForSizeAtFormula)

theorem realize_countableChoiceForSizeSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) : (M ⊨ countableChoiceForSizeSentence n) ↔
      ∀ nM : M, NatM n nM → ∀ ω X : M, OmegaM ω → SockBundleM nM ω X → ∃ c : M,
        isFunctionFormula.Realize Empty.elim ![c] ∧
        ∀ i : M, RelMem i ω → ∃ y : M, HasPairM c i y ∧
          ∀ x : M, HasPairM X i x → RelMem y x := by
  simp only [countableChoiceForSizeSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0, realize_isNatFormula_iff,
    realize_countableChoiceForSizeAtFormula_iff]

/-- Formula asserting all `nM`-sock bundles are trivializable. -/
def allSockBundlesTrivializableAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' (isSockBundleFormula.substBound ![&0, &1, &2] ⟹
    isTrivializableSockBundleFormula.substBound ![&0, &1, &2])

theorem realize_allSockBundlesTrivializableAtFormula_iff {M : Type*}
    [Language.setTheory.Structure M] (nM : M) :
    allSockBundlesTrivializableAtFormula.Realize Empty.elim ![nM] ↔
      ∀ A X : M, SockBundleM nM A X → TrivializableSockBundleM nM A X := by
  simp only [allSockBundlesTrivializableAtFormula, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_subst3, fin_snoc1, fin_snoc2, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, realize_isSockBundleFormula_iff,
    realize_isTrivializableSockBundleFormula_iff]

/-- First-order sentence asserting all `n`-sock bundles are trivializable. -/
def allSockBundlesTrivializableSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ allSockBundlesTrivializableAtFormula)

theorem realize_allSockBundlesTrivializableSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) :
    (M ⊨ allSockBundlesTrivializableSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A X : M, SockBundleM nM A X → TrivializableSockBundleM nM A X := by
  simp only [allSockBundlesTrivializableSentence, Sentence.Realize, Formula.Realize,
    vec_eq_empty_elim, BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0,
    realize_isNatFormula_iff, realize_allSockBundlesTrivializableAtFormula_iff]

/-- Formula asserting every `nM`-sock bundle over a linearly ordered base is trivializable. -/
def linearOrderSockBundleTrivializableAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' ∀' ∀' ((isLinearOrderFormula.substBound ![&1, &2] ⊓
    isSockBundleFormula.substBound ![&0, &1, &3]) ⟹
    isTrivializableSockBundleFormula.substBound ![&0, &1, &3])

theorem realize_linearOrderSockBundleTrivializableAtFormula_iff {M : Type*}
    [Language.setTheory.Structure M] (nM : M) :
    linearOrderSockBundleTrivializableAtFormula.Realize Empty.elim ![nM] ↔
      ∀ A R X : M, LinearOrderM A R → SockBundleM nM A X → TrivializableSockBundleM nM A X := by
  simp only [linearOrderSockBundleTrivializableAtFormula, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subst2, realize_subst3,
    fin_snoc1, fin_snoc2, fin_snoc3, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, realize_isLinearOrderFormula_iff, realize_isSockBundleFormula_iff,
    realize_isTrivializableSockBundleFormula_iff, and_imp]

/-- First-order sentence asserting every `n`-sock bundle over a linearly ordered base is
trivializable. -/
def linearOrderSockBundleTrivializableSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ linearOrderSockBundleTrivializableAtFormula)

theorem realize_linearOrderSockBundleTrivializableSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) :
    (M ⊨ linearOrderSockBundleTrivializableSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A R X : M, LinearOrderM A R → SockBundleM nM A X → TrivializableSockBundleM nM A X := by
  simp only [linearOrderSockBundleTrivializableSentence, Sentence.Realize, Formula.Realize,
    vec_eq_empty_elim, BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc0,
    realize_isNatFormula_iff, realize_linearOrderSockBundleTrivializableAtFormula_iff]

/-- Formula asserting strong divisibility implies weak divisibility at `nM`. -/
def strongImpWeakDivisibleAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' (isStronglyDivisibleFormula ⟹ isWeaklyDivisibleFormula)

/-- First-order sentence asserting every strongly `n`-divisible set is weakly `n`-divisible. -/
def strongImpWeakDivisibleSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ strongImpWeakDivisibleAtFormula)

theorem realize_strongImpWeakDivisibleSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) :
    (M ⊨ strongImpWeakDivisibleSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A : M, IsStronglyDivisibleM nM A → IsWeaklyDivisibleM nM A := by
  simp only [strongImpWeakDivisibleSentence, strongImpWeakDivisibleAtFormula, Sentence.Realize,
    Formula.Realize, vec_eq_empty_elim, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    fin_snoc0, fin_snoc1, realize_isNatFormula_iff, realize_isStronglyDivisibleFormula_iff,
    realize_isWeaklyDivisibleFormula_iff]

/-- Formula asserting weak divisibility implies strong divisibility at `nM`. -/
def weakImpStrongDivisibleAtFormula : Language.setTheory.BoundedFormula Empty 1 :=
  ∀' (isWeaklyDivisibleFormula ⟹ isStronglyDivisibleFormula)

/-- First-order sentence asserting every weakly `n`-divisible set is strongly `n`-divisible. -/
def weakImpStrongDivisibleSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ weakImpStrongDivisibleAtFormula)

theorem realize_weakImpStrongDivisibleSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) :
    (M ⊨ weakImpStrongDivisibleSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A : M, IsWeaklyDivisibleM nM A → IsStronglyDivisibleM nM A := by
  simp only [weakImpStrongDivisibleSentence, weakImpStrongDivisibleAtFormula, Sentence.Realize,
    Formula.Realize, vec_eq_empty_elim, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    fin_snoc0, fin_snoc1, realize_isNatFormula_iff, realize_isWeaklyDivisibleFormula_iff,
    realize_isStronglyDivisibleFormula_iff]

/-- First-order sentence asserting strong and weak divisibility by `n` are equivalent. -/
def strongIffWeakDivisibleSentence (n : ℕ) : Language.setTheory.Sentence :=
  ∀' (isNatFormula n ⟹ ∀' (isStronglyDivisibleFormula ⇔ isWeaklyDivisibleFormula))

theorem realize_strongIffWeakDivisibleSentence_iff (M : Type*)
    [Language.setTheory.Structure M] (n : ℕ) :
    (M ⊨ strongIffWeakDivisibleSentence n) ↔ ∀ nM : M, NatM n nM →
      ∀ A : M, IsStronglyDivisibleM nM A ↔ IsWeaklyDivisibleM nM A := by
  simp only [strongIffWeakDivisibleSentence, Sentence.Realize, Formula.Realize, vec_eq_empty_elim,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff, fin_snoc0,
    fin_snoc1, realize_isNatFormula_iff, realize_isStronglyDivisibleFormula_iff,
    realize_isWeaklyDivisibleFormula_iff]

/-- First-order question `q:sock_geometry` (Lutz 2023): whether $\mathrm{ZF}$ proves
`sockDivisionSentence n ⟹ allSockBundlesTrivializableSentence n`. -/
@[expose] def SockGeometryQuestionZF (n : ℕ) : Prop :=
  Theory.Provable zfTheory (sockDivisionSentence n ⟹ allSockBundlesTrivializableSentence n)

theorem sockGeometryQuestionZF_def (n : ℕ) : SockGeometryQuestionZF n =
    Theory.Provable zfTheory (sockDivisionSentence n ⟹ allSockBundlesTrivializableSentence n) :=
  rfl

/-- First-order question `q:divisibility` (Lutz 2023): whether $\mathrm{ZF}$ proves
`strongIffWeakDivisibleSentence n ⟹ sockDivisionSentence n`. -/
@[expose] def DivisibilityQuestionZF (n : ℕ) : Prop :=
  Theory.Provable zfTheory (strongIffWeakDivisibleSentence n ⟹ sockDivisionSentence n)

theorem divisibilityQuestionZF_def (n : ℕ) : DivisibilityQuestionZF n =
    Theory.Provable zfTheory (strongIffWeakDivisibleSentence n ⟹ sockDivisionSentence n) :=
  rfl

end Sentences

end Papers.arxiv_2309_11634

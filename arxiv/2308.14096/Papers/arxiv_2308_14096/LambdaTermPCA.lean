module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.LaxCombinatoryPoset
public import Papers.arxiv_2308_14096.PCAApplications
public import PaperLib.Computability.TypeTheory.PartialCombinatoryAlgebra
public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Logic.Relation

/-!
# Untyped Lambda-Calculus Combinatory Algebras and Lax Poset Models (`arXiv:2308.14096v5`)

Formalizes Example `{examplepca}` item (3) from Benno van den Berg and Marcus Briet, *"Arrow
algebras"* (`arXiv:2308.14096v5`, `arrow_algebra_revised.tex`), covering both untyped
$\lambda$-terms modulo $\beta$-equivalence and the $\beta$-reduction order model over
`LaxCombinatoryPoset`, verified under standard Lean axioms.

## Main declarations

- `UntypedLambda`, `shift`, `subst`, `BetaStep`, `MultiBeta`, `BetaEquiv`: de Bruijn syntax,
  capture-avoiding substitution, one-step/multi-step $\beta$-reduction, and $\beta$-conversion.
- `ParBeta`, `completeDev`, `parBeta_completeDev`, `isConfluent_betaStep`,
  `isChurchRosser_betaStep`: Takahashi's complete development proof of confluence and the
  Church–Rosser property for $\beta$-reduction.
- `BetaQuot`, `betaMk`, `kTerm`, `sTerm`, `instCombinatoryAlgebraBetaQuot`, `betaQuotPCA`,
  `kTerm_ne_sTerm_in_betaQuot`, `betaQuotImplicativeAlgebra`, `betaQuotArrowAlgebra`: nontrivial
  absolute discrete total combinatory algebra of untyped $\lambda$-terms modulo
  $\beta$-equivalence (`{examplepca}`(3a)) and its induced implicative and PER arrow algebras.
- `not_antisymm_multiBeta`, `not_exists_partialOrder_multiBeta`, `BetaPreorderQuot`,
  `betaPreorderApp`, `not_exists_kComb_eq_betaPreorderQuot`, `betaPreorderApp_kTerm_var_lt`,
  `isEmpty_pca_betaPreorderQuot`: standard-Lean-axiom results showing raw
  `(UntypedLambda, MultiBeta)` is not a partial order (failing antisymmetry via
  `omegaLoop ↔_β omegaStep`) and `BetaPreorderQuot` does not satisfy strict `(K a) b = a`
  (`PaperLib` `PartialCombinatoryAlgebra`).
- `untypedLambda_lax_combinatory_preorder`, `instLaxCombinatoryPosetBetaPreorderQuot`,
  `betaPreorderQuot_isTotal`, `betaPreorderQuot_isAbsolute`, `instNontrivialBetaPreorderQuot`,
  `betaPreorderQuotImplicativeAlgebra`, `betaPreorderQuotDownSetArrowAlgebra`,
  `betaPreorderQuotPERArrowAlgebra`: poset reflection `BetaPreorderQuot` as a nontrivial total
  absolute `LaxCombinatoryPoset` under the relaxed `{pca}` axiom `(K a) b ≤ a`, inducing
  implicative, downset arrow, and PER arrow algebras.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`arXiv:2308.14096v5`):
Definition `{pap}` (L179–184), Definition `{pca}` (L198–205, relaxed to `(K a) b ≤ a`, matching
`LaxCombinatoryPoset`), Example `{examplepca}`(3) (L243–244), Theorem `{impalgfromtcas}`
(L247–251), Theorem `{arrowalgfrompcas}` (L420–424), and Theorem `{PERsasanarrowalgebra}`
(L453–455).

## Formalization notes

- (a) `BetaQuot` (quotient modulo $\beta$-equivalence) gives a nontrivial absolute discrete total
  combinatory algebra (`{examplepca}`(3a), `betaQuotPCA`).
- (b) Raw `(UntypedLambda, MultiBeta)` still fails `{pap}` partial-order antisymmetry
  (`not_antisymm_multiBeta`, `not_exists_partialOrder_multiBeta`) via `omegaLoop ↔_β omegaStep`.
- (c) Under the relaxed `{pca}` axiom `(K a) b ≤ a` of `arrow_algebra_revised.tex` (L198–205),
  the poset reflection `BetaPreorderQuot` (`Antisymmetrization UntypedLambda MultiBeta`) forms a
  genuine nontrivial total absolute `LaxCombinatoryPoset`
  (`instLaxCombinatoryPosetBetaPreorderQuot`, with strict inequality
  `betaPreorderApp_kTerm_var_lt`) and induces `betaPreorderQuotImplicativeAlgebra`,
  `betaPreorderQuotDownSetArrowAlgebra`, and `betaPreorderQuotPERArrowAlgebra`, while
  `isEmpty_pca_betaPreorderQuot` records that strict `(K a) b = a` (`PaperLib`
  `PartialCombinatoryAlgebra`) remains false on `BetaPreorderQuot`.
-/

public section

namespace Papers.arxiv_2308_14096

universe u

/-! ### Section 1: De Bruijn Untyped Lambda-Terms and Beta-Reduction -/

section UntypedLambdaSyntax

/-- Untyped $\lambda$-terms in de Bruijn representation. -/
inductive UntypedLambda : Type where
  /-- De Bruijn index variable `var n`. -/
  | var : ℕ → UntypedLambda
  /-- Application `app M N`. -/
  | app : UntypedLambda → UntypedLambda → UntypedLambda
  /-- $\lambda$-abstraction `lam M` binding index `0`. -/
  | lam : UntypedLambda → UntypedLambda
  deriving DecidableEq, Repr

/-- De Bruijn lifting `shift d c M`, adding `d` to every free index `≥ c`. -/
def shift (d c : ℕ) : UntypedLambda → UntypedLambda
  | .var k => if k < c then .var k else .var (k + d)
  | .app M N => .app (shift d c M) (shift d c N)
  | .lam M => .lam (shift d (c + 1) M)

/-- Evaluation of `shift` on a variable. -/
@[simp, grind =]
theorem shift_var (d c k : ℕ) :
    shift d c (.var k) = if k < c then .var k else .var (k + d) := by rfl

/-- Evaluation of `shift` on an application. -/
@[simp, grind =]
theorem shift_app (d c : ℕ) (M N : UntypedLambda) :
    shift d c (.app M N) = .app (shift d c M) (shift d c N) := by rfl

/-- Evaluation of `shift` on a $\lambda$-abstraction. -/
@[simp, grind =]
theorem shift_lam (d c : ℕ) (M : UntypedLambda) :
    shift d c (.lam M) = .lam (shift d (c + 1) M) := by rfl

/-- Capture-avoiding de Bruijn substitution `subst j s M`, substituting `s` for index `j` and
decrementing free indices strictly above `j`. -/
def subst (j : ℕ) (s : UntypedLambda) : UntypedLambda → UntypedLambda
  | .var k => if k < j then .var k else if k = j then s else .var (k - 1)
  | .app M N => .app (subst j s M) (subst j s N)
  | .lam M => .lam (subst (j + 1) (shift 1 0 s) M)

/-- Evaluation of `subst` on a variable. -/
@[simp, grind =]
theorem subst_var (j : ℕ) (s : UntypedLambda) (k : ℕ) :
    subst j s (.var k) = if k < j then .var k else if k = j then s else .var (k - 1) := by rfl

/-- Evaluation of `subst` on an application. -/
@[simp, grind =]
theorem subst_app (j : ℕ) (s M N : UntypedLambda) :
    subst j s (.app M N) = .app (subst j s M) (subst j s N) := by rfl

/-- Evaluation of `subst` on a $\lambda$-abstraction. -/
@[simp, grind =]
theorem subst_lam (j : ℕ) (s M : UntypedLambda) :
    subst j s (.lam M) = .lam (subst (j + 1) (shift 1 0 s) M) := by rfl

/-- Shifting by offset `0` is the identity. -/
theorem shift_zero (c : ℕ) (M : UntypedLambda) : shift 0 c M = M := by
  induction M generalizing c with
  | var k => simp only [shift_var]; split_ifs <;> simp
  | app M N ihM ihN => simp [ihM c, ihN c]
  | lam M ih => simp [ih (c + 1)]

/-- Nested shifts with overlapping range combine additively. -/
theorem shift_add_of_le (d₁ d₂ c₁ c₂ : ℕ) (h1 : c₁ ≤ c₂) (h2 : c₂ ≤ c₁ + d₂) (M : UntypedLambda) :
    shift d₁ c₂ (shift d₂ c₁ M) = shift (d₁ + d₂) c₁ M := by
  induction M generalizing c₁ c₂ with
  | var k =>
    simp only [shift_var]
    split_ifs <;> simp only [shift_var] <;> split_ifs <;> try rfl
    all_goals congr 1; omega
  | app M N ihM ihN => simp [ihM c₁ c₂ h1 h2, ihN c₁ c₂ h1 h2]
  | lam M ih => simp [ih (c₁ + 1) (c₂ + 1) (by omega) (by omega)]

/-- Two shifts at the same cutoff combine additively. -/
theorem shift_add (d₁ d₂ c : ℕ) (M : UntypedLambda) :
    shift d₁ c (shift d₂ c M) = shift (d₁ + d₂) c M :=
  shift_add_of_le d₁ d₂ c c le_rfl (Nat.le_add_right c d₂) M

/-- Commutation of two shifts with ordered cutoffs `c₁ ≤ c₂`. -/
theorem shift_shift_comm (d₁ d₂ c₁ c₂ : ℕ) (h : c₁ ≤ c₂) (M : UntypedLambda) :
    shift d₁ c₁ (shift d₂ c₂ M) = shift d₂ (c₂ + d₁) (shift d₁ c₁ M) := by
  induction M generalizing c₁ c₂ with
  | var k =>
    simp only [shift_var]
    split_ifs <;> simp only [shift_var] <;> split_ifs <;> try rfl
    all_goals congr 1; omega
  | app M N ihM ihN => simp [ihM c₁ c₂ h, ihN c₁ c₂ h]
  | lam M ih =>
    simp only [shift_lam]; congr 1
    have h' := ih (c₁ + 1) (c₂ + 1) (by omega)
    rwa [show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega] at h'

/-- Commutation of `shift` and `subst` when the shift cutoff is at most the substitution index. -/
theorem shift_subst_comm_le (d c j : ℕ) (h : c ≤ j) (s t : UntypedLambda) :
    shift d c (subst j s t) = subst (j + d) (shift d c s) (shift d c t) := by
  induction t generalizing c j s with
  | var k =>
    simp only [subst_var, shift_var]
    split_ifs <;> simp only [shift_var, subst_var] <;> split_ifs <;> try rfl
    all_goals congr 1; omega
  | app M N ihM ihN => simp [ihM c j h s, ihN c j h s]
  | lam M ih =>
    simp only [subst_lam, shift_lam]; congr 1
    have h' := ih (c + 1) (j + 1) (by omega) (shift 1 0 s)
    rw [h', (shift_shift_comm 1 d 0 c (Nat.zero_le c) s).symm,
      show j + 1 + d = j + d + 1 by omega]

/-- Commutation of `shift` and `subst` when the substitution index is at most the shift cutoff. -/
theorem shift_subst_comm_ge (d c j : ℕ) (h : j ≤ c) (s t : UntypedLambda) :
    shift d c (subst j s t) = subst j (shift d c s) (shift d (c + 1) t) := by
  induction t generalizing c j s with
  | var k =>
    simp only [subst_var, shift_var]
    split_ifs <;> simp only [shift_var, subst_var] <;> split_ifs <;> try rfl
    all_goals congr 1; omega
  | app M N ihM ihN => simp [ihM c j h s, ihN c j h s]
  | lam M ih =>
    simp only [subst_lam, shift_lam]; congr 1
    rw [ih (c + 1) (j + 1) (by omega) (shift 1 0 s),
      (shift_shift_comm 1 d 0 c (Nat.zero_le c) s).symm]

/-- Substituting into a sufficiently lifted term cancels one step of shifting. -/
theorem subst_shift_cancel {c j d : ℕ} (hcj : c ≤ j) (hjd : j ≤ c + d) (s t : UntypedLambda) :
    subst j s (shift (d + 1) c t) = shift d c t := by
  induction t generalizing c j s with
  | var k =>
    simp only [shift_var]
    split_ifs <;> simp only [subst_var] <;> split_ifs <;> try rfl
    all_goals congr 1; omega
  | app M N ihM ihN => simp [ihM hcj hjd s, ihN hcj hjd s]
  | lam M ih =>
    simp only [shift_lam, subst_lam]; congr 1
    exact ih (by omega) (by omega) (shift 1 0 s)

/-- Substitution into a term shifted by `1` at the substituted index cancels the shift. -/
theorem subst_shift_one (j : ℕ) (s t : UntypedLambda) :
    subst j s (shift 1 j t) = t := by
  simpa [shift_zero] using subst_shift_cancel le_rfl (Nat.le_add_right j 0) s t

/-- Sequential substitution lemma for `i ≤ j`. -/
theorem subst_subst_lemma {i j : ℕ} (hij : i ≤ j) (u s t : UntypedLambda) :
    subst j u (subst i s t) = subst i (subst j u s) (subst (j + 1) (shift 1 i u) t) := by
  induction t generalizing i j u s with
  | var k =>
    rcases lt_trichotomy k i with hki | rfl | hki
    · have hkj : k < j := by omega
      have hk1 : k < j + 1 := by omega
      simp only [subst_var, hki, hkj, hk1, ↓reduceIte]
    · have hk1 : k < j + 1 := by omega
      simp only [subst_var, lt_irrefl, hk1, ↓reduceIte]
    · rcases lt_trichotomy k (j + 1) with hkj | rfl | hkj
      · have h1 : ¬ k < i := by omega
        have h2 : k ≠ i := by omega
        have h3 : k - 1 < j := by omega
        simp only [subst_var, h1, h2, hkj, h3, ↓reduceIte]
      · have h1 : ¬ j + 1 < i := by omega
        have h2 : j + 1 ≠ i := by omega
        have h3 : ¬ j < j := by omega
        simp only [subst_var, h1, h2, h3, lt_irrefl, Nat.add_sub_cancel, ↓reduceIte]
        exact (subst_shift_one i (subst j u s) u).symm
      · have h1 : ¬ k < i := by omega
        have h2 : k ≠ i := by omega
        have h3 : ¬ k < j + 1 := by omega
        have h4 : k ≠ j + 1 := by omega
        have h5 : ¬ k - 1 < j := by omega
        have h6 : k - 1 ≠ j := by omega
        have h7 : ¬ k - 1 < i := by omega
        have h8 : k - 1 ≠ i := by omega
        simp only [subst_var, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  | app M N ihM ihN => simp [ihM hij u s, ihN hij u s]
  | lam M ih =>
    simp only [subst_lam]; congr 1
    rw [ih (by omega) (shift 1 0 u) (shift 1 0 s),
      ← shift_subst_comm_le 1 0 j (Nat.zero_le j) u s,
      ← shift_shift_comm 1 1 0 i (Nat.zero_le i) u]

end UntypedLambdaSyntax

section BetaReduction

/-- One-step $\beta$-reduction on `UntypedLambda`. -/
inductive BetaStep : UntypedLambda → UntypedLambda → Prop where
  /-- Root $\beta$-redex contraction $(\lambda M)\,N \to_\beta M[0 := N]$. -/
  | beta (M N : UntypedLambda) : BetaStep (.app (.lam M) N) (subst 0 N M)
  /-- Left congruence in an application. -/
  | appL {M M' N : UntypedLambda} : BetaStep M M' → BetaStep (.app M N) (.app M' N)
  /-- Right congruence in an application. -/
  | appR {M N N' : UntypedLambda} : BetaStep N N' → BetaStep (.app M N) (.app M N')
  /-- Congruence under $\lambda$-abstraction. -/
  | lam {M M' : UntypedLambda} : BetaStep M M' → BetaStep (.lam M) (.lam M')

/-- Multi-step $\beta$-reduction $\twoheadrightarrow_\beta$. -/
@[expose] def MultiBeta : UntypedLambda → UntypedLambda → Prop :=
  Relation.ReflTransGen BetaStep

/-- Definitional expansion of `MultiBeta`. -/
theorem multiBeta_def : MultiBeta = Relation.ReflTransGen BetaStep := rfl

/-- Characterization of `MultiBeta` via `Relation.ReflTransGen BetaStep`. -/
@[simp, grind =]
theorem multiBeta_iff {M N : UntypedLambda} :
    MultiBeta M N ↔ Relation.ReflTransGen BetaStep M N := Iff.rfl

/-- $\beta$-equivalence $=_\beta$ generated by `BetaStep`. -/
@[expose] def BetaEquiv : UntypedLambda → UntypedLambda → Prop :=
  Relation.EqvGen BetaStep

/-- Definitional expansion of `BetaEquiv`. -/
theorem betaEquiv_def : BetaEquiv = Relation.EqvGen BetaStep := rfl

/-- Characterization of `BetaEquiv` via `Relation.EqvGen BetaStep`. -/
@[simp, grind =]
theorem betaEquiv_iff {M N : UntypedLambda} :
    BetaEquiv M N ↔ Relation.EqvGen BetaStep M N := Iff.rfl

/-- Reflexivity of `MultiBeta`. -/
theorem MultiBeta.refl (M : UntypedLambda) : MultiBeta M M := Relation.ReflTransGen.refl

/-- Transitivity of `MultiBeta`. -/
theorem MultiBeta.trans {M N P : UntypedLambda}
    (h₁ : MultiBeta M N) (h₂ : MultiBeta N P) : MultiBeta M P :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Every single `BetaStep` yields a `MultiBeta` reduction. -/
theorem MultiBeta.single {M N : UntypedLambda} (h : BetaStep M N) : MultiBeta M N :=
  Relation.ReflTransGen.single h

/-- Left application congruence for `MultiBeta`. -/
theorem MultiBeta.appL {M M' N : UntypedLambda} (h : MultiBeta M M') :
    MultiBeta (.app M N) (.app M' N) := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (.appL hs))

/-- Right application congruence for `MultiBeta`. -/
theorem MultiBeta.appR {M N N' : UntypedLambda} (h : MultiBeta N N') :
    MultiBeta (.app M N) (.app M N') := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (.appR hs))

/-- Simultaneous application congruence for `MultiBeta`. -/
theorem MultiBeta.app {M M' N N' : UntypedLambda}
    (hM : MultiBeta M M') (hN : MultiBeta N N') : MultiBeta (.app M N) (.app M' N') :=
  (MultiBeta.appL hM).trans (MultiBeta.appR hN)

/-- Abstraction congruence for `MultiBeta`. -/
theorem MultiBeta.lam {M M' : UntypedLambda} (h : MultiBeta M M') :
    MultiBeta (.lam M) (.lam M') := by
  induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans (.single (.lam hs))

/-- Reflexivity of `BetaEquiv`. -/
theorem BetaEquiv.refl (M : UntypedLambda) : BetaEquiv M M := Relation.EqvGen.refl M

/-- Symmetry of `BetaEquiv`. -/
theorem BetaEquiv.symm {M N : UntypedLambda} (h : BetaEquiv M N) : BetaEquiv N M :=
  Relation.EqvGen.symm M N h

/-- Transitivity of `BetaEquiv`. -/
theorem BetaEquiv.trans {M N P : UntypedLambda}
    (h₁ : BetaEquiv M N) (h₂ : BetaEquiv N P) : BetaEquiv M P :=
  Relation.EqvGen.trans M N P h₁ h₂

/-- Left application congruence for `BetaEquiv`. -/
theorem BetaEquiv.appL {M M' N : UntypedLambda} (h : BetaEquiv M M') :
    BetaEquiv (.app M N) (.app M' N) := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (.appL hs)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Right application congruence for `BetaEquiv`. -/
theorem BetaEquiv.appR {M N N' : UntypedLambda} (h : BetaEquiv N N') :
    BetaEquiv (.app M N) (.app M N') := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (.appR hs)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Simultaneous application congruence for `BetaEquiv`. -/
theorem BetaEquiv.app {M M' N N' : UntypedLambda}
    (hM : BetaEquiv M M') (hN : BetaEquiv N N') : BetaEquiv (.app M N) (.app M' N') :=
  (BetaEquiv.appL hM).trans (BetaEquiv.appR hN)

/-- Abstraction congruence for `BetaEquiv`. -/
theorem BetaEquiv.lam {M M' : UntypedLambda} (h : BetaEquiv M M') :
    BetaEquiv (.lam M) (.lam M') := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (.lam hs)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A variable admits no one-step $\beta$-reduction. -/
theorem BetaStep.not_var (n : ℕ) (t : UntypedLambda) : ¬ BetaStep (.var n) t := by
  intro h; cases h

/-- Every variable is a $\beta$-normal form. -/
theorem isNormalForm_var (n : ℕ) : Relation.IsNormalForm BetaStep (.var n) :=
  fun t h ↦ BetaStep.not_var n t h

/-- Multi-step $\beta$-reduction from a variable fixes that variable. -/
theorem MultiBeta.var_iff {n : ℕ} {t : UntypedLambda} :
    MultiBeta (.var n) t ↔ t = .var n :=
  ⟨fun h ↦ (Relation.eq_of_isNormalForm_of_reflTransGen (isNormalForm_var n) h).symm,
    fun h ↦ h ▸ .refl _⟩

end BetaReduction

/-! ### Section 2: Takahashi Complete Development and Church–Rosser Theorem -/

section Confluence

/-- Takahashi parallel $\beta$-reduction on `UntypedLambda`. -/
inductive ParBeta : UntypedLambda → UntypedLambda → Prop where
  /-- Reflexivity on variables. -/
  | var (n : ℕ) : ParBeta (.var n) (.var n)
  /-- Parallel reduction on both components of an application. -/
  | app {M M' N N' : UntypedLambda} :
      ParBeta M M' → ParBeta N N' → ParBeta (.app M N) (.app M' N')
  /-- Parallel reduction under a $\lambda$-binder. -/
  | lam {M M' : UntypedLambda} : ParBeta M M' → ParBeta (.lam M) (.lam M')
  /-- Simultaneous $\beta$-redex contraction and subterm reduction. -/
  | beta {M M' N N' : UntypedLambda} :
      ParBeta M M' → ParBeta N N' → ParBeta (.app (.lam M) N) (subst 0 N' M')

/-- Parallel $\beta$-reduction is reflexive. -/
theorem parBeta_refl : ∀ M : UntypedLambda, ParBeta M M
  | .var n => .var n
  | .app M N => .app (parBeta_refl M) (parBeta_refl N)
  | .lam M => .lam (parBeta_refl M)

/-- Every single $\beta$-step is a parallel $\beta$-step. -/
theorem BetaStep.parBeta {M N : UntypedLambda} (h : BetaStep M N) : ParBeta M N := by
  induction h with
  | beta M N => exact .beta (parBeta_refl M) (parBeta_refl N)
  | appL _ ih => exact .app ih (parBeta_refl _)
  | appR _ ih => exact .app (parBeta_refl _) ih
  | lam _ ih => exact .lam ih

/-- Every parallel $\beta$-step is a multi-step $\beta$-reduction. -/
theorem ParBeta.multiBeta {M N : UntypedLambda} (h : ParBeta M N) : MultiBeta M N := by
  induction h with
  | var n => exact .refl _
  | app _ _ ihM ihN => exact MultiBeta.app ihM ihN
  | lam _ ih => exact MultiBeta.lam ih
  | @beta M M' N N' _ _ ihM ihN =>
    exact (MultiBeta.app (MultiBeta.lam ihM) ihN).trans (.single (.beta M' N'))

/-- Shifting preserves parallel $\beta$-reduction. -/
theorem ParBeta.shift {M M' : UntypedLambda} (h : ParBeta M M') (d c : ℕ) :
    ParBeta (shift d c M) (shift d c M') := by
  induction h generalizing c with
  | var n => exact parBeta_refl _
  | app _ _ ihM ihN => exact .app (ihM c) (ihN c)
  | lam _ ih => exact .lam (ih (c + 1))
  | @beta M M' N N' _ _ ihM ihN =>
    simp only [shift_app, shift_lam]
    rw [shift_subst_comm_ge d c 0 (Nat.zero_le c) N' M']
    exact .beta (ihM (c + 1)) (ihN c)

/-- Substitution preserves parallel $\beta$-reduction. -/
theorem ParBeta.subst {M M' N N' : UntypedLambda}
    (hM : ParBeta M M') (hN : ParBeta N N') (j : ℕ) :
    ParBeta (subst j N M) (subst j N' M') := by
  induction hM generalizing N N' j with
  | var k =>
    simp only [subst_var]; split_ifs
    · exact .var k
    · exact hN
    · exact .var (k - 1)
  | app _ _ ihM ihN => exact .app (ihM hN j) (ihN hN j)
  | lam _ ih => exact .lam (ih (hN.shift 1 0) (j + 1))
  | @beta P P' Q Q' _ _ ihP ihQ =>
    simp only [subst_app, subst_lam]
    rw [subst_subst_lemma (Nat.zero_le j) N' Q' P']
    exact .beta (ihP (hN.shift 1 0) (j + 1)) (ihQ hN j)

/-- Takahashi's complete development of an untyped $\lambda$-term. -/
def completeDev : UntypedLambda → UntypedLambda
  | .var n => .var n
  | .app (.lam M) N => subst 0 (completeDev N) (completeDev M)
  | .app M N => .app (completeDev M) (completeDev N)
  | .lam M => .lam (completeDev M)

/-- Triangle property: every parallel reduct of `M` reduces in one parallel step to
`completeDev M`. -/
theorem parBeta_completeDev {M N : UntypedLambda} (h : ParBeta M N) :
    ParBeta N (completeDev M) := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | @beta M M' N N' _ _ ihM ihN => exact ParBeta.subst ihM ihN 0
  | @app M M' N N' hM hN ihM ihN =>
    cases M with
    | var k => cases hM; exact .app (.var k) ihN
    | app P Q => exact .app ihM ihN
    | lam P =>
      cases hM with | lam _ => cases ihM with | lam ihP => exact .beta ihP ihN

/-- Diamond property for parallel $\beta$-reduction. -/
theorem parBeta_diamond {M N₁ N₂ : UntypedLambda}
    (h₁ : ParBeta M N₁) (h₂ : ParBeta M N₂) :
    ∃ P : UntypedLambda, ParBeta N₁ P ∧ ParBeta N₂ P :=
  ⟨completeDev M, parBeta_completeDev h₁, parBeta_completeDev h₂⟩

private theorem parBeta_strip {M N₁ N₂ : UntypedLambda}
    (h₁ : ParBeta M N₁) (h₂ : Relation.ReflTransGen ParBeta M N₂) :
    ∃ P : UntypedLambda, Relation.ReflTransGen ParBeta N₁ P ∧ ParBeta N₂ P := by
  induction h₂ generalizing N₁ with
  | refl => exact ⟨N₁, .refl, h₁⟩
  | tail _ hstep ih =>
    obtain ⟨P, hN₁P, hstepP⟩ := ih h₁
    obtain ⟨Q, hPQ, hN₂Q⟩ := parBeta_diamond hstepP hstep
    exact ⟨Q, hN₁P.trans (.single hPQ), hN₂Q⟩

/-- Confluence of parallel $\beta$-reduction. -/
theorem isConfluent_parBeta : Relation.IsConfluent ParBeta := by
  intro M N₁ N₂ h₁ h₂
  induction h₁ generalizing N₂ with
  | refl => exact ⟨N₂, h₂, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨P, hbP, hN₂P⟩ := ih _ h₂
    obtain ⟨Q, hN₁Q, hPQ⟩ := parBeta_strip hstep hbP
    exact ⟨Q, hN₁Q, hN₂P.trans (.single hPQ)⟩

/-- Multi-step parallel $\beta$-reduction coincides with `MultiBeta`. -/
theorem reflTransGen_parBeta_iff_multiBeta {M N : UntypedLambda} :
    Relation.ReflTransGen ParBeta M N ↔ MultiBeta M N := by
  constructor
  · intro h
    induction h with | refl => exact .refl _ | tail _ hs ih => exact ih.trans hs.multiBeta
  · exact Relation.ReflTransGen.mono (fun _ _ hs ↦ BetaStep.parBeta hs) M N

/-- Confluence of one-step $\beta$-reduction (`BetaStep`). -/
theorem isConfluent_betaStep : Relation.IsConfluent BetaStep := by
  intro M N₁ N₂ h₁ h₂
  obtain ⟨P, hP₁, hP₂⟩ := isConfluent_parBeta M N₁ N₂
    (reflTransGen_parBeta_iff_multiBeta.mpr h₁)
    (reflTransGen_parBeta_iff_multiBeta.mpr h₂)
  exact ⟨P, reflTransGen_parBeta_iff_multiBeta.mp hP₁,
    reflTransGen_parBeta_iff_multiBeta.mp hP₂⟩

/-- Church–Rosser property for one-step $\beta$-reduction (`BetaStep`). -/
theorem isChurchRosser_betaStep : Relation.IsChurchRosser BetaStep :=
  isConfluent_betaStep.isChurchRosser

end Confluence

/-! ### Section 3: Item (3a) — Lambda-Terms Modulo Beta-Equivalence -/

section BetaQuotientCA

open PartialApplicativePoset (DiscretePoset)

/-- The `K` combinator in untyped de Bruijn $\lambda$-calculus: `λ x. λ y. x`. -/
def kTerm : UntypedLambda := .lam (.lam (.var 1))

/-- The `S` combinator in untyped de Bruijn $\lambda$-calculus: `λ x. λ y. λ z. (x z)(y z)`. -/
def sTerm : UntypedLambda :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Multi-step reduction `(kTerm M) N ↠_β M`. -/
theorem multiBeta_kTerm_app (M N : UntypedLambda) :
    MultiBeta (.app (.app kTerm M) N) M := by
  have h₁ : BetaStep (.app (.lam (.lam (.var 1))) M) (.lam (shift 1 0 M)) := by
    simpa [subst_lam, subst_var] using BetaStep.beta (.lam (.var 1)) M
  have h₂ : BetaStep (.app (.lam (shift 1 0 M)) N) M := by
    simpa [subst_shift_one 0 N M] using BetaStep.beta (shift 1 0 M) N
  exact (MultiBeta.appL (.single h₁)).trans (.single h₂)

/-- Multi-step reduction `((sTerm M) N) P ↠_β (M P)(N P)`. -/
theorem multiBeta_sTerm_app (M N P : UntypedLambda) :
    MultiBeta (.app (.app (.app sTerm M) N) P) (.app (.app M P) (.app N P)) := by
  have hs₁ : BetaStep (.app sTerm M)
      (.lam (.lam (.app (.app (shift 2 0 M) (.var 0)) (.app (.var 1) (.var 0))))) := by
    have hb := BetaStep.beta
      (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) M
    simpa [sTerm, subst_lam, subst_app, subst_var, shift_add 1 1 0 M] using hb
  have hs₂ : BetaStep
      (.app (.lam (.lam (.app (.app (shift 2 0 M) (.var 0)) (.app (.var 1) (.var 0))))) N)
      (.lam (.app (.app (shift 1 0 M) (.var 0)) (.app (shift 1 0 N) (.var 0)))) := by
    have hcan : subst 1 (shift 1 0 N) (shift 2 0 M) = shift 1 0 M :=
      subst_shift_cancel (c := 0) (j := 1) (d := 1) (by omega) (by omega) (shift 1 0 N) M
    have hb := BetaStep.beta
      (.lam (.app (.app (shift 2 0 M) (.var 0)) (.app (.var 1) (.var 0)))) N
    simpa [subst_lam, subst_app, subst_var, hcan] using hb
  have hs₃ : BetaStep
      (.app (.lam (.app (.app (shift 1 0 M) (.var 0)) (.app (shift 1 0 N) (.var 0)))) P)
      (.app (.app M P) (.app N P)) := by
    have hb := BetaStep.beta (.app (.app (shift 1 0 M) (.var 0)) (.app (shift 1 0 N) (.var 0))) P
    simpa [subst_app, subst_var, subst_shift_one 0 P M, subst_shift_one 0 P N] using hb
  exact (MultiBeta.appL (MultiBeta.appL (.single hs₁))).trans
    ((MultiBeta.appL (.single hs₂)).trans (.single hs₃))

/-- `kTerm` is a $\beta$-normal form. -/
theorem isNormalForm_kTerm : Relation.IsNormalForm BetaStep kTerm := by
  intro t ht
  cases ht with | lam h₁ => cases h₁ with | lam h₂ => exact BetaStep.not_var 1 _ h₂

/-- `sTerm` is a $\beta$-normal form. -/
theorem isNormalForm_sTerm : Relation.IsNormalForm BetaStep sTerm := by
  intro t ht
  cases ht with
  | lam h₁ => cases h₁ with | lam h₂ => cases h₂ with | lam h₃ => cases h₃ with
    | appL h₄ => cases h₄ with
      | appL h₅ => exact BetaStep.not_var 2 _ h₅
      | appR h₅ => exact BetaStep.not_var 0 _ h₅
    | appR h₄ => cases h₄ with
      | appL h₅ => exact BetaStep.not_var 1 _ h₅
      | appR h₅ => exact BetaStep.not_var 0 _ h₅

/-- Setoid on `UntypedLambda` induced by $\beta$-equivalence `BetaEquiv`. -/
@[expose, instance_reducible]
def betaEquivSetoid : Setoid UntypedLambda := Relation.EqvGen.setoid BetaStep

/-- Untyped $\lambda$-terms modulo $\beta$-equivalence (`{examplepca}` item (3a)). -/
@[expose] def BetaQuot : Type := Quotient betaEquivSetoid

/-- Canonical quotient map from `UntypedLambda` to `BetaQuot`. -/
@[expose] def betaMk (M : UntypedLambda) : BetaQuot := Quotient.mk betaEquivSetoid M

/-- Quotient equality in `BetaQuot` characterizes `BetaEquiv`. -/
@[simp, grind =]
theorem betaMk_eq_iff {M N : UntypedLambda} : betaMk M = betaMk N ↔ BetaEquiv M N := Quotient.eq

/-- Induction principle for `BetaQuot`. -/
theorem BetaQuot.ind {p : BetaQuot → Prop} (h : ∀ M : UntypedLambda, p (betaMk M))
    (q : BetaQuot) : p q := Quotient.ind h q

/-- Application multiplication on `BetaQuot`. -/
@[instance_reducible]
instance instMulBetaQuot : Mul BetaQuot where
  mul := Quotient.lift₂ (fun M N ↦ betaMk (.app M N)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (BetaEquiv.app h₁ h₂)

/-- Application on `BetaQuot` descends from term application. -/
@[simp, grind =]
theorem betaMk_mul (M N : UntypedLambda) : betaMk M * betaMk N = betaMk (.app M N) := by rfl

/-- Untyped $\lambda$-terms modulo $\beta$-equivalence form a total `CombinatoryAlgebra`
(`{examplepca}` item (3a)). -/
@[instance_reducible]
instance instCombinatoryAlgebraBetaQuot : CombinatoryAlgebra BetaQuot where
  kComb := betaMk kTerm
  sComb := betaMk sTerm
  mul_kComb a b := Quotient.inductionOn₂ a b fun M N ↦
    Quotient.sound (Relation.EqvGen.reflTransGen_le_eqvGen BetaStep _ _ (multiBeta_kTerm_app M N))
  mul_sComb a b c := Quotient.inductionOn₃ a b c fun M N P ↦
    Quotient.sound (Relation.EqvGen.reflTransGen_le_eqvGen BetaStep _ _ (multiBeta_sTerm_app M N P))

/-- The $K$ combinator in `BetaQuot` is the equivalence class of `kTerm`. -/
@[simp, grind =]
theorem betaQuot_kComb_eq : (CombinatoryAlgebra.kComb : BetaQuot) = betaMk kTerm := by rfl

/-- The $S$ combinator in `BetaQuot` is the equivalence class of `sTerm`. -/
@[simp, grind =]
theorem betaQuot_sComb_eq : (CombinatoryAlgebra.sComb : BetaQuot) = betaMk sTerm := by rfl

/-- The combinators $K$ and $S$ are distinct in `BetaQuot`. -/
theorem kTerm_ne_sTerm_in_betaQuot :
    (CombinatoryAlgebra.kComb : BetaQuot) ≠ CombinatoryAlgebra.sComb := by
  intro heq
  have hβ : BetaEquiv kTerm sTerm := betaMk_eq_iff.mp (by simpa using heq)
  have hks := Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent isConfluent_betaStep
    hβ isNormalForm_kTerm isNormalForm_sTerm
  cases hks

/-- `BetaQuot` is nontrivial. -/
instance instNontrivialBetaQuot : Nontrivial BetaQuot :=
  ⟨⟨CombinatoryAlgebra.kComb, CombinatoryAlgebra.sComb, kTerm_ne_sTerm_in_betaQuot⟩⟩

/-- Canonical absolute, discrete, total PCA on `DiscretePoset BetaQuot` (`{examplepca}`(3a)). -/
@[instance_reducible]
def betaQuotPCA : PartialCombinatoryAlgebra (DiscretePoset BetaQuot) :=
  PartialCombinatoryAlgebra.ofCombinatoryAlgebra BetaQuot

/-- `betaQuotPCA` is total. -/
theorem betaQuotPCA_isTotal : PartialApplicativePoset.IsTotal (DiscretePoset BetaQuot) :=
  PartialCombinatoryAlgebra.ofCombinatoryAlgebra_isTotal BetaQuot

/-- `betaQuotPCA` is discrete. -/
theorem betaQuotPCA_isDiscrete : PartialApplicativePoset.IsDiscrete (DiscretePoset BetaQuot) :=
  PartialCombinatoryAlgebra.ofCombinatoryAlgebra_isDiscrete BetaQuot

/-- `betaQuotPCA` has an absolute filter (`Set.univ`). -/
theorem betaQuotPCA_isAbsolute :
    PartialApplicativePoset.IsAbsoluteFilter (betaQuotPCA.filter : Set (DiscretePoset BetaQuot)) :=
  PartialCombinatoryAlgebra.ofCombinatoryAlgebra_isAbsoluteFilter BetaQuot

/-- `DiscretePoset BetaQuot` is nontrivial. -/
instance instNontrivialDiscreteBetaQuot : Nontrivial (DiscretePoset BetaQuot) := inferInstance

/-- Implicative algebra on `LowerSet (DiscretePoset BetaQuot)` (`{impalgfromtcas}`). -/
@[expose] def betaQuotImplicativeAlgebra : ImplicativeAlgebra.{0} :=
  totalCAImplicativeAlgebra BetaQuot

/-- Arrow algebra on `PER (DiscretePoset BetaQuot)` (`{PERsasanarrowalgebra}`). -/
@[expose] def betaQuotArrowAlgebra : ArrowAlgebra.{0} :=
  perArrowAlgebra (DiscretePoset BetaQuot)

end BetaQuotientCA

/-! ### Section 4: Item (3b) — Raw `MultiBeta` Preorder and Strict PCA Obstructions -/

section MultiBetaDisproofs

/-- Auxiliary looping abstraction `λ x. (λ y. y) (x x)` for disproving antisymmetry of
`MultiBeta`. -/
def omegaW : UntypedLambda := .lam (.app (.lam (.var 0)) (.app (.var 0) (.var 0)))

/-- Self-application `omegaW omegaW` reducing in one step to `omegaStep`. -/
def omegaLoop : UntypedLambda := .app omegaW omegaW

/-- Term `(λ y. y) (omegaW omegaW)` reducing in one step back to `omegaLoop`. -/
def omegaStep : UntypedLambda := .app (.lam (.var 0)) (.app omegaW omegaW)

/-- One-step $\beta$-reduction `omegaLoop →β omegaStep`. -/
theorem betaStep_omegaLoop_omegaStep : BetaStep omegaLoop omegaStep := by
  have hb := BetaStep.beta (.app (.lam (.var 0)) (.app (.var 0) (.var 0))) omegaW
  simpa [omegaLoop, omegaStep, omegaW, subst_app, subst_lam, subst_var] using hb

/-- One-step $\beta$-reduction `omegaStep →β omegaLoop`. -/
theorem betaStep_omegaStep_omegaLoop : BetaStep omegaStep omegaLoop := by
  have hb := BetaStep.beta (.var 0) (.app omegaW omegaW)
  simpa [omegaStep, omegaLoop, subst_var] using hb

/-- The mutually reducing terms `omegaLoop` and `omegaStep` are syntactically distinct. -/
theorem omegaLoop_ne_omegaStep : omegaLoop ≠ omegaStep := by decide

/-- Multi-step $\beta$-reduction `MultiBeta` is not antisymmetric on `UntypedLambda`. -/
theorem not_antisymm_multiBeta : ¬ Std.Antisymm MultiBeta := fun h ↦
  omegaLoop_ne_omegaStep (h.antisymm omegaLoop omegaStep
    (.single betaStep_omegaLoop_omegaStep) (.single betaStep_omegaStep_omegaLoop))

/-- No `PartialOrder` on `UntypedLambda` has order relation equivalent to `MultiBeta`. -/
theorem not_exists_partialOrder_multiBeta :
    IsEmpty { po : PartialOrder UntypedLambda //
      ∀ x y : UntypedLambda, po.le x y ↔ MultiBeta x y } :=
  ⟨fun ⟨po, hle⟩ ↦ omegaLoop_ne_omegaStep (po.le_antisymm omegaLoop omegaStep
    ((hle omegaLoop omegaStep).mpr (.single betaStep_omegaLoop_omegaStep))
    ((hle omegaStep omegaLoop).mpr (.single betaStep_omegaStep_omegaLoop)))⟩

/-- Preorder instance `IsPreorder UntypedLambda MultiBeta`. -/
instance instIsPreorderMultiBeta : IsPreorder UntypedLambda MultiBeta where
  refl _ := Relation.ReflTransGen.refl
  trans _ _ _ := Relation.ReflTransGen.trans

/-- Poset reflection of `(UntypedLambda, MultiBeta)` via `Antisymmetrization`. -/
abbrev BetaPreorderQuot : Type := Antisymmetrization UntypedLambda MultiBeta

/-- Canonical partial order on `BetaPreorderQuot` induced by `MultiBeta`. -/
@[instance_reducible]
instance instPartialOrderBetaPreorderQuot : PartialOrder BetaPreorderQuot where
  le := Quotient.lift₂ MultiBeta fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl a := Quotient.inductionOn' a fun _ ↦ Relation.ReflTransGen.refl
  le_trans a b c := Quotient.inductionOn₃' a b c fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm a b := Quotient.inductionOn₂' a b fun _ _ h₁ h₂ ↦ Quotient.sound' ⟨h₁, h₂⟩

/-- Order characterization on representatives in `BetaPreorderQuot`. -/
@[simp, grind =]
theorem toAntisymmetrization_multiBeta_le_iff (M N : UntypedLambda) :
    (toAntisymmetrization MultiBeta M : BetaPreorderQuot) ≤
      toAntisymmetrization MultiBeta N ↔ MultiBeta M N := by rfl

/-- Total application on `BetaPreorderQuot` descending from term application. -/
@[expose] def betaPreorderApp : BetaPreorderQuot → BetaPreorderQuot → BetaPreorderQuot :=
  Quotient.lift₂ (fun M N ↦ (toAntisymmetrization MultiBeta (.app M N) : BetaPreorderQuot))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound' ⟨MultiBeta.app h₁.1 h₂.1, MultiBeta.app h₁.2 h₂.2⟩

/-- Evaluation of `betaPreorderApp` on representatives. -/
@[simp, grind =]
theorem betaPreorderApp_mk (M N : UntypedLambda) :
    betaPreorderApp (toAntisymmetrization MultiBeta M) (toAntisymmetrization MultiBeta N) =
      toAntisymmetrization MultiBeta (.app M N) := by rfl

/-- No element `k : BetaPreorderQuot` satisfies the strict `K`-combinator equality
`betaPreorderApp (betaPreorderApp k a) b = a` for all `a, b`. -/
theorem not_exists_kComb_eq_betaPreorderQuot :
    ¬ ∃ k : BetaPreorderQuot, ∀ a b : BetaPreorderQuot,
      betaPreorderApp (betaPreorderApp k a) b = a := by
  rintro ⟨k, hk⟩
  refine Quotient.inductionOn' k (fun K hK ↦ ?_) hk
  have heq := hK (toAntisymmetrization MultiBeta (.var 0))
    (toAntisymmetrization MultiBeta (.var 0))
  change betaPreorderApp (betaPreorderApp (toAntisymmetrization MultiBeta K) _) _ = _ at heq
  rw [betaPreorderApp_mk, betaPreorderApp_mk, toAntisymmetrization_eq] at heq
  exact nomatch MultiBeta.var_iff.mp heq.2

/-- In `BetaPreorderQuot`, `[kTerm]` satisfies the strict inequality
`[kTerm · [x₀] · [x₀]] < [x₀]`. -/
theorem betaPreorderApp_kTerm_var_lt :
    betaPreorderApp
        (betaPreorderApp (toAntisymmetrization MultiBeta kTerm)
          (toAntisymmetrization MultiBeta (.var 0)))
        (toAntisymmetrization MultiBeta (.var 0)) <
      toAntisymmetrization MultiBeta (.var 0) := by
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · rw [betaPreorderApp_mk, betaPreorderApp_mk, toAntisymmetrization_multiBeta_le_iff]
    exact multiBeta_kTerm_app (.var 0) (.var 0)
  · rw [betaPreorderApp_mk, betaPreorderApp_mk, toAntisymmetrization_eq] at heq
    exact nomatch MultiBeta.var_iff.mp heq.2

/-- There is no `PartialCombinatoryAlgebra BetaPreorderQuot` whose application agrees with
`betaPreorderApp`. -/
theorem isEmpty_pca_betaPreorderQuot :
    IsEmpty { P : PartialCombinatoryAlgebra BetaPreorderQuot //
      ∀ x y : BetaPreorderQuot, P.toPartialApplicativePoset.app x y =
        Part.some (betaPreorderApp x y) } := by
  refine ⟨fun ⟨P, happ⟩ ↦ not_exists_kComb_eq_betaPreorderQuot ⟨P.kComb, fun a b ↦ ?_⟩⟩
  have hk := P.kComb_app a b
  have hm₁ : betaPreorderApp P.kComb a ∈ P.toPartialApplicativePoset.app P.kComb a := by
    rw [happ P.kComb a]; exact Part.mem_some _
  have h₁ : (P.toPartialApplicativePoset.app P.kComb a).get (P.kComb_dom₁ a) =
      betaPreorderApp P.kComb a :=
    Part.get_eq_of_mem hm₁ (P.kComb_dom₁ a)
  have hm₂ : betaPreorderApp (betaPreorderApp P.kComb a) b ∈
      P.toPartialApplicativePoset.app
        ((P.toPartialApplicativePoset.app P.kComb a).get (P.kComb_dom₁ a)) b := by
    rw [h₁, happ]; exact Part.mem_some _
  exact ((Part.get_eq_of_mem hm₂ (P.kComb_dom₂ a b)).symm).trans hk

end MultiBetaDisproofs

/-! ### Section 5: Item (3b) — `BetaPreorderQuot` as a Total Absolute `LaxCombinatoryPoset` -/

section BetaPreorderRepairs

open PartialApplicativePoset LaxCombinatoryPoset

/-- `(UntypedLambda, MultiBeta)` satisfies reflexivity, transitivity, monotone application, and the
relaxed `{pca}` reduction laws `(K a) b ≤ a` and `((S a) b) c ≤ (a c)(b c)`, failing only `{pap}`
partial-order antisymmetry (`not_antisymm_multiBeta`). -/
theorem untypedLambda_lax_combinatory_preorder :
    (∀ M : UntypedLambda, MultiBeta M M) ∧
    (∀ M N P : UntypedLambda, MultiBeta M N → MultiBeta N P → MultiBeta M P) ∧
    (∀ M₁ M₂ N₁ N₂ : UntypedLambda,
      MultiBeta M₁ M₂ → MultiBeta N₁ N₂ → MultiBeta (.app M₁ N₁) (.app M₂ N₂)) ∧
    (∀ M N : UntypedLambda, MultiBeta (.app (.app kTerm M) N) M) ∧
    (∀ M N P : UntypedLambda,
      MultiBeta (.app (.app (.app sTerm M) N) P) (.app (.app M P) (.app N P))) :=
  ⟨MultiBeta.refl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun _ _ _ _ h₁ h₂ ↦ MultiBeta.app h₁ h₂,
    multiBeta_kTerm_app, multiBeta_sTerm_app⟩

/-- Poset reflection `BetaPreorderQuot` forms a total, absolute `LaxCombinatoryPoset` under the
relaxed `{pca}` axiom `(K a) b ≤ a` (`{examplepca}`(3)). -/
@[instance_reducible]
instance instLaxCombinatoryPosetBetaPreorderQuot : LaxCombinatoryPoset BetaPreorderQuot :=
  let pa : PartialApplicativePoset BetaPreorderQuot :=
    { app := fun x y ↦ Part.some (betaPreorderApp x y)
      app_dom_mono := fun _ _ _ ↦ trivial
      app_get_le := fun {a a' b b'} ha hb _ ↦ by
        refine Quotient.inductionOn₂' a a' (fun M M' hM ↦ ?_) ha
        refine Quotient.inductionOn₂' b b' (fun N N' hN ↦ ?_) hb
        exact MultiBeta.app hM hN }
  { toPartialApplicativePoset := pa
    filter := Set.univ
    isFilter := @isApplicativeFilter_univ _ pa
    kComb := toAntisymmetrization MultiBeta kTerm
    sComb := toAntisymmetrization MultiBeta sTerm
    kComb_mem := Set.mem_univ _
    sComb_mem := Set.mem_univ _
    kComb_dom₁ := fun _ ↦ trivial
    kComb_dom₂ := fun _ _ ↦ trivial
    kComb_app_le := fun a b ↦ Quotient.inductionOn₂' a b fun M N ↦ multiBeta_kTerm_app M N
    sComb_dom₁ := fun _ ↦ trivial
    sComb_dom₂ := fun _ _ ↦ trivial
    sComb_app_dom := fun _ _ _ ↦ trivial
    sComb_app_le := fun {a b c} _ _ _ ↦
      Quotient.inductionOn₃' a b c fun M N P ↦ multiBeta_sTerm_app M N P }

/-- Application in `LaxCombinatoryPoset BetaPreorderQuot` is `Part.some ∘∘ betaPreorderApp`. -/
@[simp, grind =]
theorem betaPreorderQuot_app_eq (x y : BetaPreorderQuot) :
    app x y = Part.some (betaPreorderApp x y) := by rfl

/-- The $K$ combinator in `BetaPreorderQuot` is the class of `kTerm`. -/
@[simp, grind =]
theorem betaPreorderQuot_kComb_eq :
    (LaxCombinatoryPoset.kComb : BetaPreorderQuot) = toAntisymmetrization MultiBeta kTerm := by
  rfl

/-- The $S$ combinator in `BetaPreorderQuot` is the class of `sTerm`. -/
@[simp, grind =]
theorem betaPreorderQuot_sComb_eq :
    (LaxCombinatoryPoset.sComb : BetaPreorderQuot) = toAntisymmetrization MultiBeta sTerm := by
  rfl

/-- `BetaPreorderQuot` is total as a partial applicative poset. -/
theorem betaPreorderQuot_isTotal : IsTotal BetaPreorderQuot := by
  rw [isTotal_iff]; exact fun _ _ ↦ trivial

/-- `BetaPreorderQuot` has an absolute filter (`Set.univ`). -/
theorem betaPreorderQuot_isAbsolute :
    IsAbsoluteFilter (LaxCombinatoryPoset.filter : Set BetaPreorderQuot) := by
  rw [isAbsoluteFilter_iff]; rfl

/-- Every equivalence class in `BetaPreorderQuot` maps canonically to `BetaQuot` since mutually
reducing terms are $\beta$-convertible. -/
theorem antisymmRel_multiBeta_betaEquiv {M N : UntypedLambda} (h : AntisymmRel MultiBeta M N) :
    BetaEquiv M N :=
  Relation.EqvGen.reflTransGen_le_eqvGen BetaStep M N h.1

/-- Canonical map `BetaPreorderQuot → BetaQuot`. -/
@[expose] def betaPreorderToBetaQuot : BetaPreorderQuot → BetaQuot :=
  Quotient.lift betaMk fun _ _ h ↦ Quotient.sound (antisymmRel_multiBeta_betaEquiv h)

/-- `betaPreorderToBetaQuot` commutes with quotient projections. -/
@[simp, grind =]
theorem betaPreorderToBetaQuot_mk (M : UntypedLambda) :
    betaPreorderToBetaQuot (toAntisymmetrization MultiBeta M) = betaMk M := by rfl

/-- The combinators `[kTerm]` and `[sTerm]` are distinct in `BetaPreorderQuot`. -/
theorem kTerm_ne_sTerm_in_betaPreorderQuot :
    (LaxCombinatoryPoset.kComb : BetaPreorderQuot) ≠ LaxCombinatoryPoset.sComb := by
  intro heq
  apply kTerm_ne_sTerm_in_betaQuot
  rw [betaQuot_kComb_eq, betaQuot_sComb_eq, ← betaPreorderToBetaQuot_mk,
    ← betaPreorderToBetaQuot_mk, ← betaPreorderQuot_kComb_eq, ← betaPreorderQuot_sComb_eq]
  exact congrArg betaPreorderToBetaQuot heq

/-- `BetaPreorderQuot` is nontrivial. -/
instance instNontrivialBetaPreorderQuot : Nontrivial BetaPreorderQuot :=
  ⟨⟨LaxCombinatoryPoset.kComb, LaxCombinatoryPoset.sComb, kTerm_ne_sTerm_in_betaPreorderQuot⟩⟩

/-- Concrete implicative algebra on `LowerSet BetaPreorderQuot` (`{impalgfromtcas}`). -/
@[expose] def betaPreorderQuotImplicativeAlgebra : ImplicativeAlgebra.{0} :=
  laxDownSetImplicativeAlgebra BetaPreorderQuot betaPreorderQuot_isTotal

/-- Concrete arrow algebra on `LowerSet BetaPreorderQuot` (`{arrowalgfrompcas}`). -/
@[expose] def betaPreorderQuotDownSetArrowAlgebra : ArrowAlgebra.{0} :=
  laxDownSetArrowAlgebra BetaPreorderQuot

/-- Concrete arrow algebra on `PER BetaPreorderQuot` (`{PERsasanarrowalgebra}`). -/
@[expose] def betaPreorderQuotPERArrowAlgebra : ArrowAlgebra.{0} :=
  laxPERArrowAlgebra BetaPreorderQuot

end BetaPreorderRepairs

end Papers.arxiv_2308_14096

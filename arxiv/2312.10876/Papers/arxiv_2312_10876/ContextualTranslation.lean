module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_10876.FreeTenseAlgebras

/-!
# 2-Contextual Translations Between `tDRL` and `tICRL`

This module formalizes Subsection 7.1 (lines 862–929) and the main contextual-translation results
(lines 1007–1095) of Calomino, Pelaitay, and Zuluaga Botero,
*An alternative definition of tense operators on residuated lattices* (`arXiv:2312.10876v1`):

- General 2-matrix power language `LangPow2 L` (`L^2`, lines 864–870), 2-matrix power structure
  `MatrixPower2 L A` (`A^{[2]}`, lines 871–877), and functorial action `MatrixPower2.map`
  (`h^{[2]} = h × h`, line 877) preserving identities and composition.
- Arity-preserving 2-translations `TwoTranslation L₁ L₂` (`τ : L₁ → L₂^2`, lines 879–883),
  recursive term translation `TwoTranslation.onTerm` (`τ_*`, lines 884–899), and equation-set
  translation `TwoTranslation.onEqSet` (`τ^*`, lines 900–910).
- Relativized equational consequence `EqConsequence K Φ ε δ` (`Φ ⊨_K ε ≈ δ`), general
  2-contextual translations `IsTwoContextualTranslation` (conditions (1) and (2), lines 912–924),
  and `IsNontrivialTwoContextualTranslation` (lines 925–928).
- Explicit 2-translation `kalmanTwoTranslation : TwoTranslation tDRLLang tICRLLang` (`τ`, Lemma 44,
  lines 1017–1084), together with the proof `kalman_diagram_commutes`
  that `τ(ψ)` makes the adjunction diagram `π_n ∘ τ(ψ) = C(ψ) ∘ h` commute for every function symbol
  `ψ` of `tDRLLang` (lines 1007–1084), plus coordinatewise evaluation in `KalmanAlgebra L`
  (`realize_kalmanAlgebra_eq_onTerm`).
- Orthogonality context `kalmanContext` (`Θ = {x₁ * x₂ ≈ 0}`, line 1086), proof that
  `(kalmanTwoTranslation, kalmanContext)` is a nontrivial 2-contextual translation
  (`isTwoContextualTranslation_kalman`, `isNontrivialTwoContextualTranslation_kalman`), and
  Theorem 45 (`kalman_equational_consequence_iff`, lines 1089–1095): bidirectional equational
  consequence `Φ ⊨_{tDRL} ε ≈ δ ↔ τ^*(Φ) ∪ Θ_λ ⊨_{tICRL} τ_*(ε ≈ δ)` for arbitrary variable types
  `α : Type*`.
- Sharpness theorem `not_kalman_translation_without_T4_inf`: without `(T4_inf)`, the `(t4)` identity
  `G(x ⊔ y) ≤ G x ⊔ F y` holds in `tDRL` while its `τ_*`-translation under `Θ` fails in
  `SixElemKalmanCounterexample`.

## Main declarations

- `LangPow2`, `MatrixPower2`, `MatrixPower2.map`.
- `TwoTranslation`, `TwoTranslation.onTerm`, `TwoTranslation.onEqSet`.
- `EqConsequence`, `IsTwoContextualTranslation`, `IsNontrivialTwoContextualTranslation`.
- `kalmanTwoTranslation`, `kalman_diagram_commutes` (Lemma 44).
- `kalmanContext`, `isTwoContextualTranslation_kalman`,
  `isNontrivialTwoContextualTranslation_kalman`.
- `kalman_equational_consequence_iff` (Theorem 45), `not_kalman_translation_without_T4_inf`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 7
(lines 862–929, 1007–1095):

- 2-matrix power `L^2` and `A^{[2]}` (lines 864–877): `LangPow2`, `MatrixPower2`,
  `MatrixPower2.map`.
- 2-translations `τ`, `τ_*`, `τ^*` (lines 879–910): `TwoTranslation`, `TwoTranslation.onTerm`,
  `TwoTranslation.onEqSet`.
- 2-contextual translations and nontriviality (lines 912–928): `EqConsequence`,
  `IsTwoContextualTranslation`, `IsNontrivialTwoContextualTranslation`.
- Lemma 44 (lines 1017–1084): `kalmanTwoTranslation`,
  `kalman_diagram_commutes`, `realize_kalmanAlgebra_eq_onTerm`.
- Theorem 45 (lines 1089–1095): `kalman_equational_consequence_iff`.
-/

public section

namespace Papers.arxiv_2312_10876

open FirstOrder FirstOrder.Language CategoryTheory

universe u v w u₁ v₁ u₂ v₂

/-! ### 2-Matrix Power Language `L^2` and Structure `A^{[2]}` -/

/-- The 2-matrix power language `L^2`: an algebraic language whose `n`-ary function symbols are
pairs `(t₁, t₂)` of `L`-terms over `Fin n × Fin 2` (`X_n = {x_j¹, x_j² : 1 ≤ j ≤ n}`). -/
@[expose] def LangPow2 (L : Language.{u, v}) : Language.{u, 0} where
  Functions n := L.Term (Fin n × Fin 2) × L.Term (Fin n × Fin 2)
  Relations _ := Empty

/-- `LangPow2 L` has no relation symbols. -/
instance instIsAlgebraicLangPow2 (L : Language.{u, v}) : (LangPow2 L).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier `A^{[2]} := A × A` of the 2-matrix power of an `L`-structure `A`. -/
abbrev MatrixPower2 (_L : Language.{u, v}) (A : Type w) : Type w := A × A

namespace MatrixPower2

section

variable {L : Language.{u, v}} {A : Type w} {B : Type*} {C : Type*}
  [L.Structure A] [L.Structure B] [L.Structure C]

/-- Canonical `(LangPow2 L).Structure` on `MatrixPower2 L A`:
`f^{A^[2]}((a₁¹, a₁²), …, (a_n¹, a_n²)) := (t₁^A(…), t₂^A(…))`. -/
instance instStructure : (LangPow2 L).Structure (MatrixPower2 L A) where
  funMap {_} f xs :=
    let val := fun p : Fin _ × Fin 2 ↦ if p.2 = 0 then (xs p.1).1 else (xs p.1).2
    (f.1.realize val, f.2.realize val)
  RelMap {_} r _ := Empty.elim r

/-- Functorial action `h^{[2]} := h × h` of an `L`-homomorphism `h : A →[L] B` on 2-matrix
powers. -/
@[expose] def map (h : A →[L] B) : MatrixPower2 L A →[LangPow2 L] MatrixPower2 L B where
  toFun p := (h p.1, h p.2)
  map_fun' {_} f xs := by
    change (h (f.1.realize _), h (f.2.realize _)) = (f.1.realize _, f.2.realize _)
    rw [← HomClass.realize_term h, ← HomClass.realize_term h]
    congr 2 <;> funext p <;> cases h0 : (p.2 == 0) <;> simp_all
  map_rel' {_} r _ := Empty.elim r

@[simp] lemma map_apply (h : A →[L] B) (p : MatrixPower2 L A) :
    map h p = (h p.1, h p.2) := rfl

@[simp] lemma map_id : map (Hom.id L A) = Hom.id (LangPow2 L) (MatrixPower2 L A) :=
  Hom.ext fun _ ↦ rfl

@[simp] lemma map_comp (g : B →[L] C) (f : A →[L] B) :
    map (g.comp f) = (map g).comp (map f) :=
  Hom.ext fun _ ↦ rfl

end

end MatrixPower2

/-! ### 2-Translations `τ`, `τ_*`, `τ^*` and 2-Contextual Translations -/

/-- An arity-preserving 2-translation `τ : L₁ → L₂^2`, sending every `n`-ary function symbol of
`L₁` to a pair of `L₂`-terms over `Fin n × Fin 2`. -/
structure TwoTranslation (L₁ : Language) (L₂ : Language) where
  /-- Action on `n`-ary function symbols. -/
  onFunc {n : ℕ} : L₁.Functions n → L₂.Term (Fin n × Fin 2) × L₂.Term (Fin n × Fin 2)

namespace TwoTranslation

section

variable {L₁ L₂ : Language}

/-- Helper substituting pairs `(s_i¹, s_i²)` of `L₂`-terms into a term over `Fin n × Fin 2`. -/
@[expose] def substPair {α : Type*} {n : ℕ} (t : L₂.Term (Fin n × Fin 2))
    (children : Fin n → L₂.Term (α × Fin 2) × L₂.Term (α × Fin 2)) :
    L₂.Term (α × Fin 2) :=
  t.subst fun p ↦ if p.2 = 0 then (children p.1).1 else (children p.1).2

private lemma subst_var_id {L : Language} {γ : Type*} (s : L.Term γ) :
    s.subst Term.var = s := by
  induction s with
  | var => rfl
  | func _ _ ih => simp [Term.subst, ih]

/-- Recursive extension `τ_* : L₁.Term α → L₂.Term (α × Fin 2) × L₂.Term (α × Fin 2)` of a
2-translation `τ`. -/
@[expose] def onTerm (τ : TwoTranslation L₁ L₂) {α : Type*} :
    L₁.Term α → L₂.Term (α × Fin 2) × L₂.Term (α × Fin 2)
  | .var j => (.var (j, 0), .var (j, 1))
  | .func f ts =>
    let cs := fun i ↦ τ.onTerm (ts i)
    (substPair (τ.onFunc f).1 cs, substPair (τ.onFunc f).2 cs)

@[simp] lemma onTerm_var (τ : TwoTranslation L₁ L₂) {α : Type*} (j : α) :
    τ.onTerm (.var j) = (.var (j, 0), .var (j, 1)) := rfl

@[simp] lemma onTerm_func (τ : TwoTranslation L₁ L₂) {α : Type*} {n : ℕ}
    (f : L₁.Functions n) (ts : Fin n → L₁.Term α) :
    τ.onTerm (.func f ts) =
      (substPair (τ.onFunc f).1 (fun i ↦ τ.onTerm (ts i)),
       substPair (τ.onFunc f).2 (fun i ↦ τ.onTerm (ts i))) := rfl

/-- Coordinatewise translation of a single `L₁`-equation `(ε, δ)` into its two `L₂`-equations
`(τ_*(ε).1, τ_*(δ).1)` and `(τ_*(ε).2, τ_*(δ).2)`. -/
@[expose] def onEq (τ : TwoTranslation L₁ L₂) {α : Type*} (eq : L₁.Equation α) :
    Set (L₂.Equation (α × Fin 2)) :=
  {((τ.onTerm eq.1).1, (τ.onTerm eq.2).1), ((τ.onTerm eq.1).2, (τ.onTerm eq.2).2)}

/-- Equation-set map `τ^* : Set (L₁.Equation α) → Set (L₂.Equation (α × Fin 2))`. -/
@[expose] def onEqSet (τ : TwoTranslation L₁ L₂) {α : Type*} (Φ : Set (L₁.Equation α)) :
    Set (L₂.Equation (α × Fin 2)) :=
  {e | ∃ eq ∈ Φ, e ∈ τ.onEq eq}

end

end TwoTranslation

/-- Relativized equational consequence `Φ ⊨_K ε ≈ δ`: for every structure `A ∈ K` and valuation
`v : α → A` satisfying all equations in `Φ`, `ε.realize v = δ.realize v`. -/
@[expose] def EqConsequence {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {α : Type*}
    (Φ : Set (L.Equation α)) (ε δ : L.Term α) : Prop :=
  ∀ A ∈ K, ∀ v : α → A,
    (∀ eq ∈ Φ, eq.1.realize v = eq.2.realize v) → ε.realize v = δ.realize v

/-- Set-level relativized equational consequence `Φ ⊨_K Ψ`: every equation in `Ψ` is an equational
consequence of `Φ` relative to `K`. -/
@[expose] def EqConsequenceSet {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    {α : Type*} (Φ Ψ : Set (L.Equation α)) : Prop :=
  ∀ eq ∈ Ψ, EqConsequence K Φ eq.1 eq.2

/-- Instantiating a 2-variable context `Θ ⊆ Eq(L₂, Fin 2)` at a pair of terms `(t₁, t₂)`. -/
@[expose] def instantiateContext {L₂ : Language} {α : Type*}
    (Θ : Set (L₂.Equation (Fin 2))) (t₁ t₂ : L₂.Term α) : Set (L₂.Equation α) :=
  {e | ∃ θ ∈ Θ,
    let σ : Fin 2 → L₂.Term α := ![t₁, t₂]
    e = (θ.1.subst σ, θ.2.subst σ)}

/-- Indexed union `⋃_{j : α} Θ(x_j¹, x_j²)` of context equations over `α × Fin 2`. -/
@[expose] def indexedContext {L₂ : Language} (Θ : Set (L₂.Equation (Fin 2))) (α : Type*) :
    Set (L₂.Equation (α × Fin 2)) :=
  ⋃ j : α, instantiateContext Θ (.var (j, 0)) (.var (j, 1))

/-- A *2-contextual translation* `(τ, Θ)` from equational consequence relative to `V` into
equational consequence relative to `W`, preserving the context `Θ` under every operation and
transporting equational consequence forward over `α : Type w`. -/
structure IsTwoContextualTranslation
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (V : Set (Bundled.{w} L₁.Structure)) (W : Set (Bundled.{w} L₂.Structure))
    (τ : TwoTranslation L₁ L₂) (Θ : Set (L₂.Equation (Fin 2))) : Prop where
  /-- Every `n`-ary operation `τ(ψ)` preserves the context `Θ`. -/
  preserves_context {n : ℕ} (ψ : L₁.Functions n) :
    EqConsequenceSet W (indexedContext Θ (Fin n))
      (instantiateContext Θ (τ.onFunc ψ).1 (τ.onFunc ψ).2)
  /-- Forward preservation of equational consequence over every variable type `α : Type w`. -/
  forward_consequence {α : Type w} {Φ : Set (L₁.Equation α)} {ε δ : L₁.Term α} :
    EqConsequence V Φ ε δ →
      EqConsequenceSet W (τ.onEqSet Φ ∪ indexedContext Θ α) (τ.onEq (ε, δ))

/-- Nontriviality of a 2-contextual translation `(τ, Θ)`: there exists a pair `(φ₁, φ₂)` of closed
`L₂`-terms valid for `Θ` in `W`, together with an index `i₀ ∈ Fin 2` such that
`Θ(x¹, x²) ∪ Θ(y¹, y²) ⊭_W x^{i₀} ≈ y^{i₀}`. -/
@[expose] def IsNontrivialTwoContextualTranslation
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (V : Set (Bundled.{w} L₁.Structure)) (W : Set (Bundled.{w} L₂.Structure))
    (τ : TwoTranslation L₁ L₂) (Θ : Set (L₂.Equation (Fin 2))) : Prop :=
  IsTwoContextualTranslation V W τ Θ ∧
    ∃ φ : L₂.Term Empty × L₂.Term Empty,
      EqConsequenceSet W ∅ (instantiateContext Θ φ.1 φ.2) ∧
      ∃ i₀ : Fin 2,
        ¬ EqConsequence W (indexedContext Θ (Fin 2)) (.var (0, i₀)) (.var (1, i₀))

/-! ### Explicit 2-Translation `τ` Induced by `C ⊣ K` (Lemma 44) -/

/-- The 2-translation `τ : L_{tDRL} → L_{tICRL}^2` induced by the adjunction `C ⊣ K`. -/
@[expose] def kalmanTwoTranslation : TwoTranslation tDRLLang tICRLLang where
  onFunc {n} f :=
    match n, f with
    | 0, .center => (ticrlBot, ticrlBot)
    | 0, .bot => (ticrlBot, ticrlTop)
    | 0, .top => (ticrlTop, ticrlBot)
    | 1, .G => (ticrlG (.var (0, 0)), ticrlF (.var (0, 1)))
    | 1, .F => (ticrlF (.var (0, 0)), ticrlG (.var (0, 1)))
    | 1, .H => (ticrlH (.var (0, 0)), ticrlP (.var (0, 1)))
    | 1, .P => (ticrlP (.var (0, 0)), ticrlH (.var (0, 1)))
    | 1, .inv => (.var (0, 1), .var (0, 0))
    | 2, .inf => (ticrlInf (.var (0, 0)) (.var (1, 0)), ticrlSup (.var (0, 1)) (.var (1, 1)))
    | 2, .sup => (ticrlSup (.var (0, 0)) (.var (1, 0)), ticrlInf (.var (0, 1)) (.var (1, 1)))
    | 2, .mul =>
      (ticrlMul (.var (0, 0)) (.var (1, 0)),
       ticrlInf (ticrlHimp (.var (0, 0)) (.var (1, 1)))
         (ticrlHimp (.var (1, 0)) (.var (0, 1))))
    | 2, .himp =>
      (ticrlInf (ticrlHimp (.var (0, 0)) (.var (1, 0)))
         (ticrlHimp (.var (1, 1)) (.var (0, 1))),
       ticrlMul (.var (0, 0)) (.var (1, 1)))
    | _ + 3, f => Empty.elim f

section DiagramAndEvaluation

/-- Realizing a `tICRLLang`-term `t` in a `TenseICRDLAlgebra M` at valuation `v` into
`FreeTenseICRL` followed by `liftTense` evaluates to `t.realize v`. -/
private lemma liftTense_quotMk {α : Type u} {M : Type u} [StrongTenseICRDLAlgebra M]
    (v : α → M) (t : tICRLLang.Term α) :
    let _ := instTICRLStructureOfAlgebra M
    FreeTenseICRL.liftTense v (FreeAlgebra.quotMk tICRLClass.{u} α t) = t.realize v := rfl

/-- Endomorphism `ψ_hom : FreeTenseDRL (ULift (Fin 1)) → FreeTenseDRL (ULift (Fin n))`
representing an `n`-ary function symbol `ψ`, sending the single generator `z` to
`ψ(x_1, …, x_n)`. -/
@[expose] def symbolHom {n : ℕ} (ψ : tDRLLang.Functions n) :
    TenseDRLHom (FreeTenseDRL (ULift.{u} (Fin 1))) (FreeTenseDRL (ULift.{u} (Fin n))) :=
  FreeTenseDRL.liftTense fun _ ↦
    @Structure.funMap tDRLLang (FreeTenseDRL (ULift.{u} (Fin n)))
      (instTDRLStructureOfAlgebra _) n ψ (fun i ↦ FreeTenseDRL.var _ (ULift.up i))

/-- Homomorphism
`τ(ψ) : FreeTenseICRL (ULift (Fin 1) × Fin 2) → FreeTenseICRL (ULift (Fin n) × Fin 2)` induced on
free algebras by `kalmanTwoTranslation.onFunc ψ`. -/
@[expose] def tauSymbolHom {n : ℕ} (ψ : tDRLLang.Functions n) :
    TenseICRDLHom
      (FreeTenseICRL (ULift.{u} (Fin 1) × Fin 2))
      (FreeTenseICRL (ULift.{u} (Fin n) × Fin 2)) :=
  let _ := instTICRLStructureOfAlgebra (FreeTenseICRL (ULift.{u} (Fin n) × Fin 2))
  let relab : Fin n × Fin 2 → ULift.{u} (Fin n) × Fin 2 := fun p ↦ (ULift.up p.1, p.2)
  FreeTenseICRL.liftTense fun p ↦
    if p.2 = 0 then
      ((kalmanTwoTranslation.onFunc ψ).1.relabel relab).realize
        (FreeTenseICRL.var (ULift.{u} (Fin n) × Fin 2))
    else
      ((kalmanTwoTranslation.onFunc ψ).2.relabel relab).realize
        (FreeTenseICRL.var (ULift.{u} (Fin n) × Fin 2))

/-- Diagram commutativity for `kalmanTwoTranslation`: for every `n`-ary function symbol `ψ` of
`tDRLLang`, `π_n ∘ τ(ψ) = C(ψ) ∘ h` as homomorphisms
`FreeTenseICRL (ULift (Fin 1) × Fin 2) → ConeAlgebra (FreeTenseDRL (ULift (Fin n)))`. -/
theorem kalman_diagram_commutes {n : ℕ} (ψ : tDRLLang.Functions n) :
    TenseICRDLHom.comp (freeICRLToConeHom (ULift.{u} (Fin n))) (tauSymbolHom ψ) =
      TenseICRDLHom.comp (ConeAlgebra.map (symbolHom ψ))
        (freeICRLToConeHom (ULift.{u} (Fin 1))) := by
  let _ := instTICRLStructureOfAlgebra (FreeTenseICRL (ULift.{u} (Fin n) × Fin 2))
  let _ := instTICRLStructureOfAlgebra (ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin n))))
  let relab : Fin n × Fin 2 → ULift.{u} (Fin n) × Fin 2 := fun p ↦ (ULift.up p.1, p.2)
  have hrealize : ∀ t : tICRLLang.Term (Fin n × Fin 2),
      freeICRLToConeHom (ULift.{u} (Fin n))
        ((t.relabel relab).realize (FreeTenseICRL.var (ULift.{u} (Fin n) × Fin 2))) =
      t.realize (fun p ↦ if p.2 = 0 then
        conePos (FreeTenseDRL.var _ (ULift.up p.1))
      else
        coneNeg (FreeTenseDRL.var _ (ULift.up p.1))) := by
    intro t
    let πHom : FreeTenseICRL (ULift.{u} (Fin n) × Fin 2) →[tICRLLang]
        ConeAlgebra (FreeTenseDRL (ULift.{u} (Fin n))) :=
      tenseICRDLHomEquiv _ _ (freeICRLToConeHom (ULift.{u} (Fin n)))
    change πHom ((t.relabel relab).realize (FreeTenseICRL.var (ULift.{u} (Fin n) × Fin 2))) = _
    rw [← HomClass.realize_term πHom, Term.realize_relabel]
    congr 1
  apply FreeTenseICRL.hom_ext
  rintro ⟨⟨i⟩, j⟩
  fin_cases i
  fin_cases j
  · -- First generator `(0, 0)` (`x₁¹`, sent by `h` to `z ⊔ c`):
    change freeICRLToConeHom (ULift.{u} (Fin n))
        (((kalmanTwoTranslation.onFunc ψ).1.relabel relab).realize (FreeTenseICRL.var _)) =
      ConeAlgebra.map (symbolHom ψ) (conePos (FreeTenseDRL.var _ (ULift.up 0)))
    rw [hrealize]
    apply ConeAlgebra.ext
    cases n with
    | zero =>
      cases ψ
      · -- center: `⊥ = c ⊔ c`
        exact (sup_idem _).symm
      · -- bot: `⊥ = ⊥ ⊔ c`
        exact (bot_sup_eq _).symm
      · -- top: `⊤ = ⊤ ⊔ c`
        exact (top_sup_eq _).symm
    | succ n =>
      cases n with
      | zero =>
        let x := FreeTenseDRL.var (ULift.{u} (Fin 1)) (ULift.up 0)
        cases ψ
        · -- G: `G(x ⊔ c) = G x ⊔ c`
          exact TenseDRLAlgebra.G_sup_center x
        · -- F: `F(x ⊔ c) = F x ⊔ c`
          change TenseDRLAlgebra.F (x ⊔ DRLAlgebra.center) =
            TenseDRLAlgebra.F x ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.F_sup, TenseDRLAlgebra.F_center]
        · -- H: `H(x ⊔ c) = H x ⊔ c`
          exact TenseDRLAlgebra.H_sup_center x
        · -- P: `P(x ⊔ c) = P x ⊔ c`
          change TenseDRLAlgebra.P (x ⊔ DRLAlgebra.center) =
            TenseDRLAlgebra.P x ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.P_sup, TenseDRLAlgebra.P_center]
        · -- inv: `~x ⊔ c = ~x ⊔ c`
          rfl
      | succ n =>
        cases n with
        | zero =>
          let x := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 0)
          let y := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 1)
          cases ψ
          · -- inf: `(x ⊔ c) ⊓ (y ⊔ c) = (x ⊓ y) ⊔ c`
            exact (sup_inf_right x y DRLAlgebra.center).symm
          · -- sup: `(x ⊔ c) ⊔ (y ⊔ c) = (x ⊔ y) ⊔ c`
            change (x ⊔ DRLAlgebra.center) ⊔ (y ⊔ DRLAlgebra.center) = (x ⊔ y) ⊔ DRLAlgebra.center
            ac_rfl
          · -- mul: `((x ⊔ c) * (y ⊔ c)) ⊔ c = (x * y) ⊔ c` (Lemma 17(1)!)
            exact DRLAlgebra.sup_center_mul_sup_center_sup_center x y
          · -- himp: `((x ⊔ c) ⇨_C (y ⊔ c)) ⊓ ((~y ⊔ c) ⇨_C (~x ⊔ c)) = (x ⇨ y) ⊔ c`
            change ((x ⊔ DRLAlgebra.center) ⇨ (y ⊔ DRLAlgebra.center)) ⊓
                ((DRLAlgebra.inv y ⊔ DRLAlgebra.center) ⇨
                  (DRLAlgebra.inv x ⊔ DRLAlgebra.center)) =
              (x ⇨ y) ⊔ DRLAlgebra.center
            have h1 := DRLAlgebra.inv_mul_inv_sup_center_inf x (DRLAlgebra.inv y)
            rw [DRLAlgebra.inv_inv, ← DRLAlgebra.himp_eq_inv_mul_inv,
              ← DRLAlgebra.himp_eq_inv_mul_inv, ← DRLAlgebra.himp_eq_inv_mul_inv] at h1
            exact h1
        | succ _ => exact Empty.elim ψ
  · -- Second generator `(0, 1)` (`x₁²`, sent by `h` to `~z ⊔ c`):
    change freeICRLToConeHom (ULift.{u} (Fin n))
        (((kalmanTwoTranslation.onFunc ψ).2.relabel relab).realize (FreeTenseICRL.var _)) =
      ConeAlgebra.map (symbolHom ψ) (coneNeg (FreeTenseDRL.var _ (ULift.up 0)))
    rw [hrealize]
    apply ConeAlgebra.ext
    cases n with
    | zero =>
      cases ψ
      · -- center: `⊥ = ~c ⊔ c`
        change DRLAlgebra.center = DRLAlgebra.inv DRLAlgebra.center ⊔ DRLAlgebra.center
        rw [DRLAlgebra.inv_center, sup_idem]
      · -- bot: `⊤ = ~⊥ ⊔ c`
        change (⊤ : FreeTenseDRL (ULift.{u} (Fin 0))) =
          DRLAlgebra.inv ⊥ ⊔ DRLAlgebra.center
        rw [DRLAlgebra.inv_bot, top_sup_eq]
      · -- top: `⊥ = ~⊤ ⊔ c`
        change DRLAlgebra.center = DRLAlgebra.inv ⊤ ⊔ DRLAlgebra.center
        rw [DRLAlgebra.inv_top, bot_sup_eq]
    | succ n =>
      cases n with
      | zero =>
        let x := FreeTenseDRL.var (ULift.{u} (Fin 1)) (ULift.up 0)
        cases ψ
        · -- G: `F(~x ⊔ c) = ~(G x) ⊔ c` (lines 1040–1046!)
          change TenseDRLAlgebra.F (DRLAlgebra.inv x ⊔ DRLAlgebra.center) =
            DRLAlgebra.inv (TenseDRLAlgebra.G x) ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.F_sup, TenseDRLAlgebra.F_center, TenseDRLAlgebra.F_def,
            DRLAlgebra.inv_inv]
        · -- F: `G(~x ⊔ c) = ~(F x) ⊔ c`
          change TenseDRLAlgebra.G (DRLAlgebra.inv x ⊔ DRLAlgebra.center) =
            DRLAlgebra.inv (TenseDRLAlgebra.F x) ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.G_sup_center, TenseDRLAlgebra.F_def, DRLAlgebra.inv_inv]
        · -- H: `P(~x ⊔ c) = ~(H x) ⊔ c`
          change TenseDRLAlgebra.P (DRLAlgebra.inv x ⊔ DRLAlgebra.center) =
            DRLAlgebra.inv (TenseDRLAlgebra.H x) ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.P_sup, TenseDRLAlgebra.P_center, TenseDRLAlgebra.P_def,
            DRLAlgebra.inv_inv]
        · -- P: `H(~x ⊔ c) = ~(P x) ⊔ c`
          change TenseDRLAlgebra.H (DRLAlgebra.inv x ⊔ DRLAlgebra.center) =
            DRLAlgebra.inv (TenseDRLAlgebra.P x) ⊔ DRLAlgebra.center
          rw [TenseDRLAlgebra.H_sup_center, TenseDRLAlgebra.P_def, DRLAlgebra.inv_inv]
        · -- inv: `x ⊔ c = ~(~x) ⊔ c`
          change x ⊔ DRLAlgebra.center = DRLAlgebra.inv (DRLAlgebra.inv x) ⊔ DRLAlgebra.center
          rw [DRLAlgebra.inv_inv]
      | succ n =>
        cases n with
        | zero =>
          let x := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 0)
          let y := FreeTenseDRL.var (ULift.{u} (Fin 2)) (ULift.up 1)
          cases ψ
          · -- inf: `(~x ⊔ c) ⊔ (~y ⊔ c) = ~(x ⊓ y) ⊔ c`
            change (DRLAlgebra.inv x ⊔ DRLAlgebra.center) ⊔
                (DRLAlgebra.inv y ⊔ DRLAlgebra.center) =
              DRLAlgebra.inv (x ⊓ y) ⊔ DRLAlgebra.center
            rw [DRLAlgebra.inv_inf]
            ac_rfl
          · -- sup: `(~x ⊔ c) ⊓ (~y ⊔ c) = ~(x ⊔ y) ⊔ c`
            change (DRLAlgebra.inv x ⊔ DRLAlgebra.center) ⊓
                (DRLAlgebra.inv y ⊔ DRLAlgebra.center) =
              DRLAlgebra.inv (x ⊔ y) ⊔ DRLAlgebra.center
            rw [DRLAlgebra.inv_sup, sup_inf_right]
          · -- mul: `((x ⊔ c) ⇨_C (~y ⊔ c)) ⊓ ((y ⊔ c) ⇨_C (~x ⊔ c)) = ~(x * y) ⊔ c`
            -- (Lemma 17(2), lines 1076–1079!)
            change ((x ⊔ DRLAlgebra.center) ⇨ (DRLAlgebra.inv y ⊔ DRLAlgebra.center)) ⊓
                ((y ⊔ DRLAlgebra.center) ⇨ (DRLAlgebra.inv x ⊔ DRLAlgebra.center)) =
              DRLAlgebra.inv (x * y) ⊔ DRLAlgebra.center
            rw [DRLAlgebra.himp_eq_inv_mul_inv, DRLAlgebra.himp_eq_inv_mul_inv]
            exact DRLAlgebra.inv_mul_inv_sup_center_inf x y
          · -- himp: `((x ⊔ c) * (~y ⊔ c)) ⊔ c = ~(x ⇨ y) ⊔ c`
            change ((x ⊔ DRLAlgebra.center) * (DRLAlgebra.inv y ⊔ DRLAlgebra.center)) ⊔
                DRLAlgebra.center =
              DRLAlgebra.inv (x ⇨ y) ⊔ DRLAlgebra.center
            rw [DRLAlgebra.sup_center_mul_sup_center_sup_center, DRLAlgebra.himp_eq_inv_mul_inv,
              DRLAlgebra.inv_inv]
        | succ _ => exact Empty.elim ψ

/-- Fundamental semantic bridge between `KalmanAlgebra L` and `kalmanTwoTranslation`: for every
`StrongTenseICRDLAlgebra L`, variable valuation `v : α × Fin 2 → L` satisfying
`v (j, 0) * v (j, 1) = ⊥` for all `j : α`, and `tDRLLang`-term `t : tDRLLang.Term α`, realizing `t`
in `KalmanAlgebra L` at `j ↦ (v (j, 0), v (j, 1))` evaluates coordinatewise to
`((kalmanTwoTranslation.onTerm t).1.realize v, (kalmanTwoTranslation.onTerm t).2.realize v)`. -/
theorem realize_kalmanAlgebra_eq_onTerm {L : Type u} [StrongTenseICRDLAlgebra L] {α : Type*}
    (v : α × Fin 2 → L) (hv : ∀ j : α, v (j, 0) * v (j, 1) = ⊥) (t : tDRLLang.Term α) :
    let _ := instTDRLStructureOfAlgebra (KalmanAlgebra L)
    let _ := instTICRLStructureOfAlgebra L
    let vK : α → KalmanAlgebra L := fun j ↦ ⟨v (j, 0), v (j, 1), hv j⟩
    ((t.realize vK).fst = (kalmanTwoTranslation.onTerm t).1.realize v) ∧
    ((t.realize vK).snd = (kalmanTwoTranslation.onTerm t).2.realize v) := by
  let _ := instTDRLStructureOfAlgebra (KalmanAlgebra L)
  let _ := instTICRLStructureOfAlgebra L
  let vK : α → KalmanAlgebra L := fun j ↦ ⟨v (j, 0), v (j, 1), hv j⟩
  induction t with
  | var j => exact ⟨rfl, rfl⟩
  | @func n f ts ih =>
    have hsub : ∀ s : tICRLLang.Term (Fin n × Fin 2),
        (TwoTranslation.substPair s (fun i ↦ kalmanTwoTranslation.onTerm (ts i))).realize v =
          s.realize (fun p ↦ if p.2 = 0 then
            ((ts p.1).realize vK).fst
          else
            ((ts p.1).realize vK).snd) := by
      intro s
      rw [TwoTranslation.substPair, Term.realize_subst]
      congr 1
      funext p
      cases h0 : (p.2 == 0)
      · have hp1 : p.2 ≠ 0 := by intro h; rw [h] at h0; cases h0
        simp only [hp1, ↓reduceIte]
        exact (ih p.1).2.symm
      · have hp0 : p.2 = 0 := of_decide_eq_true h0
        simp only [hp0, ↓reduceIte]
        exact (ih p.1).1.symm
    simp only [Term.realize_func, TwoTranslation.onTerm_func, hsub]
    cases n with
    | zero =>
      cases f <;> exact ⟨rfl, rfl⟩
    | succ n =>
      cases n with
      | zero =>
        cases f <;> exact ⟨rfl, rfl⟩
      | succ n =>
        cases n with
        | zero =>
          cases f <;> exact ⟨rfl, rfl⟩
        | succ _ => exact Empty.elim f

end DiagramAndEvaluation

/-! ### Orthogonality Context `Θ` and Theorem 45 -/

/-- The orthogonality context `Θ := {(x₁ * x₂, 0)}` in `Eq(L_{tICRL}, Fin 2)`. -/
@[expose] def kalmanContext : Set (tICRLLang.Equation (Fin 2)) :=
  {(ticrlMul (.var 0) (.var 1), ticrlBot)}

lemma satisfies_instantiate_kalmanContext_iff {L : Type u} [StrongTenseICRDLAlgebra L]
    {α : Type*} (v : α → L) (t₁ t₂ : tICRLLang.Term α) :
    let _ := instTICRLStructureOfAlgebra L
    (∀ eq ∈ instantiateContext kalmanContext t₁ t₂, eq.1.realize v = eq.2.realize v) ↔
      t₁.realize v * t₂.realize v = ⊥ := by
  let _ := instTICRLStructureOfAlgebra L
  have heval1 : ((ticrlMul (.var 0) (.var 1)).subst ![t₁, t₂]).realize v =
      t₁.realize v * t₂.realize v := by
    rw [Term.realize_subst]
    rfl
  have heval2 : (ticrlBot.subst ![t₁, t₂]).realize v = (⊥ : L) := by
    rw [Term.realize_subst]
    rfl
  constructor
  · intro h
    have h0 := h ((ticrlMul (.var 0) (.var 1)).subst ![t₁, t₂], ticrlBot.subst ![t₁, t₂])
      ⟨(ticrlMul (.var 0) (.var 1), ticrlBot), Set.mem_singleton _, rfl⟩
    rwa [heval1, heval2] at h0
  · rintro h _ ⟨θ, hθ, rfl⟩
    rw [kalmanContext, Set.mem_singleton_iff] at hθ
    subst hθ
    dsimp only
    rwa [heval1, heval2]

lemma satisfies_indexed_kalmanContext_iff {L : Type u} [StrongTenseICRDLAlgebra L]
    {α : Type*} (v : α × Fin 2 → L) :
    let _ := instTICRLStructureOfAlgebra L
    (∀ eq ∈ indexedContext kalmanContext α, eq.1.realize v = eq.2.realize v) ↔
      ∀ j : α, v (j, 0) * v (j, 1) = ⊥ := by
  let _ := instTICRLStructureOfAlgebra L
  constructor
  · intro h j
    refine (satisfies_instantiate_kalmanContext_iff v (.var (j, 0)) (.var (j, 1))).mp ?_
    intro eq heq
    exact h eq (Set.mem_iUnion.mpr ⟨j, heq⟩)
  · intro hv eq heq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp heq
    exact (satisfies_instantiate_kalmanContext_iff v (.var (j, 0)) (.var (j, 1))).mpr (hv j) eq hj

/-- Bidirectional equational consequence between `tDRLClass` and `tICRLClass`: for every variable
type `α : Type*`, equation set `Φ ⊆ Eq(L_{tDRL}, α)`, and equation `(ε, δ)`,
`Φ ⊨_{tDRL} ε ≈ δ ↔ τ^*(Φ) ∪ ⋃_{j : α} Θ(x_j¹, x_j²) ⊨_{tICRL} τ_*(ε ≈ δ)`. -/
theorem kalman_equational_consequence_iff {α : Type*}
    (Φ : Set (tDRLLang.Equation α)) (ε δ : tDRLLang.Term α) :
    EqConsequence tDRLClass.{u} Φ ε δ ↔
      EqConsequenceSet tICRLClass.{u}
        (kalmanTwoTranslation.onEqSet Φ ∪ indexedContext kalmanContext α)
        (kalmanTwoTranslation.onEq (ε, δ)) := by
  constructor
  · -- Forward `(⇒)`: evaluate in `KalmanAlgebra L ∈ tDRLClass`!
    intro hDRL eq heq B ⟨algL, hstrL⟩ v hv
    let L := (B : Type u)
    let _ : StrongTenseICRDLAlgebra L := algL
    let strL : tICRLLang.Structure L := instTICRLStructureOfAlgebra L
    let _ : tICRLLang.Structure L := strL
    let _ : tDRLLang.Structure (KalmanAlgebra L) := instTDRLStructureOfAlgebra (KalmanAlgebra L)
    have hv' : ∀ e ∈ kalmanTwoTranslation.onEqSet Φ ∪ indexedContext kalmanContext α,
        @Term.realize tICRLLang L strL _ v e.1 = @Term.realize tICRLLang L strL _ v e.2 :=
      fun e he ↦ @Eq.ndrec (tICRLLang.Structure L) B.str
        (fun s ↦ @Term.realize tICRLLang L s _ v e.1 = @Term.realize tICRLLang L s _ v e.2)
        (hv e he) strL hstrL.symm
    have hv_ctx : ∀ j : α, v (j, 0) * v (j, 1) = ⊥ :=
      (satisfies_indexed_kalmanContext_iff v).mp fun e he ↦ hv' e (Or.inr he)
    let vK : α → KalmanAlgebra L := fun j ↦ ⟨v (j, 0), v (j, 1), hv_ctx j⟩
    have hv_phi : ∀ e ∈ Φ, e.1.realize vK = e.2.realize vK := by
      intro e he
      apply KalmanAlgebra.ext
      · rw [(realize_kalmanAlgebra_eq_onTerm v hv_ctx e.1).1,
          (realize_kalmanAlgebra_eq_onTerm v hv_ctx e.2).1]
        exact hv' _ (Or.inl ⟨e, he, Or.inl rfl⟩)
      · rw [(realize_kalmanAlgebra_eq_onTerm v hv_ctx e.1).2,
          (realize_kalmanAlgebra_eq_onTerm v hv_ctx e.2).2]
        exact hv' _ (Or.inl ⟨e, he, Or.inr rfl⟩)
    have hK_eq : ε.realize vK = δ.realize vK :=
      hDRL (@Bundled.of tDRLLang.Structure (KalmanAlgebra L) _)
        (mem_tDRLClass (KalmanAlgebra L)) vK hv_phi
    have hgoal_canon :
        @Term.realize tICRLLang L strL _ v eq.1 = @Term.realize tICRLLang L strL _ v eq.2 := by
      rcases heq with rfl | rfl
      · rw [← (realize_kalmanAlgebra_eq_onTerm v hv_ctx ε).1,
          ← (realize_kalmanAlgebra_eq_onTerm v hv_ctx δ).1, hK_eq]
      · rw [← (realize_kalmanAlgebra_eq_onTerm v hv_ctx ε).2,
          ← (realize_kalmanAlgebra_eq_onTerm v hv_ctx δ).2, hK_eq]
    exact @Eq.ndrec (tICRLLang.Structure L) strL
      (fun s ↦ @Term.realize tICRLLang L s _ v eq.1 = @Term.realize tICRLLang L s _ v eq.2)
      hgoal_canon B.str hstrL
  · -- Reverse `(⇐)`: use faithfulness of `C` (`betaHom_injective A : A ↪ K(C(A))`)!
    intro hICRL B ⟨algA, hstrA⟩ vA hvA
    let A := (B : Type u)
    let _ : TenseDRLAlgebra A := algA
    let _ : tDRLLang.Structure A := instTDRLStructureOfAlgebra A
    let _ : tDRLLang.Structure (KalmanAlgebra (ConeAlgebra A)) :=
      instTDRLStructureOfAlgebra (KalmanAlgebra (ConeAlgebra A))
    let _ : tICRLLang.Structure (ConeAlgebra A) := instTICRLStructureOfAlgebra (ConeAlgebra A)
    have hvA' : ∀ eq ∈ Φ,
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ vA eq.1 =
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ vA eq.2 :=
      fun eq heq ↦ @Eq.ndrec (tDRLLang.Structure A) B.str
        (fun s ↦ @Term.realize tDRLLang A s _ vA eq.1 = @Term.realize tDRLLang A s _ vA eq.2)
        (hvA eq heq) (@instTDRLStructureOfAlgebra A algA) hstrA.symm
    let βHom : A →[tDRLLang] KalmanAlgebra (ConeAlgebra A) :=
      tenseDRLHomEquiv A (KalmanAlgebra (ConeAlgebra A)) (betaHom A)
    have hgoal_canon :
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ vA ε =
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ vA δ := by
      apply betaHom_injective A
      change βHom (ε.realize vA) = βHom (δ.realize vA)
      rw [← HomClass.realize_term βHom, ← HomClass.realize_term βHom]
      let vC : α × Fin 2 → ConeAlgebra A := fun p ↦
        if p.2 = 0 then (betaHom A (vA p.1)).fst else (betaHom A (vA p.1)).snd
      have hvC_ortho : ∀ j : α, vC (j, 0) * vC (j, 1) = ⊥ :=
        fun j ↦ (betaHom A (vA j)).mul_eq_bot
      let vCK : α → KalmanAlgebra (ConeAlgebra A) := fun j ↦ ⟨vC (j, 0), vC (j, 1), hvC_ortho j⟩
      have hvK_eq : (βHom ∘ vA) = vCK := by
        funext j
        exact KalmanAlgebra.ext rfl rfl
      rw [hvK_eq]
      have hvC_all : ∀ e ∈ kalmanTwoTranslation.onEqSet Φ ∪ indexedContext kalmanContext α,
          e.1.realize vC = e.2.realize vC := by
        rintro e (⟨eq0, heq0, hmem⟩ | hctx)
        · have h_eq0 : eq0.1.realize vCK = eq0.2.realize vCK := by
            rw [← hvK_eq, HomClass.realize_term βHom, HomClass.realize_term βHom,
              hvA' eq0 heq0]
          rcases hmem with rfl | rfl
          · rw [← (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho eq0.1).1,
              ← (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho eq0.2).1, h_eq0]
          · rw [← (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho eq0.1).2,
              ← (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho eq0.2).2, h_eq0]
        · exact (satisfies_indexed_kalmanContext_iff vC).mpr hvC_ortho e hctx
      apply KalmanAlgebra.ext
      · rw [(realize_kalmanAlgebra_eq_onTerm vC hvC_ortho ε).1,
          (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho δ).1]
        exact hICRL _ (Or.inl rfl)
          (@Bundled.of tICRLLang.Structure (ConeAlgebra A) _) (mem_tICRLClass (ConeAlgebra A))
          vC hvC_all
      · rw [(realize_kalmanAlgebra_eq_onTerm vC hvC_ortho ε).2,
          (realize_kalmanAlgebra_eq_onTerm vC hvC_ortho δ).2]
        exact hICRL _ (Or.inr rfl)
          (@Bundled.of tICRLLang.Structure (ConeAlgebra A) _) (mem_tICRLClass (ConeAlgebra A))
          vC hvC_all
    exact @Eq.ndrec (tDRLLang.Structure A) (@instTDRLStructureOfAlgebra A algA)
      (fun s ↦ @Term.realize tDRLLang A s _ vA ε = @Term.realize tDRLLang A s _ vA δ)
      hgoal_canon B.str hstrA

/-- `(kalmanTwoTranslation, kalmanContext)` is a 2-contextual translation from `⊨_{tDRL}` into
`⊨_{tICRL}`. -/
theorem isTwoContextualTranslation_kalman :
    IsTwoContextualTranslation tDRLClass.{u} tICRLClass.{u}
      kalmanTwoTranslation kalmanContext where
  preserves_context {n} ψ eq heq := by
    intro B ⟨algL, hstrL⟩ v hv
    let L := (B : Type u)
    let _ : StrongTenseICRDLAlgebra L := algL
    let strL : tICRLLang.Structure L := instTICRLStructureOfAlgebra L
    let _ : tICRLLang.Structure L := strL
    have hv' : ∀ e ∈ indexedContext kalmanContext (Fin n),
        @Term.realize tICRLLang L strL _ v e.1 = @Term.realize tICRLLang L strL _ v e.2 :=
      fun e he ↦ @Eq.ndrec (tICRLLang.Structure L) B.str
        (fun s ↦ @Term.realize tICRLLang L s _ v e.1 = @Term.realize tICRLLang L s _ v e.2)
        (hv e he) strL hstrL.symm
    have hv_ortho : ∀ j : Fin n, v (j, 0) * v (j, 1) = ⊥ :=
      (satisfies_indexed_kalmanContext_iff v).mp hv'
    have hgoal_canon :
        @Term.realize tICRLLang L strL _ v eq.1 = @Term.realize tICRLLang L strL _ v eq.2 := by
      refine (satisfies_instantiate_kalmanContext_iff v
        (kalmanTwoTranslation.onFunc ψ).1 (kalmanTwoTranslation.onFunc ψ).2).mpr ?_ eq heq
      let t : tDRLLang.Term (Fin n) := Term.func ψ Term.var
      have hsub1 : (kalmanTwoTranslation.onFunc ψ).1 = (kalmanTwoTranslation.onTerm t).1 := by
        change _ = TwoTranslation.substPair (kalmanTwoTranslation.onFunc ψ).1
          (fun i ↦ (.var (i, 0), .var (i, 1)))
        have hid : (fun p : Fin n × Fin 2 ↦
            if p.2 = 0 then (Term.var (p.1, 0) : tICRLLang.Term (Fin n × Fin 2))
            else Term.var (p.1, 1)) = Term.var := by
          funext ⟨i, j⟩; fin_cases j <;> rfl
        rw [TwoTranslation.substPair, hid, TwoTranslation.subst_var_id]
      have hsub2 : (kalmanTwoTranslation.onFunc ψ).2 = (kalmanTwoTranslation.onTerm t).2 := by
        change _ = TwoTranslation.substPair (kalmanTwoTranslation.onFunc ψ).2
          (fun i ↦ (.var (i, 0), .var (i, 1)))
        have hid : (fun p : Fin n × Fin 2 ↦
            if p.2 = 0 then (Term.var (p.1, 0) : tICRLLang.Term (Fin n × Fin 2))
            else Term.var (p.1, 1)) = Term.var := by
          funext ⟨i, j⟩; fin_cases j <;> rfl
        rw [TwoTranslation.substPair, hid, TwoTranslation.subst_var_id]
      rw [hsub1, hsub2, ← (realize_kalmanAlgebra_eq_onTerm v hv_ortho t).1,
        ← (realize_kalmanAlgebra_eq_onTerm v hv_ortho t).2]
      let _ := instTDRLStructureOfAlgebra (KalmanAlgebra L)
      exact (t.realize (fun j ↦ (⟨v (j, 0), v (j, 1), hv_ortho j⟩ : KalmanAlgebra L))).mul_eq_bot
    exact @Eq.ndrec (tICRLLang.Structure L) strL
      (fun s ↦ @Term.realize tICRLLang L s _ v eq.1 = @Term.realize tICRLLang L s _ v eq.2)
      hgoal_canon B.str hstrL
  forward_consequence h := (kalman_equational_consequence_iff _ _ _).mp h

/-- `(kalmanTwoTranslation, kalmanContext)` is a *nontrivial* 2-contextual translation: `(0, 0)`
satisfies `0 * 0 = 0`, while on the 2-element Boolean algebra `ULift Bool`, `(1, 0)` and `(0, 1)`
both satisfy `Θ` yet differ in the first coordinate. -/
theorem isNontrivialTwoContextualTranslation_kalman :
    IsNontrivialTwoContextualTranslation tDRLClass.{u} tICRLClass.{u}
      kalmanTwoTranslation kalmanContext := by
  refine ⟨isTwoContextualTranslation_kalman, ⟨(ticrlBot, ticrlBot), ?_, 0, ?_⟩⟩
  · intro eq heq B ⟨algL, hstrL⟩ v _
    let L := (B : Type u)
    let _ : StrongTenseICRDLAlgebra L := algL
    let strL : tICRLLang.Structure L := instTICRLStructureOfAlgebra L
    let _ : tICRLLang.Structure L := strL
    have hgoal_canon :
        @Term.realize tICRLLang L strL _ v eq.1 = @Term.realize tICRLLang L strL _ v eq.2 := by
      refine (satisfies_instantiate_kalmanContext_iff v ticrlBot ticrlBot).mpr ?_ eq heq
      exact le_bot_iff.mp (ICRDLAlgebra.mul_le_left ⊥ ⊥)
    exact @Eq.ndrec (tICRLLang.Structure L) strL
      (fun s ↦ @Term.realize tICRLLang L s _ v eq.1 = @Term.realize tICRLLang L s _ v eq.2)
      hgoal_canon B.str hstrL
  · intro hFalse
    let B := ULift.{u} Bool
    let _ : BooleanAlgebra B := Equiv.ulift.booleanAlgebra
    let tAlgB : StrongTenseICRDLAlgebra B :=
      StrongTenseICRDLAlgebra.ofHeytingAlgebra B
        id id id id (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) rfl rfl
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    let _ : StrongTenseICRDLAlgebra B := tAlgB
    let _ : tICRLLang.Structure B := instTICRLStructureOfAlgebra B
    let v : Fin 2 × Fin 2 → B := fun p ↦
      if p.1 = 0 then (if p.2 = 0 then ⊤ else ⊥)
      else (if p.2 = 0 then ⊥ else ⊤)
    have hv : ∀ eq ∈ indexedContext kalmanContext (Fin 2), eq.1.realize v = eq.2.realize v := by
      refine (satisfies_indexed_kalmanContext_iff v).mpr fun j ↦ ?_
      fin_cases j
      · exact le_bot_iff.mp (ICRDLAlgebra.mul_le_right ⊤ ⊥)
      · exact le_bot_iff.mp (ICRDLAlgebra.mul_le_left ⊥ ⊤)
    have heq := hFalse (@Bundled.of tICRLLang.Structure B _) (mem_tICRLClass B) v hv
    have htop_ne_bot : (⊤ : B) ≠ (⊥ : B) := by
      intro h
      cases congrArg ULift.down h
    exact htop_ne_bot heq

/-- Sharpness of `(T4_inf)` for the Kalman contextual translation: the `(t4)` equation
`G(x ⊔ y) ⊔ (G x ⊔ F y) ≈ G x ⊔ F y` holds in every `TenseDRLAlgebra`, yet its `τ_*`-translation
under `kalmanContext` fails in `SixElemKalmanCounterexample` (a `TenseICRDLAlgebra` without
`(T4_inf)`). -/
theorem not_kalman_translation_without_T4_inf :
    let lhs : tDRLLang.Term (Fin 2) :=
      tdrlSup (tdrlG (tdrlSup (.var 0) (.var 1)))
        (tdrlSup (tdrlG (.var 0)) (tdrlF (.var 1)))
    let rhs : tDRLLang.Term (Fin 2) :=
      tdrlSup (tdrlG (.var 0)) (tdrlF (.var 1))
    EqConsequence tDRLClass.{u} ∅ lhs rhs ∧
      ∃ eq ∈ kalmanTwoTranslation.onEq (lhs, rhs),
        let _ := instTICRLStructureOfAlgebra SixElemKalmanCounterexample
        ∃ v : Fin 2 × Fin 2 → SixElemKalmanCounterexample,
          (∀ j : Fin 2, v (j, 0) * v (j, 1) = ⊥) ∧
          eq.1.realize v ≠ eq.2.realize v := by
  intro lhs rhs
  refine ⟨?_, ?_⟩
  · intro B ⟨algA, hstrA⟩ w _
    let A := (B : Type u)
    let _ : TenseDRLAlgebra A := algA
    let _ : tDRLLang.Structure A := instTDRLStructureOfAlgebra A
    have hgoal_canon :
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w lhs =
        @Term.realize tDRLLang A (@instTDRLStructureOfAlgebra A algA) _ w rhs :=
      sup_of_le_right (TenseDRLAlgebra.G_sup_le (w 0) (w 1))
    exact @Eq.ndrec (tDRLLang.Structure A) (@instTDRLStructureOfAlgebra A algA)
      (fun s ↦ @Term.realize tDRLLang A s _ w lhs = @Term.realize tDRLLang A s _ w rhs)
      hgoal_canon B.str hstrA
  · refine ⟨((kalmanTwoTranslation.onTerm lhs).2, (kalmanTwoTranslation.onTerm rhs).2),
      Or.inr rfl, ?_⟩
    let _ := instTICRLStructureOfAlgebra SixElemKalmanCounterexample
    let v : Fin 2 × Fin 2 → SixElemKalmanCounterexample := fun p ↦
      if p.1 = 0 then
        if p.2 = 0 then .zero else .b
      else
        if p.2 = 0 then .zero else .a
    refine ⟨v, fun j ↦ by fin_cases j <;> rfl, ?_⟩
    change SixElemKalmanCounterexample.inf
        (SixElemKalmanCounterexample.opF
          (SixElemKalmanCounterexample.inf .b .a))
        (SixElemKalmanCounterexample.inf
          (SixElemKalmanCounterexample.opF .b)
          (SixElemKalmanCounterexample.opG .a)) ≠
      SixElemKalmanCounterexample.inf
        (SixElemKalmanCounterexample.opF .b)
        (SixElemKalmanCounterexample.opG .a)
    decide

end Papers.arxiv_2312_10876

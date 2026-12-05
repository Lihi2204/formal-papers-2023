module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Gégény, Sándor Radeleczki, "On the
   lattice of fuzzy rough sets", arXiv:2309.04280 (v1), https://arxiv.org/abs/2309.04280.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyRoughSet
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Setoid.Partition

/-!
# Foundations and Induced Quasiorders for Fuzzy Rough Sets (`arXiv:2309.04280v1`, §§2–4)

This module formalizes the paper-specific foundational definitions and Section 3 results of
Gégény and Radeleczki (`arXiv:2309.04280v1`), together with the equivalence-class and factor-poset
constructions of Section 4:

1. **Finite-range preservation**: lower and upper fuzzy approximations of a
   finite-range fuzzy set with respect to a finite-range fuzzy relation have finite range.
2. **Operator conditions (D), (ID), and (C)**: duality, idempotence, and the $\min$/$\max$
   $S$-implicator setting with an involutive negator.
3. **Quasiorders $R(F)$ and $\varrho(G)$**: Definition 3.1,
   Proposition 3.2, Corollary 3.3, and Proposition 3.4.
4. **Induced equivalences $E(F)$ and $\varepsilon(G)$ and factor posets**:
   equivalence classes, natural partial orders $\le_{R(F)}$ and $\le_{\varrho(G)}$, and maximal
   equivalence classes.

## Main declarations

- `Papers.arxiv_2309_04280.finite_range_fuzzyLowerApprox`,
  `Papers.arxiv_2309_04280.finite_range_fuzzyUpperApprox`,
  `Papers.arxiv_2309_04280.finite_range_fuzzyApproxs`.
- `Papers.arxiv_2309_04280.IsConditionD`, `Papers.arxiv_2309_04280.IsConditionID`,
  `Papers.arxiv_2309_04280.IsLiteralConditionID`, `Papers.arxiv_2309_04280.IsConditionC`.
- `Papers.arxiv_2309_04280.upperQuasiorder`, `Papers.arxiv_2309_04280.lowerQuasiorder`
  (Definition 3.1).
- `Papers.arxiv_2309_04280.upperQuasiorder_le_rel`,
  `Papers.arxiv_2309_04280.neg_rel_le_of_lowerQuasiorder`,
  `Papers.arxiv_2309_04280.isRefl_upperQuasiorder`,
  `Papers.arxiv_2309_04280.isRefl_lowerQuasiorder`,
  `Papers.arxiv_2309_04280.isPreorder_upperQuasiorder`,
  `Papers.arxiv_2309_04280.isPreorder_lowerQuasiorder`,
  `Papers.arxiv_2309_04280.upperQuasiorder_eq_lowerQuasiorder_neg`,
  `Papers.arxiv_2309_04280.lowerQuasiorder_eq_upperQuasiorder_neg`,
  `Papers.arxiv_2309_04280.upperQuasiorder_iff_le_of_conditionC`,
  `Papers.arxiv_2309_04280.lowerQuasiorder_iff_ge_neg_of_conditionC`.
- `Papers.arxiv_2309_04280.not_upperQuasiorder_iff_lt_of_conditionC`,
  `Papers.arxiv_2309_04280.not_lowerQuasiorder_iff_lt_neg_of_conditionC`.
- `Papers.arxiv_2309_04280.fuzzyUpperApprox_eq_at_of_upperQuasiorder`,
  `Papers.arxiv_2309_04280.fuzzyLowerApprox_eq_at_of_lowerQuasiorder`.
- `Papers.arxiv_2309_04280.upperEquiv`, `Papers.arxiv_2309_04280.lowerEquiv`,
  `Papers.arxiv_2309_04280.upperClass`, `Papers.arxiv_2309_04280.lowerClass`,
  `Papers.arxiv_2309_04280.upperClasses`, `Papers.arxiv_2309_04280.lowerClasses`,
  `Papers.arxiv_2309_04280.upperFactorLE`, `Papers.arxiv_2309_04280.lowerFactorLE`,
  `Papers.arxiv_2309_04280.IsMaxUpperClass`, `Papers.arxiv_2309_04280.IsMaxLowerClass`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 295–314: Definition 2.1 (`FuzzyRoughSet.fuzzyLowerApprox`,
    `FuzzyRoughSet.fuzzyUpperApprox`).
  - Lines 330–346: Properties `(D)` and `(ID)` (`IsConditionD`, `IsConditionID`).
  - Lines 348–355: `finite_range_fuzzyLowerApprox`,
    `finite_range_fuzzyUpperApprox`, `finite_range_fuzzyApproxs`.
  - Lines 379–387: Definition 3.1 (`upperQuasiorder`, `lowerQuasiorder`).
  - Lines 389–409: Proposition 3.2(i)–(v).
  - Lines 493–498: Corollary 3.3.
  - Lines 500–511: Proposition 3.4(i)–(ii).
  - Lines 558–580: Equivalence classes and factor-set partial orders.

## Formalization Notes

- In Condition `(ID)` (`rough.tex:338–341, 544–548`), the second disjunct (an $S$-implicator built
  from an involutive negator $n$ and $n$-dual t-conorm $\oplus$) omits left-continuity of $\odot$,
  and line 341 states $\odot$-transitivity without reflexivity. `IsConditionID` includes
  `T.IsLeftContinuous` across both branches (matching the cited results of Radzikowska–Kerre 2002
  and Mi–Wu 2004), while `IsLiteralConditionID` records the un-repaired literal wording for the
  counterexamples in `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section FiniteRange

variable {U : Type*}

/-- First half of Lemma 2.2: if $\theta$ and $f$ have finite ranges, then
the fuzzy lower approximation $\underline{\theta}_J(f)$ has finite range. -/
theorem finite_range_fuzzyLowerApprox (J : I → I → I) {θ : U → U → I} {f : U → I}
    (hθ : (Set.range (Function.uncurry θ)).Finite) (hf : (Set.range f).Finite) :
    (Set.range (fuzzyLowerApprox J θ f)).Finite := by
  set Iset : Set I := (fun p : I × I ↦ J p.1 p.2) ''
    (Set.range (Function.uncurry θ) ×ˢ Set.range f)
  have hIfin : Iset.Finite := (hθ.prod hf).image _
  refine (hIfin.powerset.image sInf).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨Set.range fun y : U ↦ J (θ x y) (f y), ?_, (fuzzyLowerApprox_eq_sInf J θ f x).symm⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨(θ x y, f y), ⟨⟨(x, y), rfl⟩, ⟨y, rfl⟩⟩, rfl⟩

/-- Second half of Lemma 2.2: if $\theta$ and $f$ have finite ranges, then
the fuzzy upper approximation $\overline{\theta}_T(f)$ has finite range. -/
theorem finite_range_fuzzyUpperApprox (T : I → I → I) {θ : U → U → I} {f : U → I}
    (hθ : (Set.range (Function.uncurry θ)).Finite) (hf : (Set.range f).Finite) :
    (Set.range (fuzzyUpperApprox T θ f)).Finite := by
  set Cset : Set I := (fun p : I × I ↦ T p.1 p.2) ''
    (Set.range (Function.uncurry θ) ×ˢ Set.range f)
  have hCfin : Cset.Finite := (hθ.prod hf).image _
  refine (hCfin.powerset.image sSup).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨Set.range fun y : U ↦ T (θ x y) (f y), ?_, (fuzzyUpperApprox_eq_sSup T θ f x).symm⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨(θ x y, f y), ⟨⟨(x, y), rfl⟩, ⟨y, rfl⟩⟩, rfl⟩

/-- Lemma 2.2 (`\label{lem:frange}`, `rough.tex:348–355`): if $\theta$ and $f$ have finite ranges,
then both $\underline{\theta}_J(f)$ and $\overline{\theta}_T(f)$ have finite ranges. -/
theorem finite_range_fuzzyApproxs (T J : I → I → I) {θ : U → U → I} {f : U → I}
    (hθ : (Set.range (Function.uncurry θ)).Finite) (hf : (Set.range f).Finite) :
    (Set.range (fuzzyLowerApprox J θ f)).Finite ∧
      (Set.range (fuzzyUpperApprox T θ f)).Finite :=
  ⟨finite_range_fuzzyLowerApprox J hθ hf, finite_range_fuzzyUpperApprox T hθ hf⟩

end FiniteRange

section Conditions

/-- Condition `(D)` (`rough.tex:330–336`): either $(T, J)$ is an ITML-implicator pair, or $J$ is
the $S$-implicator $I_{S, N}(x, y) = S(N(x), y)$ associated with an involutive fuzzy negation $N$
and an $N$-dual t-conorm $S$ of $T$. -/
def IsConditionD (T : TNorm) (J : I → I → I) : Prop :=
  IsITMLImplication T J ∨
    ∃ (S : SNorm) (N : FuzzyNegation),
      Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N

@[simp, grind =]
lemma isConditionD_iff {T : TNorm} {J : I → I → I} :
    IsConditionD T J ↔
      IsITMLImplication T J ∨
        ∃ (S : SNorm) (N : FuzzyNegation),
          Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N := by rfl

/-- Condition `(ID)` (`rough.tex:338–346, 544–548`, with left-continuity of $T$ required in both
branches): $T$ is a jointly left-continuous t-norm and either $J = R_T$ is its residual
implicator, or $J = I_{S, N}$ is the $S$-implicator of an involutive negator $N$ and $N$-dual
t-conorm $S$. -/
def IsConditionID (T : TNorm) (J : I → I → I) : Prop :=
  T.IsLeftContinuous ∧
    (J = T.resid ∨
      ∃ (S : SNorm) (N : FuzzyNegation),
        Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N)

@[simp, grind =]
lemma isConditionID_iff {T : TNorm} {J : I → I → I} :
    IsConditionID T J ↔
      T.IsLeftContinuous ∧
        (J = T.resid ∨
          ∃ (S : SNorm) (N : FuzzyNegation),
            Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N) := by rfl

/-- Literal un-repaired Condition `(ID)` (`rough.tex:338–341`), omitting `T.IsLeftContinuous` in
the $S$-implicator disjunct; recorded for the counterexamples in `ErrataCounterexamples.lean`. -/
def IsLiteralConditionID (T : TNorm) (J : I → I → I) : Prop :=
  (T.IsLeftContinuous ∧ J = T.resid) ∨
    ∃ (S : SNorm) (N : FuzzyNegation),
      Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N

@[simp, grind =]
lemma isLiteralConditionID_iff {T : TNorm} {J : I → I → I} :
    IsLiteralConditionID T J ↔
      (T.IsLeftContinuous ∧ J = T.resid) ∨
        ∃ (S : SNorm) (N : FuzzyNegation),
          Function.Involutive N ∧ IsNegationDual N T S ∧ J = anImplication S N := by rfl

/-- Condition `(C)` (`rough.tex:1198–1200`): $x \odot y = \min(x, y)$, $N$ is an involutive
negator, and $x \vartriangleright y = \max(N(x), y)$. -/
def IsConditionC (T : TNorm) (J : I → I → I) (N : FuzzyNegation) : Prop :=
  T = TNorm.godel ∧ Function.Involutive N ∧ J = anImplication SNorm.godel N

@[simp, grind =]
lemma isConditionC_iff {T : TNorm} {J : I → I → I} {N : FuzzyNegation} :
    IsConditionC T J N ↔
      T = TNorm.godel ∧ Function.Involutive N ∧ J = anImplication SNorm.godel N := by rfl

private lemma naturalNegation_anImplication_snorm (S : SNorm) (N : I → I) :
    naturalNegation (anImplication S N) = N := by
  funext x
  rw [naturalNegation_apply, anImplication_apply, S.zero_right]

/-- Under Condition `(D)`, $J$ is a fuzzy implication. -/
theorem IsConditionD.isFuzzyImplication {T : TNorm} {J : I → I → I} (hD : IsConditionD T J) :
    IsFuzzyImplication J := by
  rcases hD with hitml | ⟨S, N, _, _, rfl⟩
  · rcases isITMLImplication_iff.mp hitml with ⟨_, rfl, _⟩
    exact T.isFuzzyImplication_resid
  · exact S.isFuzzyImplication_anImplication N.isFuzzyNegation

/-- Under Condition `(D)`, $J$ is a border implicator (`HasLeftNeutrality J`). -/
theorem IsConditionD.hasLeftNeutrality {T : TNorm} {J : I → I → I} (hD : IsConditionD T J) :
    HasLeftNeutrality J := by
  rcases hD with hitml | ⟨S, N, _, _, rfl⟩
  · rcases isITMLImplication_iff.mp hitml with ⟨hT, rfl, _⟩
    exact hasLeftNeutrality_iff.mpr (TNorm.isLeftContinuous_iff_isResiduated.mp hT).one_resid
  · exact S.hasLeftNeutrality_anImplication N.isFuzzyNegation

/-- Under Condition `(D)`, the induced natural negation $n(x) = J(x, 0)$ is involutive. -/
theorem IsConditionD.involutive_naturalNegation {T : TNorm} {J : I → I → I}
    (hD : IsConditionD T J) : Function.Involutive (naturalNegation J) := by
  rcases hD with hitml | ⟨S, N, hinv, _, rfl⟩
  · exact (isITMLImplication_iff.mp hitml).2.2
  · rw [naturalNegation_anImplication_snorm]; exact hinv

/-- Under Condition `(D)`, $n(x \odot y) = x \vartriangleright n(y)$ for $n(z) = J(z, 0)$. -/
theorem IsConditionD.naturalNegation_mul {T : TNorm} {J : I → I → I} (hD : IsConditionD T J)
    (x y : I) : naturalNegation J (T x y) = J x (naturalNegation J y) := by
  rcases hD with hitml | ⟨S, N, hinv, hdual, rfl⟩
  · rcases isITMLImplication_iff.mp hitml with ⟨hT, rfl, _⟩
    have hres := TNorm.isLeftContinuous_iff_isResiduated.mp hT
    simp only [naturalNegation_apply, hres.resid_resid_eq_mul_resid]
  · rw [naturalNegation_anImplication_snorm, hdual.map_left hinv, anImplication_apply]

/-- Approximation duality under Condition `(D)` (`rough.tex:335–336`):
$n(\overline{\theta}(f)) = \underline{\theta}(n(f))$ for $n(x) = J(x, 0)$. -/
theorem IsConditionD.neg_fuzzyUpperApprox {U : Type*} {T : TNorm} {J : I → I → I}
    (hD : IsConditionD T J) (θ : U → U → I) (f : U → I) :
    (fun x ↦ naturalNegation J (fuzzyUpperApprox T θ f x)) =
      fuzzyLowerApprox J θ (fun y ↦ naturalNegation J (f y)) := by
  rcases hD with hitml | ⟨S, N, hinv, hdual, rfl⟩
  · exact neg_fuzzyUpperApprox_itml hitml θ f
  · rw [naturalNegation_anImplication_snorm]
    exact neg_fuzzyUpperApprox_anImplication N.isFuzzyNegation hinv hdual θ f

/-- Dual approximation identity under Condition `(D)` (`rough.tex:335–336`):
$n(\underline{\theta}(f)) = \overline{\theta}(n(f))$ for $n(x) = J(x, 0)$. -/
theorem IsConditionD.neg_fuzzyLowerApprox {U : Type*} {T : TNorm} {J : I → I → I}
    (hD : IsConditionD T J) (θ : U → U → I) (f : U → I) :
    (fun x ↦ naturalNegation J (fuzzyLowerApprox J θ f x)) =
      fuzzyUpperApprox T θ (fun y ↦ naturalNegation J (f y)) := by
  rcases hD with hitml | ⟨S, N, hinv, hdual, rfl⟩
  · exact neg_fuzzyLowerApprox_itml hitml θ f
  · rw [naturalNegation_anImplication_snorm]
    exact neg_fuzzyLowerApprox_anImplication N.isFuzzyNegation hinv hdual θ f

/-- Under Condition `(ID)`, $T$ is jointly left-continuous. -/
lemma IsConditionID.isLeftContinuous {T : TNorm} {J : I → I → I} (hID : IsConditionID T J) :
    T.IsLeftContinuous := hID.1

/-- Under Condition `(ID)`, $J$ is a fuzzy implication. -/
theorem IsConditionID.isFuzzyImplication {T : TNorm} {J : I → I → I} (hID : IsConditionID T J) :
    IsFuzzyImplication J := by
  rcases hID with ⟨_, rfl | ⟨S, N, _, _, rfl⟩⟩
  · exact T.isFuzzyImplication_resid
  · exact S.isFuzzyImplication_anImplication N.isFuzzyNegation

/-- Under Condition `(ID)`, $J$ is a border implicator (`HasLeftNeutrality J`). -/
theorem IsConditionID.hasLeftNeutrality {T : TNorm} {J : I → I → I} (hID : IsConditionID T J) :
    HasLeftNeutrality J := by
  rcases hID with ⟨hT, rfl | ⟨S, N, _, _, rfl⟩⟩
  · exact hasLeftNeutrality_iff.mpr (TNorm.isLeftContinuous_iff_isResiduated.mp hT).one_resid
  · exact S.hasLeftNeutrality_anImplication N.isFuzzyNegation

/-- Under Condition `(ID)`, if $n(x) = J(x, 0)$ is involutive then Condition `(D)` holds. -/
theorem IsConditionID.isConditionD_of_involutive {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (hinv : Function.Involutive (naturalNegation J)) :
    IsConditionD T J := by
  rcases hID with ⟨hT, rfl | hS⟩
  · exact Or.inl (isITMLImplication_iff.mpr ⟨hT, rfl, hinv⟩)
  · exact Or.inr hS

/-- Importation law $x \vartriangleright (y \vartriangleright z) = (x \odot y) \vartriangleright z$
under Condition `(ID)` (`rough.tex:439–447`). -/
theorem IsConditionID.imp_imp_eq_mul_imp {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    (x y z : I) : J x (J y z) = J (T x y) z := by
  rcases hID with ⟨hT, rfl | ⟨S, N, hinv, hdual, rfl⟩⟩
  · exact (TNorm.isLeftContinuous_iff_isResiduated.mp hT).resid_resid_eq_mul_resid x y z
  · simp only [anImplication_apply, ← S.assoc, hdual.map_left hinv]

/-- Upper approximation idempotence under Condition `(ID)` and a $T$-quasiorder $\theta$
(`rough.tex:342–346`). -/
theorem IsConditionID.fuzzyUpperApprox_idem {U : Type*} {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTQuasiorder T θ) (f : U → I) :
    fuzzyUpperApprox T θ (fuzzyUpperApprox T θ f) = fuzzyUpperApprox T θ f :=
  FuzzyRoughSet.fuzzyUpperApprox_idem hID.1 hθ f

/-- Lower approximation idempotence under Condition `(ID)` and a $T$-quasiorder $\theta$
(`rough.tex:342–346`). -/
theorem IsConditionID.fuzzyLowerApprox_idem {U : Type*} {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTQuasiorder T θ) (g : U → I) :
    fuzzyLowerApprox J θ (fuzzyLowerApprox J θ g) = fuzzyLowerApprox J θ g := by
  rcases hID with ⟨hT, rfl | ⟨S, N, hinv, hdual, rfl⟩⟩
  · exact fuzzyLowerApprox_resid_idem hT hθ g
  · exact fuzzyLowerApprox_anImplication_idem hT N.isFuzzyNegation hinv hdual hθ g

/-- Indexed supremum preservation for `fuzzyUpperApprox` under Condition `(ID)`. -/
theorem IsConditionID.fuzzyUpperApprox_iSup {U : Type*} {ι : Sort*} {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (θ : U → U → I) (f : ι → U → I) :
    fuzzyUpperApprox T θ (⨆ i, f i) = ⨆ i, fuzzyUpperApprox T θ (f i) :=
  FuzzyRoughSet.fuzzyUpperApprox_iSup hID.1 θ f

/-- Indexed infimum preservation for `fuzzyLowerApprox` under Condition `(ID)`. -/
theorem IsConditionID.fuzzyLowerApprox_iInf {U : Type*} {ι : Sort*} {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (θ : U → U → I) (f : ι → U → I) :
    fuzzyLowerApprox J θ (⨅ i, f i) = ⨅ i, fuzzyLowerApprox J θ (f i) := by
  rcases hID with ⟨hT, rfl | ⟨S, N, hinv, hdual, rfl⟩⟩
  · exact fuzzyLowerApprox_resid_iInf hT θ f
  · exact fuzzyLowerApprox_anImplication_iInf hT N.isFuzzyNegation hinv hdual θ f

/-- Condition `(C)` implies `naturalNegation J = ⇑N`. -/
theorem IsConditionC.naturalNegation_eq {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) : naturalNegation J = ⇑N := by
  rcases hC with ⟨_, _, rfl⟩
  exact naturalNegation_anImplication_snorm SNorm.godel N

/-- Condition `(C)` implies Condition `(D)` (`rough.tex:1205`). -/
theorem IsConditionC.isConditionD {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) : IsConditionD T J := by
  rcases hC with ⟨rfl, hinv, rfl⟩
  exact Or.inr ⟨SNorm.godel, N, hinv, isNegationDual_godel N.antitone, rfl⟩

/-- Condition `(C)` implies Condition `(ID)` (`rough.tex:1205`). -/
theorem IsConditionC.isConditionID {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) : IsConditionID T J := by
  rcases hC with ⟨rfl, hinv, rfl⟩
  exact ⟨TNorm.isLeftContinuous_godel,
    Or.inr ⟨SNorm.godel, N, hinv, isNegationDual_godel N.antitone, rfl⟩⟩

end Conditions

section Quasiorders

variable {U : Type*}

/-- Definition 3.1(i) (`rough.tex:379–384`):
$(a, b) \in R(F) \iff F(a) = \theta(a, b) \odot F(b)$. -/
def upperQuasiorder (T : I → I → I) (θ : U → U → I) (F : U → I) (a b : U) : Prop :=
  F a = T (θ a b) (F b)

lemma upperQuasiorder_def (T : I → I → I) (θ : U → U → I) (F : U → I) :
    upperQuasiorder T θ F = fun a b ↦ F a = T (θ a b) (F b) := by rfl

@[simp, grind =]
lemma upperQuasiorder_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {a b : U} :
    upperQuasiorder T θ F a b ↔ F a = T (θ a b) (F b) := by rfl

/-- Definition 3.1(ii) (`rough.tex:379–386`):
$(a, b) \in \varrho(G) \iff G(a) = \theta(a, b) \vartriangleright G(b)$. -/
def lowerQuasiorder (J : I → I → I) (θ : U → U → I) (G : U → I) (a b : U) : Prop :=
  G a = J (θ a b) (G b)

lemma lowerQuasiorder_def (J : I → I → I) (θ : U → U → I) (G : U → I) :
    lowerQuasiorder J θ G = fun a b ↦ G a = J (θ a b) (G b) := by rfl

@[simp, grind =]
lemma lowerQuasiorder_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {a b : U} :
    lowerQuasiorder J θ G a b ↔ G a = J (θ a b) (G b) := by rfl

/-- Proposition 3.2(i), first claim (`\label{prop:prop1}`, `rough.tex:391–392`):
$(a, b) \in R(F) \implies F(a) \le \theta(a, b)$. -/
theorem upperQuasiorder_le_rel (T : TNorm) {θ : U → U → I} {F : U → I} {a b : U}
    (h : upperQuasiorder T θ F a b) : F a ≤ θ a b := by
  rw [upperQuasiorder_iff] at h
  exact h.trans_le (T.le_left _ _)

/-- Proposition 3.2(i), second claim (`\label{prop:prop1}`, `rough.tex:391–392`):
$(a, b) \in \varrho(G) \implies n(\theta(a, b)) \le G(a)$ for $n(x) = J(x, 0)$. -/
theorem neg_rel_le_of_lowerQuasiorder {J : I → I → I} (hJ : IsFuzzyImplication J)
    {θ : U → U → I} {G : U → I} {a b : U} (h : lowerQuasiorder J θ G a b) :
    naturalNegation J (θ a b) ≤ G a := by
  rw [lowerQuasiorder_iff] at h
  rw [h, naturalNegation_apply]
  exact hJ.mono_right (θ a b) (unitInterval.nonneg (G b))

/-- Proposition 3.2(ii), first claim (`\label{prop:prop1}`, `rough.tex:394–395`):
if $\theta$ is reflexive, then $R(F)$ is reflexive. -/
theorem isRefl_upperQuasiorder (T : TNorm) {θ : U → U → I} (hθ : IsFuzzyReflexive θ)
    (F : U → I) : Std.Refl (upperQuasiorder T θ F) :=
  ⟨fun a ↦ by rw [upperQuasiorder_iff, isFuzzyReflexive_iff.mp hθ a, T.one_left]⟩

/-- Proposition 3.2(ii), second claim (`\label{prop:prop1}`, `rough.tex:394–395`):
if $\theta$ is reflexive and $J$ is a border implicator, then $\varrho(G)$ is reflexive. -/
theorem isRefl_lowerQuasiorder {J : I → I → I} (hb : HasLeftNeutrality J) {θ : U → U → I}
    (hθ : IsFuzzyReflexive θ) (G : U → I) : Std.Refl (lowerQuasiorder J θ G) :=
  ⟨fun a ↦ by rw [lowerQuasiorder_iff, isFuzzyReflexive_iff.mp hθ a,
    hasLeftNeutrality_iff.mp hb (G a)]⟩

/-- Pointwise inequality $\theta(a, y) \odot F(y) \le F(a)$ whenever $\overline{\theta}_T(F) = F$
(`\label{prop:prop1}`(iii), `rough.tex:399`). -/
theorem mul_le_of_fuzzyUpperApprox_eq {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hF : fuzzyUpperApprox T θ F = F) (a y : U) : T (θ a y) (F y) ≤ F a := by
  conv_rhs => rw [← hF]
  exact apply_le_fuzzyUpperApprox T θ F a y

/-- Pointwise inequality $G(a) \le \theta(a, y) \vartriangleright G(y)$ whenever
$\underline{\theta}_J(G) = G$ (`\label{prop:prop1}`(iii), `rough.tex:399–400`). -/
theorem le_imp_of_fuzzyLowerApprox_eq {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hG : fuzzyLowerApprox J θ G = G) (a y : U) : G a ≤ J (θ a y) (G y) := by
  conv_lhs => rw [← hG]
  exact fuzzyLowerApprox_le_apply J θ G a y

/-- Proposition 3.2(iii) (`\label{prop:prop1}`, `rough.tex:397–400`), upper inequality on
$F = \overline{\theta}_T(f)$. -/
theorem mul_le_of_eq_fuzzyUpperApprox {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTQuasiorder T θ) {f F : U → I} (hF : F = fuzzyUpperApprox T θ f)
    (a y : U) : T (θ a y) (F y) ≤ F a :=
  mul_le_of_fuzzyUpperApprox_eq (hF ▸ hID.fuzzyUpperApprox_idem hθ f) a y

/-- Proposition 3.2(iii) (`\label{prop:prop1}`, `rough.tex:397–400`), lower inequality on
$G = \underline{\theta}_J(g)$. -/
theorem le_imp_of_eq_fuzzyLowerApprox {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTQuasiorder T θ) {g G : U → I} (hG : G = fuzzyLowerApprox J θ g)
    (a y : U) : G a ≤ J (θ a y) (G y) :=
  le_imp_of_fuzzyLowerApprox_eq (hG ▸ hID.fuzzyLowerApprox_idem hθ g) a y

/-- Quasiorder (preorder) property of $R(F)$ for any fixed point $\overline{\theta}_T(F) = F$
over a $T$-quasiorder $\theta$ (`\label{prop:prop1}`(iii)). -/
theorem isPreorder_upperQuasiorder_of_fix (T : TNorm) {θ : U → U → I} (hθ : IsTQuasiorder T θ)
    {F : U → I} (hF : fuzzyUpperApprox T θ F = F) : IsPreorder U (upperQuasiorder T θ F) where
  refl := (isRefl_upperQuasiorder T (isTQuasiorder_iff.mp hθ).1 F).refl
  trans a b c hab hbc := by
    have htrans := isTTransitive_iff.mp (isTQuasiorder_iff.mp hθ).2
    rw [upperQuasiorder_iff] at hab hbc ⊢
    refine le_antisymm ?_ (mul_le_of_fuzzyUpperApprox_eq hF a c)
    calc
      F a = T (θ a b) (T (θ b c) (F c)) := by rw [hab, hbc]
      _ = T (T (θ a b) (θ b c)) (F c) := (T.assoc _ _ _).symm
      _ ≤ T (θ a c) (F c) := T.mono (htrans a b c) le_rfl

/-- Proposition 3.2(iii), first quasiorder claim (`\label{prop:prop1}`, `rough.tex:397–398`):
for $F = \overline{\theta}_T(f)$, $R(F)$ is a crisp quasiorder. -/
theorem isPreorder_upperQuasiorder {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTQuasiorder T θ) {f F : U → I} (hF : F = fuzzyUpperApprox T θ f) :
    IsPreorder U (upperQuasiorder T θ F) :=
  isPreorder_upperQuasiorder_of_fix T hθ (hF ▸ hID.fuzzyUpperApprox_idem hθ f)

/-- Quasiorder (preorder) property of $\varrho(G)$ for any fixed point $\underline{\theta}_J(G) = G$
over a $T$-quasiorder $\theta$ under Condition `(ID)` (`\label{prop:prop1}`(iii)). -/
theorem isPreorder_lowerQuasiorder_of_fix {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTQuasiorder T θ) {G : U → I} (hG : fuzzyLowerApprox J θ G = G) :
    IsPreorder U (lowerQuasiorder J θ G) where
  refl := (isRefl_lowerQuasiorder hID.hasLeftNeutrality (isTQuasiorder_iff.mp hθ).1 G).refl
  trans a b c hab hbc := by
    have htrans := isTTransitive_iff.mp (isTQuasiorder_iff.mp hθ).2
    rw [lowerQuasiorder_iff] at hab hbc ⊢
    refine le_antisymm (le_imp_of_fuzzyLowerApprox_eq hG a c) ?_
    calc
      J (θ a c) (G c) ≤ J (T (θ a b) (θ b c)) (G c) :=
        hID.isFuzzyImplication.anti_left (G c) (htrans a b c)
      _ = J (θ a b) (J (θ b c) (G c)) := (hID.imp_imp_eq_mul_imp _ _ _).symm
      _ = G a := by rw [← hbc, ← hab]

/-- Proposition 3.2(iii), second quasiorder claim (`\label{prop:prop1}`, `rough.tex:397–398`):
for $G = \underline{\theta}_J(g)$, $\varrho(G)$ is a crisp quasiorder. -/
theorem isPreorder_lowerQuasiorder {T : TNorm} {J : I → I → I} (hID : IsConditionID T J)
    {θ : U → U → I} (hθ : IsTQuasiorder T θ) {g G : U → I} (hG : G = fuzzyLowerApprox J θ g) :
    IsPreorder U (lowerQuasiorder J θ G) :=
  isPreorder_lowerQuasiorder_of_fix hID hθ (hG ▸ hID.fuzzyLowerApprox_idem hθ g)

/-- Proposition 3.2(iv), first identity (`\label{prop:prop1}`, `rough.tex:402–403`):
if $n(x) = J(x, 0)$ is involutive under Condition `(ID)`, then $R(F) = \varrho(n(F))$. -/
theorem upperQuasiorder_eq_lowerQuasiorder_neg {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (hinv : Function.Involutive (naturalNegation J))
    (θ : U → U → I) (F : U → I) :
    upperQuasiorder T θ F = lowerQuasiorder J θ (fun x ↦ naturalNegation J (F x)) := by
  have hD := hID.isConditionD_of_involutive hinv
  funext a b
  simp only [upperQuasiorder_iff, lowerQuasiorder_iff]
  exact propext ⟨fun h ↦ by rw [h, hD.naturalNegation_mul],
    fun h ↦ hinv.injective (by rw [h, ← hD.naturalNegation_mul])⟩

/-- Proposition 3.2(iv), second identity (`\label{prop:prop1}`, `rough.tex:402–403`):
if $n(x) = J(x, 0)$ is involutive under Condition `(ID)`, then $\varrho(G) = R(n(G))$. -/
theorem lowerQuasiorder_eq_upperQuasiorder_neg {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) (hinv : Function.Involutive (naturalNegation J))
    (θ : U → U → I) (G : U → I) :
    lowerQuasiorder J θ G = upperQuasiorder T θ (fun x ↦ naturalNegation J (G x)) := by
  rw [upperQuasiorder_eq_lowerQuasiorder_neg hID hinv]
  have hnn : (fun x ↦ naturalNegation J (naturalNegation J (G x))) = G :=
    funext fun x ↦ hinv (G x)
  rw [hnn]

/-- Proposition 3.2(v), upper characterization (`\label{prop:prop1}`, `rough.tex:405–408`):
under Condition `(C)` and a similarity relation $\theta$, for $\overline{\theta}_T(F) = F$,
$(a, b) \in R(F) \iff F(a) \le \theta(a, b)$. -/
theorem upperQuasiorder_iff_le_of_conditionC {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {F : U → I}
    (hF : fuzzyUpperApprox T θ F = F) {a b : U} :
    upperQuasiorder T θ F a b ↔ F a ≤ θ a b := by
  refine ⟨upperQuasiorder_le_rel T, fun hle ↦ ?_⟩
  rcases hC with ⟨rfl, _, _⟩
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp (isSimilarity_iff.mp hθ)).2.1
  rw [upperQuasiorder_iff]
  have hba : F a ≤ F b := by
    have h1 := mul_le_of_fuzzyUpperApprox_eq hF b a
    rw [TNorm.godel_apply, hsymm b a, min_eq_right hle] at h1
    exact h1
  have hab : min (θ a b) (F b) ≤ F a := by
    have h2 := mul_le_of_fuzzyUpperApprox_eq hF a b
    rwa [TNorm.godel_apply] at h2
  rw [TNorm.godel_apply]
  exact le_antisymm (le_min hle hba) hab

/-- Proposition 3.2(v), lower characterization (`\label{prop:prop1}`, `rough.tex:405–408`):
under Condition `(C)` and a similarity relation $\theta$, for $\underline{\theta}_J(G) = G$,
$(a, b) \in \varrho(G) \iff N(\theta(a, b)) \le G(a)$. -/
theorem lowerQuasiorder_iff_ge_neg_of_conditionC {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {G : U → I}
    (hG : fuzzyLowerApprox J θ G = G) {a b : U} :
    lowerQuasiorder J θ G a b ↔ N (θ a b) ≤ G a := by
  have hD := hC.isConditionD
  have hID := hC.isConditionID
  have hn : naturalNegation J = ⇑N := hC.naturalNegation_eq
  rw [lowerQuasiorder_eq_upperQuasiorder_neg hID hD.involutive_naturalNegation, hn]
  have hFix : fuzzyUpperApprox T θ (fun x ↦ N (G x)) = fun x ↦ N (G x) := by
    have key := hD.neg_fuzzyLowerApprox θ G
    rw [hn, hG] at key
    exact key.symm
  rw [upperQuasiorder_iff_le_of_conditionC hC hθ hFix]
  exact ⟨fun h ↦ by simpa only [hC.2.1 (G a), hC.2.1 (θ a b)] using N.antitone h,
    fun h ↦ by simpa only [hC.2.1 (θ a b)] using N.antitone h⟩

/-- Corollary 3.3, upper negation (`\label{cor:cor1}`, `rough.tex:493–498`):
under Condition `(C)` and a similarity relation $\theta$, for $\overline{\theta}_T(F) = F$,
$(a, b) \notin R(F) \iff \theta(a, b) < F(a)$. -/
theorem not_upperQuasiorder_iff_lt_of_conditionC {T : TNorm} {J : I → I → I} {N : FuzzyNegation}
    (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ) {F : U → I}
    (hF : fuzzyUpperApprox T θ F = F) {a b : U} :
    ¬ upperQuasiorder T θ F a b ↔ θ a b < F a := by
  rw [upperQuasiorder_iff_le_of_conditionC hC hθ hF, not_le]

/-- Corollary 3.3, lower negation (`\label{cor:cor1}`, `rough.tex:493–498`):
under Condition `(C)` and a similarity relation $\theta$, for $\underline{\theta}_J(G) = G$,
$(a, b) \notin \varrho(G) \iff G(a) < N(\theta(a, b))$. -/
theorem not_lowerQuasiorder_iff_lt_neg_of_conditionC {T : TNorm} {J : I → I → I}
    {N : FuzzyNegation} (hC : IsConditionC T J N) {θ : U → U → I} (hθ : IsSimilarity θ)
    {G : U → I} (hG : fuzzyLowerApprox J θ G = G) {a b : U} :
    ¬ lowerQuasiorder J θ G a b ↔ G a < N (θ a b) := by
  rw [lowerQuasiorder_iff_ge_neg_of_conditionC hC hθ hG, not_le]

/-- Proposition 3.4(i) (`\label{prop:prop2}`, `rough.tex:500–508`): if $(a, b) \in R(F)$ where
$\overline{\theta}_T(F) = F$, then any $h \le F$ with $h(b) = F(b)$ satisfies
$\overline{\theta}_T(h)(a) = F(a)$. -/
theorem fuzzyUpperApprox_eq_at_of_upperQuasiorder (T : TNorm) {θ : U → U → I} {F h : U → I}
    (hF : fuzzyUpperApprox T θ F = F) {a b : U} (hab : upperQuasiorder T θ F a b)
    (hle : h ≤ F) (hb : h b = F b) : fuzzyUpperApprox T θ h a = F a := by
  refine le_antisymm ?_ ?_
  · have hm := fuzzyUpperApprox_mono T.mono_right θ hle a
    rwa [hF] at hm
  · calc
      F a = T (θ a b) (F b) := upperQuasiorder_iff.mp hab
      _ = T (θ a b) (h b) := by rw [hb]
      _ ≤ fuzzyUpperApprox T θ h a := apply_le_fuzzyUpperApprox T θ h a b

/-- Proposition 3.4(ii) (`\label{prop:prop2}`, `rough.tex:500–511`): if $(a, b) \in \varrho(G)$
where $\underline{\theta}_J(G) = G$, then any $h \ge G$ with $h(b) = G(b)$ satisfies
$\underline{\theta}_J(h)(a) = G(a)$. -/
theorem fuzzyLowerApprox_eq_at_of_lowerQuasiorder {J : I → I → I} (hJ : IsFuzzyImplication J)
    {θ : U → U → I} {G h : U → I} (hG : fuzzyLowerApprox J θ G = G) {a b : U}
    (hab : lowerQuasiorder J θ G a b) (hge : G ≤ h) (hb : h b = G b) :
    fuzzyLowerApprox J θ h a = G a := by
  refine le_antisymm ?_ ?_
  · calc
      fuzzyLowerApprox J θ h a ≤ J (θ a b) (h b) := fuzzyLowerApprox_le_apply J θ h a b
      _ = J (θ a b) (G b) := by rw [hb]
      _ = G a := (lowerQuasiorder_iff.mp hab).symm
  · have hm := fuzzyLowerApprox_mono hJ.monotone_right θ hge a
    rwa [hG] at hm

end Quasiorders

section EquivalenceClassesDefs

variable {U : Type*}

/-- Equivalence relation $E(F) := R(F) \cap R(F)^{-1}$ (`rough.tex:561`). -/
def upperEquiv (T : I → I → I) (θ : U → U → I) (F : U → I) (a b : U) : Prop :=
  AntisymmRel (upperQuasiorder T θ F) a b

@[simp, grind =]
lemma upperEquiv_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {a b : U} :
    upperEquiv T θ F a b ↔ upperQuasiorder T θ F a b ∧ upperQuasiorder T θ F b a := by rfl

/-- Equivalence relation $\varepsilon(G) := \varrho(G) \cap \varrho(G)^{-1}$ (`rough.tex:561`). -/
def lowerEquiv (J : I → I → I) (θ : U → U → I) (G : U → I) (a b : U) : Prop :=
  AntisymmRel (lowerQuasiorder J θ G) a b

@[simp, grind =]
lemma lowerEquiv_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {a b : U} :
    lowerEquiv J θ G a b ↔ lowerQuasiorder J θ G a b ∧ lowerQuasiorder J θ G b a := by rfl

/-- The $E(F)$-equivalence class $[a]_{E(F)} = \{x \in U \mid (a, x) \in E(F)\}$
(`rough.tex:579–580`). -/
def upperClass (T : I → I → I) (θ : U → U → I) (F : U → I) (a : U) : Set U :=
  {x : U | upperEquiv T θ F a x}

@[simp, grind =]
lemma mem_upperClass_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {a x : U} :
    x ∈ upperClass T θ F a ↔ upperEquiv T θ F a x := by rfl

/-- The $\varepsilon(G)$-equivalence class $[a]_{\varepsilon(G)} = \{x \in U \mid
(a, x) \in \varepsilon(G)\}$ (`rough.tex:579–580`). -/
def lowerClass (J : I → I → I) (θ : U → U → I) (G : U → I) (a : U) : Set U :=
  {x : U | lowerEquiv J θ G a x}

@[simp, grind =]
lemma mem_lowerClass_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {a x : U} :
    x ∈ lowerClass J θ G a ↔ lowerEquiv J θ G a x := by rfl

/-- The factor-set $U / E(F)$ of $E(F)$-equivalence classes (`rough.tex:566–567`). -/
def upperClasses (T : I → I → I) (θ : U → U → I) (F : U → I) : Set (Set U) :=
  Set.range (upperClass T θ F)

@[simp, grind =]
lemma mem_upperClasses_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {E : Set U} :
    E ∈ upperClasses T θ F ↔ ∃ a : U, upperClass T θ F a = E := by rfl

/-- Bridge to Mathlib's `Setoid.classes`: when $R(F)$ is a quasiorder, `upperClasses` coincides
with `(AntisymmRel.setoid U (upperQuasiorder T θ F)).classes`. -/
theorem upperClasses_eq_setoid_classes {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) :
    upperClasses T θ F = (@AntisymmRel.setoid U (upperQuasiorder T θ F) hp).classes := by
  ext E
  rw [mem_upperClasses_iff]
  change (∃ a : U, upperClass T θ F a = E) ↔
    ∃ y : U, E = {x : U | upperEquiv T θ F x y}
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · rw [← ha]; ext x; rw [mem_upperClass_iff]
    exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩
  · rw [ha]; ext x; rw [mem_upperClass_iff]
    exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩

/-- The factor-set $U / \varepsilon(G)$ of $\varepsilon(G)$-equivalence classes
(`rough.tex:566–567`). -/
def lowerClasses (J : I → I → I) (θ : U → U → I) (G : U → I) : Set (Set U) :=
  Set.range (lowerClass J θ G)

@[simp, grind =]
lemma mem_lowerClasses_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {ℰ : Set U} :
    ℰ ∈ lowerClasses J θ G ↔ ∃ a : U, lowerClass J θ G a = ℰ := by rfl

/-- Bridge to Mathlib's `Setoid.classes`: when $\varrho(G)$ is a quasiorder, `lowerClasses`
coincides with `(AntisymmRel.setoid U (lowerQuasiorder J θ G)).classes`. -/
theorem lowerClasses_eq_setoid_classes {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) :
    lowerClasses J θ G = (@AntisymmRel.setoid U (lowerQuasiorder J θ G) hp).classes := by
  ext ℰ
  rw [mem_lowerClasses_iff]
  change (∃ a : U, lowerClass J θ G a = ℰ) ↔
    ∃ y : U, ℰ = {x : U | lowerEquiv J θ G x y}
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · rw [← ha]; ext x; rw [mem_lowerClass_iff]
    exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩
  · rw [ha]; ext x; rw [mem_lowerClass_iff]
    exact ⟨fun hx ↦ hx.symm, fun hx ↦ hx.symm⟩

/-- Natural partial-order relation $E_1 \le_{R(F)} E_2$ (`rough.tex:569–571`): there exist
$a_1 \in E_1$ and $a_2 \in E_2$ with $(a_1, a_2) \in R(F)$. -/
def upperFactorLE (T : I → I → I) (θ : U → U → I) (F : U → I) (E₁ E₂ : Set U) : Prop :=
  ∃ a₁ ∈ E₁, ∃ a₂ ∈ E₂, upperQuasiorder T θ F a₁ a₂

@[simp, grind =]
lemma upperFactorLE_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {E₁ E₂ : Set U} :
    upperFactorLE T θ F E₁ E₂ ↔ ∃ a₁ ∈ E₁, ∃ a₂ ∈ E₂, upperQuasiorder T θ F a₁ a₂ := by rfl

/-- Natural partial-order relation $\mathcal{E}_1 \le_{\varrho(G)} \mathcal{E}_2$
(`rough.tex:571–574`): there exist $b_1 \in \mathcal{E}_1$ and $b_2 \in \mathcal{E}_2$ with
$(b_1, b_2) \in \varrho(G)$. -/
def lowerFactorLE (J : I → I → I) (θ : U → U → I) (G : U → I) (ℰ₁ ℰ₂ : Set U) : Prop :=
  ∃ b₁ ∈ ℰ₁, ∃ b₂ ∈ ℰ₂, lowerQuasiorder J θ G b₁ b₂

@[simp, grind =]
lemma lowerFactorLE_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {ℰ₁ ℰ₂ : Set U} :
    lowerFactorLE J θ G ℰ₁ ℰ₂ ↔ ∃ b₁ ∈ ℰ₁, ∃ b₂ ∈ ℰ₂, lowerQuasiorder J θ G b₁ b₂ := by rfl

/-- When $R(F)$ is a quasiorder, every $E \in U / E(F)$ is representative-independent. -/
theorem upperClass_eq_of_mem {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E : Set U} (hE : E ∈ upperClasses T θ F)
    {a : U} (ha : a ∈ E) : upperClass T θ F a = E := by
  rcases hE with ⟨x, rfl⟩
  ext y
  simp only [mem_upperClass_iff, upperEquiv_iff] at ha ⊢
  exact ⟨fun hay ↦ ⟨hp.trans _ _ _ ha.1 hay.1, hp.trans _ _ _ hay.2 ha.2⟩,
    fun hxy ↦ ⟨hp.trans _ _ _ ha.2 hxy.1, hp.trans _ _ _ hxy.2 ha.1⟩⟩

/-- When $\varrho(G)$ is a quasiorder, every $\mathcal{E} \in U / \varepsilon(G)$ is
representative-independent. -/
theorem lowerClass_eq_of_mem {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G)
    {a : U} (ha : a ∈ ℰ) : lowerClass J θ G a = ℰ := by
  rcases hℰ with ⟨x, rfl⟩
  ext y
  simp only [mem_lowerClass_iff, lowerEquiv_iff] at ha ⊢
  exact ⟨fun hay ↦ ⟨hp.trans _ _ _ ha.1 hay.1, hp.trans _ _ _ hay.2 ha.2⟩,
    fun hxy ↦ ⟨hp.trans _ _ _ ha.2 hxy.1, hp.trans _ _ _ hxy.2 ha.1⟩⟩

/-- Every $E(F)$-class contains its generator when $R(F)$ is reflexive. -/
lemma mem_upperClass_self {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hr : Std.Refl (upperQuasiorder T θ F)) (a : U) : a ∈ upperClass T θ F a :=
  ⟨hr.refl a, hr.refl a⟩

/-- Every $\varepsilon(G)$-class contains its generator when $\varrho(G)$ is reflexive. -/
lemma mem_lowerClass_self {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hr : Std.Refl (lowerQuasiorder J θ G)) (a : U) : a ∈ lowerClass J θ G a :=
  ⟨hr.refl a, hr.refl a⟩

/-- Equivalence of existential and universal definitions of $E_1 \le_{R(F)} E_2$
(`rough.tex:555`). -/
theorem upperFactorLE_iff_forall {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E₁ E₂ : Set U}
    (hE₁ : E₁ ∈ upperClasses T θ F) (hE₂ : E₂ ∈ upperClasses T θ F) :
    upperFactorLE T θ F E₁ E₂ ↔ ∀ x ∈ E₁, ∀ y ∈ E₂, upperQuasiorder T θ F x y := by
  refine ⟨fun ⟨a₁, ha₁, a₂, ha₂, hab⟩ x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← upperClass_eq_of_mem hp hE₁ ha₁] at hx
    rw [← upperClass_eq_of_mem hp hE₂ ha₂] at hy
    exact hp.trans _ _ _ hx.2 (hp.trans _ _ _ hab hy.1)
  · rcases hE₁ with ⟨a₁, rfl⟩
    rcases hE₂ with ⟨a₂, rfl⟩
    have h1 := mem_upperClass_self ⟨hp.refl⟩ a₁
    have h2 := mem_upperClass_self ⟨hp.refl⟩ a₂
    exact ⟨a₁, h1, a₂, h2, h a₁ h1 a₂ h2⟩

/-- Equivalence of existential and universal definitions of
$\mathcal{E}_1 \le_{\varrho(G)} \mathcal{E}_2$ (`rough.tex:555`). -/
theorem lowerFactorLE_iff_forall {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ₁ ℰ₂ : Set U}
    (hℰ₁ : ℰ₁ ∈ lowerClasses J θ G) (hℰ₂ : ℰ₂ ∈ lowerClasses J θ G) :
    lowerFactorLE J θ G ℰ₁ ℰ₂ ↔ ∀ x ∈ ℰ₁, ∀ y ∈ ℰ₂, lowerQuasiorder J θ G x y := by
  refine ⟨fun ⟨b₁, hb₁, b₂, hb₂, hab⟩ x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [← lowerClass_eq_of_mem hp hℰ₁ hb₁] at hx
    rw [← lowerClass_eq_of_mem hp hℰ₂ hb₂] at hy
    exact hp.trans _ _ _ hx.2 (hp.trans _ _ _ hab hy.1)
  · rcases hℰ₁ with ⟨b₁, rfl⟩
    rcases hℰ₂ with ⟨b₂, rfl⟩
    have h1 := mem_lowerClass_self ⟨hp.refl⟩ b₁
    have h2 := mem_lowerClass_self ⟨hp.refl⟩ b₂
    exact ⟨b₁, h1, b₂, h2, h b₁ h1 b₂ h2⟩

/-- Reflexivity, transitivity, and antisymmetry of `upperFactorLE` on $U / E(F)$
(`rough.tex:554–570`). -/
theorem upperFactorLE_refl {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E : Set U} (hE : E ∈ upperClasses T θ F) :
    upperFactorLE T θ F E E := by
  rcases hE with ⟨a, rfl⟩
  exact ⟨a, mem_upperClass_self ⟨hp.refl⟩ a, a, mem_upperClass_self ⟨hp.refl⟩ a, hp.refl a⟩

/-- Transitivity of `upperFactorLE` on $U / E(F)$ (`rough.tex:554–570`). -/
theorem upperFactorLE_trans {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E₁ E₂ E₃ : Set U}
    (h₁ : E₁ ∈ upperClasses T θ F) (h₂ : E₂ ∈ upperClasses T θ F)
    (h₃ : E₃ ∈ upperClasses T θ F) (h12 : upperFactorLE T θ F E₁ E₂)
    (h23 : upperFactorLE T θ F E₂ E₃) : upperFactorLE T θ F E₁ E₃ := by
  rcases h₂ with ⟨b, hb⟩
  have hb₂ : b ∈ E₂ := hb ▸ mem_upperClass_self ⟨hp.refl⟩ b
  have ⟨a, ha, _, _, _⟩ := h12
  have ⟨_, _, c, hc, _⟩ := h23
  exact ⟨a, ha, c, hc, hp.trans _ _ _
    ((upperFactorLE_iff_forall hp h₁ ⟨b, hb⟩).mp h12 a ha b hb₂)
    ((upperFactorLE_iff_forall hp ⟨b, hb⟩ h₃).mp h23 b hb₂ c hc)⟩

/-- Antisymmetry of `upperFactorLE` on $U / E(F)$ (`rough.tex:554–570`). -/
theorem upperFactorLE_antisymm {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E₁ E₂ : Set U}
    (h₁ : E₁ ∈ upperClasses T θ F) (h₂ : E₂ ∈ upperClasses T θ F)
    (h12 : upperFactorLE T θ F E₁ E₂) (h21 : upperFactorLE T θ F E₂ E₁) : E₁ = E₂ := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  have ha₁ : a ∈ E₁ := ha ▸ mem_upperClass_self ⟨hp.refl⟩ a
  have hb₂ : b ∈ E₂ := hb ▸ mem_upperClass_self ⟨hp.refl⟩ b
  have hab : upperEquiv T θ F a b :=
    ⟨(upperFactorLE_iff_forall hp ⟨a, ha⟩ ⟨b, hb⟩).mp h12 a ha₁ b hb₂,
     (upperFactorLE_iff_forall hp ⟨b, hb⟩ ⟨a, ha⟩).mp h21 b hb₂ a ha₁⟩
  rw [← ha, ← hb]
  exact (upperClass_eq_of_mem hp ⟨a, rfl⟩ hab).symm

/-- Reflexivity of `lowerFactorLE` on $U / \varepsilon(G)$ (`rough.tex:554–574`). -/
theorem lowerFactorLE_refl {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G) :
    lowerFactorLE J θ G ℰ ℰ := by
  rcases hℰ with ⟨a, rfl⟩
  exact ⟨a, mem_lowerClass_self ⟨hp.refl⟩ a, a, mem_lowerClass_self ⟨hp.refl⟩ a, hp.refl a⟩

/-- Transitivity of `lowerFactorLE` on $U / \varepsilon(G)$ (`rough.tex:554–574`). -/
theorem lowerFactorLE_trans {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ₁ ℰ₂ ℰ₃ : Set U}
    (h₁ : ℰ₁ ∈ lowerClasses J θ G) (h₂ : ℰ₂ ∈ lowerClasses J θ G)
    (h₃ : ℰ₃ ∈ lowerClasses J θ G) (h12 : lowerFactorLE J θ G ℰ₁ ℰ₂)
    (h23 : lowerFactorLE J θ G ℰ₂ ℰ₃) : lowerFactorLE J θ G ℰ₁ ℰ₃ := by
  rcases h₂ with ⟨b, hb⟩
  have hb₂ : b ∈ ℰ₂ := hb ▸ mem_lowerClass_self ⟨hp.refl⟩ b
  have ⟨a, ha, _, _, _⟩ := h12
  have ⟨_, _, c, hc, _⟩ := h23
  exact ⟨a, ha, c, hc, hp.trans _ _ _
    ((lowerFactorLE_iff_forall hp h₁ ⟨b, hb⟩).mp h12 a ha b hb₂)
    ((lowerFactorLE_iff_forall hp ⟨b, hb⟩ h₃).mp h23 b hb₂ c hc)⟩

/-- Antisymmetry of `lowerFactorLE` on $U / \varepsilon(G)$ (`rough.tex:554–574`). -/
theorem lowerFactorLE_antisymm {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ₁ ℰ₂ : Set U}
    (h₁ : ℰ₁ ∈ lowerClasses J θ G) (h₂ : ℰ₂ ∈ lowerClasses J θ G)
    (h12 : lowerFactorLE J θ G ℰ₁ ℰ₂) (h21 : lowerFactorLE J θ G ℰ₂ ℰ₁) : ℰ₁ = ℰ₂ := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  have ha₁ : a ∈ ℰ₁ := ha ▸ mem_lowerClass_self ⟨hp.refl⟩ a
  have hb₂ : b ∈ ℰ₂ := hb ▸ mem_lowerClass_self ⟨hp.refl⟩ b
  have hab : lowerEquiv J θ G a b :=
    ⟨(lowerFactorLE_iff_forall hp ⟨a, ha⟩ ⟨b, hb⟩).mp h12 a ha₁ b hb₂,
     (lowerFactorLE_iff_forall hp ⟨b, hb⟩ ⟨a, ha⟩).mp h21 b hb₂ a ha₁⟩
  rw [← ha, ← hb]
  exact (lowerClass_eq_of_mem hp ⟨a, rfl⟩ hab).symm

/-- Maximal $E(F)$ class (`rough.tex:576–577`): an $E(F)$ class that is maximal in the poset
$(U / E(F), \le_{R(F)})$. -/
def IsMaxUpperClass (T : I → I → I) (θ : U → U → I) (F : U → I) (E : Set U) : Prop :=
  E ∈ upperClasses T θ F ∧
    ∀ E' ∈ upperClasses T θ F, upperFactorLE T θ F E E' → E = E'

@[simp, grind =]
lemma isMaxUpperClass_iff {T : I → I → I} {θ : U → U → I} {F : U → I} {E : Set U} :
    IsMaxUpperClass T θ F E ↔
      E ∈ upperClasses T θ F ∧
        ∀ E' ∈ upperClasses T θ F, upperFactorLE T θ F E E' → E = E' := by rfl

/-- Maximal $\varepsilon(G)$ class (`rough.tex:577–578`): an $\varepsilon(G)$ class that is maximal
in the poset $(U / \varepsilon(G), \le_{\varrho(G)})$. -/
def IsMaxLowerClass (J : I → I → I) (θ : U → U → I) (G : U → I) (ℰ : Set U) : Prop :=
  ℰ ∈ lowerClasses J θ G ∧
    ∀ ℰ' ∈ lowerClasses J θ G, lowerFactorLE J θ G ℰ ℰ' → ℰ = ℰ'

@[simp, grind =]
lemma isMaxLowerClass_iff {J : I → I → I} {θ : U → U → I} {G : U → I} {ℰ : Set U} :
    IsMaxLowerClass J θ G ℰ ↔
      ℰ ∈ lowerClasses J θ G ∧
        ∀ ℰ' ∈ lowerClasses J θ G, lowerFactorLE J θ G ℰ ℰ' → ℰ = ℰ' := by rfl

/-- Characterization of `IsMaxUpperClass`: an $E(F)$ class $E$ is maximal iff no $a \in E$ and
$z \notin E$ satisfy $(a, z) \in R(F)$. -/
theorem isMaxUpperClass_iff_forall_notMem {T : I → I → I} {θ : U → U → I} {F : U → I}
    (hp : IsPreorder U (upperQuasiorder T θ F)) {E : Set U} (hE : E ∈ upperClasses T θ F) :
    IsMaxUpperClass T θ F E ↔ ∀ a ∈ E, ∀ z ∉ E, ¬ upperQuasiorder T θ F a z := by
  refine ⟨fun hmax a ha z hz haz ↦ hz ?_, fun h ↦ ⟨hE, fun E' hE' hle ↦ ?_⟩⟩
  · have hEq := hmax.2 (upperClass T θ F z) ⟨z, rfl⟩
      ⟨a, ha, z, mem_upperClass_self ⟨hp.refl⟩ z, haz⟩
    rw [hEq]; exact mem_upperClass_self ⟨hp.refl⟩ z
  · rcases hle with ⟨a, ha, z, hz, haz⟩
    by_contra hne
    have hznot : z ∉ E := fun hzE ↦ hne ((upperClass_eq_of_mem hp hE hzE).symm.trans
      (upperClass_eq_of_mem hp hE' hz))
    exact h a ha z hznot haz

/-- Characterization of `IsMaxLowerClass`: an $\varepsilon(G)$ class $\mathcal{E}$ is maximal iff
no $a \in \mathcal{E}$ and $z \notin \mathcal{E}$ satisfy $(a, z) \in \varrho(G)$. -/
theorem isMaxLowerClass_iff_forall_notMem {J : I → I → I} {θ : U → U → I} {G : U → I}
    (hp : IsPreorder U (lowerQuasiorder J θ G)) {ℰ : Set U} (hℰ : ℰ ∈ lowerClasses J θ G) :
    IsMaxLowerClass J θ G ℰ ↔ ∀ a ∈ ℰ, ∀ z ∉ ℰ, ¬ lowerQuasiorder J θ G a z := by
  refine ⟨fun hmax a ha z hz haz ↦ hz ?_, fun h ↦ ⟨hℰ, fun ℰ' hℰ' hle ↦ ?_⟩⟩
  · have hEq := hmax.2 (lowerClass J θ G z) ⟨z, rfl⟩
      ⟨a, ha, z, mem_lowerClass_self ⟨hp.refl⟩ z, haz⟩
    rw [hEq]; exact mem_lowerClass_self ⟨hp.refl⟩ z
  · rcases hle with ⟨a, ha, z, hz, haz⟩
    by_contra hne
    have hznot : z ∉ ℰ := fun hzE ↦ hne ((lowerClass_eq_of_mem hp hℰ hzE).symm.trans
      (lowerClass_eq_of_mem hp hℰ' hz))
    exact h a ha z hznot haz

end EquivalenceClassesDefs

end Papers.arxiv_2309_04280

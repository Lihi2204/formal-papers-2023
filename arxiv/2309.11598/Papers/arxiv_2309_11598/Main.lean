module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableStructure.Basic
public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.SubtheoryReduction
public import Papers.arxiv_2309_11598.GuessingAlgorithm

/-!
# Main Theorem: A Theory Satisfying a Strong Version of Tennenbaum's Theorem

This module proves the main theorem (`\label{thm:main}`, `main.tex` lines 214--217 and 440--448)
of Patrick Lutz and James Walsh, *"A theory satisfying a strong version of Tennenbaum's theorem"*
(`arXiv:2309.11598v1`), under standard Lean axioms:

- `not_computableModel_of_areDefinitionallyEquivalent`: no theory definitionally equivalent to
  `counterexampleTheory` admits a computable nonempty `Primcodable` model (in any signature
  universe, reduced to finite signature via
  `Theory.AreDefinitionallyEquivalent.exists_finite_subtheory` and refuted via
  `isGuessableIn_modelPath`, `Computability.structureOracleSet_reduct_subset`,
  `Computability.isGuessable_of_isGuessableIn_structureOracleSet`, and
  `not_isGuessable_modelPath`).
- `not_computableModel_nat_of_areDefinitionallyEquivalent`: specialization to models with carrier
  $\mathbb{N}$.
- `exists_strong_tennenbaum_theory` and `thm_main`: existence of a consistent (`IsSatisfiable`),
  c.e. (`IsRE`) first-order theory no definitional equivalent of which has a computable model
  (over any `Primcodable` nonempty carrier, and in particular over $\mathbb{N}$).
- `exists_nat_model_counterexampleTheory`: joint non-vacuity witness showing `counterexampleTheory`
  admits a model on $\mathbb{N}$ (via `Equiv.intEquivNat`).

## Source correspondence

- `\label{thm:main}` (`main.tex` lines 214--217, 440--448): `exists_strong_tennenbaum_theory`,
  `thm_main`, `not_computableModel_of_areDefinitionallyEquivalent`,
  `not_computableModel_nat_of_areDefinitionallyEquivalent`.

## Formalization notes

None in this module (see `Papers/arxiv_2309_11598/README.md` `## Formalization Notes` for
Section 2 examples in `PrelimExamples.lean`).
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language
open scoped FirstOrder

universe u₁ v₁ w

/-- Every nonempty `Primcodable` model of any theory `T'` definitionally equivalent to
`counterexampleTheory` fails to have all function and relation interpretations computable. -/
theorem not_computableModel_of_areDefinitionallyEquivalent
    {L' : Language.{u₁, v₁}} {T' : L'.Theory}
    (hdeqv : Theory.AreDefinitionallyEquivalent counterexampleTheory T')
    (M : Type w) [Primcodable M] [L'.Structure M] [M ⊨ T'] [Nonempty M] :
    ¬ ((∀ {n : ℕ} (f : L'.Functions n),
          Computable fun x : Fin n → M ↦ Structure.funMap f x) ∧
       (∀ {n : ℕ} (R : L'.Relations n),
          ComputablePred fun x : Fin n → M ↦ Structure.RelMap R x)) := by
  rintro ⟨hf, hR⟩
  obtain ⟨L₂₀, _, _, _, ι, T₂₀, _, heqv₂₀, _, hmodRed⟩ := hdeqv.exists_finite_subtheory
  let _ : L₂₀.Structure M := ι.reduct M
  have _ : M ⊨ T₂₀ := hmodRed M
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := heqv₂₀
  have hguessIn : Computability.IsGuessableIn (Computability.structureOracleSet L' M)
      (@modelPath M (unprimeStructure h₁ h₂ M)) :=
    (isGuessableIn_modelPath h₁ h₂ M).mono (Computability.structureOracleSet_reduct_subset ι M)
  have hguess : Computability.IsGuessable (@modelPath M (unprimeStructure h₁ h₂ M)) :=
    Computability.isGuessable_of_isGuessableIn_structureOracleSet hf hR hguessIn
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  exact not_isGuessable_modelPath M hguess

/-- No theory `T'` definitionally equivalent to `counterexampleTheory` has a computable model
with underlying set $\mathbb{N}$. -/
theorem not_computableModel_nat_of_areDefinitionallyEquivalent
    {L' : Language.{u₁, v₁}} {T' : L'.Theory}
    (hdeqv : Theory.AreDefinitionallyEquivalent counterexampleTheory T')
    [L'.Structure ℕ] [ℕ ⊨ T'] :
    ¬ ((∀ {n : ℕ} (f : L'.Functions n),
          Computable fun x : Fin n → ℕ ↦ Structure.funMap f x) ∧
       (∀ {n : ℕ} (R : L'.Relations n),
          ComputablePred fun x : Fin n → ℕ ↦ Structure.RelMap R x)) :=
  not_computableModel_of_areDefinitionallyEquivalent hdeqv ℕ

/-- **Main Theorem (`\label{thm:main}`, general `Primcodable` models)**: there exists a consistent
(`IsSatisfiable`), c.e. (`IsRE`) theory `T` in a finite computable first-order language `L` such
that no theory `T'` definitionally equivalent to `T` admits a computable nonempty `Primcodable`
model. -/
theorem exists_strong_tennenbaum_theory :
    ∃ (L : Language.{0, 0}) (_ : Finite (Σ n, L.Functions n))
      (_ : Finite (Σ n, L.Relations n)) (_ : ComputableLanguage L) (T : L.Theory),
      T.IsSatisfiable ∧
      T.IsRE ∧
      ∀ (L' : Language.{u₁, v₁}) (T' : L'.Theory),
        Theory.AreDefinitionallyEquivalent T T' →
        ∀ (M : Type w) [Primcodable M] [L'.Structure M] [M ⊨ T'] [Nonempty M],
          ¬ ((∀ {n : ℕ} (f : L'.Functions n),
                Computable fun x : Fin n → M ↦ Structure.funMap f x) ∧
             (∀ {n : ℕ} (R : L'.Relations n),
                ComputablePred fun x : Fin n → M ↦ Structure.RelMap R x)) :=
  ⟨counterexampleLang, inferInstance, inferInstance, inferInstance, counterexampleTheory,
    counterexampleTheory_isSatisfiable, counterexampleTheory_isRE,
    fun _ _ hdeqv M _ _ _ _ ↦ not_computableModel_of_areDefinitionallyEquivalent hdeqv M⟩

/-- **Main Theorem (`\label{thm:main}`, models on $\mathbb{N}$)**: there exists a consistent,
c.e. theory `T` in a finite computable first-order language `L` such that no theory `T'`
definitionally equivalent to `T` has a computable model with carrier $\mathbb{N}$. -/
theorem thm_main :
    ∃ (L : Language.{0, 0}) (_ : Finite (Σ n, L.Functions n))
      (_ : Finite (Σ n, L.Relations n)) (_ : ComputableLanguage L) (T : L.Theory),
      T.IsSatisfiable ∧
      T.IsRE ∧
      ∀ (L' : Language.{u₁, v₁}) (T' : L'.Theory),
        Theory.AreDefinitionallyEquivalent T T' →
        ∀ [L'.Structure ℕ], ℕ ⊨ T' →
          ¬ ((∀ {n : ℕ} (f : L'.Functions n),
                Computable fun x : Fin n → ℕ ↦ Structure.funMap f x) ∧
             (∀ {n : ℕ} (R : L'.Relations n),
                ComputablePred fun x : Fin n → ℕ ↦ Structure.RelMap R x)) :=
  ⟨counterexampleLang, inferInstance, inferInstance, inferInstance, counterexampleTheory,
    counterexampleTheory_isSatisfiable, counterexampleTheory_isRE,
    fun _ _ hdeqv _ _ ↦ not_computableModel_nat_of_areDefinitionallyEquivalent hdeqv⟩

/-- Atomic-diagram (`IsComputableStructure`) formulation of `thm_main` for computable
signatures: no theory `T'` definitionally equivalent to `counterexampleTheory` has a computable
nonempty `Primcodable` model in the sense of `FirstOrder.Language.IsComputableStructure`. -/
theorem not_isComputableStructure_of_areDefinitionallyEquivalent
    {L' : Language.{0, 0}} [ComputableLanguage L']
    {T' : L'.Theory} (hdeqv : Theory.AreDefinitionallyEquivalent counterexampleTheory T')
    (M : Type w) [Primcodable M] [L'.Structure M] [M ⊨ T'] [Nonempty M] :
    ¬ FirstOrder.Language.IsComputableStructure L' M := by
  intro hComp
  obtain ⟨hRel, fEval, hfEval, hFun⟩ :=
    (FirstOrder.Language.isComputableStructure_iff_uniform_of_nonempty
      (L := L') (M := M)).mp hComp
  refine not_computableModel_of_areDefinitionallyEquivalent hdeqv M ⟨fun {n} f ↦ ?_, fun {n} R ↦ ?_⟩
  · have hlist : Primrec fun x : Fin n → M ↦ List.ofFn x :=
      Primrec.list_ofFn fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const i)
    exact (hfEval.comp ((Computable.const n).pair
      ((Computable.const (ComputableLanguage.encodeFunc f)).pair hlist.to_comp))).of_eq
      fun x ↦ hFun n f x
  · have hlist : Primrec fun x : Fin n → M ↦ List.ofFn x :=
      Primrec.list_ofFn fun i ↦ Primrec.fin_app.comp Primrec.id (Primrec.const i)
    have hcomp : Computable fun x : Fin n → M ↦
        (n, ComputableLanguage.encodeRel R, List.ofFn x) :=
      (Computable.const n).pair
        ((Computable.const (ComputableLanguage.encodeRel R)).pair hlist.to_comp)
    rcases hRel with ⟨decRel, hdecRel⟩
    refine (Computable.computablePred (hdecRel.comp hcomp)).of_eq ?_
    intro x
    dsimp only
    constructor
    · rintro ⟨R', xs', hR', hxs', hrel⟩
      obtain rfl : R' = R := ComputableLanguage.encodeRel_injective hR'
      obtain rfl : xs' = x := by
        ext i
        have hi := congrArg (fun l : List M ↦ l[i.1]?) hxs'
        simpa using hi
      exact hrel
    · intro hrel
      exact ⟨R, x, rfl, rfl, hrel⟩

/-- Joint non-vacuity witness on $\mathbb{N}$: `counterexampleTheory` admits an actual model with
underlying set $\mathbb{N}$ (showing the hypotheses of `thm_main` and
`not_computableModel_nat_of_areDefinitionallyEquivalent` are non-vacuously inhabited). -/
theorem exists_nat_model_counterexampleTheory :
    ∃ (_ : counterexampleLang.Structure ℕ), ℕ ⊨ counterexampleTheory := by
  obtain ⟨X, hX⟩ := Computability.exists_mem_infinitePaths_randomComplementTree
  let _ : counterexampleLang.Structure ℤ := intPathStructure X
  have hZ : ℤ ⊨ counterexampleTheory := intPathStructure_models_counterexampleTheory hX
  let _ : counterexampleLang.Structure ℕ :=
    _root_.Equiv.inducedStructure _root_.Equiv.intEquivNat
  let e : ℤ ≃[counterexampleLang] ℕ :=
    _root_.Equiv.inducedStructureEquiv _root_.Equiv.intEquivNat
  refine ⟨inferInstance, (Theory.model_iff _).mpr fun φ hφ ↦ ?_⟩
  exact (StrongHomClass.realize_sentence e φ).mp (hZ.realize_of_mem φ hφ)

end Papers.arxiv_2309_11598

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.ImageCollision
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Generic Bilinear Group Model Core Machinery

This module provides the Type-III generic bilinear group oracle and its lazy-permutation and
symbolic-polynomial simulation infrastructure, extending the single-group generic group model
of `CslibFrontier.Crypto.Computational.GenericGroup` to three cyclic groups
$(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T)$ equipped with a bilinear pairing oracle
$e : \mathbb{G}_1 \times \mathbb{G}_2 \to \mathbb{G}_T$.

## Main definitions

* `Papers.arxiv_2302_01733.BilinearGroupQuery`,
  `Papers.arxiv_2302_01733.BilinearGroupOracleSpec`: labeling, group-operation, and pairing
  queries for a prime-order Type-III bilinear group.
* `Papers.arxiv_2302_01733.bgAnswer`, `Papers.arxiv_2302_01733.runBilinearLabeled`,
  `Papers.arxiv_2302_01733.bgRelabel`: real bilinear group oracle and injection relabeling to
  uniform permutations on `ZMod p`.
* `Papers.arxiv_2302_01733.GroupTag`, `Papers.arxiv_2302_01733.TriPermQuery`,
  `Papers.arxiv_2302_01733.triAnswer`: three independent lazy bidirectional random
  permutations.
* `Papers.arxiv_2302_01733.PolyTab`, `Papers.arxiv_2302_01733.TriTab`,
  `Papers.arxiv_2302_01733.TriPrim`, `Papers.arxiv_2302_01733.triRealStep`,
  `Papers.arxiv_2302_01733.triSymStep`, `Papers.arxiv_2302_01733.triSymOracle`:
  real and symbolic polynomial-table handlers for the generic bilinear group model.

## Main results

* `Papers.arxiv_2302_01733.runBilinearLabeled_relabel` and
  `Papers.arxiv_2302_01733.isQueryBounded_bgRelabel`: relabeling reductions preserving query
  bounds.
* `Papers.arxiv_2302_01733.triUniform_interpret_eq_lazy`: exact eager/lazy equivalence for
  three independent uniform permutations.
* `Papers.arxiv_2302_01733.triRealStep_agree`, `Papers.arxiv_2302_01733.triRealFl_fwd_map`,
  `Papers.arxiv_2302_01733.triRealFl_inv_map`, and
  `Papers.arxiv_2302_01733.toOuterMeasure_triCollides_le`: identical-until-bad agreement,
  simulation of lazy permutations, and polynomial-root collision bound.
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib Cslib.Probability Cslib.OracleComp Cslib.RandomOracle Polynomial
open scoped NNReal ENNReal

/-! ### Generic Bilinear Group Oracle and Relabeling -/

/-- Queries to a Type-III generic bilinear group oracle of order `p` with label sets
`S₁`, `S₂`, `S_T` for $\mathbb{G}_1$, $\mathbb{G}_2$, $\mathbb{G}_T$. -/
inductive BilinearGroupQuery (p : ℕ) (S₁ S₂ S_T : Type) where
  /-- Request the $\mathbb{G}_1$-label of exponent `β`. -/
  | label₁ (β : ZMod p)
  /-- Request the $\mathbb{G}_1$-label of `c₁ * a + c₂ * b` from labels `ℓ₁, ℓ₂`. -/
  | op₁ (ℓ₁ ℓ₂ : S₁) (c₁ c₂ : ZMod p)
  /-- Request the $\mathbb{G}_2$-label of exponent `β`. -/
  | label₂ (β : ZMod p)
  /-- Request the $\mathbb{G}_2$-label of `c₁ * a + c₂ * b` from labels `ℓ₁, ℓ₂`. -/
  | op₂ (ℓ₁ ℓ₂ : S₂) (c₁ c₂ : ZMod p)
  /-- Request the $\mathbb{G}_T$-label of exponent `β`. -/
  | labelT (β : ZMod p)
  /-- Request the $\mathbb{G}_T$-label of `c₁ * a + c₂ * b` from labels `ℓ₁, ℓ₂`. -/
  | opT (ℓ₁ ℓ₂ : S_T) (c₁ c₂ : ZMod p)
  /-- Request the pairing label in $\mathbb{G}_T$ of `a * b` from `ℓ₁ : S₁` and `ℓ₂ : S₂`. -/
  | pair (ℓ₁ : S₁) (ℓ₂ : S₂)

/-- Oracle specification giving the reply type of each `BilinearGroupQuery`. -/
abbrev BilinearGroupOracleSpec (p : ℕ) (S₁ S₂ S_T : Type) :
    OracleSpec (BilinearGroupQuery p S₁ S₂ S_T)
  | .label₁ _ => S₁
  | .op₁ .. => Option S₁
  | .label₂ _ => S₂
  | .op₂ .. => Option S₂
  | .labelT _ => S_T
  | .opT .. => Option S_T
  | .pair .. => Option S_T

/-- The generic bilinear group oracle determined by labelings `L₁`, `L₂`, `L_T`. -/
@[expose] noncomputable def bgAnswer {p : ℕ} {S₁ S₂ S_T : Type}
    (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T) :
    (q : BilinearGroupQuery p S₁ S₂ S_T) → BilinearGroupOracleSpec p S₁ S₂ S_T q
  | .label₁ β => L₁ β
  | .op₁ ℓ₁ ℓ₂ c₁ c₂ =>
      (Function.partialInv L₁ ℓ₁).bind fun a ↦
        (Function.partialInv L₁ ℓ₂).map fun b ↦ L₁ (c₁ * a + c₂ * b)
  | .label₂ β => L₂ β
  | .op₂ ℓ₁ ℓ₂ c₁ c₂ =>
      (Function.partialInv L₂ ℓ₁).bind fun a ↦
        (Function.partialInv L₂ ℓ₂).map fun b ↦ L₂ (c₁ * a + c₂ * b)
  | .labelT β => L_T β
  | .opT ℓ₁ ℓ₂ c₁ c₂ =>
      (Function.partialInv L_T ℓ₁).bind fun a ↦
        (Function.partialInv L_T ℓ₂).map fun b ↦ L_T (c₁ * a + c₂ * b)
  | .pair ℓ₁ ℓ₂ =>
      (Function.partialInv L₁ ℓ₁).bind fun a ↦
        (Function.partialInv L₂ ℓ₂).map fun b ↦ L_T (a * b)

section BilinearOracleAPI

variable {p : ℕ} {S₁ S₂ S_T α β : Type}
  (L₁ : ZMod p → S₁) (L₂ : ZMod p → S₂) (L_T : ZMod p → S_T)

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_1$ labeling query. -/
theorem bgAnswer_label₁ (x : ZMod p) : bgAnswer L₁ L₂ L_T (.label₁ x) = L₁ x := rfl

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_1$ group-operation query. -/
theorem bgAnswer_op₁ (ℓ₁ ℓ₂ : S₁) (c₁ c₂ : ZMod p) :
    bgAnswer L₁ L₂ L_T (.op₁ ℓ₁ ℓ₂ c₁ c₂) =
      (Function.partialInv L₁ ℓ₁).bind fun a ↦
        (Function.partialInv L₁ ℓ₂).map fun b ↦ L₁ (c₁ * a + c₂ * b) := rfl

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_2$ labeling query. -/
theorem bgAnswer_label₂ (x : ZMod p) : bgAnswer L₁ L₂ L_T (.label₂ x) = L₂ x := rfl

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_2$ group-operation query. -/
theorem bgAnswer_op₂ (ℓ₁ ℓ₂ : S₂) (c₁ c₂ : ZMod p) :
    bgAnswer L₁ L₂ L_T (.op₂ ℓ₁ ℓ₂ c₁ c₂) =
      (Function.partialInv L₂ ℓ₁).bind fun a ↦
        (Function.partialInv L₂ ℓ₂).map fun b ↦ L₂ (c₁ * a + c₂ * b) := rfl

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_T$ labeling query. -/
theorem bgAnswer_labelT (x : ZMod p) : bgAnswer L₁ L₂ L_T (.labelT x) = L_T x := rfl

/-- Evaluation of `bgAnswer` on a $\mathbb{G}_T$ group-operation query. -/
theorem bgAnswer_opT (ℓ₁ ℓ₂ : S_T) (c₁ c₂ : ZMod p) :
    bgAnswer L₁ L₂ L_T (.opT ℓ₁ ℓ₂ c₁ c₂) =
      (Function.partialInv L_T ℓ₁).bind fun a ↦
        (Function.partialInv L_T ℓ₂).map fun b ↦ L_T (c₁ * a + c₂ * b) := rfl

/-- Evaluation of `bgAnswer` on a bilinear pairing query. -/
theorem bgAnswer_pair (ℓ₁ : S₁) (ℓ₂ : S₂) :
    bgAnswer L₁ L₂ L_T (.pair ℓ₁ ℓ₂) =
      (Function.partialInv L₁ ℓ₁).bind fun a ↦
        (Function.partialInv L₂ ℓ₂).map fun b ↦ L_T (a * b) := rfl

/-- Run a probabilistic oracle program against the bilinear group oracle of `(L₁, L₂, L_T)`. -/
@[expose] noncomputable def runBilinearLabeled
    (program : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun q ↦ PMF.pure (bgAnswer L₁ L₂ L_T q)) program

/-- Interpretation characterization of `runBilinearLabeled`. -/
theorem runBilinearLabeled_eq_interpret
    (program : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α) :
    runBilinearLabeled L₁ L₂ L_T program =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q ↦ PMF.pure (bgAnswer L₁ L₂ L_T q))
        program := rfl

/-- Running a pure computation under `runBilinearLabeled` yields `PMF.pure`. -/
theorem runBilinearLabeled_pure (a : α) :
    runBilinearLabeled L₁ L₂ L_T (pure a) = PMF.pure a := OracleComp.interpret_pure _ a

/-- `runBilinearLabeled` distributes over monadic bind. -/
theorem runBilinearLabeled_bind
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α)
    (f : α → ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) β) :
    runBilinearLabeled L₁ L₂ L_T (prog >>= f) =
      (runBilinearLabeled L₁ L₂ L_T prog).bind fun a ↦ runBilinearLabeled L₁ L₂ L_T (f a) :=
  OracleComp.interpret_bind _ prog f

/-- `runBilinearLabeled` commutes with functorial `Functor.map`. -/
theorem runBilinearLabeled_map (f : α → β)
    (prog : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α) :
    runBilinearLabeled L₁ L₂ L_T (f <$> prog) = f <$> runBilinearLabeled L₁ L₂ L_T prog :=
  OracleComp.interpret_map _ f prog

/-- Evaluating a single bilinear-group oracle query under `runBilinearLabeled`. -/
theorem runBilinearLabeled_query (q : BilinearGroupQuery p S₁ S₂ S_T) :
    runBilinearLabeled L₁ L₂ L_T
      (ProbOracleComp.query (spec := BilinearGroupOracleSpec p S₁ S₂ S_T) q) =
      PMF.pure (bgAnswer L₁ L₂ L_T q) := by
  simp [runBilinearLabeled, ProbOracleComp.query, interp_norm]

/-- Running a simulated program under `runBilinearLabeled`. -/
theorem runBilinearLabeled_simulate {ι : Type} {spec : OracleSpec ι}
    (h : (q : ι) → ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) (spec q))
    (prog : ProbOracleComp spec α) :
    runBilinearLabeled L₁ L₂ L_T (ProbOracleComp.simulate h prog) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q ↦ runBilinearLabeled L₁ L₂ L_T (h q))
        prog :=
  ProbOracleComp.interpret_simulate ProbComp.unifOracle
    (fun q ↦ PMF.pure (bgAnswer L₁ L₂ L_T q)) h prog

end BilinearOracleAPI

private abbrev BGZModSpec (p : ℕ) := BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p)

/-- Relabeling handler translating queries in `(S₁, S₂, S_T)` to queries in `ZMod p` via
injections `(j₁, j₂, jT)`. -/
private noncomputable def bgRelabelHandler {p : ℕ} {S₁ S₂ S_T : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T) :
    (q : BilinearGroupQuery p S₁ S₂ S_T) →
      ProbOracleComp (BGZModSpec p) (BilinearGroupOracleSpec p S₁ S₂ S_T q)
  | .label₁ β => (fun x : ZMod p ↦ j₁ x) <$> ProbOracleComp.query (spec := BGZModSpec p) (.label₁ β)
  | .op₁ ℓ₁ ℓ₂ c₁ c₂ =>
      match Function.partialInv j₁ ℓ₁, Function.partialInv j₁ ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod p) ↦ r.map j₁) <$>
            ProbOracleComp.query (spec := BGZModSpec p) (.op₁ x₁ x₂ c₁ c₂)
      | _, _ => pure none
  | .label₂ β => (fun x : ZMod p ↦ j₂ x) <$> ProbOracleComp.query (spec := BGZModSpec p) (.label₂ β)
  | .op₂ ℓ₁ ℓ₂ c₁ c₂ =>
      match Function.partialInv j₂ ℓ₁, Function.partialInv j₂ ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod p) ↦ r.map j₂) <$>
            ProbOracleComp.query (spec := BGZModSpec p) (.op₂ x₁ x₂ c₁ c₂)
      | _, _ => pure none
  | .labelT β => (fun x : ZMod p ↦ jT x) <$> ProbOracleComp.query (spec := BGZModSpec p) (.labelT β)
  | .opT ℓ₁ ℓ₂ c₁ c₂ =>
      match Function.partialInv jT ℓ₁, Function.partialInv jT ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod p) ↦ r.map jT) <$>
            ProbOracleComp.query (spec := BGZModSpec p) (.opT x₁ x₂ c₁ c₂)
      | _, _ => pure none
  | .pair ℓ₁ ℓ₂ =>
      match Function.partialInv j₁ ℓ₁, Function.partialInv j₂ ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod p) ↦ r.map jT) <$>
            ProbOracleComp.query (spec := BGZModSpec p) (.pair x₁ x₂)
      | _, _ => pure none

/-- Translate a bilinear-group program over `(S₁, S₂, S_T)` to one over `ZMod p` via
injections `(j₁, j₂, jT)`. -/
noncomputable def bgRelabel {p : ℕ} {S₁ S₂ S_T α : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T)
    (A : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α) :
    ProbOracleComp (BilinearGroupOracleSpec p (ZMod p) (ZMod p) (ZMod p)) α :=
  ProbOracleComp.simulate (bgRelabelHandler j₁ j₂ jT) A

private theorem partialInv_comp_perm {p : ℕ} {S : Type}
    (j : ZMod p ↪ S) (σ : Equiv.Perm (ZMod p)) (ℓ : S) :
    Function.partialInv (fun β ↦ j (σ β)) ℓ = (Function.partialInv j ℓ).map σ.symm := by
  have hj : Function.IsPartialInv j (Function.partialInv j) := j.injective.isPartialInv
  have hjσ : Function.IsPartialInv (fun β ↦ j (σ β)) (Function.partialInv fun β ↦ j (σ β)) :=
    (j.injective.comp σ.injective).isPartialInv
  cases h : Function.partialInv j ℓ with
  | some x =>
    rw [Option.map_some]
    exact (hjσ _ _).mpr (by simpa using (hj x ℓ).mp h)
  | none =>
    rw [Option.map_none]
    by_contra hne
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hne
    have := (hj (σ β) ℓ).mpr ((hjσ β ℓ).mp hβ)
    simp [h] at this

private theorem partialInv_perm {p : ℕ} (σ : Equiv.Perm (ZMod p)) (x : ZMod p) :
    Function.partialInv (σ : ZMod p → ZMod p) x = some (σ.symm x) :=
  (σ.injective.isPartialInv _ _).mpr (by simp)

/-- Running a relabeled program against permutations `(σ₁, σ₂, σT)` has the same law as
running the original program against `(j₁ ∘ σ₁, j₂ ∘ σ₂, jT ∘ σT)`. -/
theorem runBilinearLabeled_relabel {p : ℕ} {S₁ S₂ S_T α : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T)
    (σ₁ σ₂ σT : Equiv.Perm (ZMod p))
    (A : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α) :
    runBilinearLabeled (σ₁ : ZMod p → ZMod p) (σ₂ : ZMod p → ZMod p) (σT : ZMod p → ZMod p)
      (bgRelabel j₁ j₂ jT A) =
      runBilinearLabeled (fun β ↦ j₁ (σ₁ β)) (fun β ↦ j₂ (σ₂ β)) (fun β ↦ jT (σT β)) A := by
  unfold runBilinearLabeled bgRelabel
  rw [ProbOracleComp.interpret_simulate]
  congr 2
  funext query
  cases query with
  | label₁ β | label₂ β | labelT β => simp [bgRelabelHandler, bgAnswer]
  | op₁ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgRelabelHandler, bgAnswer, partialInv_comp_perm]
    cases Function.partialInv j₁ ℓ₁ <;> cases Function.partialInv j₁ ℓ₂ <;> simp [partialInv_perm]
  | op₂ ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgRelabelHandler, bgAnswer, partialInv_comp_perm]
    cases Function.partialInv j₂ ℓ₁ <;> cases Function.partialInv j₂ ℓ₂ <;> simp [partialInv_perm]
  | opT ℓ₁ ℓ₂ c₁ c₂ =>
    simp only [bgRelabelHandler, bgAnswer, partialInv_comp_perm]
    cases Function.partialInv jT ℓ₁ <;> cases Function.partialInv jT ℓ₂ <;> simp [partialInv_perm]
  | pair ℓ₁ ℓ₂ =>
    simp only [bgRelabelHandler, bgAnswer, partialInv_comp_perm]
    cases Function.partialInv j₁ ℓ₁ <;> cases Function.partialInv j₂ ℓ₂ <;> simp [partialInv_perm]

/-- Relabeling preserves the oracle query bound `T`. -/
theorem isQueryBounded_bgRelabel {p : ℕ} {S₁ S₂ S_T α : Type}
    (j₁ : ZMod p ↪ S₁) (j₂ : ZMod p ↪ S₂) (jT : ZMod p ↪ S_T)
    {A : ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T) α} {T : ℕ}
    (hA : A.IsQueryBounded T) :
    (bgRelabel j₁ j₂ jT A).IsQueryBounded T := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun query ↦ ?_) hA
  cases query with
  | label₁ _ | label₂ _ | labelT _ =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query _ _)
  | op₁ _ _ _ _ | op₂ _ _ _ _ | opT _ _ _ _ | pair _ _ =>
    simp only [bgRelabelHandler]
    split
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query _ _)
    · exact .pure _ _

/-! ### Three Independent Lazy Bidirectional Permutations -/

/-- Tag identifying one of the three groups $\mathbb{G}_1$, $\mathbb{G}_2$, $\mathbb{G}_T$. -/
inductive GroupTag where
  /-- First source group $\mathbb{G}_1$. -/
  | g1
  /-- Second source group $\mathbb{G}_2$. -/
  | g2
  /-- Target group $\mathbb{G}_T$. -/
  | gT
  deriving DecidableEq

/-- A bidirectional permutation query directed at one of the three groups. -/
abbrev TriPermQuery (p : ℕ) : Type := GroupTag × RandomPermutation.PermQuery (ZMod p)

/-- Oracle specification for three independent permutations on `ZMod p`. -/
abbrev TriPermSpec (p : ℕ) : OracleSpec (TriPermQuery p) :=
  fun _ ↦ ZMod p

/-- Combined cache for three independent lazy permutations. -/
abbrev TriCache (p : ℕ) : Type :=
  RandomPermutation.Cache (ZMod p) ×
    RandomPermutation.Cache (ZMod p) ×
    RandomPermutation.Cache (ZMod p)

/-- Evaluate a `TriPermQuery` against three concrete permutations `(σ₁, σ₂, σT)`. -/
@[expose] def triEvalPerm {p : ℕ} (σ₁ σ₂ σT : Equiv.Perm (ZMod p)) :
    TriPermQuery p → ZMod p
  | (.g1, q) => RandomPermutation.evalPerm σ₁ q
  | (.g2, q) => RandomPermutation.evalPerm σ₂ q
  | (.gT, q) => RandomPermutation.evalPerm σT q

/-- Evaluation of `triEvalPerm` on a $\mathbb{G}_1$ permutation query. -/
theorem triEvalPerm_g1 {p : ℕ} (σ₁ σ₂ σT : Equiv.Perm (ZMod p))
    (q : RandomPermutation.PermQuery (ZMod p)) :
    triEvalPerm σ₁ σ₂ σT (.g1, q) = RandomPermutation.evalPerm σ₁ q := rfl

/-- Evaluation of `triEvalPerm` on a $\mathbb{G}_2$ permutation query. -/
theorem triEvalPerm_g2 {p : ℕ} (σ₁ σ₂ σT : Equiv.Perm (ZMod p))
    (q : RandomPermutation.PermQuery (ZMod p)) :
    triEvalPerm σ₁ σ₂ σT (.g2, q) = RandomPermutation.evalPerm σ₂ q := rfl

/-- Evaluation of `triEvalPerm` on a $\mathbb{G}_T$ permutation query. -/
theorem triEvalPerm_gT {p : ℕ} (σ₁ σ₂ σT : Equiv.Perm (ZMod p))
    (q : RandomPermutation.PermQuery (ZMod p)) :
    triEvalPerm σ₁ σ₂ σT (.gT, q) = RandomPermutation.evalPerm σT q := rfl

/-- Lazy bidirectional handler for three independent uniform permutations on `ZMod p`. -/
@[expose] noncomputable def triAnswer {p : ℕ} [NeZero p] (q : TriPermQuery p) :
    StateT (TriCache p) PMF (ZMod p) := fun ⟨c₁, c₂, cT⟩ ↦
  match q with
  | (.g1, pq) => (RandomPermutation.answer pq c₁).map fun ⟨y, c₁'⟩ ↦ (y, (c₁', c₂, cT))
  | (.g2, pq) => (RandomPermutation.answer pq c₂).map fun ⟨y, c₂'⟩ ↦ (y, (c₁, c₂', cT))
  | (.gT, pq) => (RandomPermutation.answer pq cT).map fun ⟨y, cT'⟩ ↦ (y, (c₁, c₂, cT'))

private def TriPartialBijection {p : ℕ} (c : TriCache p) : Prop :=
  RandomPermutation.IsPartialBijection c.1 ∧
    RandomPermutation.IsPartialBijection c.2.1 ∧
    RandomPermutation.IsPartialBijection c.2.2

private noncomputable def triComplete {p : ℕ} [NeZero p] (c : TriCache p) :
    PMF (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p)) :=
  (RandomPermutation.complete c.1).bind fun π₁ ↦
    (RandomPermutation.complete c.2.1).bind fun π₂ ↦
      (RandomPermutation.complete c.2.2).map fun πT ↦ (π₁, π₂, πT)

private theorem triAnswer_preserve {p : ℕ} [NeZero p] (q : TriPermQuery p) (c : TriCache p)
    (hc : TriPartialBijection c) (a : ZMod p) (c' : TriCache p)
    (h : (a, c') ∈ (triAnswer q c).support) : TriPartialBijection c' := by
  rcases c with ⟨c₁, c₂, cT⟩
  rcases q with ⟨tag, pq⟩
  cases tag with
  | g1 =>
    simp only [triAnswer, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, c₁'⟩, hy, rfl, rfl⟩ := h
    exact ⟨RandomPermutation.answer_preserve_isPartialBijection pq c₁ hc.1 y c₁' hy,
      hc.2.1, hc.2.2⟩
  | g2 =>
    simp only [triAnswer, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, c₂'⟩, hy, rfl, rfl⟩ := h
    exact ⟨hc.1,
      RandomPermutation.answer_preserve_isPartialBijection pq c₂ hc.2.1 y c₂' hy, hc.2.2⟩
  | gT =>
    simp only [triAnswer, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨y, cT'⟩, hy, rfl, rfl⟩ := h
    exact ⟨hc.1, hc.2.1,
      RandomPermutation.answer_preserve_isPartialBijection pq cT hc.2.2 y cT' hy⟩

private theorem triAnswer_complete {p : ℕ} [NeZero p] (q : TriPermQuery p) (c : TriCache p)
    (hc : TriPartialBijection c) :
    (triAnswer q c).bind (fun x ↦ (triComplete x.2).map fun π ↦ (x.1, π)) =
      (triComplete c).bind fun π ↦ PMF.pure (triEvalPerm π.1 π.2.1 π.2.2 q, π) := by
  rcases c with ⟨c₁, c₂, cT⟩
  rcases q with ⟨tag, pq⟩
  cases tag with
  | g1 =>
    have h1 := RandomPermutation.answer_complete pq c₁ hc.1
    simp only [triAnswer, triComplete, triEvalPerm, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_bind]
    have h1' :
        ((RandomPermutation.answer pq c₁).bind fun x ↦
          (RandomPermutation.complete x.2).map fun π₁ ↦ (x.1, π₁)).bind
          (fun yπ₁ ↦ (RandomPermutation.complete c₂).bind fun π₂ ↦
            (RandomPermutation.complete cT).map fun πT ↦ (yπ₁.1, (yπ₁.2, π₂, πT))) =
        ((RandomPermutation.complete c₁).map fun π₁ ↦
          (RandomPermutation.evalPerm π₁ pq, π₁)).bind
          (fun yπ₁ ↦ (RandomPermutation.complete c₂).bind fun π₂ ↦
            (RandomPermutation.complete cT).map fun πT ↦ (yπ₁.1, (yπ₁.2, π₂, πT))) := by
      simpa only [PMF.monad_bind_eq_bind] using
        congrArg (fun μ ↦ μ.bind fun yπ₁ ↦ (RandomPermutation.complete c₂).bind fun π₂ ↦
          (RandomPermutation.complete cT).map fun πT ↦ (yπ₁.1, (yπ₁.2, π₂, πT))) h1
    simpa only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def,
      ← PMF.bind_pure_comp] using h1'
  | g2 =>
    have h2 := RandomPermutation.answer_complete pq c₂ hc.2.1
    simp only [triAnswer, triComplete, triEvalPerm, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_bind]
    rw [PMF.bind_comm (RandomPermutation.answer pq c₂) (RandomPermutation.complete c₁)]
    refine congrArg ((RandomPermutation.complete c₁).bind) (funext fun π₁ ↦ ?_)
    have h2' :
        ((RandomPermutation.answer pq c₂).bind fun x ↦
          (RandomPermutation.complete x.2).map fun π₂ ↦ (x.1, π₂)).bind
          (fun yπ₂ ↦ (RandomPermutation.complete cT).map fun πT ↦ (yπ₂.1, (π₁, yπ₂.2, πT))) =
        ((RandomPermutation.complete c₂).map fun π₂ ↦
          (RandomPermutation.evalPerm π₂ pq, π₂)).bind
          (fun yπ₂ ↦ (RandomPermutation.complete cT).map fun πT ↦ (yπ₂.1, (π₁, yπ₂.2, πT))) := by
      simpa only [PMF.monad_bind_eq_bind] using
        congrArg (fun μ ↦ μ.bind fun yπ₂ ↦
          (RandomPermutation.complete cT).map fun πT ↦ (yπ₂.1, (π₁, yπ₂.2, πT))) h2
    simpa only [PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def,
      ← PMF.bind_pure_comp] using h2'
  | gT =>
    have hT := RandomPermutation.answer_complete pq cT hc.2.2
    simp only [triAnswer, triComplete, triEvalPerm, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_bind]
    rw [PMF.bind_comm (RandomPermutation.answer pq cT) (RandomPermutation.complete c₁)]
    refine congrArg ((RandomPermutation.complete c₁).bind) (funext fun π₁ ↦ ?_)
    rw [PMF.bind_comm (RandomPermutation.answer pq cT) (RandomPermutation.complete c₂)]
    refine congrArg ((RandomPermutation.complete c₂).bind) (funext fun π₂ ↦ ?_)
    have hT' :
        ((RandomPermutation.answer pq cT).bind fun x ↦
          (RandomPermutation.complete x.2).map fun πT ↦ (x.1, πT)).map
          (fun yπT ↦ (yπT.1, (π₁, π₂, yπT.2))) =
        ((RandomPermutation.complete cT).map fun πT ↦
          (RandomPermutation.evalPerm πT pq, πT)).map
          (fun yπT ↦ (yπT.1, (π₁, π₂, yπT.2))) := by
      simpa only [PMF.monad_bind_eq_bind] using
        congrArg (PMF.map fun yπT ↦ (yπT.1, (π₁, π₂, yπT.2))) hT
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ← PMF.bind_pure_comp] using hT'

/-- **Eager/lazy equivalence for three independent uniform permutations** on `ZMod p`. -/
theorem triUniform_interpret_eq_lazy {p : ℕ} [NeZero p] {β : Type}
    (program : OracleComp (TriPermSpec p) β) :
    (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind (fun σ₁ ↦
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
          OracleComp.interpret (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q)) program) =
      ((OracleComp.interpret triAnswer program).run ([], [], [])).map Prod.fst := by
  let ro : (q : TriPermQuery p) →
      StateT (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p)) PMF (ZMod p) :=
    fun q π ↦ PMF.pure (triEvalPerm π.1 π.2.1 π.2.2 q, π)
  have hsim := OracleComp.run_interpret_simulation_of_invariant triAnswer ro
    triComplete TriPartialBijection triAnswer_preserve
    (fun q c hc ↦ by simpa [ro, PMF.map] using triAnswer_complete q c hc)
    program ([], [], [])
    ⟨RandomPermutation.isPartialBijection_nil,
      RandomPermutation.isPartialBijection_nil,
      RandomPermutation.isPartialBijection_nil⟩
  have hfst := congrArg (PMF.map Prod.fst) hsim
  rw [PMF.map_bind, PMF.map_bind] at hfst
  have hro (π : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p)) :
      ((OracleComp.interpret ro program).run π).map Prod.fst =
        OracleComp.interpret (fun q ↦ PMF.pure (triEvalPerm π.1 π.2.1 π.2.2 q)) program := by
    have h := congrArg (PMF.map Prod.fst) (OracleComp.run_interpret_readOnly
      (fun q (s : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p)) ↦
        PMF.pure (triEvalPerm s.1 s.2.1 s.2.2 q)) program π)
    simpa only [ro, PMF.pure_map, PMF.map_comp, show (fun x : β ↦ x) = id from rfl, PMF.map_id,
      Function.comp_def, PMF.monad_map_eq_map] using h
  have hL :
      ((OracleComp.interpret triAnswer program).run ([], [], [])).map Prod.fst =
        ((OracleComp.interpret triAnswer program).run ([], [], [])).bind fun x ↦
          PMF.map Prod.fst
            (match x with | (a, s') => PMF.map (fun π ↦ (a, π)) (triComplete s')) := by
    rw [PMF.map]
    refine congrArg _ (funext fun x ↦ ?_)
    rcases x with ⟨a, s'⟩
    rw [PMF.map_comp, PMF.map]
    exact (PMF.bind_const (triComplete s') (PMF.pure a)).symm
  have hR :
      (triComplete ([], [], [])).bind (fun π ↦ ((OracleComp.interpret ro program).run π).map
          Prod.fst) =
      (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₁ ↦
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σ₂ ↦
          (PMF.uniformOfFintype (Equiv.Perm (ZMod p))).bind fun σT ↦
            OracleComp.interpret (fun q ↦ PMF.pure (triEvalPerm σ₁ σ₂ σT q)) program := by
    simp_rw [hro]
    simp only [triComplete, RandomPermutation.complete_nil, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
  rw [← hR, ← hfst, hL]

/-! ### Univariate Polynomial Keyed Tables for the Symbolic Oracle -/

/-- A table mapping univariate polynomials over `ZMod p` to labels in `ZMod p`. -/
abbrev PolyTab (p : ℕ) : Type := List ((ZMod p)[X] × ZMod p)

/-- Three polynomial tables corresponding to $\mathbb{G}_1$, $\mathbb{G}_2$, $\mathbb{G}_T$. -/
abbrev TriTab (p : ℕ) : Type := PolyTab p × PolyTab p × PolyTab p

/-- Primitive table operation: forward lookup of a polynomial or inverse lookup of a label. -/
inductive PolyPrimOp (p : ℕ) where
  /-- Look up (or lazily assign) a label for polynomial `P`. -/
  | fwd (P : (ZMod p)[X])
  /-- Look up (or lazily assign a constant polynomial for) label `ℓ`. -/
  | inv (ℓ : ZMod p)

/-- Primitive query directed at one of the three polynomial tables. -/
abbrev TriPrim (p : ℕ) : Type := GroupTag × PolyPrimOp p

/-- Reply type of a single-table primitive query. -/
abbrev PolyPrimSpec (p : ℕ) : OracleSpec (PolyPrimOp p)
  | .fwd _ => ZMod p
  | .inv _ => (ZMod p)[X]

/-- Reply type of a triple-table primitive query. -/
abbrev TriPrimSpec (p : ℕ) : OracleSpec (TriPrim p) :=
  fun q ↦ PolyPrimSpec p q.2

/-- Classical association-list lookup for polynomial keys (avoiding `BEq` instance diamonds). -/
noncomputable def polyLookup {p : ℕ} : PolyTab p → (ZMod p)[X] → Option (ZMod p)
  | [], _ => none
  | (Q, ℓ) :: tab, P =>
      if @Decidable.decide (Q = P) (Classical.propDecidable _) then some ℓ else polyLookup tab P

private theorem polyLookup_eq_none_iff {p : ℕ} {tab : PolyTab p} {P : (ZMod p)[X]} :
    polyLookup tab P = none ↔ ∀ e ∈ tab, e.1 ≠ P := by
  induction tab with
  | nil => simp [polyLookup]
  | cons e tab ih =>
    rcases e with ⟨Q, ℓ⟩
    simp only [polyLookup, List.mem_cons, forall_eq_or_imp]
    by_cases hQP : Q = P
    · simp [hQP]
    · simp [hQP, ih]

private theorem mem_of_polyLookup_eq_some {p : ℕ} {tab : PolyTab p} {P : (ZMod p)[X]}
    {ℓ : ZMod p} (h : polyLookup tab P = some ℓ) : (P, ℓ) ∈ tab := by
  induction tab with
  | nil => simp [polyLookup] at h
  | cons e tab ih =>
    rcases e with ⟨Q, m⟩
    simp only [polyLookup] at h
    by_cases hQP : Q = P
    · subst hQP
      simp only [decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [hQP, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Evaluate each polynomial key in a table at `α` to obtain a lazy permutation cache. -/
@[expose] noncomputable def polyRep {p : ℕ} (α : ZMod p) (tab : PolyTab p) :
    RandomPermutation.Cache (ZMod p) :=
  tab.map fun e ↦ (e.1.eval α, e.2)

/-- Evaluate all three polynomial tables at `α`. -/
@[expose] noncomputable def triRep {p : ℕ} (α : ZMod p) (tt : TriTab p) : TriCache p :=
  (polyRep α tt.1, polyRep α tt.2.1, polyRep α tt.2.2)

/-- Look up the polynomial key associated with label `ℓ`. -/
@[expose] noncomputable def polyKeyOf {p : ℕ} (tab : PolyTab p) (ℓ : ZMod p) :
    Option (ZMod p)[X] :=
  (tab.map Prod.swap).lookup ℓ

/-- A polynomial `P` clashes with `tab` at `α` if some distinct key in `tab` evaluates to
`P.eval α`. -/
@[expose] def PolyClash {p : ℕ} (α : ZMod p) (tab : PolyTab p) (P : (ZMod p)[X]) : Prop :=
  ∃ e ∈ tab, e.1 ≠ P ∧ e.1.eval α = P.eval α

/-- A polynomial table is consistent at `α` when all evaluated keys and all labels are
duplicate-free. -/
@[expose] def PolyConsistent {p : ℕ} (α : ZMod p) (tab : PolyTab p) : Prop :=
  (tab.map fun e ↦ e.1.eval α).Nodup ∧ (tab.map Prod.snd).Nodup

/-- All three polynomial tables are consistent at `α`. -/
@[expose] def TriConsistent {p : ℕ} (α : ZMod p) (tt : TriTab p) : Prop :=
  PolyConsistent α tt.1 ∧ PolyConsistent α tt.2.1 ∧ PolyConsistent α tt.2.2

/-- Image collision in at least one of the three polynomial tables at `α`. -/
@[expose] def TriHasImageCollision {p : ℕ} (α : ZMod p) (tt : TriTab p) : Prop :=
  HasImageCollision (eval α) tt.1 ∨
    HasImageCollision (eval α) tt.2.1 ∨
    HasImageCollision (eval α) tt.2.2

private theorem lookup_eq_none_iff' {β δ : Type} [BEq β] [LawfulBEq β] {l : List (β × δ)}
    {k : β} : l.lookup k = none ↔ ∀ e ∈ l, e.1 ≠ k := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_comm]

private theorem polyKeyOf_eq_none_iff {p : ℕ} {tab : PolyTab p} {ℓ : ZMod p} :
    polyKeyOf tab ℓ = none ↔ ℓ ∉ tab.map Prod.snd := by
  simp only [polyKeyOf, lookup_eq_none_iff', List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Prod.fst_swap, not_exists, not_and]

private theorem invLookup_polyRep {p : ℕ} (α : ZMod p) (tab : PolyTab p) (ℓ : ZMod p) :
    RandomPermutation.invLookup (polyRep α tab) ℓ = (polyKeyOf tab ℓ).map (eval α) := by
  unfold RandomPermutation.invLookup polyRep polyKeyOf
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨P, m⟩ := e
    simp only [List.map_cons, Prod.swap_prod_mk, List.lookup_cons]
    cases h : (ℓ == m) with
    | true => rfl
    | false => exact ih

private theorem lookup_polyRep_of_polyLookup {p : ℕ} {α : ZMod p} {tab : PolyTab p}
    (hval : (tab.map fun e ↦ e.1.eval α).Nodup) {P : (ZMod p)[X]} {ℓ : ZMod p}
    (h : polyLookup tab P = some ℓ) : (polyRep α tab).lookup (P.eval α) = some ℓ := by
  induction tab with
  | nil => simp [polyLookup] at h
  | cons e tab ih =>
    obtain ⟨P', m⟩ := e
    rw [List.map_cons, List.nodup_cons] at hval
    simp only [polyLookup] at h
    simp only [polyRep, List.map_cons, List.lookup_cons]
    rcases eq_or_ne P' P with rfl | hP
    · simp only [decide_true, ↓reduceIte, Option.some.injEq] at h
      simp [h]
    · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte] at h
      have hne : P.eval α ≠ P'.eval α := fun heq ↦
        hval.1 (heq ▸ List.mem_map.mpr ⟨(P, ℓ), mem_of_polyLookup_eq_some h, rfl⟩)
      simpa only [polyRep, beq_false_of_ne hne] using ih hval.2 h

section PolyTables

variable {p : ℕ} [NeZero p]

private def freshLabels (tab : PolyTab p) : Finset (ZMod p) :=
  Finset.univ.filter fun ℓ ↦ ℓ ∉ tab.map Prod.snd

private noncomputable def freshConsts (tab : PolyTab p) : Finset (ZMod p) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun b ↦ C b ∉ tab.map Prod.fst

private theorem mem_freshConsts_iff {tab : PolyTab p} {b : ZMod p} :
    b ∈ freshConsts tab ↔ C b ∉ tab.map Prod.fst := by
  simp [freshConsts]

private noncomputable def freshValues (α : ZMod p) (tab : PolyTab p) : Finset (ZMod p) :=
  Finset.univ.filter fun y ↦ y ∉ tab.map fun e ↦ e.1.eval α

private theorem mem_freshValues_iff {α : ZMod p} {tab : PolyTab p} {y : ZMod p} :
    y ∈ freshValues α tab ↔ y ∉ tab.map fun e ↦ e.1.eval α := by
  simp [freshValues]

private noncomputable def draw (s : Finset (ZMod p)) : PMF (ZMod p) :=
  if h : s.Nonempty then PMF.uniformOfFinset s h else PMF.uniformOfFintype (ZMod p)

private theorem draw_of_nonempty {s : Finset (ZMod p)} (h : s.Nonempty) :
    draw s = PMF.uniformOfFinset s h := by
  simp only [draw, h, ↓reduceDIte]

private theorem mem_of_mem_support_draw {s : Finset (ZMod p)} (h : s.Nonempty) {y : ZMod p}
    (hy : y ∈ (draw s).support) : y ∈ s := by
  rwa [draw_of_nonempty h, PMF.mem_support_uniformOfFinset_iff] at hy

private theorem exists_notMem_of_length_lt {l : List (ZMod p)} (h : l.length < p) :
    ∃ y, y ∉ l :=
  let ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := l.toFinset)
    (t := Finset.univ) ((List.toFinset_card_le l).trans_lt (by rwa [Finset.card_univ, ZMod.card]))
  ⟨y, fun hmem ↦ hy (List.mem_toFinset.mpr hmem)⟩

private theorem length_lt_of_notMem {l : List (ZMod p)} (hl : l.Nodup) {y : ZMod p}
    (hy : y ∉ l) : l.length < p := by
  have := (List.nodup_cons.mpr ⟨hy, hl⟩).length_le_card
  rw [ZMod.card, List.length_cons] at this
  omega

private theorem freshLabels_nonempty {tab : PolyTab p} (h : tab.length < p) :
    (freshLabels tab).Nonempty := by
  obtain ⟨y, hy⟩ := exists_notMem_of_length_lt (l := tab.map Prod.snd) (by simpa using h)
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

private theorem freshValues_nonempty (α : ZMod p) {tab : PolyTab p} (h : tab.length < p) :
    (freshValues α tab).Nonempty := by
  obtain ⟨y, hy⟩ :=
    exists_notMem_of_length_lt (l := tab.map fun e ↦ e.1.eval α) (by simpa using h)
  exact ⟨y, mem_freshValues_iff.mpr hy⟩

private theorem freshConsts_nonempty {tab : PolyTab p} (h : tab.length < p) :
    (freshConsts tab).Nonempty := by
  obtain ⟨b, hb⟩ :=
    exists_notMem_of_length_lt (l := tab.map fun e ↦ e.1.coeff 0) (by simpa using h)
  refine ⟨b, mem_freshConsts_iff.mpr fun hmem ↦ hb ?_⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  exact List.mem_map.mpr ⟨e, he, by rw [heq, coeff_C_zero]⟩

private theorem freshValues_subset_freshConsts (α : ZMod p) (tab : PolyTab p) :
    freshValues α tab ⊆ freshConsts tab := by
  intro y hy
  rw [mem_freshValues_iff] at hy
  rw [mem_freshConsts_iff]
  intro hmem
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  exact hy (List.mem_map.mpr ⟨e, he, by rw [heq, eval_C]⟩)

private theorem polyClash_iff_notMem_freshValues {α : ZMod p} {tab : PolyTab p} {b : ZMod p}
    (hb : b ∈ freshConsts tab) : PolyClash α tab (C b) ↔ b ∉ freshValues α tab := by
  rw [mem_freshConsts_iff] at hb
  rw [mem_freshValues_iff, not_not]
  constructor
  · rintro ⟨e, he, -, heq⟩
    exact List.mem_map.mpr ⟨e, he, by rw [heq, eval_C]⟩
  · intro hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    refine ⟨e, he, fun hK ↦ hb (List.mem_map.mpr ⟨e, he, hK⟩), by rw [heq, eval_C]⟩

private theorem unusedRange_polyRep (α : ZMod p) (tab : PolyTab p) :
    RandomPermutation.unusedRange (polyRep α tab) = freshLabels tab := by
  ext y
  simp only [RandomPermutation.unusedRange, freshLabels, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.invLookup_eq_none_iff, polyRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

private theorem unusedDomain_polyRep (α : ZMod p) (tab : PolyTab p) :
    RandomPermutation.unusedDomain (polyRep α tab) = freshValues α tab := by
  ext y
  rw [mem_freshValues_iff]
  simp only [RandomPermutation.unusedDomain, Finset.mem_filter, Finset.mem_univ,
    true_and, RandomPermutation.lookup_eq_none_iff, polyRep, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]

private theorem answer_forward_of_some {c : RandomPermutation.Cache (ZMod p)} {y z : ZMod p}
    (h : c.lookup y = some z) :
    RandomPermutation.answer (.forward y) c = PMF.pure (z, c) := by
  simp only [RandomPermutation.answer, h]

private theorem answer_forward_of_none {c : RandomPermutation.Cache (ZMod p)} {y : ZMod p}
    (h : c.lookup y = none) :
    RandomPermutation.answer (.forward y) c =
      (draw (RandomPermutation.unusedRange c)).map fun z ↦ (z, (y, z) :: c) := by
  simp only [RandomPermutation.answer, h, draw]
  split_ifs <;> rfl

private theorem answer_inverse_of_some {c : RandomPermutation.Cache (ZMod p)} {y z : ZMod p}
    (h : RandomPermutation.invLookup c z = some y) :
    RandomPermutation.answer (.inverse z) c = PMF.pure (y, c) := by
  simp only [RandomPermutation.answer, h]

private theorem answer_inverse_of_none {c : RandomPermutation.Cache (ZMod p)} {z : ZMod p}
    (h : RandomPermutation.invLookup c z = none) :
    RandomPermutation.answer (.inverse z) c =
      (draw (RandomPermutation.unusedDomain c)).map fun y ↦ (y, (y, z) :: c) := by
  simp only [RandomPermutation.answer, h, draw]
  split_ifs <;> rfl

private noncomputable def isPolyClash (α : ZMod p) (tab : PolyTab p) (P : (ZMod p)[X]) : Bool :=
  @Decidable.decide (PolyClash α tab P) (Classical.propDecidable _)

omit [NeZero p] in
private theorem isPolyClash_eq_true_iff {α : ZMod p} {tab : PolyTab p} {P : (ZMod p)[X]} :
    isPolyClash α tab P = true ↔ PolyClash α tab P := by
  simp [isPolyClash]

omit [NeZero p] in
private theorem isPolyClash_eq_false_iff {α : ZMod p} {tab : PolyTab p} {P : (ZMod p)[X]} :
    isPolyClash α tab P = false ↔ ¬ PolyClash α tab P := by
  simp [isPolyClash]

/-- Single-table flagged symbolic step. -/
noncomputable def symStep1 (α : ZMod p) :
    (op : PolyPrimOp p) → PolyTab p → PMF (PolyPrimSpec p op × (PolyTab p × Bool))
  | .fwd P, tab =>
    match polyLookup tab P with
    | some ℓ => PMF.pure (ℓ, tab, false)
    | none => (draw (freshLabels tab)).map fun ℓ ↦
        (ℓ, (P, ℓ) :: tab, ((polyRep α tab).lookup (P.eval α)).isSome)
  | .inv ℓ, tab =>
    match polyKeyOf tab ℓ with
    | some P => PMF.pure (P, tab, false)
    | none => (draw (freshConsts tab)).map fun b ↦
        (C b, (C b, ℓ) :: tab, isPolyClash α tab (C b))

/-- Single-table flagged real step simulating a lazy permutation at `α`. -/
noncomputable def realStep1 (α : ZMod p) :
    (op : PolyPrimOp p) → PolyTab p → PMF (PolyPrimSpec p op × (PolyTab p × Bool))
  | .fwd P, tab =>
    match polyLookup tab P with
    | some ℓ => PMF.pure (ℓ, tab, false)
    | none =>
      match (polyRep α tab).lookup (P.eval α) with
      | some ℓ => PMF.pure (ℓ, tab, true)
      | none => (draw (freshLabels tab)).map fun ℓ ↦ (ℓ, (P, ℓ) :: tab, false)
  | .inv ℓ, tab =>
    match polyKeyOf tab ℓ with
    | some P => PMF.pure (P, tab, false)
    | none => (draw (freshConsts tab)).bind fun b ↦
        if isPolyClash α tab (C b) then
          (draw (freshValues α tab)).map fun b' ↦ (C b', (C b', ℓ) :: tab, true)
        else PMF.pure (C b, (C b, ℓ) :: tab, false)

/-- Single-table unflagged symbolic oracle (independent of `α`). -/
noncomputable def symOracle1 : (op : PolyPrimOp p) → StateT (PolyTab p) PMF (PolyPrimSpec p op)
  | .fwd P => fun tab ↦
    match polyLookup tab P with
    | some ℓ => PMF.pure (ℓ, tab)
    | none => (draw (freshLabels tab)).map fun ℓ ↦ (ℓ, (P, ℓ) :: tab)
  | .inv ℓ => fun tab ↦
    match polyKeyOf tab ℓ with
    | some P => PMF.pure (P, tab)
    | none => (draw (freshConsts tab)).map fun b ↦ (C b, (C b, ℓ) :: tab)

private theorem realStep1_fwd_map {α : ZMod p} {tab : PolyTab p}
    (hval : (tab.map fun e ↦ e.1.eval α).Nodup) (P : (ZMod p)[X]) :
    (realStep1 α (.fwd P) tab).map (fun y ↦ (y.1, polyRep α y.2.1)) =
      RandomPermutation.answer (.forward (P.eval α)) (polyRep α tab) := by
  dsimp only [realStep1]
  rcases h₁ : polyLookup tab P with _ | ℓ
  · rcases h₂ : (polyRep α tab).lookup (P.eval α) with _ | ℓ
    · simp only [PMF.map_comp, answer_forward_of_none h₂, unusedRange_polyRep]
      rfl
    · simp only [PMF.pure_map, answer_forward_of_some h₂]
  · simp only [PMF.pure_map, answer_forward_of_some (lookup_polyRep_of_polyLookup hval h₁)]

private theorem realStep1_inv_map {α : ZMod p} {tab : PolyTab p}
    (hcon : PolyConsistent α tab) (ℓ : ZMod p) :
    (realStep1 α (.inv ℓ) tab).map (fun y ↦ (y.1.eval α, polyRep α y.2.1)) =
      RandomPermutation.answer (.inverse ℓ) (polyRep α tab) := by
  dsimp only [realStep1]
  rcases h : polyKeyOf tab ℓ with _ | P
  · have hinv : RandomPermutation.invLookup (polyRep α tab) ℓ = none := by
      rw [invLookup_polyRep, h]; rfl
    have hlen : tab.length < p := by
      simpa using length_lt_of_notMem hcon.2 (polyKeyOf_eq_none_iff.mp h)
    have hc := freshConsts_nonempty hlen
    have hv := freshValues_nonempty α hlen
    conv_rhs =>
      rw [answer_inverse_of_none hinv, unusedDomain_polyRep, draw_of_nonempty hv,
        ← PMF.unifOn_rehash_eq (freshValues_subset_freshConsts α tab) hc hv, PMF.map_bind]
    simp only [draw_of_nonempty hc, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun b hb ↦ ?_
    rw [PMF.mem_support_uniformOfFinset_iff] at hb
    by_cases hcl : PolyClash α tab (C b)
    · have hbv : b ∉ freshValues α tab := (polyClash_iff_notMem_freshValues hb).mp hcl
      simp only [isPolyClash_eq_true_iff.mpr hcl, ↓reduceIte, ite_eq_right hbv]
      rw [draw_of_nonempty hv, PMF.map_comp]
      congr 1
      funext b'
      simp [polyRep, eval_C]
    · have hbv : b ∈ freshValues α tab :=
        not_not.mp (mt (polyClash_iff_notMem_freshValues hb).mpr hcl)
      simp only [isPolyClash_eq_false_iff.mpr hcl, Bool.false_eq_true, ↓reduceIte,
        ite_eq_left hbv, PMF.pure_map]
      simp [polyRep, eval_C]
  · have hinv : RandomPermutation.invLookup (polyRep α tab) ℓ = some (P.eval α) := by
      rw [invLookup_polyRep, h]; rfl
    simp only [PMF.pure_map, answer_inverse_of_some hinv]

private theorem consistent_of_mem_support_realStep1 {α : ZMod p} {tab : PolyTab p}
    (hcon : PolyConsistent α tab) (op : PolyPrimOp p) {y : PolyPrimSpec p op × (PolyTab p × Bool)}
    (hy : y ∈ (realStep1 α op tab).support) : PolyConsistent α y.2.1 := by
  cases op with
  | fwd P =>
    dsimp only [realStep1] at hy
    rcases h₁ : polyLookup tab P with _ | ℓ
    · rw [h₁] at hy
      rcases h₂ : (polyRep α tab).lookup (P.eval α) with _ | ℓ
      · rw [h₂] at hy
        simp only [PMF.mem_support_map_iff] at hy
        obtain ⟨ℓ, hℓ, rfl⟩ := hy
        have hP : P.eval α ∉ tab.map fun e ↦ e.1.eval α := by
          intro hmem
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
          exact lookup_eq_none_iff'.mp h₂ (e.1.eval α, e.2)
            (List.mem_map.mpr ⟨e, he, rfl⟩) heq
        have hlen : tab.length < p := by simpa using length_lt_of_notMem hcon.1 hP
        have hℓ' := mem_of_mem_support_draw (freshLabels_nonempty hlen) hℓ
        simp only [freshLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ'
        exact ⟨List.nodup_cons.mpr ⟨hP, hcon.1⟩, List.nodup_cons.mpr ⟨hℓ', hcon.2⟩⟩
      · rw [h₂, PMF.mem_support_pure_iff] at hy
        exact hy.symm ▸ hcon
    · rw [h₁, PMF.mem_support_pure_iff] at hy
      exact hy.symm ▸ hcon
  | inv ℓ =>
    dsimp only [realStep1] at hy
    rcases h : polyKeyOf tab ℓ with _ | P
    · rw [h] at hy
      have hℓ : ℓ ∉ tab.map Prod.snd := polyKeyOf_eq_none_iff.mp h
      have hlen : tab.length < p := by simpa using length_lt_of_notMem hcon.2 hℓ
      simp only [PMF.mem_support_bind_iff] at hy
      obtain ⟨b, hb, hy⟩ := hy
      have hb' := mem_of_mem_support_draw (freshConsts_nonempty hlen) hb
      obtain ⟨b₀, _, rfl, hv⟩ : ∃ b₀ flag, y = (C b₀, (C b₀, ℓ) :: tab, flag) ∧
          b₀ ∈ freshValues α tab := by
        by_cases hcl : PolyClash α tab (C b)
        · simp only [isPolyClash_eq_true_iff.mpr hcl, ↓reduceIte, PMF.mem_support_map_iff] at hy
          obtain ⟨b', hb'', rfl⟩ := hy
          exact ⟨b', true, rfl, mem_of_mem_support_draw (freshValues_nonempty α hlen) hb''⟩
        · simp only [isPolyClash_eq_false_iff.mpr hcl, Bool.false_eq_true, ↓reduceIte,
            PMF.mem_support_pure_iff] at hy
          subst hy
          exact ⟨b, false, rfl, not_not.mp (mt (polyClash_iff_notMem_freshValues hb').mpr hcl)⟩
      rw [mem_freshValues_iff] at hv
      exact ⟨List.nodup_cons.mpr ⟨by simpa [eval_C] using hv, hcon.1⟩,
        List.nodup_cons.mpr ⟨hℓ, hcon.2⟩⟩
    · rw [h, PMF.mem_support_pure_iff] at hy
      exact hy.symm ▸ hcon

private theorem apply_eq_zero_of_flag {β σ : Type} {μ : PMF (β × (σ × Bool))}
    (hμ : ∀ y ∈ μ.support, y.2.2 = true) (a : β) (s' : σ) :
    μ (a, (s', false)) = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ by simpa using hμ _ hmem

private theorem realStep1_agree (α : ZMod p) (op : PolyPrimOp p) (tab : PolyTab p)
    (a : PolyPrimSpec p op) (tab' : PolyTab p) :
    realStep1 α op tab (a, (tab', false)) = symStep1 α op tab (a, (tab', false)) := by
  cases op with
  | fwd P =>
    dsimp only [realStep1, symStep1]
    rcases h₁ : polyLookup tab P with _ | ℓ
    · rcases h₂ : (polyRep α tab).lookup (P.eval α) with _ | ℓ
      · simp only [Option.isSome_none]
      · simp only [Option.isSome_some]
        rw [apply_eq_zero_of_flag (by simp) a tab', apply_eq_zero_of_flag (by simp) a tab']
    · rfl
  | inv ℓ =>
    dsimp only [realStep1, symStep1]
    rcases h : polyKeyOf tab ℓ with _ | P
    · rw [PMF.bind_apply, ← PMF.bind_pure_comp _ (draw (freshConsts tab)), PMF.bind_apply]
      refine tsum_congr fun b ↦ congrArg _ ?_
      by_cases hcl : PolyClash α tab (C b)
      · simp only [isPolyClash_eq_true_iff.mpr hcl, ↓reduceIte, Function.comp_apply]
        rw [apply_eq_zero_of_flag (by simp) a tab', apply_eq_zero_of_flag (by simp) a tab']
      · simp only [isPolyClash_eq_false_iff.mpr hcl, Bool.false_eq_true, ↓reduceIte,
          Function.comp_apply]
    · rfl

private theorem symStep1_map_fst (α : ZMod p) (op : PolyPrimOp p) (tab : PolyTab p) :
    (symStep1 α op tab).map (Prod.map id Prod.fst) = symOracle1 op tab := by
  cases op with
  | fwd P =>
    dsimp only [symStep1, symOracle1]
    cases polyLookup tab P <;> simp [PMF.map_comp, Function.comp_def]
  | inv ℓ =>
    dsimp only [symStep1, symOracle1]
    cases polyKeyOf tab ℓ <;> simp [PMF.map_comp, Function.comp_def]

private theorem symStep1_support {α : ZMod p} {tab : PolyTab p} (op : PolyPrimOp p)
    {y : PolyPrimSpec p op × (PolyTab p × Bool)} (hy : y ∈ (symStep1 α op tab).support) :
    (∀ e ∈ tab, e ∈ y.2.1) ∧ (y.2.2 = true → HasImageCollision (eval α) y.2.1) := by
  cases op with
  | fwd P =>
    dsimp only [symStep1] at hy
    rcases h₁ : polyLookup tab P with _ | ℓ
    · rw [h₁, PMF.mem_support_map_iff] at hy
      obtain ⟨ℓ, -, rfl⟩ := hy
      refine ⟨fun e he ↦ List.mem_cons_of_mem _ he, fun hflag ↦ ?_⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hflag
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (RandomPermutation.mem_of_lookup_eq_some hm)
      simp only [Prod.mk.injEq] at heq
      exact ⟨e, List.mem_cons_of_mem _ he, (P, ℓ), List.mem_cons_self,
        polyLookup_eq_none_iff.mp h₁ e he, heq.1⟩
    · rw [h₁, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨fun e he ↦ he, fun h ↦ absurd h (by simp)⟩
  | inv ℓ =>
    dsimp only [symStep1] at hy
    rcases h : polyKeyOf tab ℓ with _ | P
    · rw [h, PMF.mem_support_map_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      refine ⟨fun e he ↦ List.mem_cons_of_mem _ he, fun hflag ↦ ?_⟩
      obtain ⟨e, he, hne, heq⟩ := isPolyClash_eq_true_iff.mp hflag
      exact ⟨e, List.mem_cons_of_mem _ he, (C b, ℓ), List.mem_cons_self, hne, heq⟩
    · rw [h, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨fun e he ↦ he, fun h ↦ absurd h (by simp)⟩

/-- Support characterization for `symOracle1`: adds at most one entry, and new keys are either
queried polynomials (for `.fwd`) or fresh constants `C b` (for `.inv`). -/
theorem symOracle1_support (op : PolyPrimOp p) (tab : PolyTab p)
    (a : PolyPrimSpec p op) (tab' : PolyTab p) (h : (a, tab') ∈ (symOracle1 op tab).support) :
    tab'.length ≤ tab.length + 1 ∧
      (∀ e ∈ tab', e ∈ tab ∨
        (∃ P ℓ, op = .fwd P ∧ e = (P, ℓ)) ∨ (∃ b ℓ, e = (C b, ℓ))) := by
  cases op with
  | fwd P =>
    dsimp only [symOracle1] at h
    rcases h₁ : polyLookup tab P with _ | ℓ
    · rw [h₁, PMF.mem_support_map_iff] at h
      obtain ⟨ℓ, -, hEq⟩ := h
      injection hEq with _ htab
      subst htab
      refine ⟨le_rfl, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (Or.inl ⟨P, ℓ, rfl, rfl⟩)
      · exact Or.inl he'
    · rw [h₁, PMF.mem_support_pure_iff] at h
      injection h with _ htab
      subst htab
      exact ⟨Nat.le_succ _, fun e he ↦ Or.inl he⟩
  | inv ℓ =>
    dsimp only [symOracle1] at h
    rcases h₂ : polyKeyOf tab ℓ with _ | P
    · rw [h₂, PMF.mem_support_map_iff] at h
      obtain ⟨b, -, hEq⟩ := h
      injection hEq with _ htab
      subst htab
      refine ⟨le_rfl, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (Or.inr ⟨b, ℓ, rfl⟩)
      · exact Or.inl he'
    · rw [h₂, PMF.mem_support_pure_iff] at h
      injection h with _ htab
      subst htab
      exact ⟨Nat.le_succ _, fun e he ↦ Or.inl he⟩

private theorem mem_of_lookup_eq_some' {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    rcases e with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [beq_iff_eq.mp hk]
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The polynomial returned by `symOracle1 (.inv ℓ)` always belongs to the updated table `tab'`. -/
theorem symOracle1_inv_mem_fst (ℓ : ZMod p) (tab : PolyTab p) (P : (ZMod p)[X]) (tab' : PolyTab p)
    (h : (P, tab') ∈ (symOracle1 (.inv ℓ) tab).support) :
    ∃ m, (P, m) ∈ tab' := by
  dsimp only [symOracle1] at h
  rcases h₂ : polyKeyOf tab ℓ with _ | P₀
  · rw [h₂, PMF.mem_support_map_iff] at h
    obtain ⟨b, -, hEq⟩ := h
    injection hEq with hP htab
    subst hP; subst htab
    exact ⟨ℓ, List.mem_cons_self⟩
  · rw [h₂, PMF.mem_support_pure_iff] at h
    injection h with hP htab
    subst hP; subst htab
    unfold polyKeyOf at h₂
    have hmem := mem_of_lookup_eq_some' h₂
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
    rcases e with ⟨Q, m⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨m, he⟩

/-! ### Triple-Table Lifting (`triRealStep`, `triSymStep`, `triSymOracle`) -/

/-- Triple-table flagged symbolic step. -/
noncomputable def triSymStep (α : ZMod p) :
    (q : TriPrim p) → TriTab p → PMF (TriPrimSpec p q × (TriTab p × Bool))
  | (.g1, op), ⟨t₁, t₂, tT⟩ =>
      (symStep1 α op t₁).map fun ⟨a, t₁', b⟩ ↦ (a, ((t₁', t₂, tT), b))
  | (.g2, op), ⟨t₁, t₂, tT⟩ =>
      (symStep1 α op t₂).map fun ⟨a, t₂', b⟩ ↦ (a, ((t₁, t₂', tT), b))
  | (.gT, op), ⟨t₁, t₂, tT⟩ =>
      (symStep1 α op tT).map fun ⟨a, tT', b⟩ ↦ (a, ((t₁, t₂, tT'), b))

/-- Triple-table flagged real step simulating three independent lazy permutations. -/
noncomputable def triRealStep (α : ZMod p) :
    (q : TriPrim p) → TriTab p → PMF (TriPrimSpec p q × (TriTab p × Bool))
  | (.g1, op), ⟨t₁, t₂, tT⟩ =>
      (realStep1 α op t₁).map fun ⟨a, t₁', b⟩ ↦ (a, ((t₁', t₂, tT), b))
  | (.g2, op), ⟨t₁, t₂, tT⟩ =>
      (realStep1 α op t₂).map fun ⟨a, t₂', b⟩ ↦ (a, ((t₁, t₂', tT), b))
  | (.gT, op), ⟨t₁, t₂, tT⟩ =>
      (realStep1 α op tT).map fun ⟨a, tT', b⟩ ↦ (a, ((t₁, t₂, tT'), b))

/-- Triple-table unflagged symbolic oracle (independent of `α`). -/
noncomputable def triSymOracle : (q : TriPrim p) → StateT (TriTab p) PMF (TriPrimSpec p q)
  | (.g1, op) => fun ⟨t₁, t₂, tT⟩ ↦
      (symOracle1 op t₁).map fun ⟨a, t₁'⟩ ↦ (a, (t₁', t₂, tT))
  | (.g2, op) => fun ⟨t₁, t₂, tT⟩ ↦
      (symOracle1 op t₂).map fun ⟨a, t₂'⟩ ↦ (a, (t₁, t₂', tT))
  | (.gT, op) => fun ⟨t₁, t₂, tT⟩ ↦
      (symOracle1 op tT).map fun ⟨a, tT'⟩ ↦ (a, (t₁, t₂, tT'))

/-- Unfolding lemma for `triSymOracle` on group $\mathbb{G}_1$. -/
theorem triSymOracle_g1 (op : PolyPrimOp p) (t₁ t₂ tT : PolyTab p) :
    triSymOracle (.g1, op) (t₁, t₂, tT) =
      (symOracle1 op t₁).map fun ⟨a, t₁'⟩ ↦ (a, (t₁', t₂, tT)) := by
  rfl

/-- Unfolding lemma for `triSymOracle` on group $\mathbb{G}_2$. -/
theorem triSymOracle_g2 (op : PolyPrimOp p) (t₁ t₂ tT : PolyTab p) :
    triSymOracle (.g2, op) (t₁, t₂, tT) =
      (symOracle1 op t₂).map fun ⟨a, t₂'⟩ ↦ (a, (t₁, t₂', tT)) := by
  rfl

/-- Unfolding lemma for `triSymOracle` on target group $\mathbb{G}_T$. -/
theorem triSymOracle_gT (op : PolyPrimOp p) (t₁ t₂ tT : PolyTab p) :
    triSymOracle (.gT, op) (t₁, t₂, tT) =
      (symOracle1 op tT).map fun ⟨a, tT'⟩ ↦ (a, (t₁, t₂, tT')) := by
  rfl

/-- Total number of entries across all three polynomial tables. -/
@[expose] def triTabSize (tt : TriTab p) : ℕ :=
  tt.1.length + tt.2.1.length + tt.2.2.length

omit [NeZero p] in
/-- The empty triple polynomial table has size `0`. -/
theorem triTabSize_nil : triTabSize (p := p) ([], [], []) = 0 := rfl

/-- Real and symbolic triple-table steps give identical probabilities for lowered-flag
outcomes. -/
theorem triRealStep_agree (α : ZMod p) (q : TriPrim p) (tt : TriTab p)
    (a : TriPrimSpec p q) (tt' : TriTab p) :
    triRealStep α q tt (a, (tt', false)) = triSymStep α q tt (a, (tt', false)) := by
  rcases tt with ⟨t₁, t₂, tT⟩
  rcases tt' with ⟨t₁', t₂', tT'⟩
  rcases q with ⟨tag, op⟩
  cases tag with
  | g1 =>
    simp only [triRealStep, triSymStep, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    split_ifs with h
    · rcases x with ⟨a₀, t₀, b₀⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨rfl, -, -⟩, rfl⟩
      exact realStep1_agree α op t₁ a t₁'
    · rfl
  | g2 =>
    simp only [triRealStep, triSymStep, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    split_ifs with h
    · rcases x with ⟨a₀, t₀, b₀⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨-, rfl, -⟩, rfl⟩
      exact realStep1_agree α op t₂ a t₂'
    · rfl
  | gT =>
    simp only [triRealStep, triSymStep, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    split_ifs with h
    · rcases x with ⟨a₀, t₀, b₀⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨-, -, rfl⟩, rfl⟩
      exact realStep1_agree α op tT a tT'
    · rfl

/-- Dropping the flag from `triSymStep` recovers `triSymOracle`. -/
theorem triSymStep_map_fst (α : ZMod p) (q : TriPrim p) (tt : TriTab p) :
    (triSymStep α q tt).map (Prod.map id Prod.fst) = triSymOracle q tt := by
  rcases tt with ⟨t₁, t₂, tT⟩
  rcases q with ⟨tag, op⟩
  cases tag with
  | g1 =>
    simp only [triSymStep, triSymOracle, ← symStep1_map_fst α op t₁, PMF.map_comp]
    rfl
  | g2 =>
    simp only [triSymStep, triSymOracle, ← symStep1_map_fst α op t₂, PMF.map_comp]
    rfl
  | gT =>
    simp only [triSymStep, triSymOracle, ← symStep1_map_fst α op tT, PMF.map_comp]
    rfl

/-- A raised flag in `withBadFlag (triSymStep α)` implies an image collision in one of the
three polynomial tables at `α`. -/
theorem triSymFlag_preserve (α : ZMod p) (q : TriPrim p) (s : TriTab p × Bool)
    (hs : s.2 = true → TriHasImageCollision α s.1) (a : TriPrimSpec p q) (s' : TriTab p × Bool)
    (h : (a, s') ∈ (withBadFlag (triSymStep α) q s).support) :
    s'.2 = true → TriHasImageCollision α s'.1 := by
  rcases s with ⟨⟨t₁, t₂, tT⟩, b⟩
  simp only [withBadFlag, PMF.mem_support_map_iff, Prod.map, id, Prod.mk.injEq] at h
  obtain ⟨y, hy, -, rfl⟩ := h
  rcases q with ⟨tag, op⟩
  cases tag with
  | g1 =>
    simp only [triSymStep, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hsub, hflag⟩ := symStep1_support op hz
    intro hb
    rcases Bool.or_eq_true_iff.mp hb with hb₁ | hb₂
    · rcases hs hb₁ with h1 | h2 | hT
      · exact Or.inl (h1.mono hsub)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr hT)
    · exact Or.inl (hflag hb₂)
  | g2 =>
    simp only [triSymStep, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hsub, hflag⟩ := symStep1_support op hz
    intro hb
    rcases Bool.or_eq_true_iff.mp hb with hb₁ | hb₂
    · rcases hs hb₁ with h1 | h2 | hT
      · exact Or.inl h1
      · exact Or.inr (Or.inl (h2.mono hsub))
      · exact Or.inr (Or.inr hT)
    · exact Or.inr (Or.inl (hflag hb₂))
  | gT =>
    simp only [triSymStep, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hsub, hflag⟩ := symStep1_support op hz
    intro hb
    rcases Bool.or_eq_true_iff.mp hb with hb₁ | hb₂
    · rcases hs hb₁ with h1 | h2 | hT
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hT.mono hsub))
    · exact Or.inr (Or.inr (hflag hb₂))

/-- The real flagged handler preserves `TriConsistent α`. -/
theorem triConsistent_of_mem_support_withBadFlag {α : ZMod p} {s : TriTab p × Bool}
    (hs : TriConsistent α s.1) (q : TriPrim p) {y : TriPrimSpec p q × (TriTab p × Bool)}
    (h : y ∈ (withBadFlag (triRealStep α) q s).support) : TriConsistent α y.2.1 := by
  rcases s with ⟨⟨t₁, t₂, tT⟩, b⟩
  simp only [withBadFlag, PMF.mem_support_map_iff] at h
  obtain ⟨z, hz, rfl⟩ := h
  rcases q with ⟨tag, op⟩
  cases tag with
  | g1 =>
    simp only [triRealStep, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨consistent_of_mem_support_realStep1 hs.1 op hw, hs.2.1, hs.2.2⟩
  | g2 =>
    simp only [triRealStep, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨hs.1, consistent_of_mem_support_realStep1 hs.2.1 op hw, hs.2.2⟩
  | gT =>
    simp only [triRealStep, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨hs.1, hs.2.1, consistent_of_mem_support_realStep1 hs.2.2 op hw⟩

/-- Forward primitive step under `withBadFlag (triRealStep α)` projects to `triAnswer`. -/
theorem triRealFl_fwd_map {α : ZMod p} {s : TriTab p × Bool} (hs : TriConsistent α s.1)
    (tag : GroupTag) (P : (ZMod p)[X]) :
    ((withBadFlag (triRealStep α) (tag, .fwd P)).run s).map (fun y ↦ (y.1, triRep α y.2.1)) =
      (triAnswer (tag, .forward (P.eval α))).run (triRep α s.1) := by
  rcases s with ⟨⟨t₁, t₂, tT⟩, b⟩
  cases tag with
  | g1 =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_fwd_map hs.1.1 P, PMF.map_comp]
    rfl
  | g2 =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_fwd_map hs.2.1.1 P, PMF.map_comp]
    rfl
  | gT =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_fwd_map hs.2.2.1 P, PMF.map_comp]
    rfl

/-- Inverse primitive step under `withBadFlag (triRealStep α)` projects to `triAnswer`. -/
theorem triRealFl_inv_map {α : ZMod p} {s : TriTab p × Bool} (hs : TriConsistent α s.1)
    (tag : GroupTag) (ℓ : ZMod p) :
    ((withBadFlag (triRealStep α) (tag, .inv ℓ)).run s).map
        (fun y ↦ (y.1.eval α, triRep α y.2.1)) =
      (triAnswer (tag, .inverse ℓ)).run (triRep α s.1) := by
  rcases s with ⟨⟨t₁, t₂, tT⟩, b⟩
  cases tag with
  | g1 =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_inv_map hs.1 ℓ, PMF.map_comp]
    rfl
  | g2 =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_inv_map hs.2.1 ℓ, PMF.map_comp]
    rfl
  | gT =>
    simp only [StateT.run, withBadFlag, triRealStep, triAnswer, triRep, PMF.map_comp,
      Function.comp_def]
    rw [← realStep1_inv_map hs.2.2 ℓ, PMF.map_comp]
    rfl

/-- Each `triSymOracle` step increases `triTabSize` by at most `1`. -/
theorem triTabSize_le_of_mem_support_triSymOracle (q : TriPrim p) (tt : TriTab p)
    (a : TriPrimSpec p q) (tt' : TriTab p) (h : (a, tt') ∈ (triSymOracle q tt).support) :
    triTabSize tt' ≤ triTabSize tt + 1 := by
  rcases tt with ⟨t₁, t₂, tT⟩
  rcases q with ⟨tag, op⟩
  cases tag with
  | g1 =>
    simp only [triSymOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a₀, t₁'⟩, hw, rfl, rfl⟩ := h
    have hlen := (symOracle1_support op t₁ a₀ t₁' hw).1
    dsimp only [triTabSize]; omega
  | g2 =>
    simp only [triSymOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a₀, t₂'⟩, hw, rfl, rfl⟩ := h
    have hlen := (symOracle1_support op t₂ a₀ t₂' hw).1
    dsimp only [triTabSize]; omega
  | gT =>
    simp only [triSymOracle, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a₀, tT'⟩, hw, rfl, rfl⟩ := h
    have hlen := (symOracle1_support op tT a₀ tT' hw).1
    dsimp only [triTabSize]; omega

/-! ### Polynomial Root & Symbolic Table Collision Bounds -/

/-- Over `ZMod p` for prime `p`, a nonzero polynomial of degree at most `D` vanishes on at
most `D` points of `ZMod p`. -/
theorem card_filter_poly_eval_zero_le (hp : p.Prime) {P : (ZMod p)[X]}
    (hP : P ≠ 0) {D : ℕ} (hdeg : P.natDegree ≤ D) :
    (Finset.univ.filter fun α : ZMod p ↦ P.eval α = 0).card ≤ D := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : (Finset.univ.filter fun α : ZMod p ↦ P.eval α = 0) ⊆ P.roots.toFinset := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hα)
  calc (Finset.univ.filter fun α : ZMod p ↦ P.eval α = 0).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ D := hdeg

/-- Two distinct polynomials over `ZMod p` (with `p` prime) of degree at most `D` agree at a
uniform point `α` with probability at most `D / p`. -/
theorem toOuterMeasure_uniform_poly_eq_le (hp : p.Prime) {P Q : (ZMod p)[X]}
    (hne : P ≠ Q) {D : ℕ} (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α : ZMod p | P.eval α = Q.eval α} ≤
      (D : ℝ≥0∞) / p := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, ZMod.card, ← div_eq_mul_inv]
  have hcard :
      (Finset.univ.filter fun α : ZMod p ↦ α ∈ {α : ZMod p | P.eval α = Q.eval α}).card ≤ D := by
    have hsub :
        (Finset.univ.filter fun α : ZMod p ↦ α ∈ {α : ZMod p | P.eval α = Q.eval α}) =
          Finset.univ.filter fun α : ZMod p ↦ (P - Q).eval α = 0 := by
      ext α
      simp [sub_eq_zero]
    rw [hsub]
    exact card_filter_poly_eval_zero_le hp (sub_ne_zero.mpr hne)
      ((Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ))
  gcongr

private theorem toOuterMeasure_poly_pairs_le (hp : p.Prime) {D : ℕ}
    (s : Finset (ZMod p)[X]) (hs : ∀ P ∈ s, P.natDegree ≤ D) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure
        {α : ZMod p | ∃ P ∈ s, ∃ Q ∈ s, P ≠ Q ∧ P.eval α = Q.eval α} ≤
      ((s.card.choose 2 * D : ℕ) : ℝ≥0∞) / p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert P s hP ih =>
    have hPs : P.natDegree ≤ D := hs P (Finset.mem_insert_self P s)
    have hss : ∀ Q ∈ s, Q.natDegree ≤ D := fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ)
    have hc : (((insert P s).card.choose 2 * D : ℕ) : ℝ≥0∞) / p =
        ((s.card.choose 2 * D : ℕ) : ℝ≥0∞) / p + ((s.card * D : ℕ) : ℝ≥0∞) / p := by
      rw [Finset.card_insert_of_notMem hP, Nat.choose_succ_succ', Nat.choose_one_right,
        add_mul, ← ENNReal.add_div, Nat.cast_add, add_comm]
    rw [hc]
    have hsub :
        {α : ZMod p | ∃ a ∈ insert P s, ∃ b ∈ insert P s, a ≠ b ∧ a.eval α = b.eval α} ⊆
        {α | ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a.eval α = b.eval α} ∪
          ⋃ Q ∈ s, {α | P.eval α = Q.eval α} := by
      intro α hα
      simp only [Set.mem_ofPred_eq, Finset.mem_insert] at hα
      obtain ⟨a, ha, b, hb, hab, heq⟩ := hα
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inr ⟨b, hb, heq⟩
      · exact Or.inr ⟨a, ha, heq.symm⟩
      · exact Or.inl ⟨a, ha, b, hb, hab, heq⟩
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (ih hss) ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)))
    calc ∑ Q ∈ s, (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α | P.eval α = Q.eval α}
        ≤ ∑ _Q ∈ s, (D : ℝ≥0∞) / p := Finset.sum_le_sum fun Q hQ ↦
          toOuterMeasure_uniform_poly_eq_le hp (fun h : P = Q ↦ hP (h ▸ hQ)) hPs (hss Q hQ)
      _ = ((s.card * D : ℕ) : ℝ≥0∞) / p := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]

/-- Image collision probability for a single polynomial table with degree bound `D`. -/
theorem toOuterMeasure_polyTab_collides_le (hp : p.Prime) {D : ℕ}
    (tab : PolyTab p) (htab : ∀ e ∈ tab, e.1.natDegree ≤ D) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α : ZMod p | HasImageCollision (eval α) tab} ≤
      ((tab.length.choose 2 * D : ℕ) : ℝ≥0∞) / p := by
  classical
  let s := (tab.map Prod.fst).toFinset
  have hs : ∀ P ∈ s, P.natDegree ≤ D := by
    intro P hP
    rw [List.mem_toFinset, List.mem_map] at hP
    obtain ⟨e, he, rfl⟩ := hP
    exact htab e he
  have hsub : {α : ZMod p | HasImageCollision (eval α) tab} ⊆
      {α : ZMod p | ∃ P ∈ s, ∃ Q ∈ s, P ≠ Q ∧ P.eval α = Q.eval α} := by
    intro α hα
    change ∃ P ∈ s, ∃ Q ∈ s, P ≠ Q ∧ P.eval α = Q.eval α
    simpa only [s, List.mem_toFinset] using (hasImageCollision_iff (eval α) tab).mp hα
  have hcard : s.card ≤ tab.length :=
    (List.toFinset_card_le (tab.map Prod.fst)).trans_eq (List.length_map _)
  refine (MeasureTheory.measure_mono hsub).trans ((toOuterMeasure_poly_pairs_le hp s hs).trans ?_)
  gcongr

private theorem choose_two_add_le (a b : ℕ) :
    a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := by
  have h (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have h2 : 2 * (a.choose 2 + b.choose 2) ≤ 2 * (a + b).choose 2 := by
    rw [mul_add, h, h, h]
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b => simp; nlinarith
  omega

/-- Image collision probability across all three polynomial tables when every polynomial has
degree at most `D`. -/
theorem toOuterMeasure_triCollides_le (hp : p.Prime) {D : ℕ} (tt : TriTab p)
    (h1 : ∀ e ∈ tt.1, e.1.natDegree ≤ D)
    (h2 : ∀ e ∈ tt.2.1, e.1.natDegree ≤ D)
    (hT : ∀ e ∈ tt.2.2, e.1.natDegree ≤ D) :
    (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α : ZMod p | TriHasImageCollision α tt} ≤
      (((triTabSize tt).choose 2 * D : ℕ) : ℝ≥0∞) / p := by
  have hsub :
      {α : ZMod p | TriHasImageCollision α tt} ⊆
        ({α | HasImageCollision (eval α) tt.1} ∪ {α | HasImageCollision (eval α) tt.2.1}) ∪
          {α | HasImageCollision (eval α) tt.2.2} := by
    intro α hα
    rcases hα with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hchoose :
      tt.1.length.choose 2 + tt.2.1.length.choose 2 + tt.2.2.length.choose 2 ≤
        (triTabSize tt).choose 2 :=
    (Nat.add_le_add_right (choose_two_add_le tt.1.length tt.2.1.length) _).trans
      (choose_two_add_le (tt.1.length + tt.2.1.length) tt.2.2.length)
  calc (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α | TriHasImageCollision α tt}
      ≤ (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α | HasImageCollision (eval α) tt.1} +
        (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α | HasImageCollision (eval α) tt.2.1} +
        (PMF.uniformOfFintype (ZMod p)).toOuterMeasure {α | HasImageCollision (eval α) tt.2.2} :=
        (MeasureTheory.measure_mono hsub).trans
          ((MeasureTheory.measure_union_le _ _).trans
            (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl))
    _ ≤ ((tt.1.length.choose 2 * D : ℕ) : ℝ≥0∞) / p +
        ((tt.2.1.length.choose 2 * D : ℕ) : ℝ≥0∞) / p +
        ((tt.2.2.length.choose 2 * D : ℕ) : ℝ≥0∞) / p :=
        add_le_add (add_le_add
          (toOuterMeasure_polyTab_collides_le hp tt.1 h1)
          (toOuterMeasure_polyTab_collides_le hp tt.2.1 h2))
          (toOuterMeasure_polyTab_collides_le hp tt.2.2 hT)
    _ = (((tt.1.length.choose 2 + tt.2.1.length.choose 2 + tt.2.2.length.choose 2) * D : ℕ) :
          ℝ≥0∞) / p := by
        rw [← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_add, ← Nat.cast_add,
          ← add_mul, ← add_mul]
    _ ≤ (((triTabSize tt).choose 2 * D : ℕ) : ℝ≥0∞) / p := by
        gcongr

end PolyTables

end Papers.arxiv_2302_01733

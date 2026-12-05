module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Endre Boros, Kazuhisa
   Makino, "Hypergraph Horn functions", arXiv:2301.05461, https://arxiv.org/abs/2301.05461.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.HypergraphHorn

/-!
# Hypergraph Horn Functions: Core Combinatorial Definitions

Paper-specific combinatorial definitions for *Hypergraph Horn Functions*
(`hypergraph_horn.tex`, `arXiv:2301.05461v1`), placed strictly
inside `Papers.arxiv_2301_05461`.
-/

public section

namespace Papers.arxiv_2301_05461

open BooleanFunction Finset

section Realizers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set $\mathcal{K}^{-1}(\mathcal{H})$ of definite Horn functions with minimal key set `H`. -/
@[expose] def keyRealizers (H : Finset (Finset V)) : Set (Finset V → Bool) :=
  {h | IsDefiniteHorn h ∧ minKeys h = H}

lemma keyRealizers_def (H : Finset (Finset V)) :
    keyRealizers H = {h | IsDefiniteHorn h ∧ minKeys h = H} := rfl

@[simp, grind =]
lemma mem_keyRealizers_iff {H : Finset (Finset V)} {h : Finset V → Bool} :
    h ∈ keyRealizers H ↔ IsDefiniteHorn h ∧ minKeys h = H := Iff.rfl

/-- The set $\mathcal{M}^{-1}(\mathcal{H})$ of definite Horn functions with maximal nontrivial true
sets equal to `H`. -/
@[expose] def modelRealizers (H : Finset (Finset V)) : Set (Finset V → Bool) :=
  {h | IsDefiniteHorn h ∧ maxNontrivialTrueSets h = H}

lemma modelRealizers_def (H : Finset (Finset V)) :
    modelRealizers H = {h | IsDefiniteHorn h ∧ maxNontrivialTrueSets h = H} := rfl

@[simp, grind =]
lemma mem_modelRealizers_iff {H : Finset (Finset V)} {h : Finset V → Bool} :
    h ∈ modelRealizers H ↔ IsDefiniteHorn h ∧ maxNontrivialTrueSets h = H := Iff.rfl

end Realizers

section CircuitAndGenerators

variable {V : Type*} [DecidableEq V]

/-- Matroid circuit axioms `\eqref{CC}`: `C` is a nonempty nontrivial Sperner hypergraph
(`C.Nonempty`, `∅ ∉ C`, antichain under inclusion) satisfying circuit elimination. -/
@[expose] def CircuitAxiomC (C : Finset (Finset V)) : Prop :=
  C.Nonempty ∧ ∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
    ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂, ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u

lemma circuitAxiomC_def (C : Finset (Finset V)) :
    CircuitAxiomC C =
      (C.Nonempty ∧ ∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂,
          ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u) := rfl

@[simp, grind =]
lemma circuitAxiomC_iff {C : Finset (Finset V)} :
    CircuitAxiomC C ↔
      C.Nonempty ∧ ∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂,
          ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u := Iff.rfl

/-- Matroid circuit axioms without nonemptiness (allowing the free matroid `∅`): `∅ ∉ C`,
`C` is an inclusion antichain, and circuit elimination `\eqref{CC}` holds. -/
@[expose] def IsMatroidCircuitFamily (C : Finset (Finset V)) : Prop :=
  ∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
    ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂, ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u

lemma isMatroidCircuitFamily_def (C : Finset (Finset V)) :
    IsMatroidCircuitFamily C =
      (∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂,
          ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u) := rfl

@[simp, grind =]
lemma isMatroidCircuitFamily_iff {C : Finset (Finset V)} :
    IsMatroidCircuitFamily C ↔
      ∅ ∉ C ∧ IsAntichain (· ⊆ ·) (C : Set (Finset V)) ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, C₁ ≠ C₂ → ∀ u ∈ C₁ ∩ C₂,
          ∃ C₃ ∈ C, C₃ ⊆ (C₁ ∪ C₂).erase u := Iff.rfl

/-- An implicate `c = (A, v)` of `h` is *circular* if `((A ∪ {v}) \ {u}, u)` is also an implicate
of `h` for every `u ∈ A`. -/
@[expose] def IsCircularHornImplicate (h : Finset V → Bool) (c : Finset V × V) : Prop :=
  IsHornImplicate h c ∧ ∀ u ∈ c.1, IsHornImplicate h ((insert c.2 c.1).erase u, u)

lemma isCircularHornImplicate_def (h : Finset V → Bool) (c : Finset V × V) :
    IsCircularHornImplicate h c =
      (IsHornImplicate h c ∧ ∀ u ∈ c.1, IsHornImplicate h ((insert c.2 c.1).erase u, u)) := rfl

@[simp, grind =]
lemma isCircularHornImplicate_iff {h : Finset V → Bool} {c : Finset V × V} :
    IsCircularHornImplicate h c ↔
      IsHornImplicate h c ∧ ∀ u ∈ c.1, IsHornImplicate h ((insert c.2 c.1).erase u, u) := Iff.rfl

/-- `G` is a *union generator* of `F` if `G ⊆ F` and `G.unionClosure = F`. -/
@[expose] def IsUnionGenerator (G F : Finset (Finset V)) : Prop :=
  G ⊆ F ∧ G.unionClosure = F

lemma isUnionGenerator_def (G F : Finset (Finset V)) :
    IsUnionGenerator G F = (G ⊆ F ∧ G.unionClosure = F) := rfl

@[simp, grind =]
lemma isUnionGenerator_iff {G F : Finset (Finset V)} :
    IsUnionGenerator G F ↔ G ⊆ F ∧ G.unionClosure = F := Iff.rfl

/-- `H` is a *minimal circular representation* of `h` if `evalHornCNF (circularCNF H) = h` and
no proper subfamily `H' ⊂ H` represents `h`. -/
@[expose] def IsMinimalCircularRep (H : Finset (Finset V)) (h : Finset V → Bool) : Prop :=
  evalHornCNF (circularCNF H) = h ∧ ∀ H' ⊂ H, evalHornCNF (circularCNF H') ≠ h

lemma isMinimalCircularRep_def (H : Finset (Finset V)) (h : Finset V → Bool) :
    IsMinimalCircularRep H h =
      (evalHornCNF (circularCNF H) = h ∧ ∀ H' ⊂ H, evalHornCNF (circularCNF H') ≠ h) := rfl

@[simp, grind =]
lemma isMinimalCircularRep_iff {H : Finset (Finset V)} {h : Finset V → Bool} :
    IsMinimalCircularRep H h ↔
      evalHornCNF (circularCNF H) = h ∧ ∀ H' ⊂ H, evalHornCNF (circularCNF H') ≠ h := Iff.rfl

/-- One-step potential implicate operator `\PP^1_\cK(S)`. -/
@[expose] def pisStep (K : Finset (Finset V)) (S : Finset V) : Finset V :=
  S.filter fun u ↦ ∀ J ∈ K, u ∈ J → ∃ J' ∈ K, J' ⊆ (S ∪ J).erase u

lemma pisStep_def (K : Finset (Finset V)) (S : Finset V) :
    pisStep K S = S.filter fun u ↦ ∀ J ∈ K, u ∈ J → ∃ J' ∈ K, J' ⊆ (S ∪ J).erase u := rfl

@[simp, grind =]
lemma mem_pisStep_iff {K : Finset (Finset V)} {S : Finset V} {u : V} :
    u ∈ pisStep K S ↔ u ∈ S ∧ ∀ J ∈ K, u ∈ J → ∃ J' ∈ K, J' ⊆ (S ∪ J).erase u := by
  simp [pisStep_def]

/-- Iterative algorithm `\PP_\cK(S)` computing the maximal potential implicate set in `S`. -/
@[expose] def algPIS (K : Finset (Finset V)) (S : Finset V) : Finset V :=
  (pisStep K)^[S.card] S

lemma algPIS_def (K : Finset (Finset V)) (S : Finset V) :
    algPIS K S = (pisStep K)^[S.card] S := rfl

end CircuitAndGenerators

section FintypeCombinators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *standard generator* $\mathcal{G}(f)$ of $\mathcal{I}(f)$. -/
@[expose] noncomputable def standardGenerator (f : Finset V → Bool) : Finset (Finset V) := by
  classical
  exact (implicateSets f).filter fun I ↦ ¬ ∃ S ⊆ (implicateSets f).erase I, S.sup id = I

lemma standardGenerator_def (f : Finset V → Bool)
    [DecidablePred fun I ↦ ¬ ∃ S ⊆ (implicateSets f).erase I, S.sup id = I] :
    standardGenerator f =
      (implicateSets f).filter fun I ↦ ¬ ∃ S ⊆ (implicateSets f).erase I, S.sup id = I := by
  ext I; simp [standardGenerator]

@[simp, grind =]
lemma mem_standardGenerator_iff {f : Finset V → Bool} {I : Finset V} :
    I ∈ standardGenerator f ↔
      I ∈ implicateSets f ∧ ¬ ∃ S ⊆ (implicateSets f).erase I, S.sup id = I := by
  classical simp [standardGenerator]

/-- The *implicate core* $\mathbb{I}_f(S)$ of $S \subseteq V$ for an arbitrary Boolean function
$f$. -/
@[expose] noncomputable def implicateCoreFun (f : Finset V → Bool) (S : Finset V) : Finset V :=
  ((implicateSets f).filter (· ⊆ S)).sup id

lemma implicateCoreFun_def (f : Finset V → Bool) (S : Finset V) :
    implicateCoreFun f S = ((implicateSets f).filter (· ⊆ S)).sup id := rfl

/-- The *upper closure* $\mathcal{K}^+$ of a hypergraph `K`. -/
@[expose] def hypergraphUpperClosure (K : Finset (Finset V)) : Finset (Finset V) :=
  Finset.univ.filter fun W ↦ ∃ J ∈ K, J ⊆ W

lemma hypergraphUpperClosure_def (K : Finset (Finset V)) :
    hypergraphUpperClosure K = Finset.univ.filter fun W ↦ ∃ J ∈ K, J ⊆ W := rfl

@[simp, grind =]
lemma mem_hypergraphUpperClosure_iff {K : Finset (Finset V)} {W : Finset V} :
    W ∈ hypergraphUpperClosure K ↔ ∃ J ∈ K, J ⊆ W := by
  simp [hypergraphUpperClosure_def]

/-- A subset `I` is a *potential implicate set* for `K` if every `S ∈ K^{dc}` is a true set of
`Φ_{I}`. -/
@[expose] def IsPotentialImplicateSet (K : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ S ∈ K.transversalDual.complFamily, evalHornCNF (circularCNF {I}) S = true

lemma isPotentialImplicateSet_def (K : Finset (Finset V)) (I : Finset V) :
    IsPotentialImplicateSet K I =
      (∀ S ∈ K.transversalDual.complFamily, evalHornCNF (circularCNF {I}) S = true) := rfl

@[simp, grind =]
lemma isPotentialImplicateSet_iff {K : Finset (Finset V)} {I : Finset V} :
    IsPotentialImplicateSet K I ↔
      ∀ S ∈ K.transversalDual.complFamily, evalHornCNF (circularCNF {I}) S = true := Iff.rfl

/-- The family $\mathcal{P}(\mathcal{K})$ of all potential implicate sets for `K`. -/
@[expose] noncomputable def potentialImplicateSets (K : Finset (Finset V)) : Finset (Finset V) := by
  classical exact Finset.univ.filter (IsPotentialImplicateSet K)

lemma potentialImplicateSets_def (K : Finset (Finset V))
    [DecidablePred (IsPotentialImplicateSet K)] :
    potentialImplicateSets K = Finset.univ.filter (IsPotentialImplicateSet K) := by
  ext I; simp [potentialImplicateSets]

@[simp, grind =]
lemma mem_potentialImplicateSets_iff {K : Finset (Finset V)} {I : Finset V} :
    I ∈ potentialImplicateSets K ↔ IsPotentialImplicateSet K I := by
  classical simp [potentialImplicateSets]

/-- One-step implicate core refinement $\mathbb{I}^1_\Psi(S)$. -/
@[expose] def coreStep (Ψ : Finset (Finset V × V)) (S : Finset V) : Finset V :=
  S.filter fun v ↦ v ∈ forwardChain Ψ (S.erase v)

lemma coreStep_def (Ψ : Finset (Finset V × V)) (S : Finset V) :
    coreStep Ψ S = S.filter fun v ↦ v ∈ forwardChain Ψ (S.erase v) := rfl

@[simp, grind =]
lemma mem_coreStep_iff {Ψ : Finset (Finset V × V)} {S : Finset V} {v : V} :
    v ∈ coreStep Ψ S ↔ v ∈ S ∧ v ∈ forwardChain Ψ (S.erase v) := by
  simp [coreStep_def]

/-- Iterative core computation `\IS^{|S|}_\Psi(S)`. -/
@[expose] def algCore (Ψ : Finset (Finset V × V)) (S : Finset V) : Finset V :=
  (coreStep Ψ)^[S.card] S

lemma algCore_def (Ψ : Finset (Finset V × V)) (S : Finset V) :
    algCore Ψ S = (coreStep Ψ)^[S.card] S := rfl

end FintypeCombinators

end Papers.arxiv_2301_05461

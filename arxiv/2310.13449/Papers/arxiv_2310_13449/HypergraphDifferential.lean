module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.Defs
public import Papers.arxiv_2310_13449.KoszulComplex

import TauCeti.Data.Finset.Sort
import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Discrete Differential Calculus on Hypergraphs

Formalization of the first part of Section 3 (`\label{s3}`, lines 490–599) of Shiquan Ren,
*Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent
Homology* (`arXiv:2310.13449v1`, `main.tex`), covering the
simplicial and non-simplicial path decomposition $\Lambda_*(V) = \tilde{\Lambda}_*(V) \oplus
\mathcal{O}_*(V)$, hyperedge chain modules $R_n(\mathcal{H})$ and $R_*(\Delta[V]) \simeq
\tilde{\Lambda}_*(V)$, the exterior-power isomorphism $R_n(\Delta[V]) \simeq \bigwedge^{n+1}_R
(V \to_0 R)$, hyperedge partial derivatives $\frac{\partial}{\partial v}$ and partial
differentiations $dv$, exterior algebra actions on $R_*(\Delta[V])$, and the differential
characterization of simplicial complexes and independence hypergraphs. All
results are proved under standard Lean axioms.

## Main declarations

- **Simplicial and non-simplicial path splitting**: `IsNonSimplicialPath`, `IsSimplicialPath`,
  `isNonSimplicialPath_iff_not_strictMono`, `simplicialPathSubmodule`,
  `nonSimplicialPathSubmodule`, `isCompl_simplicialPathSubmodule_nonSimplicialPathSubmodule`,
  `simplicialPathProj`, `gradedSimplicialNonSimplicialEquiv`, `simplicialPathPartialDeriv`,
  `simplicialPathPartialDiff`, `mapsTo_pathPartialDiff_nonSimplicialPathSubmodule`.
- **Hyperedge chain modules and exterior-power bridge**: `completeFinsetHypergraph`,
  `HyperedgeChain`, `GradedHyperedgeChain`, `IntHyperedgeChain`, `intHyperedgeChainNatEquiv`,
  `intHyperedgeChainEquivOfNonneg`, `subsingleton_intHyperedgeChain_of_neg`, `hyperedgeSubmodule`,
  `hyperedgeChainEquivSubmodule`, `hyperedgeChainEmbed`, `intHyperedgeSubmodule`,
  `intHyperedgeChainEquivSubmodule`, `intHyperedgeChainEmbed`, `edgeOfDimCompleteEquivStrictMono`,
  `completeHyperedgeChainEquivSimplicialPath`, `gradedCompleteHyperedgeChainEquivSimplicialPath`,
  `completeHyperedgeChainEquivExteriorPower`, `hyperedgePartialDerivZero`, `hyperedgePartialDeriv`,
  `hyperedgePartialDiff`, `hyperedgePartialDeriv_single`, `hyperedgePartialDiff_single`,
  `gradedHyperedgePartialDeriv`, `gradedHyperedgePartialDiff`, `extLowerHyperedgeAction`,
  `extUpperHyperedgeAction`.
- **Differential characterization of simplicial and independence hypergraphs**:
  `isSimplicialHypergraph_iff_mapsTo_hyperedgePartialDeriv`,
  `isIndependenceHypergraph_iff_mapsTo_hyperedgePartialDiff`,
  `simplicialHyperedgePartialDeriv`, `independenceHyperedgePartialDiff`.

## Source correspondence

- Lines 496–512: `IsNonSimplicialPath`, `IsSimplicialPath`,
  `simplicialPathSubmodule`, `nonSimplicialPathSubmodule`,
  `isCompl_simplicialPathSubmodule_nonSimplicialPathSubmodule`, `simplicialPathProj`,
  `gradedSimplicialNonSimplicialEquiv`, `simplicialPathPartialDeriv`, `simplicialPathPartialDiff`.
- Lines 517–549: `completeFinsetHypergraph`,
  `HyperedgeChain`, `GradedHyperedgeChain`, `hyperedgeSubmodule`, `hyperedgeChainEquivSubmodule`,
  `completeHyperedgeChainEquivSimplicialPath`, `gradedCompleteHyperedgeChainEquivSimplicialPath`,
  `completeHyperedgeChainEquivExteriorPower`, `hyperedgePartialDeriv`, `hyperedgePartialDiff`.
- Lines 550–599:
  `isSimplicialHypergraph_iff_mapsTo_hyperedgePartialDeriv`,
  `isIndependenceHypergraph_iff_mapsTo_hyperedgePartialDiff`,
  `hyperedgePartialDeriv_single`, `hyperedgePartialDiff_single`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CliffordAlgebra
open scoped BigOperators DirectSum Hypergraph PreAbstractSimplicialComplex

private lemma mapsTo_supported_of_single {α β R : Type*} [Semiring R]
    {s : Set α} {t : Set β} (f : (α →₀ R) →ₗ[R] (β →₀ R))
    (hf : ∀ a ∈ s, f (Finsupp.single a 1) ∈ Finsupp.supported R R t) :
    Set.MapsTo f (Finsupp.supported R R s) (Finsupp.supported R R t) := by
  intro x hx
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨a, ha, rfl⟩; exact hf a ha
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-! ### 1. Simplicial vs Non-Simplicial Paths and Direct Sum Splitting -/

section PathPredicates

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- An elementary $n$-path $p = (v_0, \ldots, v_n)$ on `V` is *non-simplicial* if there exist
indices $i < j$ with $p(j) \le p(i)$. -/
def IsNonSimplicialPath (p : ElementaryPath V n) : Prop :=
  ∃ i j : Fin (n + 1), i < j ∧ p j ≤ p i

/-- Definitional characterization of `IsNonSimplicialPath`. -/
theorem isNonSimplicialPath_def (p : ElementaryPath V n) :
    IsNonSimplicialPath p ↔ ∃ i j : Fin (n + 1), i < j ∧ p j ≤ p i := by rfl

/-- An elementary $n$-path $p = (v_0, \ldots, v_n)$ on `V` is *simplicial* if it is strictly
increasing ($v_0 < v_1 < \cdots < v_n$). -/
def IsSimplicialPath (p : ElementaryPath V n) : Prop :=
  StrictMono p

/-- Definitional characterization of `IsSimplicialPath`. -/
theorem isSimplicialPath_def (p : ElementaryPath V n) :
    IsSimplicialPath p ↔ StrictMono p := by rfl

@[simp, grind =]
theorem isSimplicialPath_iff (p : ElementaryPath V n) :
    IsSimplicialPath p ↔ StrictMono p := by rfl

/-- An elementary path on a linearly ordered vertex set is non-simplicial if and only if it is not
strictly increasing. -/
@[simp, grind =]
theorem isNonSimplicialPath_iff_not_strictMono (p : ElementaryPath V n) :
    IsNonSimplicialPath p ↔ ¬ StrictMono p := by
  simp [isNonSimplicialPath_def, StrictMono]

end PathPredicates

section PathSubmodules

variable (V R : Type*) [LinearOrder V] [Semiring R]

/-- The $R$-submodule $\tilde{\Lambda}_n(V) \subseteq \Lambda_n(V)$ generated by strictly
increasing elementary $n$-paths. -/
def simplicialPathSubmodule (n : ℕ) : Submodule R (PathChain V R n) :=
  Finsupp.supported R R {p : ElementaryPath V n | StrictMono p}

/-- Definitional formula for `simplicialPathSubmodule`. -/
theorem simplicialPathSubmodule_def (n : ℕ) :
    simplicialPathSubmodule V R n =
      Finsupp.supported R R {p : ElementaryPath V n | StrictMono p} := by rfl

/-- The $R$-submodule $\mathcal{O}_n(V) \subseteq \Lambda_n(V)$ generated by non-simplicial
elementary $n$-paths. -/
def nonSimplicialPathSubmodule (n : ℕ) : Submodule R (PathChain V R n) :=
  Finsupp.supported R R {p : ElementaryPath V n | IsNonSimplicialPath p}

/-- Definitional formula for `nonSimplicialPathSubmodule`. -/
theorem nonSimplicialPathSubmodule_def (n : ℕ) :
    nonSimplicialPathSubmodule V R n =
      Finsupp.supported R R {p : ElementaryPath V n | IsNonSimplicialPath p} := by rfl

variable {V R}

@[simp, grind =]
theorem mem_simplicialPathSubmodule_iff {n : ℕ} {x : PathChain V R n} :
    x ∈ simplicialPathSubmodule V R n ↔
      (x.support : Set (ElementaryPath V n)) ⊆ {p | StrictMono p} := by rfl

@[simp, grind =]
theorem mem_nonSimplicialPathSubmodule_iff {n : ℕ} {x : PathChain V R n} :
    x ∈ nonSimplicialPathSubmodule V R n ↔
      (x.support : Set (ElementaryPath V n)) ⊆ {p | IsNonSimplicialPath p} := by rfl

variable (V R)

/-- Span characterization of `simplicialPathSubmodule`. -/
theorem simplicialPathSubmodule_eq_span (n : ℕ) :
    simplicialPathSubmodule V R n =
      Submodule.span R ((fun p ↦ Finsupp.single p (1 : R)) '' {p | StrictMono p}) := by
  classical
  rw [simplicialPathSubmodule_def]; exact Finsupp.supported_eq_span_single (R := R) _

/-- Span characterization of `nonSimplicialPathSubmodule`. -/
theorem nonSimplicialPathSubmodule_eq_span (n : ℕ) :
    nonSimplicialPathSubmodule V R n =
      Submodule.span R ((fun p ↦ Finsupp.single p (1 : R)) '' {p | IsNonSimplicialPath p}) := by
  classical
  rw [nonSimplicialPathSubmodule_def]; exact Finsupp.supported_eq_span_single (R := R) _

/-- Degreewise direct sum decomposition $\Lambda_n(V) = \tilde{\Lambda}_n(V) \oplus
\mathcal{O}_n(V)$. -/
theorem isCompl_simplicialPathSubmodule_nonSimplicialPathSubmodule (n : ℕ) :
    IsCompl (simplicialPathSubmodule V R n) (nonSimplicialPathSubmodule V R n) := by
  have hdisj : Disjoint {p : ElementaryPath V n | StrictMono p}
      {p : ElementaryPath V n | IsNonSimplicialPath p} := by
    rw [Set.disjoint_left]; intro p hp hnp
    exact (isNonSimplicialPath_iff_not_strictMono p).mp hnp hp
  have hcodisj : Codisjoint {p : ElementaryPath V n | StrictMono p}
      {p : ElementaryPath V n | IsNonSimplicialPath p} := by
    rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
    intro p; by_cases hp : StrictMono p
    · exact Or.inl hp
    · exact Or.inr ((isNonSimplicialPath_iff_not_strictMono p).mpr hp)
  exact ⟨Finsupp.disjoint_supported_supported hdisj,
    Finsupp.codisjoint_supported_supported hcodisj⟩

/-- Canonical projection $\pi_n : \Lambda_n(V) \to \tilde{\Lambda}_n(V)$ sending non-simplicial
paths to zero and fixing simplicial paths. -/
def simplicialPathProj (n : ℕ) :
    PathChain V R n →ₗ[R] simplicialPathSubmodule V R n := by
  classical
  exact Finsupp.restrictDom R R {p : ElementaryPath V n | StrictMono p}

/-- `simplicialPathProj` acts as the identity on `simplicialPathSubmodule`. -/
@[simp]
theorem simplicialPathProj_comp_subtype (n : ℕ) :
    (simplicialPathProj V R n).comp (simplicialPathSubmodule V R n).subtype = LinearMap.id := by
  classical
  exact Finsupp.restrictDom_comp_subtype {p : ElementaryPath V n | StrictMono p}

variable {V R}

@[simp]
theorem simplicialPathProj_subtype {n : ℕ} (x : simplicialPathSubmodule V R n) :
    simplicialPathProj V R n x.1 = x :=
  LinearMap.congr_fun (simplicialPathProj_comp_subtype V R n) x

/-- `simplicialPathProj` vanishes on `nonSimplicialPathSubmodule`. -/
theorem simplicialPathProj_eq_zero_of_mem {n : ℕ} {x : PathChain V R n}
    (hx : x ∈ nonSimplicialPathSubmodule V R n) :
    simplicialPathProj V R n x = 0 := by
  classical
  apply Subtype.ext; ext p
  simp only [simplicialPathProj, Submodule.coe_zero, Finsupp.zero_apply]
  change (Finsupp.filter (· ∈ {q : ElementaryPath V n | StrictMono q}) x) p = 0
  by_cases hp : p ∈ {q : ElementaryPath V n | StrictMono q}
  · rw [Finsupp.filter_apply_pos _ x hp]
    exact (Finsupp.mem_supported' R x).mp hx p (by simp_all)
  · exact Finsupp.filter_apply_neg _ x hp

@[simp]
theorem coe_simplicialPathProj_single_of_strictMono {n : ℕ} {p : ElementaryPath V n}
    (hp : StrictMono p) (r : R) :
    (simplicialPathProj V R n (Finsupp.single p r) : PathChain V R n) = Finsupp.single p r := by
  classical
  exact Finsupp.filter_single_of_pos (p := (· ∈ {q : ElementaryPath V n | StrictMono q})) hp

@[simp]
theorem simplicialPathProj_single_of_not_strictMono {n : ℕ} {p : ElementaryPath V n}
    (hp : ¬ StrictMono p) (r : R) :
    simplicialPathProj V R n (Finsupp.single p r) = 0 :=
  simplicialPathProj_eq_zero_of_mem
    (Finsupp.single_mem_supported R r ((isNonSimplicialPath_iff_not_strictMono p).mpr hp))

end PathSubmodules

section PathSplitting

private def pathChainSplitEquiv (V R : Type*) [LinearOrder V] [Ring R] (n : ℕ) :
    (simplicialPathSubmodule V R n × nonSimplicialPathSubmodule V R n) ≃ₗ[R] PathChain V R n :=
  Submodule.prodEquivOfIsCompl _ _
    (isCompl_simplicialPathSubmodule_nonSimplicialPathSubmodule V R n)

/-- Graded direct-sum decomposition $\tilde{\Lambda}_*(V) \oplus \mathcal{O}_*(V) \simeq_R
\Lambda_*(V)$. -/
def gradedSimplicialNonSimplicialEquiv (V R : Type*) [LinearOrder V] [Ring R] :
    ((⨁ n : ℕ, simplicialPathSubmodule V R n) × (⨁ n : ℕ, nonSimplicialPathSubmodule V R n)) ≃ₗ[R]
      GradedPathChain V R :=
  LinearEquiv.ofLinearMap
    ((DirectSum.lmap fun n ↦ (pathChainSplitEquiv V R n).toLinearMap ∘ₗ
        LinearMap.inl R _ _).coprod
      (DirectSum.lmap fun n ↦ (pathChainSplitEquiv V R n).toLinearMap ∘ₗ
        LinearMap.inr R _ _))
    ((DirectSum.lmap fun n ↦ LinearMap.fst R _ _ ∘ₗ
        (pathChainSplitEquiv V R n).symm.toLinearMap).prod
      (DirectSum.lmap fun n ↦ LinearMap.snd R _ _ ∘ₗ
        (pathChainSplitEquiv V R n).symm.toLinearMap))
    (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun z ↦ by
      change (DirectSum.lmap fun n ↦ (pathChainSplitEquiv V R n).toLinearMap ∘ₗ
            LinearMap.inl R _ _)
          ((DirectSum.lmap fun n ↦ LinearMap.fst R _ _ ∘ₗ
              (pathChainSplitEquiv V R n).symm.toLinearMap) (DirectSum.lof R ℕ _ n z)) +
        (DirectSum.lmap fun n ↦ (pathChainSplitEquiv V R n).toLinearMap ∘ₗ
            LinearMap.inr R _ _)
          ((DirectSum.lmap fun n ↦ LinearMap.snd R _ _ ∘ₗ
              (pathChainSplitEquiv V R n).symm.toLinearMap) (DirectSum.lof R ℕ _ n z)) =
        DirectSum.lof R ℕ _ n z
      rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof,
        ← map_add]
      congr 1
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearEquiv.coe_coe, ← map_add, Prod.mk_add_mk,
        add_zero, zero_add, Prod.mk.eta, LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun ⟨x, y⟩ ↦ by
      have h00 : (DirectSum.lmap fun n ↦ (LinearMap.fst R _ _ ∘ₗ
          (pathChainSplitEquiv V R n).symm.toLinearMap) ∘ₗ
          ((pathChainSplitEquiv V R n).toLinearMap ∘ₗ LinearMap.inl R _ _)) = LinearMap.id := by
        convert DirectSum.lmap_id with n; ext u; simp
      have h11 : (DirectSum.lmap fun n ↦ (LinearMap.snd R _ _ ∘ₗ
          (pathChainSplitEquiv V R n).symm.toLinearMap) ∘ₗ
          ((pathChainSplitEquiv V R n).toLinearMap ∘ₗ LinearMap.inr R _ _)) = LinearMap.id := by
        convert DirectSum.lmap_id with n; ext u; simp
      have h10 : (DirectSum.lmap fun n ↦ (LinearMap.fst R _ _ ∘ₗ
          (pathChainSplitEquiv V R n).symm.toLinearMap) ∘ₗ
          ((pathChainSplitEquiv V R n).toLinearMap ∘ₗ LinearMap.inr R _ _)) = 0 :=
        DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun u ↦ by simp
      have h01 : (DirectSum.lmap fun n ↦ (LinearMap.snd R _ _ ∘ₗ
          (pathChainSplitEquiv V R n).symm.toLinearMap) ∘ₗ
          ((pathChainSplitEquiv V R n).toLinearMap ∘ₗ LinearMap.inl R _ _)) = 0 :=
        DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun u ↦ by simp
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coprod_apply,
          LinearMap.prod_apply, LinearMap.id_apply, map_add, Prod.fst_add]
        dsimp only [Function.prod]
        rw [← LinearMap.comp_apply, ← DirectSum.lmap_comp, h00,
          ← LinearMap.comp_apply, ← DirectSum.lmap_comp, h10, LinearMap.id_apply,
          LinearMap.zero_apply, add_zero]
      · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coprod_apply,
          LinearMap.prod_apply, LinearMap.id_apply, map_add, Prod.snd_add]
        dsimp only [Function.prod]
        rw [← LinearMap.comp_apply, ← DirectSum.lmap_comp, h01,
          ← LinearMap.comp_apply, ← DirectSum.lmap_comp, h11, LinearMap.id_apply,
          LinearMap.zero_apply, zero_add])

end PathSplitting

section SimplicialPathOperators

variable {V R : Type*} [LinearOrder V] [Ring R]

/-- The vertex partial derivative $\frac{\partial}{\partial v}$ maps $\tilde{\Lambda}_{n+1}(V)$
into $\tilde{\Lambda}_n(V)$. -/
theorem mapsTo_pathPartialDerivSucc_simplicialPathSubmodule (v : V) (n : ℕ) :
    Set.MapsTo (pathPartialDerivSucc (R := R) v n)
      (simplicialPathSubmodule V R (n + 1)) (simplicialPathSubmodule V R n) :=
  mapsTo_supported_of_single _ fun p hp ↦ by
    rw [pathPartialDerivSucc_single_one]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _
      (Finsupp.single_mem_supported R 1 (hp.comp (Fin.strictMono_succAbove i)))

/-- Restricted vertex partial derivative $\frac{\partial}{\partial v} : \tilde{\Lambda}_{n+1}(V)
\to \tilde{\Lambda}_n(V)$ on simplicial paths. -/
def simplicialPathPartialDeriv (v : V) (n : ℕ) :
    simplicialPathSubmodule V R (n + 1) →ₗ[R] simplicialPathSubmodule V R n :=
  (pathPartialDerivSucc (R := R) v n).restrict
    (mapsTo_pathPartialDerivSucc_simplicialPathSubmodule v n)

/-- Definitional formula for `simplicialPathPartialDeriv`. -/
theorem simplicialPathPartialDeriv_def (v : V) (n : ℕ) :
    simplicialPathPartialDeriv (R := R) v n =
      (pathPartialDerivSucc (R := R) v n).restrict
        (mapsTo_pathPartialDerivSucc_simplicialPathSubmodule v n) := by rfl

@[simp, grind =]
theorem coe_simplicialPathPartialDeriv_apply (v : V) (n : ℕ)
    (x : simplicialPathSubmodule V R (n + 1)) :
    (simplicialPathPartialDeriv v n x : PathChain V R n) = pathPartialDerivSucc v n x.1 := by rfl

/-- Projected vertex partial differentiation $\pi_{n+1} \circ dv : \tilde{\Lambda}_n(V) \to
\tilde{\Lambda}_{n+1}(V)$ on simplicial paths. -/
def simplicialPathPartialDiff (v : V) (n : ℕ) :
    simplicialPathSubmodule V R n →ₗ[R] simplicialPathSubmodule V R (n + 1) :=
  (simplicialPathProj V R (n + 1)).comp
    ((pathPartialDiff (R := R) v n).comp (simplicialPathSubmodule V R n).subtype)

/-- Definitional formula for `simplicialPathPartialDiff`. -/
theorem simplicialPathPartialDiff_def (v : V) (n : ℕ) :
    simplicialPathPartialDiff (R := R) v n =
      (simplicialPathProj V R (n + 1)).comp
        ((pathPartialDiff (R := R) v n).comp (simplicialPathSubmodule V R n).subtype) := by rfl

@[simp, grind =]
theorem simplicialPathPartialDiff_apply (v : V) (n : ℕ) (x : simplicialPathSubmodule V R n) :
    simplicialPathPartialDiff v n x = simplicialPathProj V R (n + 1) (pathPartialDiff v n x.1) := by
  rfl

/-- Vertex partial differentiation $dv$ preserves the non-simplicial submodule $\mathcal{O}_*(V)$.
-/
theorem mapsTo_pathPartialDiff_nonSimplicialPathSubmodule (v : V) (n : ℕ) :
    Set.MapsTo (pathPartialDiff (R := R) v n)
      (nonSimplicialPathSubmodule V R n) (nonSimplicialPathSubmodule V R (n + 1)) :=
  mapsTo_supported_of_single _ fun u hu ↦ by
    obtain ⟨a, b, hab, hub⟩ := (isNonSimplicialPath_def u).mp hu
    rw [pathPartialDiff_single_one]
    refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
    exact ⟨i.succAbove a, i.succAbove b, Fin.strictMono_succAbove i hab, by
      simpa [Fin.insertNth_apply_succAbove] using hub⟩

end SimplicialPathOperators

/-! ### 2. Hyperedge Chain Modules, Simplicial-Path Identification, and Exterior-Power Bridge -/

section HyperedgeChains

/-- The complete finitary hypergraph $\Delta[V]$ consisting of all nonempty finite subsets of `V`.
-/
def completeFinsetHypergraph (V : Type*) : Hypergraph V :=
  ofFinsets {σ : Finset V | σ.Nonempty}

/-- Definitional formula for `completeFinsetHypergraph`. -/
theorem completeFinsetHypergraph_def (V : Type*) :
    completeFinsetHypergraph V = ofFinsets {σ : Finset V | σ.Nonempty} := by rfl

@[simp]
theorem isFinsetHypergraph_completeFinsetHypergraph (V : Type*) :
    IsFinsetHypergraph (completeFinsetHypergraph V) :=
  isFinsetHypergraph_ofFinsets _

@[grind =]
theorem mem_finEdges_completeFinsetHypergraph_iff {V : Type*} {σ : Finset V} :
    σ ∈ finEdges (completeFinsetHypergraph V) ↔ σ.Nonempty := by
  simp [completeFinsetHypergraph_def]

@[simp, grind =]
theorem coe_mem_completeFinsetHypergraph_edgeSet_iff {V : Type*} {σ : Finset V} :
    (σ : Set V) ∈ E(completeFinsetHypergraph V) ↔ σ.Nonempty := by
  simp [completeFinsetHypergraph_def]

/-- The free $R$-module $R_n(\mathcal{H})$ generated by $n$-hyperedges of `H`. -/
abbrev HyperedgeChain {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R] (n : ℕ) : Type _ :=
  EdgeOfDim H n →₀ R

/-- The graded free $R$-module $R_*(\mathcal{H}) = \bigoplus_{n \in \mathbb{N}} R_n(\mathcal{H})$.
-/
abbrev GradedHyperedgeChain {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R] : Type _ :=
  ⨁ n : ℕ, HyperedgeChain H R n

/-- The integer-graded free $R$-module $R_k(\mathcal{H})$ for $k \in \mathbb{Z}$ (zero for
$k < 0$). -/
abbrev IntHyperedgeChain {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R] (k : ℤ) : Type _ :=
  IntDimEdge H k →₀ R

section ChainSubmodules

variable {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R]

/-- Canonical $R$-linear equivalence between integer-graded $(n : \mathbb{Z})$-chains and
natural-graded $n$-chains. -/
def intHyperedgeChainNatEquiv (n : ℕ) : IntHyperedgeChain H R (n : ℤ) ≃ₗ[R] HyperedgeChain H R n :=
  Finsupp.domLCongr (intDimEdgeNatEquiv H n)

@[simp]
theorem intHyperedgeChainNatEquiv_single (n : ℕ) (e : IntDimEdge H (n : ℤ)) (r : R) :
    intHyperedgeChainNatEquiv H R n (Finsupp.single e r) =
      Finsupp.single (intDimEdgeNatEquiv H n e) r :=
  Finsupp.domLCongr_single _ e r

@[simp]
theorem intHyperedgeChainNatEquiv_symm_single (n : ℕ) (e : EdgeOfDim H n) (r : R) :
    (intHyperedgeChainNatEquiv H R n).symm (Finsupp.single e r) =
      Finsupp.single ((intDimEdgeNatEquiv H n).symm e) r :=
  Finsupp.domLCongr_single _ e r

/-- For negative integer degree $k < 0$, `IntHyperedgeChain H R k` is subsingleton. -/
theorem subsingleton_intHyperedgeChain_of_neg {k : ℤ} (hk : k < 0) :
    Subsingleton (IntHyperedgeChain H R k) := by
  have := isEmpty_intDimEdge_of_neg (H := H) hk
  infer_instance

/-- Equivalence between `IntDimEdge H k` and `EdgeOfDim H k.toNat` when $0 \le k$. -/
@[expose] def intDimEdgeEquivOfNonneg {k : ℤ} (hk : 0 ≤ k) :
    IntDimEdge H k ≃ EdgeOfDim H k.toNat where
  toFun e := ⟨e.val, e.mem_edgeSet, by have := e.card_eq; omega⟩
  invFun e := ⟨e.val, e.mem_finEdges, by have := e.card_eq; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- $R$-linear equivalence between `IntHyperedgeChain H R k` and `HyperedgeChain H R k.toNat` when
$0 \le k$. -/
@[expose] def intHyperedgeChainEquivOfNonneg {k : ℤ} (hk : 0 ≤ k) :
    IntHyperedgeChain H R k ≃ₗ[R] HyperedgeChain H R k.toNat :=
  Finsupp.domLCongr (intDimEdgeEquivOfNonneg H hk)

/-- Definitional formula for `intHyperedgeChainEquivOfNonneg`. -/
theorem intHyperedgeChainEquivOfNonneg_def {k : ℤ} (hk : 0 ≤ k) :
    intHyperedgeChainEquivOfNonneg H R hk =
      Finsupp.domLCongr (intDimEdgeEquivOfNonneg H hk) := rfl

/-- The $R$-submodule of $R_n(\Delta[V])$ supported on $n$-hyperedges belonging to `finEdges H`. -/
def hyperedgeSubmodule (n : ℕ) :
    Submodule R (HyperedgeChain (completeFinsetHypergraph V) R n) :=
  Finsupp.supported R R {e : EdgeOfDim (completeFinsetHypergraph V) n | e.1 ∈ finEdges H}

/-- Definitional formula for `hyperedgeSubmodule`. -/
theorem hyperedgeSubmodule_def (n : ℕ) :
    hyperedgeSubmodule H R n =
      Finsupp.supported R R {e : EdgeOfDim (completeFinsetHypergraph V) n | e.1 ∈ finEdges H} := by
  rfl

@[simp, grind =]
theorem mem_hyperedgeSubmodule_iff {n : ℕ}
    {x : HyperedgeChain (completeFinsetHypergraph V) R n} :
    x ∈ hyperedgeSubmodule H R n ↔
      (x.support : Set (EdgeOfDim (completeFinsetHypergraph V) n)) ⊆ {e | e.1 ∈ finEdges H} := by
  rfl

private def edgeOfDimEquivSubtypeComplete (n : ℕ) :
    EdgeOfDim H n ≃ {e : EdgeOfDim (completeFinsetHypergraph V) n // e.1 ∈ finEdges H} where
  toFun e := ⟨⟨e.1, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩,
    e.mem_finEdges⟩
  invFun e := ⟨e.1.1, e.2.2, e.1.card_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical $R$-linear isomorphism $R_n(\mathcal{H}) \simeq_R \mathrm{hyperedgeSubmodule}(H, n)$.
-/
def hyperedgeChainEquivSubmodule (n : ℕ) :
    HyperedgeChain H R n ≃ₗ[R] hyperedgeSubmodule H R n :=
  (Finsupp.domLCongr (edgeOfDimEquivSubtypeComplete H n)).trans
    (Finsupp.supportedEquivFinsupp
      {e : EdgeOfDim (completeFinsetHypergraph V) n | e.1 ∈ finEdges H}).symm

/-- Canonical injective $R$-linear embedding $R_n(\mathcal{H}) \to R_n(\Delta[V])$. -/
def hyperedgeChainEmbed (n : ℕ) :
    HyperedgeChain H R n →ₗ[R] HyperedgeChain (completeFinsetHypergraph V) R n :=
  (hyperedgeSubmodule H R n).subtype.comp (hyperedgeChainEquivSubmodule H R n).toLinearMap

/-- Definitional formula for `hyperedgeChainEmbed`. -/
theorem hyperedgeChainEmbed_def (n : ℕ) :
    hyperedgeChainEmbed H R n =
      (hyperedgeSubmodule H R n).subtype.comp (hyperedgeChainEquivSubmodule H R n).toLinearMap := by
  rfl

/-- `hyperedgeChainEmbed` is injective. -/
theorem hyperedgeChainEmbed_injective (n : ℕ) :
    Function.Injective (hyperedgeChainEmbed H R n) :=
  (Submodule.subtype_injective _).comp (hyperedgeChainEquivSubmodule H R n).injective

@[simp]
theorem range_hyperedgeChainEmbed (n : ℕ) :
    LinearMap.range (hyperedgeChainEmbed H R n) = hyperedgeSubmodule H R n := by
  rw [hyperedgeChainEmbed, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.range_subtype]

@[simp]
theorem hyperedgeChainEmbed_single (n : ℕ) (e : EdgeOfDim H n) (r : R) :
    hyperedgeChainEmbed H R n (Finsupp.single e r) =
      Finsupp.single
        ⟨e.1, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩ r := by
  classical
  change ((Finsupp.supportedEquivFinsupp (R := R)
      {e : EdgeOfDim (completeFinsetHypergraph V) n | e.1 ∈ finEdges H}).symm
    (Finsupp.domLCongr (edgeOfDimEquivSubtypeComplete H n) (Finsupp.single e r)) :
      HyperedgeChain (completeFinsetHypergraph V) R n) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ r

/-- Integer-graded submodule of $R_k(\Delta[V])$ supported on $k$-hyperedges in `finEdges H`. -/
def intHyperedgeSubmodule (k : ℤ) :
    Submodule R (IntHyperedgeChain (completeFinsetHypergraph V) R k) :=
  Finsupp.supported R R {e : IntDimEdge (completeFinsetHypergraph V) k | e.1 ∈ finEdges H}

/-- Definitional formula for `intHyperedgeSubmodule`. -/
theorem intHyperedgeSubmodule_def (k : ℤ) :
    intHyperedgeSubmodule H R k =
      Finsupp.supported R R {e : IntDimEdge (completeFinsetHypergraph V) k | e.1 ∈ finEdges H} := by
  rfl

@[simp, grind =]
theorem mem_intHyperedgeSubmodule_iff {k : ℤ}
    {x : IntHyperedgeChain (completeFinsetHypergraph V) R k} :
    x ∈ intHyperedgeSubmodule H R k ↔
      (x.support : Set (IntDimEdge (completeFinsetHypergraph V) k)) ⊆ {e | e.1 ∈ finEdges H} := by
  rfl

private def intDimEdgeEquivSubtypeComplete (k : ℤ) :
    IntDimEdge H k ≃ {e : IntDimEdge (completeFinsetHypergraph V) k // e.1 ∈ finEdges H} where
  toFun e := ⟨⟨e.1, mem_finEdges_completeFinsetHypergraph_iff.mpr e.nonempty, e.card_eq⟩,
    e.mem_finEdges⟩
  invFun e := ⟨e.1.1, e.2, e.1.card_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical $R$-linear isomorphism $R_k(\mathcal{H}) \simeq_R
\mathrm{intHyperedgeSubmodule}(H, k)$ for $k \in \mathbb{Z}$. -/
def intHyperedgeChainEquivSubmodule (k : ℤ) :
    IntHyperedgeChain H R k ≃ₗ[R] intHyperedgeSubmodule H R k :=
  (Finsupp.domLCongr (intDimEdgeEquivSubtypeComplete H k)).trans
    (Finsupp.supportedEquivFinsupp
      {e : IntDimEdge (completeFinsetHypergraph V) k | e.1 ∈ finEdges H}).symm

/-- Canonical injective $R$-linear embedding $R_k(\mathcal{H}) \to R_k(\Delta[V])$ for $k \in
\mathbb{Z}$. -/
def intHyperedgeChainEmbed (k : ℤ) :
    IntHyperedgeChain H R k →ₗ[R] IntHyperedgeChain (completeFinsetHypergraph V) R k :=
  (intHyperedgeSubmodule H R k).subtype.comp (intHyperedgeChainEquivSubmodule H R k).toLinearMap

/-- Definitional formula for `intHyperedgeChainEmbed`. -/
theorem intHyperedgeChainEmbed_def (k : ℤ) :
    intHyperedgeChainEmbed H R k =
      (intHyperedgeSubmodule H R k).subtype.comp
        (intHyperedgeChainEquivSubmodule H R k).toLinearMap := by rfl

/-- `intHyperedgeChainEmbed` is injective. -/
theorem intHyperedgeChainEmbed_injective (k : ℤ) :
    Function.Injective (intHyperedgeChainEmbed H R k) :=
  (Submodule.subtype_injective _).comp (intHyperedgeChainEquivSubmodule H R k).injective

@[simp]
theorem range_intHyperedgeChainEmbed (k : ℤ) :
    LinearMap.range (intHyperedgeChainEmbed H R k) = intHyperedgeSubmodule H R k := by
  rw [intHyperedgeChainEmbed, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.range_subtype]

@[simp]
theorem intHyperedgeChainEmbed_single (k : ℤ) (e : IntDimEdge H k) (r : R) :
    intHyperedgeChainEmbed H R k (Finsupp.single e r) =
      Finsupp.single
        ⟨e.1, mem_finEdges_completeFinsetHypergraph_iff.mpr e.nonempty, e.card_eq⟩ r := by
  classical
  change ((Finsupp.supportedEquivFinsupp (R := R)
      {e : IntDimEdge (completeFinsetHypergraph V) k | e.1 ∈ finEdges H}).symm
    (Finsupp.domLCongr (intDimEdgeEquivSubtypeComplete H k) (Finsupp.single e r)) :
      IntHyperedgeChain (completeFinsetHypergraph V) R k) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ r

end ChainSubmodules

section SimplicialAndExteriorEquivs

/-- Bijection between $n$-hyperedges of $\Delta[V]$ and strictly increasing elementary $n$-paths on
`V`. -/
def edgeOfDimCompleteEquivStrictMono (V : Type*) [LinearOrder V] (n : ℕ) :
    EdgeOfDim (completeFinsetHypergraph V) n ≃ {p : ElementaryPath V n // StrictMono p} where
  toFun e := ⟨e.1.orderEmbOfFin e.card_eq, (e.1.orderEmbOfFin e.card_eq).strictMono⟩
  invFun p := ⟨Finset.univ.map ⟨p.1, p.2.injective⟩,
    coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr (by simp), by simp⟩
  left_inv e := EdgeOfDim.ext (Finset.map_orderEmbOfFin_univ e.1 e.card_eq)
  right_inv p := Subtype.ext
    (Finset.orderEmbOfFin_unique (by simp) (fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i))
      p.2).symm

@[simp]
theorem coe_edgeOfDimCompleteEquivStrictMono_apply {V : Type*} [LinearOrder V] {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) :
    (edgeOfDimCompleteEquivStrictMono V n e).1 = ⇑(e.1.orderEmbOfFin e.card_eq) := by rfl

@[simp]
theorem val_edgeOfDimCompleteEquivStrictMono_symm_apply {V : Type*} [LinearOrder V] {n : ℕ}
    (p : {p : ElementaryPath V n // StrictMono p}) :
    ((edgeOfDimCompleteEquivStrictMono V n).symm p).1 = Finset.univ.map ⟨p.1, p.2.injective⟩ := by
  rfl

/-- Canonical $R$-linear isomorphism $R_n(\Delta[V]) \simeq_R \tilde{\Lambda}_n(V)$. -/
def completeHyperedgeChainEquivSimplicialPath (V R : Type*) [LinearOrder V] [Semiring R] (n : ℕ) :
    HyperedgeChain (completeFinsetHypergraph V) R n ≃ₗ[R] simplicialPathSubmodule V R n :=
  (Finsupp.domLCongr (edgeOfDimCompleteEquivStrictMono V n)).trans
    (Finsupp.supportedEquivFinsupp {p : ElementaryPath V n | StrictMono p}).symm

@[simp]
theorem coe_completeHyperedgeChainEquivSimplicialPath_single {V R : Type*} [LinearOrder V]
    [Semiring R] (n : ℕ) (e : EdgeOfDim (completeFinsetHypergraph V) n) (r : R) :
    (completeHyperedgeChainEquivSimplicialPath V R n (Finsupp.single e r) : PathChain V R n) =
      Finsupp.single (⇑(e.1.orderEmbOfFin e.card_eq)) r := by
  classical
  change ((Finsupp.supportedEquivFinsupp (R := R) {p : ElementaryPath V n | StrictMono p}).symm
    (Finsupp.domLCongr (edgeOfDimCompleteEquivStrictMono V n) (Finsupp.single e r)) :
      PathChain V R n) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ r

/-- Graded $R$-linear isomorphism $R_*(\Delta[V]) \simeq_R \tilde{\Lambda}_*(V)$. -/
def gradedCompleteHyperedgeChainEquivSimplicialPath (V R : Type*) [LinearOrder V] [Semiring R] :
    GradedHyperedgeChain (completeFinsetHypergraph V) R ≃ₗ[R]
      ⨁ n : ℕ, simplicialPathSubmodule V R n :=
  DirectSum.congrLinearEquiv (completeHyperedgeChainEquivSimplicialPath V R)

private def edgeOfDimCompleteEquivPowersetCard (V : Type*) (n : ℕ) :
    EdgeOfDim (completeFinsetHypergraph V) n ≃ Set.powersetCard V (n + 1) where
  toFun e := ⟨e.1, e.card_eq⟩
  invFun s := ⟨s.1, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr
    (Finset.card_pos.mp (by rw [s.prop]; omega)), s.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical $R$-linear isomorphism $R_n(\Delta[V]) \simeq_R \bigwedge^{n+1}_R (V \to_0 R)$ via the
standard exterior-power basis of `Finsupp.basisSingleOne`. -/
def completeHyperedgeChainEquivExteriorPower (V R : Type*) [LinearOrder V] [CommRing R] (n : ℕ) :
    HyperedgeChain (completeFinsetHypergraph V) R n ≃ₗ[R] ⋀[R]^(n + 1) (V →₀ R) :=
  (Finsupp.domLCongr (edgeOfDimCompleteEquivPowersetCard V n)).trans
    ((Finsupp.basisSingleOne (R := R) (ι := V)).exteriorPower (n + 1)).repr.symm

@[simp]
theorem completeHyperedgeChainEquivExteriorPower_single {V R : Type*} [LinearOrder V] [CommRing R]
    (n : ℕ) (e : EdgeOfDim (completeFinsetHypergraph V) n) (r : R) :
    completeHyperedgeChainEquivExteriorPower V R n (Finsupp.single e r) =
      r • ((Finsupp.basisSingleOne (R := R) (ι := V)).exteriorPower (n + 1)) ⟨e.1, e.card_eq⟩ := by
  rw [completeHyperedgeChainEquivExteriorPower, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    Module.Basis.repr_symm_apply, Finsupp.linearCombination_single]; rfl

theorem completeHyperedgeChainEquivExteriorPower_symm_basis {V R : Type*} [LinearOrder V]
    [CommRing R] (n : ℕ) (e : EdgeOfDim (completeFinsetHypergraph V) n) :
    (completeHyperedgeChainEquivExteriorPower V R n).symm
        (((Finsupp.basisSingleOne (R := R) (ι := V)).exteriorPower (n + 1)) ⟨e.1, e.card_eq⟩) =
      Finsupp.single e 1 := by
  apply (completeHyperedgeChainEquivExteriorPower V R n).injective
  simp

end SimplicialAndExteriorEquivs

section HyperedgeOperators

/-- Erase a vertex `v ∈ e.1` from an $(n+1)$-hyperedge of $\Delta[V]$ to obtain an $n$-hyperedge. -/
def eraseCompleteEdge {V : Type*} [LinearOrder V] {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) (n + 1)) {v : V} (hv : v ∈ e.1) :
    EdgeOfDim (completeFinsetHypergraph V) n :=
  ⟨e.1.erase v, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, e.card_eq]; omega)),
    by rw [Finset.card_erase_of_mem hv, e.card_eq]; omega⟩

@[simp]
theorem val_eraseCompleteEdge {V : Type*} [LinearOrder V] {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) (n + 1)) {v : V} (hv : v ∈ e.1) :
    (eraseCompleteEdge e hv).1 = e.1.erase v := by rfl

/-- Insert a vertex `v ∉ e.1` into an $n$-hyperedge of $\Delta[V]$ to obtain an $(n+1)$-hyperedge.
-/
def insertCompleteEdge {V : Type*} [LinearOrder V] {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) {v : V} (hv : v ∉ e.1) :
    EdgeOfDim (completeFinsetHypergraph V) (n + 1) :=
  ⟨insert v e.1, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr (Finset.insert_nonempty v e.1),
    by rw [Finset.card_insert_of_notMem hv, e.card_eq]⟩

@[simp]
theorem val_insertCompleteEdge {V : Type*} [LinearOrder V] {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) {v : V} (hv : v ∉ e.1) :
    (insertCompleteEdge e hv).1 = insert v e.1 := by rfl

/-- On degree $0$, the hyperedge partial derivative into `PUnit` is the zero linear map. -/
def hyperedgePartialDerivZero {V R : Type*} [Semiring R] (_ : V) :
    HyperedgeChain (completeFinsetHypergraph V) R 0 →ₗ[R] PUnit.{1} := 0

/-- Definitional formula for `hyperedgePartialDerivZero`. -/
theorem hyperedgePartialDerivZero_def {V R : Type*} [Semiring R] (v : V) :
    hyperedgePartialDerivZero (R := R) v = 0 := by rfl

@[simp, grind =]
theorem hyperedgePartialDerivZero_apply {V R : Type*} [Semiring R] (v : V)
    (x : HyperedgeChain (completeFinsetHypergraph V) R 0) :
    hyperedgePartialDerivZero v x = 0 := by rfl

section Ring

variable {V R : Type*} [LinearOrder V] [Ring R]

/-- The hyperedge partial derivative $\frac{\partial}{\partial v} : R_{n+1}(\Delta[V]) \to
R_n(\Delta[V])$ transported from `simplicialPathPartialDeriv`. -/
def hyperedgePartialDeriv (v : V) (n : ℕ) :
    HyperedgeChain (completeFinsetHypergraph V) R (n + 1) →ₗ[R]
      HyperedgeChain (completeFinsetHypergraph V) R n :=
  (completeHyperedgeChainEquivSimplicialPath V R n).symm.toLinearMap ∘ₗ
    simplicialPathPartialDeriv v n ∘ₗ
      (completeHyperedgeChainEquivSimplicialPath V R (n + 1)).toLinearMap

/-- Definitional formula for `hyperedgePartialDeriv`. -/
theorem hyperedgePartialDeriv_def (v : V) (n : ℕ) :
    hyperedgePartialDeriv (R := R) v n =
      (completeHyperedgeChainEquivSimplicialPath V R n).symm.toLinearMap ∘ₗ
        simplicialPathPartialDeriv v n ∘ₗ
          (completeHyperedgeChainEquivSimplicialPath V R (n + 1)).toLinearMap := by rfl

/-- Compatibility of `hyperedgePartialDeriv` with `simplicialPathPartialDeriv` under
`completeHyperedgeChainEquivSimplicialPath`. -/
@[simp]
theorem completeHyperedgeChainEquivSimplicialPath_hyperedgePartialDeriv (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R (n + 1)) :
    completeHyperedgeChainEquivSimplicialPath V R n (hyperedgePartialDeriv v n x) =
      simplicialPathPartialDeriv v n
        (completeHyperedgeChainEquivSimplicialPath V R (n + 1) x) := by
  simp [hyperedgePartialDeriv_def]

/-- The hyperedge partial differentiation $dv : R_n(\Delta[V]) \to R_{n+1}(\Delta[V])$ transported
from `simplicialPathPartialDiff`. -/
def hyperedgePartialDiff (v : V) (n : ℕ) :
    HyperedgeChain (completeFinsetHypergraph V) R n →ₗ[R]
      HyperedgeChain (completeFinsetHypergraph V) R (n + 1) :=
  (completeHyperedgeChainEquivSimplicialPath V R (n + 1)).symm.toLinearMap ∘ₗ
    simplicialPathPartialDiff v n ∘ₗ
      (completeHyperedgeChainEquivSimplicialPath V R n).toLinearMap

/-- Definitional formula for `hyperedgePartialDiff`. -/
theorem hyperedgePartialDiff_def (v : V) (n : ℕ) :
    hyperedgePartialDiff (R := R) v n =
      (completeHyperedgeChainEquivSimplicialPath V R (n + 1)).symm.toLinearMap ∘ₗ
        simplicialPathPartialDiff v n ∘ₗ
          (completeHyperedgeChainEquivSimplicialPath V R n).toLinearMap := by rfl

/-- Compatibility of `hyperedgePartialDiff` with `simplicialPathPartialDiff` under
`completeHyperedgeChainEquivSimplicialPath`. -/
@[simp]
theorem completeHyperedgeChainEquivSimplicialPath_hyperedgePartialDiff (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R n) :
    completeHyperedgeChainEquivSimplicialPath V R (n + 1) (hyperedgePartialDiff v n x) =
      simplicialPathPartialDiff v n
        (completeHyperedgeChainEquivSimplicialPath V R n x) := by
  simp [hyperedgePartialDiff_def]

private lemma commute_neg_one_pow_smul_single {α : Type*} (k : ℕ) (a : α) (r : R) :
    r • ((-1 : R) ^ k • Finsupp.single a (1 : R)) = (-1 : R) ^ k • Finsupp.single a r := by
  rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single, smul_eq_mul,
    ((Commute.neg_one_right r).pow_right k).eq]

/-- Explicit action of $\frac{\partial}{\partial v}$ on a single $(n+1)$-hyperedge generator. -/
@[simp, grind =]
theorem hyperedgePartialDeriv_single (v : V) (n : ℕ)
    (e : EdgeOfDim (completeFinsetHypergraph V) (n + 1)) (r : R) :
    hyperedgePartialDeriv v n (Finsupp.single e r) =
      if hv : v ∈ e.1 then
        (-1 : R) ^ (e.1.filter (· < v)).card • Finsupp.single (eraseCompleteEdge e hv) r
      else 0 := by
  classical
  suffices h1 : hyperedgePartialDeriv (R := R) v n (Finsupp.single e 1) =
      if hv : v ∈ e.1 then
        (-1 : R) ^ (e.1.filter (· < v)).card • Finsupp.single (eraseCompleteEdge e hv) 1
      else 0 by
    rw [show Finsupp.single e r = r • Finsupp.single e (1 : R) by simp, map_smul, h1]
    split_ifs with hv
    · exact commute_neg_one_pow_smul_single _ _ r
    · exact smul_zero r
  apply (completeHyperedgeChainEquivSimplicialPath V R n).injective
  apply Subtype.ext
  rw [completeHyperedgeChainEquivSimplicialPath_hyperedgePartialDeriv,
    coe_simplicialPathPartialDeriv_apply, coe_completeHyperedgeChainEquivSimplicialPath_single,
    pathPartialDerivSucc_single_one]
  set p := e.1.orderEmbOfFin e.card_eq
  by_cases hv : v ∈ e.1
  · rw [dite_eq_left_of_eq_true (eq_true hv), map_smul, Submodule.coe_smul,
      coe_completeHyperedgeChainEquivSimplicialPath_single]
    let i₀ : Fin (n + 2) := (e.1.orderIsoOfFin e.card_eq).symm ⟨v, hv⟩
    have hpi₀ : p i₀ = v :=
      congrArg Subtype.val ((e.1.orderIsoOfFin e.card_eq).apply_symm_apply ⟨v, hv⟩)
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by
        have hne : v ≠ p i := fun h ↦ hi (p.injective (hpi₀.trans h).symm)
        split_ifs with h
        · exact absurd h hne
        · exact zero_smul _ _)
      (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
    split_ifs with h
    · have hcard : (e.1.filter (· < v)).card = (i₀ : ℕ) := by
        rw [← hpi₀]; exact Finset.card_filter_lt_orderEmbOfFin e.1 e.card_eq i₀
      have hrem : i₀.removeNth ⇑p =
          ⇑((eraseCompleteEdge e hv).1.orderEmbOfFin (eraseCompleteEdge e hv).card_eq) := by
        have hfn : i₀.removeNth ⇑p = ⇑p ∘ i₀.succAbove := by ext j; simp [Fin.removeNth]
        rw [hfn]
        refine Finset.orderEmbOfFin_unique (eraseCompleteEdge e hv).card_eq (fun j ↦ ?_)
          (p.strictMono.comp (Fin.strictMono_succAbove i₀))
        rw [val_eraseCompleteEdge]
        exact Finset.mem_erase.mpr ⟨fun h ↦ i₀.succAbove_ne j (p.injective (h.trans hpi₀.symm)),
          Finset.orderEmbOfFin_mem e.1 e.card_eq _⟩
      rw [hcard, hrem]
    · exact absurd hpi₀.symm h
  · rw [dite_eq_right_of_eq_false (eq_false hv), map_zero, Submodule.coe_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : v ≠ p i := fun h ↦ hv (h ▸ Finset.orderEmbOfFin_mem e.1 e.card_eq i)
      split_ifs with h
      · exact absurd h hne
      · exact zero_smul _ _

/-- Explicit action of $dv$ on a single $n$-hyperedge generator. -/
@[simp, grind =]
theorem hyperedgePartialDiff_single (v : V) (n : ℕ)
    (e : EdgeOfDim (completeFinsetHypergraph V) n) (r : R) :
    hyperedgePartialDiff v n (Finsupp.single e r) =
      if hv : v ∈ e.1 then 0
      else (-1 : R) ^ (e.1.filter (· < v)).card • Finsupp.single (insertCompleteEdge e hv) r := by
  classical
  suffices h1 : hyperedgePartialDiff (R := R) v n (Finsupp.single e 1) =
      if hv : v ∈ e.1 then 0
      else (-1 : R) ^ (e.1.filter (· < v)).card • Finsupp.single (insertCompleteEdge e hv) 1 by
    rw [show Finsupp.single e r = r • Finsupp.single e (1 : R) by simp, map_smul, h1]
    split_ifs with hv
    · exact smul_zero r
    · exact commute_neg_one_pow_smul_single _ _ r
  apply (completeHyperedgeChainEquivSimplicialPath V R (n + 1)).injective
  apply Subtype.ext
  rw [completeHyperedgeChainEquivSimplicialPath_hyperedgePartialDiff,
    simplicialPathPartialDiff_apply, coe_completeHyperedgeChainEquivSimplicialPath_single]
  set u := e.1.orderEmbOfFin e.card_eq
  rw [pathPartialDiff_single_one, map_sum, Submodule.coe_sum]
  by_cases hv : v ∈ e.1
  · rw [dite_eq_left_of_eq_true (eq_true hv), map_zero, Submodule.coe_zero]
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), u j = v :=
      ⟨(e.1.orderIsoOfFin e.card_eq).symm ⟨v, hv⟩,
        congrArg Subtype.val ((e.1.orderIsoOfFin e.card_eq).apply_symm_apply ⟨v, hv⟩)⟩
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hns : ¬ StrictMono (i.insertNth v ⇑u) := fun hsm ↦
      Fin.succAbove_ne i j <| hsm.injective <| by
        rw [Fin.insertNth_apply_succAbove, hj, Fin.insertNth_apply_same]
    rw [map_smul, simplicialPathProj_single_of_not_strictMono hns, smul_zero, Submodule.coe_zero]
  · rw [dite_eq_right_of_eq_false (eq_false hv), map_smul, Submodule.coe_smul,
      coe_completeHyperedgeChainEquivSimplicialPath_single]
    let e' := insertCompleteEdge e hv
    let q := e'.1.orderEmbOfFin e'.card_eq
    have hv' : v ∈ e'.1 := by rw [val_insertCompleteEdge]; exact Finset.mem_insert_self v e.1
    let i₀ : Fin (n + 2) := (e'.1.orderIsoOfFin e'.card_eq).symm ⟨v, hv'⟩
    have hqi₀ : q i₀ = v :=
      congrArg Subtype.val ((e'.1.orderIsoOfFin e'.card_eq).apply_symm_apply ⟨v, hv'⟩)
    have hrem : i₀.removeNth ⇑q = ⇑u := by
      have hfn : i₀.removeNth ⇑q = ⇑q ∘ i₀.succAbove := by ext j; simp [Fin.removeNth]
      rw [hfn]
      refine Finset.orderEmbOfFin_unique e.card_eq (fun j ↦ ?_)
        (q.strictMono.comp (Fin.strictMono_succAbove i₀))
      have hmem : q (i₀.succAbove j) ∈ insert v e.1 :=
        val_insertCompleteEdge e hv ▸ Finset.orderEmbOfFin_mem e'.1 e'.card_eq (i₀.succAbove j)
      have hne : q (i₀.succAbove j) ≠ v := fun h ↦
        i₀.succAbove_ne j (q.injective (h.trans hqi₀.symm))
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hins : i₀.insertNth v ⇑u = ⇑q := by
      rw [← hrem, ← hqi₀]; exact i₀.insertNth_self_removeNth ⇑q
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ by
        have hns : ¬ StrictMono (i.insertNth v ⇑u) := fun hsm ↦ by
          have heq : i.insertNth v ⇑u = ⇑q :=
            Finset.orderEmbOfFin_unique e'.card_eq (fun k ↦ by
              rw [val_insertCompleteEdge]
              rcases eq_or_ne k i with rfl | hki
              · simp
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                rw [Fin.insertNth_apply_succAbove]
                exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem e.1 e.card_eq j))
              hsm
          have hvi := congrFun heq i
          rw [Fin.insertNth_apply_same, ← hqi₀] at hvi
          exact hi (q.injective hvi.symm)
        rw [map_smul, simplicialPathProj_single_of_not_strictMono hns, smul_zero,
          Submodule.coe_zero])
      (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
    have hcard : (e.1.filter (· < v)).card = (i₀ : ℕ) := by
      have hfilt : e'.1.filter (· < v) = e.1.filter (· < v) := by
        ext x; simp only [e', val_insertCompleteEdge, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩,
          fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
      rw [← hfilt, ← hqi₀]
      exact Finset.card_filter_lt_orderEmbOfFin e'.1 e'.card_eq i₀
    rw [map_smul, Submodule.coe_smul, hins,
      coe_simplicialPathProj_single_of_strictMono q.strictMono, hcard]

/-- Graded hyperedge partial derivative $\frac{\partial}{\partial v} : R_*(\Delta[V]) \to
R_*(\Delta[V])$ of degree $-1$, vanishing on degree $0$. -/
def gradedHyperedgePartialDeriv (v : V) :
    GradedHyperedgeChain (completeFinsetHypergraph V) R →ₗ[R]
      GradedHyperedgeChain (completeFinsetHypergraph V) R :=
  DirectSum.toModule R ℕ (GradedHyperedgeChain (completeFinsetHypergraph V) R) fun
    | 0 => 0
    | n + 1 => DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n ∘ₗ
        hyperedgePartialDeriv v n

/-- Definitional formula for `gradedHyperedgePartialDeriv`. -/
theorem gradedHyperedgePartialDeriv_def (v : V) :
    gradedHyperedgePartialDeriv (R := R) v =
      DirectSum.toModule R ℕ (GradedHyperedgeChain (completeFinsetHypergraph V) R) fun
        | 0 => 0
        | n + 1 => DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n ∘ₗ
            hyperedgePartialDeriv v n := by rfl

@[simp, grind =]
theorem gradedHyperedgePartialDeriv_lof_zero (v : V)
    (x : HyperedgeChain (completeFinsetHypergraph V) R 0) :
    gradedHyperedgePartialDeriv v
      (DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) 0 x) = 0 := by
  simp [gradedHyperedgePartialDeriv_def]

@[simp, grind =]
theorem gradedHyperedgePartialDeriv_lof_succ (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R (n + 1)) :
    gradedHyperedgePartialDeriv v
        (DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 1) x) =
      DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n
        (hyperedgePartialDeriv v n x) := by
  simp [gradedHyperedgePartialDeriv_def]

/-- Graded hyperedge partial differentiation $dv : R_*(\Delta[V]) \to R_*(\Delta[V])$ of degree
$+1$. -/
def gradedHyperedgePartialDiff (v : V) :
    GradedHyperedgeChain (completeFinsetHypergraph V) R →ₗ[R]
      GradedHyperedgeChain (completeFinsetHypergraph V) R :=
  DirectSum.toModule R ℕ (GradedHyperedgeChain (completeFinsetHypergraph V) R) fun n ↦
    DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 1) ∘ₗ
      hyperedgePartialDiff v n

/-- Definitional formula for `gradedHyperedgePartialDiff`. -/
theorem gradedHyperedgePartialDiff_def (v : V) :
    gradedHyperedgePartialDiff (R := R) v =
      DirectSum.toModule R ℕ (GradedHyperedgeChain (completeFinsetHypergraph V) R) fun n ↦
        DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 1) ∘ₗ
          hyperedgePartialDiff v n := by rfl

@[simp, grind =]
theorem gradedHyperedgePartialDiff_lof (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R n) :
    gradedHyperedgePartialDiff v
        (DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n x) =
      DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 1)
        (hyperedgePartialDiff v n x) := by
  simp [gradedHyperedgePartialDiff_def]

end Ring

section CommRing

variable {V R : Type*} [LinearOrder V] [CommRing R]

private lemma zsmul_unit_neg_one_pow_eq_smul {M : Type*} [AddCommGroup M] [Module R M]
    (k : ℕ) (m : M) : ((-1 : ℤˣ) ^ k) • m = (-1 : R) ^ k • m := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]; congr 1; push_cast; rfl

/-- Under `completeHyperedgeChainEquivExteriorPower`, `hyperedgePartialDeriv v n` coincides with
the coordinate Koszul differential `TauCeti.koszulDifferential (b.coord v) (n + 1)`. -/
theorem completeHyperedgeChainEquivExteriorPower_hyperedgePartialDeriv (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R (n + 1)) :
    completeHyperedgeChainEquivExteriorPower V R n (hyperedgePartialDeriv v n x) =
      TauCeti.koszulDifferential ((Finsupp.basisSingleOne (R := R) (ι := V)).coord v) (n + 1)
        (completeHyperedgeChainEquivExteriorPower V R (n + 1) x) := by
  classical
  let b : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne
  suffices hL :
      (completeHyperedgeChainEquivExteriorPower V R n).toLinearMap ∘ₗ
          hyperedgePartialDeriv (R := R) v n =
        TauCeti.koszulDifferential (b.coord v) (n + 1) ∘ₗ
          (completeHyperedgeChainEquivExteriorPower V R (n + 1)).toLinearMap from
    LinearMap.congr_fun hL x
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
    hyperedgePartialDeriv_single, completeHyperedgeChainEquivExteriorPower_single, one_smul]
  by_cases hv : v ∈ e.1
  · simp only [hv, ↓reduceDIte, map_smul, completeHyperedgeChainEquivExteriorPower_single,
      one_smul]
    rw [b.koszulDifferential_coord_exteriorPower_basis_of_mem (R := R) (s := ⟨e.1, e.card_eq⟩) hv,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      zsmul_unit_neg_one_pow_eq_smul (R := R)]
    rfl
  · simp only [hv, ↓reduceDIte, map_zero]
    exact (b.koszulDifferential_coord_exteriorPower_basis_of_notMem (R := R)
      (s := ⟨e.1, e.card_eq⟩) hv).symm

/-- Under `completeHyperedgeChainEquivExteriorPower`, `hyperedgePartialDiff v n` coincides with
left exterior multiplication `TauCeti.ExteriorAlgebra.wedgeLeft (b v) (n + 1)`. -/
theorem completeHyperedgeChainEquivExteriorPower_hyperedgePartialDiff (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R n) :
    completeHyperedgeChainEquivExteriorPower V R (n + 1) (hyperedgePartialDiff v n x) =
      TauCeti.ExteriorAlgebra.wedgeLeft (Finsupp.basisSingleOne (R := R) (ι := V) v) (n + 1)
        (completeHyperedgeChainEquivExteriorPower V R n x) := by
  classical
  let b : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne
  suffices hL :
      (completeHyperedgeChainEquivExteriorPower V R (n + 1)).toLinearMap ∘ₗ
          hyperedgePartialDiff (R := R) v n =
        TauCeti.ExteriorAlgebra.wedgeLeft (b v) (n + 1) ∘ₗ
          (completeHyperedgeChainEquivExteriorPower V R n).toLinearMap from
    LinearMap.congr_fun hL x
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  apply Subtype.ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
    hyperedgePartialDiff_single, completeHyperedgeChainEquivExteriorPower_single, one_smul,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
  rw [← ExteriorAlgebra.basis_eq_coe_basis (R := R) b ⟨e.1, e.card_eq⟩,
    TauCeti.ExteriorAlgebra.ι_mul_basis (R := R) b v e.1]
  by_cases hv : v ∈ e.1
  · simp [hv]
  · simp only [hv, ↓reduceDIte, ↓reduceIte, map_smul,
      completeHyperedgeChainEquivExteriorPower_single, one_smul, Submodule.coe_smul]
    rw [← ExteriorAlgebra.basis_eq_coe_basis (R := R) b ⟨(insertCompleteEdge e hv).1,
        (insertCompleteEdge e hv).card_eq⟩, val_insertCompleteEdge,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      zsmul_unit_neg_one_pow_eq_smul (R := R)]
    congr 3
    ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hw, hlt⟩ ↦ ⟨Or.inr hw, hlt⟩, fun ⟨hw, hlt⟩ ↦ ⟨hw.resolve_left (ne_of_lt hlt), hlt⟩⟩

/-- Square-zero of hyperedge partial derivatives: $\frac{\partial}{\partial v} \circ
\frac{\partial}{\partial v} = 0$. -/
theorem hyperedgePartialDeriv_comp_self (v : V) (n : ℕ) :
    hyperedgePartialDeriv (R := R) v n ∘ₗ hyperedgePartialDeriv (R := R) v (n + 1) = 0 := by
  refine LinearMap.ext fun x ↦ (completeHyperedgeChainEquivExteriorPower V R n).injective ?_
  simp [completeHyperedgeChainEquivExteriorPower_hyperedgePartialDeriv]

@[simp, grind =]
theorem hyperedgePartialDeriv_hyperedgePartialDeriv (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R (n + 2)) :
    hyperedgePartialDeriv v n (hyperedgePartialDeriv v (n + 1) x) = 0 :=
  LinearMap.congr_fun (hyperedgePartialDeriv_comp_self v n) x

/-- Degreewise anticommutativity of hyperedge partial derivatives. -/
theorem hyperedgePartialDeriv_anticomm (u v : V) (n : ℕ) :
    hyperedgePartialDeriv (R := R) v n ∘ₗ hyperedgePartialDeriv (R := R) u (n + 1) =
      -(hyperedgePartialDeriv (R := R) u n ∘ₗ hyperedgePartialDeriv (R := R) v (n + 1)) := by
  refine LinearMap.ext fun x ↦ (completeHyperedgeChainEquivExteriorPower V R n).injective ?_
  apply Subtype.ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, map_neg,
    Submodule.coe_neg, completeHyperedgeChainEquivExteriorPower_hyperedgePartialDeriv,
    TauCeti.coe_koszulDifferential_apply]
  exact CliffordAlgebra.contractLeft_comm _ _ _

/-- Square-zero of hyperedge partial differentiations: $dv \circ dv = 0$. -/
theorem hyperedgePartialDiff_comp_self (v : V) (n : ℕ) :
    hyperedgePartialDiff (R := R) v (n + 1) ∘ₗ hyperedgePartialDiff (R := R) v n = 0 := by
  refine LinearMap.ext fun x ↦ (completeHyperedgeChainEquivExteriorPower V R (n + 2)).injective ?_
  apply Subtype.ext
  simp [completeHyperedgeChainEquivExteriorPower_hyperedgePartialDiff, ← mul_assoc]

@[simp, grind =]
theorem hyperedgePartialDiff_hyperedgePartialDiff (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R n) :
    hyperedgePartialDiff v (n + 1) (hyperedgePartialDiff v n x) = 0 :=
  LinearMap.congr_fun (hyperedgePartialDiff_comp_self v n) x

/-- Degreewise anticommutativity of hyperedge partial differentiations: $dv \circ du =
-du \circ dv$. -/
theorem hyperedgePartialDiff_anticomm (u v : V) (n : ℕ) :
    hyperedgePartialDiff (R := R) v (n + 1) ∘ₗ hyperedgePartialDiff (R := R) u n =
      -(hyperedgePartialDiff (R := R) u (n + 1) ∘ₗ hyperedgePartialDiff (R := R) v n) := by
  refine LinearMap.ext fun x ↦ (completeHyperedgeChainEquivExteriorPower V R (n + 2)).injective ?_
  apply Subtype.ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, map_neg,
    Submodule.coe_neg, completeHyperedgeChainEquivExteriorPower_hyperedgePartialDiff,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← mul_assoc]
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul]

/-- The graded hyperedge partial derivative squares to zero on $R_*(\Delta[V])$. -/
theorem gradedHyperedgePartialDeriv_comp_self (v : V) :
    gradedHyperedgePartialDeriv (R := R) v ∘ₗ gradedHyperedgePartialDeriv (R := R) v = 0 :=
  DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun x ↦ by rcases k with _ | _ | n <;> simp

@[simp, grind =]
theorem gradedHyperedgePartialDeriv_gradedHyperedgePartialDeriv (v : V)
    (x : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    gradedHyperedgePartialDeriv v (gradedHyperedgePartialDeriv v x) = 0 :=
  LinearMap.congr_fun (gradedHyperedgePartialDeriv_comp_self v) x

/-- Graded hyperedge partial derivatives anticommute on $R_*(\Delta[V])$. -/
theorem gradedHyperedgePartialDeriv_anticomm (u v : V) :
    gradedHyperedgePartialDeriv (R := R) v ∘ₗ gradedHyperedgePartialDeriv (R := R) u =
      -(gradedHyperedgePartialDeriv (R := R) u ∘ₗ gradedHyperedgePartialDeriv (R := R) v) :=
  DirectSum.linearMap_ext _ fun k ↦ LinearMap.ext fun x ↦ by
    rcases k with _ | _ | n
    · simp
    · simp
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
        gradedHyperedgePartialDeriv_lof_succ]
      rw [← map_neg (DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n)]
      exact congrArg _ (LinearMap.congr_fun (hyperedgePartialDeriv_anticomm u v n) x)

/-- The graded hyperedge partial differentiation squares to zero on $R_*(\Delta[V])$. -/
theorem gradedHyperedgePartialDiff_comp_self (v : V) :
    gradedHyperedgePartialDiff (R := R) v ∘ₗ gradedHyperedgePartialDiff (R := R) v = 0 :=
  DirectSum.linearMap_ext _ fun _ ↦ LinearMap.ext fun _ ↦ by simp

@[simp, grind =]
theorem gradedHyperedgePartialDiff_gradedHyperedgePartialDiff (v : V)
    (x : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    gradedHyperedgePartialDiff v (gradedHyperedgePartialDiff v x) = 0 :=
  LinearMap.congr_fun (gradedHyperedgePartialDiff_comp_self v) x

/-- Graded hyperedge partial differentiations anticommute on $R_*(\Delta[V])$. -/
theorem gradedHyperedgePartialDiff_anticomm (u v : V) :
    gradedHyperedgePartialDiff (R := R) v ∘ₗ gradedHyperedgePartialDiff (R := R) u =
      -(gradedHyperedgePartialDiff (R := R) u ∘ₗ gradedHyperedgePartialDiff (R := R) v) :=
  DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
      gradedHyperedgePartialDiff_lof]
    rw [← map_neg
      (DirectSum.lof R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 2))]
    exact congrArg _ (LinearMap.congr_fun (hyperedgePartialDiff_anticomm u v n) x)

private lemma mul_self_eq_zero_of_mem_span {A : Type*} [Ring A] [Algebra R A]
    {S : Set A} (hsq : ∀ a ∈ S, a * a = 0) (hanti : ∀ a ∈ S, ∀ b ∈ S, a * b + b * a = 0)
    {x : A} (hx : x ∈ Submodule.span R S) : x * x = 0 := by
  have hpair : ∀ u ∈ Submodule.span R S, ∀ w ∈ Submodule.span R S, u * w + w * u = 0 :=
    fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | zero => simp
      | smul r u _ ih =>
        exact fun w hw ↦ by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, ih w hw, smul_zero]
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro w hw; rw [add_mul, mul_add]
        rw [show (u₁ * w + u₂ * w) + (w * u₁ + w * u₂) =
          (u₁ * w + w * u₁) + (u₂ * w + w * u₂) by abel, ih₁ w hw, ih₂ w hw, add_zero]
      | mem a ha =>
        intro w hw
        induction hw using Submodule.span_induction with
        | zero => simp
        | smul s w _ ih =>
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, ih, smul_zero]
        | add w₁ w₂ _ _ ih₁ ih₂ =>
          rw [mul_add, add_mul, show (a * w₁ + a * w₂) + (w₁ * a + w₂ * a) =
            (a * w₁ + w₁ * a) + (a * w₂ + w₂ * a) by abel, ih₁, ih₂, add_zero]
        | mem b hb => exact hanti a ha b hb
  induction hx using Submodule.span_induction with
  | zero => simp
  | smul r u _ ih => simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ih]
  | add u w hu hw ihu ihw =>
    rw [add_mul, mul_add, mul_add, show (u * u + u * w) + (w * u + w * w) =
      u * u + (u * w + w * u) + w * w by abel, ihu, hpair u hu w hw, ihw, add_zero, add_zero]
  | mem a ha => exact hsq a ha

omit [LinearOrder V] in
private lemma linearCombination_end_mul_self {M : Type*} [AddCommGroup M] [Module R M]
    (D : V → Module.End R M) (hsq : ∀ v, D v ∘ₗ D v = 0)
    (hanti : ∀ u v, D v ∘ₗ D u = -(D u ∘ₗ D v)) (x : V →₀ R) :
    (Finsupp.linearCombination R D x) * (Finsupp.linearCombination R D x) = 0 :=
  mul_self_eq_zero_of_mem_span (S := Set.range D)
    (by rintro _ ⟨v, rfl⟩; exact hsq v)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; change D u ∘ₗ D v + D v ∘ₗ D u = 0
        rw [hanti u v, add_neg_cancel])
    (by rw [← Finsupp.range_linearCombination R]; exact LinearMap.mem_range_self _ x)

/-- $R$-algebra action of $\mathrm{Ext}_*(V)$ on $R_*(\Delta[V])$ sending `vertexExtGen R v` to
`gradedHyperedgePartialDeriv v`. -/
def extLowerHyperedgeAction :
    ExteriorAlgebra R (V →₀ R) →ₐ[R]
      Module.End R (GradedHyperedgeChain (completeFinsetHypergraph V) R) :=
  ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedHyperedgePartialDeriv (V := V) (R := R)),
      linearCombination_end_mul_self _
        gradedHyperedgePartialDeriv_comp_self gradedHyperedgePartialDeriv_anticomm⟩

@[simp, grind =]
theorem extLowerHyperedgeAction_ι (x : V →₀ R) :
    extLowerHyperedgeAction (ExteriorAlgebra.ι R x) =
      Finsupp.linearCombination R (gradedHyperedgePartialDeriv (V := V) (R := R)) x :=
  ExteriorAlgebra.lift_ι_apply R _ _ x

@[simp, grind =]
theorem extLowerHyperedgeAction_vertexExtGen (v : V) :
    extLowerHyperedgeAction (vertexExtGen R v) = gradedHyperedgePartialDeriv v := by
  simp [vertexExtGen_def]

/-- $R$-algebra action of $\mathrm{Ext}^*(V)$ on $R_*(\Delta[V])$ sending `vertexExtGen R v` to
`gradedHyperedgePartialDiff v`. -/
def extUpperHyperedgeAction :
    ExteriorAlgebra R (V →₀ R) →ₐ[R]
      Module.End R (GradedHyperedgeChain (completeFinsetHypergraph V) R) :=
  ExteriorAlgebra.lift R
    ⟨Finsupp.linearCombination R (gradedHyperedgePartialDiff (V := V) (R := R)),
      linearCombination_end_mul_self _
        gradedHyperedgePartialDiff_comp_self gradedHyperedgePartialDiff_anticomm⟩

@[simp, grind =]
theorem extUpperHyperedgeAction_ι (x : V →₀ R) :
    extUpperHyperedgeAction (ExteriorAlgebra.ι R x) =
      Finsupp.linearCombination R (gradedHyperedgePartialDiff (V := V) (R := R)) x :=
  ExteriorAlgebra.lift_ι_apply R _ _ x

@[simp, grind =]
theorem extUpperHyperedgeAction_vertexExtGen (v : V) :
    extUpperHyperedgeAction (vertexExtGen R v) = gradedHyperedgePartialDiff v := by
  simp [vertexExtGen_def]

end CommRing

end HyperedgeOperators

end HyperedgeChains

/-! ### 3. Differential Characterization of Simplicial and Independence Hypergraphs -/

section SubclassCharacterization

section MapsToForward

variable {V R : Type*} [LinearOrder V] [Ring R]

/-- On any simplicial hypergraph `H`, $\frac{\partial}{\partial v}$ maps $R_{n+1}(\mathcal{H})$
into $R_n(\mathcal{H})$ for all `v` and `n`. -/
theorem IsSimplicialHypergraph.mapsTo_hyperedgePartialDeriv {H : Hypergraph V}
    (hH : IsSimplicialHypergraph H) (v : V) (n : ℕ) :
    Set.MapsTo (hyperedgePartialDeriv (R := R) v n)
      (hyperedgeSubmodule H R (n + 1)) (hyperedgeSubmodule H R n) :=
  mapsTo_supported_of_single _ fun e he ↦ by
    rw [hyperedgePartialDeriv_single]
    split_ifs with hv
    · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1
        (hH.2 he (eraseCompleteEdge e hv).nonempty (Finset.erase_subset v e.1)))
    · exact zero_mem _

/-- On any independence hypergraph `H`, $dv$ maps $R_n(\mathcal{H})$ into $R_{n+1}(\mathcal{H})$
for all `v` and `n`. -/
theorem IsIndependenceHypergraph.mapsTo_hyperedgePartialDiff {H : Hypergraph V}
    (hH : IsIndependenceHypergraph H) (v : V) (n : ℕ) :
    Set.MapsTo (hyperedgePartialDiff (R := R) v n)
      (hyperedgeSubmodule H R n) (hyperedgeSubmodule H R (n + 1)) :=
  mapsTo_supported_of_single _ fun e he ↦ by
    rw [hyperedgePartialDiff_single]
    split_ifs with hv
    · exact zero_mem _
    · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1
        (hH.2 he (Finset.subset_insert v e.1)))

/-- Induced vertex partial derivative $\frac{\partial}{\partial v} : R_{n+1}(\mathcal{K}) \to
R_n(\mathcal{K})$ on a simplicial complex `K`. -/
def simplicialHyperedgePartialDeriv (K : PreAbstractSimplicialComplex V) (v : V) (n : ℕ) :
    HyperedgeChain (simplicialToHypergraph K) R (n + 1) →ₗ[R]
      HyperedgeChain (simplicialToHypergraph K) R n :=
  (hyperedgeChainEquivSubmodule (simplicialToHypergraph K) R n).symm.toLinearMap ∘ₗ
    (hyperedgePartialDeriv (R := R) v n).restrict
      ((isSimplicialHypergraph_simplicialToHypergraph K).mapsTo_hyperedgePartialDeriv v n) ∘ₗ
      (hyperedgeChainEquivSubmodule (simplicialToHypergraph K) R (n + 1)).toLinearMap

@[simp]
theorem hyperedgeChainEmbed_simplicialHyperedgePartialDeriv
    (K : PreAbstractSimplicialComplex V) (v : V) (n : ℕ)
    (x : HyperedgeChain (simplicialToHypergraph K) R (n + 1)) :
    hyperedgeChainEmbed (simplicialToHypergraph K) R n
        (simplicialHyperedgePartialDeriv K v n x) =
      hyperedgePartialDeriv v n
        (hyperedgeChainEmbed (simplicialToHypergraph K) R (n + 1) x) := by
  simp only [simplicialHyperedgePartialDeriv, hyperedgeChainEmbed, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, LinearEquiv.apply_symm_apply]
  rfl

/-- Induced vertex partial differentiation $dv : R_n(\mathcal{L}) \to R_{n+1}(\mathcal{L})$ on an
independence hypergraph `L`. -/
def independenceHyperedgePartialDiff (L : IndependenceHypergraph V) (v : V) (n : ℕ) :
    HyperedgeChain L.toHypergraph R n →ₗ[R] HyperedgeChain L.toHypergraph R (n + 1) :=
  (hyperedgeChainEquivSubmodule L.toHypergraph R (n + 1)).symm.toLinearMap ∘ₗ
    (hyperedgePartialDiff (R := R) v n).restrict
      ((isIndependenceHypergraph_toHypergraph L).mapsTo_hyperedgePartialDiff v n) ∘ₗ
      (hyperedgeChainEquivSubmodule L.toHypergraph R n).toLinearMap

@[simp]
theorem hyperedgeChainEmbed_independenceHyperedgePartialDiff
    (L : IndependenceHypergraph V) (v : V) (n : ℕ)
    (x : HyperedgeChain L.toHypergraph R n) :
    hyperedgeChainEmbed L.toHypergraph R (n + 1)
        (independenceHyperedgePartialDiff L v n x) =
      hyperedgePartialDiff v n (hyperedgeChainEmbed L.toHypergraph R n x) := by
  simp only [independenceHyperedgePartialDiff, hyperedgeChainEmbed, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, LinearEquiv.apply_symm_apply]
  rfl

end MapsToForward

section Lemma31

variable {V R : Type*} [LinearOrder V] [CommRing R] [Nontrivial R]

private lemma neg_one_pow_ne_zero (k : ℕ) : (-1 : R) ^ k ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) <| by
    calc (1 : R) = ((-1 : R) ^ k) * ((-1 : R) ^ k) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = 0 := by rw [h, zero_mul]

/-- A finset hypergraph `H` is a simplicial complex if and only if $\frac{\partial}{\partial v}$
maps $R_{n+1}(\mathcal{H})$ into $R_n(\mathcal{H})$ for all `v : V` and `n : ℕ`. -/
theorem isSimplicialHypergraph_iff_mapsTo_hyperedgePartialDeriv {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) :
    IsSimplicialHypergraph H ↔
      ∀ (v : V) (n : ℕ), Set.MapsTo (hyperedgePartialDeriv (R := R) v n)
        (hyperedgeSubmodule H R (n + 1)) (hyperedgeSubmodule H R n) := by
  classical
  refine ⟨fun h v n ↦ h.mapsTo_hyperedgePartialDeriv v n, fun hmaps ↦ ⟨hH, ?_⟩⟩
  have herase : ∀ {σ : Finset V} {v : V}, σ ∈ finEdges H → v ∈ σ → (σ.erase v).Nonempty →
      σ.erase v ∈ finEdges H := fun {σ v} hσ hv hne ↦ by
    have hcard_erase : 1 ≤ (σ.erase v).card := Finset.one_le_card.mpr hne
    let n : ℕ := (σ.erase v).card - 1
    have hσcard : σ.card = (n + 1) + 1 := by
      have := Finset.card_erase_add_one hv; omega
    let e : EdgeOfDim (completeFinsetHypergraph V) (n + 1) :=
      ⟨σ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr hσ.1, hσcard⟩
    have hmem := hmaps v n (Finsupp.single_mem_supported R (1 : R) hσ :
      Finsupp.single e (1 : R) ∈ hyperedgeSubmodule H R (n + 1))
    rw [hyperedgePartialDeriv_single, dite_eq_left_of_eq_true (eq_true hv)] at hmem
    have hsupp : eraseCompleteEdge e hv ∈
        ((-1 : R) ^ (e.1.filter (· < v)).card •
          Finsupp.single (eraseCompleteEdge e hv) (1 : R)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
      exact neg_one_pow_ne_zero _
    exact hmem hsupp
  suffices hind : ∀ (d : ℕ) {σ τ : Finset V}, (σ \ τ).card = d →
      σ ∈ finEdges H → τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H from
    fun σ τ hσ hτ hτσ ↦ hind _ rfl hσ hτ hτσ
  intro d
  induction d with
  | zero =>
    intro σ τ hd hσ _ hτσ
    obtain rfl : τ = σ := Finset.Subset.antisymm hτσ
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd))
    exact hσ
  | succ d ih =>
    intro σ τ hd hσ hτ hτσ
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (σ \ τ).card by omega)
    obtain ⟨hvσ, hvτ⟩ := Finset.mem_sdiff.mp hv
    have hτsub : τ ⊆ σ.erase v := Finset.subset_erase.mpr ⟨hτσ, hvτ⟩
    have hsdiff : (σ.erase v) \ τ = (σ \ τ).erase v := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    exact ih (by rw [hsdiff, Finset.card_erase_of_mem hv]; omega)
      (herase hσ hvσ (hτ.mono hτsub)) hτ hτsub

/-- A finset hypergraph `H` is an independence hypergraph if and only if $dv$ maps
$R_n(\mathcal{H})$ into $R_{n+1}(\mathcal{H})$ for all `v : V` and `n : ℕ`. -/
theorem isIndependenceHypergraph_iff_mapsTo_hyperedgePartialDiff {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) :
    IsIndependenceHypergraph H ↔
      ∀ (v : V) (n : ℕ), Set.MapsTo (hyperedgePartialDiff (R := R) v n)
        (hyperedgeSubmodule H R n) (hyperedgeSubmodule H R (n + 1)) := by
  classical
  refine ⟨fun h v n ↦ h.mapsTo_hyperedgePartialDiff v n, fun hmaps ↦ ⟨hH, ?_⟩⟩
  have hins : ∀ {σ : Finset V} {v : V}, σ ∈ finEdges H → v ∉ σ → insert v σ ∈ finEdges H :=
      fun {σ v} hσ hv ↦ by
    have hcard : 1 ≤ σ.card := Finset.one_le_card.mpr hσ.1
    let n : ℕ := σ.card - 1
    let e : EdgeOfDim (completeFinsetHypergraph V) n :=
      ⟨σ, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr hσ.1, by omega⟩
    have hmem := hmaps v n (Finsupp.single_mem_supported R (1 : R) hσ :
      Finsupp.single e (1 : R) ∈ hyperedgeSubmodule H R n)
    rw [hyperedgePartialDiff_single, dite_eq_right_of_eq_false (eq_false hv)] at hmem
    have hsupp : insertCompleteEdge e hv ∈
        ((-1 : R) ^ (e.1.filter (· < v)).card •
          Finsupp.single (insertCompleteEdge e hv) (1 : R)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
      exact neg_one_pow_ne_zero _
    exact hmem hsupp
  suffices hind : ∀ (d : ℕ) {σ τ : Finset V}, (τ \ σ).card = d →
      σ ∈ finEdges H → σ ⊆ τ → τ ∈ finEdges H from
    fun σ τ hσ hστ ↦ hind _ rfl hσ hστ
  intro d
  induction d with
  | zero =>
    intro σ τ hd hσ hστ
    obtain rfl : σ = τ := Finset.Subset.antisymm hστ
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd))
    exact hσ
  | succ d ih =>
    intro σ τ hd hσ hστ
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (τ \ σ).card by omega)
    obtain ⟨hvτ, hvσ⟩ := Finset.mem_sdiff.mp hv
    have hsdiff : τ \ insert v σ = (τ \ σ).erase v := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    exact ih (by rw [hsdiff, Finset.card_erase_of_mem hv]; omega)
      (hins hσ hvσ) (Finset.insert_subset hvτ hστ)

end Lemma31

end SubclassCharacterization

end

end Papers.arxiv_2310_13449

end

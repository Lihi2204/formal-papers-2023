module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dagur Asgeirsson, "Towards solid abelian groups: A formal proof of Nöbeling's theorem",
arXiv:2309.07252, https://arxiv.org/abs/2309.07252 (published in 15th International Conference on
Interactive Theorem Proving (ITP 2024), DOI: 10.4230/LIPIcs.ITP.2024.6). Original paper copyright
(c) 2023 Dagur Asgeirsson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Category.Profinite.Nobeling.Induction
public import Papers.arxiv_2309_07252.Induction
public import Papers.arxiv_2309_07252.Span

/-!
# Nöbeling's Theorem and Concrete Profinite Witnesses

This module assembles the main results of Section 4 (`\ref{sec:theorem}`) and Section 5
(`\ref{sec:formalisation}`) of `nobeling.tex` (`arXiv:2309.07252`):
the closed clopen-indicator embedding $S \hookrightarrow \prod_{U \in \mathrm{Clopen}(S)} \{0, 1\}$,
Lemma `\label{NobelingClosed}` (freeness of $C(S, \mathbb{Z})$ and
$\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ for closed $S \subseteq \prod_{i \in I} \{0, 1\}$),
Theorem `\label{Nobeling}` / Listing `\ref{list:nobeling}` (Nöbeling's theorem for every
profinite space $S$), explicit $\mathbb{Z}$-bases, and non-vacuity witnesses on the infinite
Cantor space $\prod_{n \in \mathbb{N}} \{0, 1\}$.

## Main declarations

- `Papers.arxiv_2309_07252.clopenIndicator_isClosedEmbedding`: the clopen-indicator map
  $S \to \prod_{U \in \mathrm{Clopen}(S)} \{0, 1\}$ is a closed embedding.
- `Papers.arxiv_2309_07252.goodProductsBasis`: explicit $\mathbb{Z}$-basis of
  $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ indexed by `GoodProducts S`.
- `Papers.arxiv_2309_07252.goodProductsContinuousMapBasis`: explicit $\mathbb{Z}$-basis of
  $C(S, \mathbb{Z})$ indexed by `GoodProducts S`.
- `Papers.arxiv_2309_07252.free_locallyConstant_of_closed_subset`,
  `Papers.arxiv_2309_07252.free_continuousMap_of_closed_subset`: Lemma `\label{NobelingClosed}`
  — for any index set $I$ and any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, both
  $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ and $C(S, \mathbb{Z})$ are free $\mathbb{Z}$-modules.
- `Papers.arxiv_2309_07252.nobeling_locallyConstant`,
  `Papers.arxiv_2309_07252.nobeling_continuousMap`: Theorem `\label{Nobeling}` /
  Listing `\ref{list:nobeling}` — for every profinite space $S$, both
  $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ and $C(S, \mathbb{Z})$ are free $\mathbb{Z}$-modules.
- `Papers.arxiv_2309_07252.cantorProfinite`,
  `Papers.arxiv_2309_07252.infinite_cantorProfinite`,
  `Papers.arxiv_2309_07252.free_continuousMap_cantor`,
  `Papers.arxiv_2309_07252.linearIndependent_cantorCoordIndicators`: intended-domain non-vacuity
  witnesses on the infinite Cantor space $\prod_{n \in \mathbb{N}} \{0, 1\}$, demonstrating
  an explicit infinite linearly independent family inside the free $\mathbb{Z}$-module
  $C(\{0, 1\}^{\mathbb{N}}, \mathbb{Z})$.

## Source correspondence

All references are to `nobeling.tex` (`arXiv:2309.07252`):
- Section 4 (`\label{sec:theorem}`, lines 272–288):
  - Clopen closed embedding (lines 280–284): `clopenIndicator_isClosedEmbedding`.
  - Lemma `\label{NobelingClosed}` (lines 286–288): `goodProductsBasis`,
    `goodProductsContinuousMapBasis`, `free_locallyConstant_of_closed_subset`,
    `free_continuousMap_of_closed_subset`.
  - Theorem `\label{Nobeling}` (lines 275–277) and Section 5 Listing `\ref{list:nobeling}`
    (lines 696–699): `nobeling_locallyConstant`, `nobeling_continuousMap`.
-/

@[expose] public section

open Profinite.NobelingProof

namespace Papers.arxiv_2309_07252

universe u

section MainTheorem

/-- The indicator map $S \to \prod_{U \in \mathrm{Clopen}(S)} \{0, 1\}$ sending $s \in S$ to
the family of indicators of clopen subsets of $S$ is a closed embedding. -/
theorem clopenIndicator_isClosedEmbedding (S : Profinite.{u}) :
    Topology.IsClosedEmbedding (Profinite.Nobeling.ι S) :=
  Profinite.Nobeling.isClosedEmbedding S

/-- For any well-ordered index set $I$ and any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$,
the evaluations of good products $E(S)$ form a $\mathbb{Z}$-basis of
$\mathrm{LocallyConstant}\; S\; \mathbb{Z}$. -/
noncomputable def goodProductsBasis {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (S : Set (I → Bool)) (hS : IsClosed S) :
    Module.Basis (GoodProducts S) ℤ (LocallyConstant S ℤ) :=
  GoodProducts.Basis S hS

/-- For any well-ordered index set $I$ and any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$,
the evaluations of good products $E(S)$ form a $\mathbb{Z}$-basis of $C(S, \mathbb{Z})$. -/
noncomputable def goodProductsContinuousMapBasis {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (S : Set (I → Bool)) (hS : IsClosed S) :
    Module.Basis (GoodProducts S) ℤ C(S, ℤ) :=
  Module.Basis.mk
    (goodProducts_linearIndependent_continuousMap_closed S hS)
    (goodProducts_span_continuousMap_closed S hS)

/-- For any index set $I$ and any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the
$\mathbb{Z}$-module $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ is free. -/
theorem free_locallyConstant_of_closed_subset {I : Type u} (S : Set (I → Bool)) (hS : IsClosed S) :
    Module.Free ℤ (LocallyConstant S ℤ) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  exact Module.Free.of_basis (goodProductsBasis S hS)

/-- For any index set $I$ and any closed subset $S \subseteq \prod_{i \in I} \{0, 1\}$, the
abelian group $C(S, \mathbb{Z})$ of continuous maps from $S$ to $\mathbb{Z}$ is a free
$\mathbb{Z}$-module. -/
theorem free_continuousMap_of_closed_subset {I : Type u} (S : Set (I → Bool)) (hS : IsClosed S) :
    Module.Free ℤ C(S, ℤ) :=
  Module.Free.of_equiv' (free_locallyConstant_of_closed_subset S hS)
    (continuousMapIntLinearEquiv S).symm

/-- Nöbeling's theorem (locally constant formulation): for every profinite space $S$, the
$\mathbb{Z}$-module $\mathrm{LocallyConstant}\; S\; \mathbb{Z}$ is free. -/
theorem nobeling_locallyConstant (S : Profinite.{u}) :
    Module.Free ℤ (LocallyConstant S ℤ) :=
  LocallyConstant.freeOfProfinite S

/-- Nöbeling's theorem (continuous map formulation): for every profinite space $S$, the abelian
group $C(S, \mathbb{Z})$ of continuous maps from $S$ to $\mathbb{Z}$ is a free
$\mathbb{Z}$-module. -/
theorem nobeling_continuousMap (S : Profinite.{u}) :
    Module.Free ℤ C(S, ℤ) :=
  Module.Free.of_equiv' (nobeling_locallyConstant S) (continuousMapIntLinearEquiv S).symm

end MainTheorem

section CantorWitness

/-- The Cantor space $\prod_{n \in \mathbb{N}} \{0, 1\}$ as a concrete infinite profinite space. -/
def cantorProfinite : Profinite.{0} :=
  Profinite.of (ℕ → Bool)

/-- The Cantor space `cantorProfinite` is infinite. -/
theorem infinite_cantorProfinite : Infinite cantorProfinite :=
  inferInstanceAs (Infinite (ℕ → Bool))

/-- Nöbeling's theorem instantiated on the infinite Cantor space: $C(\{0, 1\}^{\mathbb{N}},
\mathbb{Z})$ is a free $\mathbb{Z}$-module. -/
theorem free_continuousMap_cantor : Module.Free ℤ C(cantorProfinite, ℤ) :=
  nobeling_continuousMap cantorProfinite

/-- The coordinate indicator maps $f_n(x) = \mathbf{1}_{x_n = \mathrm{true}}$ in
$C(\{0, 1\}^{\mathbb{N}}, \mathbb{Z})$ form an infinite $\mathbb{Z}$-linearly independent
family, witnessing that $C(\{0, 1\}^{\mathbb{N}}, \mathbb{Z})$ is a free abelian group of
infinite rank. -/
theorem linearIndependent_cantorCoordIndicators :
    LinearIndependent ℤ
      (fun n : ℕ ↦ (⟨fun x : cantorProfinite ↦ if x n then (1 : ℤ) else 0,
        (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℤ) else 0)).comp
          (continuous_apply n)⟩ : C(cantorProfinite, ℤ))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let x : cantorProfinite := (fun n ↦ decide (n = i) : ℕ → Bool)
  have hx := DFunLike.congr_fun hsum x
  change (∑ c ∈ s, g c • (⟨fun y : cantorProfinite ↦ if y c then (1 : ℤ) else 0,
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℤ) else 0)).comp
      (continuous_apply c)⟩ : C(cantorProfinite, ℤ))) x = (0 : C(cantorProfinite, ℤ)) x at hx
  rw [ContinuousMap.sum_apply, ContinuousMap.zero_apply] at hx
  have hterm : ∀ j ∈ s,
      (g j • (⟨fun y : cantorProfinite ↦ if y j then (1 : ℤ) else 0,
        (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℤ) else 0)).comp
          (continuous_apply j)⟩ : C(cantorProfinite, ℤ))) x =
        if j = i then g i else 0 := by
    intro j _
    change g j * (if x j = true then (1 : ℤ) else 0) = if j = i then g i else 0
    by_cases hji : j = i
    · subst hji
      simp [x]
    · simp [x, hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, ite_eq_left hi] at hx
  exact hx

end CantorWitness

end Papers.arxiv_2309_07252

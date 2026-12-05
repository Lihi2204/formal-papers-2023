module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Cloet, Louise Arno, Desmond Kabus,
   Joeri Van der Veken, Alexander V. Panfilov, Hans Dierckx, "Scroll Waves and Filaments in
   excitable Media of higher spatial Dimension", arXiv:2304.14861,
   https://arxiv.org/abs/2304.14861, DOI: https://doi.org/10.1103/PhysRevLett.131.208401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuum and Discrete Reaction-Diffusion Networks and FitzHugh–Nagumo Dynamics

This file formalizes the reaction-diffusion equations, Cartesian network discretization, and
FitzHugh–Nagumo excitation model from Cloet et al. (`arXiv:2304.14861`,
*Phys. Rev. Lett.* 131, 208401, 2023), under standard Lean axioms:

1. **Continuum reaction-diffusion equation (Eq. 1)**: `∂_t u = P Δ_N u + F(u)` on
   `EuclideanSpace ℝ (Fin N)` with state vector `Fin S → ℝ`, diagonal diffusivity matrix
   `Matrix.diagonal P`, and Euclidean Laplacian `Δ`.
2. **Discrete `2N`-neighbor Cartesian lattice graph and network RDE (Fig. 1, Eq. 2)**:
   `latticeGraph N : SimpleGraph (Fin N → ℤ)` (reusing `SimpleGraph.intLatticeGraph` from
   `PaperLib.Combinatorics.Grid.IntLattice`) with degree `2 * N`, finite-difference Laplacian
   stencil with weight `1 / h ^ 2`, specialization of the general graph reaction-diffusion network,
   and second-order Taylor convergence of the discrete RHS to `continuumRDERhs` as `h → 0`.
3. **FitzHugh–Nagumo (FHN) model (Eq. 11)**: kinetics `f = ε⁻¹ (u + u³ / 3 - v)`,
   `g = ε (u - a v + b)`, diffusivity `P = ![1, 0]`, paper parameters `(0.3, 0.5, 0.68)`,
   vanishing second-component diffusion, and existence/uniqueness of the steady state.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14861

open InnerProductSpace Laplacian Filter Matrix SimpleGraph
open scoped Topology

/-! ## Continuum Reaction-Diffusion Equation (Eq. 1) -/

/-- Right-hand side of the continuum reaction-diffusion equation (Eq. 1):
`(Matrix.diagonal P).mulVec (Δ u r) + F (u r)` for state vector `u : EuclideanSpace ℝ (Fin N) →
Fin S → ℝ`, diffusivity diagonal `P : Fin S → ℝ`, and local excitation `F`. -/
def continuumRDERhs {N S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)) (r : EuclideanSpace ℝ (Fin N)) : Fin S → ℝ :=
  (Matrix.diagonal P).mulVec (Δ u r) + F (u r)

/-- Componentwise evaluation of `continuumRDERhs`. -/
@[simp]
theorem continuumRDERhs_apply {N S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)) (r : EuclideanSpace ℝ (Fin N)) (s : Fin S) :
    continuumRDERhs P F u r s = P s * Δ u r s + F (u r) s := by
  simp [continuumRDERhs, Matrix.mulVec_diagonal]

/-- Componentwise commutation of the Euclidean Laplacian with coordinate projections when `u` is
`C²` at `r`. -/
theorem laplacian_comp_proj {N S : ℕ} {u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    {r : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u r) (s : Fin S) :
    Δ u r s = Δ (fun x ↦ u x s) r := by
  let π : (Fin S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
  have h := hu.laplacian_CLM_comp_left (l := π)
  exact h.symm

/-- Componentwise form of `continuumRDERhs` using scalar component Laplacians when `u` is `C²`
at `r`. -/
theorem continuumRDERhs_eq_componentwise {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) {u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    {r : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u r) (s : Fin S) :
    continuumRDERhs P F u r s = P s * Δ (fun x ↦ u x s) r + F (u r) s := by
  rw [continuumRDERhs_apply, laplacian_comp_proj hu s]

/-- Solution predicate for the continuum reaction-diffusion equation (Eq. 1) on time set
`T : Set ℝ` and spatial domain `Ω : Set (EuclideanSpace ℝ (Fin N))`, requiring spatial `C²`
regularity on `T × Ω`. -/
def IsContinuumRDESolution {N S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (T : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)) : Prop :=
  (∀ t ∈ T, ∀ r ∈ Ω, ContDiffAt ℝ 2 (u t) r) ∧
    ∀ t ∈ T, ∀ r ∈ Ω, HasDerivAt (fun τ ↦ u τ r) (continuumRDERhs P F (u t) r) t

/-- Characterization of `IsContinuumRDESolution`. -/
theorem isContinuumRDESolution_iff {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (T : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)) :
    IsContinuumRDESolution P F T Ω u ↔
      (∀ t ∈ T, ∀ r ∈ Ω, ContDiffAt ℝ 2 (u t) r) ∧
        ∀ t ∈ T, ∀ r ∈ Ω, HasDerivAt (fun τ ↦ u τ r) (continuumRDERhs P F (u t) r) t :=
  Iff.rfl

/-- Spatial `C²` regularity at `(t, r) ∈ T × Ω` extracted from `IsContinuumRDESolution`. -/
theorem IsContinuumRDESolution.contDiffAt {N S : ℕ} {P : Fin S → ℝ}
    {F : (Fin S → ℝ) → (Fin S → ℝ)} {T : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    (hu : IsContinuumRDESolution P F T Ω u) {t : ℝ} (ht : t ∈ T)
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ Ω) :
    ContDiffAt ℝ 2 (u t) r :=
  hu.1 t ht r hr

/-- Time-derivative PDE identity at `(t, r) ∈ T × Ω` extracted from `IsContinuumRDESolution`. -/
theorem IsContinuumRDESolution.hasDerivAt {N S : ℕ} {P : Fin S → ℝ}
    {F : (Fin S → ℝ) → (Fin S → ℝ)} {T : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    (hu : IsContinuumRDESolution P F T Ω u) {t : ℝ} (ht : t ∈ T)
    {r : EuclideanSpace ℝ (Fin N)} (hr : r ∈ Ω) :
    HasDerivAt (fun τ ↦ u τ r) (continuumRDERhs P F (u t) r) t :=
  hu.2 t ht r hr

/-- Equivalence between `IsContinuumRDESolution` and componentwise PDE time derivatives for
spatially `C²` fields. -/
theorem isContinuumRDESolution_iff_componentwise {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (T : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    (hu : ∀ t ∈ T, ∀ r ∈ Ω, ContDiffAt ℝ 2 (u t) r) :
    IsContinuumRDESolution P F T Ω u ↔
      ∀ t ∈ T, ∀ r ∈ Ω, ∀ s : Fin S,
        HasDerivAt (fun τ ↦ u τ r s) (P s * Δ (fun x ↦ u t x s) r + F (u t r) s) t := by
  rw [isContinuumRDESolution_iff]
  constructor
  · intro ⟨_, h⟩ t ht r hr s
    have hcomp := (hasDerivAt_pi.mp (h t ht r hr)) s
    rwa [continuumRDERhs_eq_componentwise P F (hu t ht r hr) s] at hcomp
  · intro h
    refine ⟨hu, fun t ht r hr ↦ hasDerivAt_pi.mpr fun s ↦ ?_⟩
    rw [continuumRDERhs_eq_componentwise P F (hu t ht r hr) s]
    exact h t ht r hr s

/-- Spatially homogeneous solutions of the local ODE `w' = F(w)` satisfy the continuum RDE. -/
theorem isContinuumRDESolution_spatiallyHomogeneous {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (T : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {w : ℝ → (Fin S → ℝ)} (hw : ∀ t ∈ T, HasDerivAt w (F (w t)) t) :
    IsContinuumRDESolution P F T Ω (fun t _ ↦ w t) := by
  rw [isContinuumRDESolution_iff]
  refine ⟨fun _ _ _ _ ↦ contDiffAt_const, fun t ht r _ ↦ ?_⟩
  have hconst : continuumRDERhs P F (fun _ ↦ w t) r = F (w t) := by
    ext s
    simp [continuumRDERhs_apply]
  rw [hconst]
  exact hw t ht

/-- Explicit spatially non-constant solution `u(r, t)_s = ‖r‖² + 2 N P_s t` of the pure
diffusion equation (`F = 0`), witnessing non-vacuity of `IsContinuumRDESolution`. -/
theorem isContinuumRDESolution_pureDiffusion_quad (N S : ℕ) (P : Fin S → ℝ) :
    IsContinuumRDESolution P 0 Set.univ (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
      (fun t r s ↦ ‖r‖ ^ 2 + 2 * (N : ℝ) * P s * t) := by
  have hcd : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))),
      ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ fun s' : Fin S ↦
        ‖x‖ ^ 2 + 2 * (N : ℝ) * P s' * t) r := by
    intro t _ r _
    refine contDiffAt_pi.mpr fun s' ↦ ?_
    exact ((contDiff_norm_sq ℝ).contDiffAt).add contDiffAt_const
  rw [isContinuumRDESolution_iff]
  refine ⟨hcd, fun t _ r _ ↦ ?_⟩
  refine hasDerivAt_pi.mpr fun s ↦ ?_
  rw [continuumRDERhs_eq_componentwise P 0 (hcd t (Set.mem_univ t) r (Set.mem_univ r)) s]
  have hadd : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 + 2 * (N : ℝ) * P s * t) =
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) +
        fun _ ↦ 2 * (N : ℝ) * P s * t := rfl
  rw [hadd, ContDiffAt.laplacian_add ((contDiff_norm_sq ℝ).contDiffAt) contDiffAt_const]
  simp only [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, laplacian_const,
    Pi.zero_apply, add_zero]
  exact ((hasDerivAt_const t (‖r‖ ^ 2)).add
    ((hasDerivAt_id t).const_mul (2 * (N : ℝ) * P s))).congr_deriv (by ring)

/-! ## Discrete `2N`-Neighbor Lattice Graph and Network RDE (Fig. 1, Eq. 2) -/

/-- The `2N`-neighbor Cartesian lattice graph on `Fin N → ℤ` (Fig. 1), defined via canonical
`SimpleGraph.intLatticeGraph`: two lattice nodes are adjacent iff they differ by a single unit
step `± e_k` along some coordinate axis `k : Fin N`. -/
public abbrev latticeGraph (N : ℕ) : SimpleGraph (Fin N → ℤ) :=
  SimpleGraph.intLatticeGraph N

/-- Adjacency characterization for `latticeGraph`. -/
theorem latticeGraph_adj_iff (N : ℕ) (i j : Fin N → ℤ) :
    (latticeGraph N).Adj i j ↔
      ∃ k : Fin N, j = i + Pi.single k 1 ∨ j = i - Pi.single k 1 := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def,
    Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Combinatorics.Grid.intAxisPoint_def]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr rfl⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩

/-- Every vertex in `latticeGraph N` has exact degree `2 * N`. -/
theorem latticeGraph_degree_eq (N : ℕ) (i : Fin N → ℤ) :
    (latticeGraph N).degree i = 2 * N :=
  SimpleGraph.intLatticeGraph_degree i

/-- Discrete Laplacian on a locally finite simple graph `G` with lattice spacing `h`. -/
def graphLaplacian {V : Type*} {S : ℕ} (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] (u : V → (Fin S → ℝ)) (h : ℝ) : Fin S → ℝ :=
  ∑ j ∈ G.neighborFinset i, (1 / h ^ 2) • (u j - u i)

/-- Componentwise evaluation of `graphLaplacian`. -/
@[simp]
theorem graphLaplacian_apply {V : Type*} {S : ℕ} (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] (u : V → (Fin S → ℝ)) (h : ℝ) (s : Fin S) :
    graphLaplacian G i u h s = ∑ j ∈ G.neighborFinset i, (h ^ 2)⁻¹ * (u j s - u i s) := by
  simp [graphLaplacian]

/-- Right-hand side of the reaction-diffusion network equation (Eq. 2) on a general locally
finite simple graph `G`. -/
def graphNetworkRDERhs {V : Type*} {S : ℕ} (G : SimpleGraph V) (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (u : V → (Fin S → ℝ)) (h : ℝ) (i : V)
    [Fintype (G.neighborSet i)] : Fin S → ℝ :=
  (Matrix.diagonal P).mulVec (graphLaplacian G i u h) + F (u i)

/-- Componentwise evaluation of `graphNetworkRDERhs`. -/
@[simp]
theorem graphNetworkRDERhs_apply {V : Type*} {S : ℕ} (G : SimpleGraph V) (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (u : V → (Fin S → ℝ)) (h : ℝ) (i : V)
    [Fintype (G.neighborSet i)] (s : Fin S) :
    graphNetworkRDERhs G P F u h i s = P s * graphLaplacian G i u h s + F (u i) s := by
  simp [graphNetworkRDERhs, Matrix.mulVec_diagonal]

/-- Discrete network Laplacian on the `2N`-neighbor Cartesian lattice `latticeGraph N`
(Eq. 2, Fig. 1). -/
def discreteNetworkLaplacian {N S : ℕ} (u : (Fin N → ℤ) → (Fin S → ℝ)) (h : ℝ)
    (i : Fin N → ℤ) : Fin S → ℝ :=
  graphLaplacian (latticeGraph N) i u h

/-- Specialization identity relating `discreteNetworkLaplacian` to `graphLaplacian`. -/
theorem discreteNetworkLaplacian_eq_graphLaplacian {N S : ℕ} (u : (Fin N → ℤ) → (Fin S → ℝ))
    (h : ℝ) (i : Fin N → ℤ) :
    discreteNetworkLaplacian u h i = graphLaplacian (latticeGraph N) i u h := by
  simp [discreteNetworkLaplacian]

/-- Componentwise evaluation of `discreteNetworkLaplacian`. -/
@[simp]
theorem discreteNetworkLaplacian_apply {N S : ℕ} (u : (Fin N → ℤ) → (Fin S → ℝ))
    (h : ℝ) (i : Fin N → ℤ) (s : Fin S) :
    discreteNetworkLaplacian u h i s =
      ∑ j ∈ (latticeGraph N).neighborFinset i, (h ^ 2)⁻¹ * (u j s - u i s) := by
  rw [discreteNetworkLaplacian_eq_graphLaplacian, graphLaplacian_apply]

/-- Sum-over-coordinate-directions expansion of `discreteNetworkLaplacian`. -/
theorem discreteNetworkLaplacian_eq_sum_dirs {N S : ℕ} (u : (Fin N → ℤ) → (Fin S → ℝ))
    (h : ℝ) (i : Fin N → ℤ) :
    discreteNetworkLaplacian u h i =
      ∑ k : Fin N,
        (1 / h ^ 2) • (u (i + Pi.single k 1) + u (i - Pi.single k 1) - (2 : ℝ) • u i) := by
  rw [discreteNetworkLaplacian_eq_graphLaplacian]
  dsimp only [graphLaplacian]
  rw [SimpleGraph.intLatticeGraph_neighborFinset, SimpleGraph.intLatticeNeighbors_def]
  simp only [Combinatorics.Grid.intAxisPoint_def]
  have hinj_add : Function.Injective (fun k : Fin N ↦ i + Pi.single k (1 : ℤ)) := by
    intro k₁ k₂ hab
    by_contra hne
    have hk := congr_fun hab k₁
    simp [hne] at hk
  have hinj_sub : Function.Injective (fun k : Fin N ↦ i - Pi.single k (1 : ℤ)) := by
    intro k₁ k₂ hab
    by_contra hne
    have hk := congr_fun hab k₁
    simp [hne] at hk
  have hdisj :
      Disjoint (Finset.univ.image fun k : Fin N ↦ i + Pi.single k (1 : ℤ))
        (Finset.univ.image fun k : Fin N ↦ i - Pi.single k (1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hy₂
    have hk := congr_fun heq k₁
    by_cases h12 : k₁ = k₂
    · subst h12; simp at hk; omega
    · simp [h12] at hk
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ hinj_add hab),
    Finset.sum_image (fun a _ b _ hab ↦ hinj_sub hab),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add]
  congr 1
  ext s
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Right-hand side of the discrete reaction-diffusion network equation (Eq. 2) on
`latticeGraph N`. -/
def discreteNetworkRDERhs {N S : ℕ} (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (u : (Fin N → ℤ) → (Fin S → ℝ)) (h : ℝ) (i : Fin N → ℤ) : Fin S → ℝ :=
  (Matrix.diagonal P).mulVec (discreteNetworkLaplacian u h i) + F (u i)

/-- Specialization identity connecting `discreteNetworkRDERhs` to `graphNetworkRDERhs`. -/
theorem discreteNetworkRDERhs_eq_graphNetworkRDERhs {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (u : (Fin N → ℤ) → (Fin S → ℝ)) (h : ℝ)
    (i : Fin N → ℤ) :
    discreteNetworkRDERhs P F u h i = graphNetworkRDERhs (latticeGraph N) P F u h i := by
  simp [discreteNetworkRDERhs, graphNetworkRDERhs, discreteNetworkLaplacian_eq_graphLaplacian]

/-- Componentwise evaluation of `discreteNetworkRDERhs`. -/
@[simp]
theorem discreteNetworkRDERhs_apply {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (u : (Fin N → ℤ) → (Fin S → ℝ)) (h : ℝ)
    (i : Fin N → ℤ) (s : Fin S) :
    discreteNetworkRDERhs P F u h i s =
      P s * discreteNetworkLaplacian u h i s + F (u i) s := by
  simp [discreteNetworkRDERhs, Matrix.mulVec_diagonal]

/-- Solution predicate for the discrete reaction-diffusion network equation (Eq. 2) on
`latticeGraph N`. -/
def IsDiscreteNetworkRDESolution {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (h : ℝ) (T : Set ℝ)
    (u : ℝ → (Fin N → ℤ) → (Fin S → ℝ)) : Prop :=
  ∀ t ∈ T, ∀ i : Fin N → ℤ,
    HasDerivAt (fun τ ↦ u τ i) (discreteNetworkRDERhs P F (u t) h i) t

/-- Characterization of `IsDiscreteNetworkRDESolution`. -/
theorem isDiscreteNetworkRDESolution_iff {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (h : ℝ) (T : Set ℝ)
    (u : ℝ → (Fin N → ℤ) → (Fin S → ℝ)) :
    IsDiscreteNetworkRDESolution P F h T u ↔
      ∀ t ∈ T, ∀ i : Fin N → ℤ,
        HasDerivAt (fun τ ↦ u τ i) (discreteNetworkRDERhs P F (u t) h i) t := by
  simp [IsDiscreteNetworkRDESolution]

/-- Solution predicate for the reaction-diffusion network equation on a general locally finite
simple graph `G`. -/
def IsGraphNetworkRDESolution {V : Type*} {S : ℕ} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (P : Fin S → ℝ) (F : (Fin S → ℝ) → (Fin S → ℝ))
    (h : ℝ) (T : Set ℝ) (u : ℝ → V → (Fin S → ℝ)) : Prop :=
  ∀ t ∈ T, ∀ i : V, HasDerivAt (fun τ ↦ u τ i) (graphNetworkRDERhs G P F (u t) h i) t

/-- Specialization equivalence: `IsDiscreteNetworkRDESolution` is the `latticeGraph N`
instance of `IsGraphNetworkRDESolution`. -/
theorem isDiscreteNetworkRDESolution_iff_graph {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) (h : ℝ) (T : Set ℝ)
    (u : ℝ → (Fin N → ℤ) → (Fin S → ℝ)) :
    IsDiscreteNetworkRDESolution P F h T u ↔
      IsGraphNetworkRDESolution (latticeGraph N) P F h T u := by
  simp [IsDiscreteNetworkRDESolution, IsGraphNetworkRDESolution,
    discreteNetworkRDERhs_eq_graphNetworkRDERhs]

/-! ## Discrete-to-Continuum Limit as `h → 0` -/

/-- Physical Euclidean coordinates `r + ∑ k, (i k * h) • e_k` of lattice node `i` with grid
spacing `h` centered at `r`. -/
def latticePoint {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (h : ℝ) (i : Fin N → ℤ) :
    EuclideanSpace ℝ (Fin N) :=
  r + ∑ k : Fin N, ((i k : ℝ) * h) • EuclideanSpace.basisFun (Fin N) ℝ k

@[simp]
theorem latticePoint_zero {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (h : ℝ) :
    latticePoint r h 0 = r := by
  simp [latticePoint]

@[simp]
theorem latticePoint_single {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (h : ℝ) (k : Fin N) :
    latticePoint r h (Pi.single k 1) = r + h • EuclideanSpace.basisFun (Fin N) ℝ k := by
  simp [latticePoint, Pi.single_apply]

@[simp]
theorem latticePoint_neg_single {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (h : ℝ) (k : Fin N) :
    latticePoint r h (-Pi.single k 1) = r - h • EuclideanSpace.basisFun (Fin N) ℝ k := by
  simp [latticePoint, Pi.single_apply, sub_eq_add_neg]

/-- Second-order directional difference quotient along `v` converges to the second directional
derivative `iteratedFDeriv ℝ 2 u r ![v, v]` when `u` is `C²` at `r`. -/
private theorem tendsto_second_diff_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {r v : E} (hu : ContDiffAt ℝ 2 u r) :
    Tendsto (fun h : ℝ ↦ (1 / h ^ 2) • (u (r + h • v) + u (r - h • v) - (2 : ℝ) • u r))
      (𝓝[≠] 0) (𝓝 (iteratedFDeriv ℝ 2 u r ![v, v])) := by
  let g : ℝ → F := fun t ↦ u (r + t • v)
  have hr0 : r + (0 : ℝ) • v = r := by simp
  have hline : ContDiff ℝ ⊤ (fun t : ℝ ↦ r + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hu0 : ContDiffAt ℝ 2 u (r + (0 : ℝ) • v) := by simpa [hr0] using hu
  have hg : ContDiffAt ℝ 2 g 0 := hu0.comp 0 (hline.contDiffAt.of_le le_top)
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g t := hg.eventually (by simp)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
  let s : Set ℝ := Metric.ball 0 δ
  have hs_open : IsOpen s := Metric.isOpen_ball
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hδ_pos
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0s
  have hg_on : ContDiffOn ℝ 2 g s := fun t ht ↦ (hball ht).contDiffWithinAt
  have ho : (fun t ↦ g t - taylorWithinEval g 2 s 0 t) =o[𝓝 0] fun t ↦ t ^ 2 := by
    have h0 := taylor_isLittleO (convex_ball 0 δ) h0s hg_on
    rw [nhdsWithin_eq_nhds.mpr hs_nhds] at h0
    simpa only [sub_zero] using h0
  have hm : ∀ k : ℕ, iteratedDerivWithin k g s 0 = iteratedDeriv k g 0 :=
    fun k ↦ iteratedDerivWithin_of_isOpen hs_open h0s
  have heval : ∀ t, taylorWithinEval g 2 s 0 t =
      g 0 + t • iteratedDeriv 1 g 0 + ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 g 0 := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hm, iteratedDeriv_zero, sub_zero, pow_zero, pow_one,
      mul_one, one_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, one_smul]
  have hR_pos :
      (fun t ↦ g t - (g 0 + t • iteratedDeriv 1 g 0 +
        ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 g 0)) =o[𝓝 0] fun t ↦ t ^ 2 := by
    simpa only [heval] using ho
  have ht_neg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hR_neg :
      (fun t ↦ g (-t) - (g 0 + (-t) • iteratedDeriv 1 g 0 +
        ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 g 0)) =o[𝓝 0] fun t ↦ t ^ 2 := by
    simpa only [Function.comp_def, neg_sq] using hR_pos.comp_tendsto ht_neg
  have hR_sum :
      (fun t : ℝ ↦ g t + g (-t) - (2 : ℝ) • g 0 - t ^ 2 • iteratedDeriv 2 g 0) =o[𝓝 0]
        fun t ↦ t ^ 2 := by
    convert hR_pos.add hR_neg using 1
    ext t
    have htwo : (2 : ℝ) • g 0 = g 0 + g 0 := two_smul ℝ (g 0)
    have hhalf : ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 g 0 +
        ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 g 0 = t ^ 2 • iteratedDeriv 2 g 0 := by
      rw [← add_smul]
      congr 1
      ring
    rw [htwo, ← hhalf]
    simp only [neg_smul]
    abel
  have hlim_zero :
      Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • (g t + g (-t) - (2 : ℝ) • g 0 -
        t ^ 2 • iteratedDeriv 2 g 0)) (𝓝[≠] 0) (𝓝 0) := by
    have ho_within :
        (fun t : ℝ ↦ ‖g t + g (-t) - (2 : ℝ) • g 0 - t ^ 2 • iteratedDeriv 2 g 0‖)
          =o[𝓝[≠] 0] fun t : ℝ ↦ ‖t ^ 2‖ :=
      (hR_sum.mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).norm_norm
    rw [Asymptotics.isLittleO_iff_tendsto] at ho_within
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_smul, div_eq_inv_mul] using ho_within
    · intro t ht
      simp only [norm_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff] at ht
      subst ht
      simp only [neg_zero, zero_pow (by decide : 2 ≠ 0), zero_smul, sub_zero, norm_eq_zero]
      module
  have hlim_g2 :
      Tendsto (fun t : ℝ ↦ (1 / t ^ 2) • (g t + g (-t) - (2 : ℝ) • g 0))
        (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 g 0)) := by
    have hcongr :
        (fun t : ℝ ↦ (1 / t ^ 2) • (g t + g (-t) - (2 : ℝ) • g 0) - iteratedDeriv 2 g 0)
          =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (t ^ 2)⁻¹ • (g t + g (-t) - (2 : ℝ) • g 0 -
          t ^ 2 • iteratedDeriv 2 g 0)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      rw [one_div]
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht2, one_smul]
    exact tendsto_sub_nhds_zero_iff.mp (hlim_zero.congr' hcongr.symm)
  have hderiv2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℝ 2 u r ![v, v] := by
    have hline_fderiv : ∀ t : ℝ, HasFDerivAt (fun τ : ℝ ↦ r + τ • v)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) t := fun t ↦
      ((hasFDerivAt_const r t).add ((hasFDerivAt_id t).smul_const v)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp)
    have hdiff_u : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ u y :=
      (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hdiff_t : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (r + t • v) := by
      have htend : Tendsto (fun t : ℝ ↦ r + t • v) (𝓝 (0 : ℝ)) (𝓝 r) := by
        simpa [hr0] using hline.continuous.tendsto (0 : ℝ)
      exact htend.eventually hdiff_u
    have hfd1 : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ u (r + t • v) v := by
      filter_upwards [hdiff_t] with t ht
      have h1 : HasDerivAt g (fderiv ℝ u (r + t • v) v) t := by
        have hc := (ht.hasFDerivAt.comp t (hline_fderiv t)).hasDerivAt
        simpa only [g, Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hc
      exact h1.deriv
    have hfd_u2 : DifferentiableAt ℝ (fderiv ℝ u) (r + (0 : ℝ) • v) := by
      simpa [hr0] using (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (r + t • v) v)
        (fderiv ℝ (fderiv ℝ u) r v v) 0 := by
      have hcomp := (hfd_u2.hasFDerivAt.comp (0 : ℝ) (hline_fderiv 0)).hasDerivAt
      have hclm := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)
      simpa [hr0] using hclm
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfd1.deriv_eq, h2.deriv,
      iteratedFDeriv_two_apply]
    rfl
  rw [hderiv2] at hlim_g2
  simpa [g, sub_eq_add_neg, neg_smul] using hlim_g2

/-- Second-order convergence of the discrete Cartesian lattice Laplacian to the continuum
Euclidean Laplacian as lattice spacing `h → 0` (`h ≠ 0`), assuming `C²` regularity at `r`. -/
theorem tendsto_discreteNetworkLaplacian_of_contDiffAt {N S : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)} {r : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ 2 u r) :
    Tendsto (fun h : ℝ ↦ discreteNetworkLaplacian (u ∘ latticePoint r h) h 0)
      (𝓝[≠] 0) (𝓝 (Δ u r)) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hsum_dir :
      (fun h : ℝ ↦ discreteNetworkLaplacian (u ∘ latticePoint r h) h 0) =
        fun h ↦ ∑ k : Fin N, (1 / h ^ 2) • (u (r + h • b k) + u (r - h • b k) - (2 : ℝ) • u r) := by
    ext h s
    rw [discreteNetworkLaplacian_eq_sum_dirs]
    simp [b, latticePoint_zero, latticePoint_single, latticePoint_neg_single, zero_sub]
  rw [hsum_dir, laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_second_diff_of_contDiffAt hu

/-- Convergence of the discrete reaction-diffusion network RHS (Eq. 2) to the continuum RDE RHS
(Eq. 1) as lattice spacing `h → 0` (`h ≠ 0`), when `u` is `C²` at `r`. -/
theorem tendsto_discreteNetworkRDERhs_of_contDiffAt {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) {u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    {r : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u r) :
    Tendsto (fun h : ℝ ↦ discreteNetworkRDERhs P F (u ∘ latticePoint r h) h 0)
      (𝓝[≠] 0) (𝓝 (continuumRDERhs P F u r)) := by
  have hcont : Continuous fun w : Fin S → ℝ ↦ (Matrix.diagonal P).mulVec w + F (u r) :=
    (Matrix.mulVecLin (Matrix.diagonal P)).continuous_of_finiteDimensional.add continuous_const
  have heq :
      (fun h : ℝ ↦ discreteNetworkRDERhs P F (u ∘ latticePoint r h) h 0) =
        fun h ↦ (Matrix.diagonal P).mulVec (discreteNetworkLaplacian (u ∘ latticePoint r h) h 0) +
          F (u r) := by
    ext h s
    simp [discreteNetworkRDERhs_apply, Matrix.mulVec_diagonal]
  rw [heq]
  dsimp only [continuumRDERhs]
  exact (hcont.tendsto (Δ u r)).comp (tendsto_discreteNetworkLaplacian_of_contDiffAt hu)

/-- Global `C²` version of discrete-to-continuum convergence as lattice spacing `h → 0`. -/
theorem tendsto_discreteNetworkRDERhs_of_contDiff {N S : ℕ} (P : Fin S → ℝ)
    (F : (Fin S → ℝ) → (Fin S → ℝ)) {u : EuclideanSpace ℝ (Fin N) → (Fin S → ℝ)}
    (hu : ContDiff ℝ 2 u) (r : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun h : ℝ ↦ discreteNetworkRDERhs P F (u ∘ latticePoint r h) h 0)
      (𝓝[≠] 0) (𝓝 (continuumRDERhs P F u r)) :=
  tendsto_discreteNetworkRDERhs_of_contDiffAt P F hu.contDiffAt

/-! ## FitzHugh–Nagumo (FHN) Excitable Model (Eq. 11) -/

/-- FitzHugh–Nagumo local excitation kinetics (Eq. 11, `aps_paper.tex:424`):
`f(u, v) = ε⁻¹ (u + u³ / 3 - v)` and `g(u, v) = ε (u - a v + b)`. -/
def fitzHughNagumo (eps a b : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![eps⁻¹ * (w 0 + w 0 ^ 3 / 3 - w 1), eps * (w 0 - a * w 1 + b)]

@[simp]
theorem fitzHughNagumo_apply_zero (eps a b : ℝ) (w : Fin 2 → ℝ) :
    fitzHughNagumo eps a b w 0 = eps⁻¹ * (w 0 + w 0 ^ 3 / 3 - w 1) := by
  simp [fitzHughNagumo]

@[simp]
theorem fitzHughNagumo_apply_one (eps a b : ℝ) (w : Fin 2 → ℝ) :
    fitzHughNagumo eps a b w 1 = eps * (w 0 - a * w 1 + b) := by
  simp [fitzHughNagumo]

/-- FitzHugh–Nagumo diagonal diffusivity vector `P = diag(1, 0)` (Eq. 11): only the activator
component `u = w 0` diffuses. -/
def fitzHughNagumoDiffusivity : Fin 2 → ℝ := ![1, 0]

@[simp]
theorem fitzHughNagumoDiffusivity_zero : fitzHughNagumoDiffusivity 0 = 1 := by
  simp [fitzHughNagumoDiffusivity]

@[simp]
theorem fitzHughNagumoDiffusivity_one : fitzHughNagumoDiffusivity 1 = 0 := by
  simp [fitzHughNagumoDiffusivity]

/-- Default FHN time-scale parameter `ε = 0.3` used in the 4D simulations. -/
def fhnDefaultEps : ℝ := 0.3

/-- Default FHN recovery parameter `a = 0.5` used in the 4D simulations. -/
def fhnDefaultA : ℝ := 0.5

/-- Default FHN excitability offset `b = 0.68` used in the 4D simulations. -/
def fhnDefaultB : ℝ := 0.68

/-- Second-component diffusivity vanishes for `fitzHughNagumoDiffusivity`. -/
@[simp]
theorem fitzHughNagumo_diffusion_one_eq_zero (d : Fin 2 → ℝ) :
    (Matrix.diagonal fitzHughNagumoDiffusivity).mulVec d 1 = 0 := by
  simp [Matrix.mulVec_diagonal]

/-- Activator (`0`-th) component of the continuum FHN reaction-diffusion RHS. -/
theorem continuumRDERhs_fitzHughNagumo_zero {N : ℕ} (eps a b : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → (Fin 2 → ℝ)) (r : EuclideanSpace ℝ (Fin N)) :
    continuumRDERhs fitzHughNagumoDiffusivity (fitzHughNagumo eps a b) u r 0 =
      Δ u r 0 + eps⁻¹ * (u r 0 + u r 0 ^ 3 / 3 - u r 1) := by
  simp [continuumRDERhs_apply]

/-- Inhibitor (`1`-st) component of the continuum FHN reaction-diffusion RHS has zero diffusion. -/
theorem continuumRDERhs_fitzHughNagumo_one {N : ℕ} (eps a b : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → (Fin 2 → ℝ)) (r : EuclideanSpace ℝ (Fin N)) :
    continuumRDERhs fitzHughNagumoDiffusivity (fitzHughNagumo eps a b) u r 1 =
      eps * (u r 0 - a * u r 1 + b) := by
  simp [continuumRDERhs_apply]

/-- Inhibitor (`1`-st) component of the discrete network FHN RHS has zero diffusion. -/
theorem discreteNetworkRDERhs_fitzHughNagumo_one {N : ℕ} (eps a b h : ℝ)
    (u : (Fin N → ℤ) → (Fin 2 → ℝ)) (i : Fin N → ℤ) :
    discreteNetworkRDERhs fitzHughNagumoDiffusivity (fitzHughNagumo eps a b) u h i 1 =
      eps * (u i 0 - a * u i 1 + b) := by
  simp [discreteNetworkRDERhs_apply]

/-- Algebraic characterization of FHN steady states `F(u, v) = (0, 0)` for `ε ≠ 0`. -/
theorem fitzHughNagumo_steadyState_iff {eps a b : ℝ} (heps : eps ≠ 0) (w : Fin 2 → ℝ) :
    fitzHughNagumo eps a b w = 0 ↔
      w 1 = w 0 + w 0 ^ 3 / 3 ∧ (a / 3) * w 0 ^ 3 + (a - 1) * w 0 - b = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, fitzHughNagumo_apply_zero, fitzHughNagumo_apply_one,
    mul_eq_zero, inv_eq_zero, heps, false_or]
  constructor
  · rintro ⟨h0, h1⟩
    have hv : w 1 = w 0 + w 0 ^ 3 / 3 := by linarith
    refine ⟨hv, ?_⟩
    rw [hv] at h1
    linarith
  · rintro ⟨hv, hc⟩
    refine ⟨by linarith, ?_⟩
    rw [hv]
    linarith

/-- Existence of a real steady state for the FHN kinetics whenever `ε ≠ 0` and `a > 0`. -/
theorem exists_fitzHughNagumo_steadyState {eps a b : ℝ} (heps : eps ≠ 0) (ha : 0 < a) :
    ∃ w : Fin 2 → ℝ, fitzHughNagumo eps a b w = 0 := by
  let p : ℝ → ℝ := fun x ↦ (a / 3) * x ^ 3 + (a - 1) * x - b
  have hp_cont : Continuous p := by fun_prop
  let M : ℝ := 1 + (3 * (|a - 1| + |b| + 1)) / a
  have hM_pos : 0 < M := by positivity
  have hM_ge : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have ha3 : 0 < a / 3 := by positivity
  have hM_ge2 : (3 * (|a - 1| + |b| + 1)) / a ≤ M := le_add_of_nonneg_left zero_le_one
  have hdiv : |a - 1| + |b| + 1 ≤ (a / 3) * M := by
    calc |a - 1| + |b| + 1 = (a / 3) * ((3 * (|a - 1| + |b| + 1)) / a) := by field_simp
      _ ≤ (a / 3) * M := mul_le_mul_of_nonneg_left hM_ge2 ha3.le
  have h1 : |a - 1| + |b| + 1 ≤ (a / 3) * M ^ 2 := by
    calc |a - 1| + |b| + 1 ≤ (a / 3) * M := hdiv
      _ = (a / 3) * M * 1 := (mul_one _).symm
      _ ≤ (a / 3) * M * M := mul_le_mul_of_nonneg_left hM_ge (by positivity)
      _ = (a / 3) * M ^ 2 := by ring
  have h3 : (|a - 1| + |b| + 1) * M ≤ (a / 3) * M ^ 3 := by
    calc (|a - 1| + |b| + 1) * M ≤ ((a / 3) * M ^ 2) * M :=
          mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = (a / 3) * M ^ 3 := by ring
  have ha1_lo : -(|a - 1| * M) ≤ (a - 1) * M := by
    nlinarith [neg_abs_le (a - 1), hM_pos]
  have ha1_hi : (a - 1) * M ≤ |a - 1| * M :=
    mul_le_mul_of_nonneg_right (le_abs_self (a - 1)) hM_pos.le
  have hb_lo : -(|b| * M) ≤ b := by
    nlinarith [neg_abs_le b, abs_nonneg b, hM_ge]
  have hb_hi : b ≤ |b| * M := (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) hM_ge)
  have hupper : 0 ≤ p M := by
    dsimp only [p]
    linarith [ha1_lo, hb_hi, h3, hM_pos]
  have hlower : p (-M) ≤ 0 := by
    dsimp only [p]
    have hcub : (-M) ^ 3 = -M ^ 3 := by ring
    rw [hcub]
    linarith [ha1_hi, hb_lo, h3, hM_pos]
  have hmem : (0 : ℝ) ∈ Set.Icc (p (-M)) (p M) := ⟨hlower, hupper⟩
  obtain ⟨u₀, -, hu₀⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ M) hp_cont.continuousOn hmem
  refine ⟨![u₀, u₀ + u₀ ^ 3 / 3], (fitzHughNagumo_steadyState_iff heps _).mpr ⟨rfl, hu₀⟩⟩

/-- Uniqueness and existence of the steady state at the paper's FHN parameters
`(ε, a, b) = (0.3, 0.5, 0.68)`. -/
theorem existsUnique_fitzHughNagumo_default_steadyState :
    ∃! w : Fin 2 → ℝ, fitzHughNagumo fhnDefaultEps fhnDefaultA fhnDefaultB w = 0 := by
  have heps : fhnDefaultEps ≠ 0 := by norm_num [fhnDefaultEps]
  have ha : 0 < fhnDefaultA := by norm_num [fhnDefaultA]
  obtain ⟨w₀, hw₀⟩ := exists_fitzHughNagumo_steadyState (b := fhnDefaultB) heps ha
  refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
  obtain ⟨hw1, hwc⟩ := (fitzHughNagumo_steadyState_iff heps w).mp hw
  obtain ⟨hw01, hw0c⟩ := (fitzHughNagumo_steadyState_iff heps w₀).mp hw₀
  have hcubic : ∀ x : ℝ, (fhnDefaultA / 3) * x ^ 3 + (fhnDefaultA - 1) * x - fhnDefaultB = 0 →
      x ^ 3 - 3 * x = 4.08 := by
    intro x hx
    norm_num [fhnDefaultA, fhnDefaultB] at hx
    linarith
  have hgt2 : ∀ x : ℝ, x ^ 3 - 3 * x = 4.08 → 2 < x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hfac : x ^ 3 - 3 * x - 2 = (x - 2) * (x + 1) ^ 2 := by ring
    have hnonpos : (x - 2) * (x + 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg _)
    linarith
  have hx1 := hgt2 (w 0) (hcubic (w 0) hwc)
  have hx0 := hgt2 (w₀ 0) (hcubic (w₀ 0) hw0c)
  have heq_diff : (w 0 - w₀ 0) * (w 0 ^ 2 + w 0 * w₀ 0 + w₀ 0 ^ 2 - 3) = 0 := by
    have he1 := hcubic (w 0) hwc
    have he0 := hcubic (w₀ 0) hw0c
    linear_combination he1 - he0
  have hpos_quad : 0 < w 0 ^ 2 + w 0 * w₀ 0 + w₀ 0 ^ 2 - 3 := by nlinarith
  have hu_eq : w 0 = w₀ 0 := sub_eq_zero.mp ((mul_eq_zero.mp heq_diff).resolve_right hpos_quad.ne')
  ext i
  fin_cases i
  · exact hu_eq
  · simp [hw1, hw01, hu_eq]

/-- Spatially homogeneous steady-state witness showing `IsContinuumRDESolution` and
`IsDiscreteNetworkRDESolution` are jointly inhabited for the default FHN model. -/
theorem exists_fitzHughNagumo_default_steady_solutions (N : ℕ) (h : ℝ) :
    ∃ w₀ : Fin 2 → ℝ,
      IsContinuumRDESolution fitzHughNagumoDiffusivity
        (fitzHughNagumo fhnDefaultEps fhnDefaultA fhnDefaultB) Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin N)))
        (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin N)) ↦ w₀) ∧
      IsDiscreteNetworkRDESolution fitzHughNagumoDiffusivity
        (fitzHughNagumo fhnDefaultEps fhnDefaultA fhnDefaultB) h Set.univ
        (fun (_ : ℝ) (_ : Fin N → ℤ) ↦ w₀) := by
  obtain ⟨w₀, hw₀, -⟩ := existsUnique_fitzHughNagumo_default_steadyState
  refine ⟨w₀, ?_, ?_⟩
  · refine isContinuumRDESolution_spatiallyHomogeneous _ _ _ _ fun t _ ↦ ?_
    rw [hw₀]
    exact hasDerivAt_const t w₀
  · rw [isDiscreteNetworkRDESolution_iff]
    intro t _ i
    have hrhs : discreteNetworkRDERhs fitzHughNagumoDiffusivity
        (fitzHughNagumo fhnDefaultEps fhnDefaultA fhnDefaultB) (fun _ ↦ w₀) h i = 0 := by
      ext s
      simp [discreteNetworkRDERhs_apply, discreteNetworkLaplacian_apply, hw₀]
    rw [hrhs]
    exact hasDerivAt_const t w₀

end Papers.arxiv_2304_14861

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Core Definitions for Spatial Search on Graphs with Infinite Tails

Core graph constructions, bounded self-adjoint adjacency operators on `ℓ²(V)`, spatial search
Hamiltonians, continuous-time quantum walks, and unitary fidelity approximation lemmas for
Weichen Xie and Christino Tamon, *No Infinite Tail Beats Optimal Spatial Search*
(`arXiv:2301.07251`, Section 2  and setup for Sections 3–5).

## Main definitions

* `Papers.arxiv_2301_07251.basisVec`: canonical standard basis vector `e_v ∈ ℓ²(V)`.
* `Papers.arxiv_2301_07251.adjOpOfBddDegree`: bounded self-adjoint adjacency operator on `ℓ²(V)`
  for a uniformly bounded-degree simple graph.
* `Papers.arxiv_2301_07251.graphWithTail`: the infinite graph `G(r, P_∞)` obtained by attaching
  an infinite path `P_∞` at root `r` of a finite graph `G`.
* `Papers.arxiv_2301_07251.infiniteLollipop`: the infinite lollipop graph `ℒ_n = K_n(P_∞)` on
  vertex set `ℕ`, where `{0, ..., n - 1}` is `K_n` with tail attached at `n - 1`.
* `Papers.arxiv_2301_07251.coneGraph`, `Papers.arxiv_2301_07251.coneWithTail`: the cone
  `K_1 + G` and its tail attachment `Ĝ(P_∞)`.
* `Papers.arxiv_2301_07251.rankOneProj`, `Papers.arxiv_2301_07251.searchHamiltonian`: the
  oracle projection `P_w = |e_w⟩⟨e_w|` and spatial search Hamiltonian `A + γ P_w`.
* `Papers.arxiv_2301_07251.quantumWalk`: the continuous-time quantum walk `e^{-itH}` on a
  complex Hilbert space.
* `Papers.arxiv_2301_07251.IsExponentiallyDecaying`: exponential tail decay of a time-dependent
  quantum state (`main.tex:620-622`).

## Main results

* `Papers.arxiv_2301_07251.isSelfAdjoint_adjOpOfBddDegree`: self-adjointness of bounded-degree
  graph adjacency operators on `ℓ²(V)`.
* `Papers.arxiv_2301_07251.norm_quantumWalk_apply_of_isSelfAdjoint`: unitarity of `e^{-itH}`
  for bounded self-adjoint `H`.
* `Papers.arxiv_2301_07251.quantumWalk_apply_eigenvector`: action of `e^{-itH}` on eigenvectors.
* `Papers.arxiv_2301_07251.hasDerivAt_quantumWalk_apply`: Schrödinger differential equation
  `d/dt (e^{-itH} x) = -i H (e^{-itH} x)`.
* `Papers.arxiv_2301_07251.fidelity_two_eigenstate_approx`: two-bound-state approximation bound
  for spatial search fidelity.
-/

public section
noncomputable section

open Complex Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-! ### 1. Standard Basis and Bounded Adjacency Operators on `ℓ²(V)` -/

/-- Canonical standard basis vector `e_v ∈ ℓ²(V)` (`main.tex:220-221`). -/
def basisVec {V : Type*} (v : V) : lp (fun _ : V ↦ ℂ) 2 := by
  classical exact lp.single (E := fun _ : V ↦ ℂ) 2 v (1 : ℂ)

/-- Coordinatewise evaluation of `basisVec v`. -/
@[simp]
theorem basisVec_apply {V : Type*} [DecidableEq V] (v x : V) :
    (basisVec v : V → ℂ) x = if x = v then 1 else 0 := by
  unfold basisVec
  have h := congr_fun (@lp.coeFn_single V (fun _ ↦ ℂ) _ (Classical.decEq V) 2 v (1 : ℂ)) x
  change ((@lp.single V (fun _ ↦ ℂ) _ (Classical.decEq V) 2 v (1 : ℂ) : lp (fun _ : V ↦ ℂ) 2) :
    V → ℂ) x = if x = v then 1 else 0
  rw [h]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp [hxv]

/-- Every standard basis vector `basisVec v` has norm `1`. -/
@[simp]
theorem norm_basisVec {V : Type*} (v : V) : ‖basisVec v‖ = 1 := by
  unfold basisVec
  classical
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp

/-- Inner product `⟨e_v, f⟩ = f v`. -/
@[simp]
theorem inner_basisVec_left {V : Type*} (v : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ⟪basisVec v, f⟫_ℂ = (f : V → ℂ) v := by
  unfold basisVec
  classical
  rw [lp.inner_single_left]
  simp

/-- Inner product `⟨f, e_v⟩ = conj (f v)`. -/
@[simp]
theorem inner_basisVec_right {V : Type*} (f : lp (fun _ : V ↦ ℂ) 2) (v : V) :
    ⟪f, basisVec v⟫_ℂ = star ((f : V → ℂ) v) := by
  rw [← inner_conj_symm, inner_basisVec_left]
  simp

/-- A bounded operator `T` on `ℓ²(V)` is self-adjoint if `⟨T e_u, e_v⟩ = ⟨e_u, T e_v⟩` for all
standard basis vectors `e_u, e_v`. -/
theorem isSelfAdjoint_of_inner_basisVec {V : Type*}
    {T : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2}
    (hbasis : ∀ u v : V, ⟪T (basisVec u), basisVec v⟫_ℂ = ⟪basisVec u, T (basisVec v)⟫_ℂ) :
    IsSelfAdjoint T := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hspan_dense : Dense (Submodule.span ℂ (Set.range (basisVec (V := V))) :
      Set (lp (fun _ : V ↦ ℂ) 2)) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hsum := lp.hasSum_single (E := fun _ : V ↦ ℂ) (p := 2) (by norm_num) x
    rw [HasSum] at hsum
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hsum) ε hε
    refine ⟨∑ v ∈ s, (x : V → ℂ) v • basisVec v, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨v, rfl⟩
    · have hEq : ∑ v ∈ s, (x : V → ℂ) v • basisVec v =
          ∑ v ∈ s, lp.single (E := fun _ : V ↦ ℂ) 2 v ((x : V → ℂ) v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        ext y
        simp [basisVec_apply, Pi.single_apply]
      rw [hEq, dist_comm]
      exact hs s le_rfl
  let Φ : lp (fun _ : V ↦ ℂ) 2 × lp (fun _ : V ↦ ℂ) 2 → ℂ :=
    fun p ↦ ⟪T p.1, p.2⟫_ℂ - ⟪p.1, T p.2⟫_ℂ
  have hcont : Continuous Φ :=
    ((T.continuous.comp continuous_fst).inner continuous_snd).sub
      (continuous_fst.inner (T.continuous.comp continuous_snd))
  have hsub : ((Submodule.span ℂ (Set.range (basisVec (V := V))) : Set _) ×ˢ
      (Submodule.span ℂ (Set.range (basisVec (V := V))) : Set _)) ⊆ Φ ⁻¹' {0} := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    change ⟪T u, v⟫_ℂ - ⟪u, T v⟫_ℂ = 0
    rw [sub_eq_zero]
    refine Submodule.span_induction (p := fun a _ ↦ ⟪T a, v⟫_ℂ = ⟪a, T v⟫_ℂ) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction (p := fun b _ ↦ ⟪T (basisVec a), b⟫_ℂ = ⟪basisVec a, T b⟫_ℂ)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩; exact hbasis a b
      · simp
      · intro b₁ b₂ _ _ hb₁ hb₂; simp [inner_add_right, map_add, hb₁, hb₂]
      · intro c b _ hb; simp [inner_smul_right, map_smul, hb]
    · simp
    · intro a₁ a₂ _ _ ha₁ ha₂; simp [inner_add_left, map_add, ha₁, ha₂]
    · intro c a _ ha; simp [inner_smul_left, map_smul, ha]
  intro x y
  have hmem : (x, y) ∈ Φ ⁻¹' {0} :=
    (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hsub
      (by rw [(hspan_dense.prod hspan_dense).closure_eq]; exact Set.mem_univ _)
  exact sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem)

/-- A graph `G` is locally finite if every vertex has a finite neighborhood (`main.tex:222`). -/
abbrev IsLocallyFiniteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x : V, (G.neighborSet x).Finite

/-- Formal adjacency action `(A f)(x) = ∑_{y ∼ x} f(y)` on `V → ℂ` (`main.tex:223-225`). -/
def adjFormal {V : Type*} (G : SimpleGraph V) (hG : IsLocallyFiniteGraph G)
    (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ (hG x).toFinset, f y

private theorem nat_card_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    Nat.card s = hs.toFinset.card := by
  have := hs.fintype
  rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]

private theorem card_toFinset_le_of_card_le {V : Type*} {G : SimpleGraph V}
    (hG : IsLocallyFiniteGraph G) {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (x : V) :
    (hG x).toFinset.card ≤ D := by
  rw [← nat_card_eq_toFinset_card (hG x)]
  exact hdeg x

private theorem sum_adjFormal_norm_sq_le {V : Type*} {G : SimpleGraph V}
    (hG : IsLocallyFiniteGraph G) {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (f : lp (fun _ : V ↦ ℂ) 2) (S : Finset V) :
    ∑ x ∈ S, ‖adjFormal G hG (f : V → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal ≤
      ((D : ℝ) * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let T : Finset V := S.biUnion fun x ↦ (hG x).toFinset
  have hpt : ∀ x ∈ S,
      ‖adjFormal G hG (f : V → ℂ) x‖ ^ (2 : ℕ) ≤
        (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
    intro x _
    unfold adjFormal
    calc ‖∑ y ∈ (hG x).toFinset, (f : V → ℂ) y‖ ^ (2 : ℕ)
        ≤ (∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((hG x).toFinset.card : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          gcongr
          exact Nat.cast_le.mpr (card_toFinset_le_of_card_le hG hdeg x)
  have hsum : ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) ≤
      (D : ℝ) * ‖f‖ ^ (2 : ℕ) := by
    have hrew : ∀ x ∈ S,
        ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) =
          ∑ y ∈ T, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 := by
      intro x hx
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp only [T, Finset.mem_filter, Finset.mem_biUnion, Set.Finite.mem_toFinset,
        SimpleGraph.mem_neighborSet]
      exact ⟨fun hy ↦ ⟨⟨x, hx, hy⟩, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
    calc ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ)
        = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 :=
          Finset.sum_congr rfl hrew
      _ = ∑ y ∈ T, ∑ x ∈ S, if G.Adj x y then ‖(f : V → ℂ) y‖ ^ (2 : ℕ) else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ T, ((S.filter fun x ↦ G.Adj y x).card : ℝ) * ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp_rw [G.adj_comm _ y, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, (D : ℝ) * ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          gcongr
          have hsub : S.filter (fun x ↦ G.Adj y x) ⊆ (hG y).toFinset := by
            intro x hx
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
              SimpleGraph.mem_neighborSet] at hx ⊢
            exact hx.2
          exact (Finset.card_le_card hsub).trans (card_toFinset_le_of_card_le hG hdeg y)
      _ = (D : ℝ) * ∑ y ∈ T, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by rw [← Finset.mul_sum]
      _ ≤ (D : ℝ) * ‖f‖ ^ (2 : ℕ) := by
          gcongr
          simpa using lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f T
  calc ∑ x ∈ S, ‖adjFormal G hG (f : V → ℂ) x‖ ^ (2 : ℕ)
      ≤ ∑ x ∈ S, (D : ℝ) * ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum hpt
    _ = (D : ℝ) * ∑ x ∈ S, ∑ y ∈ (hG x).toFinset, ‖(f : V → ℂ) y‖ ^ (2 : ℕ) := by
        rw [← Finset.mul_sum]
    _ ≤ (D : ℝ) * ((D : ℝ) * ‖f‖ ^ (2 : ℕ)) := by gcongr
    _ = ((D : ℝ) * ‖f‖) ^ (2 : ℕ) := by ring

/-- Bounded adjacency operator on `ℓ²(V)` for a simple graph of degree uniformly bounded by `D`
(`main.tex:226-227`). -/
def adjOpOfBddDegree {V : Type*} (G : SimpleGraph V) (hG : IsLocallyFiniteGraph G)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨adjFormal G hG (f : V → ℂ), memℓp_gen' (sum_adjFormal_norm_sq_le hG hdeg f)⟩
      map_add' := fun f g ↦ by
        ext x
        change ∑ y ∈ (hG x).toFinset, ((f : V → ℂ) y + (g : V → ℂ) y) =
          ∑ y ∈ (hG x).toFinset, (f : V → ℂ) y + ∑ y ∈ (hG x).toFinset, (g : V → ℂ) y
        exact Finset.sum_add_distrib
      map_smul' := fun c f ↦ by
        ext x
        change ∑ y ∈ (hG x).toFinset, c * (f : V → ℂ) y =
          c * ∑ y ∈ (hG x).toFinset, (f : V → ℂ) y
        exact (Finset.mul_sum _ _ _).symm }
    D
    (fun f ↦
      lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
        (sum_adjFormal_norm_sq_le hG hdeg f))

/-- Coordinatewise evaluation of `adjOpOfBddDegree`. -/
theorem adjOpOfBddDegree_apply {V : Type*} (G : SimpleGraph V) (hG : IsLocallyFiniteGraph G)
    {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    (adjOpOfBddDegree G hG hdeg f : V → ℂ) x = ∑ y ∈ (hG x).toFinset, (f : V → ℂ) y := by
  rfl

/-- Every bounded-degree graph adjacency operator is self-adjoint (`main.tex:227`). -/
theorem isSelfAdjoint_adjOpOfBddDegree {V : Type*} (G : SimpleGraph V)
    (hG : IsLocallyFiniteGraph G) {D : ℕ} (hdeg : ∀ x : V, Nat.card (G.neighborSet x) ≤ D) :
    IsSelfAdjoint (adjOpOfBddDegree G hG hdeg) := by
  classical
  refine isSelfAdjoint_of_inner_basisVec fun u v ↦ ?_
  rw [inner_basisVec_right, inner_basisVec_left, adjOpOfBddDegree_apply, adjOpOfBddDegree_apply]
  have h1 : ∀ a b : V,
      ∑ y ∈ (hG b).toFinset, (basisVec a : V → ℂ) y = if G.Adj a b then 1 else 0 := by
    intro a b
    simp only [basisVec_apply]
    by_cases hadj : G.Adj a b
    · have ha : a ∈ (hG b).toFinset := by
        rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
        exact G.adj_symm hadj
      rw [Finset.sum_eq_single a]
      · simp [hadj]
      · intro y _ hya; simp [hya]
      · intro hnot; exact False.elim (hnot ha)
    · rw [Finset.sum_eq_zero]
      · simp [hadj]
      · intro y hy
        have hya : y ≠ a := by
          rintro rfl
          rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hy
          exact hadj (G.adj_symm hy)
        simp [hya]
  rw [h1 u v, h1 v u, G.adj_comm v u]
  split_ifs <;> simp

/-- Unitary equivalence `ℓ²(V) ≃ₗᵢ[ℂ] ℓ²(W)` induced by a bijection `e : V ≃ W`. -/
def equivUnitary {V W : Type*} (e : V ≃ W) :
    lp (fun _ : V ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : W ↦ ℂ) 2 where
  toFun f := ⟨f ∘ e.symm, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (f ∘ e.symm) 2
    rw [memℓp_gen_iff h2]
    exact (e.symm.summable_iff).mpr ((lp.memℓp f).summable h2)⟩
  invFun g := ⟨g ∘ e, by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (g ∘ e) 2
    rw [memℓp_gen_iff h2]
    exact (e.summable_iff).mpr ((lp.memℓp g).summable h2)⟩
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_add' _ _ := by ext y; rfl
  map_smul' _ _ := by ext y; rfl
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    exact e.symm.tsum_eq (fun x ↦ ‖(f : V → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal)

/-- Coordinatewise evaluation of `equivUnitary e`. -/
theorem equivUnitary_apply {V W : Type*} (e : V ≃ W) (f : lp (fun _ : V ↦ ℂ) 2) (w : W) :
    (equivUnitary e f : W → ℂ) w = (f : V → ℂ) (e.symm w) := by
  rfl

/-- Action of `equivUnitary e` on a standard basis vector `e_v`. -/
theorem equivUnitary_basisVec {V W : Type*} (e : V ≃ W) (v : V) :
    equivUnitary e (basisVec v) = basisVec (e v) := by
  classical
  ext w
  change (basisVec v : V → ℂ) (e.symm w) = (basisVec (e v) : W → ℂ) w
  simp [basisVec_apply, e.symm_apply_eq]

/-- A graph isomorphism `φ : G ≃g H` intertwines the bounded adjacency operators via
`equivUnitary φ.toEquiv`. -/
theorem equivUnitary_adjOpOfBddDegree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : IsLocallyFiniteGraph G) (hH : IsLocallyFiniteGraph H)
    {D₁ D₂ : ℕ} (hd₁ : ∀ x, Nat.card (G.neighborSet x) ≤ D₁)
    (hd₂ : ∀ y, Nat.card (H.neighborSet y) ≤ D₂) (f : lp (fun _ : V ↦ ℂ) 2) :
    adjOpOfBddDegree H hH hd₂ (equivUnitary φ.toEquiv f) =
      equivUnitary φ.toEquiv (adjOpOfBddDegree G hG hd₁ f) := by
  classical
  ext w
  rw [adjOpOfBddDegree_apply]
  change ∑ y ∈ (hH w).toFinset, (f : V → ℂ) (φ.symm y) =
    ∑ x ∈ (hG (φ.symm w)).toFinset, (f : V → ℂ) x
  refine Finset.sum_nbij (fun y ↦ φ.symm y) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hy ⊢
    exact φ.symm.map_rel_iff.mpr hy
  · intro y₁ _ y₂ _ h
    exact φ.symm.injective h
  · intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet] at hx
    refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
    have h2 : H.Adj (φ (φ.symm w)) (φ x) := φ.map_rel_iff.mpr hx
    simpa using h2
  · intro _ _; rfl

/-! ### 2. Graphs with Infinite Tails, Infinite Lollipops, and Cones -/

/-- The infinite graph `G(r, P_∞)` obtained from a graph `G` on `V` by attaching an infinite path
`P_∞` (indexed by `ℕ`) to the distinguished root vertex `r : V` (`main.tex:249-253`). -/
def graphWithTail {V : Type*} (G : SimpleGraph V) (r : V) : SimpleGraph (V ⊕ ℕ) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr k => u = r ∧ k = 0
    | Sum.inr k, Sum.inl u => k = 0 ∧ u = r
    | Sum.inr k, Sum.inr m => m = k + 1 ∨ k = m + 1
  symm := ⟨by
    rintro (u | k) (v | m) h
    · exact G.adj_symm h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | k) h
    · exact G.loopless.irrefl u h
    · omega⟩

/-- The infinite lollipop graph `ℒ_n = K_n(P_∞)` on `ℕ`, where `{0, ..., n - 1}` forms the clique
`K_n` and `{n, n + 1, ...}` forms the infinite path attached at vertex `n - 1` (`main.tex:271-274`).
For `n = 0` this is the infinite path on `ℕ`. -/
def infiniteLollipop (n : ℕ) : SimpleGraph ℕ where
  Adj u v :=
    (u < n ∧ v < n ∧ u ≠ v) ∨
    (1 ≤ n ∧ ((u = n - 1 ∧ v = n) ∨ (u = n ∧ v = n - 1))) ∨
    (n ≤ u ∧ n ≤ v ∧ (v = u + 1 ∨ u = v + 1))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, hne⟩ | ⟨hn, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hu, hv, h⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inl ⟨hn, Or.inr ⟨h2, h1⟩⟩)
    · exact Or.inr (Or.inl ⟨hn, Or.inl ⟨h2, h1⟩⟩)
    · exact Or.inr (Or.inr ⟨hv, hu, h.symm⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨hn, ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩⟩ | ⟨_, _, h1 | h2⟩ <;> omega⟩

/-- The cone graph `Ĝ = K_1 + G` on `Option V`, where `none` is the conical vertex adjacent to
every vertex `some v` of `G` (`main.tex:566-567`). -/
def coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

/-- The cone graph with an infinite path attached at the conical vertex `none`, denoted
`Ĝ(P_∞)` in `main.tex:568-569`. -/
def coneWithTail {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V ⊕ ℕ) :=
  graphWithTail (coneGraph G) none

/-- Definitional equality `coneWithTail G = graphWithTail (coneGraph G) none`. -/
theorem coneWithTail_eq {V : Type*} (G : SimpleGraph V) :
    coneWithTail G = graphWithTail (coneGraph G) none := by
  rfl

/-- Adjacency characterization of `infiniteLollipop n`. -/
theorem infiniteLollipop_adj_iff (n u v : ℕ) :
    (infiniteLollipop n).Adj u v ↔
      (u < n ∧ v < n ∧ u ≠ v) ∨
      (1 ≤ n ∧ ((u = n - 1 ∧ v = n) ∨ (u = n ∧ v = n - 1))) ∨
      (n ≤ u ∧ n ≤ v ∧ (v = u + 1 ∨ u = v + 1)) := by
  rfl

/-- Adjacency characterization of `coneWithTail G` on `Option V ⊕ ℕ`. -/
theorem coneWithTail_adj_inl_some {V : Type*} (G : SimpleGraph V) (u : V) :
    (∀ v : V, (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inl (some v)) ↔ G.Adj u v) ∧
    (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inl none) ∧
    (∀ k : ℕ, ¬ (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inr k)) := by
  exact ⟨fun _ ↦ Iff.rfl, trivial, fun _ h ↦ by cases h.1⟩

/-- Adjacency characterization of `coneWithTail G` at the conical vertex `Sum.inl none`. -/
theorem coneWithTail_adj_inl_none {V : Type*} (G : SimpleGraph V) :
    (∀ v : V, (coneWithTail G).Adj (Sum.inl none) (Sum.inl (some v))) ∧
    (¬ (coneWithTail G).Adj (Sum.inl none) (Sum.inl none)) ∧
    (∀ k : ℕ, (coneWithTail G).Adj (Sum.inl none) (Sum.inr k) ↔ k = 0) := by
  exact ⟨fun _ ↦ trivial, id, fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩⟩

/-- Adjacency characterization of `coneWithTail G` along the infinite tail `Sum.inr k`. -/
theorem coneWithTail_adj_inr {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (∀ u : V, ¬ (coneWithTail G).Adj (Sum.inr k) (Sum.inl (some u))) ∧
    ((coneWithTail G).Adj (Sum.inr k) (Sum.inl none) ↔ k = 0) ∧
    (∀ m : ℕ, (coneWithTail G).Adj (Sum.inr k) (Sum.inr m) ↔ m = k + 1 ∨ k = m + 1) := by
  refine ⟨fun _ h ↦ ?_, ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩, fun _ ↦ Iff.rfl⟩
  cases h.2

/-- Graph isomorphism between `infiniteLollipop n` on `ℕ` and `graphWithTail (⊤ : SimpleGraph
(Fin n)) ⟨n - 1, _⟩` on `Fin n ⊕ ℕ` for `n ≥ 1`. -/
def infiniteLollipopIsoGraphWithTail (n : ℕ) (hn : 1 ≤ n) :
    infiniteLollipop n ≃g graphWithTail (⊤ : SimpleGraph (Fin n)) ⟨n - 1, by omega⟩ where
  toFun k := if hk : k < n then Sum.inl ⟨k, hk⟩ else Sum.inr (k - n)
  invFun
    | Sum.inl i => i.val
    | Sum.inr k => n + k
  left_inv k := by
    by_cases hk : k < n
    · simp [hk]
    · simp [hk]; omega
  right_inv := by
    rintro (i | k)
    · simp [i.isLt]
    · have h : ¬ (n + k < n) := by omega
      simp [h]
  map_rel_iff' := by
    intro a b
    by_cases ha : a < n <;> by_cases hb : b < n
    · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, graphWithTail, SimpleGraph.top_adj, ne_eq,
        Fin.ext_iff]
      dsimp only [infiniteLollipop]
      constructor
      · intro h; exact Or.inl ⟨ha, hb, h⟩
      · rintro (⟨_, _, h⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩)
        · exact h
        · omega
        · omega
        · omega
    · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, graphWithTail, Fin.ext_iff]
      dsimp only [infiniteLollipop]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨hn, Or.inl ⟨h1, by omega⟩⟩)
      · rintro (⟨_, _, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩)
        · omega
        · exact ⟨h1, by omega⟩
        · omega
        · omega
    · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, graphWithTail, Fin.ext_iff]
      dsimp only [infiniteLollipop]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨hn, Or.inr ⟨by omega, h2⟩⟩)
      · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _⟩)
        · omega
        · omega
        · exact ⟨by omega, h2⟩
        · omega
    · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, graphWithTail]
      dsimp only [infiniteLollipop]
      constructor
      · rintro (h | h) <;> exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, h1 | h2⟩) <;> omega

/-- Graph isomorphism showing that attaching a tail to the cone of `K_n` recovers the infinite
lollipop `ℒ_{n + 1}` (`main.tex:569`). -/
def infiniteLollipopIsoConeWithTail (n : ℕ) :
    infiniteLollipop (n + 1) ≃g coneWithTail (⊤ : SimpleGraph (Fin n)) where
  toFun k :=
    if hk : k < n then Sum.inl (some ⟨k, hk⟩)
    else if k = n then Sum.inl none
    else Sum.inr (k - (n + 1))
  invFun
    | Sum.inl (some i) => i.val
    | Sum.inl none => n
    | Sum.inr k => n + 1 + k
  left_inv k := by
    by_cases hk : k < n
    · simp [hk]
    · by_cases hkn : k = n
      · simp [hkn]
      · simp [hk, hkn]; omega
  right_inv := by
    rintro ((_ | i) | k)
    · simp
    · simp [i.isLt]
    · have h1 : ¬ (n + 1 + k < n) := by omega
      have h2 : n + 1 + k ≠ n := by omega
      simp [h1, h2]
  map_rel_iff' := by
    intro a b
    by_cases ha : a < n <;> by_cases hb : b < n
    · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, coneWithTail, graphWithTail, coneGraph,
        SimpleGraph.top_adj, ne_eq, Fin.ext_iff, infiniteLollipop]
      constructor
      · intro h; exact Or.inl ⟨by omega, by omega, h⟩
      · rintro (⟨_, _, h⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩)
        · exact h
        · omega
        · omega
        · omega
    · by_cases hbn : b = n
      · subst hbn
        simp only [Equiv.coe_fn_mk, ha, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, coneWithTail,
          graphWithTail, coneGraph, infiniteLollipop]
        exact ⟨fun _ ↦ Or.inl ⟨by omega, by omega, by omega⟩, fun _ ↦ trivial⟩
      · simp only [Equiv.coe_fn_mk, ha, hb, hbn, ↓reduceDIte, ↓reduceIte, coneWithTail,
          graphWithTail, infiniteLollipop, reduceCtorEq, false_and, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩) <;> omega
    · by_cases han : a = n
      · subst han
        simp only [Equiv.coe_fn_mk, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hb, coneWithTail,
          graphWithTail, coneGraph, infiniteLollipop]
        exact ⟨fun _ ↦ Or.inl ⟨by omega, by omega, by omega⟩, fun _ ↦ trivial⟩
      · simp only [Equiv.coe_fn_mk, ha, han, hb, ↓reduceDIte, ↓reduceIte, coneWithTail,
          graphWithTail, infiniteLollipop, reduceCtorEq, and_false, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩) <;> omega
    · by_cases han : a = n <;> by_cases hbn : b = n
      · subst han; subst hbn
        simp only [Equiv.coe_fn_mk, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, coneWithTail,
          graphWithTail, coneGraph, infiniteLollipop, false_iff]
        rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩) <;> omega
      · subst han
        simp only [Equiv.coe_fn_mk, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hb, hbn,
          coneWithTail, graphWithTail, true_and, infiniteLollipop]
        constructor
        · intro h; exact Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)
        · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩) <;> omega
      · subst hbn
        simp only [Equiv.coe_fn_mk, ha, han, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
          coneWithTail, graphWithTail, and_true, infiniteLollipop]
        constructor
        · intro h; exact Or.inr (Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)
        · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩) <;> omega
      · simp only [Equiv.coe_fn_mk, ha, han, hb, hbn, ↓reduceDIte, ↓reduceIte, coneWithTail,
          graphWithTail, infiniteLollipop]
        constructor
        · intro h; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
        · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, h1 | h2⟩) <;> omega

/-- Evaluation of `infiniteLollipopIsoGraphWithTail` on clique vertices `k < n`. -/
theorem infiniteLollipopIsoGraphWithTail_apply_lt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    infiniteLollipopIsoGraphWithTail n hn k = (Sum.inl ⟨k, hk⟩ : Fin n ⊕ ℕ) := by
  simp [infiniteLollipopIsoGraphWithTail, hk]

/-- Evaluation of `infiniteLollipopIsoConeWithTail` on `k < n`. -/
theorem infiniteLollipopIsoConeWithTail_apply_lt (n : ℕ) {k : ℕ} (hk : k < n) :
    infiniteLollipopIsoConeWithTail n k = (Sum.inl (some ⟨k, hk⟩) : Option (Fin n) ⊕ ℕ) := by
  simp [infiniteLollipopIsoConeWithTail, hk]

/-! ### 3. Local Finiteness, Degree Bounds, and Graph Adjacency Operators -/

/-- `graphWithTail G r` is locally finite whenever `V` is finite. -/
theorem isLocallyFinite_graphWithTail {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    IsLocallyFiniteGraph (graphWithTail G r) := by
  classical
  have := Fintype.ofFinite V
  rintro (u | k)
  · refine ((Finset.univ.image Sum.inl ∪ {Sum.inr 0} : Finset (V ⊕ ℕ)).finite_toSet).subset ?_
    rintro (v | m) h
    · simp
    · simp only [SimpleGraph.mem_neighborSet, graphWithTail] at h
      simp [h.2]
  · refine (({Sum.inl r, Sum.inr (k - 1), Sum.inr (k + 1)} : Finset (V ⊕ ℕ)).finite_toSet).subset
      ?_
    rintro (v | m) h
    · simp only [SimpleGraph.mem_neighborSet, graphWithTail] at h
      simp [h.2]
    · simp only [SimpleGraph.mem_neighborSet, graphWithTail] at h
      rcases h with rfl | rfl <;> simp

/-- Uniform degree bound for `graphWithTail G r`: every vertex has degree at most
`Fintype.card V + 2`. -/
theorem card_neighborSet_graphWithTail_le {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V)
    (x : V ⊕ ℕ) :
    Nat.card ((graphWithTail G r).neighborSet x) ≤ Fintype.card V + 2 := by
  classical
  have hfin := isLocallyFinite_graphWithTail G r x
  rw [nat_card_eq_toFinset_card hfin]
  cases x with
  | inl u =>
    have hsub : hfin.toFinset ⊆ Finset.univ.image Sum.inl ∪ {Sum.inr 0} := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      cases y with
      | inl v => simp
      | inr m =>
        simp only [SimpleGraph.mem_neighborSet, graphWithTail] at hy
        simp [hy.2]
    calc hfin.toFinset.card
        ≤ (Finset.univ.image Sum.inl ∪ ({Sum.inr 0} : Finset (V ⊕ ℕ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image (Sum.inl : V → V ⊕ ℕ)).card + ({Sum.inr 0} : Finset (V ⊕ ℕ)).card :=
          Finset.card_union_le _ _
      _ ≤ Fintype.card V + 1 := by
          gcongr
          · exact Finset.card_image_le
          · simp
      _ ≤ Fintype.card V + 2 := by omega
  | inr k =>
    cases k with
    | zero =>
      have hsub : hfin.toFinset ⊆ ({Sum.inl r, Sum.inr 1} : Finset (V ⊕ ℕ)) := by
        intro y hy
        rw [Set.Finite.mem_toFinset] at hy
        cases y with
        | inl v =>
          simp only [SimpleGraph.mem_neighborSet, graphWithTail] at hy
          simp [hy.2]
        | inr m =>
          simp only [SimpleGraph.mem_neighborSet, graphWithTail] at hy
          rcases hy with rfl | h <;> [simp; omega]
      calc hfin.toFinset.card
          ≤ ({Sum.inl r, Sum.inr 1} : Finset (V ⊕ ℕ)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
        _ ≤ Fintype.card V + 2 := Nat.le_add_left _ _
    | succ k =>
      have hsub : hfin.toFinset ⊆ ({Sum.inr k, Sum.inr (k + 2)} : Finset (V ⊕ ℕ)) := by
        intro y hy
        rw [Set.Finite.mem_toFinset] at hy
        cases y with
        | inl v =>
          simp only [SimpleGraph.mem_neighborSet, graphWithTail] at hy
          omega
        | inr m =>
          simp only [SimpleGraph.mem_neighborSet, graphWithTail] at hy
          rcases hy with rfl | h
          · simp
          · have hm : m = k := by omega
            simp [hm]
      calc hfin.toFinset.card
          ≤ ({Sum.inr k, Sum.inr (k + 2)} : Finset (V ⊕ ℕ)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
        _ ≤ Fintype.card V + 2 := Nat.le_add_left _ _

/-- `infiniteLollipop n` is locally finite for every `n : ℕ`. -/
theorem isLocallyFinite_infiniteLollipop (n : ℕ) :
    IsLocallyFiniteGraph (infiniteLollipop n) := by
  intro u
  refine ((Finset.range (n + 1) ∪ {u - 1, u + 1} : Finset ℕ).finite_toSet).subset ?_
  intro v hv
  simp only [SimpleGraph.mem_neighborSet, infiniteLollipop] at hv
  simp only [Finset.coe_union, Finset.coe_range, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_union, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hv with ⟨_, hv, _⟩ | ⟨hn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, rfl | rfl⟩ <;> omega

/-- Uniform degree bound for `infiniteLollipop n`: every vertex has degree at most `n + 2`. -/
theorem card_neighborSet_infiniteLollipop_le (n u : ℕ) :
    Nat.card ((infiniteLollipop n).neighborSet u) ≤ n + 2 := by
  have hfin := isLocallyFinite_infiniteLollipop n u
  rw [nat_card_eq_toFinset_card hfin]
  have hsub : hfin.toFinset ⊆ Finset.range n ∪ {u - 1, u + 1} := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    simp only [SimpleGraph.mem_neighborSet, infiniteLollipop] at hv
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rcases hv with ⟨_, hv, _⟩ | ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, rfl | rfl⟩ <;> omega
  calc hfin.toFinset.card
      ≤ (Finset.range n ∪ {u - 1, u + 1}).card := Finset.card_le_card hsub
    _ ≤ (Finset.range n).card + ({u - 1, u + 1} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ n + 2 := by
        rw [Finset.card_range]
        gcongr
        exact Finset.card_le_two

/-- Bounded self-adjoint adjacency operator of `graphWithTail G r` on `ℓ²(V ⊕ ℕ)`. -/
def graphWithTailAdjOp {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    lp (fun _ : V ⊕ ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ⊕ ℕ ↦ ℂ) 2 :=
  adjOpOfBddDegree (graphWithTail G r) (isLocallyFinite_graphWithTail G r)
    (card_neighborSet_graphWithTail_le G r)

/-- `graphWithTailAdjOp G r` is self-adjoint. -/
theorem isSelfAdjoint_graphWithTailAdjOp {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    IsSelfAdjoint (graphWithTailAdjOp G r) :=
  isSelfAdjoint_adjOpOfBddDegree _ _ _

/-- Bounded self-adjoint adjacency operator of `infiniteLollipop n` on `ℓ²(ℕ)`. -/
def lollipopAdjOp (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  adjOpOfBddDegree (infiniteLollipop n) (isLocallyFinite_infiniteLollipop n)
    (card_neighborSet_infiniteLollipop_le n)

/-- `lollipopAdjOp n` is self-adjoint. -/
theorem isSelfAdjoint_lollipopAdjOp (n : ℕ) : IsSelfAdjoint (lollipopAdjOp n) :=
  isSelfAdjoint_adjOpOfBddDegree _ _ _

/-- Coordinatewise neighbor sum formula for `lollipopAdjOp n`. -/
theorem lollipopAdjOp_apply_sum (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (x : ℕ) :
    (lollipopAdjOp n f : ℕ → ℂ) x =
      ∑ y ∈ (isLocallyFinite_infiniteLollipop n x).toFinset, (f : ℕ → ℂ) y := by
  rfl

/-- Bounded self-adjoint adjacency operator of `coneWithTail G` on `ℓ²(Option V ⊕ ℕ)`. -/
def coneAdjOp {V : Type*} [Fintype V] (G : SimpleGraph V) :
    lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 :=
  graphWithTailAdjOp (coneGraph G) none

/-- `coneAdjOp G` is self-adjoint. -/
theorem isSelfAdjoint_coneAdjOp {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsSelfAdjoint (coneAdjOp G) :=
  isSelfAdjoint_graphWithTailAdjOp _ _

/-- `graphWithTailAdjOp` equals `adjOpOfBddDegree` on `graphWithTail G r`. -/
theorem graphWithTailAdjOp_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    graphWithTailAdjOp G r =
      adjOpOfBddDegree (graphWithTail G r) (isLocallyFinite_graphWithTail G r)
        (card_neighborSet_graphWithTail_le G r) := by
  rfl

/-- `lollipopAdjOp n` equals `adjOpOfBddDegree` on `infiniteLollipop n`. -/
theorem lollipopAdjOp_eq (n : ℕ) :
    lollipopAdjOp n =
      adjOpOfBddDegree (infiniteLollipop n) (isLocallyFinite_infiniteLollipop n)
        (card_neighborSet_infiniteLollipop_le n) := by
  rfl

/-- `coneAdjOp G` equals `graphWithTailAdjOp (coneGraph G) none`. -/
theorem coneAdjOp_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    coneAdjOp G = graphWithTailAdjOp (coneGraph G) none := by
  rfl

/-- Coordinatewise neighbor sum formula for `coneAdjOp G`. -/
theorem coneAdjOp_apply_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) (x : Option V ⊕ ℕ) :
    (coneAdjOp G f : Option V ⊕ ℕ → ℂ) x =
      ∑ y ∈ (isLocallyFinite_graphWithTail (coneGraph G) none x).toFinset,
        (f : Option V ⊕ ℕ → ℂ) y := by
  rfl

/-! ### 4. Oracle Projection and Spatial Search Hamiltonian -/

/-- Orthogonal projection `P_w = |e_w⟩⟨e_w|` onto the subspace spanned by `e_w` in `ℓ²(V)`
(`main.tex:263`). -/
def rankOneProj {V : Type*} (w : V) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  InnerProductSpace.rankOne ℂ (basisVec w) (basisVec w)

/-- Evaluation of `rankOneProj w` on a vector `f ∈ ℓ²(V)`. -/
theorem rankOneProj_apply {V : Type*} (w : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    rankOneProj w f = (f : V → ℂ) w • basisVec w := by
  simp only [rankOneProj, InnerProductSpace.rankOne_apply, inner_basisVec_left]

/-- Coordinatewise evaluation of `rankOneProj w`. -/
theorem rankOneProj_apply_coord {V : Type*} [DecidableEq V] (w : V)
    (f : lp (fun _ : V ↦ ℂ) 2) (x : V) :
    (rankOneProj w f : V → ℂ) x = if x = w then (f : V → ℂ) w else 0 := by
  rw [rankOneProj_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  split_ifs <;> simp

/-- `rankOneProj w` is self-adjoint. -/
theorem isSelfAdjoint_rankOneProj {V : Type*} (w : V) :
    IsSelfAdjoint (rankOneProj w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneProj_apply, inner_smul_left, inner_smul_right,
    inner_basisVec_left, inner_basisVec_right, star_def]
  ring

/-- Norm of `rankOneProj w f` equals `‖(f : V → ℂ) w‖`. -/
theorem norm_rankOneProj_apply {V : Type*} (w : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    ‖rankOneProj w f‖ = ‖(f : V → ℂ) w‖ := by
  rw [rankOneProj_apply, norm_smul, norm_basisVec, mul_one]

/-- `equivUnitary e` intertwines `rankOneProj w` and `rankOneProj (e w)`. -/
theorem equivUnitary_rankOneProj {V W : Type*} (e : V ≃ W) (w : V) (f : lp (fun _ : V ↦ ℂ) 2) :
    rankOneProj (e w) (equivUnitary e f) = equivUnitary e (rankOneProj w f) := by
  rw [rankOneProj_apply, rankOneProj_apply, map_smul, equivUnitary_basisVec]
  congr 1
  change (f : V → ℂ) (e.symm (e w)) = (f : V → ℂ) w
  simp

/-- Spatial search Hamiltonian `A + γ P_w` (`main.tex:261, 578`). -/
def searchHamiltonian {V : Type*}
    (A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) (γ : ℝ) (w : V) :
    lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 :=
  A + (γ : ℂ) • rankOneProj w

/-- Evaluation of `searchHamiltonian A γ w`. -/
theorem searchHamiltonian_apply {V : Type*}
    (A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) (γ : ℝ) (w : V)
    (f : lp (fun _ : V ↦ ℂ) 2) :
    searchHamiltonian A γ w f = A f + (γ : ℂ) • rankOneProj w f := by
  rfl

/-- `searchHamiltonian A γ w` is self-adjoint whenever `A` is self-adjoint. -/
theorem isSelfAdjoint_searchHamiltonian {V : Type*}
    {A : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2} (hA : IsSelfAdjoint A)
    (γ : ℝ) (w : V) :
    IsSelfAdjoint (searchHamiltonian A γ w) := by
  unfold searchHamiltonian
  have hγ : IsSelfAdjoint ((γ : ℂ) • rankOneProj w) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      (isSelfAdjoint_rankOneProj w).star_eq]
  exact hA.add hγ

/-- Spatial search Hamiltonian on the infinite lollipop `ℒ_n(γ)` with oracle at vertex `w`
(`main.tex:283-295, 490-501`). -/
def lollipopHamiltonian (n : ℕ) (γ : ℝ) (w : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  searchHamiltonian (lollipopAdjOp n) γ w

/-- `lollipopHamiltonian n γ w` is self-adjoint. -/
theorem isSelfAdjoint_lollipopHamiltonian (n : ℕ) (γ : ℝ) (w : ℕ) :
    IsSelfAdjoint (lollipopHamiltonian n γ w) :=
  isSelfAdjoint_searchHamiltonian (isSelfAdjoint_lollipopAdjOp n) γ w

/-- Evaluation of `lollipopHamiltonian n γ w`. -/
theorem lollipopHamiltonian_apply (n : ℕ) (γ : ℝ) (w : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lollipopHamiltonian n γ w f = lollipopAdjOp n f + (γ : ℂ) • rankOneProj w f := by
  rfl

/-- Spatial search Hamiltonian `ℋ_0 + γ P_w` on `Ĝ(P_∞)` with oracle at vertex `w` of `G`
(`main.tex:578`). -/
def coneSearchHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ) (w : V) :
    lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 :=
  searchHamiltonian (coneAdjOp G) γ (Sum.inl (some w))

/-- `coneSearchHamiltonian G γ w` is self-adjoint. -/
theorem isSelfAdjoint_coneSearchHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V)
    (γ : ℝ) (w : V) :
    IsSelfAdjoint (coneSearchHamiltonian G γ w) :=
  isSelfAdjoint_searchHamiltonian (isSelfAdjoint_coneAdjOp G) γ (Sum.inl (some w))

/-- Definitional equality `coneSearchHamiltonian G γ w = searchHamiltonian (coneAdjOp G) γ _`. -/
theorem coneSearchHamiltonian_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ) (w : V) :
    coneSearchHamiltonian G γ w = searchHamiltonian (coneAdjOp G) γ (Sum.inl (some w)) := by
  rfl

/-- Evaluation of `coneSearchHamiltonian G γ w`. -/
theorem coneSearchHamiltonian_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ) (w : V)
    (f : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
    coneSearchHamiltonian G γ w f =
      coneAdjOp G f + (γ : ℂ) • rankOneProj (Sum.inl (some w)) f := by
  rfl

/-! ### 5. Initial States `z_1` -/

/-- The initial state `z_1 = n^{-1/2} ∑_{j=0}^{n-1} e_j` on `ℓ²(ℕ)` (`main.tex:306`). -/
def lollipopInitVec (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((Real.sqrt n : ℝ)⁻¹ : ℂ) • ∑ j ∈ Finset.range n, basisVec j

/-- Coordinatewise formula for `lollipopInitVec n`. -/
theorem lollipopInitVec_apply (n j : ℕ) :
    (lollipopInitVec n : ℕ → ℂ) j = if j < n then ((Real.sqrt n : ℝ)⁻¹ : ℂ) else 0 := by
  classical
  simp only [lollipopInitVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ((∑ i ∈ Finset.range n, basisVec i : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) j =
      if j < n then 1 else 0 := by
    have h := congr_fun (lp.coeFn_sum (E := fun _ : ℕ ↦ ℂ) (p := 2)
      (fun i : ℕ ↦ basisVec i) (Finset.range n)) j
    rw [h, Finset.sum_apply]
    simp only [basisVec_apply]
    by_cases hj : j < n
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro b hb
        have hbn : b < n := Finset.mem_range.mp hb
        have hne : j ≠ b := by omega
        simp [hne]
  rw [hsum]
  split_ifs <;> simp

/-- `lollipopInitVec n` is a unit vector for `n ≥ 1`. -/
theorem norm_lollipopInitVec {n : ℕ} (hn : 1 ≤ n) : ‖lollipopInitVec n‖ = 1 := by
  have hsq : ‖lollipopInitVec n‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    have hinner :
        ⟪lollipopInitVec n, lollipopInitVec n⟫_ℂ = ((‖lollipopInitVec n‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← hinner]
    simp only [lollipopInitVec, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      Complex.ofReal_one]
    have hdiag : ∀ x ∈ Finset.range n,
        ∑ i ∈ Finset.range n, ⟪basisVec i, basisVec x⟫_ℂ = 1 := by
      intro x hx
      rw [Finset.sum_eq_single x]
      · rw [inner_self_eq_norm_sq_to_K, norm_basisVec]; simp
      · intro i _ hix
        rw [inner_basisVec_left, basisVec_apply]
        simp [hix]
      · intro hnot; exact False.elim (hnot hx)
    rw [← Finset.mul_sum]
    have hsum1 : ∑ x ∈ Finset.range n,
        ∑ i ∈ Finset.range n, ⟪basisVec i, basisVec x⟫_ℂ = (n : ℂ) := by
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum1]
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  nlinarith [norm_nonneg (lollipopInitVec n)]

/-- Natural embedding `z_1 = |V|^{-1/2} ∑_{v ∈ V} e_{inl (some v)}` of the principal eigenvector of
a regular finite graph `G` into `ℓ²(Option V ⊕ ℕ)` (`main.tex:574`). -/
def coneInitVec (V : Type*) [Fintype V] : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 :=
  ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ) •
    ∑ v : V, basisVec (Sum.inl (some v) : Option V ⊕ ℕ)

/-- Expansion of `coneInitVec V` as a normalized finite sum of standard basis vectors. -/
theorem coneInitVec_eq_smul_sum (V : Type*) [Fintype V] :
    coneInitVec V =
      ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ) •
        ∑ v : V, basisVec (Sum.inl (some v) : Option V ⊕ ℕ) := by
  rfl

/-- Coordinatewise formula for `coneInitVec V`. -/
theorem coneInitVec_apply {V : Type*} [Fintype V] (x : Option V ⊕ ℕ) :
    (coneInitVec V : Option V ⊕ ℕ → ℂ) x =
      match x with
      | Sum.inl (some _) => ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ)
      | _ => 0 := by
  classical
  simp only [coneInitVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have h := congr_fun (lp.coeFn_sum (E := fun _ : Option V ⊕ ℕ ↦ ℂ) (p := 2)
    (fun v : V ↦ basisVec (Sum.inl (some v) : Option V ⊕ ℕ)) Finset.univ) x
  rw [h, Finset.sum_apply]
  simp only [basisVec_apply]
  cases x with
  | inl o =>
    cases o with
    | none => simp
    | some u =>
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ u))
  | inr k => simp

/-- `coneInitVec V` is a unit vector whenever `V` is nonempty. -/
theorem norm_coneInitVec {V : Type*} [Fintype V] [Nonempty V] :
    ‖coneInitVec V‖ = 1 := by
  classical
  have hsq : ‖coneInitVec V‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    have hinner : ⟪coneInitVec V, coneInitVec V⟫_ℂ = ((‖coneInitVec V‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← hinner]
    simp only [coneInitVec, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      Complex.ofReal_one]
    have hdiag : ∀ x : V,
        ∑ i : V, ⟪basisVec (Sum.inl (some i) : Option V ⊕ ℕ),
          basisVec (Sum.inl (some x) : Option V ⊕ ℕ)⟫_ℂ = 1 := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [inner_self_eq_norm_sq_to_K, norm_basisVec]; simp
      · intro i _ hix
        rw [inner_basisVec_left, basisVec_apply]
        simp [hix]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ x))
    rw [← Finset.mul_sum]
    have hsum1 : ∑ x : V, ∑ i : V, ⟪basisVec (Sum.inl (some i) : Option V ⊕ ℕ),
        basisVec (Sum.inl (some x) : Option V ⊕ ℕ)⟫_ℂ = (Fintype.card V : ℂ) := by
      rw [Finset.sum_congr rfl (fun x _ ↦ hdiag x), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    rw [hsum1]
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
  nlinarith [norm_nonneg (coneInitVec V)]

/-- Exact overlap `ε₁ = |⟨e_w, z_1⟩| = |V|^{-1/2}` for any vertex `w : V`. -/
theorem norm_inner_coneInitVec {V : Type*} [Fintype V] (w : V) :
    ‖⟪basisVec (Sum.inl (some w) : Option V ⊕ ℕ), coneInitVec V⟫_ℂ‖ =
      (Real.sqrt (Fintype.card V))⁻¹ := by
  rw [inner_basisVec_left, coneInitVec_apply]
  simp

/-! ### 6. Continuous-Time Quantum Walk `e^{-itH}` and Unitarity -/

/-- Continuous-time quantum walk `e^{-itH}` generated by a bounded operator `H` on a complex
Hilbert space (`main.tex:247-248`). -/
def quantumWalk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- At `t = 0`, `quantumWalk H 0 = 1`. -/
@[simp]
theorem quantumWalk_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →L[ℂ] E) :
    quantumWalk H 0 = 1 := by
  simp [quantumWalk]

/-- Semigroup law `e^{-i(s + t)H} = e^{-isH} ∘ e^{-itH}`. -/
theorem quantumWalk_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (s t : ℝ) :
    quantumWalk H (s + t) = (quantumWalk H s).comp (quantumWalk H t) := by
  unfold quantumWalk
  have h : (-Complex.I * ((s + t : ℝ) : ℂ)) • H =
      ((-Complex.I * (s : ℂ)) + (-Complex.I * (t : ℂ))) • H := by
    push_cast; ring_nf
  rw [h, ContinuousLinearMap.exp_add_smul]

/-- Adjoint of `e^{-itH}` for self-adjoint `H` is `e^{itH} = e^{-i(-t)H}`. -/
theorem star_quantumWalk_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (quantumWalk H t) = quantumWalk H (-t) := by
  unfold quantumWalk
  rw [NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1
  simp [Complex.conj_ofReal]

/-- Left unitarity: `(e^{-itH})^* ∘ e^{-itH} = 1` for self-adjoint `H`. -/
theorem star_comp_quantumWalk_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    (star (quantumWalk H t)).comp (quantumWalk H t) = 1 := by
  rw [star_quantumWalk_of_isSelfAdjoint hH, ← quantumWalk_add, neg_add_cancel, quantumWalk_zero]

/-- Right unitarity: `e^{-itH} ∘ (e^{-itH})^* = 1` for self-adjoint `H`. -/
theorem quantumWalk_comp_star_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    (quantumWalk H t).comp (star (quantumWalk H t)) = 1 := by
  rw [star_quantumWalk_of_isSelfAdjoint hH, ← quantumWalk_add, add_neg_cancel, quantumWalk_zero]

/-- Unitarity on inner products: `⟨e^{-itH} x, e^{-itH} y⟩ = ⟨x, y⟩`. -/
theorem inner_quantumWalk_apply_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (t : ℝ) (x y : E) :
    ⟪quantumWalk H t x, quantumWalk H t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, ((star (quantumWalk H t)).comp (quantumWalk H t)) y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [star_comp_quantumWalk_of_isSelfAdjoint hH]
  rfl

/-- Unitarity on norms: `‖e^{-itH} x‖ = ‖x‖`. -/
theorem norm_quantumWalk_apply_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (t : ℝ) (x : E) :
    ‖quantumWalk H t x‖ = ‖x‖ := by
  have hsq : ‖quantumWalk H t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have h1 : ⟪quantumWalk H t x, quantumWalk H t x⟫_ℂ = ((‖quantumWalk H t x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← h1, ← h2, inner_quantumWalk_apply_of_isSelfAdjoint hH]
  nlinarith [norm_nonneg (quantumWalk H t x), norm_nonneg x]

/-- Action of `e^{-itH}` on an eigenvector `H v = μ • v`. -/
theorem quantumWalk_apply_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} {v : E} {μ : ℂ}
    (hv : H v = μ • v) (t : ℝ) :
    quantumWalk H t v = Complex.exp (-Complex.I * (t : ℂ) * μ) • v := by
  unfold quantumWalk
  have hv' : ((-Complex.I * (t : ℂ)) • H) v = (-Complex.I * (t : ℂ) * μ) • v := by
    simp [hv, smul_smul]
  simpa [Complex.exp_eq_exp_ℂ] using ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hv'

/-- Time derivative of the continuous-time quantum walk:
`d/dt (e^{-itH} x) = -i H (e^{-itH} x)` (`main.tex:634-635`). -/
theorem hasDerivAt_quantumWalk_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ quantumWalk H u x)
      ((-Complex.I) • H (quantumWalk H t x)) t := by
  let A : E →L[ℂ] E := (-Complex.I) • H
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) x)
      ((NormedSpace.exp (t • A) * A) x) t :=
    ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    (Commute.refl A).smul_left t |>.exp_left
  have hsmul : ∀ u : ℝ, u • A = (-Complex.I * (u : ℂ)) • H := fun u ↦ by
    ext y
    change (u : ℂ) • ((-Complex.I) • H y) = (-Complex.I * (u : ℂ)) • H y
    rw [smul_smul, mul_comm]
  have heq : (fun u : ℝ ↦ quantumWalk H u x) = (fun u : ℝ ↦ NormedSpace.exp (u • A) x) := by
    ext u
    simp only [quantumWalk, hsmul]
  rw [heq]
  convert h2 using 1
  rw [hcomm.eq]
  change (-Complex.I) • H (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) x) =
    A (NormedSpace.exp (t • A) x)
  rw [hsmul t]
  rfl

/-- Conjugation of `quantumWalk` by a `LinearIsometryEquiv` intertwining the Hamiltonians. -/
theorem linearIsometryEquiv_quantumWalk_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) {H₁ : E →L[ℂ] E} {H₂ : F →L[ℂ] F}
    (hconj : ∀ x : E, H₂ (U x) = U (H₁ x)) (t : ℝ) (x : E) :
    quantumWalk H₂ t (U x) = U (quantumWalk H₁ t x) := by
  let A₁ : E →L[ℂ] E := (-Complex.I * (t : ℂ)) • H₁
  let A₂ : F →L[ℂ] F := (-Complex.I * (t : ℂ)) • H₂
  have hA : ∀ y : E, A₂ (U y) = U (A₁ y) := fun y ↦ by
    simp [A₁, A₂, hconj, map_smul]
  have hpow : ∀ k : ℕ, (A₂ ^ k) (U x) = U ((A₁ ^ k) x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change A₂ ((A₂ ^ k) (U x)) = U (A₁ ((A₁ ^ k) x))
      rw [ih, hA]
  have hsum : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • (A₂ ^ k)) (U x) =
      U (((k.factorial : ℂ)⁻¹ • (A₁ ^ k)) x) := fun k ↦ by
    simp [hpow, map_smul]
  change (NormedSpace.exp A₂) (U x) = U ((NormedSpace.exp A₁) x)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs1 : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (A₁ ^ k))) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable_of_mem_ball (𝕂 := ℂ) (x := A₁)
        (by rw [NormedSpace.expSeries_radius_eq_top]
            exact Metric.mem_eball.mpr (edist_lt_top _ _)))
  have hs2 : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (A₂ ^ k))) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable_of_mem_ball (𝕂 := ℂ) (x := A₂)
        (by rw [NormedSpace.expSeries_radius_eq_top]
            exact Metric.mem_eball.mpr (edist_lt_top _ _)))
  have hev1 : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • A₁ ^ k) x =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A₁ ^ k) x :=
    (ContinuousLinearMap.apply ℂ E x).map_tsum hs1
  have hev2 : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • A₂ ^ k) (U x) =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A₂ ^ k) (U x) :=
    (ContinuousLinearMap.apply ℂ F (U x)).map_tsum hs2
  rw [hev1, hev2]
  have hs1x : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • A₁ ^ k) x)
      (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A₁ ^ k) x) :=
    ((ContinuousLinearMap.apply ℂ E x).hasSum hs1.hasSum).summable.hasSum
  have hUsum : HasSum (fun k : ℕ ↦ U (((k.factorial : ℂ)⁻¹ • A₁ ^ k) x))
      (U (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A₁ ^ k) x)) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum hs1x
  rw [tsum_congr hsum]
  exact hUsum.tsum_eq

/-! ### 7. Two-Bound-State Fidelity Approximation Lemma -/

/-- Two-bound-state fidelity approximation: if `v₁, v₂` are orthonormal eigenvectors of a bounded
self-adjoint operator `H` with real eigenvalues `λ₁, λ₂`, then for any unit vectors `e, z`, the
transition amplitude `⟨e, e^{-itH} z⟩` agrees with the two-dimensional bound-state projection up
to `√(1 - |⟨v₁, z⟩|² - |⟨v₂, z⟩|²)`. -/
theorem fidelity_two_eigenstate_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {v₁ v₂ e z : E} {lam₁ lam₂ : ℝ}
    (hv₁ : H v₁ = (lam₁ : ℂ) • v₁) (hv₂ : H v₂ = (lam₂ : ℂ) • v₂)
    (hn₁ : ‖v₁‖ = 1) (hn₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0)
    (hne : ‖e‖ = 1) (hnz : ‖z‖ = 1) (t : ℝ) :
    ‖⟪e, quantumWalk H t z⟫_ℂ -
      (Complex.exp (-Complex.I * (t : ℂ) * (lam₁ : ℂ)) * ⟪e, v₁⟫_ℂ * ⟪v₁, z⟫_ℂ +
       Complex.exp (-Complex.I * (t : ℂ) * (lam₂ : ℂ)) * ⟪e, v₂⟫_ℂ * ⟪v₂, z⟫_ℂ)‖ ≤
      Real.sqrt (1 - ‖⟪v₁, z⟫_ℂ‖ ^ 2 - ‖⟪v₂, z⟫_ℂ‖ ^ 2) := by
  let c₁ : ℂ := ⟪v₁, z⟫_ℂ
  let c₂ : ℂ := ⟪v₂, z⟫_ℂ
  let r : E := z - c₁ • v₁ - c₂ • v₂
  have hz_eq : z = c₁ • v₁ + c₂ • v₂ + r := by simp [r]
  have hwalk : quantumWalk H t z =
      (c₁ * Complex.exp (-Complex.I * (t : ℂ) * (lam₁ : ℂ))) • v₁ +
      (c₂ * Complex.exp (-Complex.I * (t : ℂ) * (lam₂ : ℂ))) • v₂ +
      quantumWalk H t r := by
    conv_lhs => rw [hz_eq]
    simp only [map_add, map_smul, quantumWalk_apply_eigenvector hv₁,
      quantumWalk_apply_eigenvector hv₂, smul_smul]
  have hdiff : ⟪e, quantumWalk H t z⟫_ℂ -
      (Complex.exp (-Complex.I * (t : ℂ) * (lam₁ : ℂ)) * ⟪e, v₁⟫_ℂ * c₁ +
       Complex.exp (-Complex.I * (t : ℂ) * (lam₂ : ℂ)) * ⟪e, v₂⟫_ℂ * c₂) =
      ⟪e, quantumWalk H t r⟫_ℂ := by
    rw [hwalk]
    simp only [inner_add_right, inner_smul_right]
    ring
  rw [hdiff]
  have hcs : ‖⟪e, quantumWalk H t r⟫_ℂ‖ ≤ ‖r‖ := by
    calc ‖⟪e, quantumWalk H t r⟫_ℂ‖
        ≤ ‖e‖ * ‖quantumWalk H t r‖ := norm_inner_le_norm e _
      _ = ‖r‖ := by rw [hne, one_mul, norm_quantumWalk_apply_of_isSelfAdjoint hH]
  have hr_sq : ‖r‖ ^ 2 = 1 - ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 := by
    have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have hv₁_self : ⟪v₁, v₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hn₁]; simp
    have hv₂_self : ⟪v₂, v₂⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hn₂]; simp
    have hz_self : ⟪z, z⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnz]; simp
    have hc₁_sq : (starRingEnd ℂ) c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have hc₂_sq : (starRingEnd ℂ) c₂ * c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have h1 : ⟪r, r⟫_ℂ = ((1 - ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hv₁_self, hv₂_self, hz_self, horth, h21, mul_zero, mul_one]
      have hzv₁ : ⟪z, v₁⟫_ℂ = (starRingEnd ℂ) c₁ := by simp [c₁]
      have hzv₂ : ⟪z, v₂⟫_ℂ = (starRingEnd ℂ) c₂ := by simp [c₂]
      rw [hzv₁, hzv₂]
      change (1 : ℂ) - (starRingEnd ℂ) c₁ * c₁ - (starRingEnd ℂ) c₂ * c₂ -
        c₁ * ((starRingEnd ℂ) c₁ - (starRingEnd ℂ) c₁ - 0) -
        c₂ * ((starRingEnd ℂ) c₂ - 0 - (starRingEnd ℂ) c₂) = _
      rw [hc₁_sq, hc₂_sq]
      push_cast
      ring
    have h2 : ⟪r, r⟫_ℂ = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    exact Complex.ofReal_injective (h2.symm.trans h1)
  calc ‖⟪e, quantumWalk H t r⟫_ℂ‖
      ≤ ‖r‖ := hcs
    _ = Real.sqrt (‖r‖ ^ 2) := (Real.sqrt_sq (norm_nonneg r)).symm
    _ = Real.sqrt (1 - ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2) := by rw [hr_sq]

/-! ### 8. Exponentially Decaying States and Optimal Spatial Search -/

/-- A time-dependent state `ψ : ℝ → ℓ²(ℕ)` is *exponentially decaying* if there exist `M : ℕ`,
`C ≥ 0`, and `0 ≤ κ < 1` such that `|⟨e_m, ψ(t)⟩| ≤ C · κ^m` for all `m ≥ M` and all `t : ℝ`
(`main.tex:620-622`). -/
def IsExponentiallyDecaying (ψ : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∃ (M : ℕ) (C κ : ℝ), 0 ≤ C ∧ 0 ≤ κ ∧ κ < 1 ∧
    ∀ (t : ℝ) (m : ℕ), M ≤ m → ‖⟪basisVec m, ψ t⟫_ℂ‖ ≤ C * κ ^ m

/-- Characterization of `IsExponentiallyDecaying`. -/
theorem isExponentiallyDecaying_iff (ψ : ℝ → lp (fun _ : ℕ ↦ ℂ) 2) :
    IsExponentiallyDecaying ψ ↔
      ∃ (M : ℕ) (C κ : ℝ), 0 ≤ C ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ (t : ℝ) (m : ℕ), M ≤ m → ‖⟪basisVec m, ψ t⟫_ℂ‖ ≤ C * κ ^ m := by
  rfl

/-- Variant of exponential tail decay on `ℓ²(Option V ⊕ ℕ)` along the infinite path `P_∞`
(`main.tex:620-622, 650`). -/
def IsTailExponentiallyDecaying {V : Type*} (ψ : ℝ → lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) : Prop :=
  ∃ (M : ℕ) (C κ : ℝ), 0 ≤ C ∧ 0 ≤ κ ∧ κ < 1 ∧
    ∀ (t : ℝ) (m : ℕ), M ≤ m →
      ‖⟪basisVec (Sum.inr m : Option V ⊕ ℕ), ψ t⟫_ℂ‖ ≤ C * κ ^ m

/-- Characterization of `IsTailExponentiallyDecaying`. -/
theorem isTailExponentiallyDecaying_iff {V : Type*}
    (ψ : ℝ → lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
    IsTailExponentiallyDecaying ψ ↔
      ∃ (M : ℕ) (C κ : ℝ), 0 ≤ C ∧ 0 ≤ κ ∧ κ < 1 ∧
        ∀ (t : ℝ) (m : ℕ), M ≤ m →
          ‖⟪basisVec (Sum.inr m : Option V ⊕ ℕ), ψ t⟫_ℂ‖ ≤ C * κ ^ m := by
  rfl

/-- Optimal spatial search on a sequence of finite graphs `G_n` with attached infinite tails
(`main.tex:255-265`): there exist weights `γ n > 0` and times `t n = O(1 / ε₁)` achieving
`Ω(1)` transition fidelity from `z₁` to every vertex `w` of `G_n`. -/
def HasOptimalSpatialSearch {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (r : ∀ n, V n)
    (z₁ : ∀ n, lp (fun _ : V n ⊕ ℕ ↦ ℂ) 2) : Prop :=
  ∃ (γ : ℕ → ℝ) (t : ℕ → ℝ) (C c : ℝ), 0 < C ∧ 0 < c ∧
    (∀ᶠ n in atTop, 0 < γ n) ∧
    ∀ (w : ∀ n, V n),
      (∀ᶠ n in atTop, 0 ≤ t n ∧
        t n * ‖⟪basisVec (Sum.inl (w n) : V n ⊕ ℕ), z₁ n⟫_ℂ‖ ≤ C) ∧
      (∀ᶠ n in atTop,
        c ≤ ‖⟪basisVec (Sum.inl (w n) : V n ⊕ ℕ),
          quantumWalk (searchHamiltonian (graphWithTailAdjOp (G n) (r n)) (γ n) (Sum.inl (w n)))
            (t n) (z₁ n)⟫_ℂ‖)

/-- Characterization of `HasOptimalSpatialSearch`. -/
theorem hasOptimalSpatialSearch_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (r : ∀ n, V n)
    (z₁ : ∀ n, lp (fun _ : V n ⊕ ℕ ↦ ℂ) 2) :
    HasOptimalSpatialSearch G r z₁ ↔
      ∃ (γ : ℕ → ℝ) (t : ℕ → ℝ) (C c : ℝ), 0 < C ∧ 0 < c ∧
        (∀ᶠ n in atTop, 0 < γ n) ∧
        ∀ (w : ∀ n, V n),
          (∀ᶠ n in atTop, 0 ≤ t n ∧
            t n * ‖⟪basisVec (Sum.inl (w n) : V n ⊕ ℕ), z₁ n⟫_ℂ‖ ≤ C) ∧
          (∀ᶠ n in atTop,
            c ≤ ‖⟪basisVec (Sum.inl (w n) : V n ⊕ ℕ),
              quantumWalk
                (searchHamiltonian (graphWithTailAdjOp (G n) (r n)) (γ n) (Sum.inl (w n)))
                (t n) (z₁ n)⟫_ℂ‖) := by
  rfl

end Papers.arxiv_2301_07251

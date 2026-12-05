module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2308_05204.CombinatorialDCNDP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# 1-DCNDP Mixed-Integer Formulation and Polytope $\mathcal{P}_1$

Formalization of the 1-DCNDP mixed-integer programming (MIP) formulation, its LP-relaxation
polytope $\mathcal{P}_1$, convexity and polyhedrality of $\mathcal{P}_1$, and exact equivalence
between the 1-DCNDP MIP and combinatorial 1-DCNDP.

## Main declarations

- 1-DCNDP MIP and polytope $\mathcal{P}_1$: `edgeEndpointSum`, `IsOneDCNDPFeasible`,
  `oneDCNDPObj`, `oneDCNDPPolytope`, `isOneDCNDPFeasible_iff_mem_polytope_and_binary`,
  `isConvexPolyhedron_oneDCNDPPolytope`, `convex_oneDCNDPPolytope`, `isClosed_oneDCNDPPolytope`.
- Combinatorial equivalence: `oneDCNDPSolOfFinset`, `isOneDCNDPFeasible_solOfFinset`,
  `oneDCNDPObj_solOfFinset`, `isDCNDPFeasible_deletedVerticesOfVec`,
  `dcndpObjective_one_le_oneDCNDPObj`, `exists_oneDCNDPFeasible_obj_le_iff`,
  `IsOneDCNDPOptimal`, `isDCNDPOptimal_one_of_isOneDCNDPOptimal`,
  `isOneDCNDPOptimal_solOfFinset`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`, Section 2.1):
- Formulation `\eqref{1-dcnp}` (`\eqref{dcnp10}`–`\eqref{dcnp14}`): `IsOneDCNDPFeasible`,
  `oneDCNDPObj`, `IsOneDCNDPOptimal`.
- LP-relaxation polytope `\eqref{polytope1}` ($\mathcal{P}_1$): `oneDCNDPPolytope`,
  `isOneDCNDPFeasible_iff_mem_polytope_and_binary`, `isConvexPolyhedron_oneDCNDPPolytope`,
  `convex_oneDCNDPPolytope`, `isClosed_oneDCNDPPolytope`.
- Equivalence with combinatorial 1-DCNDP: `oneDCNDPSolOfFinset`,
  `exists_oneDCNDPFeasible_obj_le_iff`, `isDCNDPOptimal_one_of_isOneDCNDPOptimal`,
  `isOneDCNDPOptimal_solOfFinset`.
-/

@[expose] public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-! ### 1-DCNDP MIP Formulation and Polytope $\mathcal{P}_1$ -/

/-- Sum `y u + y v` of vertex decision variables at the endpoints of an unordered pair. -/
def edgeEndpointSum {V : Type*} (y : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ y u + y v, fun _ _ ↦ add_comm _ _⟩ e

theorem edgeEndpointSum_def {V : Type*} (y : V → ℝ) (e : Sym2 V) :
    edgeEndpointSum y e = Sym2.lift ⟨fun u v ↦ y u + y v, fun _ _ ↦ add_comm _ _⟩ e := rfl

@[simp, grind =]
theorem edgeEndpointSum_mk {V : Type*} (y : V → ℝ) (u v : V) :
    edgeEndpointSum y s(u, v) = y u + y v := rfl

/-- Feasibility of `(x, y)` for the 1-DCNDP mixed-integer linear program. -/
def IsOneDCNDPFeasible {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (G.edgeSet → ℝ) × (V → ℝ)) : Prop :=
  (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
    (∑ v : V, p.2 v ≤ b) ∧
    (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
    (∀ e : G.edgeSet, 0 ≤ p.1 e)

theorem isOneDCNDPFeasible_def {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    IsOneDCNDPFeasible G b p =
      ((∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : G.edgeSet, 0 ≤ p.1 e)) := rfl

theorem isOneDCNDPFeasible_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    IsOneDCNDPFeasible G b p ↔
      (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) ∧
        (∀ v : V, p.2 v = 0 ∨ p.2 v = 1) ∧
        (∀ e : G.edgeSet, 0 ≤ p.1 e) := Iff.rfl

/-- Objective function `∑ e ∈ E, x_e` of the 1-DCNDP formulation. -/
noncomputable def oneDCNDPObj {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (G.edgeSet → ℝ) × (V → ℝ)) : ℝ :=
  ∑ e : G.edgeSet, p.1 e

theorem oneDCNDPObj_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    oneDCNDPObj G p = ∑ e : G.edgeSet, p.1 e := rfl

/-- The LP-relaxation polytope `𝒫₁` of the 1-DCNDP formulation. -/
def oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    Set ((G.edgeSet → ℝ) × (V → ℝ)) :=
  {p | (∀ e : G.edgeSet, 0 ≤ p.1 e) ∧
    (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
    (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
    (∑ v : V, p.2 v ≤ b)}

theorem oneDCNDPPolytope_def {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    oneDCNDPPolytope G b =
      {p | (∀ e : G.edgeSet, 0 ≤ p.1 e) ∧
        (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
        (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
        (∑ v : V, p.2 v ≤ b)} := rfl

theorem mem_oneDCNDPPolytope_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ)
    (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    p ∈ oneDCNDPPolytope G b ↔
      (∀ e : G.edgeSet, 0 ≤ p.1 e) ∧
        (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
        (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
        (∑ v : V, p.2 v ≤ b) := Iff.rfl

/-- A point `(x, y)` is 1-DCNDP MIP-feasible iff it lies in `𝒫₁` and `y` is binary. -/
theorem isOneDCNDPFeasible_iff_mem_polytope_and_binary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (b : ℝ) (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    IsOneDCNDPFeasible G b p ↔
      p ∈ oneDCNDPPolytope G b ∧ ∀ v : V, p.2 v = 0 ∨ p.2 v = 1 := by
  refine ⟨fun ⟨hadj, hbud, hbin, hx⟩ ↦ ⟨⟨hx, fun v ↦ ?_, hadj, hbud⟩, hbin⟩,
    fun ⟨⟨hx, _, hadj, hbud⟩, hbin⟩ ↦ ⟨hadj, hbud, hbin, hx⟩⟩
  rcases hbin v with h0 | h1'
  · simp [h0]
  · simp [h1']

private def mkAffine {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : E →L[ℝ] ℝ) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := f x + c
  linear := f.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.add continuous_const

/-- The LP relaxation `𝒫₁` of 1-DCNDP is a convex polyhedron. -/
theorem isConvexPolyhedron_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    TauCeti.IsConvexPolyhedron (oneDCNDPPolytope G b) := by
  classical
  let fstCLM : ((G.edgeSet → ℝ) × (V → ℝ)) →L[ℝ] (G.edgeSet → ℝ) :=
    ContinuousLinearMap.fst ℝ (G.edgeSet → ℝ) (V → ℝ)
  let sndCLM : ((G.edgeSet → ℝ) × (V → ℝ)) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.snd ℝ (G.edgeSet → ℝ) (V → ℝ)
  let edgeProj (e : G.edgeSet) : ((G.edgeSet → ℝ) × (V → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj e).comp fstCLM
  let vertProj (v : V) : ((G.edgeSet → ℝ) × (V → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj v).comp sndCLM
  have h1 : TauCeti.IsConvexPolyhedron {p | ∀ e : G.edgeSet, mkAffine (-edgeProj e) 0 p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall _
  have h2 : TauCeti.IsConvexPolyhedron {p | ∀ v : V, mkAffine (-vertProj v) 0 p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall _
  have h3 : TauCeti.IsConvexPolyhedron {p | ∀ v : V, mkAffine (vertProj v) (-1) p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall _
  have h4 : TauCeti.IsConvexPolyhedron
      {p | ∀ e : G.edgeSet,
        mkAffine (-edgeProj e - vertProj e.1.out.1 - vertProj e.1.out.2) 1 p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall _
  have h5 : TauCeti.IsConvexPolyhedron
      {p | mkAffine (∑ v : V, vertProj v) (-b) p ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_le _
  have heq : oneDCNDPPolytope G b =
      {p | ∀ e : G.edgeSet, mkAffine (-edgeProj e) 0 p ≤ 0} ∩
      ({p | ∀ v : V, mkAffine (-vertProj v) 0 p ≤ 0} ∩
      ({p | ∀ v : V, mkAffine (vertProj v) (-1) p ≤ 0} ∩
      ({p | ∀ e : G.edgeSet,
        mkAffine (-edgeProj e - vertProj e.1.out.1 - vertProj e.1.out.2) 1 p ≤ 0} ∩
      {p | mkAffine (∑ v : V, vertProj v) (-b) p ≤ 0}))) := by
    ext p
    simp only [mem_oneDCNDPPolytope_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hsum_eval : (mkAffine (∑ v : V, vertProj v) (-b)) p = (∑ v : V, p.2 v) + -b := by
      change (∑ v : V, vertProj v) p + -b = _
      rw [sum_apply]
      rfl
    rw [hsum_eval]
    change ((∀ e : G.edgeSet, 0 ≤ p.1 e) ∧
        (∀ v : V, 0 ≤ p.2 v ∧ p.2 v ≤ 1) ∧
        (∀ (u v : V) (huv : G.Adj u v), 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩) ∧
        (∑ v : V, p.2 v ≤ b)) ↔
      ((∀ e : G.edgeSet, -p.1 e + 0 ≤ 0) ∧
        (∀ v : V, -p.2 v + 0 ≤ 0) ∧
        (∀ v : V, p.2 v + -1 ≤ 0) ∧
        (∀ e : G.edgeSet, -p.1 e - p.2 e.1.out.1 - p.2 e.1.out.2 + 1 ≤ 0) ∧
        ((∑ v : V, p.2 v) + -b ≤ 0))
    refine ⟨fun ⟨hx, hy, hadj, hbud⟩ ↦ ⟨fun e ↦ by linarith [hx e], fun v ↦ by linarith [(hy v).1],
      fun v ↦ by linarith [(hy v).2], fun e ↦ ?_, by linarith⟩,
      fun ⟨hx, hy0, hy1, hadj, hbud⟩ ↦ ⟨fun e ↦ by linarith [hx e],
        fun v ↦ ⟨by linarith [hy0 v], by linarith [hy1 v]⟩, fun u v huv ↦ ?_, by linarith⟩⟩
    · have hadj_e : G.Adj e.1.out.1 e.1.out.2 := by
        have h2e : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
          rw [Sym2.mk_fst_out_snd_out]
          exact e.2
        exact h2e
      have hsub : (⟨s(e.1.out.1, e.1.out.2), hadj_e⟩ : G.edgeSet) = e :=
        Subtype.ext (Sym2.mk_fst_out_snd_out e.1)
      have := hadj e.1.out.1 e.1.out.2 hadj_e
      rw [hsub] at this
      linarith
    · let e : G.edgeSet := ⟨s(u, v), huv⟩
      have he_eq : s(e.1.out.1, e.1.out.2) = s(u, v) := Sym2.mk_fst_out_snd_out e.1
      have h_e := hadj e
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2'] at h_e; linarith
      · rw [h1', h2'] at h_e; linarith
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The 1-DCNDP polytope `𝒫₁` is convex. -/
theorem convex_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    Convex ℝ (oneDCNDPPolytope G b) := by
  rintro p₁ hp₁ p₂ hp₂ a₁ a₂ ha₁ ha₂ hsum
  obtain ⟨hx₁, hy₁, hadj₁, hbud₁⟩ := hp₁
  obtain ⟨hx₂, hy₂, hadj₂, hbud₂⟩ := hp₂
  refine ⟨fun e ↦ ?_, fun v ↦ ⟨?_, ?_⟩, fun u v huv ↦ ?_, ?_⟩
  · dsimp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx₁ e, hx₂ e]
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy₁ v).1, (hy₂ v).1]
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy₁ v).2, (hy₂ v).2]
  · dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hadj₁ u v huv
    have h2 := hadj₂ u v huv
    nlinarith
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a₁ * ∑ x : V, p₁.2 x + a₂ * ∑ x : V, p₂.2 x
        ≤ a₁ * b + a₂ * b := by nlinarith
      _ = (a₁ + a₂) * b := by ring
      _ = b := by rw [hsum, one_mul]

/-- The 1-DCNDP polytope `𝒫₁` is closed. -/
theorem isClosed_oneDCNDPPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) :
    IsClosed (oneDCNDPPolytope G b) := by
  have heq : oneDCNDPPolytope G b =
      (⋂ e : G.edgeSet, {p : (G.edgeSet → ℝ) × (V → ℝ) | 0 ≤ p.1 e}) ∩
      ((⋂ v : V, {p : (G.edgeSet → ℝ) × (V → ℝ) | 0 ≤ p.2 v}) ∩
      ((⋂ v : V, {p : (G.edgeSet → ℝ) × (V → ℝ) | p.2 v ≤ 1}) ∩
      ((⋂ (u : V) (v : V) (huv : G.Adj u v),
        {p : (G.edgeSet → ℝ) × (V → ℝ) | 1 - p.2 u - p.2 v ≤ p.1 ⟨s(u, v), huv⟩}) ∩
      {p : (G.edgeSet → ℝ) × (V → ℝ) | ∑ v : V, p.2 v ≤ b}))) := by
    ext p
    simp only [mem_oneDCNDPPolytope_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hy, hadj, hbud⟩ ↦ ⟨hx, fun v ↦ (hy v).1, fun v ↦ (hy v).2, hadj, hbud⟩,
      fun ⟨hx, hy0, hy1, hadj, hbud⟩ ↦ ⟨hx, fun v ↦ ⟨hy0 v, hy1 v⟩, hadj, hbud⟩⟩
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun e ↦
      isClosed_le continuous_const ((continuous_apply e).comp continuous_fst)
  · exact isClosed_iInter fun v ↦
      isClosed_le continuous_const ((continuous_apply v).comp continuous_snd)
  · exact isClosed_iInter fun v ↦
      isClosed_le ((continuous_apply v).comp continuous_snd) continuous_const
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun huv ↦ ?_
    exact isClosed_le
      ((continuous_const.sub ((continuous_apply u).comp continuous_snd)).sub
        ((continuous_apply v).comp continuous_snd))
      ((continuous_apply (⟨s(u, v), huv⟩ : G.edgeSet)).comp continuous_fst)
  · have hcont_sum : Continuous (fun p : (G.edgeSet → ℝ) × (V → ℝ) ↦ ∑ v : V, p.2 v) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset V) (by simpa using continuous_const) ?_
      intro a s ha ih
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).comp continuous_snd).add ih
    exact isClosed_le hcont_sum continuous_const

/-! ### Equivalence of 1-DCNDP MIP and Combinatorial 1-DCNDP -/

/-- Canonical 1-DCNDP MIP solution induced by a vertex deletion set `D`. -/
noncomputable def oneDCNDPSolOfFinset {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    (G.edgeSet → ℝ) × (V → ℝ) := by
  classical
  exact
    (fun e ↦ if ∀ v ∈ e.1, v ∉ D then 1 else 0,
     fun v ↦ if v ∈ D then 1 else 0)

theorem oneDCNDPSolOfFinset_def {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    oneDCNDPSolOfFinset G D =
      (fun e ↦ by classical exact if ∀ v ∈ e.1, v ∉ D then 1 else 0,
       fun v ↦ by classical exact if v ∈ D then 1 else 0) := by
  unfold oneDCNDPSolOfFinset
  ext x <;> simp

/-- A budget-feasible deletion set `D` yields a feasible 1-DCNDP MIP solution. -/
theorem isOneDCNDPFeasible_solOfFinset {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ}
    {D : Finset V} (hD : IsDCNDPFeasible b D) :
    IsOneDCNDPFeasible G b (oneDCNDPSolOfFinset G D) := by
  classical
  refine ⟨fun u v huv ↦ ?_, ?_, fun v ↦ ?_, fun e ↦ ?_⟩
  · dsimp only [oneDCNDPSolOfFinset]
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;> simp [hu, hv, Sym2.mem_iff]
  · dsimp only [oneDCNDPSolOfFinset]
    simpa [Finset.sum_boole] using hD
  · dsimp only [oneDCNDPSolOfFinset]
    split_ifs <;> simp
  · dsimp only [oneDCNDPSolOfFinset]
    split_ifs <;> norm_num

/-- The 1-DCNDP MIP objective of `oneDCNDPSolOfFinset G D` equals `dcndpObjective G 1 D`. -/
theorem oneDCNDPObj_solOfFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : Finset V) :
    oneDCNDPObj G (oneDCNDPSolOfFinset G D) = (dcndpObjective G 1 D : ℝ) := by
  classical
  rw [oneDCNDPObj_def, dcndpObjective_def]
  dsimp only [oneDCNDPSolOfFinset]
  simp only [Finset.sum_boole, Nat.cast_inj]
  let S : Finset G.edgeSet := Finset.univ.filter (fun e : G.edgeSet ↦ ∀ v ∈ e.1, v ∉ D)
  have hset : kHopConnectedPairs G D 1 = (S.image Subtype.val : Set (Sym2 V)) := by
    rw [kHopConnectedPairs_one_eq]
    ext e
    simp only [Set.mem_sep_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    exact ⟨fun ⟨heG, hall⟩ ↦ ⟨⟨e, heG⟩, hall, rfl⟩, fun ⟨⟨e', heG⟩, hall, heq⟩ ↦ heq ▸ ⟨heG, hall⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Every feasible 1-DCNDP MIP solution induces a budget-feasible deletion set. -/
theorem isDCNDPFeasible_deletedVerticesOfVec {V : Type*} [Fintype V] {G : SimpleGraph V} {b : ℝ}
    {p : (G.edgeSet → ℝ) × (V → ℝ)} (hp : IsOneDCNDPFeasible G b p) :
    IsDCNDPFeasible b (deletedVerticesOfVec p.2) := by
  obtain ⟨_, hbud, hbin, _⟩ := hp
  rw [isDCNDPFeasible_iff, ← sum_binary_vec_eq_card_deletedVerticesOfVec hbin]
  exact hbud

/-- The combinatorial 1-DCNDP objective of `deletedVerticesOfVec p.2` is at most
`oneDCNDPObj G p`. -/
theorem dcndpObjective_one_le_oneDCNDPObj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {b : ℝ} {p : (G.edgeSet → ℝ) × (V → ℝ)}
    (hp : IsOneDCNDPFeasible G b p) :
    (dcndpObjective G 1 (deletedVerticesOfVec p.2) : ℝ) ≤ oneDCNDPObj G p := by
  classical
  have hobj_eq : (dcndpObjective G 1 (deletedVerticesOfVec p.2) : ℝ) =
      oneDCNDPObj G (oneDCNDPSolOfFinset G (deletedVerticesOfVec p.2)) :=
    (oneDCNDPObj_solOfFinset G (deletedVerticesOfVec p.2)).symm
  rw [hobj_eq, oneDCNDPObj_def, oneDCNDPObj_def]
  dsimp only [oneDCNDPSolOfFinset]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with hall
  · have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have h2e : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
        rw [Sym2.mk_fst_out_snd_out]
        exact e.2
      exact h2e
    have hu : p.2 e.1.out.1 = 0 :=
      (notMem_deletedVerticesOfVec_iff hp.2.2.1 e.1.out.1).mp
        (hall e.1.out.1 (Sym2.out_fst_mem e.1))
    have hv : p.2 e.1.out.2 = 0 :=
      (notMem_deletedVerticesOfVec_iff hp.2.2.1 e.1.out.2).mp
        (hall e.1.out.2 (Sym2.out_snd_mem e.1))
    have hsub : (⟨s(e.1.out.1, e.1.out.2), hadj⟩ : G.edgeSet) = e :=
      Subtype.ext (Sym2.mk_fst_out_snd_out e.1)
    have hle := hp.1 e.1.out.1 e.1.out.2 hadj
    rw [hsub, hu, hv] at hle
    linarith
  · exact hp.2.2.2 e

/-- Exact objective-value equivalence between the 1-DCNDP MIP and combinatorial 1-DCNDP. -/
theorem exists_oneDCNDPFeasible_obj_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (b t : ℝ) :
    (∃ p : (G.edgeSet → ℝ) × (V → ℝ), IsOneDCNDPFeasible G b p ∧ oneDCNDPObj G p ≤ t) ↔
      ∃ D : Finset V, IsDCNDPFeasible b D ∧ (dcndpObjective G 1 D : ℝ) ≤ t := by
  refine ⟨fun ⟨p, hp, hobj⟩ ↦ ⟨deletedVerticesOfVec p.2, isDCNDPFeasible_deletedVerticesOfVec hp,
    (dcndpObjective_one_le_oneDCNDPObj hp).trans hobj⟩,
    fun ⟨D, hD, hobj⟩ ↦ ⟨oneDCNDPSolOfFinset G D, isOneDCNDPFeasible_solOfFinset G hD,
      (oneDCNDPObj_solOfFinset G D).trans_le hobj⟩⟩

/-- Optimality of a feasible solution `p` for the 1-DCNDP MIP formulation. -/
def IsOneDCNDPOptimal {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (b : ℝ)
    (p : (G.edgeSet → ℝ) × (V → ℝ)) : Prop :=
  IsOneDCNDPFeasible G b p ∧
    ∀ p' : (G.edgeSet → ℝ) × (V → ℝ), IsOneDCNDPFeasible G b p' → oneDCNDPObj G p ≤ oneDCNDPObj G p'

theorem isOneDCNDPOptimal_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (b : ℝ) (p : (G.edgeSet → ℝ) × (V → ℝ)) :
    IsOneDCNDPOptimal G b p =
      (IsOneDCNDPFeasible G b p ∧
        ∀ p' : (G.edgeSet → ℝ) × (V → ℝ),
          IsOneDCNDPFeasible G b p' → oneDCNDPObj G p ≤ oneDCNDPObj G p') := rfl

theorem isDCNDPOptimal_one_of_isOneDCNDPOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {b : ℝ} {p : (G.edgeSet → ℝ) × (V → ℝ)}
    (hp : IsOneDCNDPOptimal G b p) :
    IsDCNDPOptimal G b 1 (deletedVerticesOfVec p.2) := by
  refine ⟨isDCNDPFeasible_deletedVerticesOfVec hp.1, fun D' hD' ↦ ?_⟩
  rw [← Nat.cast_le (α := ℝ)]
  calc
    (dcndpObjective G 1 (deletedVerticesOfVec p.2) : ℝ)
      ≤ oneDCNDPObj G p := dcndpObjective_one_le_oneDCNDPObj hp.1
    _ ≤ oneDCNDPObj G (oneDCNDPSolOfFinset G D') :=
      hp.2 _ (isOneDCNDPFeasible_solOfFinset G hD')
    _ = (dcndpObjective G 1 D' : ℝ) := oneDCNDPObj_solOfFinset G D'

theorem isOneDCNDPOptimal_solOfFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {b : ℝ} {D : Finset V} (hD : IsDCNDPOptimal G b 1 D) :
    IsOneDCNDPOptimal G b (oneDCNDPSolOfFinset G D) := by
  refine ⟨isOneDCNDPFeasible_solOfFinset G hD.1, fun p' hp' ↦ ?_⟩
  rw [oneDCNDPObj_solOfFinset]
  exact (Nat.cast_le.mpr (hD.2 _ (isDCNDPFeasible_deletedVerticesOfVec hp'))).trans
    (dcndpObjective_one_le_oneDCNDPObj hp')

end Papers.arxiv_2308_05204

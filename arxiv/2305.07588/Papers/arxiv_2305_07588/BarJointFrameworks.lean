module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v3),
   https://arxiv.org/abs/2305.07588v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07588.EuclideanLieGroup
public import Papers.arxiv_2305_07588.Groupoid
public import Papers.arxiv_2305_07588.LieRigidity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Bar-Joint Frameworks as Graph-of-Groups Realisations in $E(d)$

Formalizes Section 2.3 (bar-joint framework flexes and rigidity definitions) and Section 4.1.1
(equivalence of global, local, and infinitesimal rigidity) of Vermant and Stokes
(`arXiv:2305.07588v3`).

## Main declarations

* `barJointRealisation`, `isLieRealisation_barJointRealisation`,
  `barJointRealisation_subgroup_edge_eq_inf`, `subgroupAt_inr_barJointRealisation`: the Lie
  graph-of-groups realisation $\rho_p(\Gamma)$ in `HomogeneousEuclideanGroup d`.
* `barJoint_equivalent_imp_exists_motion`, `barJoint_existsUnique_of_motion`,
  `barJoint_equivalent_iff_motion` (Theorem `equivalent_iff_motion`, L884–929).
* `areCongruent_barJointRealisation_iff`, `isGloballyRigid_barJointRealisation_iff`
  (Corollary `gl_rig_E(d)`, L932–934).
* `IsContinuousFlex`, `IsFlexLocallyRigid`, `ContinuousMotion`, `continuousMotionSetoid`,
  `continuousMotionQuotientEquivFlex`, `isLocallyRigid_barJointRealisation_iff`
  (Section 2.3 L198–206, Theorem `smooth_eq` L955–962).
* `barJointInfMotionEquiv`, `map_lieTrivialInfMotionSpace_barJointInfMotionEquiv`,
  `isInfinitesimallyRigid_barJointRealisation_iff`,
  `isInfinitesimallyRigid_barJoint_iff_finrank_eq` (Section 2.3 L224–228, Theorem `inf_eq`
  L989–1035).

## Source correspondence

Corresponds to Section 2.3 (L188–229) and Section 4.1.1 (L853–1035) of `arXiv:2305.07588v3`
(`First_revision27August2024.tex`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology
open Matrix TauCeti.Lie

namespace Papers.arxiv_2305_07588

/-! ### Associated graph-of-groups realisation $\rho_p(\Gamma)$ in $E(d)$ (L855–863) -/

section BarJointRealisation

variable {V : Type*} {d : ℕ}

/-- The graph-of-groups realisation $\rho_p(\Gamma)$ in $E(d)$ associated to a bar-joint framework
$(\Gamma, p)$: each vertex $v$ receives $\mathrm{Stab}_{E(d)}(p(v))$ and each edge $e$ receives
the pointwise stabilizer $\bigcap_{u \in e} \mathrm{Stab}_{E(d)}(p(u))$ (L855–861). -/
def barJointRealisation (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    Realisation (simpleGraphToIncidenceHypergraph Γ) (HomogeneousEuclideanGroup d) where
  subgroup
    | Sum.inl v => MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v)
    | Sum.inr e =>
        ⨅ u : { u : V // u ∈ (e : Sym2 V) },
          MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1)

theorem barJointRealisation_def (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    barJointRealisation Γ p =
      ⟨fun
        | Sum.inl v => MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v)
        | Sum.inr e =>
            ⨅ u : { u : V // u ∈ (e : Sym2 V) },
              MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1)⟩ := by rfl

@[simp]
theorem barJointRealisation_subgroup_inl (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (v : V) :
    (barJointRealisation Γ p).subgroup (Sum.inl v) =
      MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v) := by rfl

@[simp]
theorem barJointRealisation_subgroup_inr (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (e : Γ.edgeSet) :
    (barJointRealisation Γ p).subgroup (Sum.inr e) =
      ⨅ u : { u : V // u ∈ (e : Sym2 V) },
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1) := by rfl

/-- For an edge $e = vw$, $\rho_p(e) = \mathrm{Stab}_{E(d)}(p(v)) \cap \mathrm{Stab}_{E(d)}(p(w))$
(L859). -/
theorem barJointRealisation_subgroup_edge_eq_inf (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) {e : Γ.edgeSet} {v w : V} (he : (e : Sym2 V) = s(v, w)) :
    (barJointRealisation Γ p).subgroup (Sum.inr e) =
      MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v) ⊓
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p w) := by
  ext g; simp only [barJointRealisation_subgroup_inr, Subgroup.mem_iInf, Subgroup.mem_inf]
  refine ⟨fun h ↦ ⟨h ⟨v, by rw [he]; simp⟩, h ⟨w, by rw [he]; simp⟩⟩, fun ⟨hv, hw⟩ ⟨u, hu⟩ ↦ ?_⟩
  rw [he, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption

/-- For every incidence $v * e$, $\rho_p(v * e) = \rho_p(e)$ (L862). -/
theorem subgroupAt_inr_barJointRealisation (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (i : Incidence (simpleGraphToIncidenceHypergraph Γ)) :
    (barJointRealisation Γ p).subgroupAt (Sum.inr i) =
      (barJointRealisation Γ p).subgroup (Sum.inr i.edge) := by
  rw [Realisation.subgroupAt_inr, inf_eq_right, barJointRealisation_subgroup_inr,
    barJointRealisation_subgroup_inl]
  exact iInf_le (fun u : { u : V // u ∈ (i.edge : Sym2 V) } ↦
    MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1))
    ⟨i.vertex, (simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem⟩

/-- Every bar-joint realisation $\rho_p(\Gamma)$ is a Lie graph-of-groups realisation (L862). -/
theorem isLieRealisation_barJointRealisation (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsLieRealisation (barJointRealisation Γ p) := by
  rw [isLieRealisation_iff]; rintro (v | e)
  · exact isClosed_stabilizer (p v)
  · exact isClosed_iInf_stabilizer (fun u : { u : V // u ∈ (e : Sym2 V) } ↦ p u.1)

/-- The isotropy subgroup of $\rho_p(\Gamma)$ equals $\prod_x \rho_p(x)$. -/
theorem isotropySubgroup_barJointRealisation (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    isotropySubgroup (barJointRealisation Γ p) =
      stabilizerPiSubgroup (barJointRealisation Γ p) := by
  refine isotropySubgroup_eq_of_vertex_selfNormalising (barJointRealisation Γ p)
    (fun v ↦ normalizer_stabilizer_eq_self (p v)) fun e ↦ ?_
  ext g
  simp only [barJointRealisation_subgroup_inr, barJointRealisation_subgroup_inl, Subgroup.mem_iInf]
  exact ⟨fun h ⟨u, hu⟩ ↦ h ⟨u, (simpleGraphToIncidenceHypergraph_inc Γ u e).mp hu⟩,
    fun h ⟨u, hu⟩ ↦ h ⟨u, (simpleGraphToIncidenceHypergraph_inc Γ u e).mpr hu⟩⟩

/-- Two motions of $\rho_p(\Gamma)$ yield the same conjugated realisation iff they are
equivalent. -/
theorem conjRealisation_eq_iff_motionEquiv_barJoint (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) {σ₁ σ₂ : ElemIdx (simpleGraphToIncidenceHypergraph Γ) →
      HomogeneousEuclideanGroup d}
    (h₁ : IsMotion (barJointRealisation Γ p) σ₁) (h₂ : IsMotion (barJointRealisation Γ p) σ₂) :
    conjRealisation (barJointRealisation Γ p) σ₁ =
      conjRealisation (barJointRealisation Γ p) σ₂ ↔
      MotionEquiv (barJointRealisation Γ p) σ₁ σ₂ :=
  conjRealisation_eq_iff_motionEquiv_of_isotropySubgroup_eq
    (isotropySubgroup_barJointRealisation Γ p) h₁ h₂

/-- `barJointRealisation Γ` is injective in the configuration $p$. -/
theorem barJointRealisation_injective (Γ : SimpleGraph V) :
    Function.Injective (barJointRealisation (d := d) Γ) := fun p₁ p₂ h ↦ funext fun v ↦
  (stabilizer_eq_stabilizer_iff (p₁ v) (p₂ v)).mp (congrArg (fun ρ ↦ ρ.subgroup (Sum.inl v)) h)

end BarJointRealisation

/-! ### Theorem `equivalent_iff_motion` and Corollary `gl_rig_E(d)` (L884–934) -/

section GlobalEquivalence

variable {V : Type*} {d : ℕ}

/-- Forward direction of Theorem `equivalent_iff_motion` (L884–921): if $(\Gamma, p_1)$ and
$(\Gamma, p_2)$ are equivalent bar-joint frameworks, then there exists a motion
$M \colon \rho_{p_1}(\Gamma) \to \rho_{p_2}(\Gamma)$. -/
theorem barJoint_equivalent_imp_exists_motion (Γ : SimpleGraph V)
    {p₁ p₂ : V → EuclideanSpace ℝ (Fin d)}
    (heq : EuclideanGeometry.AreFrameworkEquivalent Γ p₁ p₂) :
    ∃ M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → HomogeneousEuclideanGroup d,
      IsMotion (barJointRealisation Γ p₁) M ∧
        conjRealisation (barJointRealisation Γ p₁) M = barJointRealisation Γ p₂ := by
  classical
  have hedge : ∀ e : Γ.edgeSet, ∃ g : HomogeneousEuclideanGroup d,
      ∀ u : V, u ∈ (e : Sym2 V) → g • p₁ u = p₂ u := by
    intro ⟨e, he⟩; induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨g, hgv, hgw⟩ :=
        (norm_sub_eq_iff_exists_homogeneousEuclideanGroup (p₁ v) (p₁ w) (p₂ v) (p₂ w)).mp (heq he)
      exact ⟨g, fun u hu ↦ by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
  choose gE hgE using hedge
  let σV : V → HomogeneousEuclideanGroup d := fun v ↦
    if h : ∃ e : Γ.edgeSet, v ∈ (e : Sym2 V) then gE (Classical.choose h)
    else HomogeneousEuclideanGroup.ofOrthogonalTrans 1 (p₂ v - p₁ v)
  have hσV : ∀ v : V, σV v • p₁ v = p₂ v := fun v ↦ by
    dsimp only [σV]; split_ifs with h
    · exact hgE (Classical.choose h) v (Classical.choose_spec h)
    · ext i; simp
  let M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → HomogeneousEuclideanGroup d
    | Sum.inl (Sum.inl v) => σV v
    | Sum.inl (Sum.inr e) => gE e
    | Sum.inr i => gE i.edge
  refine ⟨M, isMotion_iff.mpr fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [barJointRealisation_subgroup_inl, MulAction.mem_stabilizer_iff, mul_smul]
    change (gE i.edge)⁻¹ • (σV i.vertex • p₁ i.vertex) = p₁ i.vertex
    rw [hσV i.vertex, ← hgE i.edge i.vertex
      ((simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem), inv_smul_smul]
  · change (gE i.edge)⁻¹ * gE i.edge ∈ _; rw [inv_mul_cancel]; exact Subgroup.one_mem _
  · ext x g; rcases x with v | e
    · simp only [conjRealisation_subgroup, barJointRealisation_subgroup_inl]
      change g ∈ conjSubgroup (σV v) _ ↔ _; rw [conjSubgroup_stabilizer, hσV v]
    · simp only [conjRealisation_subgroup, barJointRealisation_subgroup_inr]
      change g ∈ conjSubgroup (gE e) _ ↔ _
      rw [conjSubgroup_iInf]; simp only [conjSubgroup_stabilizer, Subgroup.mem_iInf]
      exact forall_congr' fun u ↦ by rw [hgE e u.1 u.2]

/-- Converse direction of Theorem `equivalent_iff_motion` (L923–929): every motion
$M \colon \rho_{p_1}(\Gamma) \to \rho'$ determines a unique framework $(\Gamma, p_2)$ equivalent
to $(\Gamma, p_1)$ with $\rho' = \rho_{p_2}(\Gamma)$. -/
theorem barJoint_existsUnique_of_motion (Γ : SimpleGraph V) (p₁ : V → EuclideanSpace ℝ (Fin d))
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → HomogeneousEuclideanGroup d}
    {ρ' : Realisation (simpleGraphToIncidenceHypergraph Γ) (HomogeneousEuclideanGroup d)}
    (hM : IsMotion (barJointRealisation Γ p₁) M)
    (hconj : conjRealisation (barJointRealisation Γ p₁) M = ρ') :
    ∃! p₂ : V → EuclideanSpace ℝ (Fin d),
      ρ' = barJointRealisation Γ p₂ ∧ EuclideanGeometry.AreFrameworkEquivalent Γ p₁ p₂ := by
  let p₂ : V → EuclideanSpace ℝ (Fin d) := fun v ↦ M (Sum.inl (Sum.inl v)) • p₁ v
  have hge_eq : ∀ (e : Γ.edgeSet) (u : V), u ∈ (e : Sym2 V) →
      M (Sum.inl (Sum.inr e)) • p₁ u = p₂ u := fun e u hu ↦ by
    let i : Incidence (simpleGraphToIncidenceHypergraph Γ) :=
      ⟨u, e, (simpleGraphToIncidenceHypergraph_inc Γ u e).mpr hu⟩
    have hi := isMotion_iff.mp hM i
    have he_stab : (M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inr e)) ∈
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p₁ u) :=
      (iInf_le (fun w : { w : V // w ∈ (e : Sym2 V) } ↦
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p₁ w.1)) ⟨u, hu⟩) hi.2
    have hprod := (MulAction.stabilizer (HomogeneousEuclideanGroup d) (p₁ u)).mul_mem
      ((MulAction.stabilizer (HomogeneousEuclideanGroup d) (p₁ u)).inv_mem hi.1) he_stab
    rw [MulAction.mem_stabilizer_iff,
      show ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inl u)))⁻¹ *
        ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inr e))) =
        (M (Sum.inl (Sum.inl u)))⁻¹ * M (Sum.inl (Sum.inr e)) by group, mul_smul] at hprod
    simpa [p₂, smul_inv_smul] using congrArg (M (Sum.inl (Sum.inl u)) • ·) hprod
  have hρ' : ρ' = barJointRealisation Γ p₂ := by
    rw [← hconj]; ext x g; rcases x with v | e
    · simp only [conjRealisation_subgroup, barJointRealisation_subgroup_inl,
        conjSubgroup_stabilizer, p₂]
    · simp only [conjRealisation_subgroup, barJointRealisation_subgroup_inr, conjSubgroup_iInf,
        conjSubgroup_stabilizer, Subgroup.mem_iInf]
      exact forall_congr' fun u ↦ by rw [hge_eq e u.1 u.2]
  have heq : EuclideanGeometry.AreFrameworkEquivalent Γ p₁ p₂ := fun v w hvw ↦ by
    let e : Γ.edgeSet := ⟨s(v, w), hvw⟩
    rw [← hge_eq e v (by simp [e]), ← hge_eq e w (by simp [e]),
      HomogeneousEuclideanGroup.norm_smul_sub_smul]
  exact ⟨p₂, ⟨hρ', heq⟩, fun p₂' ⟨hρ'', _⟩ ↦ barJointRealisation_injective Γ (hρ''.symm.trans hρ')⟩

/-- Theorem `equivalent_iff_motion` (L884–929): unified biconditional between framework
equivalence and motions of $\rho_p(\Gamma)$. -/
theorem barJoint_equivalent_iff_motion (Γ : SimpleGraph V) (p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.AreFrameworkEquivalent Γ p₁ p₂ ↔
      ∃ M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → HomogeneousEuclideanGroup d,
        IsMotion (barJointRealisation Γ p₁) M ∧
          conjRealisation (barJointRealisation Γ p₁) M = barJointRealisation Γ p₂ :=
  ⟨barJoint_equivalent_imp_exists_motion Γ, fun ⟨_, hM, hconj⟩ ↦ by
    obtain ⟨p₂', ⟨hp₂', heq⟩, _⟩ := barJoint_existsUnique_of_motion Γ p₁ hM hconj
    rwa [barJointRealisation_injective Γ hp₂']⟩

/-- Two bar-joint realisations $\rho_{p_1}(\Gamma)$ and $\rho_{p_2}(\Gamma)$ are congruent iff
the frameworks $p_1, p_2$ are congruent (L931). -/
theorem areCongruent_barJointRealisation_iff (Γ : SimpleGraph V)
    (p₁ p₂ : V → EuclideanSpace ℝ (Fin d)) :
    AreCongruent (barJointRealisation Γ p₁) (barJointRealisation Γ p₂) ↔
      EuclideanGeometry.AreFrameworkCongruent p₁ p₂ := by
  rw [areCongruent_iff, EuclideanGeometry.areFrameworkCongruent_iff_exists_affineIsometryEquiv]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(euclidEquivHomogeneous d).symm g, fun v ↦ ?_⟩,
    fun ⟨Φ, hΦ⟩ ↦ ⟨euclidEquivHomogeneous d Φ, fun x ↦ ?_⟩⟩
  · rw [euclidEquivHomogeneous_symm_apply]
    have hv := hg (Sum.inl v)
    rwa [barJointRealisation_subgroup_inl, barJointRealisation_subgroup_inl,
      conjSubgroup_stabilizer, stabilizer_eq_stabilizer_iff] at hv
  · rcases x with v | e
    · rw [barJointRealisation_subgroup_inl, barJointRealisation_subgroup_inl,
        conjSubgroup_stabilizer, euclidEquivHomogeneous_smul, hΦ v]
    · rw [barJointRealisation_subgroup_inr, barJointRealisation_subgroup_inr, conjSubgroup_iInf]
      congr 1; funext u; rw [conjSubgroup_stabilizer, euclidEquivHomogeneous_smul, hΦ u.1]

/-- Corollary `gl_rig_E(d)` (L932–934): a bar-joint framework $(\Gamma, p)$ is globally rigid iff
its associated graph-of-groups realisation $\rho_p(\Gamma)$ in $E(d)$ is globally rigid. -/
theorem isGloballyRigid_barJointRealisation_iff (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsGloballyRigid (barJointRealisation Γ p) ↔ EuclideanGeometry.IsGloballyRigid Γ p := by
  rw [isGloballyRigid_iff, EuclideanGeometry.isGloballyRigid_iff]
  refine ⟨fun h q hq ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨M, hM, hconj⟩ := barJoint_equivalent_imp_exists_motion Γ hq
    exact (areCongruent_barJointRealisation_iff Γ p q).mp (hconj ▸ h M hM)
  · obtain ⟨q, ⟨hq_eq, hq_equiv⟩, _⟩ := barJoint_existsUnique_of_motion Γ p hM rfl
    rw [hq_eq, areCongruent_barJointRealisation_iff]; exact h q hq_equiv

end GlobalEquivalence

/-! ### Continuous flexes and Theorem `smooth_eq` (L198–206, L955–962) -/

section LocalEquivalence

variable {V : Type*} {d : ℕ}

/-- A continuous flex of a bar-joint framework $(\Gamma, p)$ (Section 2.3, L198–200): a continuous
curve $\gamma \colon [0, 1] \to (\mathbb{R}^d)^V$ with $\gamma(0) = p$ such that $\gamma(t)$ is
equivalent to $p$ for every $t \in [0, 1]$. -/
def IsContinuousFlex (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ : unitInterval → (V → EuclideanSpace ℝ (Fin d))) : Prop :=
  Continuous γ ∧ γ 0 = p ∧ ∀ t : unitInterval, EuclideanGeometry.AreFrameworkEquivalent Γ p (γ t)

theorem isContinuousFlex_def (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ : unitInterval → (V → EuclideanSpace ℝ (Fin d))) :
    IsContinuousFlex Γ p γ =
      (Continuous γ ∧ γ 0 = p ∧
        ∀ t : unitInterval, EuclideanGeometry.AreFrameworkEquivalent Γ p (γ t)) := by rfl

@[simp]
theorem isContinuousFlex_iff {Γ : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    {γ : unitInterval → (V → EuclideanSpace ℝ (Fin d))} :
    IsContinuousFlex Γ p γ ↔
      Continuous γ ∧ γ 0 = p ∧
        ∀ t : unitInterval, EuclideanGeometry.AreFrameworkEquivalent Γ p (γ t) := by rfl

/-- Local rigidity in the continuous-flex sense of Section 2.3 (L203–206): every continuous flex
$\gamma$ of $(\Gamma, p)$ is congruent to $p$ at every $t \in [0, 1]$. -/
def IsFlexLocallyRigid (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ γ : unitInterval → (V → EuclideanSpace ℝ (Fin d)),
    IsContinuousFlex Γ p γ → ∀ t : unitInterval, EuclideanGeometry.AreFrameworkCongruent p (γ t)

theorem isFlexLocallyRigid_def (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    IsFlexLocallyRigid Γ p =
      (∀ γ : unitInterval → (V → EuclideanSpace ℝ (Fin d)),
        IsContinuousFlex Γ p γ →
          ∀ t : unitInterval, EuclideanGeometry.AreFrameworkCongruent p (γ t)) := by rfl

@[simp]
theorem isFlexLocallyRigid_iff {Γ : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} :
    IsFlexLocallyRigid Γ p ↔
      ∀ γ : unitInterval → (V → EuclideanSpace ℝ (Fin d)),
        IsContinuousFlex Γ p γ →
          ∀ t : unitInterval, EuclideanGeometry.AreFrameworkCongruent p (γ t) := by rfl

/-- The subtype of continuous motions of a realisation `ρ`. -/
abbrev ContinuousMotion {E G : Type*} [TopologicalSpace G] [Group G]
    {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Type _ :=
  { γ : unitInterval → (ElemIdx Γ → G) // IsContinuousMotion ρ γ }

/-- The setoid of pointwise equivalence `ContinuousMotionEquiv ρ` on `ContinuousMotion ρ`. -/
def continuousMotionSetoid {E G : Type*} [TopologicalSpace G] [Group G]
    {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Setoid (ContinuousMotion ρ) where
  r γ₁ γ₂ := ContinuousMotionEquiv ρ γ₁.1 γ₂.1
  iseqv := ⟨fun γ ↦ ContinuousMotionEquiv.refl ρ γ.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem continuousMotionSetoid_r {E G : Type*} [TopologicalSpace G] [Group G]
    {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (γ₁ γ₂ : ContinuousMotion ρ) :
    (continuousMotionSetoid ρ).r γ₁ γ₂ ↔ ContinuousMotionEquiv ρ γ₁.1 γ₂.1 := by rfl

private theorem barJoint_conj_eq_of_motion (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → HomogeneousEuclideanGroup d}
    (hM : IsMotion (barJointRealisation Γ p) M) :
    conjRealisation (barJointRealisation Γ p) M =
      barJointRealisation Γ (fun v ↦ M (Sum.inl (Sum.inl v)) • p v) ∧
      EuclideanGeometry.AreFrameworkEquivalent Γ p (fun v ↦ M (Sum.inl (Sum.inl v)) • p v) := by
  obtain ⟨p₂, ⟨hp₂, heq⟩, _⟩ := barJoint_existsUnique_of_motion Γ p hM rfl
  have hp₂_eq : p₂ = fun v ↦ M (Sum.inl (Sum.inl v)) • p v := funext fun v ↦ by
    have hv := congrArg (fun ρ ↦ ρ.subgroup (Sum.inl v)) hp₂
    simp only [conjRealisation_subgroup, barJointRealisation_subgroup_inl,
      conjSubgroup_stabilizer] at hv
    exact ((stabilizer_eq_stabilizer_iff _ _).mp hv).symm
  rw [← hp₂_eq]; exact ⟨hp₂, heq⟩

/-- The continuous flex $t \mapsto (v \mapsto \gamma(t)_v \cdot p(v))$ induced by a continuous
motion $\gamma$ of $\rho_p(\Gamma)$. -/
def continuousMotionToFlex (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ : ContinuousMotion (barJointRealisation Γ p)) :
    { f : unitInterval → (V → EuclideanSpace ℝ (Fin d)) // IsContinuousFlex Γ p f } where
  val t v := γ.1 t (Sum.inl (Sum.inl v)) • p v
  property := by
    have ⟨hcont, h0, hmot⟩ := isContinuousMotion_iff.mp γ.2
    refine ⟨continuous_pi fun v ↦
        ((continuous_apply (Sum.inl (Sum.inl v))).comp hcont).smul continuous_const,
      funext fun v ↦ ?_, fun t ↦ (barJoint_conj_eq_of_motion Γ p (hmot t)).2⟩
    have hv0 := congrFun h0 (Sum.inl (Sum.inl v))
    rw [trivialMotion_apply] at hv0; exact show γ.1 0 (Sum.inl (Sum.inl v)) • p v = p v by
      rw [hv0, one_smul]

@[simp]
theorem continuousMotionToFlex_apply (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ : ContinuousMotion (barJointRealisation Γ p)) (t : unitInterval) (v : V) :
    (continuousMotionToFlex Γ p γ).1 t v = γ.1 t (Sum.inl (Sum.inl v)) • p v := by rfl

/-- Two continuous motions of $\rho_p(\Gamma)$ induce the same flex iff they are equivalent. -/
theorem continuousMotionToFlex_eq_iff (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ₁ γ₂ : ContinuousMotion (barJointRealisation Γ p)) :
    continuousMotionToFlex Γ p γ₁ = continuousMotionToFlex Γ p γ₂ ↔
      ContinuousMotionEquiv (barJointRealisation Γ p) γ₁.1 γ₂.1 := by
  rw [continuousMotionEquiv_iff]
  refine ⟨fun h t ↦ ?_, fun h ↦ Subtype.ext (funext fun t ↦ funext fun v ↦ ?_)⟩
  · have h₁ := (isContinuousMotion_iff.mp γ₁.2).2.2 t
    have h₂ := (isContinuousMotion_iff.mp γ₂.2).2.2 t
    rw [← conjRealisation_eq_iff_motionEquiv_barJoint Γ p h₁ h₂,
      (barJoint_conj_eq_of_motion Γ p h₁).1, (barJoint_conj_eq_of_motion Γ p h₂).1]
    exact congrArg (barJointRealisation Γ) (congrFun (congrArg Subtype.val h) t)
  · have htv := motionEquiv_iff.mp (h t) (Sum.inl (Sum.inl v))
    rw [Realisation.subgroupAt_inl, barJointRealisation_subgroup_inl,
      MulAction.mem_stabilizer_iff, mul_smul] at htv
    simpa [smul_inv_smul] using congrArg (γ₂.1 t (Sum.inl (Sum.inl v)) • ·) htv

/-- Lifting a continuous flex $f$ of $(\Gamma, p)$ to a continuous motion of $\rho_p(\Gamma)$
via Lemma `continuous-dist-group` (`continuous_dist_eq_iff_exists_continuous_path`). -/
theorem exists_continuousMotion_of_isContinuousFlex (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d))
    {f : unitInterval → (V → EuclideanSpace ℝ (Fin d))} (hf : IsContinuousFlex Γ p f) :
    ∃ γ : ContinuousMotion (barJointRealisation Γ p),
      continuousMotionToFlex Γ p γ = ⟨f, hf⟩ := by
  classical
  have hedge : ∀ e : Γ.edgeSet, ∃ g : unitInterval → HomogeneousEuclideanGroup d,
      Continuous g ∧ g 0 = 1 ∧ ∀ t : unitInterval, ∀ u : V, u ∈ (e : Sym2 V) →
        g t • p u = f t u := by
    intro ⟨e, he⟩; induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨g, hg_cont, hg0, hg_act⟩ :=
        (continuous_dist_eq_iff_exists_continuous_path ((continuous_apply v).comp hf.1)
          ((continuous_apply w).comp hf.1)).mp fun t ↦ by
            change ‖f t v - f t w‖ = ‖f 0 v - f 0 w‖; rw [hf.2.1]; exact (hf.2.2 t he).symm
      refine ⟨g, hg_cont, hg0, fun t u hu ↦ ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · simpa [hf.2.1] using (hg_act t).1
      · simpa [hf.2.1] using (hg_act t).2
  choose gE hgE_cont hgE0 hgE_act using hedge
  let σV : V → unitInterval → HomogeneousEuclideanGroup d := fun v ↦
    if h : ∃ e : Γ.edgeSet, v ∈ (e : Sym2 V) then gE (Classical.choose h)
    else fun t ↦ HomogeneousEuclideanGroup.ofOrthogonalTrans 1 (f t v - p v)
  have hσV_cont : ∀ v : V, Continuous (σV v) := fun v ↦ by
    dsimp only [σV]; split_ifs with h
    · exact hgE_cont (Classical.choose h)
    · exact (HomogeneousEuclideanGroup.continuous_ofOrthogonalTrans d).comp
        (continuous_const.prodMk (((continuous_apply v).comp hf.1).sub continuous_const))
  have hσV0 : ∀ v : V, σV v 0 = 1 := fun v ↦ by
    dsimp only [σV]; split_ifs with h
    · exact hgE0 (Classical.choose h)
    · simp [hf.2.1]
  have hσV_act : ∀ (v : V) (t : unitInterval), σV v t • p v = f t v := fun v t ↦ by
    dsimp only [σV]; split_ifs with h
    · exact hgE_act (Classical.choose h) t v (Classical.choose_spec h)
    · ext i; simp
  let γfun : unitInterval → ElemIdx (simpleGraphToIncidenceHypergraph Γ) →
      HomogeneousEuclideanGroup d := fun t x ↦ match x with
    | Sum.inl (Sum.inl v) => σV v t
    | Sum.inl (Sum.inr e) => gE e t
    | Sum.inr i => gE i.edge t
  have hγ_is : IsContinuousMotion (barJointRealisation Γ p) γfun :=
    isContinuousMotion_iff.mpr ⟨continuous_pi fun x ↦ by
        rcases x with (v | e) | i <;> [exact hσV_cont v; exact hgE_cont e; exact hgE_cont i.edge],
      funext fun x ↦ by
        rw [trivialMotion_apply]
        rcases x with (v | e) | i <;> [exact hσV0 v; exact hgE0 e; exact hgE0 i.edge],
      fun t ↦ isMotion_iff.mpr fun i ↦ ⟨by
        rw [barJointRealisation_subgroup_inl, MulAction.mem_stabilizer_iff, mul_smul]
        change (gE i.edge t)⁻¹ • (σV i.vertex t • p i.vertex) = p i.vertex
        rw [hσV_act i.vertex t, ← hgE_act i.edge t i.vertex
          ((simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem), inv_smul_smul],
        by change (gE i.edge t)⁻¹ * gE i.edge t ∈ _; rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩⟩
  exact ⟨⟨γfun, hγ_is⟩, Subtype.ext (funext fun t ↦ funext fun v ↦ hσV_act v t)⟩

/-- Theorem `smooth_eq`, part 1 (L955–960): explicit bijection between equivalence classes of
continuous motions of $\rho_p(\Gamma)$ and continuous flexes of $(\Gamma, p)$. -/
noncomputable def continuousMotionQuotientEquivFlex (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    Quotient (continuousMotionSetoid (barJointRealisation Γ p)) ≃
      { f : unitInterval → (V → EuclideanSpace ℝ (Fin d)) // IsContinuousFlex Γ p f } :=
  Equiv.ofBijective
    (Quotient.lift (continuousMotionToFlex Γ p) fun _ _ h ↦
      (continuousMotionToFlex_eq_iff Γ p _ _).mpr h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂
        (fun γ₁ γ₂ hEq ↦ Quotient.sound ((continuousMotionToFlex_eq_iff Γ p γ₁ γ₂).mp hEq)) h,
     fun f ↦ let ⟨γ, hγ⟩ := exists_continuousMotion_of_isContinuousFlex Γ p f.2
       ⟨Quotient.mk _ γ, hγ⟩⟩

@[simp]
theorem continuousMotionQuotientEquivFlex_mk (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (γ : ContinuousMotion (barJointRealisation Γ p)) :
    continuousMotionQuotientEquivFlex Γ p (Quotient.mk _ γ) =
      continuousMotionToFlex Γ p γ := by rfl

/-- Theorem `smooth_eq`, part 2 (L956–962): a bar-joint framework $(\Gamma, p)$ is locally rigid
(every continuous flex is a congruence at every $t \in [0, 1]$) iff $\rho_p(\Gamma)$ is locally
rigid. -/
theorem isLocallyRigid_barJointRealisation_iff (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsLocallyRigid (barJointRealisation Γ p) ↔ IsFlexLocallyRigid Γ p := by
  rw [isLocallyRigid_iff, isFlexLocallyRigid_iff]
  refine ⟨fun h f hf t ↦ ?_, fun h γ hγ t ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_continuousMotion_of_isContinuousFlex Γ p hf
    obtain ⟨g, hg⟩ := h γ.1 γ.2 t
    rw [← areCongruent_barJointRealisation_iff Γ p (f t), areCongruent_def]
    refine ⟨g, hg.conjRealisation_eq.symm.trans ?_⟩
    rw [(barJoint_conj_eq_of_motion Γ p ((isContinuousMotion_iff.mp γ.2).2.2 t)).1]
    exact congrArg (barJointRealisation Γ) (congrFun (congrArg Subtype.val hγ) t)
  · let γm : ContinuousMotion (barJointRealisation Γ p) := ⟨γ, hγ⟩
    have hcg := (areCongruent_barJointRealisation_iff Γ p
      ((continuousMotionToFlex Γ p γm).1 t)).mpr
      (h (continuousMotionToFlex Γ p γm).1 (continuousMotionToFlex Γ p γm).2 t)
    rw [areCongruent_def] at hcg; obtain ⟨g, hg⟩ := hcg
    refine ⟨g, (conjRealisation_eq_iff_motionEquiv_barJoint Γ p
      ((isContinuousMotion_iff.mp hγ).2.2 t)
      (isMotion_trivialMotion (barJointRealisation Γ p) g)).mp ?_⟩
    rw [hg]; exact (barJoint_conj_eq_of_motion Γ p ((isContinuousMotion_iff.mp hγ).2.2 t)).1

end LocalEquivalence

/-! ### Theorem `inf_eq` (L989–1035) and Section 2.3 Infinitesimal Rigidity Dimension (L224–228) -/

section InfinitesimalEquivalence

variable {V : Type*} {d : ℕ}

private theorem single_edge_eval_surjective {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ⟪x - y, u - v⟫_ℝ = 0) :
    ∃ w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)),
      w.1 x = u ∧ w.1 y = v := by
  let z := x - y; let b := u - v
  have hz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun t ↦ (⟪z, t⟫_ℝ / ‖z‖ ^ 2) • b - (⟪b, t⟫_ℝ / ‖z‖ ^ 2) • z
      map_add' := fun t₁ t₂ ↦ by simp only [inner_add_right, add_div, add_smul]; abel
      map_smul' := fun c t ↦ by
        simp only [real_inner_smul_right, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub] }
  have hAskew : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun t₁ t₂ ↦ by
    change ⟪(⟪z, t₁⟫_ℝ / ‖z‖ ^ 2) • b - (⟪b, t₁⟫_ℝ / ‖z‖ ^ 2) • z, t₂⟫_ℝ +
      ⟪t₁, (⟪z, t₂⟫_ℝ / ‖z‖ ^ 2) • b - (⟪b, t₂⟫_ℝ / ‖z‖ ^ 2) • z⟫_ℝ = 0
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm t₁ b, real_inner_comm t₁ z]; ring
  have hAz : A z = b := by
    have hbz : ⟪b, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
    change (⟪z, z⟫_ℝ / ‖z‖ ^ 2) • b - (⟪b, z⟫_ℝ / ‖z‖ ^ 2) • z = b
    rw [real_inner_self_eq_norm_sq, div_self hz, one_smul, hbz, zero_div, zero_smul, sub_zero]
  refine ⟨(EuclideanGeometry.infinitesimalRigidMotionLinearEquiv
      (EuclideanSpace ℝ (Fin d))).symm (⟨A, hAskew⟩, u - A x), ?_, ?_⟩
  · simp [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply]
  · simp only [EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply]
    have hsub : A y + (u - A x) = u - A z := by rw [show z = x - y from rfl, map_sub]; abel
    rw [hsub, hAz]; simp [b]

private theorem single_point_eval_surjective (x u : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)),
      w.1 x = u :=
  ⟨(EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin d))).symm (0, u),
    by simp⟩

/-- For every incidence $v * e$, the Lie subalgebra of $\rho_p(v * e)$ coincides with that of
$\rho_p(e)$. -/
theorem lieSubalgebraAt_inr_barJoint (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (i : Incidence (simpleGraphToIncidenceHypergraph Γ)) :
    lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) (Sum.inr i) =
      lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
        (Sum.inl (Sum.inr i.edge)) := by
  rw [lieSubalgebraAt_apply, lieSubalgebraAt_apply, Realisation.subgroupAt_inl,
    subgroupAt_inr_barJointRealisation]

private theorem barJoint_lieSubalgebra_edge_le_vertex (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) {e : Γ.edgeSet} {z : V} (hz : z ∈ (e : Sym2 V)) :
    lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) (Sum.inl (Sum.inr e)) ≤
      lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
        (Sum.inl (Sum.inl z)) := by
  let i : Incidence (simpleGraphToIncidenceHypergraph Γ) :=
    ⟨z, e, (simpleGraphToIncidenceHypergraph_inc Γ z e).mpr hz⟩
  rw [← lieSubalgebraAt_inr_barJoint Γ p i]
  exact lieSubalgebraAt_inr_le_vertex 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) i

/-- The evaluation map $\varphi \colon A \to \ker(R_{\Gamma, p})$ sending a pre-infinitesimal
motion $w$ of $\rho_p(\Gamma)$ to the vertex velocity assignment $v \mapsto w_v \cdot p(v)$
(Theorem `inf_eq`, L1020–1029). -/
noncomputable def barJointPreInfMap (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) →ₗ[ℝ]
      EuclideanGeometry.infinitesimalFlexSubmodule Γ p where
  toFun w :=
    ⟨fun v ↦ (homogeneousEuclideanInfinitesimalEquiv d (w.1 (Sum.inl (Sum.inl v)))).1 (p v), by
      rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      intro v u hvu
      let e : Γ.edgeSet := ⟨s(v, u), hvu⟩
      have hve : ∀ (z : V) (hz : z ∈ (e : Sym2 V)),
          (homogeneousEuclideanInfinitesimalEquiv d (w.1 (Sum.inl (Sum.inl z)))).1 (p z) =
            (homogeneousEuclideanInfinitesimalEquiv d (w.1 (Sum.inl (Sum.inr e)))).1 (p z) := by
        intro z hz
        let i : Incidence (simpleGraphToIncidenceHypergraph Γ) :=
          ⟨z, e, (simpleGraphToIncidenceHypergraph_inc Γ z e).mpr hz⟩
        have ⟨hv, he⟩ := (mem_liePreMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mp w.2 i
        have hsub : w.1 (Sum.inl (Sum.inl z)) - w.1 (Sum.inl (Sum.inr e)) ∈
            lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
              (Sum.inl (Sum.inl z)) := by
          have h := (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
            (Sum.inl (Sum.inl z))).sub_mem hv (barJoint_lieSubalgebra_edge_le_vertex Γ p hz he)
          rwa [show (-w.1 (Sum.inr i) + w.1 (Sum.inl (Sum.inl z))) -
              (-w.1 (Sum.inr i) + w.1 (Sum.inl (Sum.inr e))) =
              w.1 (Sum.inl (Sum.inl z)) - w.1 (Sum.inl (Sum.inr e)) by abel] at h
        rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, barJointRealisation_subgroup_inl,
          LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff, map_sub] at hsub
        exact sub_eq_zero.mp hsub
      rw [hve v (by simp [e]), hve u (by simp [e]), real_inner_comm]
      exact (homogeneousEuclideanInfinitesimalEquiv d (w.1 (Sum.inl (Sum.inr e)))).2 (p v) (p u)⟩
  map_add' _ _ := Subtype.ext (funext fun v ↦ by simp [map_add])
  map_smul' _ _ := Subtype.ext (funext fun v ↦ by simp [map_smul])

@[simp]
theorem barJointPreInfMap_apply (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (w : liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)) (v : V) :
    (barJointPreInfMap Γ p w).1 v =
      (homogeneousEuclideanInfinitesimalEquiv d (w.1 (Sum.inl (Sum.inl v)))).1 (p v) := by rfl

/-- Surjectivity of `barJointPreInfMap Γ p` when adjacent vertices have distinct positions
(L1029). -/
theorem surjective_barJointPreInfMap (Γ : SimpleGraph V) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    Function.Surjective (barJointPreInfMap Γ p) := by
  classical
  intro a
  have hedge : ∀ e : Γ.edgeSet,
      ∃ X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d),
        ∀ u : V, u ∈ (e : Sym2 V) →
          (homogeneousEuclideanInfinitesimalEquiv d X).1 (p u) = a.1 u := by
    intro ⟨e, he⟩; induction e using Sym2.ind with
    | _ v w =>
      obtain ⟨w₀, hwv, hww⟩ := single_edge_eval_surjective (hp he)
        ((EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp a.2) v w he)
      refine ⟨(homogeneousEuclideanInfinitesimalEquiv d).symm w₀, fun u hu ↦ ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  choose wE hwE using hedge
  have hvert : ∀ v : V,
      ∃ X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d),
        (homogeneousEuclideanInfinitesimalEquiv d X).1 (p v) = a.1 v := fun v ↦
    let ⟨w₀, hw₀⟩ := single_point_eval_surjective (p v) (a.1 v)
    ⟨(homogeneousEuclideanInfinitesimalEquiv d).symm w₀, by
      rw [LinearEquiv.apply_symm_apply]; exact hw₀⟩
  choose tV htV using hvert
  let wV : V → LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d) :=
    fun v ↦ if h : ∃ e : Γ.edgeSet, v ∈ (e : Sym2 V) then wE (Classical.choose h) else tV v
  have hwV : ∀ v : V, (homogeneousEuclideanInfinitesimalEquiv d (wV v)).1 (p v) = a.1 v :=
    fun v ↦ by
      dsimp only [wV]; split_ifs with h
      · exact hwE (Classical.choose h) v (Classical.choose_spec h)
      · exact htV v
  let w : ElemIdx (simpleGraphToIncidenceHypergraph Γ) →
      LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)
    | Sum.inl (Sum.inl v) => wV v
    | Sum.inl (Sum.inr e) => wE e
    | Sum.inr i => wE i.edge
  have hw_mem : w ∈ liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) := by
    rw [mem_liePreMotionSpace_iff]; intro i; constructor
    · rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, barJointRealisation_subgroup_inl,
        LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff]
      change (homogeneousEuclideanInfinitesimalEquiv d (-wE i.edge + wV i.vertex)).1
        (p i.vertex) = 0
      rw [map_add, map_neg]
      change -(homogeneousEuclideanInfinitesimalEquiv d (wE i.edge)).1 (p i.vertex) +
        (homogeneousEuclideanInfinitesimalEquiv d (wV i.vertex)).1 (p i.vertex) = 0
      rw [hwE i.edge i.vertex
        ((simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem),
        hwV i.vertex, neg_add_cancel]
    · change -wE i.edge + wE i.edge ∈ _; rw [neg_add_cancel]; exact Submodule.zero_mem _
  exact ⟨⟨w, hw_mem⟩, Subtype.ext (funext hwV)⟩

/-- Kernel of `barJointPreInfMap Γ p`: a pre-infinitesimal motion maps to $0$ iff it lies in
$\ker(\pi) = \prod_x \mathfrak{h}_x$ (L1031). -/
theorem mem_ker_barJointPreInfMap_iff (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (w : liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)) :
    w ∈ LinearMap.ker (barJointPreInfMap Γ p) ↔
      lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) w.1 = 0 := by
  have hker_q : lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) w.1 = 0 ↔
      ∀ x, w.1 x ∈ lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) x := by
    rw [lieInfMotionQuotMap_def, ← LinearMap.mem_ker, mem_ker_infQuotMap_iff]
  rw [LinearMap.mem_ker, hker_q]; constructor
  · intro hw
    have hv : ∀ v : V, w.1 (Sum.inl (Sum.inl v)) ∈
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
          (Sum.inl (Sum.inl v)) := fun v ↦ by
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, barJointRealisation_subgroup_inl,
        LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff]
      exact congrFun (congrArg Subtype.val hw) v
    have he : ∀ e : Γ.edgeSet, w.1 (Sum.inl (Sum.inr e)) ∈
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
          (Sum.inl (Sum.inr e)) := fun e ↦ by
      have hinf := lieSubalgebraOfSubgroup_iInf
        (H := fun u : { u : V // u ∈ (e : Sym2 V) } ↦
          MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1))
        (fun u ↦ isClosed_stabilizer (p u.1))
      rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, barJointRealisation_subgroup_inr,
        LieSubalgebra.mem_toSubmodule, hinf]
      have hmem_u : ∀ u : { u : V // u ∈ (e : Sym2 V) }, w.1 (Sum.inl (Sum.inr e)) ∈
          lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
            (MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u.1)) := fun ⟨u, hu⟩ ↦ by
        let i : Incidence (simpleGraphToIncidenceHypergraph Γ) :=
          ⟨u, e, (simpleGraphToIncidenceHypergraph_inc Γ u e).mpr hu⟩
        have ⟨hvi, hei⟩ := (mem_liePreMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mp w.2 i
        have hsub : w.1 (Sum.inl (Sum.inr e)) - w.1 (Sum.inl (Sum.inl u)) ∈
            lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
              (Sum.inl (Sum.inl u)) := by
          have h := (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
            (Sum.inl (Sum.inl u))).sub_mem (barJoint_lieSubalgebra_edge_le_vertex Γ p hu hei) hvi
          rwa [show (-w.1 (Sum.inr i) + w.1 (Sum.inl (Sum.inr e))) -
              (-w.1 (Sum.inr i) + w.1 (Sum.inl (Sum.inl u))) =
              w.1 (Sum.inl (Sum.inr e)) - w.1 (Sum.inl (Sum.inl u)) by abel] at h
        have hadd := (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
          (Sum.inl (Sum.inl u))).add_mem hsub (hv u)
        rwa [sub_add_cancel, lieSubalgebraAt_apply, Realisation.subgroupAt_inl,
          barJointRealisation_subgroup_inl, LieSubalgebra.mem_toSubmodule] at hadd
      exact (le_iInf fun u ↦ LieSubalgebra.lieSpan_le.mpr (by simpa using hmem_u u))
        (LieSubalgebra.subset_lieSpan (Set.mem_singleton _))
    rintro ((v | e) | i)
    · exact hv v
    · exact he e
    · have ⟨_, hei⟩ := (mem_liePreMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mp w.2 i
      rw [lieSubalgebraAt_inr_barJoint Γ p i]
      have hsub := (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
        (Sum.inl (Sum.inr i.edge))).sub_mem (he i.edge) hei
      rwa [show w.1 (Sum.inl (Sum.inr i.edge)) -
          (-w.1 (Sum.inr i) + w.1 (Sum.inl (Sum.inr i.edge))) = w.1 (Sum.inr i) by abel] at hsub
  · intro hw; apply Subtype.ext; funext v
    have hvv := hw (Sum.inl (Sum.inl v))
    rwa [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, barJointRealisation_subgroup_inl,
      LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff] at hvv

private noncomputable def barJointQuotMap (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) →ₗ[ℝ]
      lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) :=
  (lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)).restrict
    (fun v hv ↦ (mem_lieInfMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mpr ⟨v, hv, rfl⟩)

private theorem surjective_barJointQuotMap (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    Function.Surjective (barJointQuotMap Γ p) := fun y ↦ by
  rcases (mem_lieInfMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mp y.2 with ⟨v, hv, hvy⟩
  exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩

/-- Theorem `inf_eq`, part 1 (L989–1031): when $p(v) \ne p(w)$ for every edge $vw$ of $\Gamma$,
there is a canonical $\mathbb{R}$-linear isomorphism $\pi(A) \simeq_{\mathbb{R}}
\ker(R_{\Gamma, p})$ between infinitesimal motions of $\rho_p(\Gamma)$ and bar-joint
infinitesimal flexes. -/
noncomputable def barJointInfMotionEquiv (Γ : SimpleGraph V) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalFlexSubmodule Γ p :=
  ((barJointQuotMap Γ p).quotKerEquivOfSurjective (surjective_barJointQuotMap Γ p)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by
      ext w; rw [mem_ker_barJointPreInfMap_iff, LinearMap.mem_ker, Subtype.ext_iff]; rfl)).trans
      ((barJointPreInfMap Γ p).quotKerEquivOfSurjective (surjective_barJointPreInfMap Γ hp)))

@[simp]
theorem barJointInfMotionEquiv_mk (Γ : SimpleGraph V) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w)
    (w : liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)) :
    barJointInfMotionEquiv Γ hp
      ⟨lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) w.1,
        (mem_lieInfMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mpr ⟨w.1, w.2, rfl⟩⟩ =
      barJointPreInfMap Γ p w := by
  have hsymm : ((barJointQuotMap Γ p).quotKerEquivOfSurjective
        (surjective_barJointQuotMap Γ p)).symm (barJointQuotMap Γ p w) =
      Submodule.Quotient.mk w :=
    ((barJointQuotMap Γ p).quotKerEquivOfSurjective (surjective_barJointQuotMap Γ p)).injective
      (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change ((barJointPreInfMap Γ p).quotKerEquivOfSurjective (surjective_barJointPreInfMap Γ hp))
    (Submodule.quotEquivOfEq _ _ _ (((barJointQuotMap Γ p).quotKerEquivOfSurjective
      (surjective_barJointQuotMap Γ p)).symm (barJointQuotMap Γ p w))) = _
  rw [hsymm]; rfl

/-- `barJointInfMotionEquiv Γ hp` maps trivial infinitesimal motions of $\rho_p(\Gamma)$ onto
`EuclideanGeometry.trivialFlexSubmodule p`. -/
theorem map_lieTrivialInfMotionSpace_barJointInfMotionEquiv (Γ : SimpleGraph V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    ((lieTrivialInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)).comap
      (lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)).subtype).map
      (barJointInfMotionEquiv Γ hp).toLinearMap =
      (EuclideanGeometry.trivialFlexSubmodule p).comap
        (EuclideanGeometry.infinitesimalFlexSubmodule Γ p).subtype := by
  ext a
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe,
    mem_lieTrivialInfMotionSpace_iff, EuclideanGeometry.mem_trivialFlexSubmodule_iff]
  constructor
  · rintro ⟨q, ⟨X, hX⟩, rfl⟩
    let w := lieDiagInfMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) X
    have hq_eq : q = ⟨lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) w.1,
        (mem_lieInfMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mpr ⟨w.1, w.2, rfl⟩⟩ :=
      Subtype.ext (by rw [← hX]; simp [w, coe_lieDiagInfMap])
    rw [hq_eq, barJointInfMotionEquiv_mk]
    refine ⟨(homogeneousEuclideanInfinitesimalEquiv d X).1,
      (homogeneousEuclideanInfinitesimalEquiv d X).2, funext fun v ↦ ?_⟩
    rw [barJointPreInfMap_apply]; simp [w, coe_lieDiagInfMap, diagInfMap_apply]
  · rintro ⟨f, hf, hfa⟩
    let X := (homogeneousEuclideanInfinitesimalEquiv d).symm ⟨f, hf⟩
    let w := lieDiagInfMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) X
    refine ⟨⟨lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) w.1,
        (mem_lieInfMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mpr ⟨w.1, w.2, rfl⟩⟩,
      ⟨X, by simp [w, coe_lieDiagInfMap]⟩, ?_⟩
    rw [barJointInfMotionEquiv_mk]; apply Subtype.ext; funext v
    rw [barJointPreInfMap_apply, coe_lieDiagInfMap, diagInfMap_apply, LinearEquiv.apply_symm_apply]
    exact congrFun hfa v

/-- Theorem `inf_eq`, part 2 (L994): when $p(v) \ne p(w)$ for every edge $vw$ of $\Gamma$,
$\rho_p(\Gamma)$ is infinitesimally rigid iff the bar-joint framework $(\Gamma, p)$ is
infinitesimally rigid. -/
theorem isInfinitesimallyRigid_barJointRealisation_iff (Γ : SimpleGraph V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    IsInfinitesimallyRigid 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) ↔
      EuclideanGeometry.IsInfinitesimallyRigid Γ p := by
  have hTA : lieTrivialInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) ≤
      lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) := by
    rw [lieTrivialInfMotionSpace_def, lieInfMotionSpace_def]
    exact trivialInfMotionSubmodule_le_infMotionSubmodule _ _
  have hTpI : EuclideanGeometry.trivialFlexSubmodule p ≤
      EuclideanGeometry.infinitesimalFlexSubmodule Γ p :=
    EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap Γ p
  have hL : IsInfinitesimallyRigid 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) ↔
      (lieTrivialInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)).comap
        (lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)).subtype = ⊤ := by
    rw [isInfinitesimallyRigid_iff]
    exact ⟨fun h ↦ eq_top_iff.mpr fun q _ ↦ h ▸ q.2, fun h ↦
      le_antisymm (fun q hq ↦ eq_top_iff.mp h (Submodule.mem_top : ⟨q, hq⟩ ∈ ⊤)) hTA⟩
  have hR : EuclideanGeometry.IsInfinitesimallyRigid Γ p ↔
      (EuclideanGeometry.trivialFlexSubmodule p).comap
        (EuclideanGeometry.infinitesimalFlexSubmodule Γ p).subtype = ⊤ := by
    rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
    exact ⟨fun h ↦ eq_top_iff.mpr fun a _ ↦ h ▸ a.2, fun h ↦
      le_antisymm (fun a ha ↦ eq_top_iff.mp h (Submodule.mem_top : ⟨a, ha⟩ ∈ ⊤)) hTpI⟩
  rw [hL, hR, ← map_lieTrivialInfMotionSpace_barJointInfMotionEquiv Γ hp]
  exact ⟨fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range], fun h ↦
    Submodule.map_injective_of_injective (barJointInfMotionEquiv Γ hp).injective
      (by rw [h, Submodule.map_top, LinearEquiv.range])⟩

/-- Dimension characterization matching Section 2.3 (L224–228): for a finite nonempty bar-joint
framework $(\Gamma, p)$ in $\mathbb{R}^d$, $(\Gamma, p)$ is infinitesimally rigid iff
$\dim(\ker(R_{\Gamma, p})) = \binom{d + 1}{2} - \binom{d - k}{2}$, where
$k = \dim(\mathrm{aff}(p(V)))$. -/
theorem isInfinitesimallyRigid_barJoint_iff_finrank_eq [Finite V] [Nonempty V]
    (Γ : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.IsInfinitesimallyRigid Γ p ↔
      Module.finrank ℝ (EuclideanGeometry.infinitesimalFlexSubmodule Γ p) =
        (d + 1).choose 2 -
          (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff,
    ← EuclideanGeometry.infinitesimalFlexSubmodule_def]
  exact ⟨fun h ↦ by rw [h, finrank_trivialFlexSubmodule p], fun hdim ↦
    (Submodule.eq_of_le_of_finrank_eq
      (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap Γ p)
      ((finrank_trivialFlexSubmodule p).trans hdim.symm)).symm⟩

end InfinitesimalEquivalence

end Papers.arxiv_2305_07588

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

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2305_07588.Defs
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

/-!
# Local and Infinitesimal Rigidity, Maxwell Bounds, and Sparsity for Lie Realisations

Formalizes local rigidity, infinitesimal motions, infinitesimal rigidity, subspace sum and
intersection dimension bounds, Maxwell-type dimension lower bounds, and the minimal-rigidity
sparsity theorem for Lie graph-of-groups realisations of incidence hypergraphs.

## Main declarations

* `mfderiv_inv_mul_one_apply`: $d\phi_{\mathrm{id}}(v, w) = -v + w$ for $\phi(g, h) = g^{-1} h$.
* `IsLieRealisation`, `IsContinuousMotion`, `ContinuousMotionEquiv`, `IsLocallyRigid`.
* `infPreMotionSubmodule`, `infQuotMap`, `infMotionSubmodule`, `diagInfMap`,
  `trivialInfMotionSubmodule`, `IsInfRigidSubmodule`, and linear-equivalence transport.
* `finrank_iSup_le`, `finrank_le_finrank_iInf_add`, `finrank_iInf_ge`
  (Lemma `intersection-subspaces`).
* `maxwellbound_subspaces`, `maxwellboundLie`, `maxwellinc_subspaces`, `maxwellincLieRk2`,
  `sparsity_subspaces`, `sparsity`.
* `lieSubalgebraAt`, `liePreMotionSpace`, `lieInfMotionQuotMap`, `lieInfMotionSpace`,
  `lieDiagInfMap`, `lieTrivialInfMotionSpace`, `IsInfinitesimallyRigid`.

## Source correspondence

Corresponds to Section 3.3 (`def Local_Inf`, L432–489) and Section 3.4 (`sec:Maxwellrk2`,
L558–734) of `arXiv:2305.07588v3` (`First_revision27August2024.tex`).
-/

public section

namespace Papers.arxiv_2305_07588

open scoped ContDiff LieGroup Manifold

/-! ### Differential of $\phi(g, h) = g^{-1} h$ at $(1, 1)$ -/

section Differential

/-- At $(1, 1)$ in a $C^1$ Lie group $G$, the differential of $\phi(g, h) = g^{-1} h$ is
$(v, w) \mapsto -v + w$ on `GroupLieAlgebra I G`. -/
theorem mfderiv_inv_mul_one_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    (v w : GroupLieAlgebra I G) :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1⁻¹ * p.2) ((1, 1) : G × G) (v, w) = -v + w := by
  have hinv_fst := (((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt).comp
    ((1, 1) : G × G) (hasMFDerivAt_fst (I := I) (I' := I) ((1, 1) : G × G))
  have hpair := hinv_fst.prodMk (hasMFDerivAt_snd (I := I) (I' := I) ((1, 1) : G × G))
  have hmul : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((1 : G)⁻¹, (1 : G))
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((1 : G)⁻¹, (1 : G))) :=
    ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hcomp := (hmul.comp ((1, 1) : G × G) hpair).mfderiv
  have hfun : (fun p : G × G ↦ p.1 * p.2) ∘
      (fun y : G × G ↦ (((fun x : G ↦ x⁻¹) ∘ Prod.fst) y, y.2)) =
      (fun p : G × G ↦ p.1⁻¹ * p.2) := rfl
  rw [hfun] at hcomp
  have happly : mfderiv (I.prod I) I (fun p : G × G ↦ p.1⁻¹ * p.2) ((1, 1) : G × G) (v, w) =
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((1 : G)⁻¹, (1 : G))
        (mfderiv I I (fun g : G ↦ g⁻¹) (1 : G) v, w) := congrArg (fun L ↦ L (v, w)) hcomp
  have hadd : ∀ p : G × G, p = ((1, 1) : G × G) → ∀ u₁ u₂ : GroupLieAlgebra I G,
      mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) p (u₁, u₂) = u₁ + u₂ := by
    rintro p rfl u₁ u₂; exact mfderiv_mul_apply_one u₁ u₂
  rw [happly, hadd ((1 : G)⁻¹, (1 : G)) (by simp) (mfderiv I I (fun g : G ↦ g⁻¹) (1 : G) v) w,
    GroupLieAlgebra.mfderiv_inv_one_apply]

/-- The differential $d\phi_{\mathrm{id}} : \mathfrak{g} \times \mathfrak{g} \to \mathfrak{g}$
of $\phi(g, h) = g^{-1} h$ is surjective. -/
theorem surjective_mfderiv_inv_mul_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G] :
    Function.Surjective
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1⁻¹ * p.2) ((1, 1) : G × G)) := by
  intro w; let w' : GroupLieAlgebra I G := w
  refine ⟨((0 : GroupLieAlgebra I G), w'), ?_⟩
  simpa only [neg_zero, zero_add] using
    mfderiv_inv_mul_one_apply (I := I) (G := G) (0 : GroupLieAlgebra I G) w'

/-- The canonical linear equivalence between `LeftInvariantDerivation I G` and
`GroupLieAlgebra I G` on a finite-dimensional smooth real Lie group. -/
noncomputable def lieAlgebraEquivGroupLieAlgebra
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    LeftInvariantDerivation I G ≃ₗ[ℝ] GroupLieAlgebra I G :=
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint

/-- Under `lieAlgebraEquivGroupLieAlgebra`, $d\phi_{\mathrm{id}}$ corresponds to
$(v, w) \mapsto -v + w$ on `LeftInvariantDerivation I G`. -/
theorem mfderiv_inv_mul_one_lieAlgebraEquiv_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (v w : LeftInvariantDerivation I G) :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1⁻¹ * p.2) ((1, 1) : G × G)
        (lieAlgebraEquivGroupLieAlgebra I G v, lieAlgebraEquivGroupLieAlgebra I G w) =
      lieAlgebraEquivGroupLieAlgebra I G (-v + w) := by
  rw [mfderiv_inv_mul_one_apply, map_add, map_neg]

end Differential

/-! ### Lie graph-of-groups realisations, continuous motions, and local rigidity -/

section ContinuousMotionEquivSection

variable {V E G : Type*} [Group G]

/-- Two continuous motions $\gamma_1, \gamma_2$ are equivalent if $\gamma_1(t) \sim \gamma_2(t)$
for every $t \in [0, 1]$. -/
def ContinuousMotionEquiv {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (γ₁ γ₂ : unitInterval → (ElemIdx Γ → G)) : Prop :=
  ∀ t : unitInterval, MotionEquiv ρ (γ₁ t) (γ₂ t)

theorem continuousMotionEquiv_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (γ₁ γ₂ : unitInterval → (ElemIdx Γ → G)) :
    ContinuousMotionEquiv ρ γ₁ γ₂ = (∀ t : unitInterval, MotionEquiv ρ (γ₁ t) (γ₂ t)) := by rfl

@[simp]
theorem continuousMotionEquiv_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {γ₁ γ₂ : unitInterval → (ElemIdx Γ → G)} :
    ContinuousMotionEquiv ρ γ₁ γ₂ ↔ ∀ t : unitInterval, MotionEquiv ρ (γ₁ t) (γ₂ t) := by rfl

theorem ContinuousMotionEquiv.refl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (γ : unitInterval → (ElemIdx Γ → G)) : ContinuousMotionEquiv ρ γ γ :=
  fun t ↦ MotionEquiv.refl ρ (γ t)

theorem ContinuousMotionEquiv.symm {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {γ₁ γ₂ : unitInterval → (ElemIdx Γ → G)} (h : ContinuousMotionEquiv ρ γ₁ γ₂) :
    ContinuousMotionEquiv ρ γ₂ γ₁ := fun t ↦ (h t).symm

theorem ContinuousMotionEquiv.trans {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {γ₁ γ₂ γ₃ : unitInterval → (ElemIdx Γ → G)} (h₁₂ : ContinuousMotionEquiv ρ γ₁ γ₂)
    (h₂₃ : ContinuousMotionEquiv ρ γ₂ γ₃) : ContinuousMotionEquiv ρ γ₁ γ₃ :=
  fun t ↦ (h₁₂ t).trans (h₂₃ t)

theorem equivalence_continuousMotionEquiv {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Equivalence (ContinuousMotionEquiv ρ) :=
  ⟨ContinuousMotionEquiv.refl ρ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end ContinuousMotionEquivSection

section LieRealisationAndLocalRigidity

variable {V E G : Type*} [TopologicalSpace G] [Group G]

/-- A graph-of-groups realisation `ρ` in a topological/Lie group `G` is a Lie graph-of-groups
realisation if every vertex and hyperedge subgroup $\rho(x)$ is closed in `G`. -/
def IsLieRealisation {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Prop :=
  ∀ x : V ⊕ E, IsClosed (ρ.subgroup x : Set G)

theorem isLieRealisation_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    IsLieRealisation ρ = (∀ x : V ⊕ E, IsClosed (ρ.subgroup x : Set G)) := by rfl

@[simp]
theorem isLieRealisation_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} :
    IsLieRealisation ρ ↔ ∀ x : V ⊕ E, IsClosed (ρ.subgroup x : Set G) := by rfl

/-- Every subgroup $\rho(x)$ ($x \in V \sqcup E \sqcup I$) of a Lie realisation is closed. -/
theorem IsLieRealisation.isClosed_subgroupAt {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    (hρ : IsLieRealisation ρ) (x : ElemIdx Γ) : IsClosed (ρ.subgroupAt x : Set G) := by
  cases x with
  | inl y => rw [Realisation.subgroupAt_inl]; exact hρ y
  | inr i =>
    rw [Realisation.subgroupAt_inr, Subgroup.coe_inf]
    exact (hρ (Sum.inl i.vertex)).inter (hρ (Sum.inr i.edge))

/-- A realisation is a Lie realisation iff every subgroup $\rho(x)$ ($x \in V \sqcup E \sqcup I$)
is closed. -/
theorem isLieRealisation_iff_forall_subgroupAt {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} :
    IsLieRealisation ρ ↔ ∀ x : ElemIdx Γ, IsClosed (ρ.subgroupAt x : Set G) :=
  ⟨fun hρ ↦ hρ.isClosed_subgroupAt, fun h x ↦ by
    simpa [Realisation.subgroupAt_inl] using h (Sum.inl x)⟩

/-- By Cartan's closed-subgroup theorem, every subgroup $\rho(x)$ of a Lie realisation in a
finite-dimensional smooth real Lie group is an embedded Lie subgroup. -/
theorem IsLieRealisation.isEmbeddedLieSubgroup_subgroupAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [ChartedSpace H G] [LieGroup I ∞ G] {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    (hρ : IsLieRealisation ρ) (x : ElemIdx Γ) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := I) (ρ.subgroupAt x) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed (hρ.isClosed_subgroupAt x)

/-- A continuous motion of `ρ` is a continuous path $\gamma : [0, 1] \to G^{V \sqcup E \sqcup I}$
with $\gamma(0) = (1, \dots, 1)$ such that $\gamma(t)$ is a motion for every $t \in [0, 1]$. -/
def IsContinuousMotion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (γ : unitInterval → (ElemIdx Γ → G)) : Prop :=
  Continuous γ ∧ γ 0 = trivialMotion 1 ∧ ∀ t : unitInterval, IsMotion ρ (γ t)

theorem isContinuousMotion_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (γ : unitInterval → (ElemIdx Γ → G)) :
    IsContinuousMotion ρ γ =
      (Continuous γ ∧ γ 0 = trivialMotion 1 ∧ ∀ t : unitInterval, IsMotion ρ (γ t)) := by rfl

@[simp]
theorem isContinuousMotion_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {γ : unitInterval → (ElemIdx Γ → G)} :
    IsContinuousMotion ρ γ ↔
      Continuous γ ∧ γ 0 = trivialMotion 1 ∧ ∀ t : unitInterval, IsMotion ρ (γ t) := by rfl

/-- The constant identity curve is a continuous motion. -/
theorem isContinuousMotion_const_one {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    IsContinuousMotion ρ (fun _ ↦ trivialMotion 1) :=
  ⟨continuous_const, rfl, fun _ ↦ isMotion_trivialMotion ρ 1⟩

/-- Every coordinate $\gamma(t)_x$ of a continuous motion lies in the identity component of `G`. -/
theorem IsContinuousMotion.apply_mem_connectedComponent_one {Γ : IncidenceHypergraph V E}
    {ρ : Realisation Γ G} {γ : unitInterval → (ElemIdx Γ → G)}
    (hγ : IsContinuousMotion ρ γ) (t : unitInterval) (x : ElemIdx Γ) :
    γ t x ∈ connectedComponent (1 : G) :=
  (isPreconnected_range ((continuous_apply x).comp hγ.1)).subset_connectedComponent
    ⟨0, by simpa [trivialMotion_apply] using congrFun hγ.2.1 x⟩ ⟨t, rfl⟩

/-- A realisation `ρ` is locally rigid if for every continuous motion $\gamma$ and every
$t \in [0, 1]$, $\gamma(t)$ is equivalent to a trivial (congruence) motion. -/
def IsLocallyRigid {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Prop :=
  ∀ γ : unitInterval → (ElemIdx Γ → G), IsContinuousMotion ρ γ →
    ∀ t : unitInterval, ∃ g : G, MotionEquiv ρ (γ t) (trivialMotion g)

theorem isLocallyRigid_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    IsLocallyRigid ρ =
      (∀ γ : unitInterval → (ElemIdx Γ → G), IsContinuousMotion ρ γ →
        ∀ t : unitInterval, ∃ g : G, MotionEquiv ρ (γ t) (trivialMotion g)) := by rfl

@[simp]
theorem isLocallyRigid_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} :
    IsLocallyRigid ρ ↔
      ∀ γ : unitInterval → (ElemIdx Γ → G), IsContinuousMotion ρ γ →
        ∀ t : unitInterval, ∃ g : G, MotionEquiv ρ (γ t) (trivialMotion g) := by rfl

end LieRealisationAndLocalRigidity

/-! ### Lemma `intersection-subspaces`: Dimension bounds for sums and intersections -/

section SubspaceIntersection

variable {K W ι : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The dimension of a finite sum of subspaces is at most the sum of their dimensions. -/
theorem finrank_biSup_le (s : Finset ι) (U : ι → Submodule K W) :
    Module.finrank K (⨆ i ∈ s, U i : Submodule K W) ≤ ∑ i ∈ s, Module.finrank K (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, U i : Submodule K W) = U a ⊔ ⨆ i ∈ s, U i := by
      simp [iSup_or, iSup_sup_eq]
    rw [hsup]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ s, U i)
    omega

/-- Part 1 of Lemma `intersection-subspaces`: $\dim(\sum_i U_i) \le \sum_i \dim(U_i)$. -/
theorem finrank_iSup_le [Fintype ι] (U : ι → Submodule K W) :
    Module.finrank K (⨆ i, U i : Submodule K W) ≤ ∑ i, Module.finrank K (U i) := by
  have heq : (⨆ i ∈ (Finset.univ : Finset ι), U i : Submodule K W) = ⨆ i, U i := by simp
  rw [← heq]; exact finrank_biSup_le Finset.univ U

/-- Natural-number form of the intersection dimension bound for a `Finset` of subspaces. -/
theorem finrank_le_finrank_biInf_add (s : Finset ι) (U : ι → Submodule K W) :
    Module.finrank K W ≤
      Module.finrank K (⨅ i ∈ s, U i : Submodule K W) +
        ∑ i ∈ s, (Module.finrank K W - Module.finrank K (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), U i : Submodule K W) = ⊤ := by simp
    rw [htop, finrank_top, Finset.sum_empty, add_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hinf : (⨅ i ∈ insert a s, U i : Submodule K W) = U a ⊓ ⨅ i ∈ s, U i := by
      simp [iInf_or, iInf_inf_eq]
    rw [hinf]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨅ i ∈ s, U i)
    have hle_sup : Module.finrank K (U a ⊔ ⨅ i ∈ s, U i : Submodule K W) ≤ Module.finrank K W :=
      Submodule.finrank_le _
    have hle_a : Module.finrank K (U a) ≤ Module.finrank K W := Submodule.finrank_le _
    omega

/-- Integer form of the intersection dimension bound for a `Finset` of subspaces. -/
theorem finrank_biInf_ge_int (s : Finset ι) (U : ι → Submodule K W) :
    (Module.finrank K W : ℤ) -
      ∑ i ∈ s, ((Module.finrank K W : ℤ) - Module.finrank K (U i)) ≤
      Module.finrank K (⨅ i ∈ s, U i : Submodule K W) := by
  have hcast : ((∑ i ∈ s, (Module.finrank K W - Module.finrank K (U i)) : ℕ) : ℤ) =
      ∑ i ∈ s, ((Module.finrank K W : ℤ) - Module.finrank K (U i)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (Submodule.finrank_le (U i))
  have hint : (Module.finrank K W : ℤ) ≤
      (Module.finrank K (⨅ i ∈ s, U i : Submodule K W) : ℤ) +
        ∑ i ∈ s, ((Module.finrank K W : ℤ) - Module.finrank K (U i)) := by
    rw [← hcast, ← Nat.cast_add]; exact_mod_cast finrank_le_finrank_biInf_add s U
  linarith

/-- Natural-number form of Part 2 of Lemma `intersection-subspaces`. -/
theorem finrank_le_finrank_iInf_add [Fintype ι] (U : ι → Submodule K W) :
    Module.finrank K W ≤
      Module.finrank K (⨅ i, U i : Submodule K W) +
        ∑ i, (Module.finrank K W - Module.finrank K (U i)) := by
  have heq : (⨅ i ∈ (Finset.univ : Finset ι), U i : Submodule K W) = ⨅ i, U i := by simp
  rw [← heq]; exact finrank_le_finrank_biInf_add Finset.univ U

/-- Part 2 of Lemma `intersection-subspaces`:
$\dim(W) - \sum_i (\dim(W) - \dim(U_i)) \le \dim(\bigcap_i U_i)$. -/
theorem finrank_iInf_ge [Fintype ι] (U : ι → Submodule K W) :
    (Module.finrank K W : ℤ) -
      ∑ i, ((Module.finrank K W : ℤ) - Module.finrank K (U i)) ≤
      Module.finrank K (⨅ i, U i : Submodule K W) := by
  have heq : (⨅ i ∈ (Finset.univ : Finset ι), U i : Submodule K W) = ⨅ i, U i := by simp
  rw [← heq]; exact finrank_biInf_ge_int Finset.univ U

end SubspaceIntersection

/-! ### Abstract subspace-level infinitesimal-motion framework -/

section DiagInfMapDef

/-- The diagonal embedding $i : \mathfrak{g} \to \mathfrak{g}^{V \sqcup E \sqcup I}$,
$v \mapsto (v, v, \dots, v)$. -/
def diagInfMap (K : Type*) [Ring K] {V E : Type*} (Γ : IncidenceHypergraph V E)
    (𝔤 : Type*) [AddCommGroup 𝔤] [Module K 𝔤] : 𝔤 →ₗ[K] (ElemIdx Γ → 𝔤) :=
  LinearMap.pi fun _ ↦ LinearMap.id

theorem diagInfMap_def (K : Type*) [Ring K] {V E : Type*} (Γ : IncidenceHypergraph V E)
    (𝔤 : Type*) [AddCommGroup 𝔤] [Module K 𝔤] :
    diagInfMap K Γ 𝔤 = LinearMap.pi fun _ ↦ LinearMap.id := by rfl

@[simp]
theorem diagInfMap_apply {K : Type*} [Ring K] {V E : Type*} (Γ : IncidenceHypergraph V E)
    {𝔤 : Type*} [AddCommGroup 𝔤] [Module K 𝔤] (v : 𝔤) (x : ElemIdx Γ) :
    diagInfMap K Γ 𝔤 v x = v := by rfl

end DiagInfMapDef

section SubspaceDefs

variable {K 𝔤 J V E : Type*} [Ring K] [AddCommGroup 𝔤] [Module K 𝔤]

/-- The product quotient map
$\pi : \mathfrak{g}^J \to \prod_{x \in J} \mathfrak{g} / \mathfrak{h}_x$. -/
def piQuotMap (𝔥 : J → Submodule K 𝔤) : (J → 𝔤) →ₗ[K] (∀ x : J, 𝔤 ⧸ 𝔥 x) :=
  LinearMap.pi fun x ↦ (𝔥 x).mkQ.comp (LinearMap.proj x)

theorem piQuotMap_def (𝔥 : J → Submodule K 𝔤) :
    piQuotMap 𝔥 = LinearMap.pi fun x ↦ (𝔥 x).mkQ.comp (LinearMap.proj x) := by rfl

@[simp]
theorem piQuotMap_apply (𝔥 : J → Submodule K 𝔤) (v : J → 𝔤) (x : J) :
    piQuotMap 𝔥 v x = Submodule.Quotient.mk (v x) := by rfl

theorem mem_ker_piQuotMap_iff {𝔥 : J → Submodule K 𝔤} {v : J → 𝔤} :
    v ∈ LinearMap.ker (piQuotMap 𝔥) ↔ ∀ x : J, v x ∈ 𝔥 x := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun x ↦ by rw [piQuotMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]

/-- The pairwise difference linear map $(v_z)_{z \in J} \mapsto -v_x + v_y$. -/
def pairDiffMap (x y : J) : (J → 𝔤) →ₗ[K] 𝔤 where
  toFun v := -v x + v y
  map_add' v w := by simp only [Pi.add_apply, neg_add]; abel
  map_smul' c v := by simp only [Pi.smul_apply, smul_add, smul_neg, RingHom.id_apply]

theorem pairDiffMap_def (x y : J) :
    pairDiffMap (K := K) (𝔤 := 𝔤) x y =
      { toFun := fun v ↦ -v x + v y
        map_add' := fun v w ↦ by simp only [Pi.add_apply, neg_add]; abel
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_add, smul_neg, RingHom.id_apply] } := by rfl

@[simp]
theorem pairDiffMap_apply (x y : J) (v : J → 𝔤) :
    pairDiffMap (K := K) (𝔤 := 𝔤) x y v = -v x + v y := by rfl

/-- The constraint subspace
$N = \bigcap_{(x, y) \in C} \{ v \in \mathfrak{g}^J \mid -v_x + v_y \in \mathfrak{h}_y \}$. -/
def constraintSpace (𝔥 : J → Submodule K 𝔤) (C : Finset (J × J)) : Submodule K (J → 𝔤) :=
  ⨅ p ∈ C, (𝔥 p.2).comap (pairDiffMap (K := K) (𝔤 := 𝔤) p.1 p.2)

theorem constraintSpace_def (𝔥 : J → Submodule K 𝔤) (C : Finset (J × J)) :
    constraintSpace 𝔥 C =
      ⨅ p ∈ C, (𝔥 p.2).comap (pairDiffMap (K := K) (𝔤 := 𝔤) p.1 p.2) := by rfl

@[simp]
theorem mem_constraintSpace_iff {𝔥 : J → Submodule K 𝔤} {C : Finset (J × J)} {v : J → 𝔤} :
    v ∈ constraintSpace 𝔥 C ↔ ∀ p ∈ C, -v p.1 + v p.2 ∈ 𝔥 p.2 := by
  rw [constraintSpace_def]
  simp only [Submodule.mem_iInf, Submodule.mem_comap, pairDiffMap_apply]

/-- When $\mathfrak{h}_x \le \mathfrak{h}_y$ for every $(x, y) \in C$, $\ker(\pi) \le N$. -/
theorem ker_piQuotMap_le_constraintSpace {𝔥 : J → Submodule K 𝔤} {C : Finset (J × J)}
    (hC : ∀ p ∈ C, 𝔥 p.1 ≤ 𝔥 p.2) :
    LinearMap.ker (piQuotMap 𝔥) ≤ constraintSpace 𝔥 C := fun _ hv ↦
  mem_constraintSpace_iff.mpr fun p hp ↦
    (𝔥 p.2).add_mem ((𝔥 p.2).neg_mem (hC p hp (mem_ker_piQuotMap_iff.mp hv p.1)))
      (mem_ker_piQuotMap_iff.mp hv p.2)

/-- The space $A \le \mathfrak{g}^{V \sqcup E \sqcup I}$ of pre-infinitesimal motions for `𝔥`. -/
def infPreMotionSubmodule (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) : Submodule K (ElemIdx Γ → 𝔤) :=
  ⨅ i : Incidence Γ,
    (𝔥 (Sum.inl (Sum.inl i.vertex))).comap
        (pairDiffMap (K := K) (𝔤 := 𝔤) (Sum.inr i) (Sum.inl (Sum.inl i.vertex))) ⊓
    (𝔥 (Sum.inl (Sum.inr i.edge))).comap
        (pairDiffMap (K := K) (𝔤 := 𝔤) (Sum.inr i) (Sum.inl (Sum.inr i.edge)))

theorem infPreMotionSubmodule_def (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    infPreMotionSubmodule Γ 𝔥 =
      ⨅ i : Incidence Γ,
        (𝔥 (Sum.inl (Sum.inl i.vertex))).comap
            (pairDiffMap (K := K) (𝔤 := 𝔤) (Sum.inr i) (Sum.inl (Sum.inl i.vertex))) ⊓
        (𝔥 (Sum.inl (Sum.inr i.edge))).comap
            (pairDiffMap (K := K) (𝔤 := 𝔤) (Sum.inr i) (Sum.inl (Sum.inr i.edge))) := by rfl

@[simp]
theorem mem_infPreMotionSubmodule_iff {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {v : ElemIdx Γ → 𝔤} :
    v ∈ infPreMotionSubmodule Γ 𝔥 ↔
      ∀ i : Incidence Γ,
        -v (Sum.inr i) + v (Sum.inl (Sum.inl i.vertex)) ∈ 𝔥 (Sum.inl (Sum.inl i.vertex)) ∧
        -v (Sum.inr i) + v (Sum.inl (Sum.inr i.edge)) ∈ 𝔥 (Sum.inl (Sum.inr i.edge)) := by
  rw [infPreMotionSubmodule_def]
  simp only [Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_comap, pairDiffMap_apply]

/-- The quotient map $\pi : \mathfrak{g}^{V \sqcup E \sqcup I} \to
\prod_x \mathfrak{g}/\mathfrak{h}_x$. -/
def infQuotMap (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    (ElemIdx Γ → 𝔤) →ₗ[K] (∀ x : ElemIdx Γ, 𝔤 ⧸ 𝔥 x) := piQuotMap 𝔥

theorem infQuotMap_def (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    infQuotMap Γ 𝔥 = piQuotMap 𝔥 := by rfl

@[simp]
theorem infQuotMap_apply (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤)
    (v : ElemIdx Γ → 𝔤) (x : ElemIdx Γ) :
    infQuotMap Γ 𝔥 v x = Submodule.Quotient.mk (v x) := by rfl

theorem mem_ker_infQuotMap_iff {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    {v : ElemIdx Γ → 𝔤} :
    v ∈ LinearMap.ker (infQuotMap Γ 𝔥) ↔ ∀ x : ElemIdx Γ, v x ∈ 𝔥 x := by
  rw [infQuotMap_def, mem_ker_piQuotMap_iff]

/-- If $\mathfrak{h}_i \le \mathfrak{h}_v$ and $\mathfrak{h}_i \le \mathfrak{h}_e$ for every
incidence $i = v * e$, then $\ker(\pi) \le A$. -/
theorem ker_infQuotMap_le_infPreMotionSubmodule {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hV : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inl i.vertex)))
    (hE : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inr i.edge))) :
    LinearMap.ker (infQuotMap Γ 𝔥) ≤ infPreMotionSubmodule Γ 𝔥 := fun _ hv ↦
  mem_infPreMotionSubmodule_iff.mpr fun i ↦
    ⟨(𝔥 _).add_mem ((𝔥 _).neg_mem (hV i (mem_ker_infQuotMap_iff.mp hv _)))
        (mem_ker_infQuotMap_iff.mp hv _),
      (𝔥 _).add_mem ((𝔥 _).neg_mem (hE i (mem_ker_infQuotMap_iff.mp hv _)))
        (mem_ker_infQuotMap_iff.mp hv _)⟩

/-- The vector space $\pi(A)$ of infinitesimal motions for a subspace family `𝔥` on `Γ`. -/
def infMotionSubmodule (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    Submodule K (∀ x : ElemIdx Γ, 𝔤 ⧸ 𝔥 x) :=
  (infPreMotionSubmodule Γ 𝔥).map (infQuotMap Γ 𝔥)

theorem infMotionSubmodule_def (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    infMotionSubmodule Γ 𝔥 = (infPreMotionSubmodule Γ 𝔥).map (infQuotMap Γ 𝔥) := by rfl

@[simp]
theorem mem_infMotionSubmodule_iff {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    {q : ∀ x : ElemIdx Γ, 𝔤 ⧸ 𝔥 x} :
    q ∈ infMotionSubmodule Γ 𝔥 ↔
      ∃ v ∈ infPreMotionSubmodule Γ 𝔥, infQuotMap Γ 𝔥 v = q := by
  rw [infMotionSubmodule_def, Submodule.mem_map]

/-- Every diagonal tuple $(v, \dots, v)$ lies in `infPreMotionSubmodule Γ 𝔥`. -/
theorem diagInfMap_mem_infPreMotionSubmodule (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) (v : 𝔤) :
    diagInfMap K Γ 𝔤 v ∈ infPreMotionSubmodule Γ 𝔥 :=
  mem_infPreMotionSubmodule_iff.mpr fun _ ↦ by simp

/-- The space $\pi(i(\mathfrak{g}))$ of trivial infinitesimal motions. -/
def trivialInfMotionSubmodule (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    Submodule K (∀ x : ElemIdx Γ, 𝔤 ⧸ 𝔥 x) :=
  LinearMap.range ((infQuotMap Γ 𝔥).comp (diagInfMap K Γ 𝔤))

theorem trivialInfMotionSubmodule_def (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    trivialInfMotionSubmodule Γ 𝔥 =
      LinearMap.range ((infQuotMap Γ 𝔥).comp (diagInfMap K Γ 𝔤)) := by rfl

@[simp]
theorem mem_trivialInfMotionSubmodule_iff {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {q : ∀ x : ElemIdx Γ, 𝔤 ⧸ 𝔥 x} :
    q ∈ trivialInfMotionSubmodule Γ 𝔥 ↔
      ∃ v : 𝔤, infQuotMap Γ 𝔥 (diagInfMap K Γ 𝔤 v) = q := by
  rw [trivialInfMotionSubmodule_def, LinearMap.mem_range]; rfl

/-- Trivial infinitesimal motions form a subspace of all infinitesimal motions. -/
theorem trivialInfMotionSubmodule_le_infMotionSubmodule (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    trivialInfMotionSubmodule Γ 𝔥 ≤ infMotionSubmodule Γ 𝔥 := fun _ hq ↦
  let ⟨v, hv⟩ := mem_trivialInfMotionSubmodule_iff.mp hq
  mem_infMotionSubmodule_iff.mpr
    ⟨diagInfMap K Γ 𝔤 v, diagInfMap_mem_infPreMotionSubmodule Γ 𝔥 v, hv⟩

/-- Remark `trivialmotions` (preimage form):
$i^{-1}(\ker(\pi)) = \bigcap_{x \in V \sqcup E \sqcup I} \mathfrak{h}_x$. -/
theorem comap_ker_infQuotMap_diagInfMap (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    (LinearMap.ker (infQuotMap Γ 𝔥)).comap (diagInfMap K Γ 𝔤) = ⨅ x : ElemIdx Γ, 𝔥 x := by
  ext v
  simp only [Submodule.mem_comap, mem_ker_infQuotMap_iff, diagInfMap_apply, Submodule.mem_iInf]

/-- Remark `trivialmotions` (intersection form):
$\ker(\pi) \cap i(\mathfrak{g}) = i(\bigcap_{x \in V \sqcup E \sqcup I} \mathfrak{h}_x)$. -/
theorem ker_infQuotMap_inf_range_diagInfMap (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    LinearMap.ker (infQuotMap Γ 𝔥) ⊓ LinearMap.range (diagInfMap K Γ 𝔤) =
      (⨅ x : ElemIdx Γ, 𝔥 x).map (diagInfMap K Γ 𝔤) := by
  ext w
  simp only [Submodule.mem_inf, mem_ker_infQuotMap_iff, LinearMap.mem_range, Submodule.mem_map,
    Submodule.mem_iInf]
  constructor
  · rintro ⟨hw, v, rfl⟩; exact ⟨v, fun x ↦ hw x, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨fun x ↦ hv x, v, rfl⟩

/-- A subspace family `𝔥` on `Γ` is infinitesimally rigid if $\pi(A) = \pi(i(\mathfrak{g}))$. -/
def IsInfRigidSubmodule (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) : Prop :=
  infMotionSubmodule Γ 𝔥 = trivialInfMotionSubmodule Γ 𝔥

theorem isInfRigidSubmodule_def (Γ : IncidenceHypergraph V E) (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    IsInfRigidSubmodule Γ 𝔥 = (infMotionSubmodule Γ 𝔥 = trivialInfMotionSubmodule Γ 𝔥) := by rfl

@[simp]
theorem isInfRigidSubmodule_iff {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤} :
    IsInfRigidSubmodule Γ 𝔥 ↔ infMotionSubmodule Γ 𝔥 = trivialInfMotionSubmodule Γ 𝔥 := by rfl

/-- Infinitesimal rigidity is equivalent to $\pi(A) \le \pi(i(\mathfrak{g}))$. -/
theorem isInfRigidSubmodule_iff_le {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤} :
    IsInfRigidSubmodule Γ 𝔥 ↔ infMotionSubmodule Γ 𝔥 ≤ trivialInfMotionSubmodule Γ 𝔥 :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (trivialInfMotionSubmodule_le_infMotionSubmodule Γ 𝔥)⟩

/-- Explicit coordinate characterization of infinitesimal rigidity. -/
theorem isInfRigidSubmodule_iff_forall {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} :
    IsInfRigidSubmodule Γ 𝔥 ↔
      ∀ v ∈ infPreMotionSubmodule Γ 𝔥, ∃ w : 𝔤, ∀ x : ElemIdx Γ, v x - w ∈ 𝔥 x := by
  rw [isInfRigidSubmodule_iff_le]
  refine ⟨fun h v hv ↦ ?_, fun h q hq ↦ ?_⟩
  · rcases mem_trivialInfMotionSubmodule_iff.mp
      (h (mem_infMotionSubmodule_iff.mpr ⟨v, hv, rfl⟩)) with ⟨w, hw⟩
    exact ⟨w, fun x ↦ (Submodule.Quotient.eq (𝔥 x)).mp
      (by simpa [infQuotMap_apply, diagInfMap_apply] using (congrFun hw x).symm)⟩
  · rcases mem_infMotionSubmodule_iff.mp hq with ⟨v, hv, rfl⟩
    rcases h v hv with ⟨w, hw⟩
    exact mem_trivialInfMotionSubmodule_iff.mpr ⟨w, funext fun x ↦
      ((Submodule.Quotient.eq (𝔥 x)).mpr (hw x)).symm⟩

private def vertexConstraintEmb (Γ : IncidenceHypergraph V E) :
    Incidence Γ ↪ ElemIdx Γ × ElemIdx Γ :=
  ⟨fun i ↦ (Sum.inr i, Sum.inl (Sum.inl i.vertex)), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).1⟩

private def edgeConstraintEmb (Γ : IncidenceHypergraph V E) :
    Incidence Γ ↪ ElemIdx Γ × ElemIdx Γ :=
  ⟨fun i ↦ (Sum.inr i, Sum.inl (Sum.inr i.edge)), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).1⟩

private theorem disjoint_vertexEdgeConstraint {Γ : IncidenceHypergraph V E}
    (S : Finset (Incidence Γ)) :
    Disjoint (S.map (vertexConstraintEmb Γ)) (S.map (edgeConstraintEmb Γ)) := by
  rw [Finset.disjoint_left]; intro p hpv hpe
  rcases Finset.mem_map.mp hpv with ⟨i, _, rfl⟩
  rcases Finset.mem_map.mp hpe with ⟨j, _, hj⟩
  cases (Prod.mk.inj hj).2

/-- The finite set of ordered incidence constraints $\{(i, v), (i, e) \mid i = v * e \in S\}$. -/
def incidenceConstraintFinset {Γ : IncidenceHypergraph V E} (S : Finset (Incidence Γ)) :
    Finset (ElemIdx Γ × ElemIdx Γ) :=
  (S.map (vertexConstraintEmb Γ)).disjUnion (S.map (edgeConstraintEmb Γ))
    (disjoint_vertexEdgeConstraint S)

/-- Membership in `incidenceConstraintFinset S`. -/
theorem mem_incidenceConstraintFinset_iff {Γ : IncidenceHypergraph V E}
    (S : Finset (Incidence Γ)) {p : ElemIdx Γ × ElemIdx Γ} :
    p ∈ incidenceConstraintFinset S ↔
      (∃ i ∈ S, p = (Sum.inr i, Sum.inl (Sum.inl i.vertex))) ∨
      (∃ i ∈ S, p = (Sum.inr i, Sum.inl (Sum.inr i.edge))) := by
  simp only [incidenceConstraintFinset, Finset.mem_disjUnion, Finset.mem_map]
  exact ⟨fun h ↦ h.imp (fun ⟨i, hi, e⟩ ↦ ⟨i, hi, e.symm⟩) (fun ⟨i, hi, e⟩ ↦ ⟨i, hi, e.symm⟩),
    fun h ↦ h.imp (fun ⟨i, hi, e⟩ ↦ ⟨i, hi, e.symm⟩) (fun ⟨i, hi, e⟩ ↦ ⟨i, hi, e.symm⟩)⟩

/-- Summation over `incidenceConstraintFinset S` splits into vertex and edge terms. -/
theorem sum_incidenceConstraintFinset {M : Type*} [AddCommMonoid M]
    {Γ : IncidenceHypergraph V E} (S : Finset (Incidence Γ)) (f : ElemIdx Γ × ElemIdx Γ → M) :
    ∑ p ∈ incidenceConstraintFinset S, f p =
      ∑ i ∈ S, (f (Sum.inr i, Sum.inl (Sum.inl i.vertex)) +
        f (Sum.inr i, Sum.inl (Sum.inr i.edge))) := by
  rw [incidenceConstraintFinset, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib]
  rfl

/-- Over `Finset.univ`, `constraintSpace` coincides with `infPreMotionSubmodule`. -/
theorem constraintSpace_incidenceConstraintFinset_univ {Γ : IncidenceHypergraph V E}
    [Fintype (Incidence Γ)] (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    constraintSpace 𝔥 (incidenceConstraintFinset (Finset.univ : Finset (Incidence Γ))) =
      infPreMotionSubmodule Γ 𝔥 := by
  ext v; rw [mem_constraintSpace_iff, mem_infPreMotionSubmodule_iff]
  refine ⟨fun h i ↦ ⟨h _ ((mem_incidenceConstraintFinset_iff _).mpr
      (Or.inl ⟨i, Finset.mem_univ i, rfl⟩)),
    h _ ((mem_incidenceConstraintFinset_iff _).mpr (Or.inr ⟨i, Finset.mem_univ i, rfl⟩))⟩,
    fun h p hp ↦ ?_⟩
  rcases (mem_incidenceConstraintFinset_iff _).mp hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact (h i).1
  · exact (h i).2

end SubspaceDefs

/-! ### Linear-equivalence transport of infinitesimal motions and rigidity -/

section SubspaceTransport

variable {K 𝔤 𝔤' J V E : Type*} [Ring K]
  [AddCommGroup 𝔤] [Module K 𝔤] [AddCommGroup 𝔤'] [Module K 𝔤']

/-- A linear equivalence `e : 𝔤 ≃ₗ[K] 𝔤'` mapping each `𝔥 x` onto `𝔥' x` induces a linear
equivalence $\prod_x \mathfrak{g}/\mathfrak{h}_x \simeq \prod_x \mathfrak{g}'/\mathfrak{h}'_x$. -/
def piQuotEquiv {𝔥 : J → Submodule K 𝔤} {𝔥' : J → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : J, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    (∀ x : J, 𝔤 ⧸ 𝔥 x) ≃ₗ[K] (∀ x : J, 𝔤' ⧸ 𝔥' x) :=
  LinearEquiv.piCongrRight fun x ↦
    { toFun := (𝔥 x).mapQ (𝔥' x) e.toLinearMap (by rw [← he x]; exact Submodule.le_comap_map _ _)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      invFun := (𝔥' x).mapQ (𝔥 x) e.symm.toLinearMap (fun y hy ↦ by
        rw [← he x, Submodule.mem_map] at hy
        rcases hy with ⟨u, hu, rfl⟩; simpa using hu)
      left_inv := fun q ↦ Submodule.Quotient.induction_on (𝔥 x) q fun _ ↦ by simp
      right_inv := fun q ↦ Submodule.Quotient.induction_on (𝔥' x) q fun _ ↦ by simp }

@[simp]
theorem piQuotEquiv_piQuotMap {𝔥 : J → Submodule K 𝔤} {𝔥' : J → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : J, (𝔥 x).map e.toLinearMap = 𝔥' x) (v : J → 𝔤) :
    piQuotEquiv e he (piQuotMap 𝔥 v) = piQuotMap 𝔥' (fun x ↦ e (v x)) := by funext x; rfl

private theorem mem_iff_of_map_eq {e : 𝔤 ≃ₗ[K] 𝔤'} {U : Submodule K 𝔤} {U' : Submodule K 𝔤'}
    (h : U.map e.toLinearMap = U') (u : 𝔤) : u ∈ U ↔ e u ∈ U' := by
  rw [← h, Submodule.mem_map]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨a, ha, hau⟩ ↦ e.injective hau ▸ ha⟩

private def submoduleEquivOfMap {M M' : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (f : M ≃ₗ[K] M') {S : Submodule K M} {S' : Submodule K M'}
    (h : S.map f.toLinearMap = S') : S ≃ₗ[K] S' where
  toFun x := ⟨f x.1, by rw [← h]; exact Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨f.symm y.1, by
    have hy : y.1 ∈ S.map f.toLinearMap := by rw [h]; exact y.2
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)

/-- Linear equivalence between pre-infinitesimal motion spaces induced by `e : 𝔤 ≃ₗ[K] 𝔤'`. -/
def infPreMotionSubmoduleEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    infPreMotionSubmodule Γ 𝔥 ≃ₗ[K] infPreMotionSubmodule Γ 𝔥' where
  toFun v := ⟨fun x ↦ e (v.1 x), mem_infPreMotionSubmodule_iff.mpr fun i ↦ by
    have ⟨hv, he'⟩ := mem_infPreMotionSubmodule_iff.mp v.2 i
    exact ⟨by rw [← map_neg, ← map_add]; exact (mem_iff_of_map_eq (he _) _).mp hv,
      by rw [← map_neg, ← map_add]; exact (mem_iff_of_map_eq (he _) _).mp he'⟩⟩
  invFun w := ⟨fun x ↦ e.symm (w.1 x), mem_infPreMotionSubmodule_iff.mpr fun i ↦ by
    have ⟨hv, he'⟩ := mem_infPreMotionSubmodule_iff.mp w.2 i
    exact ⟨(mem_iff_of_map_eq (he _) _).mpr (by simpa using hv),
      (mem_iff_of_map_eq (he _) _).mpr (by simpa using he')⟩⟩
  map_add' _ _ := by ext x; exact map_add e _ _
  map_smul' _ _ := by ext x; exact map_smul e _ _
  left_inv v := by ext x; exact e.symm_apply_apply (v.1 x)
  right_inv w := by ext x; exact e.apply_symm_apply (w.1 x)

/-- `piQuotEquiv e he` maps `infMotionSubmodule Γ 𝔥` onto `infMotionSubmodule Γ 𝔥'`. -/
theorem map_infMotionSubmodule_piQuotEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    (infMotionSubmodule Γ 𝔥).map (piQuotEquiv e he).toLinearMap =
      infMotionSubmodule Γ 𝔥' := by
  ext q
  simp only [Submodule.mem_map, mem_infMotionSubmodule_iff, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨(infPreMotionSubmoduleEquiv e he ⟨v, hv⟩).1,
      (infPreMotionSubmoduleEquiv e he ⟨v, hv⟩).2, (piQuotEquiv_piQuotMap e he v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨infQuotMap Γ 𝔥 ((infPreMotionSubmoduleEquiv e he).symm ⟨w, hw⟩).1,
      ⟨_, ((infPreMotionSubmoduleEquiv e he).symm ⟨w, hw⟩).2, rfl⟩, ?_⟩
    change piQuotEquiv e he (piQuotMap 𝔥 (fun x ↦ e.symm (w x))) = piQuotMap 𝔥' w
    rw [piQuotEquiv_piQuotMap]; congr 1; funext x; exact e.apply_symm_apply (w x)

/-- `piQuotEquiv e he` maps `trivialInfMotionSubmodule Γ 𝔥` onto
`trivialInfMotionSubmodule Γ 𝔥'`. -/
theorem map_trivialInfMotionSubmodule_piQuotEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    (trivialInfMotionSubmodule Γ 𝔥).map (piQuotEquiv e he).toLinearMap =
      trivialInfMotionSubmodule Γ 𝔥' := by
  ext q
  simp only [Submodule.mem_map, mem_trivialInfMotionSubmodule_iff, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, (piQuotEquiv_piQuotMap e he (diagInfMap K Γ 𝔤 v)).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨infQuotMap Γ 𝔥 (diagInfMap K Γ 𝔤 (e.symm w)), ⟨e.symm w, rfl⟩, ?_⟩
    change piQuotEquiv e he (piQuotMap 𝔥 (diagInfMap K Γ 𝔤 (e.symm w))) =
      piQuotMap 𝔥' (diagInfMap K Γ 𝔤' w)
    rw [piQuotEquiv_piQuotMap]; congr 1; funext x; exact e.apply_symm_apply w

/-- Linear equivalence between spaces of infinitesimal motions induced by `e : 𝔤 ≃ₗ[K] 𝔤'`. -/
def infMotionSubmoduleEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    infMotionSubmodule Γ 𝔥 ≃ₗ[K] infMotionSubmodule Γ 𝔥' :=
  submoduleEquivOfMap (piQuotEquiv e he) (map_infMotionSubmodule_piQuotEquiv e he)

/-- Linear equivalence between spaces of trivial infinitesimal motions induced by `e`. -/
def trivialInfMotionSubmoduleEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    trivialInfMotionSubmodule Γ 𝔥 ≃ₗ[K] trivialInfMotionSubmodule Γ 𝔥' :=
  submoduleEquivOfMap (piQuotEquiv e he) (map_trivialInfMotionSubmodule_piQuotEquiv e he)

/-- Infinitesimal rigidity is invariant under linear equivalences preserving `𝔥`. -/
theorem isInfRigidSubmodule_iff_of_linearEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    IsInfRigidSubmodule Γ 𝔥 ↔ IsInfRigidSubmodule Γ 𝔥' := by
  simp only [isInfRigidSubmodule_iff]
  refine ⟨fun h ↦ by
      rw [← map_infMotionSubmodule_piQuotEquiv e he, h,
        map_trivialInfMotionSubmodule_piQuotEquiv e he],
    fun h ↦ Submodule.map_injective_of_injective (piQuotEquiv e he).injective ?_⟩
  rw [map_infMotionSubmodule_piQuotEquiv e he, map_trivialInfMotionSubmodule_piQuotEquiv e he, h]

/-- Linear equivalences preserving `𝔥` preserve $\dim(\pi(A))$. -/
theorem finrank_infMotionSubmodule_eq_of_linearEquiv {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} {𝔥' : ElemIdx Γ → Submodule K 𝔤'}
    (e : 𝔤 ≃ₗ[K] 𝔤') (he : ∀ x : ElemIdx Γ, (𝔥 x).map e.toLinearMap = 𝔥' x) :
    Module.finrank K (infMotionSubmodule Γ 𝔥) = Module.finrank K (infMotionSubmodule Γ 𝔥') :=
  (infMotionSubmoduleEquiv e he).finrank_eq

end SubspaceTransport

/-! ### Remark `trivialmotions`: Dimension characterization of infinitesimal rigidity -/

section TrivialMotionsRemark

variable {K 𝔤 V E : Type*} [DivisionRing K] [AddCommGroup 𝔤] [Module K 𝔤]

/-- If $\bigcap_x \mathfrak{h}_x = 0$, then $\dim(\pi(i(\mathfrak{g}))) = \dim(\mathfrak{g})$. -/
theorem finrank_trivialInfMotionSubmodule_eq_of_iInf_eq_bot {Γ : IncidenceHypergraph V E}
    {𝔥 : ElemIdx Γ → Submodule K 𝔤} (hbot : (⨅ x : ElemIdx Γ, 𝔥 x) = ⊥) :
    Module.finrank K (trivialInfMotionSubmodule Γ 𝔥) = Module.finrank K 𝔤 := by
  rw [trivialInfMotionSubmodule_def]
  have hker : LinearMap.ker ((infQuotMap Γ 𝔥).comp (diagInfMap K Γ 𝔤)) = ⊥ := by
    rw [LinearMap.ker_comp, comap_ker_infQuotMap_diagInfMap, hbot]
  exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)

variable [FiniteDimensional K 𝔤]

/-- $\dim(\pi(i(\mathfrak{g}))) \le \dim(\mathfrak{g})$. -/
theorem finrank_trivialInfMotionSubmodule_le (Γ : IncidenceHypergraph V E)
    (𝔥 : ElemIdx Γ → Submodule K 𝔤) :
    Module.finrank K (trivialInfMotionSubmodule Γ 𝔥) ≤ Module.finrank K 𝔤 := by
  rw [trivialInfMotionSubmodule_def]
  exact LinearMap.finrank_range_le ((infQuotMap Γ 𝔥).comp (diagInfMap K Γ 𝔤))

/-- Remark `trivialmotions`, part 1: $\bigcap_x \mathfrak{h}_x = 0 \implies
\dim(\mathfrak{g}) \le \dim(\pi(A))$. -/
theorem finrank_le_finrank_infMotionSubmodule_of_iInf_eq_bot [Finite V] [Finite E]
    {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hbot : (⨅ x : ElemIdx Γ, 𝔥 x) = ⊥) :
    Module.finrank K 𝔤 ≤ Module.finrank K (infMotionSubmodule Γ 𝔥) := by
  rw [← finrank_trivialInfMotionSubmodule_eq_of_iInf_eq_bot hbot]
  exact Submodule.finrank_mono (trivialInfMotionSubmodule_le_infMotionSubmodule Γ 𝔥)

/-- Remark `trivialmotions`, part 2: if $\bigcap_x \mathfrak{h}_x = 0$, then
$\pi(A) = \pi(i(\mathfrak{g})) \iff \dim(\pi(A)) = \dim(\mathfrak{g})$. -/
theorem isInfRigidSubmodule_iff_finrank_eq_of_iInf_eq_bot [Finite V] [Finite E]
    {Γ : IncidenceHypergraph V E} {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hbot : (⨅ x : ElemIdx Γ, 𝔥 x) = ⊥) :
    IsInfRigidSubmodule Γ 𝔥 ↔
      Module.finrank K (infMotionSubmodule Γ 𝔥) = Module.finrank K 𝔤 := by
  rw [isInfRigidSubmodule_iff]
  refine ⟨fun h ↦ by rw [h, finrank_trivialInfMotionSubmodule_eq_of_iInf_eq_bot hbot],
    fun hdim ↦ ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (trivialInfMotionSubmodule_le_infMotionSubmodule Γ 𝔥)
    ((finrank_trivialInfMotionSubmodule_eq_of_iInf_eq_bot hbot).trans hdim.symm)).symm

end TrivialMotionsRemark

/-! ### Subspace Maxwell bounds (`maxwellbound_subspaces`, `maxwellinc_subspaces`) -/

section SubspaceMaxwell

variable {K 𝔤 J V E : Type*} [DivisionRing K] [AddCommGroup 𝔤] [Module K 𝔤] [FiniteDimensional K 𝔤]

/-- Rank-nullity for the image of a subspace `S` containing `ker f`. -/
theorem finrank_map_add_finrank_ker_of_le {M N : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    {S : Submodule K M} (hker : LinearMap.ker f ≤ S) :
    Module.finrank K (S.map f) + Module.finrank K (LinearMap.ker f) = Module.finrank K S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict] at hrn
  have hkereq : LinearMap.ker (f.domRestrict S) ≃ₗ[K] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, hker y.2⟩, y.2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rwa [hkereq.finrank_eq] at hrn

/-- $\dim(\ker(\pi)) = \sum_{x \in J} \dim(\mathfrak{h}_x)$. -/
theorem finrank_ker_piQuotMap [Fintype J] (𝔥 : J → Submodule K 𝔤) :
    Module.finrank K (LinearMap.ker (piQuotMap 𝔥)) = ∑ x : J, Module.finrank K (𝔥 x) := by
  have heq : LinearMap.ker (piQuotMap 𝔥) ≃ₗ[K] (∀ x : J, 𝔥 x) :=
    { toFun := fun v x ↦ ⟨v.1 x, mem_ker_piQuotMap_iff.mp v.2 x⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun w ↦ ⟨fun x ↦ (w x).1, mem_ker_piQuotMap_iff.mpr fun x ↦ (w x).2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq.finrank_eq, Module.finrank_pi_fintype]

/-- Codimension upper bound for $\{v \mid -v_x + v_y \in U\}$, valid for both $x \ne y$ and
$x = y$. -/
theorem finrank_le_finrank_comap_pairDiffMap_add [Finite J] (x y : J) (U : Submodule K 𝔤) :
    Module.finrank K (J → 𝔤) ≤
      Module.finrank K (U.comap (pairDiffMap (K := K) (𝔤 := 𝔤) x y)) +
        Module.finrank K (𝔤 ⧸ U) := by
  set f : (J → 𝔤) →ₗ[K] (𝔤 ⧸ U) := U.mkQ.comp (pairDiffMap (K := K) (𝔤 := 𝔤) x y)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at hrn
  have hrange : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (𝔤 ⧸ U) :=
    Submodule.finrank_le _
  omega

/-- Exact dimension of $\{v \in \mathfrak{g}^J \mid -v_x + v_y \in U\}$ when $x \ne y$. -/
theorem finrank_comap_pairDiffMap_add_of_ne [Finite J] {x y : J} (hxy : x ≠ y)
    (U : Submodule K 𝔤) :
    Module.finrank K (U.comap (pairDiffMap (K := K) (𝔤 := 𝔤) x y)) +
        Module.finrank K (𝔤 ⧸ U) = Module.finrank K (J → 𝔤) := by
  classical
  set f : (J → 𝔤) →ₗ[K] (𝔤 ⧸ U) := U.mkQ.comp (pairDiffMap (K := K) (𝔤 := 𝔤) x y)
  have hsurj : Function.Surjective f := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective U q with ⟨w, rfl⟩
    exact ⟨Function.update (0 : J → 𝔤) y w, by simp [f, hxy]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, LinearMap.ker_comp, Submodule.ker_mkQ] at hrn
  omega

/-- First part of Theorem `maxwellboundLie` on general finite-dimensional subspaces. -/
theorem finrank_constraintSpace_ge [Fintype J] (𝔥 : J → Submodule K 𝔤) (C : Finset (J × J)) :
    (∑ _x : J, (Module.finrank K 𝔤 : ℤ)) -
      ∑ p ∈ C, (Module.finrank K (𝔤 ⧸ 𝔥 p.2) : ℤ) ≤
      Module.finrank K (constraintSpace 𝔥 C) := by
  have hinter := finrank_biInf_ge_int C
    (fun p : J × J ↦ (𝔥 p.2).comap (pairDiffMap (K := K) (𝔤 := 𝔤) p.1 p.2))
  have hsum_le :
      ∑ p ∈ C, ((Module.finrank K (J → 𝔤) : ℤ) -
          Module.finrank K ((𝔥 p.2).comap (pairDiffMap (K := K) (𝔤 := 𝔤) p.1 p.2))) ≤
        ∑ p ∈ C, (Module.finrank K (𝔤 ⧸ 𝔥 p.2) : ℤ) :=
    Finset.sum_le_sum fun p _ ↦ by
      have hle : (Module.finrank K (J → 𝔤) : ℤ) ≤
          (Module.finrank K ((𝔥 p.2).comap (pairDiffMap (K := K) (𝔤 := 𝔤) p.1 p.2)) : ℤ) +
            (Module.finrank K (𝔤 ⧸ 𝔥 p.2) : ℤ) := by
        exact_mod_cast finrank_le_finrank_comap_pairDiffMap_add p.1 p.2 (𝔥 p.2)
      linarith
  have hpi : (Module.finrank K (J → 𝔤) : ℤ) = ∑ _x : J, (Module.finrank K 𝔤 : ℤ) := by
    rw [Module.finrank_pi_fintype (R := K) (M := fun _ : J ↦ 𝔤), Nat.cast_sum]
  rw [constraintSpace_def]
  linarith

/-- Theorem `maxwellboundLie` on general finite-dimensional subspaces. -/
theorem maxwellbound_subspaces [Fintype J] {𝔥 : J → Submodule K 𝔤} {C : Finset (J × J)}
    (hC : ∀ p ∈ C, 𝔥 p.1 ≤ 𝔥 p.2) :
    (∑ x : J, (Module.finrank K (𝔤 ⧸ 𝔥 x) : ℤ)) -
      ∑ p ∈ C, (Module.finrank K (𝔤 ⧸ 𝔥 p.2) : ℤ) ≤
      Module.finrank K ((constraintSpace 𝔥 C).map (piQuotMap 𝔥)) := by
  have hN := finrank_constraintSpace_ge 𝔥 C
  have hrn :
      (Module.finrank K ((constraintSpace 𝔥 C).map (piQuotMap 𝔥)) : ℤ) +
        (Module.finrank K (LinearMap.ker (piQuotMap 𝔥)) : ℤ) =
        Module.finrank K (constraintSpace 𝔥 C) := by
    exact_mod_cast finrank_map_add_finrank_ker_of_le (piQuotMap 𝔥)
      (ker_piQuotMap_le_constraintSpace hC)
  have hker :
      (Module.finrank K (LinearMap.ker (piQuotMap 𝔥)) : ℤ) =
        ∑ x : J, (Module.finrank K (𝔥 x) : ℤ) := by
    rw [finrank_ker_piQuotMap, Nat.cast_sum]
  have hquot :
      (∑ x : J, (Module.finrank K (𝔤 ⧸ 𝔥 x) : ℤ)) =
        (∑ _x : J, (Module.finrank K 𝔤 : ℤ)) - ∑ x : J, (Module.finrank K (𝔥 x) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      have hq : (Module.finrank K (𝔤 ⧸ 𝔥 x) : ℤ) + (Module.finrank K (𝔥 x) : ℤ) =
          Module.finrank K 𝔤 := by exact_mod_cast Submodule.finrank_quotient_add_finrank (𝔥 x)
      linarith
  linarith

/-- Theorem `maxwellincLieRk2` on general finite-dimensional subspace families. -/
theorem maxwellinc_subspaces [Fintype V] [Fintype E] {Γ : IncidenceHypergraph V E}
    [Fintype (Incidence Γ)] {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hV : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inl i.vertex)))
    (hE : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inr i.edge))) :
    (∑ x : V ⊕ E, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl x)) : ℤ)) +
      (∑ i : Incidence Γ, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inr i)) : ℤ)) -
      (∑ i : Incidence Γ,
        ((Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inl i.vertex))) : ℤ) +
          Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inr i.edge))))) ≤
      Module.finrank K (infMotionSubmodule Γ 𝔥) := by
  have hC : ∀ p ∈ incidenceConstraintFinset (Finset.univ : Finset (Incidence Γ)),
      𝔥 p.1 ≤ 𝔥 p.2 := fun p hp ↦ by
    rcases (mem_incidenceConstraintFinset_iff _).mp hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hV i
    · exact hE i
  have hbound := maxwellbound_subspaces hC
  rw [constraintSpace_incidenceConstraintFinset_univ, ← infQuotMap_def,
    ← infMotionSubmodule_def, Fintype.sum_sum_type, sum_incidenceConstraintFinset] at hbound
  exact hbound

/-- Constant-codimension corollary of `maxwellinc_subspaces`. -/
theorem maxwellinc_const_codim [Fintype V] [Fintype E] {Γ : IncidenceHypergraph V E}
    [Fintype (Incidence Γ)] {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hV : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inl i.vertex)))
    (hE : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inr i.edge)))
    {k₁ k₂ lam : ℤ}
    (hk₁ : ∀ v : V, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inl v))) : ℤ) = k₁)
    (hk₂ : ∀ e : E, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inr e))) : ℤ) = k₂)
    (hlam : ∀ i : Incidence Γ, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inr i)) : ℤ) = k₁ + k₂ - lam) :
    k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) -
      lam * (Fintype.card (Incidence Γ) : ℤ) ≤
      Module.finrank K (infMotionSubmodule Γ 𝔥) := by
  have h := maxwellinc_subspaces hV hE
  rw [Fintype.sum_sum_type] at h
  simp only [hk₁, hk₂, hlam, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- Incidence lower bound for infinitesimally rigid constant-codimension subspace families. -/
theorem maxwellinc_rigid_bound [Fintype V] [Fintype E] {Γ : IncidenceHypergraph V E}
    [Fintype (Incidence Γ)] {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hV : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inl i.vertex)))
    (hE : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inr i.edge)))
    {k₁ k₂ lam : ℤ}
    (hk₁ : ∀ v : V, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inl v))) : ℤ) = k₁)
    (hk₂ : ∀ e : E, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inr e))) : ℤ) = k₂)
    (hlam : ∀ i : Incidence Γ, (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inr i)) : ℤ) = k₁ + k₂ - lam)
    (hrigid : IsInfRigidSubmodule Γ 𝔥) :
    k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) - (Module.finrank K 𝔤 : ℤ) ≤
      lam * (Fintype.card (Incidence Γ) : ℤ) := by
  have h1 := maxwellinc_const_codim hV hE hk₁ hk₂ hlam
  have h2 : (Module.finrank K (infMotionSubmodule Γ 𝔥) : ℤ) ≤ Module.finrank K 𝔤 := by
    rw [isInfRigidSubmodule_iff.mp hrigid]
    exact_mod_cast finrank_trivialInfMotionSubmodule_le Γ 𝔥
  linarith

end SubspaceMaxwell

/-! ### Theorem `sparsity` on general finite-dimensional subspaces -/

section SubspaceSparsity

variable {K 𝔤 V E : Type*} [DivisionRing K] [AddCommGroup 𝔤] [Module K 𝔤]

private theorem sum_finrank_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (U : α → Submodule K 𝔤) (c : ℤ)
    (hdim : ∀ a : α, (Module.finrank K (U a) : ℤ) = (Module.finrank K 𝔤 : ℤ) - c) :
    (∑ a : α, (Module.finrank K (if a ∈ S then U a else (⊤ : Submodule K 𝔤) : Submodule K 𝔤) : ℤ)) =
      (∑ a : α, (Module.finrank K (U a) : ℤ)) + c * ((Fintype.card α : ℤ) - (S.card : ℤ)) := by
  have hterm : ∀ a : α,
      (Module.finrank K (if a ∈ S then U a else (⊤ : Submodule K 𝔤) : Submodule K 𝔤) : ℤ) =
        (Module.finrank K (U a) : ℤ) + if a ∈ S then (0 : ℤ) else c := fun a ↦ by
    by_cases ha : a ∈ S
    · have h1 : (if a ∈ S then U a else (⊤ : Submodule K 𝔤)) = U a := by simp [ha]
      rw [h1]; simp [ha]
    · have h1 : (if a ∈ S then U a else (⊤ : Submodule K 𝔤)) = ⊤ := by simp [ha]
      rw [h1, finrank_top]; simp only [ha, ↓reduceIte]
      have := hdim a; linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_nat : (Finset.univ.filter (fun a : α ↦ a ∉ S)).card + S.card = Fintype.card α := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun a ↦ a ∈ S)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at h
    omega
  have hcard_z : ((Finset.univ.filter (fun a : α ↦ a ∉ S)).card : ℤ) + (S.card : ℤ) =
      (Fintype.card α : ℤ) := by exact_mod_cast hcard_nat
  have hsub : ((Finset.univ.filter (fun a : α ↦ a ∉ S)).card : ℤ) =
      (Fintype.card α : ℤ) - (S.card : ℤ) := by linarith
  rw [hsub]

variable [FiniteDimensional K 𝔤]

/-- Theorem `sparsity` for general finite-dimensional subspace families: under constant dimensions,
infinitesimal rigidity, and tight count $\lambda |I| = k_1 |V| + k_2 |E| - \dim(\mathfrak{g})$,
every subset $I' \subseteq I$ with $\bigcap_{i \in I'} \mathfrak{h}_i = \{0\}$ satisfies
$\lambda |I'| \le k_1 |V(I')| + k_2 |E(I')| - \dim(\mathfrak{g})$. -/
theorem sparsity_subspaces [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : IncidenceHypergraph V E} [Fintype (Incidence Γ)] {𝔥 : ElemIdx Γ → Submodule K 𝔤}
    (hV : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inl i.vertex)))
    (hE : ∀ i : Incidence Γ, 𝔥 (Sum.inr i) ≤ 𝔥 (Sum.inl (Sum.inr i.edge)))
    {k₁ k₂ lam : ℤ}
    (hdimV : ∀ v : V,
      (Module.finrank K (𝔥 (Sum.inl (Sum.inl v))) : ℤ) = (Module.finrank K 𝔤 : ℤ) - k₁)
    (hdimE : ∀ e : E,
      (Module.finrank K (𝔥 (Sum.inl (Sum.inr e))) : ℤ) = (Module.finrank K 𝔤 : ℤ) - k₂)
    (hdimI : ∀ i : Incidence Γ,
      (Module.finrank K (𝔥 (Sum.inr i)) : ℤ) = (Module.finrank K 𝔤 : ℤ) - k₁ - k₂ + lam)
    (hrigid : IsInfRigidSubmodule Γ 𝔥)
    (htight : lam * (Fintype.card (Incidence Γ) : ℤ) =
      k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) - (Module.finrank K 𝔤 : ℤ))
    (I' : Finset (Incidence Γ)) (hbot : (⨅ i ∈ I', 𝔥 (Sum.inr i)) = ⊥) :
    lam * (I'.card : ℤ) ≤
      k₁ * ((I'.image Incidence.vertex).card : ℤ) +
        k₂ * ((I'.image Incidence.edge).card : ℤ) - (Module.finrank K 𝔤 : ℤ) := by
  classical
  set V' : Finset V := I'.image Incidence.vertex
  set E' : Finset E := I'.image Incidence.edge
  set I'c : Finset (Incidence Γ) := Finset.univ \ I'
  set A₀ : Submodule K (ElemIdx Γ → 𝔤) := constraintSpace 𝔥 (incidenceConstraintFinset I')
  set A₁ : Submodule K (ElemIdx Γ → 𝔤) := constraintSpace 𝔥 (incidenceConstraintFinset I'c)
  let fiber : ElemIdx Γ → Submodule K 𝔤
    | Sum.inl (Sum.inl v) => if v ∈ V' then 𝔥 (Sum.inl (Sum.inl v)) else ⊤
    | Sum.inl (Sum.inr e) => if e ∈ E' then 𝔥 (Sum.inl (Sum.inr e)) else ⊤
    | Sum.inr i => if i ∈ I' then 𝔥 (Sum.inr i) else ⊤
  let Csub : Submodule K (ElemIdx Γ → 𝔤) := Submodule.pi Set.univ fun x ↦ fiber x
  have hmemC : ∀ w : ElemIdx Γ → 𝔤, w ∈ Csub ↔ ∀ x : ElemIdx Γ, w x ∈ fiber x := fun _ ↦ by
    simp [Csub]
  have hdiag_le : LinearMap.range (diagInfMap K Γ 𝔤) ≤ A₀ := by
    rintro _ ⟨v, rfl⟩; exact mem_constraintSpace_iff.mpr fun _ _ ↦ by simp
  have hC_le : Csub ≤ A₀ := fun w hw ↦ mem_constraintSpace_iff.mpr fun p hp ↦ by
    have hw' := (hmemC w).mp hw
    rcases (mem_incidenceConstraintFinset_iff I').mp hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have hv' : i.vertex ∈ V' := Finset.mem_image_of_mem Incidence.vertex hi
      exact (𝔥 _).add_mem ((𝔥 _).neg_mem (hV i (by simpa [fiber, hi] using hw' (Sum.inr i))))
        (by simpa [fiber, hv'] using hw' (Sum.inl (Sum.inl i.vertex)))
    · have he' : i.edge ∈ E' := Finset.mem_image_of_mem Incidence.edge hi
      exact (𝔥 _).add_mem ((𝔥 _).neg_mem (hE i (by simpa [fiber, hi] using hw' (Sum.inr i))))
        (by simpa [fiber, he'] using hw' (Sum.inl (Sum.inr i.edge)))
  have hdiag_inj : Function.Injective (diagInfMap K Γ 𝔤) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hmem : v ∈ ⨅ i ∈ I', 𝔥 (Sum.inr i) := by
      rw [Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro _
      have hv0 : v = 0 := congrFun hv (Sum.inr i)
      rw [hv0]; exact (𝔥 (Sum.inr i)).zero_mem
    rwa [hbot, Submodule.mem_bot] at hmem
  have hdisj : LinearMap.range (diagInfMap K Γ 𝔤) ⊓ Csub = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨v, rfl⟩, hw⟩
    have hv_mem : v ∈ ⨅ i ∈ I', 𝔥 (Sum.inr i) := by
      rw [Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hi
      simpa [fiber, hi] using (hmemC _).mp hw (Sum.inr i)
    rw [hbot, Submodule.mem_bot] at hv_mem; rw [hv_mem, map_zero]
  have hC_equiv : Csub ≃ₗ[K] (∀ x : ElemIdx Γ, fiber x) :=
    { toFun := fun w x ↦ ⟨w.1 x, (hmemC w.1).mp w.2 x⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun f ↦ ⟨fun x ↦ (f x).1, (hmemC _).mpr fun x ↦ (f x).2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfinC : (Module.finrank K Csub : ℤ) = ∑ x : ElemIdx Γ, (Module.finrank K (fiber x) : ℤ) := by
    rw [hC_equiv.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  have hI'c_card : (I'c.card : ℤ) = (Fintype.card (Incidence Γ) : ℤ) - (I'.card : ℤ) := by
    have hz : (I'c.card : ℤ) + (I'.card : ℤ) = (Fintype.card (Incidence Γ) : ℤ) := by
      exact_mod_cast (by simpa [I'c, Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I') :
        I'c.card + I'.card = Fintype.card (Incidence Γ))
    linarith
  have hsum_fiber :
      (∑ x : ElemIdx Γ, (Module.finrank K (fiber x) : ℤ)) =
        (∑ x : ElemIdx Γ, (Module.finrank K (𝔥 x) : ℤ)) +
          k₁ * ((Fintype.card V : ℤ) - (V'.card : ℤ)) +
          k₂ * ((Fintype.card E : ℤ) - (E'.card : ℤ)) +
          (k₁ + k₂ - lam) * (I'c.card : ℤ) := by
    have hV_sum := sum_finrank_ite_eq V' (fun v ↦ 𝔥 (Sum.inl (Sum.inl v))) k₁ hdimV
    have hE_sum := sum_finrank_ite_eq E' (fun e ↦ 𝔥 (Sum.inl (Sum.inr e))) k₂ hdimE
    have hI_sum := sum_finrank_ite_eq I' (fun i ↦ 𝔥 (Sum.inr i)) (k₁ + k₂ - lam)
      (fun i ↦ by have := hdimI i; linarith)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change
      (∑ v : V, (Module.finrank K
          (if v ∈ V' then 𝔥 (Sum.inl (Sum.inl v)) else (⊤ : Submodule K 𝔤) : Submodule K 𝔤) : ℤ)) +
      (∑ e : E, (Module.finrank K
          (if e ∈ E' then 𝔥 (Sum.inl (Sum.inr e)) else (⊤ : Submodule K 𝔤) : Submodule K 𝔤) : ℤ)) +
      (∑ i : Incidence Γ, (Module.finrank K
          (if i ∈ I' then 𝔥 (Sum.inr i) else (⊤ : Submodule K 𝔤) : Submodule K 𝔤) : ℤ)) = _
    rw [hV_sum, hE_sum, hI_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, hI'c_card]; ring
  have hA₀_ge : (Module.finrank K 𝔤 : ℤ) + (Module.finrank K Csub : ℤ) ≤ Module.finrank K A₀ := by
    have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (diagInfMap K Γ 𝔤)) Csub
    rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hdiag_inj] at hsup_eq
    exact_mod_cast (hsup_eq ▸ Submodule.finrank_mono (sup_le hdiag_le hC_le))
  have hA₁_ge : (Module.finrank K (ElemIdx Γ → 𝔤) : ℤ) - (k₁ + k₂) * (I'c.card : ℤ) ≤
      Module.finrank K A₁ := by
    have h1 := finrank_constraintSpace_ge 𝔥 (incidenceConstraintFinset I'c)
    have hpi :
        (Module.finrank K (ElemIdx Γ → 𝔤) : ℤ) = ∑ _x : ElemIdx Γ, (Module.finrank K 𝔤 : ℤ) := by
      rw [Module.finrank_pi_fintype (R := K) (M := fun _ : ElemIdx Γ ↦ 𝔤), Nat.cast_sum]
    have hsumC : (∑ p ∈ incidenceConstraintFinset I'c, (Module.finrank K (𝔤 ⧸ 𝔥 p.2) : ℤ)) =
        (k₁ + k₂) * (I'c.card : ℤ) := by
      rw [sum_incidenceConstraintFinset]
      have hterm : ∀ i ∈ I'c,
          (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inl i.vertex))) : ℤ) +
            (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inr i.edge))) : ℤ) = k₁ + k₂ := fun i _ ↦ by
        have hqv : (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inl i.vertex))) : ℤ) +
            (Module.finrank K (𝔥 (Sum.inl (Sum.inl i.vertex))) : ℤ) = Module.finrank K 𝔤 := by
          exact_mod_cast Submodule.finrank_quotient_add_finrank (𝔥 (Sum.inl (Sum.inl i.vertex)))
        have hqe : (Module.finrank K (𝔤 ⧸ 𝔥 (Sum.inl (Sum.inr i.edge))) : ℤ) +
            (Module.finrank K (𝔥 (Sum.inl (Sum.inr i.edge))) : ℤ) = Module.finrank K 𝔤 := by
          exact_mod_cast Submodule.finrank_quotient_add_finrank (𝔥 (Sum.inl (Sum.inr i.edge)))
        have hdv := hdimV i.vertex; have hde := hdimE i.edge; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hpi, hsumC] at h1; exact h1
  have hA_eq : A₀ ⊓ A₁ = infPreMotionSubmodule Γ 𝔥 := by
    ext v
    simp only [Submodule.mem_inf, A₀, A₁, mem_constraintSpace_iff, mem_infPreMotionSubmodule_iff]
    refine ⟨fun ⟨h0, h1⟩ i ↦ ?_, fun hv ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
    · by_cases hi : i ∈ I'
      · exact ⟨h0 _ ((mem_incidenceConstraintFinset_iff I').mpr (Or.inl ⟨i, hi, rfl⟩)),
          h0 _ ((mem_incidenceConstraintFinset_iff I').mpr (Or.inr ⟨i, hi, rfl⟩))⟩
      · have hic : i ∈ I'c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact ⟨h1 _ ((mem_incidenceConstraintFinset_iff I'c).mpr (Or.inl ⟨i, hic, rfl⟩)),
          h1 _ ((mem_incidenceConstraintFinset_iff I'c).mpr (Or.inr ⟨i, hic, rfl⟩))⟩
    · rcases (mem_incidenceConstraintFinset_iff I').mp hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact (hv i).1
      · exact (hv i).2
    · rcases (mem_incidenceConstraintFinset_iff I'c).mp hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact (hv i).1
      · exact (hv i).2
  have hA_inter : (Module.finrank K A₀ : ℤ) + (Module.finrank K A₁ : ℤ) -
      (Module.finrank K (ElemIdx Γ → 𝔤) : ℤ) ≤ Module.finrank K (infPreMotionSubmodule Γ 𝔥) := by
    have hsup_z : (Module.finrank K (A₀ ⊔ A₁ : Submodule K (ElemIdx Γ → 𝔤)) : ℤ) +
        (Module.finrank K (infPreMotionSubmodule Γ 𝔥) : ℤ) =
        (Module.finrank K A₀ : ℤ) + (Module.finrank K A₁ : ℤ) := by
      exact_mod_cast (hA_eq ▸ Submodule.finrank_sup_add_finrank_inf_eq A₀ A₁)
    have hle_z : (Module.finrank K (A₀ ⊔ A₁ : Submodule K (ElemIdx Γ → 𝔤)) : ℤ) ≤
        Module.finrank K (ElemIdx Γ → 𝔤) := by exact_mod_cast Submodule.finrank_le (A₀ ⊔ A₁)
    linarith
  have hA_le : (Module.finrank K (infPreMotionSubmodule Γ 𝔥) : ℤ) ≤
      (Module.finrank K 𝔤 : ℤ) + ∑ x : ElemIdx Γ, (Module.finrank K (𝔥 x) : ℤ) := by
    have hrn : (Module.finrank K (infMotionSubmodule Γ 𝔥) : ℤ) +
        (Module.finrank K (LinearMap.ker (infQuotMap Γ 𝔥)) : ℤ) =
        Module.finrank K (infPreMotionSubmodule Γ 𝔥) := by
      rw [infMotionSubmodule_def]
      exact_mod_cast finrank_map_add_finrank_ker_of_le (infQuotMap Γ 𝔥)
        (ker_infQuotMap_le_infPreMotionSubmodule hV hE)
    have hker : (Module.finrank K (LinearMap.ker (infQuotMap Γ 𝔥)) : ℤ) =
        ∑ x : ElemIdx Γ, (Module.finrank K (𝔥 x) : ℤ) := by
      rw [infQuotMap_def, finrank_ker_piQuotMap, Nat.cast_sum]
    have htriv : (Module.finrank K (infMotionSubmodule Γ 𝔥) : ℤ) ≤ Module.finrank K 𝔤 := by
      rw [isInfRigidSubmodule_iff.mp hrigid]
      exact_mod_cast finrank_trivialInfMotionSubmodule_le Γ 𝔥
    linarith
  have hring :
      k₁ * ((Fintype.card V : ℤ) - (V'.card : ℤ)) + k₂ * ((Fintype.card E : ℤ) - (E'.card : ℤ)) +
        (k₁ + k₂ - lam) * (I'c.card : ℤ) - (k₁ + k₂) * (I'c.card : ℤ) =
      (k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) -
        lam * (Fintype.card (Incidence Γ) : ℤ)) +
        (lam * (I'.card : ℤ) - k₁ * (V'.card : ℤ) - k₂ * (E'.card : ℤ)) := by
    rw [hI'c_card]; ring
  linarith

end SubspaceSparsity

/-! ### Lie-group instantiations via `TauCeti.Lie.lieSubalgebraOfSubgroup` -/

section LieInfinitesimalRigidity

noncomputable section

/-- The Lie algebra `LeftInvariantDerivation I G` has the same dimension as the model space `F`. -/
theorem finrank_leftInvariantDerivation_eq_finrank_model
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] :
    Module.finrank ℝ (LeftInvariantDerivation I G) = Module.finrank ℝ F := by
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  exact finrank_leftInvariantDerivation_eq_modelVectorSpace BoundarylessManifold.isInteriorPoint

section LieDefs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] {V E : Type*}

/-- The Lie subalgebra $\mathfrak{h}_x = \mathrm{Lie}(\rho(x))$ (as an `ℝ`-submodule of
`LeftInvariantDerivation I G`) assigned to $x \in V \sqcup E \sqcup I$. -/
def lieSubalgebraAt {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (x : ElemIdx Γ) :
    Submodule ℝ (LeftInvariantDerivation I G) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (ρ.subgroupAt x)).toSubmodule

theorem lieSubalgebraAt_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    lieSubalgebraAt I ρ =
      fun x ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (ρ.subgroupAt x)).toSubmodule := by rfl

@[simp]
theorem lieSubalgebraAt_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (x : ElemIdx Γ) :
    lieSubalgebraAt I ρ x =
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (ρ.subgroupAt x)).toSubmodule := by rfl

/-- For every incidence $i = v * e$, $\mathfrak{h}_i \le \mathfrak{h}_v$. -/
theorem lieSubalgebraAt_inr_le_vertex {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) :
    lieSubalgebraAt I ρ (Sum.inr i) ≤ lieSubalgebraAt I ρ (Sum.inl (Sum.inl i.vertex)) := by
  rw [lieSubalgebraAt_apply, lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
  exact fun _ hx ↦ TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := I)
    (ρ.subgroupAt_inr_le_vertex i) hx

/-- For every incidence $i = v * e$, $\mathfrak{h}_i \le \mathfrak{h}_e$. -/
theorem lieSubalgebraAt_inr_le_edge {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (i : Incidence Γ) :
    lieSubalgebraAt I ρ (Sum.inr i) ≤ lieSubalgebraAt I ρ (Sum.inl (Sum.inr i.edge)) := by
  rw [lieSubalgebraAt_apply, lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
  exact fun _ hx ↦ TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := I)
    (ρ.subgroupAt_inr_le_edge i) hx

/-- For a Lie realisation (closed subgroups), $\mathfrak{h}_{v * e} = \mathfrak{h}_v \cap
\mathfrak{h}_e$. -/
theorem IsLieRealisation.lieSubalgebraAt_inr_eq_inf {Γ : IncidenceHypergraph V E}
    {ρ : Realisation Γ G} (hρ : IsLieRealisation ρ) (i : Incidence Γ) :
    lieSubalgebraAt I ρ (Sum.inr i) =
      lieSubalgebraAt I ρ (Sum.inl (Sum.inl i.vertex)) ⊓
        lieSubalgebraAt I ρ (Sum.inl (Sum.inr i.edge)) := by
  simp only [lieSubalgebraAt_apply, Realisation.subgroupAt_inr, Realisation.subgroupAt_inl]
  rw [TauCeti.Lie.lieSubalgebraOfSubgroup_inf (hρ (Sum.inl i.vertex)) (hρ (Sum.inr i.edge))]
  rfl

/-- The pre-infinitesimal motion space $A \le \mathfrak{g}^{V \sqcup E \sqcup I}$ of `ρ`. -/
def liePreMotionSpace {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Submodule ℝ (ElemIdx Γ → LeftInvariantDerivation I G) :=
  infPreMotionSubmodule Γ (lieSubalgebraAt I ρ)

theorem liePreMotionSpace_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    liePreMotionSpace I ρ = infPreMotionSubmodule Γ (lieSubalgebraAt I ρ) := by rfl

@[simp]
theorem mem_liePreMotionSpace_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {v : ElemIdx Γ → LeftInvariantDerivation I G} :
    v ∈ liePreMotionSpace I ρ ↔
      ∀ i : Incidence Γ,
        -v (Sum.inr i) + v (Sum.inl (Sum.inl i.vertex)) ∈
          lieSubalgebraAt I ρ (Sum.inl (Sum.inl i.vertex)) ∧
        -v (Sum.inr i) + v (Sum.inl (Sum.inr i.edge)) ∈
          lieSubalgebraAt I ρ (Sum.inl (Sum.inr i.edge)) := by
  rw [liePreMotionSpace_def, mem_infPreMotionSubmodule_iff]

/-- The quotient map $\pi : \mathfrak{g}^{V \sqcup E \sqcup I} \to
\prod_x \mathfrak{g}/\mathfrak{h}_x$ for `ρ`. -/
def lieInfMotionQuotMap {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    (ElemIdx Γ → LeftInvariantDerivation I G) →ₗ[ℝ]
      (∀ x : ElemIdx Γ, LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ x) :=
  infQuotMap Γ (lieSubalgebraAt I ρ)

theorem lieInfMotionQuotMap_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    lieInfMotionQuotMap I ρ = infQuotMap Γ (lieSubalgebraAt I ρ) := by rfl

@[simp]
theorem lieInfMotionQuotMap_apply {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (v : ElemIdx Γ → LeftInvariantDerivation I G) (x : ElemIdx Γ) :
    lieInfMotionQuotMap I ρ v x = Submodule.Quotient.mk (v x) := by rfl

/-- The vector space $\pi(A)$ of infinitesimal motions of a Lie realisation `ρ`. -/
def lieInfMotionSpace {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Submodule ℝ (∀ x : ElemIdx Γ, LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ x) :=
  infMotionSubmodule Γ (lieSubalgebraAt I ρ)

theorem lieInfMotionSpace_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    lieInfMotionSpace I ρ = infMotionSubmodule Γ (lieSubalgebraAt I ρ) := by rfl

@[simp]
theorem mem_lieInfMotionSpace_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {q : ∀ x : ElemIdx Γ, LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ x} :
    q ∈ lieInfMotionSpace I ρ ↔
      ∃ v ∈ liePreMotionSpace I ρ, lieInfMotionQuotMap I ρ v = q := by
  rw [lieInfMotionSpace_def, liePreMotionSpace_def, lieInfMotionQuotMap_def,
    mem_infMotionSubmodule_iff]

/-- The diagonal embedding $i : \mathfrak{g} \hookrightarrow A$ into `liePreMotionSpace I ρ`. -/
def lieDiagInfMap {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    LeftInvariantDerivation I G →ₗ[ℝ] liePreMotionSpace I ρ :=
  (diagInfMap ℝ Γ (LeftInvariantDerivation I G)).codRestrict (liePreMotionSpace I ρ)
    fun _ ↦ (mem_liePreMotionSpace_iff I).mpr fun _ ↦ by simp

@[simp]
theorem coe_lieDiagInfMap {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (v : LeftInvariantDerivation I G) :
    (lieDiagInfMap I ρ v : ElemIdx Γ → LeftInvariantDerivation I G) =
      diagInfMap ℝ Γ (LeftInvariantDerivation I G) v := by rfl

/-- The space $\pi(i(\mathfrak{g}))$ of trivial infinitesimal motions of `ρ`. -/
def lieTrivialInfMotionSpace {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Submodule ℝ (∀ x : ElemIdx Γ, LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ x) :=
  trivialInfMotionSubmodule Γ (lieSubalgebraAt I ρ)

theorem lieTrivialInfMotionSpace_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    lieTrivialInfMotionSpace I ρ = trivialInfMotionSubmodule Γ (lieSubalgebraAt I ρ) := by rfl

@[simp]
theorem mem_lieTrivialInfMotionSpace_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {q : ∀ x : ElemIdx Γ, LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ x} :
    q ∈ lieTrivialInfMotionSpace I ρ ↔
      ∃ v : LeftInvariantDerivation I G,
        lieInfMotionQuotMap I ρ (diagInfMap ℝ Γ (LeftInvariantDerivation I G) v) = q := by
  rw [lieTrivialInfMotionSpace_def, mem_trivialInfMotionSubmodule_iff]; rfl

/-- A Lie graph-of-groups realisation `ρ` is infinitesimally rigid if
$\pi(A) = \pi(i(\mathfrak{g}))$. -/
def IsInfinitesimallyRigid {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) : Prop :=
  IsInfRigidSubmodule Γ (lieSubalgebraAt I ρ)

theorem isInfinitesimallyRigid_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    IsInfinitesimallyRigid I ρ = IsInfRigidSubmodule Γ (lieSubalgebraAt I ρ) := by rfl

@[simp]
theorem isInfinitesimallyRigid_iff {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G} :
    IsInfinitesimallyRigid I ρ ↔ lieInfMotionSpace I ρ = lieTrivialInfMotionSpace I ρ := by rfl

/-- Transporting infinitesimal rigidity of `ρ` along `e : LeftInvariantDerivation I G ≃ₗ[ℝ] 𝔤'`. -/
theorem isInfinitesimallyRigid_iff_of_linearEquiv {Γ : IncidenceHypergraph V E}
    {ρ : Realisation Γ G} {𝔤' : Type*} [AddCommGroup 𝔤'] [Module ℝ 𝔤']
    {𝔥' : ElemIdx Γ → Submodule ℝ 𝔤'} (e : LeftInvariantDerivation I G ≃ₗ[ℝ] 𝔤')
    (he : ∀ x : ElemIdx Γ, (lieSubalgebraAt I ρ x).map e.toLinearMap = 𝔥' x) :
    IsInfinitesimallyRigid I ρ ↔ IsInfRigidSubmodule Γ 𝔥' :=
  isInfRigidSubmodule_iff_of_linearEquiv e he

private theorem finiteDimLie : FiniteDimensional ℝ (LeftInvariantDerivation I G) := by
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  exact finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- Remark `trivialmotions` (part 1) for Lie realisations. -/
theorem finrank_le_finrank_lieInfMotionSpace_of_iInf_eq_bot [Finite V] [Finite E]
    {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    (hbot : (⨅ x : ElemIdx Γ, lieSubalgebraAt I ρ x) = ⊥) :
    Module.finrank ℝ (LeftInvariantDerivation I G) ≤ Module.finrank ℝ (lieInfMotionSpace I ρ) := by
  have := finiteDimLie (G := G) I
  exact finrank_le_finrank_infMotionSubmodule_of_iInf_eq_bot hbot

/-- Remark `trivialmotions` (part 2) for Lie realisations. -/
theorem isInfinitesimallyRigid_iff_finrank_eq_of_iInf_eq_bot [Finite V] [Finite E]
    {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    (hbot : (⨅ x : ElemIdx Γ, lieSubalgebraAt I ρ x) = ⊥) :
    IsInfinitesimallyRigid I ρ ↔
      Module.finrank ℝ (lieInfMotionSpace I ρ) =
        Module.finrank ℝ (LeftInvariantDerivation I G) := by
  have := finiteDimLie (G := G) I
  exact isInfRigidSubmodule_iff_finrank_eq_of_iInf_eq_bot hbot

end LieDefs

/-! ### Lie-group Theorem `maxwellboundLie`, Theorem `maxwellincLieRk2`, and Theorem `sparsity` -/

section LieTheorems

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]

/-- Theorem `maxwellboundLie` for a finite-dimensional smooth real Lie group `G` and a finite
family of subgroups `K : J → Subgroup G`. -/
theorem maxwellboundLie {J : Type*} [Fintype J] (K : J → Subgroup G) (C : Finset (J × J))
    (hC : ∀ p ∈ C,
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (K p.1) ≤
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (K p.2)) :
    let 𝔥 : J → Submodule ℝ (LeftInvariantDerivation I G) :=
      fun x ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (K x)).toSubmodule
    ((∑ _x : J, (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ)) -
        ∑ p ∈ C, (Module.finrank ℝ (LeftInvariantDerivation I G ⧸ 𝔥 p.2) : ℤ) ≤
        Module.finrank ℝ (constraintSpace 𝔥 C)) ∧
    ((∑ x : J, (Module.finrank ℝ (LeftInvariantDerivation I G ⧸ 𝔥 x) : ℤ)) -
        ∑ p ∈ C, (Module.finrank ℝ (LeftInvariantDerivation I G ⧸ 𝔥 p.2) : ℤ) ≤
        Module.finrank ℝ ((constraintSpace 𝔥 C).map (piQuotMap 𝔥))) := by
  dsimp only
  have := finiteDimLie (G := G) I
  let 𝔥 : J → Submodule ℝ (LeftInvariantDerivation I G) :=
    fun x ↦ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (K x)).toSubmodule
  exact ⟨finrank_constraintSpace_ge 𝔥 C,
    maxwellbound_subspaces (𝔥 := 𝔥) fun p hp _ hx ↦ hC p hp hx⟩

/-- Theorem `maxwellincLieRk2`: Maxwell-type lower bound on the dimension of the space of
infinitesimal motions of a Lie graph-of-groups realisation `ρ`. -/
theorem maxwellincLieRk2 {V E : Type*} [Fintype V] [Fintype E] {Γ : IncidenceHypergraph V E}
    [Fintype (Incidence Γ)] (ρ : Realisation Γ G) :
    (∑ x : V ⊕ E,
        (Module.finrank ℝ (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl x)) : ℤ)) +
      (∑ i : Incidence Γ,
        (Module.finrank ℝ (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inr i)) : ℤ)) -
      (∑ i : Incidence Γ,
        ((Module.finrank ℝ
            (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inl i.vertex))) : ℤ) +
          Module.finrank ℝ
            (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inr i.edge))))) ≤
      Module.finrank ℝ (lieInfMotionSpace I ρ) := by
  have := finiteDimLie (G := G) I
  exact maxwellinc_subspaces (lieSubalgebraAt_inr_le_vertex I ρ) (lieSubalgebraAt_inr_le_edge I ρ)

/-- Constant-codimension corollary of `maxwellincLieRk2`. -/
theorem maxwellincLie_const_codim {V E : Type*} [Fintype V] [Fintype E]
    {Γ : IncidenceHypergraph V E} [Fintype (Incidence Γ)] (ρ : Realisation Γ G) {k₁ k₂ lam : ℤ}
    (hk₁ : ∀ v : V, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inl v))) : ℤ) = k₁)
    (hk₂ : ∀ e : E, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inr e))) : ℤ) = k₂)
    (hlam : ∀ i : Incidence Γ, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inr i)) : ℤ) = k₁ + k₂ - lam) :
    k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) -
      lam * (Fintype.card (Incidence Γ) : ℤ) ≤ Module.finrank ℝ (lieInfMotionSpace I ρ) := by
  have := finiteDimLie (G := G) I
  exact maxwellinc_const_codim (lieSubalgebraAt_inr_le_vertex I ρ)
    (lieSubalgebraAt_inr_le_edge I ρ) hk₁ hk₂ hlam

/-- Incidence lower bound for infinitesimally rigid constant-codimension Lie realisations. -/
theorem maxwellincLie_rigid_bound {V E : Type*} [Fintype V] [Fintype E]
    {Γ : IncidenceHypergraph V E} [Fintype (Incidence Γ)] {ρ : Realisation Γ G} {k₁ k₂ lam : ℤ}
    (hk₁ : ∀ v : V, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inl v))) : ℤ) = k₁)
    (hk₂ : ∀ e : E, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inl (Sum.inr e))) : ℤ) = k₂)
    (hlam : ∀ i : Incidence Γ, (Module.finrank ℝ
      (LeftInvariantDerivation I G ⧸ lieSubalgebraAt I ρ (Sum.inr i)) : ℤ) = k₁ + k₂ - lam)
    (hrigid : IsInfinitesimallyRigid I ρ) :
    k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) -
      (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ) ≤
      lam * (Fintype.card (Incidence Γ) : ℤ) := by
  have := finiteDimLie (G := G) I
  exact maxwellinc_rigid_bound (lieSubalgebraAt_inr_le_vertex I ρ)
    (lieSubalgebraAt_inr_le_edge I ρ) hk₁ hk₂ hlam hrigid

/-- Theorem `sparsity` for Lie graph-of-groups realisations. -/
theorem sparsity {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {Γ : IncidenceHypergraph V E} [Fintype (Incidence Γ)] {ρ : Realisation Γ G} {k₁ k₂ lam : ℤ}
    (hdimV : ∀ v : V, (Module.finrank ℝ (lieSubalgebraAt I ρ (Sum.inl (Sum.inl v))) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ) - k₁)
    (hdimE : ∀ e : E, (Module.finrank ℝ (lieSubalgebraAt I ρ (Sum.inl (Sum.inr e))) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ) - k₂)
    (hdimI : ∀ i : Incidence Γ, (Module.finrank ℝ (lieSubalgebraAt I ρ (Sum.inr i)) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ) - k₁ - k₂ + lam)
    (hrigid : IsInfinitesimallyRigid I ρ)
    (htight : lam * (Fintype.card (Incidence Γ) : ℤ) =
      k₁ * (Fintype.card V : ℤ) + k₂ * (Fintype.card E : ℤ) -
        (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ))
    (I' : Finset (Incidence Γ)) (hbot : (⨅ i ∈ I', lieSubalgebraAt I ρ (Sum.inr i)) = ⊥) :
    lam * (I'.card : ℤ) ≤
      k₁ * ((I'.image Incidence.vertex).card : ℤ) + k₂ * ((I'.image Incidence.edge).card : ℤ) -
        (Module.finrank ℝ (LeftInvariantDerivation I G) : ℤ) := by
  have := finiteDimLie (G := G) I
  exact sparsity_subspaces (lieSubalgebraAt_inr_le_vertex I ρ)
    (lieSubalgebraAt_inr_le_edge I ρ) hdimV hdimE hdimI hrigid htight I' hbot

end LieTheorems

end

end LieInfinitesimalRigidity

end Papers.arxiv_2305_07588

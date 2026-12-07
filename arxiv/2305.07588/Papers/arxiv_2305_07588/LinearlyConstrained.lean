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

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2305_07588.Defs
public import Papers.arxiv_2305_07588.EuclideanLieGroup
public import Papers.arxiv_2305_07588.LieRigidity
public import TauCeti.Geometry.Lie.Subgroup.Differential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Linearly Constrained Bar-Joint Frameworks

Formalizes Section 4.4 (`sec:linearcons`) of Vermant and Stokes (`arXiv:2305.07588v3`) under
standard Lean axioms:

* `specialEuclideanSubgroup` ($SE(d) \le E(d)$), `affineSubspaceStab`, and
  `specialAffineSubspaceStab` ($H_L = \{g \in SE(d) \mid g \cdot L = L\}$), together with
  closedness and the Lie algebra characterization
  `mem_lieSubalgebra_specialAffineSubspaceStab_iff`.
* `finrank_quot_constrainedVertexLieSubalgebra`: exact quotient dimension
  $\dim(\mathfrak{h}_L / (\mathfrak{g}_p \cap \mathfrak{h}_L)) = \dim(L)$ for $p \in L$.
* `constrainedBarJointRealisation`, `constrainedPreMotionSpace` ($A_{\mathrm{cons}}$), and
  `constrainedInfMotionSpace` ($\pi(A_{\mathrm{cons}})$).
* `constrainedMaxwellBoundLie`: general Maxwell-type lower bound for constrained infinitesimal
  motions with vertex constraint subgroups $H_v \le E(d)$.
* `linearlyConstrained_maxwell_bound_expanded` and `linearlyConstrained_maxwell_bound`: the
  linearly constrained bar-joint Maxwell bound
  $\sum_{v \in V} \dim(L_v) - |E| \le \dim(\pi(A_{\mathrm{cons}}))$.

## Formalization Notes

None.
-/

public section

open Manifold Matrix TauCeti.Lie
open scoped ContDiff InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Operator MatrixGroups Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_2305_07588

private noncomputable def scEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem scEntryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    scEntryCLM i j M = M i j := congrFun (LinearMap.coe_toContinuousLinearMap' _) M

section LinearlyConstrainedFrameworks

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The special Euclidean subgroup $SE(d) = \{g \in E(d) \mid \det(\mathrm{rotPart}\, g) = 1\}$. -/
def specialEuclideanSubgroup (d : ℕ) : Subgroup (HomogeneousEuclideanGroup d) where
  carrier := { g : HomogeneousEuclideanGroup d |
    (HomogeneousEuclideanGroup.rotPart d g : Matrix (Fin d) (Fin d) ℝ).det = 1 }
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (HomogeneousEuclideanGroup.rotPart d (g₁ * g₂) : Matrix (Fin d) (Fin d) ℝ).det = 1
    rw [map_mul, Submonoid.coe_mul, Matrix.det_mul, h₁, h₂, mul_one]
  inv_mem' {g} hg := by
    change (HomogeneousEuclideanGroup.rotPart d g⁻¹ : Matrix (Fin d) (Fin d) ℝ).det = 1
    have hmul : (HomogeneousEuclideanGroup.rotPart d g : Matrix (Fin d) (Fin d) ℝ).det *
        (HomogeneousEuclideanGroup.rotPart d g⁻¹ : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
      rw [← Matrix.det_mul, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        Submonoid.coe_one, Matrix.det_one]
    rw [hg, one_mul] at hmul; exact hmul

@[simp] theorem mem_specialEuclideanSubgroup_iff {d : ℕ} {g : HomogeneousEuclideanGroup d} :
    g ∈ specialEuclideanSubgroup d ↔
      (HomogeneousEuclideanGroup.rotPart d g : Matrix (Fin d) (Fin d) ℝ).det = 1 := by rfl

theorem isClosed_specialEuclideanSubgroup (d : ℕ) :
    IsClosed (specialEuclideanSubgroup d : Set (HomogeneousEuclideanGroup d)) := by
  have hdet : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.det) := by
    have hfun : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.det) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, scEntryCLM (σ i) i M := by
      funext M; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [scEntryCLM_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ (scEntryCLM (σ i) i).continuous)
  exact isClosed_eq
    (hdet.comp (continuous_subtype_val.comp (HomogeneousEuclideanGroup.continuous_rotPart d)))
    continuous_const

/-- The full Euclidean stabilizer $\{g \in E(d) \mid g \cdot L = L\}$ of an affine subspace $L$. -/
def affineSubspaceStab {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Subgroup (HomogeneousEuclideanGroup d) where
  carrier := { g : HomogeneousEuclideanGroup d | ∀ x : EuclideanSpace ℝ (Fin d), x ∈ L ↔ g • x ∈ L }
  one_mem' x := by simp
  mul_mem' {g₁ g₂} h₁ h₂ x := by rw [mul_smul, ← h₁ (g₂ • x), ← h₂ x]
  inv_mem' {g} hg x := by
    have h := hg (g⁻¹ • x); rw [smul_inv_smul] at h; exact h.symm

@[simp] theorem mem_affineSubspaceStab_iff {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {g : HomogeneousEuclideanGroup d} :
    g ∈ affineSubspaceStab L ↔ ∀ x : EuclideanSpace ℝ (Fin d), x ∈ L ↔ g • x ∈ L := by rfl

/-- The special Euclidean stabilizer $H_L = \{g \in SE(d) \mid g \cdot L = L\}$ of an affine
subspace $L \subseteq \mathbb{R}^d$. -/
def specialAffineSubspaceStab {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Subgroup (HomogeneousEuclideanGroup d) :=
  specialEuclideanSubgroup d ⊓ affineSubspaceStab L

theorem specialAffineSubspaceStab_def {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    specialAffineSubspaceStab L = specialEuclideanSubgroup d ⊓ affineSubspaceStab L := by rfl

@[simp] theorem mem_specialAffineSubspaceStab_iff {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {g : HomogeneousEuclideanGroup d} :
    g ∈ specialAffineSubspaceStab L ↔
      g ∈ specialEuclideanSubgroup d ∧ ∀ x : EuclideanSpace ℝ (Fin d), x ∈ L ↔ g • x ∈ L := by rfl

/-- `affineSubspaceStab L` is closed in `HomogeneousEuclideanGroup d`. -/
theorem isClosed_affineSubspaceStab {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    IsClosed (affineSubspaceStab L : Set (HomogeneousEuclideanGroup d)) := by
  have hLcl : IsClosed (L : Set (EuclideanSpace ℝ (Fin d))) := by
    rcases Set.eq_empty_or_nonempty (L : Set (EuclideanSpace ℝ (Fin d))) with h | ⟨p₀, hp₀⟩
    · rw [h]; exact isClosed_empty
    · have heq : (L : Set (EuclideanSpace ℝ (Fin d))) =
          (fun x : EuclideanSpace ℝ (Fin d) ↦ x - p₀) ⁻¹'
            (L.direction : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x; simp only [Set.mem_preimage, SetLike.mem_coe]
        exact ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hp₀, fun hd ↦ by
          simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hd hp₀⟩
      rw [heq]
      exact L.direction.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have hset : (affineSubspaceStab L : Set (HomogeneousEuclideanGroup d)) =
      (⋂ x : L, { g : HomogeneousEuclideanGroup d | g • (x : EuclideanSpace ℝ (Fin d)) ∈ L }) ∩
      (⋂ x : L,
        { g : HomogeneousEuclideanGroup d | g⁻¹ • (x : EuclideanSpace ℝ (Fin d)) ∈ L }) := by
    ext g; simp only [SetLike.mem_coe, mem_affineSubspaceStab_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ ⟨fun x ↦ (hg x.1).mp x.2, fun x ↦ ?_⟩, fun ⟨h1, h2⟩ x ↦
      ⟨fun hx ↦ h1 ⟨x, hx⟩, fun hgx ↦ by simpa using h2 ⟨g • x, hgx⟩⟩⟩
    have h := (hg (g⁻¹ • x.1)).mpr (by simp); exact h
  rw [hset]
  exact (isClosed_iInter fun x ↦ hLcl.preimage (continuous_id.smul continuous_const)).inter
    (isClosed_iInter fun x ↦ hLcl.preimage (continuous_inv.smul continuous_const))

/-- $H_L = \{g \in SE(d) \mid g \cdot L = L\}$ is a closed Lie subgroup of $E(d)$. -/
theorem isClosed_specialAffineSubspaceStab {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    IsClosed (specialAffineSubspaceStab L : Set (HomogeneousEuclideanGroup d)) :=
  (isClosed_specialEuclideanSubgroup d).inter (isClosed_affineSubspaceStab L)

/-- Every element of $\mathfrak{e}(d)$ exponentiates into $SE(d)$ (so $\mathrm{Lie}(SE(d)) =
\mathfrak{e}(d)$). -/
theorem mem_lieSubalgebra_specialEuclideanSubgroup {d : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (specialEuclideanSubgroup d) := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_specialEuclideanSubgroup d)]
  intro t
  let eUnits := unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  set embX := (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup X
  set A := eUnits embX.1
  have hmemA : eUnits.symm A ∈
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d) := by
    rw [show eUnits.symm A = embX.1 from eUnits.symm_apply_apply _]
    exact embX.2
  have hAB := (mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff A).mp hmemA
  have hcoe := (homogeneousEuclideanEmbeddedData d).coe_lieExp_smul X t
  rw [EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
  have hA : unitsLieAlgebraEquiv ((homogeneousEuclideanEmbeddedData d).lieMapSubtypeVal X) = A := by
    rw [← (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup_apply X]
    exact (unitsLieAlgebraLieEquiv_apply _).symm
  rw [hA] at hcoe
  have hrot : (HomogeneousEuclideanGroup.rotPart d
      (lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X)) : Matrix (Fin d) (Fin d) ℝ) =
      NormedSpace.exp (t • topLeftBlock A) := by
    have htl := congrArg topLeftBlock hcoe
    have hbot : ∀ j : Fin (d + 1), (t • A) (Fin.last d) j = 0 := fun j ↦ by simp [hAB.2 j]
    have hexp_tl :
        topLeftBlock (NormedSpace.exp (t • A)) = NormedSpace.exp (t • topLeftBlock A) := by
      have hL : ∀ i j : Fin d, NormedSpace.exp (t • A) i.castSucc j.castSucc =
          NormedSpace.exp (t • topLeftBlock A) i j := fun i j ↦ by
        have hpow : ∀ k : ℕ, ((t • A) ^ k) i.castSucc j.castSucc =
            ((t • topLeftBlock A) ^ k) i j := fun k ↦ by
          induction k generalizing i j with
          | zero => simp [Matrix.one_apply, Fin.castSucc_inj]
          | succ m ih =>
            rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
              hbot j.castSucc, mul_zero, add_zero]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [ih i r]; simp [topLeftBlock_apply]
        have h1 := (scEntryCLM i.castSucc j.castSucc).hasSum
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
        have h2 := (scEntryCLM i j).hasSum
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • topLeftBlock A))
        rw [scEntryCLM_apply] at h1 h2
        refine h1.unique (h2.congr_fun fun k ↦ ?_)
        simp only [scEntryCLM_apply, Matrix.smul_apply, smul_eq_mul]; rw [hpow k]
      ext i j; rw [topLeftBlock_apply]; exact hL i j
    rw [hexp_tl] at htl
    set g : HomogeneousEuclideanGroup d := lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X)
    have htoGL : HomogeneousEuclideanGroup.toGL d g = g.1 :=
      (DFunLike.congr_fun (HomogeneousEuclideanGroup.toGL_def d) g).trans
        (Subgroup.subtype_apply g)
    rw [HomogeneousEuclideanGroup.rotPart_val, htoGL]
    exact htl
  rw [mem_specialEuclideanSubgroup_iff, hrot]
  exact Matrix.det_exp_eq_one_of_transpose_eq_neg (t • topLeftBlock A) (by
    rw [Matrix.transpose_smul, hAB.1, smul_neg])

private noncomputable def embeddedInfinitesimalEquiv (d : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d) ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)) :=
  (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup.toLinearEquiv.trans
    (euclideanLieAlgebraEquiv d)

private theorem embeddedInfinitesimalEquiv_apply {d : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    embeddedInfinitesimalEquiv d X =
      euclideanLieAlgebraEquiv d
        ((homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup X) := rfl

private theorem mem_lieSubalgebra_specialAffineSubspaceStab_iff_embedded {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (specialAffineSubspaceStab L) ↔
      ∀ x ∈ L, (embeddedInfinitesimalEquiv d X).1 x ∈ L.direction := by
  have hinf := TauCeti.Lie.lieSubalgebraOfSubgroup_inf (I := 𝓘(ℝ, EuclideanLieModel d))
    (isClosed_specialEuclideanSubgroup d) (isClosed_affineSubspaceStab L)
  rw [specialAffineSubspaceStab_def, hinf, LieSubalgebra.mem_inf,
    and_iff_right (mem_lieSubalgebra_specialEuclideanSubgroup X),
    mem_lieSubalgebraOfSubgroup (isClosed_affineSubspaceStab L)]
  let eUnits := unitsLieAlgebraLieEquiv (R := Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  set embX := (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup X
  set A := eUnits embX.1
  have hmemA : eUnits.symm A ∈
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d) := by
    rw [show eUnits.symm A = embX.1 from eUnits.symm_apply_apply _]
    exact embX.2
  have hbot := ((mem_lieSubalgebraOfSubgroup_homogeneousEuclideanSubgroup_iff A).mp hmemA).2
  have hexp : ∀ t : ℝ, (HomogeneousEuclideanGroup.toGL d
      (lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X)) :
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = NormedSpace.exp (t • A) := fun t ↦ by
    have hcoe := (homogeneousEuclideanEmbeddedData d).coe_lieExp_smul X t
    rw [EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
    have hA : unitsLieAlgebraEquiv ((homogeneousEuclideanEmbeddedData d).lieMapSubtypeVal X) = A :=
      by rw [← (homogeneousEuclideanEmbeddedData d).lieEquivLieSubalgebraOfSubgroup_apply X]
         exact (unitsLieAlgebraLieEquiv_apply _).symm
    rw [hA] at hcoe
    set g : HomogeneousEuclideanGroup d := lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X)
    have htoGL : HomogeneousEuclideanGroup.toGL d g = g.1 :=
      (DFunLike.congr_fun (HomogeneousEuclideanGroup.toGL_def d) g).trans
        (Subgroup.subtype_apply g)
    rw [htoGL]
    exact hcoe
  have hA_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      A *ᵥ Fin.snoc x.ofLp 1 =
        Fin.snoc ((embeddedInfinitesimalEquiv d X).1 x).ofLp 0 :=
    fun x ↦ by
      ext i; refine Fin.lastCases (by simp [Matrix.mulVec, dotProduct, hbot]) (fun i' ↦ ?_) i
      rw [embeddedInfinitesimalEquiv_apply, euclideanLieAlgebraEquiv_apply_apply, Fin.snoc_castSucc]
      change (A *ᵥ Fin.snoc x.ofLp 1) i'.castSucc =
        (WithLp.toLp 2 (topLeftBlock A *ᵥ x.ofLp) + topRightVec A) i'
      simp [PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  constructor
  · intro hstab x hx
    rw [← Submodule.orthogonal_orthogonal L.direction]
    intro u hu
    have hconst : (fun t : ℝ ↦
        ⟪u, WithLp.toLp 2 (fun i : Fin d ↦
          (NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) - x⟫_ℝ) = fun _ ↦ 0 := by
      funext t
      have ht : lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X) • x ∈ L :=
        ((mem_affineSubspaceStab_iff.mp (hstab t)) x).mp hx
      have hvec : WithLp.toLp 2 (fun i : Fin d ↦
          (NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
          lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X) • x := by
        ext i; rw [← hexp t, HomogeneousEuclideanGroup.toGL_mulVec_snoc_one]; simp
      rw [hvec, real_inner_comm]
      exact hu _ (AffineSubspace.vsub_mem_direction ht hx)
    let φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦
            ⟪u, WithLp.toLp 2 (fun i : Fin d ↦ (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc)⟫_ℝ
          map_add' := fun M₁ M₂ ↦ by
            have : WithLp.toLp 2 (fun i : Fin d ↦ ((M₁ + M₂) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
                WithLp.toLp 2 (fun i : Fin d ↦ (M₁ *ᵥ Fin.snoc x.ofLp 1) i.castSucc) +
                WithLp.toLp 2 (fun i : Fin d ↦ (M₂ *ᵥ Fin.snoc x.ofLp 1) i.castSucc) := by
              ext i; simp [Matrix.add_mulVec]
            rw [this, inner_add_right]
          map_smul' := fun c M ↦ by
            have : WithLp.toLp 2 (fun i : Fin d ↦ ((c • M) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
                c • WithLp.toLp 2 (fun i : Fin d ↦ (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc) := by
              ext i; simp [Matrix.smul_mulVec]
            rw [this, inner_smul_right]; rfl }
    have hφ : ∀ M, φ M =
        ⟪u, WithLp.toLp 2 (fun i : Fin d ↦ (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc)⟫_ℝ :=
      fun M ↦ congrFun (LinearMap.coe_toContinuousLinearMap' _) M
    have hd1 : HasDerivAt (fun t : ℝ ↦
        ⟪u, WithLp.toLp 2 (fun i : Fin d ↦
          (NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) - x⟫_ℝ)
        ⟪u, (embeddedInfinitesimalEquiv d X).1 x⟫_ℝ 0 := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      have h2 := (φ.hasFDerivAt.comp_hasDerivAt 0 h1).sub (hasDerivAt_const 0 ⟪u, x⟫_ℝ)
      have hfun : (fun t : ℝ ↦
          ⟪u, WithLp.toLp 2 (fun i : Fin d ↦
            (NormedSpace.exp (t • A) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) - x⟫_ℝ) =
          (φ ∘ fun t : ℝ ↦ NormedSpace.exp (t • A)) - fun _ : ℝ ↦ ⟪u, x⟫_ℝ := by
        funext t; simp only [Pi.sub_apply, Function.comp_def, hφ, inner_sub_right]
      have hAeq : φ A - 0 = ⟪u, (embeddedInfinitesimalEquiv d X).1 x⟫_ℝ := by
        rw [sub_zero, hφ]
        congr 1; ext i; rw [hA_eval x]; simp
      rw [hfun, ← hAeq]; exact h2
    exact hd1.unique (hconst.symm ▸ hasDerivAt_const 0 (0 : ℝ))
  · intro hdir t
    have hfwd : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin d)), x ∈ L →
        lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (s • X) • x ∈ L := fun s x hx ↦ by
      have htl : ∀ v ∈ L.direction,
          WithLp.toLp 2 (topLeftBlock A *ᵥ v.ofLp) ∈ L.direction := fun v hv ↦ by
        have hxv : v +ᵥ x ∈ L := AffineSubspace.vadd_mem_of_mem_direction hv hx
        have hdiff := L.direction.sub_mem (hdir (v +ᵥ x) hxv) (hdir x hx)
        have hlin : (embeddedInfinitesimalEquiv d X).1 (v +ᵥ x) -
            (embeddedInfinitesimalEquiv d X).1 x =
            WithLp.toLp 2 (topLeftBlock A *ᵥ v.ofLp) := by
          ext i
          rw [embeddedInfinitesimalEquiv_apply, euclideanLieAlgebraEquiv_apply_apply,
            euclideanLieAlgebraEquiv_apply_apply]
          simp [A, eUnits, embX, vadd_eq_add, Matrix.mulVec_add]
        rwa [← hlin]
      have hpow : ∀ k : ℕ, 1 ≤ k →
          WithLp.toLp 2 (fun i : Fin d ↦ (((s • A) ^ k) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) ∈
            L.direction := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        clear hk
        induction m with
        | zero =>
          have heq :
              WithLp.toLp 2 (fun i : Fin d ↦ (((s • A) ^ 1) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
              s • (embeddedInfinitesimalEquiv d X).1 x := by
            ext i; rw [pow_one, Matrix.smul_mulVec, hA_eval x]; simp
          rw [heq]; exact L.direction.smul_mem s (hdir x hx)
        | succ m ih =>
          have hstep : WithLp.toLp 2 (fun i : Fin d ↦
                (((s • A) ^ (m + 1 + 1)) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
              s • WithLp.toLp 2 (topLeftBlock A *ᵥ
                (WithLp.toLp 2 (fun i : Fin d ↦
                  (((s • A) ^ (m + 1)) *ᵥ Fin.snoc x.ofLp 1) i.castSucc)).ofLp) := by
            have hlast0 : (((s • A) ^ (m + 1)) *ᵥ Fin.snoc x.ofLp 1) (Fin.last d) = 0 := by
              rw [pow_succ', ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, hbot]
            ext i
            rw [pow_succ', ← Matrix.mulVec_mulVec]
            change ((s • A) *ᵥ ((s • A) ^ (m + 1) *ᵥ Fin.snoc x.ofLp 1)) i.castSucc =
              s * (topLeftBlock A *ᵥ fun j : Fin d ↦
                (((s • A) ^ (m + 1)) *ᵥ Fin.snoc x.ofLp 1) j.castSucc) i
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast0, mul_zero, add_zero,
              Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [Matrix.smul_apply, smul_eq_mul, topLeftBlock_apply]; ring
          rw [hstep]; exact L.direction.smul_mem s (htl _ ih)
      have hmem_dir : lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (s • X) • x - x ∈ L.direction := by
        rw [← Submodule.orthogonal_orthogonal L.direction]
        intro u hu
        let φ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun M ↦ ⟪u, WithLp.toLp 2 (fun i : Fin d ↦
                (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc)⟫_ℝ
              map_add' := fun M₁ M₂ ↦ by
                have : WithLp.toLp 2 (fun i : Fin d ↦ ((M₁ + M₂) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
                    WithLp.toLp 2 (fun i : Fin d ↦ (M₁ *ᵥ Fin.snoc x.ofLp 1) i.castSucc) +
                    WithLp.toLp 2 (fun i : Fin d ↦ (M₂ *ᵥ Fin.snoc x.ofLp 1) i.castSucc) := by
                  ext i; simp [Matrix.add_mulVec]
                rw [this, inner_add_right]
              map_smul' := fun c M ↦ by
                have : WithLp.toLp 2 (fun i : Fin d ↦ ((c • M) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
                    c • WithLp.toLp 2 (fun i : Fin d ↦ (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc) := by
                  ext i; simp [Matrix.smul_mulVec]
                rw [this, inner_smul_right]; rfl }
        have hφ : ∀ M, φ M = ⟪u, WithLp.toLp 2 (fun i : Fin d ↦
            (M *ᵥ Fin.snoc x.ofLp 1) i.castSucc)⟫_ℝ :=
          fun M ↦ congrFun (LinearMap.coe_toContinuousLinearMap' _) M
        have hL := φ.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A))
        have h0 : HasSum (fun k : ℕ ↦ φ ((k.factorial : ℝ)⁻¹ • (s • A) ^ k)) ⟪u, x⟫_ℝ := by
          convert hasSum_single (f := fun k : ℕ ↦ φ ((k.factorial : ℝ)⁻¹ • (s • A) ^ k)) 0
            fun k hk ↦ ?_ using 1
          · rw [hφ]; simp
          · rw [map_smul, hφ, real_inner_comm, hu _ (hpow k (Nat.pos_of_ne_zero hk)), smul_zero]
        have heq := hL.unique h0
        have hvec : WithLp.toLp 2 (fun i : Fin d ↦
            (NormedSpace.exp (s • A) *ᵥ Fin.snoc x.ofLp 1) i.castSucc) =
            lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (s • X) • x := by
          ext i; rw [← hexp s, HomogeneousEuclideanGroup.toGL_mulVec_snoc_one]; simp
        rw [hφ, hvec] at heq
        rw [inner_sub_right, heq, sub_self]
      simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hx
    intro x
    refine ⟨fun hx ↦ hfwd t x hx, fun hgx ↦ ?_⟩
    have hback := hfwd (-t) (lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X) • x) hgx
    have hinv : lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) ((-t) • X) *
        lieExp (I := 𝓘(ℝ, EuclideanLieModel d)) (t • X) = 1 := by
      have hneg : (-t) • X = -(t • X) := neg_smul t X
      rw [hneg, lieExp_neg, inv_mul_cancel]
    rwa [← mul_smul, hinv, one_smul] at hback

private theorem exists_scalar_of_zero_locus_iff {d : ℕ}
    (Ψ : (EuclideanGeometry.skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      (EuclideanGeometry.skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)))
    (hΨ : ∀ A b (x : EuclideanSpace ℝ (Fin d)),
      (Ψ (A, b)).1.1 x + (Ψ (A, b)).2 = 0 ↔ A.1 x + b = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ A b (x : EuclideanSpace ℝ (Fin d)),
      (Ψ (A, b)).1.1 x + (Ψ (A, b)).2 = c • (A.1 x + b) := by
  let V := EuclideanSpace ℝ (Fin d)
  let S := EuclideanGeometry.skewSymmetricLinearSubmodule V
  let P : S →ₗ[ℝ] S := (LinearMap.fst ℝ S V).comp (Ψ.toLinearMap.comp (LinearMap.inl ℝ S V))
  let Q : S →ₗ[ℝ] V := (LinearMap.snd ℝ S V).comp (Ψ.toLinearMap.comp (LinearMap.inl ℝ S V))
  let R : V →ₗ[ℝ] S := (LinearMap.fst ℝ S V).comp (Ψ.toLinearMap.comp (LinearMap.inr ℝ S V))
  let T : V →ₗ[ℝ] V := (LinearMap.snd ℝ S V).comp (Ψ.toLinearMap.comp (LinearMap.inr ℝ S V))
  have hsplit : ∀ A b, Ψ (A, b) = (P A + R b, Q A + T b) := fun A b ↦ by
    have h := Ψ.map_add (A, (0 : V)) ((0 : S), b)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h
    exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hQ : ∀ A : S, Q A = 0 := fun A ↦ by
    have h := (hΨ A 0 0).mpr (by simp)
    simpa [hsplit] using h
  have hstep : ∀ (A : S) (x : V), (P A).1 x = (R (A.1 x)).1 x + T (A.1 x) := fun A x ↦ by
    have h := (hΨ A (-(A.1 x)) x).mpr (by simp)
    rw [hsplit, hQ A, zero_add, map_neg, map_neg] at h
    change (P A).1 x + -((R (A.1 x)).1 x) + -(T (A.1 x)) = 0 at h
    calc (P A).1 x = (P A).1 x + -((R (A.1 x)).1 x) + -(T (A.1 x)) +
          ((R (A.1 x)).1 x + T (A.1 x)) := by abel
      _ = (R (A.1 x)).1 x + T (A.1 x) := by rw [h, zero_add]
  have hR_vanish : ∀ (A : S) (x : V), (R (A.1 x)).1 x = 0 := fun A x ↦ by
    have h1 := hstep A x
    have h2 := hstep A ((2 : ℝ) • x)
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower] at h2
    have h4 : (2 : ℝ) • ((R (A.1 x)).1 x + T (A.1 x)) =
        (2 : ℝ) • ((2 : ℝ) • (R (A.1 x)).1 x) + (2 : ℝ) • T (A.1 x) := by
      rw [← h1]; exact h2
    rw [smul_add, smul_smul] at h4
    have hdiff : ((2 : ℝ) * 2 - 2) • (R (A.1 x)).1 x = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_right_cancel h4).symm
    norm_num at hdiff
    exact hdiff
  have hP_eq : ∀ (A : S) (x : V), (P A).1 x = T (A.1 x) := fun A x ↦ by
    rw [hstep A x, hR_vanish A x, zero_add]
  let mkSkew : V → V → S := fun u v ↦
    ⟨{ toFun := fun w ↦ ⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v
       map_add' := fun w₁ w₂ ↦ by simp only [inner_add_right, add_smul]; abel
       map_smul' := fun r w ↦ by
         simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] },
      (EuclideanGeometry.mem_skewSymmetricLinearSubmodule_iff).mpr
        ((EuclideanGeometry.isSkewSymmetricLinearMap_iff).mpr fun a b ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [real_inner_comm b u, real_inner_comm b v, real_inner_comm a u, real_inner_comm a v]
          ring)⟩
  have hR_zero : ∀ b : V, R b = 0 := fun b ↦ by
    by_cases hb : b = 0
    · rw [hb, map_zero]
    have hnormb : ⟪b, b⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    have hR_orth : ∀ x : V, ⟪x, b⟫_ℝ = 0 → (R b).1 x = 0 := fun x hxb ↦ by
      by_cases hx : x = 0
      · rw [hx, map_zero]
      have hnormx : ⟪x, x⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      let A : S := (⟪x, x⟫_ℝ)⁻¹ • mkSkew b x
      have hAx : A.1 x = b := by
        change (⟪x, x⟫_ℝ)⁻¹ • (⟪x, x⟫_ℝ • b - ⟪b, x⟫_ℝ • x) = b
        rw [real_inner_comm x b, hxb, zero_smul, sub_zero, inv_smul_smul₀ hnormx]
      have h0 := hR_vanish A x
      rwa [hAx] at h0
    have hR_b : (R b).1 b = 0 := by
      apply ext_inner_right ℝ
      intro u
      rw [inner_zero_left]
      set α := ⟪u, b⟫_ℝ / ⟪b, b⟫_ℝ
      set x := u - α • b
      have hxb : ⟪x, b⟫_ℝ = 0 := by
        simp only [x, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          div_mul_cancel₀ _ hnormb, sub_self]
      have hu : u = x + α • b := by simp [x]
      have hskew := (EuclideanGeometry.isSkewSymmetricLinearMap_iff.mp
        (EuclideanGeometry.mem_skewSymmetricLinearSubmodule_iff.mp (R b).2))
      have h1 : ⟪(R b).1 b, x⟫_ℝ = 0 := by
        have h := hskew b x; rw [hR_orth x hxb, inner_zero_right, add_zero] at h; exact h
      have h2 : ⟪(R b).1 b, b⟫_ℝ = 0 :=
        (EuclideanGeometry.mem_skewSymmetricLinearSubmodule_iff.mp (R b).2).inner_self_eq_zero b
      rw [hu, inner_add_right, inner_smul_right, h1, h2, mul_zero, add_zero]
    ext u
    set α := ⟪u, b⟫_ℝ / ⟪b, b⟫_ℝ
    set x := u - α • b
    have hxb : ⟪x, b⟫_ℝ = 0 := by
      simp only [x, α, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        div_mul_cancel₀ _ hnormb, sub_self]
    have hu : u = x + α • b := by simp [x]
    rw [hu, map_add, map_smul, hR_orth x hxb, hR_b, smul_zero, add_zero]; rfl
  have hT_orth : ∀ u v : V, ⟪u, v⟫_ℝ = 0 → ⟪T u, v⟫_ℝ = 0 := fun u v huv ↦ by
    by_cases hv : v = 0
    · rw [hv, inner_zero_right]
    have hnormv : ⟪v, v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hskew := (EuclideanGeometry.mem_skewSymmetricLinearSubmodule_iff.mp
      (P (mkSkew u v)).2).inner_self_eq_zero v
    rw [hP_eq] at hskew
    have hAv : (mkSkew u v).1 v = ⟪v, v⟫_ℝ • u := by
      change ⟪v, v⟫_ℝ • u - ⟪u, v⟫_ℝ • v = ⟪v, v⟫_ℝ • u
      rw [huv, zero_smul, sub_zero]
    rw [hAv, map_smul, inner_smul_left, RCLike.conj_to_real] at hskew
    exact (mul_eq_zero.mp hskew).resolve_left hnormv
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_ne_zero, fun A b x ↦ Subsingleton.elim _ _⟩
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    let e : Fin d → V := fun i ↦ b i
    let i0 : Fin d := ⟨0, hd⟩
    set c : ℝ := ⟪T (e i0), e i0⟫_ℝ
    have he_inner : ∀ i j : Fin d, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦
      orthonormal_iff_ite.mp b.orthonormal i j
    have hTe : ∀ i : Fin d, T (e i) = c • e i := fun i ↦ by
      have hdiag : ⟪T (e i), e i⟫_ℝ = c := by
        by_cases hi : i = i0
        · rw [hi]
        have horth : ⟪e i0 + e i, e i0 - e i⟫_ℝ = 0 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right,
            he_inner i0 i0, he_inner i0 i, he_inner i i0, he_inner i i]
          simp [hi, Ne.symm hi]
        have h0 := hT_orth (e i0 + e i) (e i0 - e i) horth
        rw [map_add, inner_add_left, inner_sub_right, inner_sub_right,
          hT_orth (e i0) (e i) (by simp [he_inner, Ne.symm hi]),
          hT_orth (e i) (e i0) (by simp [he_inner, hi])] at h0
        linarith
      apply ext_inner_right ℝ
      intro w
      have hw : w = ∑ j : Fin d, ⟪e j, w⟫_ℝ • e j := (b.sum_repr' w).symm
      rw [hw, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real, he_inner i j]
      by_cases hji : i = j
      · subst hji; simp [hdiag]
      · simp [hji, hT_orth (e i) (e j) (by simp [he_inner, hji])]
    have hT : ∀ u : V, T u = c • u := fun u ↦ by
      have hu : u = ∑ i : Fin d, ⟪e i, u⟫_ℝ • e i := (b.sum_repr' u).symm
      conv_lhs => rw [hu]
      rw [map_sum]
      conv_rhs => rw [hu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hTe i, smul_comm]
    have hc : c ≠ 0 := by
      intro hc0
      have h0 : Ψ (0, e i0) = 0 := by
        rw [hsplit, map_zero, map_zero, hR_zero, hT, hc0, zero_smul]; simp
      have hne : ((0 : S), e i0) ≠ 0 := fun heq ↦
        b.orthonormal.ne_zero i0 (congrArg Prod.snd heq)
      exact hne (Ψ.injective (by rw [h0, map_zero]))
    refine ⟨c, hc, fun A x0 x ↦ ?_⟩
    rw [hsplit, hQ A, hR_zero x0, add_zero, zero_add, hP_eq A x, hT (A.1 x), hT x0, smul_add]

private theorem exists_const_homogeneousEuclideanInfinitesimalEquiv (d : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ X x,
      (homogeneousEuclideanInfinitesimalEquiv d X).1 x =
        c • (embeddedInfinitesimalEquiv d X).1 x := by
  let e := EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin d))
  let Φ := (embeddedInfinitesimalEquiv d).symm.trans (homogeneousEuclideanInfinitesimalEquiv d)
  let Ψ := e.symm.trans (Φ.trans e)
  have hzero : ∀ X (x : EuclideanSpace ℝ (Fin d)),
      (homogeneousEuclideanInfinitesimalEquiv d X).1 x = 0 ↔
        (embeddedInfinitesimalEquiv d X).1 x = 0 := fun X x ↦ by
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' x ⊥
    have hLstab : affineSubspaceStab L = MulAction.stabilizer (HomogeneousEuclideanGroup d) x := by
      ext g
      simp only [mem_affineSubspaceStab_iff, MulAction.mem_stabilizer_iff]
      have hmem : ∀ y, y ∈ L ↔ y = x := fun y ↦ by
        simp [L, AffineSubspace.mem_mk', Submodule.mem_bot, sub_eq_zero]
      constructor
      · intro hg; exact (hmem _).mp ((hg x).mp ((hmem x).mpr rfl))
      · intro hg y; rw [hmem, hmem]; exact ⟨fun h ↦ by rw [h, hg], fun h ↦ by
          have := congrArg (g⁻¹ • ·) h; rwa [inv_smul_smul, ← hg, inv_smul_smul] at this⟩
    have hmem_iff :
        X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
          (specialAffineSubspaceStab L) ↔
        X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
          (MulAction.stabilizer (HomogeneousEuclideanGroup d) x) := by
      have hinf := TauCeti.Lie.lieSubalgebraOfSubgroup_inf (I := 𝓘(ℝ, EuclideanLieModel d))
        (isClosed_specialEuclideanSubgroup d) (isClosed_affineSubspaceStab L)
      rw [specialAffineSubspaceStab_def, hinf, LieSubalgebra.mem_inf,
        and_iff_right (mem_lieSubalgebra_specialEuclideanSubgroup X), hLstab]
    rw [← mem_lieSubalgebra_stabilizer_iff x X, ← hmem_iff,
      mem_lieSubalgebra_specialAffineSubspaceStab_iff_embedded L X]
    constructor
    · intro h
      have hx : x ∈ L := AffineSubspace.self_mem_mk' x ⊥
      have h0 := h x hx
      simpa [L, AffineSubspace.direction_mk', Submodule.mem_bot] using h0
    · intro h y hy
      have hyx : y = x := by
        simpa [L, AffineSubspace.mem_mk', Submodule.mem_bot, sub_eq_zero] using hy
      rw [hyx, h]
      simp [L, AffineSubspace.direction_mk']
  have hΨ : ∀ A b (x : EuclideanSpace ℝ (Fin d)),
      (Ψ (A, b)).1.1 x + (Ψ (A, b)).2 = 0 ↔ A.1 x + b = 0 := fun A b x ↦ by
    set X := (embeddedInfinitesimalEquiv d).symm (e.symm (A, b))
    have h1 : (Ψ (A, b)).1.1 x + (Ψ (A, b)).2 =
        (homogeneousEuclideanInfinitesimalEquiv d X).1 x := by
      have hev := EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply (Ψ (A, b)) x
      rw [← hev]
      have heq : e.symm (Ψ (A, b)) = homogeneousEuclideanInfinitesimalEquiv d X := by
        simp [Ψ, Φ, X]
      rw [heq]
    have h2 : A.1 x + b = (embeddedInfinitesimalEquiv d X).1 x := by
      have hev := EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply (A, b) x
      rw [← hev, LinearEquiv.apply_symm_apply]
    rw [h1, h2]
    exact hzero X x
  obtain ⟨c, hc, hscale⟩ := exists_scalar_of_zero_locus_iff Ψ hΨ
  refine ⟨c, hc, fun X x ↦ ?_⟩
  set Ab := e (embeddedInfinitesimalEquiv d X)
  have h1 : (Ψ Ab).1.1 x + (Ψ Ab).2 = (homogeneousEuclideanInfinitesimalEquiv d X).1 x := by
    have hev := EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply (Ψ Ab) x
    rw [← hev]
    have heq : e.symm (Ψ Ab) = homogeneousEuclideanInfinitesimalEquiv d X := by
      simp [Ψ, Φ, Ab]
    rw [heq]
  have h2 : Ab.1.1 x + Ab.2 = (embeddedInfinitesimalEquiv d X).1 x := by
    have hev := EuclideanGeometry.infinitesimalRigidMotionLinearEquiv_symm_apply Ab x
    rw [← hev, LinearEquiv.symm_apply_apply]
  rw [← h1, ← h2]
  exact hscale Ab.1 Ab.2 x

/-- Lie algebra characterization of $H_L = \{g \in SE(d) \mid g \cdot L = L\}$:
$X \in \mathfrak{h}_L \iff \forall x \in L,\ X(x) \in L.\mathrm{direction}$. -/
theorem mem_lieSubalgebra_specialAffineSubspaceStab_iff {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (X : LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (specialAffineSubspaceStab L) ↔
      ∀ x ∈ L, (homogeneousEuclideanInfinitesimalEquiv d X).1 x ∈ L.direction := by
  rw [mem_lieSubalgebra_specialAffineSubspaceStab_iff_embedded L X]
  obtain ⟨c, hc, hscale⟩ := exists_const_homogeneousEuclideanInfinitesimalEquiv d
  refine forall₂_congr fun x _ ↦ ?_
  rw [hscale X x, L.direction.smul_mem_iff hc]

/-- Exact quotient dimension: if $p \in L$, then
$\dim(\mathfrak{h}_L / (\mathfrak{g}_p \cap \mathfrak{h}_L)) = \dim(L)$. -/
theorem finrank_quot_constrainedVertexLieSubalgebra {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ L) :
    let 𝔤p := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (MulAction.stabilizer (HomogeneousEuclideanGroup d) p)).toSubmodule
    let 𝔥L := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (specialAffineSubspaceStab L)).toSubmodule
    Module.finrank ℝ (𝔥L ⧸ 𝔤p.comap 𝔥L.subtype) = Module.finrank ℝ L.direction := by
  intro 𝔤p 𝔥L
  let ev : 𝔥L →ₗ[ℝ] L.direction :=
    { toFun := fun X ↦ ⟨(homogeneousEuclideanInfinitesimalEquiv d X.1).1 p,
        (mem_lieSubalgebra_specialAffineSubspaceStab_iff L X.1).mp X.2 p hp⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
  have hker : LinearMap.ker ev = 𝔤p.comap 𝔥L.subtype := by
    ext X
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_stabilizer_iff]
    exact Subtype.ext_iff
  have hsurj : Function.Surjective ev := fun u ↦ by
    let v : EuclideanGeometry.infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d)) :=
      (EuclideanGeometry.infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin d))).symm
        (0, u.1)
    let X := (homogeneousEuclideanInfinitesimalEquiv d).symm v
    have hXeval : ∀ x : EuclideanSpace ℝ (Fin d),
        (homogeneousEuclideanInfinitesimalEquiv d X).1 x = u.1 := fun x ↦ by
      simp [X, v]
    have hXmem : X ∈ 𝔥L :=
      (mem_lieSubalgebra_specialAffineSubspaceStab_iff L X).mpr fun x _ ↦ by
        rw [hXeval x]; exact u.2
    exact ⟨⟨X, hXmem⟩, Subtype.ext (hXeval p)⟩
  rw [← hker, (ev.quotKerEquivOfSurjective hsurj).finrank_eq]

/-- Bar-joint graph-of-groups realisation $\rho_p(\Gamma)$ in `HomogeneousEuclideanGroup d`
for a simple graph $\Gamma$. -/
def constrainedBarJointRealisation {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    Realisation (simpleGraphToIncidenceHypergraph G) (HomogeneousEuclideanGroup d) where
  subgroup
    | Sum.inl v => MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v)
    | Sum.inr e => ⨅ v : { v : V // v ∈ (e : Sym2 V) },
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v.1)

/-- The constrained pre-motion subspace $A_{\mathrm{cons}} \le \mathfrak{g}^{V \sqcup E \sqcup I}$
requiring $v_x \in \mathfrak{h}_v$ at every vertex $v \in V$ and $-v_i + v_x \in \mathfrak{g}_x$
at every incidence $i = v * e$. -/
noncomputable def constrainedPreMotionSpace {V E : Type*} {d : ℕ} {Γ : IncidenceHypergraph V E}
    (ρ : Realisation Γ (HomogeneousEuclideanGroup d))
    (H : V → Subgroup (HomogeneousEuclideanGroup d)) :
    Submodule ℝ (ElemIdx Γ →
      LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) :=
  (⨅ v : V, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (H v)).toSubmodule.comap
      (LinearMap.proj (Sum.inl (Sum.inl v)))) ⊓
    liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) ρ

/-- The space $\pi(A_{\mathrm{cons}})$ of constrained infinitesimal motions. -/
noncomputable def constrainedInfMotionSpace {V E : Type*} {d : ℕ} {Γ : IncidenceHypergraph V E}
    (ρ : Realisation Γ (HomogeneousEuclideanGroup d))
    (H : V → Subgroup (HomogeneousEuclideanGroup d)) :
    Submodule ℝ (∀ x : ElemIdx Γ,
      LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) ρ x) :=
  (constrainedPreMotionSpace ρ H).map (lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) ρ)

private theorem finiteDim_euclideanLieAlgebra (d : ℕ) :
    FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)) := by
  have : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
        (homogeneousEuclideanSubgroup d)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanLieModel d))
  exact Module.Finite.equiv (homogeneousEuclideanLieEquiv d).toLinearEquiv.symm

/-- General Maxwell-type lower bound for constrained infinitesimal motions with vertex constraint
subgroups $H_v \le E(d)$:
$$\sum_{v \in V} \dim(\mathfrak{h}_v / (\mathfrak{g}_v \cap \mathfrak{h}_v)) +
  \sum_{e \in E} \dim(\mathfrak{g} / \mathfrak{g}_e) +
  \sum_{i \in I} \dim(\mathfrak{g} / \mathfrak{g}_i) -
  \sum_{i = v * e \in I} (\dim(\mathfrak{g} / \mathfrak{g}_v) + \dim(\mathfrak{g} / \mathfrak{g}_e))
  \le \dim(\pi(A_{\mathrm{cons}})).$$ -/
theorem constrainedMaxwellBoundLie {V E : Type*} [Fintype V] [Fintype E] {d : ℕ}
    {Γ : IncidenceHypergraph V E} [Fintype (Incidence Γ)]
    (ρ : Realisation Γ (HomogeneousEuclideanGroup d))
    (H : V → Subgroup (HomogeneousEuclideanGroup d)) :
    let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d) (HomogeneousEuclideanGroup d)
    let gAt := lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) ρ
    let hV : V → Submodule ℝ 𝔤 := fun v ↦
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d)) (H v)).toSubmodule
    (∑ v : V, (Module.finrank ℝ (hV v ⧸ (gAt (Sum.inl (Sum.inl v))).comap (hV v).subtype) : ℤ)) +
      (∑ e : E, (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr e))) : ℤ)) +
      (∑ i : Incidence Γ, (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inr i)) : ℤ)) -
      (∑ i : Incidence Γ, ((Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inl i.vertex))) : ℤ) +
        (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr i.edge))) : ℤ))) ≤
      Module.finrank ℝ (constrainedInfMotionSpace ρ H) := by
  classical
  intro 𝔤 gAt hV
  have : FiniteDimensional ℝ 𝔤 := finiteDim_euclideanLieAlgebra d
  let W : Submodule ℝ (ElemIdx Γ → 𝔤) :=
    ⨅ v : V, (hV v).comap (LinearMap.proj (Sum.inl (Sum.inl v)))
  let π := lieInfMotionQuotMap 𝓘(ℝ, EuclideanLieModel d) ρ
  let A := constrainedPreMotionSpace ρ H
  have hAeq : A = W ⊓ liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) ρ := rfl
  let C₁ : Finset (ElemIdx Γ × ElemIdx Γ) :=
    Finset.univ.image (fun i : Incidence Γ ↦ (Sum.inr i, Sum.inl (Sum.inl i.vertex)))
  let C₂ : Finset (ElemIdx Γ × ElemIdx Γ) :=
    Finset.univ.image (fun i : Incidence Γ ↦ (Sum.inr i, Sum.inl (Sum.inr i.edge)))
  let C : Finset (ElemIdx Γ × ElemIdx Γ) := C₁ ∪ C₂
  have hpre_eq : liePreMotionSpace 𝓘(ℝ, EuclideanLieModel d) ρ = constraintSpace gAt C := by
    ext v; simp only [mem_liePreMotionSpace_iff, mem_constraintSpace_iff,
      C, C₁, C₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hv p hp ↦ by rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩; exacts [(hv i).1, (hv i).2],
      fun hv i ↦ ⟨hv _ (Or.inl ⟨i, rfl⟩), hv _ (Or.inr ⟨i, rfl⟩)⟩⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩; cases h
  have hW_mem : ∀ w : ElemIdx Γ → 𝔤, w ∈ W ↔ ∀ v : V, w (Sum.inl (Sum.inl v)) ∈ hV v :=
    fun w ↦ by simp [W]
  have hdimW : (Module.finrank ℝ W : ℤ) =
      (∑ v : V, (Module.finrank ℝ (hV v) : ℤ)) +
      (∑ _e : E, (Module.finrank ℝ 𝔤 : ℤ)) +
      (∑ _i : Incidence Γ, (Module.finrank ℝ 𝔤 : ℤ)) := by
    let subAt : ElemIdx Γ → Submodule ℝ 𝔤 := fun x ↦ match x with
      | Sum.inl (Sum.inl v) => hV v
      | Sum.inl (Sum.inr _) => ⊤
      | Sum.inr _ => ⊤
    have heqW : W ≃ₗ[ℝ] (∀ x : ElemIdx Γ, subAt x) :=
      { toFun := fun w x ↦ ⟨w.1 x, by
          cases x with
          | inl y => cases y with
            | inl v => exact (hW_mem w.1).mp w.2 v
            | inr _ => exact Submodule.mem_top
          | inr _ => exact Submodule.mem_top⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨fun x ↦ (f x).1, (hW_mem _).mpr fun v ↦ (f (Sum.inl (Sum.inl v))).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hnat : Module.finrank ℝ W = ∑ x : ElemIdx Γ, Module.finrank ℝ (subAt x) := by
      rw [heqW.finrank_eq, Module.finrank_pi_fintype]
    have hsum : (∑ x : ElemIdx Γ, (Module.finrank ℝ (subAt x) : ℤ)) =
        (∑ v : V, (Module.finrank ℝ (hV v) : ℤ)) +
        (∑ _e : E, (Module.finrank ℝ 𝔤 : ℤ)) +
        (∑ _i : Incidence Γ, (Module.finrank ℝ 𝔤 : ℤ)) := by
      change (∑ x : (V ⊕ E) ⊕ Incidence Γ, (Module.finrank ℝ (subAt x) : ℤ)) = _
      simp [Fintype.sum_sum_type, subAt, finrank_top]
    rw [← hsum, ← Nat.cast_sum, hnat]
  have hker_iff : ∀ v : ElemIdx Γ → 𝔤, v ∈ LinearMap.ker π ↔ ∀ x : ElemIdx Γ, v x ∈ gAt x :=
    fun v ↦ by
      simp only [LinearMap.mem_ker, π, funext_iff, Pi.zero_apply, lieInfMotionQuotMap_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl
  have hker_le : LinearMap.ker π ⊓ W ≤ A := fun v hv ↦ by
    refine ⟨hv.2, (mem_liePreMotionSpace_iff 𝓘(ℝ, EuclideanLieModel d)).mpr fun i ↦ ?_⟩
    have hmem := (hker_iff v).mp hv.1
    have hle_v : gAt (Sum.inr i) ≤ gAt (Sum.inl (Sum.inl i.vertex)) := by
      simp only [gAt, lieSubalgebraAt_apply, Realisation.subgroupAt_inr, Realisation.subgroupAt_inl]
      exact lieSubalgebraOfSubgroup_mono inf_le_left
    have hle_e : gAt (Sum.inr i) ≤ gAt (Sum.inl (Sum.inr i.edge)) := by
      simp only [gAt, lieSubalgebraAt_apply, Realisation.subgroupAt_inr, Realisation.subgroupAt_inl]
      exact lieSubalgebraOfSubgroup_mono inf_le_right
    exact ⟨(gAt _).add_mem ((gAt _).neg_mem (hle_v (hmem _))) (hmem _),
      (gAt _).add_mem ((gAt _).neg_mem (hle_e (hmem _))) (hmem _)⟩
  have hkerA : LinearMap.ker (π.domRestrict A) =
      (LinearMap.ker π ⊓ W).comap A.subtype := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun h ↦ ⟨h, x.2.1⟩, fun h ↦ h.1⟩
  have hdim_kerA : (Module.finrank ℝ (LinearMap.ker (π.domRestrict A)) : ℤ) =
      (∑ v : V, (Module.finrank ℝ ↥(gAt (Sum.inl (Sum.inl v)) ⊓ hV v) : ℤ)) +
      (∑ e : E, (Module.finrank ℝ (gAt (Sum.inl (Sum.inr e))) : ℤ)) +
      (∑ i : Incidence Γ, (Module.finrank ℝ (gAt (Sum.inr i)) : ℤ)) := by
    have heqK : LinearMap.ker (π.domRestrict A) ≃ₗ[ℝ] ↥(LinearMap.ker π ⊓ W) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.1⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨⟨y.1, hker_le y.2⟩, by rw [hkerA]; exact y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    let subK : ElemIdx Γ → Submodule ℝ 𝔤 := fun x ↦ match x with
      | Sum.inl (Sum.inl v) => gAt (Sum.inl (Sum.inl v)) ⊓ hV v
      | Sum.inl (Sum.inr e) => gAt (Sum.inl (Sum.inr e))
      | Sum.inr i => gAt (Sum.inr i)
    have heqK2 : ↥(LinearMap.ker π ⊓ W) ≃ₗ[ℝ] (∀ x : ElemIdx Γ, subK x) :=
      { toFun := fun y x ↦ ⟨y.1 x, by
          have hy1 : ∀ z, y.1 z ∈ gAt z := (hker_iff y.1).mp y.2.1
          have hy2 : ∀ v : V, y.1 (Sum.inl (Sum.inl v)) ∈ hV v := (hW_mem y.1).mp y.2.2
          cases x with
          | inl z => cases z with
            | inl v => exact ⟨hy1 _, hy2 v⟩
            | inr e => exact hy1 _
          | inr i => exact hy1 _⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨fun x ↦ (f x).1, by
          refine ⟨(hker_iff _).mpr fun x ↦ ?_, (hW_mem _).mpr fun v ↦
            (f (Sum.inl (Sum.inl v))).2.2⟩
          cases x with
          | inl z => cases z with
            | inl v => exact (f (Sum.inl (Sum.inl v))).2.1
            | inr e => exact (f (Sum.inl (Sum.inr e))).2
          | inr i => exact (f (Sum.inr i)).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hnat : Module.finrank ℝ (LinearMap.ker (π.domRestrict A)) =
        ∑ x : ElemIdx Γ, Module.finrank ℝ (subK x) := by
      rw [heqK.finrank_eq, heqK2.finrank_eq, Module.finrank_pi_fintype]
    have hsum : (∑ x : ElemIdx Γ, (Module.finrank ℝ (subK x) : ℤ)) =
        (∑ v : V, (Module.finrank ℝ ↥(gAt (Sum.inl (Sum.inl v)) ⊓ hV v) : ℤ)) +
        (∑ e : E, (Module.finrank ℝ (gAt (Sum.inl (Sum.inr e))) : ℤ)) +
        (∑ i : Incidence Γ, (Module.finrank ℝ (gAt (Sum.inr i)) : ℤ)) := by
      change (∑ x : (V ⊕ E) ⊕ Incidence Γ, (Module.finrank ℝ (subK x) : ℤ)) = _
      simp [Fintype.sum_sum_type, subK]; rfl
    rw [← hsum, ← Nat.cast_sum, hnat]
  have hdimA : (Module.finrank ℝ W : ℤ) -
      (∑ i : Incidence Γ, ((Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inl i.vertex))) : ℤ) +
        (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr i.edge))) : ℤ))) ≤
      Module.finrank ℝ A := by
    have hinf_dim : (Module.finrank ℝ W : ℤ) + (Module.finrank ℝ (constraintSpace gAt C) : ℤ) -
        (Module.finrank ℝ (ElemIdx Γ → 𝔤) : ℤ) ≤ Module.finrank ℝ A := by
      rw [hAeq, hpre_eq]
      have hsup : (Module.finrank ℝ ↥(W ⊔ constraintSpace gAt C) : ℤ) +
          (Module.finrank ℝ ↥(W ⊓ constraintSpace gAt C) : ℤ) =
          (Module.finrank ℝ W : ℤ) + (Module.finrank ℝ (constraintSpace gAt C) : ℤ) := by
        exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W (constraintSpace gAt C)
      have hle : (Module.finrank ℝ ↥(W ⊔ constraintSpace gAt C) : ℤ) ≤
          (Module.finrank ℝ (ElemIdx Γ → 𝔤) : ℤ) := by
        exact_mod_cast Submodule.finrank_le (W ⊔ constraintSpace gAt C)
      linarith
    have hCdim := finrank_constraintSpace_ge gAt C
    have hpi : (Module.finrank ℝ (ElemIdx Γ → 𝔤) : ℤ) =
        ∑ _x : ElemIdx Γ, (Module.finrank ℝ 𝔤 : ℤ) := by
      rw [Module.finrank_pi_fintype (R := ℝ) (M := fun _ : ElemIdx Γ ↦ 𝔤), Nat.cast_sum]
    have hsumC : ∑ p ∈ C, (Module.finrank ℝ (𝔤 ⧸ gAt p.2) : ℤ) =
        ∑ i : Incidence Γ, ((Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inl i.vertex))) : ℤ) +
          (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr i.edge))) : ℤ)) := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl),
        Finset.sum_image (fun a _ b _ h ↦ by cases h; rfl), Finset.sum_add_distrib]
    linarith
  have hrn : (Module.finrank ℝ (constrainedInfMotionSpace ρ H) : ℤ) +
      (Module.finrank ℝ (LinearMap.ker (π.domRestrict A)) : ℤ) = Module.finrank ℝ A := by
    have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict A)
    rw [LinearMap.range_domRestrict] at h; exact_mod_cast h
  have hqv : ∀ v : V,
      (Module.finrank ℝ (hV v ⧸ (gAt (Sum.inl (Sum.inl v))).comap (hV v).subtype) : ℤ) +
        (Module.finrank ℝ ↥(gAt (Sum.inl (Sum.inl v)) ⊓ hV v) : ℤ) =
        Module.finrank ℝ (hV v) := fun v ↦ by
    have h1 := Submodule.finrank_quotient_add_finrank
      ((gAt (Sum.inl (Sum.inl v))).comap (hV v).subtype)
    have h2 : ((gAt (Sum.inl (Sum.inl v))).comap (hV v).subtype) ≃ₗ[ℝ]
        ↥(gAt (Sum.inl (Sum.inl v)) ⊓ hV v) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩, left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [h2.finrank_eq] at h1; exact_mod_cast h1
  have hqe : ∀ e : E, (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr e))) : ℤ) +
      (Module.finrank ℝ (gAt (Sum.inl (Sum.inr e))) : ℤ) = Module.finrank ℝ 𝔤 := fun e ↦ by
    exact_mod_cast Submodule.finrank_quotient_add_finrank (gAt (Sum.inl (Sum.inr e)))
  have hqi : ∀ i : Incidence Γ, (Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inr i)) : ℤ) +
      (Module.finrank ℝ (gAt (Sum.inr i)) : ℤ) = Module.finrank ℝ 𝔤 := fun i ↦ by
    exact_mod_cast Submodule.finrank_quotient_add_finrank (gAt (Sum.inr i))
  have hsv : ∑ v : V,
      ((Module.finrank ℝ (hV v ⧸ (gAt (Sum.inl (Sum.inl v))).comap (hV v).subtype) : ℤ) +
        (Module.finrank ℝ ↥(gAt (Sum.inl (Sum.inl v)) ⊓ hV v) : ℤ)) =
      ∑ v : V, (Module.finrank ℝ (hV v) : ℤ) := Finset.sum_congr rfl fun v _ ↦ hqv v
  have hse : ∑ e : E, ((Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inl (Sum.inr e))) : ℤ) +
      (Module.finrank ℝ (gAt (Sum.inl (Sum.inr e))) : ℤ)) =
      ∑ _e : E, (Module.finrank ℝ 𝔤 : ℤ) := Finset.sum_congr rfl fun e _ ↦ hqe e
  have hsi : ∑ i : Incidence Γ, ((Module.finrank ℝ (𝔤 ⧸ gAt (Sum.inr i)) : ℤ) +
      (Module.finrank ℝ (gAt (Sum.inr i)) : ℤ)) =
      ∑ _i : Incidence Γ, (Module.finrank ℝ 𝔤 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hqi i
  rw [Finset.sum_add_distrib] at hsv hse hsi
  linarith

private theorem finrank_quot_pointStab_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
      (HomogeneousEuclideanGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (MulAction.stabilizer (HomogeneousEuclideanGroup d) x)).toSubmodule) = d := by
  have := finiteDim_euclideanLieAlgebra d
  have hq := Submodule.finrank_quotient_add_finrank
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (MulAction.stabilizer (HomogeneousEuclideanGroup d) x)).toSubmodule
  have hstab : MulAction.stabilizer (HomogeneousEuclideanGroup d) x =
      ⨅ u : Unit, MulAction.stabilizer (HomogeneousEuclideanGroup d) ((fun _ : Unit ↦ x) u) := by
    simp
  have hdimS : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (MulAction.stabilizer (HomogeneousEuclideanGroup d) x)).toSubmodule = d.choose 2 := by
    rw [hstab]
    change Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (⨅ _ : Unit, MulAction.stabilizer (HomogeneousEuclideanGroup d) x)) = _
    have h := finrank_lieSubalgebra_iInf_stabilizer (fun _ : Unit ↦ x)
    have hdir : (affineSpan ℝ (Set.range (fun _ : Unit ↦ x))).direction = ⊥ := by
      rw [Set.range_const, direction_affineSpan, vectorSpan_singleton]
    rw [hdir, finrank_bot, Nat.sub_zero] at h; exact h
  rw [finrank_homogeneousEuclideanLieAlgebra d, hdimS] at hq
  have hch : (d + 1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

private theorem finrank_quot_pairStab_eq {d : ℕ} (hd : 1 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)} (hne : x ≠ y) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
      (HomogeneousEuclideanGroup d) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
        (MulAction.stabilizer (HomogeneousEuclideanGroup d) x ⊓
         MulAction.stabilizer (HomogeneousEuclideanGroup d) y)).toSubmodule) = 2 * d - 1 := by
  have := finiteDim_euclideanLieAlgebra d
  have hq := Submodule.finrank_quotient_add_finrank
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (MulAction.stabilizer (HomogeneousEuclideanGroup d) x ⊓
       MulAction.stabilizer (HomogeneousEuclideanGroup d) y)).toSubmodule
  let f : Bool → EuclideanSpace ℝ (Fin d) := fun b ↦ if b then x else y
  have hinf : MulAction.stabilizer (HomogeneousEuclideanGroup d) x ⊓
      MulAction.stabilizer (HomogeneousEuclideanGroup d) y =
      ⨅ b : Bool, MulAction.stabilizer (HomogeneousEuclideanGroup d) (f b) := by
    ext g; simp [f, Bool.forall_bool, and_comm]
  have hdimS : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (MulAction.stabilizer (HomogeneousEuclideanGroup d) x ⊓
       MulAction.stabilizer (HomogeneousEuclideanGroup d) y)).toSubmodule = (d - 1).choose 2 := by
    rw [hinf]
    change Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
      (⨅ b : Bool, MulAction.stabilizer (HomogeneousEuclideanGroup d) (f b))) = _
    have h := finrank_lieSubalgebra_iInf_stabilizer f
    have hdir : Module.finrank ℝ (affineSpan ℝ (Set.range f)).direction = 1 := by
      have hr : Set.range f = {x, y} := by ext z; simp [f, or_comm]
      rw [hr, direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]
    rwa [hdir] at h
  rw [finrank_homogeneousEuclideanLieAlgebra d, hdimS] at hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hch1 : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hch2 : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hq; omega

private theorem card_incidence_simpleGraph {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype (Incidence (simpleGraphToIncidenceHypergraph G))] :
    Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) = 2 * Fintype.card G.edgeSet := by
  classical
  have hbij : (Incidence (simpleGraphToIncidenceHypergraph G)) ≃
      (e : G.edgeSet) × { v : V // v ∈ (e : Sym2 V) } :=
    { toFun := fun i ↦
        ⟨i.edge, ⟨i.vertex, (simpleGraphToIncidenceHypergraph_inc G _ _).mp i.inc_mem⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.1, (simpleGraphToIncidenceHypergraph_inc G _ _).mpr p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hEquiv : ∀ e : G.edgeSet, Nonempty ({ v : V // v ∈ (e : Sym2 V) } ≃ Bool) :=
    fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
      exact ⟨{ toFun := fun v ↦ decide (v.1 = a)
               invFun := fun c ↦
                 if c then ⟨a, Sym2.mem_mk_left a b⟩ else ⟨b, Sym2.mem_mk_right a b⟩
               left_inv := fun ⟨v, hv⟩ ↦ by
                 rcases Sym2.mem_iff.mp hv with rfl | rfl
                 · simp
                 · simp [hab.symm]
               right_inv := fun c ↦ by cases c <;> simp [hab.symm] }⟩
  have hSigma : ((e : G.edgeSet) × { v : V // v ∈ (e : Sym2 V) }) ≃ (G.edgeSet × Bool) :=
    (Equiv.sigmaCongrRight fun e ↦ Classical.choice (hEquiv e)).trans (Equiv.sigmaEquivProd _ _)
  rw [Fintype.card_congr (hbij.trans hSigma), Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Expanded linearly constrained Maxwell bound: for a bar-joint framework $(G, p)$ in
$\mathbb{R}^d$ ($d \ge 1$) with non-degenerate edges and affine constraints $p(v) \in L_v$,
$$\sum_{v \in V} \dim(L_v) + (2d - 1)|E| + (2d - 1)|I| - (3d - 1)|I|
  \le \dim(\pi(A_{\mathrm{cons}})).$$ -/
theorem linearlyConstrained_maxwell_bound_expanded {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph V) [Fintype G.edgeSet]
    [Fintype (Incidence (simpleGraphToIncidenceHypergraph G))]
    (p : V → EuclideanSpace ℝ (Fin d))
    (L : V → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hpL : ∀ v : V, p v ∈ L v)
    (hnondeg : ∀ u v : V, G.Adj u v → p u ≠ p v) :
    (∑ v : V, (Module.finrank ℝ (L v).direction : ℤ)) +
      (2 * (d : ℤ) - 1) * (Fintype.card G.edgeSet : ℤ) +
      (2 * (d : ℤ) - 1) * (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) : ℤ) -
      (3 * (d : ℤ) - 1) * (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) : ℤ) ≤
      Module.finrank ℝ (constrainedInfMotionSpace (constrainedBarJointRealisation G p)
        (fun v ↦ specialAffineSubspaceStab (L v))) := by
  have hmain := constrainedMaxwellBoundLie (constrainedBarJointRealisation G p)
    (fun v ↦ specialAffineSubspaceStab (L v))
  have hV : ∀ v : V,
      (Module.finrank ℝ ((lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
          (specialAffineSubspaceStab (L v))).toSubmodule ⧸
        (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inl v))).comap
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
            (specialAffineSubspaceStab (L v))).toSubmodule.subtype) : ℤ) =
        Module.finrank ℝ (L v).direction := fun v ↦ by
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
    exact_mod_cast finrank_quot_constrainedVertexLieSubalgebra (hpL v)
  have hEsub : ∀ e : G.edgeSet, ∃ u v : V, G.Adj u v ∧
      (constrainedBarJointRealisation G p).subgroup (Sum.inr e) =
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p u) ⊓
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    refine ⟨u, v, G.mem_edgeSet.mp he, ?_⟩
    ext g; simp only [constrainedBarJointRealisation, Subgroup.mem_iInf, Subgroup.mem_inf]
    exact ⟨fun h ↦ ⟨h ⟨u, Sym2.mem_mk_left u v⟩, h ⟨v, Sym2.mem_mk_right u v⟩⟩,
      fun ⟨hu, hv⟩ ⟨w, hw⟩ ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl; exacts [hu, hv]⟩
  have hE : ∀ e : G.edgeSet,
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inr e))) : ℤ) = 2 * (d : ℤ) - 1 := fun e ↦ by
    obtain ⟨u, v, huv, heq⟩ := hEsub e
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl, heq]
    have h := finrank_quot_pairStab_eq hd (hnondeg u v huv)
    have h2d : 1 ≤ 2 * d := by omega
    zify [h2d] at h; exact h
  have hI : ∀ i : Incidence (simpleGraphToIncidenceHypergraph G),
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inr i)) : ℤ) = 2 * (d : ℤ) - 1 := fun i ↦ by
    have hle : (constrainedBarJointRealisation G p).subgroup (Sum.inr i.edge) ≤
        (constrainedBarJointRealisation G p).subgroup (Sum.inl i.vertex) :=
      iInf_le (fun v : { v : V // v ∈ (i.edge : Sym2 V) } ↦
        MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v.1))
        ⟨i.vertex, (simpleGraphToIncidenceHypergraph_inc G _ _).mp i.inc_mem⟩
    have hinf : (constrainedBarJointRealisation G p).subgroupAt (Sum.inr i) =
        (constrainedBarJointRealisation G p).subgroup (Sum.inr i.edge) := by
      rw [Realisation.subgroupAt_inr]
      exact inf_eq_right.mpr hle
    have hsub : lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
        (Sum.inr i) =
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inr i.edge)) := by
      rw [lieSubalgebraAt_apply, lieSubalgebraAt_apply, hinf, Realisation.subgroupAt_inl]
    rw [hsub]
    exact hE i.edge
  have hIv : ∀ i : Incidence (simpleGraphToIncidenceHypergraph G),
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inl i.vertex))) : ℤ) = (d : ℤ) := fun i ↦ by
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl]
    exact_mod_cast finrank_quot_pointStab_eq (p i.vertex)
  have hsumV : (∑ v : V, (Module.finrank ℝ ((lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, EuclideanLieModel d)) (specialAffineSubspaceStab (L v))).toSubmodule ⧸
      (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
        (Sum.inl (Sum.inl v))).comap
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, EuclideanLieModel d))
          (specialAffineSubspaceStab (L v))).toSubmodule.subtype) : ℤ)) =
      ∑ v : V, (Module.finrank ℝ (L v).direction : ℤ) := Finset.sum_congr rfl fun v _ ↦ hV v
  have hsumE : (∑ e : G.edgeSet,
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d) ⧸
      lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
        (Sum.inl (Sum.inr e))) : ℤ)) = (2 * (d : ℤ) - 1) * (Fintype.card G.edgeSet : ℤ) := by
    rw [Finset.sum_congr rfl fun e _ ↦ hE e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  have hsumI : (∑ i : Incidence (simpleGraphToIncidenceHypergraph G),
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inr i)) : ℤ)) =
      (2 * (d : ℤ) - 1) * (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hI i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  have hsumC : (∑ i : Incidence (simpleGraphToIncidenceHypergraph G),
      ((Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inl i.vertex))) : ℤ) +
       (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d) ⧸
        lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
          (Sum.inl (Sum.inr i.edge))) : ℤ))) =
      (3 * (d : ℤ) - 1) * (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) : ℤ) := by
    have hterm : ∀ i : Incidence (simpleGraphToIncidenceHypergraph G),
        (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d) ⧸
          lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
            (Sum.inl (Sum.inl i.vertex))) : ℤ) +
        (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d) ⧸
          lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (constrainedBarJointRealisation G p)
            (Sum.inl (Sum.inr i.edge))) : ℤ) = 3 * (d : ℤ) - 1 := fun i ↦ by
      rw [hIv i, hE i.edge]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  dsimp only at hmain
  rw [hsumV, hsumE, hsumI, hsumC] at hmain
  exact hmain

/-- Simplified linearly constrained Maxwell bound: using $|I| = 2|E|$,
$$\sum_{v \in V} \dim(L_v) - |E| \le \dim(\pi(A_{\mathrm{cons}})).$$ -/
theorem linearlyConstrained_maxwell_bound {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : V → EuclideanSpace ℝ (Fin d))
    (L : V → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hpL : ∀ v : V, p v ∈ L v)
    (hnondeg : ∀ u v : V, G.Adj u v → p u ≠ p v) :
    (∑ v : V, (Module.finrank ℝ (L v).direction : ℤ)) - (Fintype.card G.edgeSet : ℤ) ≤
      Module.finrank ℝ (constrainedInfMotionSpace (constrainedBarJointRealisation G p)
        (fun v ↦ specialAffineSubspaceStab (L v))) := by
  have : Finite (Incidence (simpleGraphToIncidenceHypergraph G)) :=
    Finite.of_injective (fun i ↦ (i.vertex, i.edge)) fun i j h ↦ by
      cases i; cases j; simp_all
  have := Fintype.ofFinite (Incidence (simpleGraphToIncidenceHypergraph G))
  have hexp := linearlyConstrained_maxwell_bound_expanded hd G p L hpL hnondeg
  have hI : (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph G)) : ℤ) =
      2 * (Fintype.card G.edgeSet : ℤ) := by exact_mod_cast card_incidence_simpleGraph G
  rw [hI] at hexp
  linarith

end LinearlyConstrainedFrameworks

end Papers.arxiv_2305_07588

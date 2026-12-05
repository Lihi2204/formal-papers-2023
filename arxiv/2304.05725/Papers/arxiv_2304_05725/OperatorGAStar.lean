module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Banach
public import Papers.arxiv_2304_05725.GAStarAlgebras

/-!
# Section 6, Example 6.3: Operator Quasi GA*-Algebras `(ℒ†(D, H)_u[t^u_*], ℒ†(D)_b)`

This module formalizes Example 6.3 (`main.tex:943-950`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- `t^u_*`-completeness of `ℒ†(D, H)` and its `t^u_*`-closure `ℒ†(D, H)_u` of `ℒ†(D)_b`
  (`LDH.completeSpace_unifStrongStarOp`, `LDHu.completeSpace`).
- Locally convex unital quasi \*-algebra structure `(ℒ†(D, H)_u[t^u_*], ℒ†(D)_b)` for arbitrary
  dense `D ≤ H` (`LDHu.isLocallyConvexQuasiStarAlgebra`).
- Finite-sum vector-form family `ℳ_vec` (`LDHu.MVec`): `ℳ_vec ⊆ 𝒫^{t^u_*} ⊆ ℐ`, sufficiency,
  identification of `ℳ_vec`-bounded elements with domain-bounded operators and `‖·‖^{ℳ_vec}_b`
  with the domain operator norm, weak multiplication `◇` coinciding with `□`, and
  `t^u_* ⪯ τ^𝔉_*` for all dense `D ≤ H` (`LDHu.tauFormStarTopology_MVec_le_unifStrongStarOp`).
- Unconditional `D = ⊤` (`MVec`) results: Condition `(C)` (`LDHu.conditionC_MVec_top`),
  `t^u_* = τ^𝔉_*` (`LDHu.unifStrongStarOpTopology_top_eq_tauFormStar`), strong well-behavedness
  (`LDHu.isStronglyWellBehaved_MVec_top`), locally convex quasi GA\*-algebra structure
  (`LDHu.isLocallyConvexQuasiGAStarAlgebra_top`), and the isometric C\*-algebra isomorphism
  `A^{ℳ_vec}_b ≃⋆ₐ[ℂ] (H →L[ℂ] H)` (`LDHu.bddsTopStarAlgEquivCLM`,
  `LDHu.norm_bddsTopStarAlgEquivCLM`). `PATop` (`D = ⊤`) and general-`D` counterexamples live
  in `OperatorGAStarPA.lean`.
- **Erratum witness (`erratum_ex_6_3_finite_sum_counterexample`, `main.tex:944`)**: on
  `(ℒ†(⊤, ℓ²(ℕ))_u[t^u_*], ℒ†(⊤)_b)`, the infinite-rank form
  `ψ(A, B) = ∑_{n=0}^∞ 2^{-n} ⟪B e_n, A e_n⟫_ℂ` lies in `𝒫^{t^u_*} ⊆ ℐ` yet admits no finite-sum
  representation `∑_{i=1}^n ⟪B ξ_i, A ξ_i⟫_ℂ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal InnerProductSpace

universe u

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v

private lemma eq_of_inner_dense {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (hD : Dense (D : Set H)) {u v : H}
    (h : ∀ ζ : D, ⟪(ζ : H), u⟫_ℂ = ⟪(ζ : H), v⟫_ℂ) : u = v := by
  have horth : ∀ ζ : D, ⟪(ζ : H), u - v⟫_ℂ = 0 := fun ζ ↦ by
    rw [inner_sub_right, h ζ, sub_self]
  have hcl : ∀ w ∈ closure (D : Set H), ⟪w, u - v⟫_ℂ = 0 := by
    intro w hw
    rcases mem_closure_iff_seq_limit.mp hw with ⟨s, hsD, hs⟩
    have hlim : Filter.Tendsto (fun n ↦ ⟪s n, u - v⟫_ℂ) Filter.atTop (nhds ⟪w, u - v⟫_ℂ) :=
      ((Continuous.inner continuous_id continuous_const).tendsto w).comp hs
    have hzero : (fun n ↦ ⟪s n, u - v⟫_ℂ) = fun _ ↦ 0 := funext fun n ↦ horth ⟨s n, hsD n⟩
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hcl _ (hD _)))

private lemma denseRange_subtypeL_local {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (hD : Dense (D : Set H)) :
    DenseRange (D.subtypeL : D → H) := by
  rw [DenseRange]; convert hD using 1; ext x; simp

/-! ## Section 6 (Example 6.3): Completeness of `ℒ†(D, H)[t^u_*]` and `ℒ†(D, H)_u` -/

namespace LDH

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

private theorem qlmulOp_eq_star_qrmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) : qlmulOp hD Y X = star (qrmulOp hD (star X) (LDb.star Y)) :=
  ext_of_dense hD fun ξ ↦ by
    rw [qlmulOp_apply, star_apply, qrmulOp_adj_apply,
      extendCLM_congr hD (LDb.isBounded_star (LDb.star Y)) (LDb.isBounded Y)
        (by rw [LDb.coe_star, star_star])]; rfl

/-- Restriction of a bounded operator `T ∈ B(H)` to `ℒ†(D, H)`. -/
noncomputable def ofCLM [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) : LDH D where
  toLinearMap := T.toLinearMap.comp D.subtype
  adj := (ContinuousLinearMap.adjoint T).toLinearMap.comp D.subtype
  inner_apply ξ η := (ContinuousLinearMap.adjoint_inner_right T (ξ : H) (η : H)).symm

@[simp]
theorem ofCLM_apply [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) (ξ : D) :
    ofCLM D T ξ = T (ξ : H) := by rfl

@[simp]
theorem ofCLM_adj_apply [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) (ξ : D) :
    (ofCLM D T).adj ξ = (ContinuousLinearMap.adjoint T) (ξ : H) := by rfl

theorem ofCLM_isBoundedOnDomain [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) :
    IsBoundedOnDomain (ofCLM D T) :=
  ⟨‖T‖, norm_nonneg _, fun ξ ↦ T.le_opNorm (ξ : H)⟩

@[simp]
theorem extendCLM_ofCLM [CompleteSpace H] (hD : Dense (D : Set H)) (T : H →L[ℂ] H)
    (hT : IsBoundedOnDomain (ofCLM D T)) :
    extendCLM hD hT = T :=
  extendCLM_unique hD hT T fun _ ↦ rfl

theorem adj_apply_eq_adjoint_extendCLM [CompleteSpace H] (hD : Dense (D : Set H))
    {X : LDH D} (hX : IsBoundedOnDomain X) (η : D) :
    X.adj η = (ContinuousLinearMap.adjoint (extendCLM hD hX)) (η : H) :=
  eq_of_inner_dense hD fun ζ ↦ by
    rw [← X.inner_apply ζ η, ContinuousLinearMap.adjoint_inner_right,
      extendCLM_apply_coe hD hX ζ]

@[simp]
theorem ofCLM_extendCLM [CompleteSpace H] (hD : Dense (D : Set H))
    {X : LDH D} (hX : IsBoundedOnDomain X) :
    ofCLM D (extendCLM hD hX) = X :=
  LDH.ext (fun ξ ↦ extendCLM_apply_coe hD hX ξ)
    (fun η ↦ (adj_apply_eq_adjoint_extendCLM hD hX η).symm)

theorem isBoundedOnDomain_star_of_isBoundedOnDomain [CompleteSpace H] (hD : Dense (D : Set H))
    {X : LDH D} (hX : IsBoundedOnDomain X) :
    IsBoundedOnDomain (star X) := by
  refine ⟨‖ContinuousLinearMap.adjoint (extendCLM hD hX)‖, norm_nonneg _, fun η ↦ ?_⟩
  rw [star_apply, adj_apply_eq_adjoint_extendCLM hD hX η]
  exact (ContinuousLinearMap.adjoint (extendCLM hD hX)).le_opNorm (η : H)

theorem extendCLM_star [CompleteSpace H] (hD : Dense (D : Set H))
    {X : LDH D} (hX : IsBoundedOnDomain X) :
    extendCLM hD (isBoundedOnDomain_star_of_isBoundedOnDomain hD hX) = star (extendCLM hD hX) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact extendCLM_unique hD _ _ fun η ↦ by
    rw [star_apply, adj_apply_eq_adjoint_extendCLM hD hX η]

theorem weakOpMul_iff_extendCLM_mul [CompleteSpace H] (hD : Dense (D : Set H))
    {X Y Z : LDH D} (hX : IsBoundedOnDomain X) (hY : IsBoundedOnDomain Y)
    (hZ : IsBoundedOnDomain Z) :
    WeakOpMul X Y Z ↔ extendCLM hD hZ = extendCLM hD hX * extendCLM hD hY := by
  refine ⟨fun hW ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun hmul ξ η ↦ ?_⟩
  · refine (denseRange_subtypeL_local hD).induction_on u
      (isClosed_eq (extendCLM hD hZ).continuous (extendCLM hD hX * extendCLM hD hY).continuous)
      fun ξ ↦ ?_
    change extendCLM hD hZ (ξ : H) = extendCLM hD hX (extendCLM hD hY (ξ : H))
    rw [extendCLM_apply_coe hD hZ ξ, extendCLM_apply_coe hD hY ξ]
    exact eq_of_inner_dense hD fun ζ ↦ by
      have h1 : ⟪(ζ : H), Z.toLinearMap ξ⟫_ℂ = starRingEnd ℂ ⟪Z ξ, (ζ : H)⟫_ℂ :=
        (inner_conj_symm (𝕜 := ℂ) (ζ : H) (Z ξ)).symm
      rw [h1, hW ξ ζ, adj_apply_eq_adjoint_extendCLM hD hX ζ,
        ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  · have h1 := congrArg (fun T : H →L[ℂ] H ↦ ⟪T (ξ : H), (η : H)⟫_ℂ) hmul
    change ⟪extendCLM hD hZ (ξ : H), (η : H)⟫_ℂ =
      ⟪extendCLM hD hX (extendCLM hD hY (ξ : H)), (η : H)⟫_ℂ at h1
    rwa [extendCLM_apply_coe hD hZ ξ, extendCLM_apply_coe hD hY ξ,
      ← ContinuousLinearMap.adjoint_inner_right (extendCLM hD hX),
      ← adj_apply_eq_adjoint_extendCLM hD hX η] at h1

theorem isBoundedOnDomain_of_isGraphBounded_unitBall
    (hB₁ : IsGraphBounded {ξ : D | ‖(ξ : H)‖ ≤ 1}) (X : LDH D) : IsBoundedOnDomain X := by
  rcases hB₁.2 X with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
  by_cases hξ0 : ‖(ξ : H)‖ = 0
  · have hξ : ξ = 0 := Subtype.ext (norm_eq_zero.mp hξ0)
    simp [hξ]
  · have hξpos : 0 < ‖(ξ : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0)
    let η : D := ((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • ξ
    have hη_norm : ‖(η : H)‖ ≤ 1 := by
      change ‖((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • (ξ : H)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hξpos)),
        inv_mul_cancel₀ hξ0]
    have hle : ‖X η‖ ≤ max C 0 := (hC ⟨η, hη_norm, rfl⟩).trans (le_max_left _ _)
    have hXη : ‖X η‖ = ‖(ξ : H)‖⁻¹ * ‖X ξ‖ := by
      change ‖X.toLinearMap (((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • ξ)‖ = _
      rw [X.toLinearMap.map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hξpos))]
    rw [hXη, inv_mul_le_iff₀ hξpos] at hle
    simpa [mul_comm] using hle

/-- Every singleton `{ξ} ⊆ D` is graph-bounded. -/
theorem isGraphBounded_singleton (ξ : D) : IsGraphBounded ({ξ} : Set D) :=
  ⟨by simp, fun _ ↦ by simp⟩

/-- Every finite subset of `D` is graph-bounded. -/
theorem isGraphBounded_of_finite {B : Set D} (hB : B.Finite) : IsGraphBounded B :=
  ⟨(hB.image _).bddAbove, fun _ ↦ (hB.image _).bddAbove⟩

/-- If `ℬ ⊆ D` is graph-bounded and `Y ∈ ℒ†(D)_b`, then `Y(ℬ)` is graph-bounded. -/
theorem isGraphBounded_image_LDb [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) {B : Set D} (hB : IsGraphBounded B) :
    IsGraphBounded (Set.image (fun ξ : D ↦ (⟨Y.1 ξ, LDb.map_mem Y ξ⟩ : D)) B) :=
  ⟨let ⟨M, hM⟩ := hB.1
   ⟨domainOpNorm Y.1 * max M 0, fun _ ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ h ▸
      (norm_apply_le_domainOpNorm (LDb.isBounded Y) ξ).trans (mul_le_mul_of_nonneg_left
        ((hM ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)) (domainOpNorm_nonneg Y.1))⟩,
   fun Z ↦ let ⟨M, hM⟩ := hB.2 (qrmulOp hD Z Y)
   ⟨M, fun _ ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ h ▸ by
      change ‖Z ⟨Y.1 ξ, LDb.map_mem Y ξ⟩‖ ≤ M
      rw [← qrmulOp_apply hD Z Y ξ]; exact hM ⟨ξ, hξ, rfl⟩⟩⟩

/-- Canonical uniform space induced by `unifStrongStarOpTopology D`. -/
@[instance_reducible]
noncomputable def unifStrongStarOpUniformSpace (D : Submodule ℂ H) : UniformSpace (LDH D) :=
  @IsTopologicalAddGroup.rightUniformSpace (LDH D) _ (unifStrongStarOpTopology D)
    (let _ := unifStrongStarOpTopology D
     (withSeminorms_unifStrongStarOpTopology D).isTopologicalAddGroup)

@[simp]
theorem unifStrongStarOpUniformSpace_toTopologicalSpace (D : Submodule ℂ H) :
    (unifStrongStarOpUniformSpace D).toTopologicalSpace = unifStrongStarOpTopology D := by rfl

/-- The involution `X ↦ X†` is `t^u_*`-continuous on `ℒ†(D, H)`. -/
theorem continuous_star_unifStrongStarOp (D : Submodule ℂ H) :
    @Continuous (LDH D) (LDH D) (unifStrongStarOpTopology D) (unifStrongStarOpTopology D)
      (star : LDH D → LDH D) := by
  let _ := unifStrongStarOpTopology D; have hW := withSeminorms_unifStrongStarOpTopology D
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  refine continuous_of_continuousAt_zero (AddMonoidHom.mk' star star_add) ?_
  rw [ContinuousAt, map_zero, hW.tendsto_nhds _ 0]; intro B ε hε
  have hmem : {X : LDH D | unifStrongStarOpSeminorm B.1 X < ε} ∈ 𝓝 (0 : LDH D) :=
    hW.hasBasis_zero_ball.mem_iff.mpr ⟨({B}, ε), hε, fun _ hX ↦ by simpa using hX⟩
  filter_upwards [hmem] with X hX
  rw [unifStrongStarOpSeminormFamily_apply, sub_zero]
  change unifStrongStarOpSeminorm B.1 (star X) < ε
  rwa [unifStrongStarOpSeminorm_def, star_star, max_comm, ← unifStrongStarOpSeminorm_def]

/-- Right multiplication `X ↦ X · Y` by `Y ∈ ℒ†(D)_b` is `t^u_*`-continuous on `ℒ†(D, H)`. -/
theorem continuous_qrmulOp_left_unifStrongStarOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) :
    @Continuous (LDH D) (LDH D) (unifStrongStarOpTopology D) (unifStrongStarOpTopology D)
      (fun X : LDH D ↦ qrmulOp hD X Y) := by
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_unifStrongStarOpTopology D)
    (withSeminorms_unifStrongStarOpTopology D)
    ({ toFun := fun X ↦ qrmulOp hD X Y
       map_add' := fun _ _ ↦ ext_of_dense hD fun ξ ↦ by simp [qrmulOp_apply]
       map_smul' := fun _ _ ↦ ext_of_dense hD fun ξ ↦ by simp [qrmulOp_apply] } :
      LDH D →ₗ[ℂ] LDH D) fun B ↦ ?_
  classical
  let BY : {B' : Set D // IsGraphBounded B'} :=
    ⟨Set.image (fun ξ : D ↦ (⟨Y.1 ξ, LDb.map_mem Y ξ⟩ : D)) B.1, isGraphBounded_image_LDb hD Y B.2⟩
  let S : Finset {B' : Set D // IsGraphBounded B'} := {BY, B}
  let C : ℝ≥0 := ⟨max 1 (domainOpNorm (star Y.1)), le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨S, C, fun X ↦ ?_⟩; let q := S.sup (unifStrongStarOpSeminormFamily D)
  have hq : ∀ B' ∈ S, unifStrongStarOpSeminorm B'.1 X ≤ q X := fun B' hB' ↦
    unifStrongStarOpSeminormFamily_apply B' X ▸
      (Finset.le_sup (f := unifStrongStarOpSeminormFamily D) hB') X
  simp only [Seminorm.comp_apply, unifStrongStarOpSeminormFamily_apply]
  change unifStrongStarOpSeminorm B.1 (qrmulOp hD X Y) ≤ (C : ℝ) * q X
  rw [unifStrongStarOpSeminorm_def]; refine max_le ?_ ?_
  · rw [show unifStrongOpSeminorm B.1 (qrmulOp hD X Y) = unifStrongOpSeminorm BY.1 X from by
      rw [unifStrongOpSeminorm_def, unifStrongOpSeminorm_def, Set.image_image]
      congr 1; ext r; simp [qrmulOp_apply]]
    have h1 := (unifStrongOpSeminorm_le_unifStrongStar BY.1 X).trans
      (hq BY (Finset.mem_insert_self _ _))
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := le_max_left _ _; nlinarith [apply_nonneg q X]
  · have hbound : unifStrongOpSeminorm B.1 (star (qrmulOp hD X Y)) ≤
        domainOpNorm (star Y.1) * unifStrongOpSeminorm B.1 (star X) := by
      rw [unifStrongOpSeminorm_def]
      refine Real.sSup_le ?_ (mul_nonneg (domainOpNorm_nonneg _) (unifStrongOpSeminorm_nonneg _ _))
      rintro _ ⟨ξ, hξ, rfl⟩; change ‖(qrmulOp hD X Y).adj ξ‖ ≤ _; rw [qrmulOp_adj_apply]
      refine (norm_extendCLM_apply_le hD (LDb.isBounded_star Y)
        (norm_apply_le_domainOpNorm (LDb.isBounded_star Y)) (X.adj ξ)).trans
        (mul_le_mul_of_nonneg_left ?_ (domainOpNorm_nonneg _))
      rw [unifStrongOpSeminorm_def]; exact le_csSup (B.2.2 (star X)) ⟨ξ, hξ, rfl⟩
    have hX : unifStrongOpSeminorm B.1 (star X) ≤ q X :=
      (by rw [unifStrongStarOpSeminorm_def]; exact le_max_right _ _ :
        unifStrongOpSeminorm B.1 (star X) ≤ unifStrongStarOpSeminorm B.1 X).trans
        (hq B (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
    exact (hbound.trans (mul_le_mul_of_nonneg_left hX (domainOpNorm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg q X))

/-- Left multiplication `X ↦ Y · X` by `Y ∈ ℒ†(D)_b` is `t^u_*`-continuous on `ℒ†(D, H)`. -/
theorem continuous_qlmulOp_right_unifStrongStarOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) :
    @Continuous (LDH D) (LDH D) (unifStrongStarOpTopology D) (unifStrongStarOpTopology D)
      (fun X : LDH D ↦ qlmulOp hD Y X) := by
  let _ := unifStrongStarOpTopology D
  rw [show (fun X : LDH D ↦ qlmulOp hD Y X) = fun X ↦ star (qrmulOp hD (star X) (LDb.star Y))
    from funext (qlmulOp_eq_star_qrmulOp hD Y)]
  exact (continuous_star_unifStrongStarOp D).comp
    ((continuous_qrmulOp_left_unifStrongStarOp hD (LDb.star Y)).comp
      (continuous_star_unifStrongStarOp D))

/-- Completeness of `ℒ†(D, H)[t^u_*]` (`main.tex:318-319`, citing Antoine–Inoue–Trapani
Proposition 4.2.3). -/
theorem completeSpace_unifStrongStarOp [CompleteSpace H] (D : Submodule ℂ H) :
    @CompleteSpace (LDH D) (unifStrongStarOpUniformSpace D) := by
  let _ := unifStrongStarOpUniformSpace D; have hW := withSeminorms_unifStrongStarOpTopology D
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  have _ : IsUniformAddGroup (LDH D) := isUniformAddGroup_of_addCommGroup
  have hunif : 𝓤 (LDH D) = Filter.comap (fun p : LDH D × LDH D ↦ p.2 - p.1) (𝓝 (0 : LDH D)) := by
    simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' (LDH D)
  refine ⟨fun {f} hf ↦ ?_⟩
  have hcont_eval : ∀ ξ : D, Continuous (fun X : LDH D ↦ X ξ) := fun ξ ↦
    WithSeminorms.continuous_of_isBounded hW (norm_withSeminorms ℂ H)
      (⟨⟨fun X ↦ X ξ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : LDH D →ₗ[ℂ] H) fun _ ↦
      ⟨{⟨{ξ}, isGraphBounded_singleton ξ⟩}, 1, fun X ↦ by
        simp [unifStrongStarOpSeminorm_def, unifStrongOpSeminorm_def]⟩
  have hex_eval : ∀ ξ : D, ∃ v : H, Filter.Tendsto (fun X : LDH D ↦ X ξ) f (𝓝 v) := fun ξ ↦
    CompleteSpace.complete (hf.map (uniformContinuous_of_continuousAt_zero
      (AddMonoidHom.mk' (fun X : LDH D ↦ X ξ) (fun _ _ ↦ rfl)) (hcont_eval ξ).continuousAt))
  have hex_adj : ∀ ξ : D, ∃ v : H, Filter.Tendsto (fun X : LDH D ↦ X.adj ξ) f (𝓝 v) := fun ξ ↦
    CompleteSpace.complete (hf.map (uniformContinuous_of_continuousAt_zero
      (AddMonoidHom.mk' (fun X : LDH D ↦ X.adj ξ) (fun _ _ ↦ rfl))
      ((hcont_eval ξ).comp (continuous_star_unifStrongStarOp D)).continuousAt))
  have hTlim := fun ξ ↦ Classical.choose_spec (hex_eval ξ)
  have hSlim := fun ξ ↦ Classical.choose_spec (hex_adj ξ); have : Filter.NeBot f := hf.1
  let mkLin : ∀ (ev : LDH D → D →ₗ[ℂ] H) (g : D → H),
      (∀ ξ, Filter.Tendsto (fun X ↦ ev X ξ) f (𝓝 (g ξ))) → D →ₗ[ℂ] H := fun ev g hg ↦
    { toFun := g
      map_add' := fun ξ η ↦ tendsto_nhds_unique (hg (ξ + η))
        (by simpa [map_add] using (hg ξ).add (hg η))
      map_smul' := fun c ξ ↦ tendsto_nhds_unique (hg (c • ξ))
        (by simpa [map_smul] using tendsto_const_nhds.smul (hg ξ)) }
  let X₀ : LDH D :=
    { toLinearMap := mkLin LDH.toLinearMap (fun ξ ↦ Classical.choose (hex_eval ξ)) hTlim
      adj := mkLin LDH.adj (fun ξ ↦ Classical.choose (hex_adj ξ)) hSlim
      inner_apply := fun ξ η ↦ tendsto_nhds_unique ((hTlim ξ).inner tendsto_const_nhds)
        ((funext fun X : LDH D ↦ X.inner_apply ξ η) ▸ (tendsto_const_nhds.inner (hSlim η))) }
  refine ⟨X₀, Filter.le_def.mpr fun V hV ↦ ?_⟩
  rcases (hW.hasBasis_ball (x := X₀)).mem_iff.mp hV with ⟨⟨s, r⟩, hr, hsub⟩
  have hmem_single : ∀ B ∈ s, {X : LDH D | unifStrongStarOpSeminorm B.1 (X - X₀) < r} ∈ f := by
    intro B _
    have hball0 : {Z : LDH D | unifStrongStarOpSeminorm B.1 Z < r / 2} ∈ 𝓝 (0 : LDH D) :=
      hW.hasBasis_zero_ball.mem_iff.mpr ⟨({B}, r / 2), half_pos hr, fun _ hZ ↦ by simpa using hZ⟩
    obtain ⟨U, hUf, hU⟩ := (cauchy_iff.mp hf).2 _ (hunif ▸ Filter.preimage_mem_comap hball0)
    refine Filter.mem_of_superset hUf fun X hXU ↦ lt_of_le_of_lt ?_ (half_lt_self hr)
    have hsup : ∀ (ev : LDH D → D → H)
        (hlim : ∀ ξ, Filter.Tendsto (fun Y ↦ ev Y ξ) f (𝓝 (ev X₀ ξ)))
        (hsub_ev : ∀ Y₁ Y₂ ξ, ev Y₁ ξ - ev Y₂ ξ = ev (Y₁ - Y₂) ξ)
        (hle : ∀ Y, ∀ ξ ∈ B.1, ‖ev Y ξ‖ ≤ unifStrongStarOpSeminorm B.1 Y),
        sSup ((fun ξ ↦ ‖ev (X - X₀) ξ‖) '' B.1) ≤ r / 2 := fun ev hlim hsub_ev hle ↦ by
      refine Real.sSup_le ?_ (half_pos hr).le; rintro _ ⟨ξ, hξ, rfl⟩
      have h0 := le_of_tendsto (((hlim ξ).sub tendsto_const_nhds).norm)
        (Filter.mem_of_superset hUf fun Y hYU ↦ by
          change ‖ev Y ξ - ev X ξ‖ ≤ r / 2; rw [hsub_ev]
          exact (hle (Y - X) ξ hξ).trans (hU (Set.mk_mem_prod hXU hYU)).le)
      rwa [norm_sub_rev, hsub_ev] at h0
    rw [unifStrongStarOpSeminorm_def, unifStrongOpSeminorm_def, unifStrongOpSeminorm_def]
    refine max_le
      (hsup (fun Y ξ ↦ Y ξ) hTlim (fun _ _ _ ↦ rfl) fun Y ξ hξ ↦
        (by rw [unifStrongOpSeminorm_def]; exact le_csSup (B.2.2 Y) ⟨ξ, hξ, rfl⟩ :
          ‖Y ξ‖ ≤ unifStrongOpSeminorm B.1 Y).trans (unifStrongOpSeminorm_le_unifStrongStar _ _))
      (hsup (fun Y ξ ↦ Y.adj ξ) hSlim (fun _ _ _ ↦ rfl) fun Y ξ hξ ↦
        (by rw [unifStrongOpSeminorm_def]; exact le_csSup (B.2.2 (star Y)) ⟨ξ, hξ, rfl⟩ :
          ‖Y.adj ξ‖ ≤ unifStrongOpSeminorm B.1 (star Y)).trans
          (by rw [unifStrongStarOpSeminorm_def]; exact le_max_right _ _))
  refine Filter.mem_of_superset ((Filter.biInter_finset_mem s).mpr hmem_single) fun X hX ↦ hsub ?_
  rw [Seminorm.mem_ball]
  exact Seminorm.finset_sup_apply_lt hr fun B hBs ↦ by simpa using Set.mem_iInter₂.mp hX B hBs

/-! ### The Closed Locally Convex Quasi *-Algebra `(ℒ†(D, H)_u[t^u_*], ℒ†(D)_b)` (`main.tex:943`) -/

/-- The `t^u_*`-closure `ℒ†(D, H)_u` of `ℒ†(D)_b` in `ℒ†(D, H)` (`main.tex:943`). -/
noncomputable def LDHu (D : Submodule ℂ H) : Submodule ℂ (LDH D) :=
  let _ := unifStrongStarOpTopology D; have hW := withSeminorms_unifStrongStarOpTopology D
  let _ := hW.isTopologicalAddGroup; let _ := hW.continuousSMul; (LDb D).topologicalClosure

theorem mem_LDHu_iff {X : LDH D} :
    X ∈ LDHu D ↔ X ∈ @closure (LDH D) (unifStrongStarOpTopology D) (LDb D : Set (LDH D)) := Iff.rfl

theorem LDb_le_LDHu (D : Submodule ℂ H) : LDb D ≤ LDHu D :=
  let _ := unifStrongStarOpTopology D; have hW := withSeminorms_unifStrongStarOpTopology D
  let _ := hW.isTopologicalAddGroup; let _ := hW.continuousSMul; (LDb D).le_topologicalClosure

theorem star_mem_LDHu {X : LDH D} (hX : X ∈ LDHu D) : star X ∈ LDHu D :=
  let _ := unifStrongStarOpTopology D
  closure_mono (by rintro _ ⟨Y, hY, rfl⟩; exact star_mem_LDb hY)
    (image_closure_subset_closure_image (continuous_star_unifStrongStarOp D) ⟨X, hX, rfl⟩)

theorem qrmulOp_mem_LDHu [CompleteSpace H] (hD : Dense (D : Set H))
    {X : LDH D} (hX : X ∈ LDHu D) (Y : LDb D) : qrmulOp hD X Y ∈ LDHu D :=
  let _ := unifStrongStarOpTopology D
  closure_mono (by rintro _ ⟨Z, hZ, rfl⟩; exact qrmulOp_mem_LDb hD ⟨Z, hZ⟩ Y)
    (image_closure_subset_closure_image
      (continuous_qrmulOp_left_unifStrongStarOp hD Y) ⟨X, hX, rfl⟩)

theorem qlmulOp_mem_LDHu [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) {X : LDH D} (hX : X ∈ LDHu D) : qlmulOp hD Y X ∈ LDHu D :=
  qlmulOp_eq_star_qrmulOp hD Y X ▸
    star_mem_LDHu (qrmulOp_mem_LDHu hD (star_mem_LDHu hX) (LDb.star Y))

/-- The bounded O\*-subalgebra `ℒ†(D)_b` viewed as a submodule of `ℒ†(D, H)_u`. -/
noncomputable def LDbInLDHu (D : Submodule ℂ H) : Submodule ℂ (LDHu D) :=
  (LDb D).comap (LDHu D).subtype

@[simp]
theorem mem_LDbInLDHu_iff {X : LDHu D} : X ∈ LDbInLDHu D ↔ X.1 ∈ LDb D := by rfl

instance instStarLDHu : Star (LDHu D) where star X := ⟨star X.1, star_mem_LDHu X.2⟩

@[simp]
theorem coe_star_LDHu (X : LDHu D) : ((star X : LDHu D) : LDH D) = star X.1 := by rfl

instance instStarAddMonoidLDHu : StarAddMonoid (LDHu D) where
  star_involutive X := Subtype.ext (star_star X.1)
  star_add X Y := Subtype.ext (star_add X.1 Y.1)

instance instStarModuleLDHu : StarModule ℂ (LDHu D) where
  star_smul c X := Subtype.ext (star_smul c X.1)

namespace LDHu

/-- The subspace `t^u_*`-topology on `ℒ†(D, H)_u`. -/
@[instance_reducible]
noncomputable def unifStrongStarOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDHu D) :=
  @instTopologicalSpaceSubtype (LDH D) (fun X ↦ X ∈ LDHu D) (LDH.unifStrongStarOpTopology D)

/-- The canonical `t^u_*`-uniform space on `ℒ†(D, H)_u` (induced from `ℒ†(D, H)`). -/
@[instance_reducible]
noncomputable def unifStrongStarOpUniformSpace (D : Submodule ℂ H) : UniformSpace (LDHu D) :=
  @instUniformSpaceSubtype (LDH D) (fun X ↦ X ∈ LDHu D) (LDH.unifStrongStarOpUniformSpace D)

@[simp]
theorem unifStrongStarOpUniformSpace_toTopologicalSpace (D : Submodule ℂ H) :
    (LDHu.unifStrongStarOpUniformSpace D).toTopologicalSpace =
      LDHu.unifStrongStarOpTopology D := by rfl

/-- The `t^u_*`-seminorm family restricted to `ℒ†(D, H)_u`. -/
noncomputable def seminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDHu D) {B : Set D // IsGraphBounded B} :=
  (LDH.unifStrongStarOpSeminormFamily D).comp (LDHu D).subtype

@[simp]
theorem seminormFamily_apply (B : {B : Set D // IsGraphBounded B}) (X : LDHu D) :
    LDHu.seminormFamily D B X = unifStrongStarOpSeminorm B.1 X.1 := by
  rw [LDHu.seminormFamily]; exact unifStrongStarOpSeminormFamily_apply B X.1

/-- `LDHu.unifStrongStarOpTopology D` is generated by `LDHu.seminormFamily D`. -/
theorem withSeminorms_unifStrongStarOp (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDHu D) {B : Set D // IsGraphBounded B} _ _ _
      (LDHu.seminormFamily D) (LDHu.unifStrongStarOpTopology D) :=
  let _ := LDH.unifStrongStarOpTopology D
  (LDHu D).subtype.withSeminorms_induced (LDH.withSeminorms_unifStrongStarOpTopology D)

/-- `ℒ†(D, H)_u` is complete under `t^u_*` (as a closed subspace of `ℒ†(D, H)[t^u_*]`). -/
theorem completeSpace [CompleteSpace H] (D : Submodule ℂ H) :
    @CompleteSpace (LDHu D) (LDHu.unifStrongStarOpUniformSpace D) :=
  let _ := LDH.unifStrongStarOpUniformSpace D; have := LDH.completeSpace_unifStrongStarOp D
  (isClosed_closure : IsClosed (LDHu D : Set (LDH D))).completeSpace_coe

/-- The unital quasi \*-algebra structure `(ℒ†(D, H)_u, ℒ†(D)_b)` (`main.tex:943`). -/
@[instance_reducible]
noncomputable def unitalQuasiStarAlgebra [CompleteSpace H] (hD : Dense (D : Set H)) :
    UnitalQuasiStarAlgebra (LDHu D) (LDbInLDHu D) where
  star_mem hY := star_mem_LDb (mem_LDbInLDHu_iff.mp hY)
  lmul :=
    { toFun := fun Y ↦
        { toFun := fun X ↦ ⟨qlmulOp hD ⟨Y.1.1, Y.2⟩ X.1, qlmulOp_mem_LDHu hD ⟨Y.1.1, Y.2⟩ X.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by simp [qlmulOp_apply])
          map_smul' := fun _ _ ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by simp [qlmulOp_apply]) }
      map_add' := fun Y₁ Y₂ ↦ LinearMap.ext fun X ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          LDH.add_apply, qlmulOp_apply]
        rw [extendCLM_unique hD (LDb.isBounded ⟨Y₁.1.1 + Y₂.1.1, (LDb D).add_mem Y₁.2 Y₂.2⟩)
          (extendCLM hD (LDb.isBounded ⟨Y₁.1.1, Y₁.2⟩) +
            extendCLM hD (LDb.isBounded ⟨Y₂.1.1, Y₂.2⟩))
          (fun ζ ↦ by simp [extendCLM_apply_coe])]; rfl)
      map_smul' := fun c Y ↦ LinearMap.ext fun X ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
          LDH.smul_apply, qlmulOp_apply, RingHom.id_apply]
        rw [extendCLM_unique hD (LDb.isBounded ⟨c • Y.1.1, (LDb D).smul_mem c Y.2⟩)
          (c • extendCLM hD (LDb.isBounded ⟨Y.1.1, Y.2⟩)) (fun ζ ↦ by simp [extendCLM_apply_coe])]
        rfl) }
  rmul :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ ⟨qrmulOp hD X.1 ⟨Y.1.1, Y.2⟩, qrmulOp_mem_LDHu hD X.2 ⟨Y.1.1, Y.2⟩⟩
          map_add' := fun Y₁ Y₂ ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
            simp only [Submodule.coe_add, LDH.add_apply, qrmulOp_apply]
            exact X.1.toLinearMap.map_add ⟨Y₁.1.1 ξ, LDb.map_mem ⟨Y₁.1.1, Y₁.2⟩ ξ⟩
              ⟨Y₂.1.1 ξ, LDb.map_mem ⟨Y₂.1.1, Y₂.2⟩ ξ⟩)
          map_smul' := fun c Y ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
            simp only [SetLike.val_smul, LDH.smul_apply, qrmulOp_apply]
            exact X.1.toLinearMap.map_smul c ⟨Y.1.1 ξ, LDb.map_mem ⟨Y.1.1, Y.2⟩ ξ⟩) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (ext_of_dense hD fun _ ↦ by
        simp [qrmulOp_apply])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (ext_of_dense hD fun _ ↦ by
        simp [qrmulOp_apply]) }
  lmul_eq_rmul := fun X Y ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, qlmulOp_apply, qrmulOp_apply]
    exact extendCLM_apply_coe hD (LDb.isBounded ⟨X.1.1, X.2⟩)
      ⟨Y.1.1 ξ, LDb.map_mem ⟨Y.1.1, Y.2⟩ ξ⟩)
  mul_mem := fun X Y ↦ qrmulOp_mem_LDb hD ⟨X.1.1, X.2⟩ ⟨Y.1.1, Y.2⟩
  lmul_rmul_assoc := fun _ _ _ ↦ Subtype.ext (ext_of_dense hD fun _ ↦ by
    simp [qrmulOp_apply, qlmulOp_apply])
  rmul_assoc := fun _ _ _ ↦ Subtype.ext (ext_of_dense hD fun _ ↦ by simp [qrmulOp_apply])
  star_rmul := fun A X ↦ Subtype.ext (by
    have hsub : (⟨(star (X : LDHu D) : LDHu D).1, star_mem_LDb X.2⟩ : LDb D) =
        LDb.star ⟨X.1.1, X.2⟩ := Subtype.ext (by rw [coe_star_LDHu, LDb.coe_star])
    change star (qrmulOp hD A.1 ⟨X.1.1, X.2⟩) =
      qlmulOp hD ⟨(star (X : LDHu D) : LDHu D).1, star_mem_LDb X.2⟩ (star A.1)
    rw [hsub, qlmulOp_eq_star_qrmulOp, star_star, LDb.star_star])
  eq_zero_of_rmul_eq_zero := fun {A} hA ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
    simpa [qrmulOp_apply] using congrFun (congrArg (fun T : LDHu D ↦ (T.1 : D → H))
      (hA ⟨⟨idOp D, LDb_le_LDHu D idOp_mem_LDb⟩, idOp_mem_LDb⟩)) ξ)
  eq_zero_of_all_rmul_eq_zero := fun {X} hX ↦ Subtype.ext (Subtype.ext (ext_of_dense hD fun ξ ↦ by
    simpa [qrmulOp_apply] using congrFun (congrArg (fun T : LDHu D ↦ (T.1 : D → H))
      (hX ⟨idOp D, LDb_le_LDHu D idOp_mem_LDb⟩)) ξ))
  unit := ⟨⟨idOp D, LDb_le_LDHu D idOp_mem_LDb⟩, idOp_mem_LDb⟩
  rmul_unit := fun A ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
    change qrmulOp hD A.1 ⟨idOp D, idOp_mem_LDb⟩ ξ = A.1 ξ
    rw [qrmulOp_apply]; exact congrArg A.1 (Subtype.ext (idOp_apply ξ)))
  lmul_unit := fun A ↦ Subtype.ext (ext_of_dense hD fun ξ ↦ by
    change qlmulOp hD ⟨idOp D, idOp_mem_LDb⟩ A.1 ξ = A.1 ξ
    rw [qlmulOp_apply, extendCLM_idOp hD]; rfl)

@[simp]
theorem coe_qrmul [CompleteSpace H] (hD : Dense (D : Set H))
    (A : LDHu D) (Y : LDbInLDHu D) :
    ((@qrmul (LDHu D) _ _ _ _ (LDbInLDHu D) (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
      A Y : LDHu D) : LDH D) = qrmulOp hD A.1 ⟨Y.1.1, mem_LDbInLDHu_iff.mp Y.2⟩ := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; rw [qrmul_def]; rfl

@[simp]
theorem coe_qlmul [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDbInLDHu D) (A : LDHu D) :
    ((@qlmul (LDHu D) _ _ _ _ (LDbInLDHu D) (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
      Y A : LDHu D) : LDH D) = qlmulOp hD ⟨Y.1.1, mem_LDbInLDHu_iff.mp Y.2⟩ A.1 := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; rw [qlmul_def]; rfl

@[simp]
theorem coe_qunit [CompleteSpace H] (hD : Dense (D : Set H)) :
    (((@qunit (LDHu D) _ _ _ _ (LDbInLDHu D) (LDHu.unitalQuasiStarAlgebra hD) :
      LDbInLDHu D) : LDHu D) : LDH D) = idOp D := by rw [qunit_def]; rfl

/-- `ℒ†(D)_b` is `t^u_*`-dense in `ℒ†(D, H)_u` (`main.tex:943`). -/
theorem dense_LDbInLDHu (D : Submodule ℂ H) :
    @Dense (LDHu D) (LDHu.unifStrongStarOpTopology D) (LDbInLDHu D : Set (LDHu D)) := by
  let _ := LDH.unifStrongStarOpTopology D; let _ := LDHu.unifStrongStarOpTopology D
  intro X; rw [mem_closure_iff_nhds]; intro U hU
  rcases nhds_induced Subtype.val X ▸ hU with ⟨V, hV, hVU⟩
  rcases mem_closure_iff_nhds.mp X.2 V hV with ⟨Y, hYV, hYL⟩
  exact ⟨⟨Y, LDb_le_LDHu D hYL⟩, hVU hYV, hYL⟩

/-- The involution `X ↦ X†` is `t^u_*`-continuous on `ℒ†(D, H)_u`. -/
theorem continuous_star (D : Submodule ℂ H) :
    @Continuous (LDHu D) (LDHu D) (LDHu.unifStrongStarOpTopology D)
      (LDHu.unifStrongStarOpTopology D) star :=
  let _ := LDH.unifStrongStarOpTopology D; let _ := LDHu.unifStrongStarOpTopology D
  continuous_induced_rng.mpr
    ((LDH.continuous_star_unifStrongStarOp D).comp continuous_subtype_val)

/-- Example 6.3 (`main.tex:943-944`): For any dense domain `D` in a Hilbert space `H`,
`(ℒ†(D, H)_u[t^u_*], ℒ†(D)_b)` is a locally convex quasi \*-algebra. -/
theorem isLocallyConvexQuasiStarAlgebra [CompleteSpace H] (hD : Dense (D : Set H)) :
    @IsLocallyConvexQuasiStarAlgebra (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (LDHu.unifStrongStarOpTopology D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; let _ := LDH.unifStrongStarOpTopology D
  let _ := LDHu.unifStrongStarOpTopology D; have hW := withSeminorms_unifStrongStarOp D
  exact
    { isTopologicalAddGroup := hW.isTopologicalAddGroup, continuousSMul := hW.continuousSMul
      locallyConvex :=
        let _ : Module ℝ (LDHu D) := Module.complexToReal (LDHu D)
        have _ : IsScalarTower ℝ ℂ (LDHu D) :=
          ⟨fun r z X ↦ by change ((r * z : ℂ)) • X = (r : ℂ) • (z • X); rw [mul_smul]⟩
        hW.toLocallyConvexSpace
      continuous_star := (LDHu.continuous_star D).comp continuous_subtype_val
      continuous_qrmul_left := fun Y ↦ continuous_induced_rng.mpr (by
        rw [show (Subtype.val ∘ fun X : LDHu D ↦ qrmul X Y) =
          (fun X ↦ qrmulOp hD X ⟨Y.1.1, Y.2⟩) ∘ Subtype.val from funext fun X ↦ coe_qrmul hD X Y]
        exact (LDH.continuous_qrmulOp_left_unifStrongStarOp hD ⟨Y.1.1, Y.2⟩).comp
          continuous_subtype_val)
      continuous_qlmul_right := fun Y ↦ continuous_induced_rng.mpr (by
        rw [show (Subtype.val ∘ fun X : LDHu D ↦ qlmul Y X) =
          (fun X ↦ qlmulOp hD ⟨Y.1.1, Y.2⟩ X) ∘ Subtype.val from funext fun X ↦ coe_qlmul hD Y X]
        exact (LDH.continuous_qlmulOp_right_unifStrongStarOp hD ⟨Y.1.1, Y.2⟩).comp
          continuous_subtype_val)
      dense_subalgebra := LDHu.dense_LDbInLDHu D }

/-! ### Finite-Sum Vector-Form Family `ℳ_vec` on `ℒ†(D, H)_u` (`main.tex:944-948`) -/

/-- The vector sesquilinear form `φ_ξ(A, B) = ⟪B ξ, A ξ⟫_ℂ` on `ℒ†(D, H)_u`. -/
def vecForm (ξ : D) : SesquilinearForm (LDHu D) where
  toFun A :=
    { toFun := fun B ↦ ⟪B.1 ξ, A.1 ξ⟫_ℂ, map_add' := fun _ _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ by simp [inner_smul_left] }
  map_add' _ _ := by ext B; simp [inner_add_right]
  map_smul' _ _ := by ext B; simp [inner_smul_right]

@[simp]
theorem vecForm_apply (ξ : D) (A B : LDHu D) : vecForm ξ A B = ⟪B.1 ξ, A.1 ξ⟫_ℂ := by rfl

/-- Finite sum of vector forms `ψ(A, B) = ∑ i : Fin n, ⟪B (ξ i), A (ξ i)⟫_ℂ` on `ℒ†(D, H)_u`
(`main.tex:944`). -/
def finiteVecForm {n : ℕ} (ξ : Fin n → D) : SesquilinearForm (LDHu D) where
  toFun A :=
    { toFun := fun B ↦ ∑ i : Fin n, ⟪B.1 (ξ i), A.1 (ξ i)⟫_ℂ
      map_add' := fun _ _ ↦ by simp [inner_add_left, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [inner_smul_left, Finset.mul_sum] }
  map_add' _ _ := by ext B; simp [inner_add_right, Finset.sum_add_distrib]
  map_smul' _ _ := by ext B; simp [inner_smul_right, Finset.mul_sum]

@[simp]
theorem finiteVecForm_apply {n : ℕ} (ξ : Fin n → D) (A B : LDHu D) :
    finiteVecForm ξ A B = ∑ i : Fin n, ⟪B.1 (ξ i), A.1 (ξ i)⟫_ℂ := by rfl

/-- The family `ℳ_vec` of finite sums of vector forms on `ℒ†(D, H)_u` (`main.tex:944`). -/
def MVec (D : Submodule ℂ H) : Set (SesquilinearForm (LDHu D)) :=
  {φ : SesquilinearForm (LDHu D) | ∃ (n : ℕ) (ξ : Fin n → D), φ = finiteVecForm ξ}

@[simp]
theorem mem_MVec_iff {φ : SesquilinearForm (LDHu D)} :
    φ ∈ MVec D ↔ ∃ (n : ℕ) (ξ : Fin n → D), φ = finiteVecForm ξ := Iff.rfl

theorem vecForm_mem_MVec (ξ : D) : vecForm ξ ∈ MVec D := ⟨1, fun _ ↦ ξ, by ext A B; simp⟩

section MVecTheory

variable [CompleteSpace H]

theorem MVec_subset_QA (hD : Dense (D : Set H)) :
    MVec D ⊆ @QA (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; rintro _ ⟨n, ξ, rfl⟩
  refine ⟨fun A ↦ Finset.sum_nonneg fun i _ ↦ Complex.nonneg_iff.mpr
      ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩, fun A X Y ↦ ?_⟩
  simp only [finiteVecForm_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LDHu.coe_qrmul, LDHu.coe_qrmul, coe_star_LDHu, qrmulOp_apply, qrmulOp_apply]
  simpa [inner_conj_symm] using congrArg (starRingEnd ℂ)
    (A.1.inner_apply ⟨X.1.1 (ξ i), LDb.map_mem ⟨X.1.1, X.2⟩ (ξ i)⟩
      ⟨Y.1.1 (ξ i), LDb.map_mem ⟨Y.1.1, Y.2⟩ (ξ i)⟩)

/-- Every finite sum of vector forms is jointly `t^u_*`-continuous (`ℳ_vec ⊆ 𝒫^{t^u_*}`). -/
theorem MVec_subset_PA (hD : Dense (D : Set H)) :
    MVec D ⊆ @PA (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (LDHu.unifStrongStarOpTopology D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; let _ := LDHu.unifStrongStarOpTopology D
  rintro _ ⟨n, ξ, rfl⟩
  let B : {B : Set D // IsGraphBounded B} :=
    ⟨Set.range ξ, isGraphBounded_of_finite (Set.finite_range ξ)⟩
  let p : Seminorm ℂ (LDHu D) := (n : ℝ≥0) • LDHu.seminormFamily D B
  refine ⟨MVec_subset_QA hD ⟨n, ξ, rfl⟩, p,
    continuous_const.mul ((withSeminorms_unifStrongStarOp D).continuous_seminorm B), fun A C ↦ ?_⟩
  rw [finiteVecForm_apply]
  have hle_op : ∀ (Z : LDHu D) (i : Fin n), ‖Z.1 (ξ i)‖ ≤ unifStrongStarOpSeminorm B.1 Z.1 :=
    fun Z i ↦ (by
      rw [unifStrongOpSeminorm_def]; exact le_csSup (B.2.2 Z.1) ⟨ξ i, Set.mem_range_self i, rfl⟩ :
      ‖Z.1 (ξ i)‖ ≤ unifStrongOpSeminorm B.1 Z.1).trans (unifStrongOpSeminorm_le_unifStrongStar _ _)
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hsum : ‖∑ i : Fin n, ⟪C.1 (ξ i), A.1 (ξ i)⟫_ℂ‖ ≤
      (n : ℝ) * (unifStrongStarOpSeminorm B.1 A.1 * unifStrongStarOpSeminorm B.1 C.1) :=
    (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        ((norm_inner_le_norm (𝕜 := ℂ) (C.1 (ξ i)) (A.1 (ξ i))).trans_eq (mul_comm _ _)).trans
          (mul_le_mul (hle_op A i) (hle_op C i) (norm_nonneg _)
            (unifStrongStarOpSeminorm_nonneg _ _)))
  have hnn := mul_nonneg (unifStrongStarOpSeminorm_nonneg B.1 A.1)
    (unifStrongStarOpSeminorm_nonneg B.1 C.1)
  exact hsum.trans ((mul_le_mul_of_nonneg_right hnsq hnn).trans_eq (by
    simp [p, NNReal.smul_def, smul_eq_mul]; ring))

/-- Every finite sum of vector forms belongs to `ℐ_{ℒ†(D)_b}(ℒ†(D, H)_u)`. -/
theorem MVec_subset_IA (hD : Dense (D : Set H)) :
    MVec D ⊆ @IA (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra :=
  (MVec_subset_PA hD).trans (@PA_subset_IA (LDHu D) _ _ _ _ (LDbInLDHu D)
    (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
    (LDHu.unifStrongStarOpTopology D) (LDHu.isLocallyConvexQuasiStarAlgebra hD))

/-- `ℳ_vec` is balanced on `(ℒ†(D, H)_u, ℒ†(D)_b)`. -/
theorem isBalanced_MVec (hD : Dense (D : Set H)) :
    @IsBalanced (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine ⟨MVec_subset_IA hD, fun _ ⟨n, ξ, h⟩ X ↦
    ⟨n, fun i ↦ ⟨X.1.1 (ξ i), LDb.map_mem ⟨X.1.1, X.2⟩ (ξ i)⟩, ?_⟩⟩
  subst h; ext A B; simp only [shiftForm_apply, finiteVecForm_apply, LDHu.coe_qrmul, qrmulOp_apply]

/-- `ℳ_vec` is sufficient on `(ℒ†(D, H)_u, ℒ†(D)_b)`. -/
theorem isSufficient_MVec (hD : Dense (D : Set H)) :
    @IsSufficient (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; refine ⟨isBalanced_MVec hD, fun A hA ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : D, A.1 ξ ≠ 0 := by
    by_contra h; push Not at h; exact hA (Subtype.ext (ext_of_dense hD fun ξ ↦ by simpa using h ξ))
  exact ⟨vecForm ξ, vecForm_mem_MVec ξ, by
    rw [vecForm_apply, re_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hξ)⟩

private theorem finiteVecForm_qrmul_bound (hD : Dense (D : Set H))
    {A : LDHu D} (hA : IsBoundedOnDomain A.1) {n : ℕ} (ξ : Fin n → D) (X Y : LDbInLDHu D) :
    let _ := LDHu.unitalQuasiStarAlgebra hD
    ‖finiteVecForm ξ (qrmul A X) (Y : LDHu D)‖ ≤
      domainOpNorm A.1 * Real.sqrt (finiteVecForm ξ (X : LDHu D) (X : LDHu D)).re *
        Real.sqrt (finiteVecForm ξ (Y : LDHu D) (Y : LDHu D)).re := by
  intro _
  have hre : ∀ Z : LDHu D, (finiteVecForm ξ Z Z).re = ∑ i : Fin n, ‖Z.1 (ξ i)‖ ^ 2 := fun Z ↦ by
    rw [finiteVecForm_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ re_inner_self_eq_norm_sq _
  rw [hre X.1, hre Y.1, finiteVecForm_apply]
  calc ‖∑ i : Fin n, ⟪Y.1.1 (ξ i), (qrmul A X).1 (ξ i)⟫_ℂ‖
      ≤ ∑ i : Fin n, domainOpNorm A.1 * (‖X.1.1 (ξ i)‖ * ‖Y.1.1 (ξ i)‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [LDHu.coe_qrmul, qrmulOp_apply]
          have h1 := norm_inner_le_norm (𝕜 := ℂ) (Y.1.1 (ξ i))
            (A.1 ⟨X.1.1 (ξ i), LDb.map_mem ⟨X.1.1, X.2⟩ (ξ i)⟩)
          have h2 := norm_apply_le_domainOpNorm hA ⟨X.1.1 (ξ i), LDb.map_mem ⟨X.1.1, X.2⟩ (ξ i)⟩
          nlinarith [norm_nonneg (Y.1.1 (ξ i))])
    _ = domainOpNorm A.1 * ∑ i : Fin n, ‖X.1.1 (ξ i)‖ * ‖Y.1.1 (ξ i)‖ := by rw [Finset.mul_sum]
    _ ≤ domainOpNorm A.1 * (Real.sqrt (∑ i : Fin n, ‖X.1.1 (ξ i)‖ ^ 2) *
          Real.sqrt (∑ i : Fin n, ‖Y.1.1 (ξ i)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i ↦ ‖X.1.1 (ξ i)‖) (fun i ↦ ‖Y.1.1 (ξ i)‖)) (domainOpNorm_nonneg A.1)
    _ = _ := by ring

private theorem norm_apply_le_mBoundNorm_MVec (hD : Dense (D : Set H)) {A : LDHu D}
    (hA : @IsMBounded (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) A) (ξ : D) :
    ‖A.1 ξ‖ ≤ @mBoundNorm (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) A * ‖(ξ : H)‖ := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  have h1 := sqrt_form_qrmul_self_le_mBoundNorm (A₀ := LDbInLDHu D) (MVec_subset_IA hD) hA
    (vecForm_mem_MVec ξ) (qunit (LDHu D) (LDbInLDHu D))
  rw [qrmul_qunit] at h1
  rwa [show Real.sqrt (vecForm ξ A A).re = ‖A.1 ξ‖ from by
      rw [vecForm_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl,
    show Real.sqrt (vecForm ξ (qunit (LDHu D) (LDbInLDHu D) : LDHu D)
        (qunit (LDHu D) (LDbInLDHu D) : LDHu D)).re = ‖(ξ : H)‖ from by
      rw [vecForm_apply, LDHu.coe_qunit, idOp_apply, norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl] at h1

/-- The `ℳ_vec`-bounded elements of `ℒ†(D, H)_u` are precisely the bounded operators on `D`
(`main.tex:945`). -/
theorem isMBounded_MVec_iff (hD : Dense (D : Set H)) (A : LDHu D) :
    @IsMBounded (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) A ↔ IsBoundedOnDomain A.1 := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine ⟨fun hA ↦ ⟨mBoundNorm (A₀ := LDbInLDHu D) (MVec D) A, mBoundNorm_nonneg _ _,
    norm_apply_le_mBoundNorm_MVec hD hA⟩, fun hA ↦ ⟨domainOpNorm A.1 + 1,
      by linarith [domainOpNorm_nonneg A.1], fun _ ⟨_, ξ, h⟩ X Y ↦ h ▸ by
        have := finiteVecForm_qrmul_bound hD hA ξ X Y
        have := mul_nonneg (Real.sqrt_nonneg (finiteVecForm ξ (X : LDHu D) (X : LDHu D)).re)
          (Real.sqrt_nonneg (finiteVecForm ξ (Y : LDHu D) (Y : LDHu D)).re)
        nlinarith⟩⟩

/-- Every `Y ∈ ℒ†(D)_b` is `ℳ_vec`-bounded in `ℒ†(D, H)_u`. -/
theorem isMBounded_LDbInLDHu (hD : Dense (D : Set H)) (Y : LDbInLDHu D) :
    @IsMBounded (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) (Y : LDHu D) :=
  (isMBounded_MVec_iff hD Y.1).mpr (LDb.isBounded ⟨Y.1.1, Y.2⟩)

/-- For every bounded `A ∈ ℒ†(D, H)_u`, `‖A‖^{ℳ_vec}_b = domainOpNorm A` (`main.tex:945`). -/
theorem mBoundNorm_MVec_eq_domainOpNorm (hD : Dense (D : Set H))
    {A : LDHu D} (hA : IsBoundedOnDomain A.1) :
    @mBoundNorm (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) A = domainOpNorm A.1 := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  exact le_antisymm (mBoundNorm_le_of_bound (domainOpNorm_nonneg A.1)
      fun _ ⟨_, ξ, h⟩ X Y ↦ h ▸ finiteVecForm_qrmul_bound hD hA ξ X Y)
    (domainOpNorm_le_of_bound (mBoundNorm_nonneg _ _)
      (norm_apply_le_mBoundNorm_MVec hD ((isMBounded_MVec_iff hD A).mpr hA)))

/-- Weak multiplication `◇` with respect to `ℳ_vec` coincides with weak operator multiplication
`□` in `ℒ†(D, H)_u` (`main.tex:947`). -/
theorem isWeakMul_MVec_iff_weakOpMul (hD : Dense (D : Set H)) (A B C : LDHu D) :
    @IsWeakMul (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) A B C ↔
      WeakOpMul A.1 B.1 C.1 := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine ⟨fun hW ξ η ↦ ?_, fun hW _ ⟨_, ξ, h⟩ X Y ↦ ?_⟩
  · have hF0 : ∀ ζ : D, ⟪C.1 ζ, (ζ : H)⟫_ℂ - ⟪B.1 ζ, A.1.adj ζ⟫_ℂ = 0 := fun ζ ↦ by
      have h := hW (vecForm ζ) (vecForm_mem_MVec ζ) (qunit _ _) (qunit _ _)
      rw [qrmul_qunit, qrmul_qunit, qrmul_qunit, vecForm_apply, vecForm_apply, LDHu.coe_qunit,
        idOp_apply, coe_star_LDHu, star_apply] at h
      exact sub_eq_zero.mpr (by simpa [inner_conj_symm] using (congrArg (starRingEnd ℂ) h).symm)
    let F : D → D → ℂ := fun u v ↦ ⟪C.1 u, (v : H)⟫_ℂ - ⟪B.1 u, A.1.adj v⟫_ℂ
    have hexp : ∀ (c : ℂ), F (ξ + c • η) (ξ + c • η) =
        F ξ ξ + c * F ξ η + star c * F η ξ + (star c * c) * F η η := fun c ↦ by
      simp only [F, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.star_def]; ring
    have he1 := hexp 1; have he2 := hexp (-1)
    have he3 := hexp Complex.I; have he4 := hexp (-Complex.I)
    simp only [one_smul, neg_smul, F, hF0, star_one, star_neg, Complex.star_def, Complex.conj_I,
      one_mul, neg_mul, mul_zero, add_zero, zero_add] at he1 he2 he3 he4
    have hsum : F ξ η + F η ξ = 0 := by linear_combination -(1 / 2 : ℂ) * he1 + (1 / 2 : ℂ) * he2
    have hdiff := (mul_eq_zero.mp (show Complex.I * (F ξ η - F η ξ) = 0 by
      linear_combination -(1 / 2 : ℂ) * he3 + (1 / 2 : ℂ) * he4)).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * hsum + (1 / 2 : ℂ) * hdiff)
  · subst h; simp only [finiteVecForm_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LDHu.coe_qrmul, LDHu.coe_qrmul, LDHu.coe_qrmul, coe_star_LDHu,
      qrmulOp_apply, qrmulOp_apply, qrmulOp_apply, star_apply]
    simpa [inner_conj_symm] using (congrArg (starRingEnd ℂ)
      (hW ⟨X.1.1 (ξ i), LDb.map_mem ⟨X.1.1, X.2⟩ (ξ i)⟩
        ⟨Y.1.1 (ξ i), LDb.map_mem ⟨Y.1.1, Y.2⟩ (ξ i)⟩)).symm

omit [CompleteSpace H] in
private theorem isBoundedFormSet_image_vecForm {B : Set D} (hB : IsGraphBounded B) :
    IsBoundedFormSet (MVec D) (Set.image vecForm B) :=
  ⟨fun _ ⟨ξ, _, hr⟩ ↦ hr ▸ vecForm_mem_MVec ξ, fun A ↦ by
    rcases hB.2 A.1 with ⟨M, hM⟩
    refine ⟨(max M 0) ^ 2, fun _ ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ h ▸ ?_⟩
    dsimp only; rw [vecForm_apply, re_inner_self_eq_norm_sq]
    have h1 : ‖A.1 ξ‖ ≤ max M 0 := (hM ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
    nlinarith [norm_nonneg (A.1 ξ), le_max_right M 0]⟩

omit [CompleteSpace H] in
private theorem pUpperVal_image_vecForm (B : Set D) (Z : LDHu D) :
    pUpperVal (Set.image vecForm B) Z = unifStrongOpSeminorm B Z.1 := by
  rw [unifStrongOpSeminorm_def, pUpperVal_def, Set.image_image]; congr 1; ext r
  simp only [Set.mem_image, vecForm_apply]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [show Real.sqrt (⟪Z.1 ξ, Z.1 ξ⟫_ℂ).re = ‖Z.1 ξ‖ from by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl]

/-- On `ℒ†(D, H)_u`, `τ^𝔉_*` for `ℳ_vec` is finer than `t^u_*` (`t^u_* ⪯ τ^𝔉_*`) for every
dense `D ≤ H`. -/
theorem tauFormStarTopology_MVec_le_unifStrongStarOp (hD : Dense (D : Set H)) :
    @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (MVec D) (MVec_subset_QA hD) ≤
      LDHu.unifStrongStarOpTopology D := by
  let _ := LDHu.unitalQuasiStarAlgebra hD; rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_tauFormStar (A₀ := LDbInLDHu D) (MVec D) (MVec_subset_QA hD))
    (withSeminorms_unifStrongStarOp D) (LinearMap.id : LDHu D →ₗ[ℂ] LDHu D) fun B ↦ ?_
  refine ⟨{⟨Set.image vecForm B.1, isBoundedFormSet_image_vecForm B.2⟩}, 1, fun A ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauFormStarSeminorms_apply, pStarSeminorm_apply, pStarVal_def, LDHu.seminormFamily_apply,
    unifStrongStarOpSeminorm_def]
  rw [pUpperVal_image_vecForm B.1 A, ← coe_star_LDHu, pUpperVal_image_vecForm B.1 (star A)]

/-- Upper bound for `p^ℱ(Z)` in terms of `domainOpNorm Z` when the unit ball is graph-bounded. -/
private theorem exists_bound_pUpperVal_le_domainOpNorm (hD : Dense (D : Set H))
    (hB₁ : IsGraphBounded {ξ : D | ‖(ξ : H)‖ ≤ 1}) (F : BoundedFormSets (MVec D)) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ Z : LDHu D, pUpperVal F.1 Z ≤ Real.sqrt M0 * domainOpNorm Z.1 := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let e : LDHu D := (qunit (LDHu D) (LDbInLDHu D) : LDHu D)
  have hbdI := F.2.2 e; let M0 : ℝ := max (Classical.choose hbdI) 0
  refine ⟨M0, le_max_right _ _, fun Z ↦ pUpperVal_le
    (mul_nonneg (Real.sqrt_nonneg M0) (domainOpNorm_nonneg Z.1)) fun φ hφ ↦ ?_⟩
  rcases F.2.1 hφ with ⟨n, ξ, rfl⟩
  have hI_le : ∑ i : Fin n, ‖(ξ i : H)‖ ^ 2 ≤ M0 := by
    have h := (Classical.choose_spec hbdI ⟨_, hφ, rfl⟩).trans (le_max_left _ 0)
    dsimp only [e] at h; rw [LDHu.finiteVecForm_apply, Complex.re_sum] at h
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [LDHu.coe_qunit, idOp_apply, re_inner_self_eq_norm_sq]).symm.trans_le h
  have hsq_le : (LDHu.finiteVecForm ξ Z Z).re ≤ M0 * (domainOpNorm Z.1) ^ 2 := by
    rw [LDHu.finiteVecForm_apply, Complex.re_sum]
    have hle_sum : ∑ i : Fin n, (⟪Z.1 (ξ i), Z.1 (ξ i)⟫_ℂ).re ≤
        (domainOpNorm Z.1) ^ 2 * ∑ i : Fin n, ‖(ξ i : H)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := norm_apply_le_domainOpNorm
        (isBoundedOnDomain_of_isGraphBounded_unitBall hB₁ Z.1) (ξ i)
      rw [re_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg (Z.1 (ξ i)), mul_self_le_mul_self (norm_nonneg _) h1]
    nlinarith [sq_nonneg (domainOpNorm Z.1)]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (by rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq (domainOpNorm_nonneg Z.1)])

/-- Whenever `{ξ : D | ‖ξ‖ ≤ 1}` is graph-bounded in `D`, `t^u_* = τ^𝔉_*` on `ℒ†(D, H)_u`. -/
private theorem unifStrongStarOpTopology_eq_tauFormStar_of_isGraphBounded_unitBall
    (hD : Dense (D : Set H)) (hB₁ : IsGraphBounded {ξ : D | ‖(ξ : H)‖ ≤ 1}) :
    LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine le_antisymm ?_ (LDHu.tauFormStarTopology_MVec_le_unifStrongStarOp hD)
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded (LDHu.withSeminorms_unifStrongStarOp D)
    (withSeminorms_tauFormStar (A₀ := LDbInLDHu D) (LDHu.MVec D) (LDHu.MVec_subset_QA hD))
    (LinearMap.id : LDHu D →ₗ[ℂ] LDHu D) fun F ↦ ?_
  let B₁ : {B : Set D // IsGraphBounded B} := ⟨{ξ : D | ‖(ξ : H)‖ ≤ 1}, hB₁⟩
  obtain ⟨M0, _, hupper⟩ := exists_bound_pUpperVal_le_domainOpNorm hD hB₁ F
  refine ⟨{B₁}, ⟨Real.sqrt M0, Real.sqrt_nonneg M0⟩, fun A ↦ ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
    tauFormStarSeminorms_apply, pStarSeminorm_apply, pStarVal_def]
  change max (pUpperVal F.1 A) (pUpperVal F.1 (star A)) ≤ Real.sqrt M0 * LDHu.seminormFamily D B₁ A
  have hunif_unit : ∀ X : LDH D, unifStrongOpSeminorm B₁.1 X = domainOpNorm X := fun X ↦ by
    rw [unifStrongOpSeminorm_def, domainOpNorm_def]; congr 1; ext r; simp [B₁, eq_comm]
  rw [LDHu.seminormFamily_apply, unifStrongStarOpSeminorm_def, hunif_unit, hunif_unit]
  exact max_le
    ((hupper A).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg M0)))
    ((hupper (star A)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg M0)))

/-- Whenever `t^u_* = τ^𝔉_*` on `ℒ†(D, H)_u`, their canonical uniformities coincide. -/
theorem unifStrongStarOpUniformSpace_eq_tauFormStar (hD : Dense (D : Set H))
    (htop : LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD)) :
    LDHu.unifStrongStarOpUniformSpace D =
      @tauFormStarUniformSpace (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  apply UniformSpace.ext; rw [uniformity_tauFormStarUniformSpace]
  have hG : @uniformity (LDH D) (LDH.unifStrongStarOpUniformSpace D) =
      Filter.comap (fun p : LDH D × LDH D ↦ p.2 - p.1)
        (@nhds (LDH D) (LDH.unifStrongStarOpTopology D) 0) := by
    let _ := LDH.unifStrongStarOpUniformSpace D
    have _ : IsTopologicalAddGroup (LDH D) :=
      (withSeminorms_unifStrongStarOpTopology D).isTopologicalAddGroup
    have _ : IsUniformAddGroup (LDH D) := isUniformAddGroup_of_addCommGroup
    simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' (LDH D)
  change Filter.comap (Prod.map Subtype.val Subtype.val)
    (@uniformity (LDH D) (LDH.unifStrongStarOpUniformSpace D)) = _
  rw [hG, Filter.comap_comap, show (fun p : LDH D × LDH D ↦ p.2 - p.1) ∘
      Prod.map (Subtype.val : LDHu D → LDH D) Subtype.val =
      Subtype.val ∘ (fun p : LDHu D × LDHu D ↦ p.2 - p.1) from rfl, ← Filter.comap_comap,
    show (0 : LDH D) = ((0 : LDHu D) : LDH D) from rfl,
    ← @nhds_induced _ _ (LDH.unifStrongStarOpTopology D) Subtype.val 0]
  exact congrArg (Filter.comap _) (by rw [← htop])

/-- Example 6.3 (`main.tex:947`): Condition `(C)` holds for `ℳ_vec` on `ℒ†(D, H)_u` for every
dense `D ≤ H` whose `t^u_*`-closure contains `B(H)`. -/
private theorem conditionC_MVec_of_clm_mem (hD : Dense (D : Set H))
    (hclm : ∀ T : H →L[ℂ] H, ofCLM D T ∈ LDHu D) :
    @ConditionC (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (LDHu.MVec D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  intro A hA B hB
  have hA' : IsBoundedOnDomain A.1 := (LDHu.isMBounded_MVec_iff hD A).mp hA
  have hB' : IsBoundedOnDomain B.1 := (LDHu.isMBounded_MVec_iff hD B).mp hB
  let T := extendCLM hD hA' * extendCLM hD hB'
  let C : LDHu D := ⟨ofCLM D T, hclm T⟩
  have hW : IsWeakMul (A₀ := LDbInLDHu D) (LDHu.MVec D) A B C :=
    (LDHu.isWeakMul_MVec_iff_weakOpMul hD A B C).mpr
      ((weakOpMul_iff_extendCLM_mul hD hA' hB' (ofCLM_isBoundedOnDomain D T)).mpr
        (extendCLM_ofCLM hD T _))
  exact ⟨C, hW, fun _ hC' ↦ isWeakMul_unique (LDHu.isSufficient_MVec hD) hC' hW⟩

/-- Example 6.3 (`main.tex:944-948`): Strong well-behavedness of `ℳ_vec` on `ℒ†(D, H)_u` for
dense `D ≤ H` with `B(H) ⊆ ℒ†(D, H)_u` and `t^u_* = τ^𝔉_*`. -/
private theorem isStronglyWellBehaved_MVec_of_clm_mem (hD : Dense (D : Set H))
    (hclm : ∀ T : H →L[ℂ] H, ofCLM D T ∈ LDHu D)
    (htop : LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD)) :
    let _ := LDHu.unitalQuasiStarAlgebra hD
    IsStronglyWellBehaved (A₀ := LDbInLDHu D) (LDHu.MVec D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  exact
    { sufficient := LDHu.isSufficient_MVec hD
      subalgebra_mBounded := LDHu.isMBounded_LDbInLDHu hD
      conditionC := LDHu.conditionC_MVec_of_clm_mem hD hclm
      complete := (LDHu.unifStrongStarOpUniformSpace_eq_tauFormStar hD htop) ▸
        LDHu.completeSpace D }

/-- Example 6.3 (`main.tex:944`): `(ℒ†(D, H)_u[t^u_*], ℒ†(D)_b)` is a locally convex quasi
GA\*-algebra for dense `D ≤ H` with `B(H) ⊆ ℒ†(D, H)_u` and `t^u_* = τ^𝔉_*`. -/
private theorem isLocallyConvexQuasiGAStarAlgebra_of_clm_mem (hD : Dense (D : Set H))
    (hclm : ∀ T : H →L[ℂ] H, ofCLM D T ∈ LDHu D)
    (htop : LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD)) :
    let _ := LDHu.unitalQuasiStarAlgebra hD
    let _ := LDHu.unifStrongStarOpTopology D
    IsLocallyConvexQuasiGAStarAlgebra (LDHu D) (LDbInLDHu D) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let _ := LDHu.unifStrongStarOpTopology D
  exact
    { locallyConvex := LDHu.isLocallyConvexQuasiStarAlgebra hD
      exists_wellBehaved := ⟨LDHu.MVec D, LDHu.isStronglyWellBehaved_MVec_of_clm_mem hD hclm htop,
        htop⟩ }

/-- Example 6.3 (`main.tex:945`): Canonical \*-algebra isomorphism
`A^{ℳ_vec}_b ≃⋆ₐ[ℂ] (H →L[ℂ] H)` for dense `D ≤ H` with `B(H) ⊆ ℒ†(D, H)_u` and `t^u_* = τ^𝔉_*`. -/
private noncomputable def bddsStarAlgEquivCLM_of_clm_mem (hD : Dense (D : Set H))
    (hclm : ∀ T : H →L[ℂ] H, ofCLM D T ∈ LDHu D)
    (htop : LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD)) :
    let _ := LDHu.unitalQuasiStarAlgebra hD
    let _ := thm_6_6_c_cstarAlgebra (LDHu.isStronglyWellBehaved_MVec_of_clm_mem hD hclm htop)
    BoundedElem (A₀ := LDbInLDHu D) (LDHu.MVec D) ≃⋆ₐ[ℂ] (H →L[ℂ] H) := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let hWB := LDHu.isStronglyWellBehaved_MVec_of_clm_mem hD hclm htop
  let _ := thm_6_6_c_cstarAlgebra hWB
  have hbnd : ∀ a : BoundedElem (A₀ := LDbInLDHu D) (LDHu.MVec D), IsBoundedOnDomain a.val.1.1 :=
    fun a ↦ (LDHu.isMBounded_MVec_iff hD a.val.1).mp (mem_bddsSubmodule_iff.mp a.val.2)
  exact
    { toFun := fun a ↦ extendCLM hD (hbnd a)
      invFun := fun T ↦ ⟨⟨⟨ofCLM D T, hclm T⟩, mem_bddsSubmodule_iff.mpr
        ((LDHu.isMBounded_MVec_iff hD ⟨ofCLM D T, hclm T⟩).mpr (ofCLM_isBoundedOnDomain D T))⟩⟩
      left_inv := fun a ↦ BoundedElem.ext (Subtype.ext (Subtype.ext (ofCLM_extendCLM hD (hbnd a))))
      right_inv := fun T ↦ extendCLM_ofCLM hD T _
      map_mul' := fun a b ↦ by
        have hW := isWeakMul_bddsWeakMul (LDHu.MVec_subset_IA hD)
          (LDHu.conditionC_MVec_of_clm_mem hD hclm) a.val b.val
        let T := extendCLM hD (hbnd a) * extendCLM hD (hbnd b)
        let C : LDHu D := ⟨ofCLM D T, hclm T⟩
        have hC := (LDHu.isWeakMul_MVec_iff_weakOpMul hD a.val.1 b.val.1 C).mpr
          ((weakOpMul_iff_extendCLM_mul hD (hbnd a) (hbnd b)
            (ofCLM_isBoundedOnDomain D T)).mpr (extendCLM_ofCLM hD T _))
        have heq : (a * b).val.1 = C :=
          (congrArg Subtype.val (thm_6_6_c_mul hWB a b)).trans
            (isWeakMul_unique (LDHu.isSufficient_MVec hD) hW hC)
        exact extendCLM_unique hD (hbnd (a * b)) T fun ξ ↦
          (congrFun (congrArg (fun X : LDHu D ↦ (X.1 : D → H)) heq) ξ).symm
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun u ↦
        (denseRange_subtypeL_local hD).induction_on u
          (isClosed_eq (extendCLM hD (hbnd (a + b))).continuous
            (extendCLM hD (hbnd a) + extendCLM hD (hbnd b)).continuous) fun ξ ↦ by
          change extendCLM hD (hbnd (a + b)) (ξ : H) =
            extendCLM hD (hbnd a) (ξ : H) + extendCLM hD (hbnd b) (ξ : H)
          rw [extendCLM_apply_coe, extendCLM_apply_coe, extendCLM_apply_coe]
          exact congrFun (congrArg (fun X : bddsSubmodule (A₀ := LDbInLDHu D) (LDHu.MVec D) ↦
            (X.1.1 : D → H)) (thm_6_6_c_add hWB a b)) ξ
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun u ↦
        (denseRange_subtypeL_local hD).induction_on u
          (isClosed_eq (extendCLM hD (hbnd (c • a))).continuous
            (c • extendCLM hD (hbnd a)).continuous) fun ξ ↦ by
          change extendCLM hD (hbnd (c • a)) (ξ : H) = c • extendCLM hD (hbnd a) (ξ : H)
          rw [extendCLM_apply_coe, extendCLM_apply_coe]
          exact congrFun (congrArg (fun X : bddsSubmodule (A₀ := LDbInLDHu D) (LDHu.MVec D) ↦
            (X.1.1 : D → H)) (thm_6_6_c_smul hWB c a)) ξ
      map_star' := fun a ↦ extendCLM_unique hD (hbnd (star a)) (star (extendCLM hD (hbnd a)))
        fun ξ ↦ by
          rw [← extendCLM_star hD (hbnd a),
            extendCLM_apply_coe hD (isBoundedOnDomain_star_of_isBoundedOnDomain hD (hbnd a)) ξ]
          have hst := congrFun (congrArg (fun X : bddsSubmodule (A₀ := LDbInLDHu D) (LDHu.MVec D) ↦
            (X.1.1 : D → H)) (thm_6_6_c_star hWB a)) ξ
          rw [coe_bddsStar] at hst
          exact hst.symm }

/-- `LDHu.bddsStarAlgEquivCLM_of_clm_mem` is an isometry (`‖e a‖ = ‖a‖`). -/
private theorem norm_bddsStarAlgEquivCLM_of_clm_mem (hD : Dense (D : Set H))
    (hclm : ∀ T : H →L[ℂ] H, ofCLM D T ∈ LDHu D)
    (htop : LDHu.unifStrongStarOpTopology D =
      @tauFormStarTopology (LDHu D) _ _ _ _ (LDbInLDHu D)
        (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (LDHu.MVec D) (LDHu.MVec_subset_QA hD))
    (a : @BoundedElem (LDHu D) _ _ _ _ (LDbInLDHu D)
      (LDHu.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (LDHu.MVec D)) :
    let _ := LDHu.unitalQuasiStarAlgebra hD
    let _ := thm_6_6_c_cstarAlgebra (LDHu.isStronglyWellBehaved_MVec_of_clm_mem hD hclm htop)
    ‖LDHu.bddsStarAlgEquivCLM_of_clm_mem hD hclm htop a‖ = ‖a‖ := by
  let _ := LDHu.unitalQuasiStarAlgebra hD
  let hWB := LDHu.isStronglyWellBehaved_MVec_of_clm_mem hD hclm htop
  let _ := thm_6_6_c_cstarAlgebra hWB
  have hbnd : IsBoundedOnDomain a.val.1.1 :=
    (LDHu.isMBounded_MVec_iff hD a.val.1).mp (mem_bddsSubmodule_iff.mp a.val.2)
  dsimp only
  rw [thm_6_6_c_norm hWB a]
  change ‖extendCLM hD hbnd‖ = bddsNorm a.val
  rw [opNorm_extendCLM_eq_domainOpNorm hD hbnd, bddsNorm_coe,
    LDHu.mBoundNorm_MVec_eq_domainOpNorm hD hbnd]

end MVecTheory
end LDHu

/-! ## Section 6 (Example 6.3, `D = ⊤`): Unconditional Corollaries -/

section TopDomain

theorem unifStrongOpSeminorm_unitBall_top (X : LDH (⊤ : Submodule ℂ H)) :
    unifStrongOpSeminorm {ξ : (⊤ : Submodule ℂ H) | ‖(ξ : H)‖ ≤ 1} X = domainOpNorm X := by
  rw [unifStrongOpSeminorm_def, domainOpNorm_def]; congr 1; ext r; simp [eq_comm]

variable [CompleteSpace H]

/-- Hellinger–Toeplitz theorem via the Closed Graph Theorem: every `X ∈ ℒ†(⊤, H)` is bounded on
the entire Hilbert space `H`. -/
theorem isBoundedOnDomain_top (X : LDH (⊤ : Submodule ℂ H)) : IsBoundedOnDomain X := by
  let T : H →ₗ[ℂ] H :=
    { toFun := fun u ↦ X ⟨u, Submodule.mem_top⟩
      map_add' := fun u v ↦ X.toLinearMap.map_add ⟨u, Submodule.mem_top⟩ ⟨v, Submodule.mem_top⟩
      map_smul' := fun c u ↦ X.toLinearMap.map_smul c ⟨u, Submodule.mem_top⟩ }
  have hclosed : IsClosed (T.graph : Set (H × H)) := by
    rw [show (T.graph : Set (H × H)) =
        ⋂ v : H, {p : H × H | ⟪p.2, v⟫_ℂ = ⟪p.1, X.adj ⟨v, Submodule.mem_top⟩⟫_ℂ} from by
      ext ⟨u, w⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨by rintro rfl v; exact X.inner_apply ⟨u, Submodule.mem_top⟩ ⟨v, Submodule.mem_top⟩,
        fun h ↦ ext_inner_right ℂ fun v ↦
          (h v).trans (X.inner_apply ⟨u, Submodule.mem_top⟩ ⟨v, Submodule.mem_top⟩).symm⟩]
    exact isClosed_iInter fun _ ↦
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  let Tclm : H →L[ℂ] H := ContinuousLinearMap.ofIsClosedGraph hclosed
  exact ⟨‖Tclm‖, norm_nonneg _, fun ξ ↦ Tclm.le_opNorm (ξ : H)⟩

/-- On `D = ⊤`, every operator in `ℒ†(⊤, H)` belongs to `ℒ†(⊤)_b`. -/
theorem mem_LDb_top (X : LDH (⊤ : Submodule ℂ H)) : X ∈ LDb (⊤ : Submodule ℂ H) :=
  mem_LDb_iff.mpr ⟨mem_LD_iff.mpr ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top⟩,
    isBoundedOnDomain_top X, isBoundedOnDomain_top (star X)⟩

theorem LDb_top_eq_top : LDb (⊤ : Submodule ℂ H) = ⊤ := eq_top_iff.mpr fun X _ ↦ mem_LDb_top X

theorem LDHu_top_eq_top : LDHu (⊤ : Submodule ℂ H) = ⊤ :=
  eq_top_iff.mpr fun X _ ↦ LDb_le_LDHu (⊤ : Submodule ℂ H) (mem_LDb_top X)

omit [CompleteSpace H] in
/-- The full Hilbert space `(⊤ : Submodule ℂ H)` is dense in `H`. -/
theorem dense_top_submodule : Dense ((⊤ : Submodule ℂ H) : Set H) :=
  (dense_univ : Dense (Set.univ : Set H)).mono fun _ _ ↦ trivial

/-- Conversion `ℒ†(⊤, H) → (H →L[ℂ] H)` via Hellinger–Toeplitz. -/
noncomputable def toCLMTop (X : LDH (⊤ : Submodule ℂ H)) : H →L[ℂ] H :=
  extendCLM (dense_top_submodule (H := H)) (isBoundedOnDomain_top X)

/-- Conversion `(H →L[ℂ] H) → ℒ†(⊤, H)`. -/
noncomputable def ofCLMTop (T : H →L[ℂ] H) : LDH (⊤ : Submodule ℂ H) :=
  ofCLM (⊤ : Submodule ℂ H) T

@[simp]
theorem toCLMTop_apply (X : LDH (⊤ : Submodule ℂ H)) (u : H) :
    toCLMTop X u = X ⟨u, Submodule.mem_top⟩ :=
  extendCLM_apply_coe (dense_top_submodule (H := H)) (isBoundedOnDomain_top X) ⟨u, trivial⟩

@[simp]
theorem ofCLMTop_apply (T : H →L[ℂ] H) (ξ : (⊤ : Submodule ℂ H)) :
    ofCLMTop T ξ = T (ξ : H) := by rfl

@[simp]
theorem toCLMTop_ofCLMTop (T : H →L[ℂ] H) : toCLMTop (ofCLMTop T) = T :=
  extendCLM_ofCLM _ T _

@[simp]
theorem ofCLMTop_toCLMTop (X : LDH (⊤ : Submodule ℂ H)) : ofCLMTop (toCLMTop X) = X :=
  ofCLM_extendCLM _ _

/-- The unit ball `{ξ : ⊤ | ‖ξ‖ ≤ 1}` is graph-bounded in `D = ⊤`. -/
theorem isGraphBounded_unitBall_top : IsGraphBounded {ξ : (⊤ : Submodule ℂ H) | ‖(ξ : H)‖ ≤ 1} :=
  ⟨⟨1, fun _ ⟨_, hξ, hr⟩ ↦ hr ▸ hξ⟩, fun X ↦ ⟨domainOpNorm X, fun _ ⟨ξ, hξ, h⟩ ↦ h ▸
    (norm_apply_le_domainOpNorm (isBoundedOnDomain_top X) ξ).trans
      ((mul_le_mul_of_nonneg_left hξ (domainOpNorm_nonneg X)).trans_eq (mul_one _))⟩⟩

/-- On `D = ⊤`, the uniform strong\* topology `t^u_*` on `ℒ†(⊤, H)_u` equals `τ^𝔉_*` for
`ℳ_vec` (`main.tex:944`). -/
theorem LDHu.unifStrongStarOpTopology_top_eq_tauFormStar :
    LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H) =
      @tauFormStarTopology (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.MVec (⊤ : Submodule ℂ H))
        (LDHu.MVec_subset_QA (dense_top_submodule (H := H))) :=
  LDHu.unifStrongStarOpTopology_eq_tauFormStar_of_isGraphBounded_unitBall
    (dense_top_submodule (H := H)) isGraphBounded_unitBall_top

/-- Condition `(C)` for `ℳ_vec` on `ℒ†(⊤, H)_u` (`main.tex:947`). -/
theorem LDHu.conditionC_MVec_top :
    @ConditionC (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (LDHu.MVec (⊤ : Submodule ℂ H)) :=
  LDHu.conditionC_MVec_of_clm_mem (dense_top_submodule (H := H))
    fun T ↦ LDb_le_LDHu _ (mem_LDb_top (ofCLM _ T))

/-- Strong well-behavedness of `ℳ_vec` on `ℒ†(⊤, H)_u` (`main.tex:944-948`). -/
theorem LDHu.isStronglyWellBehaved_MVec_top :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    IsStronglyWellBehaved (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (LDHu.MVec (⊤ : Submodule ℂ H)) :=
  LDHu.isStronglyWellBehaved_MVec_of_clm_mem (dense_top_submodule (H := H))
    (fun T ↦ LDb_le_LDHu _ (mem_LDb_top (ofCLM _ T)))
    LDHu.unifStrongStarOpTopology_top_eq_tauFormStar

/-- Example 6.3 (`main.tex:943-950`, `D = ⊤`): `(ℒ†(⊤, H)_u[t^u_*], ℒ†(⊤)_b)` is a locally convex
quasi GA\*-algebra with respect to `ℳ_vec`. -/
theorem LDHu.isLocallyConvexQuasiGAStarAlgebra_top :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ H)
    IsLocallyConvexQuasiGAStarAlgebra (LDHu (⊤ : Submodule ℂ H)) (LDbInLDHu (⊤ : Submodule ℂ H)) :=
  LDHu.isLocallyConvexQuasiGAStarAlgebra_of_clm_mem (dense_top_submodule (H := H))
    (fun T ↦ LDb_le_LDHu _ (mem_LDb_top (ofCLM _ T)))
    LDHu.unifStrongStarOpTopology_top_eq_tauFormStar

/-- Example 6.3 (`main.tex:945`): Canonical \*-algebra isomorphism
`A^{ℳ_vec}_b ≃⋆ₐ[ℂ] (H →L[ℂ] H)` for `D = ⊤`, preserving the C\*-norm (`‖e a‖ = ‖a‖`). -/
noncomputable def LDHu.bddsTopStarAlgEquivCLM :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := thm_6_6_c_cstarAlgebra (LDHu.isStronglyWellBehaved_MVec_top (H := H))
    BoundedElem (A₀ := LDbInLDHu (⊤ : Submodule ℂ H)) (LDHu.MVec (⊤ : Submodule ℂ H)) ≃⋆ₐ[ℂ]
      (H →L[ℂ] H) :=
  LDHu.bddsStarAlgEquivCLM_of_clm_mem (dense_top_submodule (H := H))
    (fun T ↦ LDb_le_LDHu _ (mem_LDb_top (ofCLM _ T)))
    LDHu.unifStrongStarOpTopology_top_eq_tauFormStar

/-- `LDHu.bddsTopStarAlgEquivCLM` is an isometry (`‖e a‖ = ‖a‖`). -/
theorem LDHu.norm_bddsTopStarAlgEquivCLM
    (a : @BoundedElem (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
      (LDHu.MVec (⊤ : Submodule ℂ H))) :
    let _ := LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))
    let _ := thm_6_6_c_cstarAlgebra (LDHu.isStronglyWellBehaved_MVec_top (H := H))
    ‖LDHu.bddsTopStarAlgEquivCLM a‖ = ‖a‖ :=
  LDHu.norm_bddsStarAlgEquivCLM_of_clm_mem (dense_top_submodule (H := H))
    (fun T ↦ LDb_le_LDHu _ (mem_LDb_top (ofCLM _ T)))
    LDHu.unifStrongStarOpTopology_top_eq_tauFormStar a

/-- On `D = ⊤`, the lower and upper form topologies induced by `ℳ_vec` coincide on
`ℒ†(⊤, H)_u` (`τ_𝔉 = τ^𝔉`, Proposition 5.4 hypothesis). -/
theorem LDHu.tauFormLowerTopology_top_eq_tauFormUpper :
    @tauFormLowerTopology (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
      (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H)))
      (LDHu.MVec (⊤ : Submodule ℂ H)) (LDHu.MVec_subset_QA (dense_top_submodule (H := H))) =
      @tauFormUpperTopology (LDHu (⊤ : Submodule ℂ H)) _ _ _ _ (LDbInLDHu (⊤ : Submodule ℂ H))
        (LDHu.unitalQuasiStarAlgebra (dense_top_submodule (H := H))).toQuasiStarAlgebra
        (LDHu.MVec (⊤ : Submodule ℂ H))
        (LDHu.MVec_subset_QA (dense_top_submodule (H := H))) := by
  let T : Submodule ℂ H := ⊤; let hD := dense_top_submodule (H := H)
  let _ := LDHu.unitalQuasiStarAlgebra hD
  refine le_antisymm ?_ (tauFormUpperTopology_le_tauFormLowerTopology _ _)
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_tauFormLower (A₀ := LDbInLDHu T) (LDHu.MVec T) (LDHu.MVec_subset_QA hD))
    (withSeminorms_tauFormUpper (A₀ := LDbInLDHu T) (LDHu.MVec T) (LDHu.MVec_subset_QA hD))
    (LinearMap.id : LDHu T →ₗ[ℂ] LDHu T) (Seminorm.IsBounded.of_real fun F ↦ ?_)
  let GSet : Set (SesquilinearForm (LDHu T)) := Set.image LDHu.vecForm {ξ : T | ‖(ξ : H)‖ ≤ 1}
  have hGSet := LDHu.isBoundedFormSet_image_vecForm (D := T) isGraphBounded_unitBall_top
  obtain ⟨M0, _, hupper⟩ :=
    LDHu.exists_bound_pUpperVal_le_domainOpNorm hD isGraphBounded_unitBall_top F
  refine ⟨{⟨GSet, hGSet⟩}, 2 * Real.sqrt M0, fun A ↦ ?_⟩
  simp only [Finset.sup_singleton, LinearMap.id_apply, tauFormUpperSeminorms_apply,
    tauFormLowerSeminorms_apply, pUpperSeminorm_apply, pLowerSeminorm_apply]
  let pG := pLowerVal (A₀ := LDbInLDHu T) GSet A
  let Q : T → T → ℂ := fun u v ↦ ⟪(v : H), A.1.toLinearMap u⟫_ℂ
  have hpol (u v : T) : (4 : ℂ) * Q u v = Q (u + v) (u + v) - Q (u - v) (u - v) +
      Complex.I * (Q (u + Complex.I • v) (u + Complex.I • v) -
        Q (u - Complex.I • v) (u - Complex.I • v)) := by
    simp only [Q, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, map_add,
      map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination (2 * ⟪(v : H), A.1.toLinearMap u⟫_ℂ -
      2 * ⟪(u : H), A.1.toLinearMap v⟫_ℂ) * Complex.I_sq
  have hQ_rsmul (a b : ℝ) (u v : T) :
      Q (((a : ℝ) : ℂ) • u) (((b : ℝ) : ℂ) • v) = (b : ℂ) * ((a : ℂ) * Q u v) := by
    dsimp only [Q]; rw [Submodule.coe_smul_of_tower]
    rw [A.1.toLinearMap.map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hunit (u : T) (hu : (u : H) ≠ 0) : ‖((((‖(u : H)‖⁻¹ : ℝ) : ℂ) • u : T) : H)‖ = 1 := by
    rw [Submodule.coe_smul_of_tower, norm_smul,
      Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hQ_diag (w : T) : ‖Q w w‖ ≤ ‖(w : H)‖ ^ 2 * pG := by
    by_cases hw0 : (w : H) = 0
    · have hw : w = 0 := Subtype.ext hw0; subst hw; simp [Q]
    · have hw_pos : 0 < ‖(w : H)‖ := norm_pos_iff.mpr hw0
      let w₀ : T := ((‖(w : H)‖⁻¹ : ℝ) : ℂ) • w
      have hinv := le_pLowerVal (LDHu.MVec_subset_QA hD) hGSet ⟨w₀, (hunit w hw0).le, rfl⟩ A
      rw [LDHu.vecForm_apply, LDHu.coe_qunit, idOp_apply] at hinv; change ‖Q w₀ w₀‖ ≤ pG at hinv
      rwa [hQ_rsmul, norm_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        ← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hw_pos)] at hinv
  have hlower : domainOpNorm A.1 ≤ 2 * pG := by
    refine domainOpNorm_le_of_bound (mul_nonneg (by norm_num) (pLowerVal_nonneg _ _)) fun ξ ↦ ?_
    by_cases hAξ0 : A.1 ξ = 0
    · rw [hAξ0, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (pLowerVal_nonneg _ _)) (norm_nonneg _)
    · have hξ0 : (ξ : H) ≠ 0 := fun h ↦ hAξ0 (by have hξ : ξ = 0 := Subtype.ext h; simp [hξ])
      have hξ_pos : 0 < ‖(ξ : H)‖ := norm_pos_iff.mpr hξ0
      let x : T := ((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • ξ; let hy0 : T := ⟨A.1 ξ, Submodule.mem_top⟩
      let y : T := ((‖A.1 ξ‖⁻¹ : ℝ) : ℂ) • hy0
      have hpair (u v : T) (hu : ‖(u : H)‖ = 1) (hv : ‖(v : H)‖ = 1) :
          ‖Q (u + v) (u + v)‖ + ‖Q (u - v) (u - v)‖ ≤ 4 * pG := by
        have hpar : ‖((u + v : T) : H)‖ ^ 2 + ‖((u - v : T) : H)‖ ^ 2 = 4 := by
          rw [Submodule.coe_add, Submodule.coe_sub,
            parallelogram_law_with_norm ℂ (u : H) (v : H), hu, hv]; norm_num
        have hsum := add_le_add (hQ_diag (u + v)) (hQ_diag (u - v))
        rw [← add_mul, hpar] at hsum; exact hsum
      have hQxy_le : ‖Q x y‖ ≤ 2 * pG := by
        have h4 : ‖(4 : ℂ) * Q x y‖ ≤ 8 * pG := by
          rw [hpol x y]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, one_mul]
          linarith [norm_sub_le (Q (x + y) (x + y)) (Q (x - y) (x - y)),
            norm_sub_le (Q (x + Complex.I • y) (x + Complex.I • y))
              (Q (x - Complex.I • y) (x - Complex.I • y)),
            hpair x y (hunit ξ hξ0) (hunit hy0 hAξ0), hpair x (Complex.I • y) (hunit ξ hξ0)
              (by rw [Submodule.coe_smul_of_tower, norm_smul, Complex.norm_I, one_mul]
                  exact hunit hy0 hAξ0)]
        rw [norm_mul, Complex.norm_ofNat 4] at h4; linarith
      have hQxy_val : ‖Q x y‖ = ‖A.1 ξ‖ * ‖(ξ : H)‖⁻¹ := by
        rw [hQ_rsmul, norm_mul, norm_mul,
          Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (A.1 ξ))),
          Complex.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le)]
        change ‖A.1 ξ‖⁻¹ * (‖(ξ : H)‖⁻¹ * ‖⟪A.1 ξ, A.1 ξ⟫_ℂ‖) = _
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal]
        rw [abs_of_nonneg (norm_nonneg _)]; field_simp [norm_ne_zero_iff.mpr hAξ0, hξ_pos.ne']
      rwa [hQxy_val, mul_inv_le_iff₀ hξ_pos] at hQxy_le
  exact (hupper A).trans
    ((mul_le_mul_of_nonneg_left hlower (Real.sqrt_nonneg M0)).trans_eq (by ring))

/-- Unconditional non-vacuity witness for Proposition 5.4
(`prop_5_4_locallyConvexQuasiStarAlgebra`, `main.tex:813-818`) on `H = ℓ²(ℕ)` and `D = ⊤`. -/
theorem LDHu.prop_5_4_locallyConvexQuasiStarAlgebra_nonvacuous :
    let H := lp (fun _ : ℕ ↦ ℂ) 2; let D : Submodule ℂ H := ⊤
    let hD := dense_top_submodule (H := H); let _ := LDHu.unitalQuasiStarAlgebra hD
    Nontrivial (LDHu D) ∧ Nontrivial (LDbInLDHu D) ∧
      IsSufficient (A₀ := LDbInLDHu D) (LDHu.MVec D) ∧
      tauFormLowerTopology (A₀ := LDbInLDHu D) (LDHu.MVec D) (LDHu.MVec_subset_QA hD) =
        tauFormUpperTopology (A₀ := LDbInLDHu D) (LDHu.MVec D) (LDHu.MVec_subset_QA hD) ∧
      @Dense (LDHu D)
        (tauFormUpperTopology (A₀ := LDbInLDHu D) (LDHu.MVec D) (LDHu.MVec_subset_QA hD))
        (LDbInLDHu D : Set (LDHu D)) ∧
      @IsLocallyConvexQuasiStarAlgebra (LDHu D) _ _ _ _ (LDbInLDHu D) _
        (tauFormUpperTopology (A₀ := LDbInLDHu D) (LDHu.MVec D)
          (LDHu.MVec_subset_QA hD)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2; let D : Submodule ℂ H := ⊤
  let hD := dense_top_submodule (H := H); let _ := LDHu.unitalQuasiStarAlgebra hD
  have hunit_ne : (qunit (LDHu D) (LDbInLDHu D) : LDHu D) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun X : LDHu D ↦
      X.1 ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), Submodule.mem_top⟩) h0
    rw [LDHu.coe_qunit hD, idOp_apply, Submodule.coe_zero] at h1
    have hnorm := congrArg norm h1
    rw [LDH.zero_apply, lp.norm_single (p := 2) (by norm_num), norm_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have hsuff : IsSufficient (A₀ := LDbInLDHu D) (LDHu.MVec D) := LDHu.isSufficient_MVec hD
  have htop_eq := LDHu.tauFormLowerTopology_top_eq_tauFormUpper (H := H)
  let _ := tauFormUpperTopology (A₀ := LDbInLDHu D) (LDHu.MVec D) (LDHu.MVec_subset_QA hD)
  have hdense : Dense (LDbInLDHu D : Set (LDHu D)) := by
    rw [Set.eq_univ_iff_forall.mpr fun X ↦ mem_LDbInLDHu_iff.mpr (mem_LDb_top X.1)]
    exact dense_univ
  exact ⟨⟨⟨(qunit (LDHu D) (LDbInLDHu D) : LDHu D), 0, hunit_ne⟩⟩,
    ⟨⟨qunit (LDHu D) (LDbInLDHu D), 0, fun h ↦ hunit_ne (congrArg Subtype.val h)⟩⟩,
    hsuff, htop_eq, hdense, prop_5_4_locallyConvexQuasiStarAlgebra hsuff htop_eq hdense⟩

end TopDomain
end LDH

/-! ## Section 6 (Erratum Witness for Example 6.3, `main.tex:944`) -/

section ErratumEx63

private noncomputable abbrev L2Seq := lp (fun _ : ℕ ↦ ℂ) 2
private noncomputable abbrev TopL2 : Submodule ℂ L2Seq := ⊤

private noncomputable def stdBasisVec (n : ℕ) : TopL2 :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), Submodule.mem_top⟩

private theorem norm_stdBasisVec (n : ℕ) : ‖(stdBasisVec n : L2Seq)‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1
  rw [lp.norm_single (p := 2) (by norm_num), norm_one]

private theorem norm_weighted_inner_le (A B : LDH.LDHu TopL2) (n : ℕ) :
    ‖((1 / 2 : ℝ) ^ n : ℂ) * ⟪B.1 (stdBasisVec n), A.1 (stdBasisVec n)⟫_ℂ‖ ≤
      (1 / 2 : ℝ) ^ n * (LDH.domainOpNorm B.1 * LDH.domainOpNorm A.1) := by
  rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
  have hB := LDH.norm_apply_le_domainOpNorm (LDH.isBoundedOnDomain_top B.1) (stdBasisVec n)
  have hA := LDH.norm_apply_le_domainOpNorm (LDH.isBoundedOnDomain_top A.1) (stdBasisVec n)
  rw [norm_stdBasisVec, mul_one] at hB hA
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul hB hA (norm_nonneg _) (LDH.domainOpNorm_nonneg _))

private theorem summable_weighted_inner (A B : LDH.LDHu TopL2) :
    Summable fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n : ℂ) * ⟪B.1 (stdBasisVec n), A.1 (stdBasisVec n)⟫_ℂ :=
  Summable.of_norm_bounded (summable_geometric_two.mul_right _) (norm_weighted_inner_le A B)

/-- Infinite-rank `t^u_*`-continuous ips-form
`ψ(A, B) = ∑_{n=0}^∞ 2^{-n} ⟪B e_n, A e_n⟫_ℂ` on `ℒ†(⊤, ℓ²(ℕ))_u`. -/
noncomputable def infRankVecForm :
    SesquilinearForm (LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) where
  toFun A :=
    { toFun := fun B ↦
        ∑' n : ℕ, ((1 / 2 : ℝ) ^ n : ℂ) * ⟪B.1 (stdBasisVec n), A.1 (stdBasisVec n)⟫_ℂ
      map_add' := fun B₁ B₂ ↦ by
        simp only [Submodule.coe_add, LDH.add_apply, inner_add_left, mul_add]
        exact (summable_weighted_inner A B₁).tsum_add (summable_weighted_inner A B₂)
      map_smul' := fun c B ↦ by
        simp only [SetLike.val_smul, LDH.smul_apply, inner_smul_left, smul_eq_mul]
        rw [← tsum_mul_left]; congr 1; ext n; ring }
  map_add' A₁ A₂ := by
    ext B; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
      LDH.add_apply, inner_add_right, mul_add]
    exact (summable_weighted_inner A₁ B).tsum_add (summable_weighted_inner A₂ B)
  map_smul' c A := by
    ext B; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
      LDH.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]; congr 1; ext n; ring

private theorem infRankVecForm_self_eq (A : LDH.LDHu TopL2) :
    infRankVecForm A A = ((∑' m : ℕ, (1 / 2 : ℝ) ^ m * ‖A.1 (stdBasisVec m)‖ ^ 2 : ℝ) : ℂ) := by
  change ∑' m : ℕ, ((1 / 2 : ℝ) ^ m : ℂ) * ⟪A.1 (stdBasisVec m), A.1 (stdBasisVec m)⟫_ℂ = _
  rw [Complex.ofReal_tsum]; congr 1; ext m; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private theorem infRankVecForm_mem_PA :
    infRankVecForm ∈ @PA (LDH.LDHu TopL2) _ _ _ _ (LDH.LDbInLDHu TopL2)
      (LDH.LDHu.unitalQuasiStarAlgebra (dense_univ.mono fun _ _ ↦ trivial)).toQuasiStarAlgebra
      (LDH.LDHu.unifStrongStarOpTopology TopL2) := by
  let hD : Dense (TopL2 : Set L2Seq) := dense_univ.mono fun _ _ ↦ trivial
  let _ := LDH.LDHu.unitalQuasiStarAlgebra hD; let _ := LDH.LDHu.unifStrongStarOpTopology TopL2
  have hQA : infRankVecForm ∈ QA (A₀ := LDH.LDbInLDHu TopL2) := by
    refine ⟨fun A ↦ infRankVecForm_self_eq A ▸ Complex.zero_le_real.mpr (tsum_nonneg fun n ↦
        mul_nonneg (pow_nonneg (by norm_num) n) (sq_nonneg _)), fun A X Y ↦ ?_⟩
    change ∑' n : ℕ, ((1 / 2 : ℝ) ^ n : ℂ) * _ = ∑' n : ℕ, ((1 / 2 : ℝ) ^ n : ℂ) * _
    congr 1; ext n; congr 1
    rw [LDH.LDHu.coe_qrmul, LDH.LDHu.coe_qrmul, LDH.coe_star_LDHu, LDH.qrmulOp_apply,
      LDH.qrmulOp_apply]
    simpa [inner_conj_symm] using congrArg (starRingEnd ℂ)
      (A.1.inner_apply ⟨X.1.1 (stdBasisVec n), Submodule.mem_top⟩
        ⟨Y.1.1 (stdBasisVec n), Submodule.mem_top⟩)
  let B₁ : {B : Set TopL2 // LDH.IsGraphBounded B} :=
    ⟨{ξ : TopL2 | ‖(ξ : L2Seq)‖ ≤ 1}, LDH.isGraphBounded_unitBall_top⟩
  let p : Seminorm ℂ (LDH.LDHu TopL2) := (2 : ℝ≥0) • LDH.LDHu.seminormFamily TopL2 B₁
  refine ⟨hQA, p, continuous_const.mul
    ((LDH.LDHu.withSeminorms_unifStrongStarOp _).continuous_seminorm B₁), fun A B ↦ ?_⟩
  have h2 := Summable.tsum_le_tsum (norm_weighted_inner_le A B)
    (summable_weighted_inner A B).norm (summable_geometric_two.mul_right _)
  rw [tsum_mul_right, tsum_geometric_two] at h2
  have hle : ∀ Z : LDH.LDHu TopL2, LDH.domainOpNorm Z.1 ≤ LDH.unifStrongStarOpSeminorm B₁.1 Z.1 :=
    fun Z ↦ (LDH.unifStrongOpSeminorm_unitBall_top Z.1).symm.le.trans
      (LDH.unifStrongOpSeminorm_le_unifStrongStar B₁.1 Z.1)
  have hprod : LDH.domainOpNorm B.1 * LDH.domainOpNorm A.1 ≤
      LDH.unifStrongStarOpSeminorm B₁.1 A.1 * LDH.unifStrongStarOpSeminorm B₁.1 B.1 :=
    mul_comm (LDH.domainOpNorm B.1) _ ▸ mul_le_mul (hle A) (hle B) (LDH.domainOpNorm_nonneg B.1)
      (LDH.unifStrongStarOpSeminorm_nonneg _ _)
  have hp : ∀ Z : LDH.LDHu TopL2, p Z = 2 * LDH.unifStrongStarOpSeminorm B₁.1 Z.1 := fun _ ↦ by
    simp [p, NNReal.smul_def, smul_eq_mul]
  rw [hp A, hp B]
  change ‖∑' n : ℕ, ((1 / 2 : ℝ) ^ n : ℂ) * ⟪B.1 (stdBasisVec n), A.1 (stdBasisVec n)⟫_ℂ‖ ≤ _
  nlinarith [(norm_tsum_le_tsum_norm (summable_weighted_inner A B).norm).trans h2,
    mul_nonneg (LDH.unifStrongStarOpSeminorm_nonneg B₁.1 A.1)
      (LDH.unifStrongStarOpSeminorm_nonneg B₁.1 B.1)]

/-- Erratum witness for Example 6.3 (`main.tex:944`): on the locally convex quasi GA\*-algebra
`(ℒ†(⊤, ℓ²(ℕ))_u[t^u_*], ℒ†(⊤)_b)`, the sesquilinear form
`ψ(A, B) = ∑_{n=0}^∞ 2^{-n} ⟪B e_n, A e_n⟫_ℂ` is a `t^u_*`-continuous ips-form
(`ψ ∈ 𝒫^{t^u_*} ⊆ ℐ`), yet admits no finite-sum representation
`ψ(A, B) = ∑_{i=1}^n ⟪B ξ_i, A ξ_i⟫_ℂ`. -/
theorem erratum_ex_6_3_finite_sum_counterexample :
    let _ : UnitalQuasiStarAlgebra (LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
        (LDH.LDbInLDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) :=
      LDH.LDHu.unitalQuasiStarAlgebra (dense_univ.mono fun _ _ ↦ trivial)
    let _ : TopologicalSpace (LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) :=
      LDH.LDHu.unifStrongStarOpTopology (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    IsLocallyConvexQuasiStarAlgebra (LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
      (LDH.LDbInLDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) ∧
    ∃ ψ : SesquilinearForm (LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))),
      ψ ∈ PA (A₀ := LDH.LDbInLDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      ψ ∈ IA (A₀ := LDH.LDbInLDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) ∧
      ¬ ∃ (n : ℕ) (ξ : Fin n → (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))),
        ∀ A B : LDH.LDHu (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
          ψ A B = ∑ i : Fin n, ⟪B.1 (ξ i), A.1 (ξ i)⟫_ℂ := by
  let hD : Dense (TopL2 : Set L2Seq) := dense_univ.mono fun _ _ ↦ trivial
  let _ := LDH.LDHu.unitalQuasiStarAlgebra hD; let _ := LDH.LDHu.unifStrongStarOpTopology TopL2
  have hlc := LDH.LDHu.isLocallyConvexQuasiStarAlgebra hD
  refine ⟨hlc, infRankVecForm, infRankVecForm_mem_PA, PA_subset_IA hlc infRankVecForm_mem_PA, ?_⟩
  rintro ⟨n, ξ, hrepr⟩
  let L : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i ↦ ⟪(ξ i : L2Seq), ∑ k : Fin (n + 1), c k • (stdBasisVec k.1 : L2Seq)⟫_ℂ
      map_add' := fun _ _ ↦ by
        ext i; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          inner_smul_right, RingHom.id_apply] }
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (n + 1), c k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc_ne (funext h)
  let v : L2Seq := ∑ k : Fin (n + 1), c k • (stdBasisVec k.1 : L2Seq)
  have hinner_k₀ : ⟪v, (stdBasisVec k₀.1 : L2Seq)⟫_ℂ = (starRingEnd ℂ) (c k₀) := by
    change ⟪v, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k₀.1 (1 : ℂ)⟫_ℂ = _
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul]; congr 1
    simp only [v, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
        change c k * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k.1 (1 : ℂ) k₀.1) = 0
        simp [lp.single_apply, show k₀.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    change c k₀ * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k₀.1 (1 : ℂ) k₀.1) = c k₀
    simp [lp.single_apply]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, inner_zero_left] at hinner_k₀
    exact hk₀ ((map_eq_zero (starRingEnd ℂ)).mp hinner_k₀.symm)
  let A : LDH.LDHu TopL2 :=
    ⟨LDH.ofCLMTop (ContinuousLinearMap.smulRight (innerSL ℂ v) v),
      LDH.LDb_le_LDHu _ (LDH.mem_LDb_top _)⟩
  have hA_ξ : ∀ i : Fin n, A.1 (ξ i) = 0 := fun i ↦ by
    rw [LDH.ofCLMTop_apply]; change ⟪v, (ξ i : L2Seq)⟫_ℂ • v = 0
    rw [show ⟪v, (ξ i : L2Seq)⟫_ℂ = 0 from by
      rw [← inner_conj_symm]
      exact (map_eq_zero (starRingEnd ℂ)).mpr (congrFun (LinearMap.mem_ker.mp hc_ker) i), zero_smul]
  have hre0 : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * ‖A.1 (stdBasisVec m)‖ ^ 2) = 0 := by
    have h0 : infRankVecForm A A = 0 :=
      hrepr A A ▸ Finset.sum_eq_zero fun i _ ↦ by rw [hA_ξ i, inner_zero_left]
    simpa [infRankVecForm_self_eq] using congrArg Complex.re h0
  have hsumm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ‖A.1 (stdBasisVec m)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg (by norm_num) m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) m))
      (summable_geometric_two.mul_right (LDH.domainOpNorm A.1 ^ 2))
    have h1 := LDH.norm_apply_le_domainOpNorm (LDH.isBoundedOnDomain_top A.1) (stdBasisVec m)
    rw [norm_stdBasisVec, mul_one] at h1
    nlinarith [norm_nonneg (A.1 (stdBasisVec m)), LDH.domainOpNorm_nonneg A.1]
  have hpos : 0 < (1 / 2 : ℝ) ^ k₀.1 * ‖A.1 (stdBasisVec k₀.1)‖ ^ 2 := by
    refine mul_pos (pow_pos (by norm_num) _) (sq_pos_of_pos (norm_pos_iff.mpr ?_))
    rw [LDH.ofCLMTop_apply]; change ⟪v, (stdBasisVec k₀.1 : L2Seq)⟫_ℂ • v ≠ 0
    rw [hinner_k₀]; exact smul_ne_zero (mt (map_eq_zero (starRingEnd ℂ)).mp hk₀) hv_ne
  linarith [hsumm.le_tsum k₀.1 fun m _ ↦ mul_nonneg (pow_nonneg (by norm_num) m) (sq_nonneg _)]

end ErratumEx63

end Papers.arxiv_2304_05725

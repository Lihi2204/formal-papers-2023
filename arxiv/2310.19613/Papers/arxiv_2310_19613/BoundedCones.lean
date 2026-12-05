module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, A Anju, "Normal categories of
   normed algebra of finite rank bounded operators", arXiv:2310.19613,
   https://arxiv.org/abs/2310.19613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19613.NormalConesAndExample

/-!
# Bounded Normal Cones and Normed Algebra Isomorphisms (Theorems 5.2 and 5.3)

This module formalizes the second half of Section 5 of Romeo and Anju (`arXiv:2310.19613`):

1. **Bounded normal cones (`Definition 5.1`)**: A normal cone $\gamma$ in $\mathscr{F}(H)$,
   $\mathscr{L}(\mathcal{S})$, or $\mathscr{R}(\mathcal{S})$ is bounded when the operator norms
   of its components admit a uniform real upper bound $\alpha_\gamma \in \mathbb{R}$
   (`IsBoundedNormalConeF`, `IsBoundedNormalConeL`, `IsBoundedNormalConeR`, `BoundedConeF`,
   `BoundedConeL`, `BoundedConeR`).
2. **Characterization via bounded finite-rank operators**: A normal cone $\gamma$ in
   $\mathscr{F}(H)$ is bounded if and only if $\gamma = \gamma^T$ for a bounded finite-rank
   operator $T \in \mathcal{S}$ (`isBoundedNormalConeF_iff_exists_finiteRankOp`).
3. **Theorem 5.2 ($B\mathscr{L}(\mathcal{S}) \cong \mathcal{S}$)**: The set
   $B\mathscr{L}(\mathcal{S})$ of all bounded normal cones in $\mathscr{L}(\mathcal{S})$ forms a
   normed algebra isomorphic to $\mathcal{S}$ via $T \mapsto \rho^T$, preserving addition, scalar
   multiplication, cone multiplication, and the supremum operator norm $\|\rho^T\| = \|T\|$
   (`boundedConeLLinearIsometryEquiv`, `boundedConeLMulEquiv`).
4. **Theorem 5.3 ($B\mathscr{R}(\mathcal{S}) \cong \mathcal{S}$)**: The set
   $B\mathscr{R}(\mathcal{S})$ of all bounded normal cones in $\mathscr{R}(\mathcal{S})$ forms a
   normed algebra that is semigroup-isomorphic and conjugate-linearly isometrically isomorphic to
   $\mathcal{S}$ via $T \mapsto \lambda^{T^*}$, satisfying
   $\lambda^{(T_1 T_2)^*} = \lambda^{T_1^*} \cdot \lambda^{T_2^*}$,
   $\lambda^{(kT)^*} = \overline{k}\lambda^{T^*}$, and $\|\lambda^{T^*}\| = \|T\|$
   (`boundedConeRConjLinearIsometryEquiv`, `boundedConeRMulEquiv`).
5. **Infinite-dimensional non-vacuity on $\ell^2(\mathbb{N}, \mathbb{C})$**: Joint witness that
   $\ell^2(\mathbb{N}, \mathbb{C})$ is infinite-dimensional, $B\mathscr{L}(\mathcal{S})$ and
   $B\mathscr{R}(\mathcal{S})$ are nontrivial, and Example 5.1 yields an unbounded normal cone
   $\gamma^T \notin B\mathscr{F}(\ell^2)$ (`infiniteDimensional_l2_bounded_and_unbounded_cones`).

## Main declarations

- `IsBoundedNormalConeF`, `IsBoundedNormalConeL`, `IsBoundedNormalConeR`,
  `BoundedConeF`, `BoundedConeL`, `BoundedConeR`
- `boundedConeLLinearIsometryEquiv`, `boundedConeLMulEquiv`
- `boundedConeRConjLinearIsometryEquiv`, `boundedConeRMulEquiv`
- `infiniteDimensional_l2_bounded_and_unbounded_cones`

## Source correspondence

- `main.tex` (Section 5, lines 390–445):
  - Definition 5.1 (lines 391–394): `IsBoundedNormalConeF`, `IsBoundedNormalConeL`,
    `IsBoundedNormalConeR`, `BoundedConeF`, `BoundedConeL`, `BoundedConeR`
  - Theorem 5.2 (lines 396–419): `boundedConeLLinearIsometryEquiv`, `boundedConeLMulEquiv`
  - Theorem 5.3 (lines 421–445): `boundedConeRConjLinearIsometryEquiv`, `boundedConeRMulEquiv`
-/
@[expose] public section
namespace Papers.arxiv_2310_19613
open CategoryTheory Semigroup ContinuousLinearMap
section Definitions
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
/-- **Definition 5.1 (bounded normal cone in $\mathscr{F}(H)$)**: A normal cone $\gamma$ in
$\mathscr{F}(H)$ is bounded if there exists $\alpha_\gamma \in \mathbb{R}$ such that
$\|\gamma(M)\| \le \alpha_\gamma$ for all $M \in \mathbf{v}\mathscr{F}(H)$. -/
def IsBoundedNormalConeF (γ : Cone (FinDimSubspace 𝕜 H)) : Prop :=
  ∃ α : ℝ, ∀ M : FinDimSubspace 𝕜 H, ‖γ.app M‖ ≤ α
/-- **Definition 5.1 (bounded normal cone in $\mathscr{L}(\mathcal{S})$)**: A normal cone $\gamma$
in $\mathscr{L}(\mathcal{S})$ is bounded if there exists $\alpha_\gamma \in \mathbb{R}$ such that
$\|\gamma(\mathcal{S} P_M)\| \le \alpha_\gamma$ for all $M \in \mathbf{v}\mathscr{F}(H)$. -/
def IsBoundedNormalConeL (γ : Cone (LeftIdealCat (FiniteRankOp 𝕜 H))) : Prop :=
  ∃ α : ℝ, ∀ M : FinDimSubspace 𝕜 H,
    ‖(γ.app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen γ.vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj γ.vertex.gen.range)‖ ≤ α
/-- **Definition 5.1 (bounded normal cone in $\mathscr{R}(\mathcal{S})$)**: A normal cone $\gamma$
in $\mathscr{R}(\mathcal{S})$ is bounded if there exists $\alpha_\gamma \in \mathbb{R}$ such that
$\|\gamma(P_M \mathcal{S})\| \le \alpha_\gamma$ for all $M \in \mathbf{v}\mathscr{F}(H)$. -/
def IsBoundedNormalConeR (γ : Cone (RightIdealCat (FiniteRankOp 𝕜 H))) : Prop :=
  let _ : FiniteDimensional 𝕜 γ.vertex.gen.kerᗮ := finiteDimensional_ker_orthogonal γ.vertex.gen
  ∃ α : ℝ, ∀ M : FinDimSubspace 𝕜 H,
    ‖(γ.app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen γ.vertex).symm :
      rightIdealObj M.carrier ⟶ rightIdealObj γ.vertex.gen.kerᗮ)‖ ≤ α
end Definitions

/-- The type $B\mathscr{F}(H)$ of all bounded normal cones in $\mathscr{F}(H)$. -/
@[ext]
structure BoundedConeF (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- The underlying normal cone in $\mathscr{F}(H)$. -/
  toCone : Cone (FinDimSubspace 𝕜 H)
  /-- Uniform operator-norm bound across all finite-dimensional subspaces. -/
  isBounded : IsBoundedNormalConeF toCone

/-- The type $B\mathscr{L}(\mathcal{S})$ of all bounded normal cones in $\mathscr{L}(\mathcal{S})$.
-/
@[ext]
structure BoundedConeL (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- The underlying normal cone in $\mathscr{L}(\mathcal{S})$. -/
  toCone : Cone (LeftIdealCat (FiniteRankOp 𝕜 H))
  /-- Uniform operator-norm bound across all principal left ideals $\mathcal{S} P_M$. -/
  isBounded : IsBoundedNormalConeL toCone

/-- The type $B\mathscr{R}(\mathcal{S})$ of all bounded normal cones in $\mathscr{R}(\mathcal{S})$.
-/
@[ext]
structure BoundedConeR (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- The underlying normal cone in $\mathscr{R}(\mathcal{S})$. -/
  toCone : Cone (RightIdealCat (FiniteRankOp 𝕜 H))
  /-- Uniform operator-norm bound across all principal right ideals $P_M \mathcal{S}$. -/
  isBounded : IsBoundedNormalConeR toCone
section BoundedConeFCharacterization
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
omit [CompleteSpace H] in
theorem isBoundedNormalConeF_of_finiteRankOp (T : FiniteRankOp 𝕜 H) :
    IsBoundedNormalConeF (coneOfUnboundedFiniteRankOp T.toUnbounded) := by
  refine ⟨‖T‖, fun M ↦ ?_⟩
  refine FinDimSubspace.opNorm_le_of_bound _ (norm_nonneg T) fun m ↦ ?_
  change ‖(FinDimSubspace.lin ((coneOfUnboundedFiniteRankOp T.toUnbounded).app M) m : H)‖ ≤
    ‖T‖ * ‖m.1‖
  rw [coneOfUnboundedFiniteRankOp_app_coe, FiniteRankOp.toUnbounded_apply]
  exact T.toOp.le_opNorm m.1
omit [CompleteSpace H] in
theorem isBoundedNormalConeF_iff_exists_finiteRankOp (γ : Cone (FinDimSubspace 𝕜 H)) :
    IsBoundedNormalConeF γ ↔
      ∃ T : FiniteRankOp 𝕜 H, coneOfUnboundedFiniteRankOp T.toUnbounded = γ := by
  constructor
  · rintro ⟨α, hα⟩
    let T₀ := unboundedFiniteRankOpOfCone γ
    have hγ₀ : coneOfUnboundedFiniteRankOp T₀ = γ := coneOfUnboundedFiniteRankOp_ofCone γ
    have hbound : ∀ x : H, ‖T₀.toLinearMap x‖ ≤ max α 0 * ‖x‖ := by
      intro x
      let M : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {x}, inferInstance⟩
      let mx : M.carrier := ⟨x, Submodule.mem_span_singleton_self x⟩
      have h1 : T₀.toLinearMap x = (FinDimSubspace.lin (γ.app M) mx : H) := by
        have h2 := congrArg (fun δ : Cone (FinDimSubspace 𝕜 H) ↦
          (FinDimSubspace.lin (δ.app M) mx : H)) hγ₀
        simpa only [coneOfUnboundedFiniteRankOp_app_coe] using h2
      calc ‖T₀.toLinearMap x‖
          = ‖(FinDimSubspace.lin (γ.app M) mx : H)‖ := by rw [h1]
        _ = ‖FinDimSubspace.lin (γ.app M) mx‖ := rfl
        _ ≤ ‖γ.app M‖ * ‖mx‖ := FinDimSubspace.le_opNorm_apply (γ.app M) mx
        _ ≤ max α 0 * ‖x‖ := by
            have hle : ‖γ.app M‖ ≤ max α 0 := le_trans (hα M) (le_max_left α 0)
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg x)
    let op : H →L[𝕜] H := T₀.toLinearMap.mkContinuous (max α 0) hbound
    have hfin : ((op : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := T₀.hasFiniteRange
    let T : FiniteRankOp 𝕜 H := ⟨op, hfin⟩
    have hT₀ : T.toUnbounded = T₀ := UnboundedFiniteRankOp.ext (LinearMap.ext fun _ ↦ rfl)
    exact ⟨T, hT₀ ▸ hγ₀⟩
  · rintro ⟨T, rfl⟩
    exact isBoundedNormalConeF_of_finiteRankOp T
end BoundedConeFCharacterization
section Theorem52
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]
omit [CompleteSpace H] in
private theorem leftIdeal_eqToHom_coe' {I J : LeftIdealCat (FiniteRankOp 𝕜 H)}
    (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).1 = x.1 := by
  cases h; rfl
omit [CompleteSpace H] in
private theorem finDimSubspace_eqToHom_coe {A B : FinDimSubspace 𝕜 H}
    (h : A = B) (x : A.carrier) :
    (FinDimSubspace.lin (eqToHom h) x : H) = x.1 := by
  cases h; rfl

omit [CompleteSpace H] in
private theorem finDimSubspace_norm_eqToHom {A B : FinDimSubspace 𝕜 H}
    (h : A = B) (x : A.carrier) :
    ‖FinDimSubspace.lin (eqToHom h) x‖ = ‖x‖ := by
  cases h; rfl

private theorem principalCone_app_symm_val (T : FiniteRankOp 𝕜 H) (M : FinDimSubspace 𝕜 H) :
    ((leftIdealHomEquiv M.carrier (principalCone T).vertex.gen.range).symm
      ((principalCone T).app (leftIdealObj M.carrier) ≫
        eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm)).1 =
      projOp M.carrier * T := by
  set φ : leftIdealObj M.carrier ⟶ leftIdealObj (principalCone T).vertex.gen.range :=
    (principalCone T).app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm
  set U := (leftIdealHomEquiv M.carrier (principalCone T).vertex.gen.range).symm φ
  have hmul : ∀ x : (leftIdealObj M.carrier).carrier,
      x.1 * U.1 = x.1 * (projOp M.carrier * T) := by
    intro x
    have h1 := leftIdealHomEquiv_apply_toFun_coe U x
    rw [(leftIdealHomEquiv _ _).apply_symm_apply] at h1
    have hφ : (φ.toFun x).1 = x.1 * T := by
      rw [LeftIdealCat.comp_toFun, leftIdeal_eqToHom_coe', principalCone_app_toFun_coe]
    have hx : x.1 * projOp M.carrier = x.1 :=
      (mul_projOp_eq_self_iff x.1).mpr ((mem_leftIdealObj_iff M.carrier x.1).mp x.2)
    rw [← h1, hφ, ← mul_assoc, hx]
  have hgen_eq : (leftIdealObj M.carrier).gen * U.1 =
      (leftIdealObj M.carrier).gen * (projOp M.carrier * T) :=
    hmul (leftIdealObj M.carrier).genMem
  have hL : GreenL (leftIdealObj M.carrier).gen (projOp M.carrier) :=
    (LeftIdealCat.mkObj_eq_mkObj_iff (leftIdealObj M.carrier).isIdempotentElem_gen
      (isIdempotentElem_projOp M.carrier)).mp (leftIdealObj M.carrier).mkObj_gen
  obtain ⟨u, hu⟩ := hL.2
  have hproj_U : projOp M.carrier * U.1 = projOp M.carrier * T := by
    cases u with
    | one =>
      have hgen_p : (leftIdealObj M.carrier).gen = projOp M.carrier :=
        WithOne.coe_inj.mp (by simpa using hu)
      calc projOp M.carrier * U.1
          = (leftIdealObj M.carrier).gen * U.1 := by rw [hgen_p]
        _ = (leftIdealObj M.carrier).gen * (projOp M.carrier * T) := hgen_eq
        _ = (projOp M.carrier * projOp M.carrier) * T := by rw [hgen_p, mul_assoc]
        _ = projOp M.carrier * T := by rw [isIdempotentElem_projOp M.carrier]
    | coe u0 =>
      have hgen_p : u0 * (leftIdealObj M.carrier).gen = projOp M.carrier :=
        WithOne.coe_inj.mp hu
      calc projOp M.carrier * U.1
          = (u0 * (leftIdealObj M.carrier).gen) * U.1 := by rw [hgen_p]
        _ = u0 * ((leftIdealObj M.carrier).gen * U.1) := mul_assoc _ _ _
        _ = u0 * ((leftIdealObj M.carrier).gen * (projOp M.carrier * T)) := by rw [hgen_eq]
        _ = (u0 * (leftIdealObj M.carrier).gen) * (projOp M.carrier * T) := (mul_assoc _ _ _).symm
        _ = (projOp M.carrier * projOp M.carrier) * T := by rw [hgen_p, mul_assoc]
        _ = projOp M.carrier * T := by rw [isIdempotentElem_projOp M.carrier]
  have hU_fix : projOp M.carrier * U.1 = U.1 := by
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    have horth : v - M.carrier.starProjection v ∈ M.carrierᗮ := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact M.carrierᗮ.starProjection_apply_mem v
    have hker0 : U.1.toOp (v - M.carrier.starProjection v) = 0 := U.2.1 horth
    have hsub0 : U.1.toOp v - U.1.toOp (M.carrier.starProjection v) = 0 := by
      rw [← map_sub]; exact hker0
    exact (sub_eq_zero.mp hsub0).symm
  exact hU_fix.symm.trans hproj_U

theorem opNorm_principalCone_app_eq (T : FiniteRankOp 𝕜 H) (M : FinDimSubspace 𝕜 H) :
    ‖((principalCone T).app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj (principalCone T).vertex.gen.range)‖ =
      ‖projOp M.carrier * T‖ := by
  rw [leftIdealHom_norm_def, principalCone_app_symm_val]

theorem opNorm_principalCone_app_le (T : FiniteRankOp 𝕜 H) (M : FinDimSubspace 𝕜 H) :
    ‖((principalCone T).app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj (principalCone T).vertex.gen.range)‖ ≤ ‖T‖ := by
  rw [opNorm_principalCone_app_eq]
  calc ‖projOp M.carrier * T‖
      ≤ ‖projOp M.carrier‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right (norm_projOp_le_one M.carrier) (norm_nonneg T)
    _ = ‖T‖ := one_mul _

/-- The principal normal cone $\rho^T \in B\mathscr{L}(\mathcal{S})$ associated to a bounded
finite-rank operator $T \in \mathcal{S}$. -/
noncomputable def principalConeL (T : FiniteRankOp 𝕜 H) : BoundedConeL 𝕜 H where
  toCone := principalCone T
  isBounded := ⟨‖T‖, opNorm_principalCone_app_le T⟩

private theorem leftIdeal_idealObj_gen_range (T : FiniteRankOp 𝕜 H) :
    (LeftIdealCat.idealObj T).gen.range = T.range := by
  have h1 : leftPrincipalIdeal (LeftIdealCat.idealObj T).gen = leftPrincipalIdeal T := by
    rw [← (LeftIdealCat.idealObj T).carrier_eq_gen, LeftIdealCat.idealObj_carrier]
  exact (leftPrincipalIdeal_eq_iff (LeftIdealCat.idealObj T).gen T).mp h1

private theorem mapCone_principalCone_eq (T : FiniteRankOp 𝕜 H) :
    leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv (principalCone T) =
      coneOfUnboundedFiniteRankOp T.toUnbounded := by
  rw [NormalCatIso.coneMulEquiv_apply]
  have hv :
      (leftIdealNormalCatIsoFinDimSubspace.mapCone (principalCone T)).vertex =
        (coneOfUnboundedFiniteRankOp T.toUnbounded).vertex := by
    apply FinDimSubspace.ext
    change (principalCone T).vertex.gen.range = T.range
    rw [principalCone_vertex, leftIdeal_idealObj_gen_range]
  refine Cone.ext_of_vertex_eq hv fun M ↦ ?_
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  have hFM : leftIdealToFinDimSubspaceFunctor.obj (leftIdealObj M.carrier) = M :=
    FinDimSubspace.ext (leftIdealObj_gen_range M.carrier)
  rw [FinDimSubspace.comp_apply, finDimSubspace_eqToHom_coe hv]
  change ((((principalCone T).app (leftIdealObj M.carrier)).toFun
    (leftIdealObj M.carrier).genMem).1.toOp
      (FinDimSubspace.lin (eqToHom hFM.symm) m).1) = T.toOp m.1
  rw [finDimSubspace_eqToHom_coe hFM.symm, principalCone_app_toFun_coe]
  have hm_gen : m.1 ∈ (leftIdealObj M.carrier).gen.range :=
    (leftIdealObj_gen_range M.carrier).symm ▸ m.2
  have hgen_fix : (leftIdealObj M.carrier).gen.toOp m.1 = m.1 := by
    obtain ⟨w, hw⟩ := hm_gen
    rw [← hw]
    exact congrArg (fun op : FiniteRankOp 𝕜 H ↦ op.toOp w)
      (leftIdealObj M.carrier).isIdempotentElem_gen.eq
  change T.toOp ((leftIdealObj M.carrier).gen.toOp m.1) = T.toOp m.1
  rw [hgen_fix]

theorem principalCone_injective :
    Function.Injective
      (principalCone : FiniteRankOp 𝕜 H → Cone (LeftIdealCat (FiniteRankOp 𝕜 H))) := by
  intro T₁ T₂ hEq
  have h1 := congrArg leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv hEq
  rw [mapCone_principalCone_eq, mapCone_principalCone_eq] at h1
  have h2 := congrArg unboundedFiniteRankOpOfCone h1
  change unboundedFiniteRankMulEquivCone.symm (unboundedFiniteRankMulEquivCone T₁.toUnbounded) =
    unboundedFiniteRankMulEquivCone.symm (unboundedFiniteRankMulEquivCone T₂.toUnbounded) at h2
  rw [unboundedFiniteRankMulEquivCone.symm_apply_apply,
    unboundedFiniteRankMulEquivCone.symm_apply_apply] at h2
  exact FiniteRankOp.toUnbounded_injective h2

private theorem norm_leftIdealToFinDimSubspace_map_eq
    (M : FinDimSubspace 𝕜 H) (I : LeftIdealCat (FiniteRankOp 𝕜 H))
    (f : leftIdealObj M.carrier ⟶ I) :
    ‖leftIdealToFinDimSubspaceFunctor.map f‖ =
      ‖(f ≫ eqToHom (leftIdealObj_range_gen I).symm :
        leftIdealObj M.carrier ⟶ leftIdealObj I.gen.range)‖ := by
  let N : FinDimSubspace 𝕜 H := ⟨I.gen.range, inferInstance⟩
  let φ : leftIdealObj M.carrier ⟶ leftIdealObj N.carrier :=
    f ≫ eqToHom (leftIdealObj_range_gen I).symm
  have hFM : leftIdealToFinDimSubspaceFunctor.obj (leftIdealObj M.carrier) = M :=
    FinDimSubspace.ext (leftIdealObj_gen_range M.carrier)
  have hN : N = leftIdealToFinDimSubspaceFunctor.obj I := rfl
  have hmap : leftIdealToFinDimSubspaceFunctor.map f =
      eqToHom hFM ≫ leftIdealFinDimSubspaceHomEquiv M N φ ≫ eqToHom hN := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    rw [FinDimSubspace.comp_apply, FinDimSubspace.comp_apply, finDimSubspace_eqToHom_coe hN]
    have hsymm : (leftIdealObj M.carrier).gen *
        ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1 =
        (f.toFun (leftIdealObj M.carrier).genMem).1 := by
      have h1 := leftIdealHomEquiv_apply_toFun_coe
        ((leftIdealHomEquiv M.carrier N.carrier).symm φ) (leftIdealObj M.carrier).genMem
      rw [(leftIdealHomEquiv M.carrier N.carrier).apply_symm_apply] at h1
      have hφ : (φ.toFun (leftIdealObj M.carrier).genMem).1 =
          (f.toFun (leftIdealObj M.carrier).genMem).1 := by
        rw [LeftIdealCat.comp_toFun, leftIdeal_eqToHom_coe']
      rw [← hφ, h1]
      rfl
    have hf_idem : (leftIdealObj M.carrier).gen *
        (f.toFun (leftIdealObj M.carrier).genMem).1 =
        (f.toFun (leftIdealObj M.carrier).genMem).1 := by
      obtain ⟨u, hu⟩ := f.exists_mul_right
      rw [hu (leftIdealObj M.carrier).genMem, ← mul_assoc]
      change (leftIdealObj M.carrier).gen * (leftIdealObj M.carrier).gen * u =
        (leftIdealObj M.carrier).gen * u
      rw [(leftIdealObj M.carrier).isIdempotentElem_gen.eq]
    have hm_gen : m.1 ∈ (leftIdealObj M.carrier).gen.range := m.2
    obtain ⟨w, hw⟩ := hm_gen
    change (f.toFun (leftIdealObj M.carrier).genMem).1.toOp m.1 =
      ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1.toOp
        (FinDimSubspace.lin (eqToHom hFM) m).1
    rw [finDimSubspace_eqToHom_coe hFM]
    have hf_op : (f.toFun (leftIdealObj M.carrier).genMem).1.toOp m.1 =
        (f.toFun (leftIdealObj M.carrier).genMem).1.toOp w := by
      have h1 := congrArg (fun op : FiniteRankOp 𝕜 H ↦ op.toOp w) hf_idem
      rw [FiniteRankOp.toOp_mul, ContinuousLinearMap.comp_apply] at h1
      rw [← hw]
      exact h1
    have h0 := congrArg (fun op : FiniteRankOp 𝕜 H ↦ op.toOp w) hsymm
    rw [FiniteRankOp.toOp_mul, ContinuousLinearMap.comp_apply] at h0
    rw [hf_op, ← hw]
    exact h0.symm
  have hnorm_eq :
      ‖eqToHom hFM ≫ leftIdealFinDimSubspaceHomEquiv M N φ ≫ eqToHom hN‖ =
        ‖leftIdealFinDimSubspaceHomEquiv M N φ‖ := by
    apply le_antisymm
    · refine FinDimSubspace.opNorm_le_of_bound _ (norm_nonneg _) fun m ↦ ?_
      rw [FinDimSubspace.comp_apply, FinDimSubspace.comp_apply, finDimSubspace_norm_eqToHom hN]
      have hle := FinDimSubspace.le_opNorm_apply
        (leftIdealFinDimSubspaceHomEquiv M N φ) (FinDimSubspace.lin (eqToHom hFM) m)
      rwa [finDimSubspace_norm_eqToHom hFM] at hle
    · refine FinDimSubspace.opNorm_le_of_bound _ (norm_nonneg _) fun y ↦ ?_
      let my : (leftIdealToFinDimSubspaceFunctor.obj (leftIdealObj M.carrier)).carrier :=
        FinDimSubspace.lin (eqToHom hFM.symm) y
      have hmy_eq : FinDimSubspace.lin (eqToHom hFM) my = y := by
        apply Subtype.ext
        rw [finDimSubspace_eqToHom_coe hFM, finDimSubspace_eqToHom_coe hFM.symm]
      have hle := FinDimSubspace.le_opNorm_apply
        (eqToHom hFM ≫ leftIdealFinDimSubspaceHomEquiv M N φ ≫ eqToHom hN) my
      rw [FinDimSubspace.comp_apply, FinDimSubspace.comp_apply, hmy_eq,
        finDimSubspace_norm_eqToHom hN, finDimSubspace_norm_eqToHom hFM.symm] at hle
      exact hle
  rw [hmap, hnorm_eq, (leftIdealFinDimSubspaceHomEquiv M N).norm_map]
  rfl

theorem isBoundedNormalConeL_iff_exists_finiteRankOp
    (γ : Cone (LeftIdealCat (FiniteRankOp 𝕜 H))) :
    IsBoundedNormalConeL γ ↔ ∃ T : FiniteRankOp 𝕜 H, principalCone T = γ := by
  constructor
  · rintro ⟨α, hα⟩
    let δ := leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv γ
    have hδ_bdd : IsBoundedNormalConeF δ := by
      refine ⟨α, fun M ↦ ?_⟩
      have hFM :
          leftIdealToFinDimSubspaceFunctor.obj (finDimSubspaceToLeftIdealFunctor.obj M) = M :=
        FinDimSubspace.ext (leftIdealObj_gen_range M.carrier)
      have hnorm_eq : ‖δ.app M‖ =
          ‖leftIdealToFinDimSubspaceFunctor.map (γ.app (leftIdealObj M.carrier))‖ := by
        apply le_antisymm
        · refine FinDimSubspace.opNorm_le_of_bound _ (norm_nonneg _) fun m ↦ ?_
          have hnorm_m : ‖FinDimSubspace.lin (eqToHom hFM.symm) m‖ = ‖m‖ := by
            change ‖(FinDimSubspace.lin (eqToHom hFM.symm) m : H)‖ = ‖m.1‖
            rw [finDimSubspace_eqToHom_coe hFM.symm]
          calc ‖FinDimSubspace.lin (δ.app M) m‖
              = ‖FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map
                  (γ.app (leftIdealObj M.carrier)))
                  (FinDimSubspace.lin (eqToHom hFM.symm) m)‖ := rfl
            _ ≤ ‖leftIdealToFinDimSubspaceFunctor.map (γ.app (leftIdealObj M.carrier))‖ *
                  ‖FinDimSubspace.lin (eqToHom hFM.symm) m‖ :=
                FinDimSubspace.le_opNorm_apply _ _
            _ = ‖leftIdealToFinDimSubspaceFunctor.map (γ.app (leftIdealObj M.carrier))‖ * ‖m‖ := by
                rw [hnorm_m]
        · refine FinDimSubspace.opNorm_le_of_bound _ (norm_nonneg _) fun y ↦ ?_
          let y' : (leftIdealToFinDimSubspaceFunctor.obj
              (finDimSubspaceToLeftIdealFunctor.obj M)).carrier := y
          let my : M.carrier := FinDimSubspace.lin (eqToHom hFM) y'
          have harg : FinDimSubspace.lin (eqToHom hFM.symm) my = y' := by
            apply Subtype.ext
            rw [finDimSubspace_eqToHom_coe hFM.symm, finDimSubspace_eqToHom_coe hFM]
          have h1 : FinDimSubspace.lin (δ.app M) my =
              FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map
                (γ.app (leftIdealObj M.carrier))) y := by
            change FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map
              (γ.app (leftIdealObj M.carrier)))
              (FinDimSubspace.lin (eqToHom hFM.symm) my) = _
            rw [harg]
          have hle := FinDimSubspace.le_opNorm_apply (δ.app M) my
          rw [h1] at hle
          have hnorm_y : ‖my‖ = ‖y‖ := congrArg norm (finDimSubspace_eqToHom_coe hFM y)
          rwa [hnorm_y] at hle
      rw [hnorm_eq, norm_leftIdealToFinDimSubspace_map_eq]
      exact hα M
    obtain ⟨T, hT⟩ := (isBoundedNormalConeF_iff_exists_finiteRankOp δ).mp hδ_bdd
    refine ⟨T, ?_⟩
    apply leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.injective
    rw [mapCone_principalCone_eq, hT]
  · rintro ⟨T, rfl⟩
    exact ⟨‖T‖, opNorm_principalCone_app_le T⟩

/-- The canonical operator corresponding to a bounded normal cone in $\mathscr{L}(\mathcal{S})$.
-/
noncomputable def boundedConeLToOp (γ : BoundedConeL 𝕜 H) : FiniteRankOp 𝕜 H :=
  Classical.choose ((isBoundedNormalConeL_iff_exists_finiteRankOp γ.toCone).mp γ.isBounded)

theorem principalConeL_boundedConeLToOp (γ : BoundedConeL 𝕜 H) :
    principalConeL (boundedConeLToOp γ) = γ :=
  BoundedConeL.ext
    (Classical.choose_spec
      ((isBoundedNormalConeL_iff_exists_finiteRankOp γ.toCone).mp γ.isBounded))

theorem boundedConeLToOp_principalConeL (T : FiniteRankOp 𝕜 H) :
    boundedConeLToOp (principalConeL T) = T :=
  principalCone_injective
    (Classical.choose_spec
      ((isBoundedNormalConeL_iff_exists_finiteRankOp (principalCone T)).mp
        (principalConeL T).isBounded))

/-- Equivalence between $\mathcal{S}$ and $B\mathscr{L}(\mathcal{S})$ transporting the normed
algebra structure of $\mathcal{S}$ onto $B\mathscr{L}(\mathcal{S})$. -/
noncomputable def boundedConeLEquiv : FiniteRankOp 𝕜 H ≃ BoundedConeL 𝕜 H where
  toFun := principalConeL
  invFun := boundedConeLToOp
  left_inv := boundedConeLToOp_principalConeL
  right_inv := principalConeL_boundedConeLToOp

noncomputable instance instZeroBoundedConeL : Zero (BoundedConeL 𝕜 H) where
  zero := principalConeL 0

noncomputable instance instAddBoundedConeL : Add (BoundedConeL 𝕜 H) where
  add γ₁ γ₂ := principalConeL (boundedConeLToOp γ₁ + boundedConeLToOp γ₂)

noncomputable instance instNegBoundedConeL : Neg (BoundedConeL 𝕜 H) where
  neg γ := principalConeL (-boundedConeLToOp γ)

noncomputable instance instSubBoundedConeL : Sub (BoundedConeL 𝕜 H) where
  sub γ₁ γ₂ := principalConeL (boundedConeLToOp γ₁ - boundedConeLToOp γ₂)

noncomputable instance instSMulBoundedConeL : SMul 𝕜 (BoundedConeL 𝕜 H) where
  smul c γ := principalConeL (c • boundedConeLToOp γ)

noncomputable instance instMulBoundedConeL : Mul (BoundedConeL 𝕜 H) where
  mul γ₁ γ₂ :=
    ⟨γ₁.toCone * γ₂.toCone, by
      rw [← (principalConeL_boundedConeLToOp γ₁), ← (principalConeL_boundedConeLToOp γ₂)]
      change IsBoundedNormalConeL (principalCone (boundedConeLToOp γ₁) *
        principalCone (boundedConeLToOp γ₂))
      rw [principalCone_mul]
      exact (principalConeL (boundedConeLToOp γ₁ * boundedConeLToOp γ₂)).isBounded⟩

/-- The supremum operator norm function
$\gamma \mapsto \sup_{M \in \mathbf{v}\mathscr{F}(H)} \|\gamma(\mathcal{S} P_M)\|$ on
$B\mathscr{L}(\mathcal{S})$. -/
noncomputable def boundedConeLNormFn (γ : BoundedConeL 𝕜 H) : ℝ :=
  sSup (Set.range fun M : FinDimSubspace 𝕜 H ↦
    ‖(γ.toCone.app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen γ.toCone.vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj γ.toCone.vertex.gen.range)‖)

theorem boundedConeLNormFn_principalConeL (T : FiniteRankOp 𝕜 H) :
    boundedConeLNormFn (principalConeL T) = ‖T‖ := by
  change sSup (Set.range fun M : FinDimSubspace 𝕜 H ↦
    ‖((principalCone T).app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj (principalCone T).vertex.gen.range)‖) = ‖T‖
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨⟨⊥, inferInstance⟩, rfl⟩⟩ ?_
    rintro _ ⟨M, rfl⟩
    exact opNorm_principalCone_app_le T M
  · refine ContinuousLinearMap.opNorm_le_bound _ (by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨M, rfl⟩
      exact norm_nonneg _) fun x ↦ ?_
    let M : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {x}, inferInstance⟩
    have hM_le : ‖projOp M.carrier * T‖ ≤
        sSup (Set.range fun N : FinDimSubspace 𝕜 H ↦
          ‖((principalCone T).app (leftIdealObj N.carrier) ≫
            eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm :
            leftIdealObj N.carrier ⟶ leftIdealObj (principalCone T).vertex.gen.range)‖) := by
      rw [← opNorm_principalCone_app_eq T M]
      exact le_csSup
        ⟨‖T‖, by rintro _ ⟨N, rfl⟩; exact opNorm_principalCone_app_le T N⟩ ⟨M, rfl⟩
    have hx_proj : (projOp M.carrier).toOp x = x :=
      M.carrier.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
    have hTx : T.toOp x = (projOp M.carrier * T).toOp x := by
      change T.toOp x = T.toOp ((projOp M.carrier).toOp x)
      rw [hx_proj]
    calc ‖T.toOp x‖
        = ‖(projOp M.carrier * T).toOp x‖ := by rw [hTx]
      _ ≤ ‖projOp M.carrier * T‖ * ‖x‖ := (projOp M.carrier * T).toOp.le_opNorm x
      _ ≤ _ * ‖x‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg x)

private theorem boundedConeLToOp_zero : boundedConeLToOp (0 : BoundedConeL 𝕜 H) = 0 :=
  boundedConeLToOp_principalConeL 0
private theorem boundedConeLToOp_add (x y : BoundedConeL 𝕜 H) :
    boundedConeLToOp (x + y) = boundedConeLToOp x + boundedConeLToOp y :=
  boundedConeLToOp_principalConeL _
private theorem boundedConeLToOp_neg (x : BoundedConeL 𝕜 H) :
    boundedConeLToOp (-x) = -boundedConeLToOp x := boundedConeLToOp_principalConeL _
private theorem boundedConeLToOp_sub (x y : BoundedConeL 𝕜 H) :
    boundedConeLToOp (x - y) = boundedConeLToOp x - boundedConeLToOp y :=
  boundedConeLToOp_principalConeL _
private theorem boundedConeLToOp_smul (c : 𝕜) (x : BoundedConeL 𝕜 H) :
    boundedConeLToOp (c • x) = c • boundedConeLToOp x := boundedConeLToOp_principalConeL _
private theorem boundedConeLToOp_mul (x y : BoundedConeL 𝕜 H) :
    boundedConeLToOp (x * y) = boundedConeLToOp x * boundedConeLToOp y := by
  have h1 : x * y = principalConeL (boundedConeLToOp x * boundedConeLToOp y) := by
    apply BoundedConeL.ext
    have hx : x.toCone = principalCone (boundedConeLToOp x) :=
      (congrArg BoundedConeL.toCone (principalConeL_boundedConeLToOp x)).symm
    have hy : y.toCone = principalCone (boundedConeLToOp y) :=
      (congrArg BoundedConeL.toCone (principalConeL_boundedConeLToOp y)).symm
    change x.toCone * y.toCone = principalCone (boundedConeLToOp x * boundedConeLToOp y)
    rw [hx, hy, principalCone_mul]
  rw [h1, boundedConeLToOp_principalConeL]

noncomputable instance instAddCommGroupBoundedConeL : AddCommGroup (BoundedConeL 𝕜 H) where
  add_assoc x y z := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((x + y) + z) = boundedConeLToOp (x + (y + z))
    rw [boundedConeLToOp_add, boundedConeLToOp_add, boundedConeLToOp_add, boundedConeLToOp_add,
      add_assoc]
  zero_add x := by
    apply boundedConeLEquiv.symm.injective; change boundedConeLToOp (0 + x) = boundedConeLToOp x
    rw [boundedConeLToOp_add, boundedConeLToOp_zero, zero_add]
  add_zero x := by
    apply boundedConeLEquiv.symm.injective; change boundedConeLToOp (x + 0) = boundedConeLToOp x
    rw [boundedConeLToOp_add, boundedConeLToOp_zero, add_zero]
  nsmul := nsmulRec
  neg_add_cancel x := by
    apply boundedConeLEquiv.symm.injective; change boundedConeLToOp (-x + x) = boundedConeLToOp 0
    rw [boundedConeLToOp_add, boundedConeLToOp_neg, boundedConeLToOp_zero, neg_add_cancel]
  sub_eq_add_neg x y := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (x - y) = boundedConeLToOp (x + -y)
    rw [boundedConeLToOp_sub, boundedConeLToOp_add, boundedConeLToOp_neg, sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm x y := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (x + y) = boundedConeLToOp (y + x)
    rw [boundedConeLToOp_add, boundedConeLToOp_add, add_comm]

/-- The supremum operator norm
$\|\gamma\| = \sup_{M \in \mathbf{v}\mathscr{F}(H)} \|\gamma(\mathcal{S} P_M)\|$ on
$B\mathscr{L}(\mathcal{S})$, making $B\mathscr{L}(\mathcal{S})$ a normed abelian group. -/
noncomputable instance instNormedAddCommGroupBoundedConeL :
    NormedAddCommGroup (BoundedConeL 𝕜 H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := boundedConeLNormFn
      map_zero' := by
        change boundedConeLNormFn (principalConeL 0) = 0
        rw [boundedConeLNormFn_principalConeL, norm_zero]
      add_le' := fun x y ↦ by
        change boundedConeLNormFn (x + y) ≤ boundedConeLNormFn x + boundedConeLNormFn y
        have hxy : boundedConeLNormFn (x + y) = ‖boundedConeLToOp x + boundedConeLToOp y‖ := by
          rw [← principalConeL_boundedConeLToOp (x + y), boundedConeLToOp_add,
            boundedConeLNormFn_principalConeL]
        have hx : boundedConeLNormFn x = ‖boundedConeLToOp x‖ := by
          rw [← boundedConeLNormFn_principalConeL (boundedConeLToOp x),
            principalConeL_boundedConeLToOp]
        have hy : boundedConeLNormFn y = ‖boundedConeLToOp y‖ := by
          rw [← boundedConeLNormFn_principalConeL (boundedConeLToOp y),
            principalConeL_boundedConeLToOp]
        rw [hxy, hx, hy]
        exact norm_add_le _ _
      neg' := fun x ↦ by
        change boundedConeLNormFn (-x) = boundedConeLNormFn x
        have hnx : boundedConeLNormFn (-x) = ‖-boundedConeLToOp x‖ := by
          rw [← principalConeL_boundedConeLToOp (-x), boundedConeLToOp_neg,
            boundedConeLNormFn_principalConeL]
        have hx : boundedConeLNormFn x = ‖boundedConeLToOp x‖ := by
          rw [← boundedConeLNormFn_principalConeL (boundedConeLToOp x),
            principalConeL_boundedConeLToOp]
        rw [hnx, hx]
        exact norm_neg _
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        change x = 0
        have hx : boundedConeLNormFn x = ‖boundedConeLToOp x‖ := by
          rw [← boundedConeLNormFn_principalConeL (boundedConeLToOp x),
            principalConeL_boundedConeLToOp]
        rw [hx, norm_eq_zero] at h
        have h1 : principalConeL (boundedConeLToOp x) = principalConeL 0 :=
          congrArg principalConeL h
        rw [principalConeL_boundedConeLToOp] at h1
        exact h1 }

theorem norm_principalConeL_eq (T : FiniteRankOp 𝕜 H) :
    ‖principalConeL T‖ = ‖T‖ := by
  change boundedConeLNormFn (principalConeL T) = ‖T‖
  exact boundedConeLNormFn_principalConeL T

private theorem norm_boundedConeL_eq_op (x : BoundedConeL 𝕜 H) :
    ‖x‖ = ‖boundedConeLToOp x‖ := by
  rw [← norm_principalConeL_eq (boundedConeLToOp x), principalConeL_boundedConeLToOp]

noncomputable instance instNonUnitalNormedRingBoundedConeL :
    NonUnitalNormedRing (BoundedConeL 𝕜 H) where
  dist_eq _ _ := rfl
  left_distrib x y z := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (x * (y + z)) = boundedConeLToOp (x * y + x * z)
    rw [boundedConeLToOp_mul, boundedConeLToOp_add, boundedConeLToOp_add,
      boundedConeLToOp_mul, boundedConeLToOp_mul, mul_add]
  right_distrib x y z := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((x + y) * z) = boundedConeLToOp (x * z + y * z)
    rw [boundedConeLToOp_mul, boundedConeLToOp_add, boundedConeLToOp_add,
      boundedConeLToOp_mul, boundedConeLToOp_mul, add_mul]
  zero_mul x := by
    apply boundedConeLEquiv.symm.injective; change boundedConeLToOp (0 * x) = boundedConeLToOp 0
    rw [boundedConeLToOp_mul, boundedConeLToOp_zero, zero_mul]
  mul_zero x := by
    apply boundedConeLEquiv.symm.injective; change boundedConeLToOp (x * 0) = boundedConeLToOp 0
    rw [boundedConeLToOp_mul, boundedConeLToOp_zero, mul_zero]
  mul_assoc x y z := by
    apply BoundedConeL.ext
    change (x.toCone * y.toCone) * z.toCone = x.toCone * (y.toCone * z.toCone)
    rw [mul_assoc]
  norm_mul_le x y := by
    rw [norm_boundedConeL_eq_op (x * y), boundedConeLToOp_mul,
      norm_boundedConeL_eq_op x, norm_boundedConeL_eq_op y]
    exact norm_mul_le _ _

noncomputable instance instNormedSpaceBoundedConeL : NormedSpace 𝕜 (BoundedConeL 𝕜 H) where
  one_smul x := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((1 : 𝕜) • x) = boundedConeLToOp x
    rw [boundedConeLToOp_smul, one_smul]
  mul_smul c d x := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((c * d) • x) = boundedConeLToOp (c • (d • x))
    rw [boundedConeLToOp_smul, boundedConeLToOp_smul, boundedConeLToOp_smul, mul_smul]
  smul_zero c := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (c • (0 : BoundedConeL 𝕜 H)) = boundedConeLToOp 0
    rw [boundedConeLToOp_smul, boundedConeLToOp_zero, smul_zero]
  smul_add c x y := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (c • (x + y)) = boundedConeLToOp (c • x + c • y)
    rw [boundedConeLToOp_smul, boundedConeLToOp_add, boundedConeLToOp_add,
      boundedConeLToOp_smul, boundedConeLToOp_smul, smul_add]
  add_smul c d x := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((c + d) • x) = boundedConeLToOp (c • x + d • x)
    rw [boundedConeLToOp_smul, boundedConeLToOp_add, boundedConeLToOp_smul,
      boundedConeLToOp_smul, add_smul]
  zero_smul x := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp ((0 : 𝕜) • x) = boundedConeLToOp 0
    rw [boundedConeLToOp_smul, boundedConeLToOp_zero, zero_smul]
  norm_smul_le c x := by
    rw [norm_boundedConeL_eq_op (c • x), boundedConeLToOp_smul, norm_boundedConeL_eq_op x,
      norm_smul]

/-- **Theorem 5.2 (normed space isomorphism)**: The map $T \mapsto \rho^T$ is a `𝕜`-linear
isometric isomorphism from $\mathcal{S}$ onto $B\mathscr{L}(\mathcal{S})$. -/
noncomputable def boundedConeLLinearIsometryEquiv :
    FiniteRankOp 𝕜 H ≃ₗᵢ[𝕜] BoundedConeL 𝕜 H where
  toFun := principalConeL
  invFun := boundedConeLToOp
  left_inv := boundedConeLToOp_principalConeL
  right_inv := principalConeL_boundedConeLToOp
  map_add' T₁ T₂ := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (principalConeL (T₁ + T₂)) =
      boundedConeLToOp (principalConeL T₁ + principalConeL T₂)
    rw [boundedConeLToOp_add, boundedConeLToOp_principalConeL,
      boundedConeLToOp_principalConeL, boundedConeLToOp_principalConeL]
  map_smul' c T := by
    apply boundedConeLEquiv.symm.injective
    change boundedConeLToOp (principalConeL (c • T)) =
      boundedConeLToOp ((RingHom.id 𝕜 c) • principalConeL T)
    rw [boundedConeLToOp_smul, boundedConeLToOp_principalConeL,
      boundedConeLToOp_principalConeL, RingHom.id_apply]
  norm_map' T := norm_principalConeL_eq T

/-- **Theorem 5.2 (multiplicative isomorphism)**: The map $T \mapsto \rho^T$ preserves cone
multiplication $\rho^{T_1 T_2} = \rho^{T_1} \cdot \rho^{T_2}$ and yields a multiplicative
isomorphism $\mathcal{S} \simeq* B\mathscr{L}(\mathcal{S})$. -/
noncomputable def boundedConeLMulEquiv :
    FiniteRankOp 𝕜 H ≃* BoundedConeL 𝕜 H where
  toFun := principalConeL
  invFun := boundedConeLToOp
  left_inv := boundedConeLToOp_principalConeL
  right_inv := principalConeL_boundedConeLToOp
  map_mul' T₁ T₂ := by
    apply BoundedConeL.ext
    exact (principalCone_mul T₁ T₂).symm

end Theorem52

section Theorem53

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private theorem rightIdeal_eqToHom_coe' {I J : RightIdealCat (FiniteRankOp 𝕜 H)}
    (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).1 = x.1 := by
  cases h; rfl

private theorem star_ker_eq_range_orth (A : FiniteRankOp 𝕜 H) :
    (star A).ker = A.rangeᗮ := by
  ext x
  rw [FiniteRankOp.mem_ker_iff, Submodule.mem_orthogonal]
  constructor
  · rintro hx _ ⟨y, rfl⟩
    change (inner 𝕜 (A.toOp y) x : 𝕜) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← FiniteRankOp.toOp_star, hx, inner_zero_right]
  · intro horth
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    have h1 : (inner 𝕜 ((star A).toOp x) ((star A).toOp x) : 𝕜) =
        inner 𝕜 (A.toOp ((star A).toOp x)) x := by
      rw [FiniteRankOp.toOp_star]
      exact ContinuousLinearMap.adjoint_inner_right A.toOp ((star A).toOp x) x
    rw [h1]
    exact horth (A.toOp ((star A).toOp x)) ⟨(star A).toOp x, rfl⟩

omit [CompleteSpace H] in
private theorem cancel_right_greenR {M : Submodule 𝕜 H} [FiniteDimensional 𝕜 M]
    {A B : FiniteRankOp 𝕜 H}
    (hgen : A * (rightIdealObj M).gen = B * (rightIdealObj M).gen)
    (hA : A * projOp M = A) (hB : B * projOp M = B) : A = B := by
  have hR : GreenR (rightIdealObj M).gen (projOp M) :=
    (RightIdealCat.mkObj_eq_mkObj_iff (rightIdealObj M).isIdempotentElem_gen
      (isIdempotentElem_projOp M)).mp (rightIdealObj M).mkObj_gen
  obtain ⟨u, hu⟩ := hR.2
  have hAu : A * projOp M = B * projOp M := by
    apply WithOne.coe_inj.mp
    calc (A : WithOne (FiniteRankOp 𝕜 H)) * projOp M
        = (A : WithOne (FiniteRankOp 𝕜 H)) * ((rightIdealObj M).gen * u) := by rw [hu]
      _ = ((A * (rightIdealObj M).gen : FiniteRankOp 𝕜 H) :
            WithOne (FiniteRankOp 𝕜 H)) * u := by rw [← mul_assoc, WithOne.coe_mul]
      _ = ((B * (rightIdealObj M).gen : FiniteRankOp 𝕜 H) :
            WithOne (FiniteRankOp 𝕜 H)) * u := by rw [hgen]
      _ = (B : WithOne (FiniteRankOp 𝕜 H)) * ((rightIdealObj M).gen * u) := by
            rw [WithOne.coe_mul, mul_assoc]
      _ = (B : WithOne (FiniteRankOp 𝕜 H)) * projOp M := by rw [← hu]
  exact hA.symm.trans (hAu.trans hB)

private theorem principalRightCone_star_app_symm_val (T : FiniteRankOp 𝕜 H)
    (M : FinDimSubspace 𝕜 H) :
    let _ : FiniteDimensional 𝕜 (principalRightCone (star T)).vertex.gen.kerᗮ :=
      finiteDimensional_ker_orthogonal (principalRightCone (star T)).vertex.gen
    ((rightIdealHomEquiv M.carrier (principalRightCone (star T)).vertex.gen.kerᗮ).symm
      ((principalRightCone (star T)).app (rightIdealObj M.carrier) ≫
        eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm)).1 =
      star (projOp M.carrier * T) := by
  intro _
  set ψ : rightIdealObj M.carrier ⟶
      rightIdealObj (principalRightCone (star T)).vertex.gen.kerᗮ :=
    (principalRightCone (star T)).app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm
  set U := (rightIdealHomEquiv M.carrier (principalRightCone (star T)).vertex.gen.kerᗮ).symm ψ
  have hmul : ∀ x : (rightIdealObj M.carrier).carrier,
      U.1 * x.1 = star (projOp M.carrier * T) * x.1 := by
    intro x
    have h1 := rightIdealHomEquiv_apply_toFun_coe U x
    rw [(rightIdealHomEquiv _ _).apply_symm_apply] at h1
    have hψ : (ψ.toFun x).1 = star T * x.1 := by
      rw [RightIdealCat.comp_toFun, rightIdeal_eqToHom_coe', principalRightCone_app_toFun_coe]
    have hx : projOp M.carrier * x.1 = x.1 :=
      (projOp_mul_eq_self_iff x.1).mpr ((mem_rightIdealObj_iff M.carrier x.1).mp x.2)
    rw [← h1, hψ, star_mul, star_projOp, mul_assoc, hx]
  have hproj_rhs : star (projOp M.carrier * T) * projOp M.carrier =
      star (projOp M.carrier * T) := by
    rw [star_mul, star_projOp, mul_assoc, isIdempotentElem_projOp M.carrier]
  have hU_fix : U.1 * projOp M.carrier = U.1 := by
    apply star_injective
    rw [star_mul, star_projOp]
    have hker : M.carrierᗮ ≤ (star U.1).ker := by
      rw [star_ker_eq_range_orth]
      exact Submodule.orthogonal_le U.2.2
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    have horth : v - M.carrier.starProjection v ∈ M.carrierᗮ := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact M.carrierᗮ.starProjection_apply_mem v
    have hker0 : (star U.1).toOp (v - M.carrier.starProjection v) = 0 := hker horth
    have hsub0 : (star U.1).toOp v - (star U.1).toOp (M.carrier.starProjection v) = 0 := by
      rw [← map_sub]; exact hker0
    change (star U.1).toOp (M.carrier.starProjection v) = (star U.1).toOp v
    exact (sub_eq_zero.mp hsub0).symm
  exact cancel_right_greenR (hmul (rightIdealObj M.carrier).genMem) hU_fix hproj_rhs

theorem opNorm_principalRightCone_star_app_eq (T : FiniteRankOp 𝕜 H)
    (M : FinDimSubspace 𝕜 H) :
    ‖((principalRightCone (star T)).app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm :
      rightIdealObj M.carrier ⟶
        @rightIdealObj 𝕜 H _ _ _ (principalRightCone (star T)).vertex.gen.kerᗮ
          (finiteDimensional_ker_orthogonal (principalRightCone (star T)).vertex.gen))‖ =
      ‖projOp M.carrier * T‖ := by
  have : FiniteDimensional 𝕜 (principalRightCone (star T)).vertex.gen.kerᗮ :=
    finiteDimensional_ker_orthogonal (principalRightCone (star T)).vertex.gen
  rw [rightIdealHom_norm_def, principalRightCone_star_app_symm_val, FiniteRankOp.norm_star]

theorem opNorm_principalRightCone_star_app_le (T : FiniteRankOp 𝕜 H)
    (M : FinDimSubspace 𝕜 H) :
    ‖((principalRightCone (star T)).app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm :
      rightIdealObj M.carrier ⟶
        @rightIdealObj 𝕜 H _ _ _ (principalRightCone (star T)).vertex.gen.kerᗮ
          (finiteDimensional_ker_orthogonal (principalRightCone (star T)).vertex.gen))‖ ≤ ‖T‖ := by
  rw [opNorm_principalRightCone_star_app_eq]
  calc ‖projOp M.carrier * T‖
      ≤ ‖projOp M.carrier‖ * ‖T‖ := norm_mul_le _ _
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right (norm_projOp_le_one M.carrier) (norm_nonneg T)
    _ = ‖T‖ := one_mul _

/-- The dual principal normal cone $\lambda^{T^*} \in B\mathscr{R}(\mathcal{S})$ associated to a
bounded finite-rank operator $T \in \mathcal{S}$. -/
noncomputable def principalRightConeR (T : FiniteRankOp 𝕜 H) : BoundedConeR 𝕜 H where
  toCone := principalRightCone (star T)
  isBounded := ⟨‖T‖, opNorm_principalRightCone_star_app_le T⟩

private theorem leftIdealRightIdealHomEquiv_apply_toFun_coe' {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (φ : leftIdealObj M ⟶ leftIdealObj N) (x : (rightIdealObj M).carrier) :
    ((leftIdealRightIdealHomEquiv M N φ).toFun x).1 =
      star ((leftIdealHomEquiv M N).symm φ).1 * x.1 :=
  rightIdealHomEquiv_apply_toFun_coe _ x

private theorem mapCone_principalCone_eq_principalRightCone (T : FiniteRankOp 𝕜 H) :
    leftIdealNormalCatIsoRightIdeal.coneMulEquiv (principalCone T) =
      principalRightCone (star T) := by
  rw [NormalCatIso.coneMulEquiv_apply]
  have hv :
      (leftIdealNormalCatIsoRightIdeal.mapCone (principalCone T)).vertex =
        (principalRightCone (star T)).vertex := by
    rw [NormalCatIso.mapCone_vertex]
    apply RightIdealCat.ext
    rw [principalRightCone_vertex, RightIdealCat.idealObj_carrier]
    change rightPrincipalIdeal (projOp (principalCone T).vertex.gen.range) =
      rightPrincipalIdeal (star T)
    rw [rightPrincipalIdeal_eq_iff, projOp_ker, principalCone_vertex,
      leftIdeal_idealObj_gen_range, star_ker_eq_range_orth]
  refine Cone.ext_of_vertex_eq hv fun J ↦ ?_
  apply RightIdealCat.Hom.ext_val
  intro x
  let I0 := leftIdealNormalCatIsoRightIdeal.inverse.obj J
  let x0 : (rightIdealObj I0.gen.range).carrier :=
    (eqToHom (leftIdealNormalCatIsoRightIdeal.functor_obj_inv J).symm).toFun x
  have hx0 : x0.1 = x.1 := rightIdeal_eqToHom_coe' _ x
  rw [RightIdealCat.comp_toFun, rightIdeal_eqToHom_coe', NormalCatIso.mapCone_app,
    RightIdealCat.comp_toFun]
  change ((leftIdealRightIdealHomEquiv I0.gen.range (principalCone T).vertex.gen.range
    (eqToHom (leftIdealObj_range_gen I0) ≫
      (principalCone T).app I0 ≫
      eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm)).toFun x0).1 =
    (((principalRightCone (star T)).app J).toFun x).1
  rw [leftIdealRightIdealHomEquiv_apply_toFun_coe', principalRightCone_app_toFun_coe, hx0]
  have hsymm :
      ((leftIdealHomEquiv I0.gen.range (principalCone T).vertex.gen.range).symm
        (eqToHom (leftIdealObj_range_gen I0) ≫
          (principalCone T).app I0 ≫
          eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm)).1 =
        projOp I0.gen.range * T := by
    let M : FinDimSubspace 𝕜 H := ⟨I0.gen.range, inferInstance⟩
    have h1 :
        eqToHom (leftIdealObj_range_gen I0) ≫
          (principalCone T).app I0 ≫
          eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm =
        (principalCone T).app (leftIdealObj M.carrier) ≫
          eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm := by
      apply LeftIdealCat.Hom.ext_val
      intro y
      rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun,
        leftIdeal_eqToHom_coe', principalCone_app_toFun_coe, leftIdeal_eqToHom_coe',
        leftIdeal_eqToHom_coe', principalCone_app_toFun_coe]
    change ((leftIdealHomEquiv M.carrier (principalCone T).vertex.gen.range).symm
      (eqToHom (leftIdealObj_range_gen I0) ≫
        (principalCone T).app I0 ≫
        eqToHom (leftIdealObj_range_gen (principalCone T).vertex).symm)).1 =
      projOp M.carrier * T
    rw [h1]
    exact principalCone_app_symm_val T M
  rw [hsymm, star_mul, star_projOp, mul_assoc]
  have hx : projOp I0.gen.range * x.1 = x.1 :=
    (projOp_mul_eq_self_iff x.1).mpr
      ((mem_rightIdealObj_iff I0.gen.range x.1).mp (hx0 ▸ x0.2))
  rw [hx]

theorem principalRightCone_star_injective :
    Function.Injective
      (fun T : FiniteRankOp 𝕜 H ↦ principalRightCone (star T)) := by
  intro T₁ T₂ hEq
  have h1 := congrArg leftIdealNormalCatIsoRightIdeal.coneMulEquiv.symm hEq
  dsimp only at h1
  rw [← mapCone_principalCone_eq_principalRightCone,
    ← mapCone_principalCone_eq_principalRightCone,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h1
  exact principalCone_injective h1

private theorem leftIdealRightIdealHomEquiv_symm_congr
    {M₁ M₂ N₁ N₂ : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M₁] [FiniteDimensional 𝕜 M₂]
    [FiniteDimensional 𝕜 N₁] [FiniteDimensional 𝕜 N₂]
    (hM : M₁ = N₁) (hN : M₂ = N₂)
    (ψ₁ : rightIdealObj M₁ ⟶ rightIdealObj M₂)
    (ψ₂ : rightIdealObj N₁ ⟶ rightIdealObj N₂)
    (hψ : ∀ (z₁ : (rightIdealObj M₁).carrier) (z₂ : (rightIdealObj N₁).carrier),
      z₁.1 = z₂.1 → (ψ₁.toFun z₁).1 = (ψ₂.toFun z₂).1)
    (y₁ : (leftIdealObj M₁).carrier) (y₂ : (leftIdealObj N₁).carrier)
    (hy : y₁.1 = y₂.1) :
    (((leftIdealRightIdealHomEquiv M₁ M₂).symm ψ₁).toFun y₁).1 =
      (((leftIdealRightIdealHomEquiv N₁ N₂).symm ψ₂).toFun y₂).1 := by
  subst M₁ M₂
  have hy_eq : y₁ = y₂ := Subtype.ext hy
  subst hy_eq
  have hψ_eq : ψ₁ = ψ₂ := RightIdealCat.Hom.ext_val fun z ↦ hψ z z rfl
  rw [hψ_eq]

private theorem norm_leftIdealRightIdealHomEquiv_symm_app
    (γ : Cone (RightIdealCat (FiniteRankOp 𝕜 H))) (M : FinDimSubspace 𝕜 H) :
    let _ : FiniteDimensional 𝕜 γ.vertex.gen.kerᗮ := finiteDimensional_ker_orthogonal γ.vertex.gen
    let δ := leftIdealNormalCatIsoRightIdeal.symm.mapCone γ
    ‖(δ.app (leftIdealObj M.carrier) ≫
      eqToHom (leftIdealObj_range_gen δ.vertex).symm :
      leftIdealObj M.carrier ⟶ leftIdealObj δ.vertex.gen.range)‖ =
      ‖(γ.app (rightIdealObj M.carrier) ≫
        eqToHom (rightIdealObj_ker_orth_gen γ.vertex).symm :
        rightIdealObj M.carrier ⟶ rightIdealObj γ.vertex.gen.kerᗮ)‖ := by
  intro _
  set δ := leftIdealNormalCatIsoRightIdeal.symm.mapCone γ
  let M0 : FinDimSubspace 𝕜 H := ⟨(leftIdealObj M.carrier).gen.range, inferInstance⟩
  let N : FinDimSubspace 𝕜 H := ⟨γ.vertex.gen.kerᗮ, inferInstance⟩
  let ψ : rightIdealObj M.carrier ⟶ rightIdealObj N.carrier :=
    γ.app (rightIdealObj M.carrier) ≫ eqToHom (rightIdealObj_ker_orth_gen γ.vertex).symm
  let φ : leftIdealObj M.carrier ⟶ leftIdealObj δ.vertex.gen.range :=
    δ.app (leftIdealObj M.carrier) ≫ eqToHom (leftIdealObj_range_gen δ.vertex).symm
  have hM0_eq : leftIdealObj M0.carrier = leftIdealObj M.carrier :=
    leftIdealObj_range_gen (leftIdealObj M.carrier)
  have hv_eq : leftIdealObj δ.vertex.gen.range = leftIdealObj N.carrier := by
    congr 1
    exact leftIdealObj_gen_range N.carrier
  have hJ0_eq : rightIdealObj M0.carrier = rightIdealObj M.carrier := by
    congr 1
    exact leftIdealObj_gen_range M.carrier
  let φ' : leftIdealObj M0.carrier ⟶ leftIdealObj N.carrier :=
    eqToHom hM0_eq ≫ φ ≫ eqToHom hv_eq
  let ψ' : rightIdealObj M0.carrier ⟶ rightIdealObj N.carrier :=
    eqToHom hJ0_eq ≫ ψ
  have hsymm : ((leftIdealHomEquiv M0.carrier N.carrier).symm φ').1 =
      star ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ').1 := by
    apply star_injective
    rw [star_star]
    have h1 : ((leftIdealRightIdealHomEquiv M0.carrier N.carrier φ').toFun
        (rightIdealObj M0.carrier).genMem).1 =
        star ((leftIdealHomEquiv M0.carrier N.carrier).symm φ').1 *
          (rightIdealObj M0.carrier).gen :=
      leftIdealRightIdealHomEquiv_apply_toFun_coe' φ' (rightIdealObj M0.carrier).genMem
    have h2 : (ψ'.toFun (rightIdealObj M0.carrier).genMem).1 =
        ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ').1 *
          (rightIdealObj M0.carrier).gen := by
      have h2' := rightIdealHomEquiv_apply_toFun_coe
        ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ') (rightIdealObj M0.carrier).genMem
      rw [(rightIdealHomEquiv M0.carrier N.carrier).apply_symm_apply] at h2'
      exact h2'
    have hφ'_eq : φ' = (leftIdealRightIdealHomEquiv M0.carrier N.carrier).symm ψ' := by
      apply LeftIdealCat.Hom.ext_val
      intro y
      have hφ'_def : φ' = (eqToHom hM0_eq ≫
          (δ.app (leftIdealObj M.carrier) ≫ eqToHom (leftIdealObj_range_gen δ.vertex).symm)) ≫
          eqToHom hv_eq := by
        simp [φ', φ, Category.assoc]
      rw [hφ'_def, LeftIdealCat.comp_toFun, leftIdeal_eqToHom_coe',
        LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, leftIdeal_eqToHom_coe']
      have hδ_app : δ.app (leftIdealObj M.carrier) =
          eqToHom (leftIdealNormalCatIsoRightIdeal.symm.functor_obj_inv
            (leftIdealObj M.carrier)).symm ≫
          leftIdealNormalCatIsoRightIdeal.symm.functor.map
            (γ.app (leftIdealNormalCatIsoRightIdeal.symm.inverse.obj (leftIdealObj M.carrier))) :=
        NormalCatIso.mapCone_app leftIdealNormalCatIsoRightIdeal.symm γ (leftIdealObj M.carrier)
      rw [hδ_app, LeftIdealCat.comp_toFun]
      have hM1 : (rightIdealObj M0.carrier).gen.kerᗮ = M0.carrier := by
        have hker : IsClosed ((rightIdealObj M0.carrier).gen.ker : Set H) :=
          (rightIdealObj M0.carrier).gen.toOp.isClosed_ker
        have : CompleteSpace (rightIdealObj M0.carrier).gen.ker := hker.completeSpace_coe
        have hR : GreenR (rightIdealObj M0.carrier).gen (projOp M0.carrier) :=
          (RightIdealCat.mkObj_eq_mkObj_iff (rightIdealObj M0.carrier).isIdempotentElem_gen
            (isIdempotentElem_projOp M0.carrier)).mp (rightIdealObj M0.carrier).mkObj_gen
        have h1 := greenR_iff_rightPrincipalIdeal_eq.mp hR
        rw [rightPrincipalIdeal_eq_iff, projOp_ker] at h1
        rw [h1, Submodule.orthogonal_orthogonal]
      have : FiniteDimensional 𝕜 (rightIdealObj M0.carrier).gen.kerᗮ :=
        hM1.symm ▸ M0.finiteDimensional
      refine leftIdealRightIdealHomEquiv_symm_congr hM1 rfl _ ψ'
        (fun z₁ z₂ hz ↦ ?_) _ y
        (by rw [leftIdeal_eqToHom_coe', leftIdeal_eqToHom_coe'])
      have hψ2_val : (ψ'.toFun z₂).1 =
          ((γ.app (rightIdealObj M.carrier)).toFun ((eqToHom hJ0_eq).toFun z₂)).1 := by
        have hψ'_def : ψ' = eqToHom hJ0_eq ≫
            (γ.app (rightIdealObj M.carrier) ≫
              eqToHom (rightIdealObj_ker_orth_gen γ.vertex).symm) := rfl
        rw [hψ'_def, RightIdealCat.comp_toFun, RightIdealCat.comp_toFun, rightIdeal_eqToHom_coe']
      have hJ_comp : ∀ {I J : RightIdealCat (FiniteRankOp 𝕜 H)} (h : I = J)
          (x : I.carrier) (y : J.carrier),
          x.1 = y.1 → ((γ.app I).toFun x).1 = ((γ.app J).toFun y).1 := by
        intro I J h; cases h; intro x y hxy
        exact congrArg (fun u ↦ ((γ.app I).toFun u).1) (Subtype.ext hxy)
      change ((eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj M0.carrier)) ≫
          γ.app (rightIdealObj M0.carrier) ≫
          eqToHom (rightIdealObj_ker_orth_gen γ.vertex).symm).toFun z₁).1 =
        (ψ'.toFun z₂).1
      rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun, rightIdeal_eqToHom_coe', hψ2_val]
      exact hJ_comp hJ0_eq _ _
        (by rw [rightIdeal_eqToHom_coe', rightIdeal_eqToHom_coe', hz])
    have h12 : star ((leftIdealHomEquiv M0.carrier N.carrier).symm φ').1 *
        (rightIdealObj M0.carrier).gen =
        ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ').1 *
          (rightIdealObj M0.carrier).gen := by
      rw [← h1, ← h2, hφ'_eq, (leftIdealRightIdealHomEquiv M0.carrier N.carrier).apply_symm_apply]
    set U0 := ((leftIdealHomEquiv M0.carrier N.carrier).symm φ').1
    set V0 := ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ').1
    have hprojL : star U0 * projOp M0.carrier = star U0 := by
      refine FiniteRankOp.ext (ContinuousLinearMap.ext fun v ↦ ?_)
      change M0.carrier.starProjection ((star U0).toOp v) = (star U0).toOp v
      rw [Submodule.starProjection_eq_self_iff (K := M0.carrier),
        ← Submodule.orthogonal_orthogonal M0.carrier, Submodule.mem_orthogonal]
      intro z hz
      have hU0z : U0.toOp z = 0 := ((leftIdealHomEquiv M0.carrier N.carrier).symm φ').2.1 hz
      change (inner 𝕜 z ((star U0).toOp v) : 𝕜) = 0
      rw [FiniteRankOp.toOp_star, ContinuousLinearMap.adjoint_inner_right, hU0z, inner_zero_left]
    have hprojR : V0 * projOp M0.carrier = V0 := by
      refine FiniteRankOp.ext (ContinuousLinearMap.ext fun v ↦ ?_)
      change M0.carrier.starProjection (V0.toOp v) = V0.toOp v
      rw [Submodule.starProjection_eq_self_iff (K := M0.carrier)]
      exact ((rightIdealHomEquiv M0.carrier N.carrier).symm ψ').2.2 ⟨v, rfl⟩
    exact cancel_right_greenR h12 hprojL hprojR
  have hnorm_φ : ‖φ‖ = ‖φ'‖ := by
    apply le_antisymm
    · refine (opNorm_leftIdealHom_eq φ).2 _ (norm_nonneg _) fun x ↦ ?_
      let x0 : (leftIdealObj M0.carrier).carrier := (eqToHom hM0_eq.symm).toFun x
      have hx0 : x0.1 = x.1 := leftIdeal_eqToHom_coe' hM0_eq.symm x
      have hx_eq : (eqToHom hM0_eq).toFun x0 = x :=
        Subtype.ext ((leftIdeal_eqToHom_coe' hM0_eq x0).trans hx0)
      have hval : (φ.toFun x).1 = (φ'.toFun x0).1 := by
        have hφ'_def : φ' = (eqToHom hM0_eq ≫ φ) ≫ eqToHom hv_eq := by simp [φ', Category.assoc]
        have hstep : ((eqToHom hM0_eq ≫ φ).toFun x0).1 = (φ.toFun x).1 := by
          rw [LeftIdealCat.comp_toFun, hx_eq]
        calc (φ.toFun x).1
            = ((eqToHom hM0_eq ≫ φ).toFun x0).1 := hstep.symm
          _ = (((eqToHom hM0_eq ≫ φ) ≫ eqToHom hv_eq).toFun x0).1 := by
                rw [LeftIdealCat.comp_toFun (eqToHom hM0_eq ≫ φ) (eqToHom hv_eq) x0,
                  leftIdeal_eqToHom_coe']
          _ = (φ'.toFun x0).1 := by rw [← hφ'_def]
      rw [hval, ← congrArg norm hx0]; exact (opNorm_leftIdealHom_eq φ').1 x0
    · refine (opNorm_leftIdealHom_eq φ').2 _ (norm_nonneg _) fun x0 ↦ ?_
      let x : (leftIdealObj M.carrier).carrier := (eqToHom hM0_eq).toFun x0
      have hx : x.1 = x0.1 := leftIdeal_eqToHom_coe' hM0_eq x0
      have hval : (φ'.toFun x0).1 = (φ.toFun x).1 := by
        have hφ'_def : φ' = (eqToHom hM0_eq ≫ φ) ≫ eqToHom hv_eq := by simp [φ', Category.assoc]
        rw [hφ'_def, LeftIdealCat.comp_toFun, leftIdeal_eqToHom_coe', LeftIdealCat.comp_toFun]
      rw [hval, ← congrArg norm hx]; exact (opNorm_leftIdealHom_eq φ).1 x
  have hnorm_ψ : ‖ψ'‖ = ‖ψ‖ := by
    apply le_antisymm
    · refine (opNorm_rightIdealHom_eq ψ').2 _ (norm_nonneg _) fun z0 ↦ ?_
      let z : (rightIdealObj M.carrier).carrier := (eqToHom hJ0_eq).toFun z0
      have hz : z.1 = z0.1 := rightIdeal_eqToHom_coe' hJ0_eq z0
      have hval : (ψ'.toFun z0).1 = (ψ.toFun z).1 := by
        have hψ'_def : ψ' = eqToHom hJ0_eq ≫ ψ := rfl
        rw [hψ'_def, RightIdealCat.comp_toFun]
      rw [hval, ← congrArg norm hz]; exact (opNorm_rightIdealHom_eq ψ).1 z
    · refine (opNorm_rightIdealHom_eq ψ).2 _ (norm_nonneg _) fun z ↦ ?_
      let z0 : (rightIdealObj M0.carrier).carrier := (eqToHom hJ0_eq.symm).toFun z
      have hz0 : z0.1 = z.1 := rightIdeal_eqToHom_coe' hJ0_eq.symm z
      have hz_eq : (eqToHom hJ0_eq).toFun z0 = z :=
        Subtype.ext ((rightIdeal_eqToHom_coe' hJ0_eq z0).trans hz0)
      have hval : (ψ.toFun z).1 = (ψ'.toFun z0).1 := by
        have hψ'_def : ψ' = eqToHom hJ0_eq ≫ ψ := rfl
        have hstep : ((eqToHom hJ0_eq ≫ ψ).toFun z0).1 = (ψ.toFun z).1 := by
          rw [RightIdealCat.comp_toFun, hz_eq]
        rw [hψ'_def, hstep]
      have hnorm_z : ‖z0.1‖ = ‖z.1‖ := congrArg norm hz0
      rw [hval, ← hnorm_z]
      exact (opNorm_rightIdealHom_eq ψ').1 z0
  change ‖φ‖ = ‖ψ‖
  rw [hnorm_φ, ← hnorm_ψ, leftIdealHom_norm_def, rightIdealHom_norm_def, hsymm,
    FiniteRankOp.norm_star]

theorem isBoundedNormalConeR_iff_exists_finiteRankOp
    (γ : Cone (RightIdealCat (FiniteRankOp 𝕜 H))) :
    IsBoundedNormalConeR γ ↔ ∃ T : FiniteRankOp 𝕜 H, principalRightCone (star T) = γ := by
  constructor
  · rintro ⟨α, hα⟩
    let δ := leftIdealNormalCatIsoRightIdeal.symm.mapCone γ
    have hδ_bdd : IsBoundedNormalConeL δ := by
      refine ⟨α, fun M ↦ ?_⟩
      rw [norm_leftIdealRightIdealHomEquiv_symm_app γ M]
      exact hα M
    obtain ⟨S, hS⟩ := (isBoundedNormalConeL_iff_exists_finiteRankOp δ).mp hδ_bdd
    refine ⟨S, ?_⟩
    apply leftIdealNormalCatIsoRightIdeal.coneMulEquiv.symm.injective
    rw [← mapCone_principalCone_eq_principalRightCone S, MulEquiv.symm_apply_apply,
      NormalCatIso.coneMulEquiv_symm_apply]
    exact hS
  · rintro ⟨T, rfl⟩
    exact ⟨‖T‖, opNorm_principalRightCone_star_app_le T⟩

/-- The canonical operator corresponding to a bounded normal cone in $\mathscr{R}(\mathcal{S})$.
-/
noncomputable def boundedConeRToOp (γ : BoundedConeR 𝕜 H) : FiniteRankOp 𝕜 H :=
  Classical.choose ((isBoundedNormalConeR_iff_exists_finiteRankOp γ.toCone).mp γ.isBounded)

theorem principalRightConeR_boundedConeRToOp (γ : BoundedConeR 𝕜 H) :
    principalRightConeR (boundedConeRToOp γ) = γ :=
  BoundedConeR.ext
    (Classical.choose_spec
      ((isBoundedNormalConeR_iff_exists_finiteRankOp γ.toCone).mp γ.isBounded))

theorem boundedConeRToOp_principalRightConeR (T : FiniteRankOp 𝕜 H) :
    boundedConeRToOp (principalRightConeR T) = T :=
  principalRightCone_star_injective
    (Classical.choose_spec
      ((isBoundedNormalConeR_iff_exists_finiteRankOp (principalRightCone (star T))).mp
        (principalRightConeR T).isBounded))

/-- Equivalence between $\mathcal{S}$ and $B\mathscr{R}(\mathcal{S})$ transporting the normed
algebra structure of $\mathcal{S}$ onto $B\mathscr{R}(\mathcal{S})$. -/
noncomputable def boundedConeREquiv : FiniteRankOp 𝕜 H ≃ BoundedConeR 𝕜 H where
  toFun := principalRightConeR
  invFun := boundedConeRToOp
  left_inv := boundedConeRToOp_principalRightConeR
  right_inv := principalRightConeR_boundedConeRToOp

noncomputable instance instZeroBoundedConeR : Zero (BoundedConeR 𝕜 H) where
  zero := principalRightConeR 0
noncomputable instance instAddBoundedConeR : Add (BoundedConeR 𝕜 H) where
  add γ₁ γ₂ := principalRightConeR (boundedConeRToOp γ₁ + boundedConeRToOp γ₂)
noncomputable instance instNegBoundedConeR : Neg (BoundedConeR 𝕜 H) where
  neg γ := principalRightConeR (-boundedConeRToOp γ)
noncomputable instance instSubBoundedConeR : Sub (BoundedConeR 𝕜 H) where
  sub γ₁ γ₂ := principalRightConeR (boundedConeRToOp γ₁ - boundedConeRToOp γ₂)
noncomputable instance instSMulBoundedConeR : SMul 𝕜 (BoundedConeR 𝕜 H) where
  smul c γ := principalRightConeR ((starRingEnd 𝕜 c) • boundedConeRToOp γ)
noncomputable instance instMulBoundedConeR : Mul (BoundedConeR 𝕜 H) where
  mul γ₁ γ₂ :=
    ⟨γ₁.toCone * γ₂.toCone, by
      rw [← (principalRightConeR_boundedConeRToOp γ₁),
        ← (principalRightConeR_boundedConeRToOp γ₂)]
      change IsBoundedNormalConeR (principalRightCone (star (boundedConeRToOp γ₁)) *
        principalRightCone (star (boundedConeRToOp γ₂)))
      rw [← principalRightCone_mul, ← star_mul]
      exact (principalRightConeR (boundedConeRToOp γ₁ * boundedConeRToOp γ₂)).isBounded⟩

private theorem boundedConeRToOp_zero : boundedConeRToOp (0 : BoundedConeR 𝕜 H) = 0 :=
  boundedConeRToOp_principalRightConeR 0
private theorem boundedConeRToOp_add (x y : BoundedConeR 𝕜 H) :
    boundedConeRToOp (x + y) = boundedConeRToOp x + boundedConeRToOp y :=
  boundedConeRToOp_principalRightConeR _
private theorem boundedConeRToOp_neg (x : BoundedConeR 𝕜 H) :
    boundedConeRToOp (-x) = -boundedConeRToOp x := boundedConeRToOp_principalRightConeR _
private theorem boundedConeRToOp_sub (x y : BoundedConeR 𝕜 H) :
    boundedConeRToOp (x - y) = boundedConeRToOp x - boundedConeRToOp y :=
  boundedConeRToOp_principalRightConeR _
private theorem boundedConeRToOp_smul (c : 𝕜) (x : BoundedConeR 𝕜 H) :
    boundedConeRToOp (c • x) = (starRingEnd 𝕜 c) • boundedConeRToOp x :=
  boundedConeRToOp_principalRightConeR _
private theorem boundedConeRToOp_mul (x y : BoundedConeR 𝕜 H) :
    boundedConeRToOp (x * y) = boundedConeRToOp x * boundedConeRToOp y := by
  have h1 : x * y = principalRightConeR (boundedConeRToOp x * boundedConeRToOp y) := by
    apply BoundedConeR.ext
    have hx : x.toCone = principalRightCone (star (boundedConeRToOp x)) :=
      (congrArg BoundedConeR.toCone (principalRightConeR_boundedConeRToOp x)).symm
    have hy : y.toCone = principalRightCone (star (boundedConeRToOp y)) :=
      (congrArg BoundedConeR.toCone (principalRightConeR_boundedConeRToOp y)).symm
    change x.toCone * y.toCone =
      principalRightCone (star (boundedConeRToOp x * boundedConeRToOp y))
    rw [hx, hy, star_mul, principalRightCone_mul]
  rw [h1, boundedConeRToOp_principalRightConeR]

/-- The supremum operator norm function
$\gamma \mapsto \sup_{M \in \mathbf{v}\mathscr{F}(H)} \|\gamma(P_M \mathcal{S})\|$ on
$B\mathscr{R}(\mathcal{S})$. -/
noncomputable def boundedConeRNormFn (γ : BoundedConeR 𝕜 H) : ℝ :=
  let _ : FiniteDimensional 𝕜 γ.toCone.vertex.gen.kerᗮ :=
    finiteDimensional_ker_orthogonal γ.toCone.vertex.gen
  sSup (Set.range fun M : FinDimSubspace 𝕜 H ↦
    ‖(γ.toCone.app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen γ.toCone.vertex).symm :
      rightIdealObj M.carrier ⟶ rightIdealObj γ.toCone.vertex.gen.kerᗮ)‖)

theorem boundedConeRNormFn_principalRightConeR (T : FiniteRankOp 𝕜 H) :
    boundedConeRNormFn (principalRightConeR T) = ‖T‖ := by
  have : FiniteDimensional 𝕜 (principalRightCone (star T)).vertex.gen.kerᗮ :=
    finiteDimensional_ker_orthogonal (principalRightCone (star T)).vertex.gen
  change sSup (Set.range fun M : FinDimSubspace 𝕜 H ↦
    ‖((principalRightCone (star T)).app (rightIdealObj M.carrier) ≫
      eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm :
      rightIdealObj M.carrier ⟶
        rightIdealObj (principalRightCone (star T)).vertex.gen.kerᗮ)‖) = ‖T‖
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨⟨⊥, inferInstance⟩, rfl⟩⟩ ?_
    rintro _ ⟨M, rfl⟩
    exact opNorm_principalRightCone_star_app_le T M
  · refine ContinuousLinearMap.opNorm_le_bound _ (by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨M, rfl⟩
      exact norm_nonneg _) fun x ↦ ?_
    let M : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {x}, inferInstance⟩
    have hM_le : ‖projOp M.carrier * T‖ ≤
        sSup (Set.range fun N : FinDimSubspace 𝕜 H ↦
          ‖((principalRightCone (star T)).app (rightIdealObj N.carrier) ≫
            eqToHom (rightIdealObj_ker_orth_gen (principalRightCone (star T)).vertex).symm :
            rightIdealObj N.carrier ⟶
              rightIdealObj (principalRightCone (star T)).vertex.gen.kerᗮ)‖) := by
      rw [← opNorm_principalRightCone_star_app_eq T M]
      exact le_csSup ⟨‖T‖, by rintro _ ⟨N, rfl⟩; exact opNorm_principalRightCone_star_app_le T N⟩
        ⟨M, rfl⟩
    have hx_proj : (projOp M.carrier).toOp x = x :=
      M.carrier.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
    have hTx : T.toOp x = (projOp M.carrier * T).toOp x := by
      change T.toOp x = T.toOp ((projOp M.carrier).toOp x)
      rw [hx_proj]
    calc ‖T.toOp x‖
        = ‖(projOp M.carrier * T).toOp x‖ := by rw [hTx]
      _ ≤ ‖projOp M.carrier * T‖ * ‖x‖ := (projOp M.carrier * T).toOp.le_opNorm x
      _ ≤ _ * ‖x‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg x)

noncomputable instance instAddCommGroupBoundedConeR : AddCommGroup (BoundedConeR 𝕜 H) where
  add_assoc x y z := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((x + y) + z) = boundedConeRToOp (x + (y + z))
    rw [boundedConeRToOp_add, boundedConeRToOp_add, boundedConeRToOp_add, boundedConeRToOp_add,
      add_assoc]
  zero_add x := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (0 + x) = boundedConeRToOp x
    rw [boundedConeRToOp_add, boundedConeRToOp_zero, zero_add]
  add_zero x := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (x + 0) = boundedConeRToOp x
    rw [boundedConeRToOp_add, boundedConeRToOp_zero, add_zero]
  nsmul := nsmulRec
  neg_add_cancel x := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (-x + x) = boundedConeRToOp 0
    rw [boundedConeRToOp_add, boundedConeRToOp_neg, boundedConeRToOp_zero, neg_add_cancel]
  sub_eq_add_neg x y := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (x - y) = boundedConeRToOp (x + -y)
    rw [boundedConeRToOp_sub, boundedConeRToOp_add, boundedConeRToOp_neg, sub_eq_add_neg]
  zsmul := zsmulRec
  add_comm x y := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (x + y) = boundedConeRToOp (y + x)
    rw [boundedConeRToOp_add, boundedConeRToOp_add, add_comm]

/-- The supremum operator norm
$\|\gamma\| = \sup_{M \in \mathbf{v}\mathscr{F}(H)} \|\gamma(P_M \mathcal{S})\|$ on
$B\mathscr{R}(\mathcal{S})$, making $B\mathscr{R}(\mathcal{S})$ a normed abelian group. -/
noncomputable instance instNormedAddCommGroupBoundedConeR :
    NormedAddCommGroup (BoundedConeR 𝕜 H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := boundedConeRNormFn
      map_zero' := by
        change boundedConeRNormFn (principalRightConeR 0) = 0
        rw [boundedConeRNormFn_principalRightConeR, norm_zero]
      add_le' := fun x y ↦ by
        change boundedConeRNormFn (x + y) ≤ boundedConeRNormFn x + boundedConeRNormFn y
        have hxy : boundedConeRNormFn (x + y) = ‖boundedConeRToOp x + boundedConeRToOp y‖ := by
          rw [← principalRightConeR_boundedConeRToOp (x + y), boundedConeRToOp_add,
            boundedConeRNormFn_principalRightConeR]
        have hx : boundedConeRNormFn x = ‖boundedConeRToOp x‖ := by
          rw [← boundedConeRNormFn_principalRightConeR (boundedConeRToOp x),
            principalRightConeR_boundedConeRToOp]
        have hy : boundedConeRNormFn y = ‖boundedConeRToOp y‖ := by
          rw [← boundedConeRNormFn_principalRightConeR (boundedConeRToOp y),
            principalRightConeR_boundedConeRToOp]
        rw [hxy, hx, hy]
        exact norm_add_le _ _
      neg' := fun x ↦ by
        change boundedConeRNormFn (-x) = boundedConeRNormFn x
        have hnx : boundedConeRNormFn (-x) = ‖-boundedConeRToOp x‖ := by
          rw [← principalRightConeR_boundedConeRToOp (-x), boundedConeRToOp_neg,
            boundedConeRNormFn_principalRightConeR]
        have hx : boundedConeRNormFn x = ‖boundedConeRToOp x‖ := by
          rw [← boundedConeRNormFn_principalRightConeR (boundedConeRToOp x),
            principalRightConeR_boundedConeRToOp]
        rw [hnx, hx]
        exact norm_neg _
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        change x = 0
        have hx : boundedConeRNormFn x = ‖boundedConeRToOp x‖ := by
          rw [← boundedConeRNormFn_principalRightConeR (boundedConeRToOp x),
            principalRightConeR_boundedConeRToOp]
        rw [hx, norm_eq_zero] at h
        have h1 : principalRightConeR (boundedConeRToOp x) = principalRightConeR 0 :=
          congrArg principalRightConeR h
        rw [principalRightConeR_boundedConeRToOp] at h1
        exact h1 }

theorem norm_principalRightConeR_eq (T : FiniteRankOp 𝕜 H) :
    ‖principalRightConeR T‖ = ‖T‖ := by
  change boundedConeRNormFn (principalRightConeR T) = ‖T‖
  exact boundedConeRNormFn_principalRightConeR T
private theorem norm_boundedConeR_eq_op (x : BoundedConeR 𝕜 H) :
    ‖x‖ = ‖boundedConeRToOp x‖ := by
  rw [← norm_principalRightConeR_eq (boundedConeRToOp x), principalRightConeR_boundedConeRToOp]
noncomputable instance instNonUnitalNormedRingBoundedConeR :
    NonUnitalNormedRing (BoundedConeR 𝕜 H) where
  dist_eq _ _ := rfl
  left_distrib x y z := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (x * (y + z)) = boundedConeRToOp (x * y + x * z)
    rw [boundedConeRToOp_mul, boundedConeRToOp_add, boundedConeRToOp_add,
      boundedConeRToOp_mul, boundedConeRToOp_mul, mul_add]
  right_distrib x y z := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((x + y) * z) = boundedConeRToOp (x * z + y * z)
    rw [boundedConeRToOp_mul, boundedConeRToOp_add, boundedConeRToOp_add,
      boundedConeRToOp_mul, boundedConeRToOp_mul, add_mul]
  zero_mul x := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (0 * x) = boundedConeRToOp 0
    rw [boundedConeRToOp_mul, boundedConeRToOp_zero, zero_mul]
  mul_zero x := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (x * 0) = boundedConeRToOp 0
    rw [boundedConeRToOp_mul, boundedConeRToOp_zero, mul_zero]
  mul_assoc x y z := by
    apply BoundedConeR.ext
    change (x.toCone * y.toCone) * z.toCone = x.toCone * (y.toCone * z.toCone)
    rw [mul_assoc]
  norm_mul_le x y := by
    rw [norm_boundedConeR_eq_op (x * y), boundedConeRToOp_mul,
      norm_boundedConeR_eq_op x, norm_boundedConeR_eq_op y]
    exact norm_mul_le _ _

noncomputable instance instNormedSpaceBoundedConeR : NormedSpace 𝕜 (BoundedConeR 𝕜 H) where
  one_smul x := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((1 : 𝕜) • x) = boundedConeRToOp x
    rw [boundedConeRToOp_smul, map_one, one_smul]
  mul_smul c d x := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((c * d) • x) = boundedConeRToOp (c • (d • x))
    rw [boundedConeRToOp_smul, boundedConeRToOp_smul, boundedConeRToOp_smul, map_mul, mul_smul]
  smul_zero c := by
    apply boundedConeREquiv.symm.injective; change boundedConeRToOp (c • 0) = boundedConeRToOp 0
    rw [boundedConeRToOp_smul, boundedConeRToOp_zero, smul_zero]
  smul_add c x y := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (c • (x + y)) = boundedConeRToOp (c • x + c • y)
    rw [boundedConeRToOp_smul, boundedConeRToOp_add, boundedConeRToOp_add,
      boundedConeRToOp_smul, boundedConeRToOp_smul, smul_add]
  add_smul c d x := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((c + d) • x) = boundedConeRToOp (c • x + d • x)
    rw [boundedConeRToOp_smul, boundedConeRToOp_add, boundedConeRToOp_smul,
      boundedConeRToOp_smul, map_add, add_smul]
  zero_smul x := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp ((0 : 𝕜) • x) = boundedConeRToOp 0
    rw [boundedConeRToOp_smul, boundedConeRToOp_zero, map_zero, zero_smul]
  norm_smul_le c x := by
    rw [norm_boundedConeR_eq_op (c • x), boundedConeRToOp_smul, norm_boundedConeR_eq_op x,
      norm_smul, RCLike.norm_conj]

/-- **Theorem 5.3 (conjugate-linear isometric isomorphism)**: The map $T \mapsto \lambda^{T^*}$
is a conjugate-linear isometric isomorphism from $\mathcal{S}$ onto $B\mathscr{R}(\mathcal{S})$,
satisfying $\lambda^{(k T)^*} = \overline{k}\lambda^{T^*}$ and $\|\lambda^{T^*}\| = \|T\|$. -/
noncomputable def boundedConeRConjLinearIsometryEquiv :
    FiniteRankOp 𝕜 H ≃ₗᵢ⋆[𝕜] BoundedConeR 𝕜 H where
  toFun := principalRightConeR; invFun := boundedConeRToOp
  left_inv := boundedConeRToOp_principalRightConeR
  right_inv := principalRightConeR_boundedConeRToOp
  map_add' T₁ T₂ := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (principalRightConeR (T₁ + T₂)) =
      boundedConeRToOp (principalRightConeR T₁ + principalRightConeR T₂)
    rw [boundedConeRToOp_add, boundedConeRToOp_principalRightConeR,
      boundedConeRToOp_principalRightConeR, boundedConeRToOp_principalRightConeR]
  map_smul' c T := by
    apply boundedConeREquiv.symm.injective
    change boundedConeRToOp (principalRightConeR (c • T)) =
      boundedConeRToOp ((starRingEnd 𝕜 c) • principalRightConeR T)
    rw [boundedConeRToOp_smul, boundedConeRToOp_principalRightConeR,
      boundedConeRToOp_principalRightConeR, starRingEnd_self_apply]
  norm_map' T := norm_principalRightConeR_eq T
/-- **Theorem 5.3 (multiplicative isomorphism)**: The map $T \mapsto \lambda^{T^*}$ preserves
cone multiplication $\lambda^{(T_1 T_2)^*} = \lambda^{T_1^*} \cdot \lambda^{T_2^*}$ and yields a
multiplicative isomorphism $\mathcal{S} \simeq* B\mathscr{R}(\mathcal{S})$. -/
noncomputable def boundedConeRMulEquiv : FiniteRankOp 𝕜 H ≃* BoundedConeR 𝕜 H where
  toFun := principalRightConeR; invFun := boundedConeRToOp
  left_inv := boundedConeRToOp_principalRightConeR
  right_inv := principalRightConeR_boundedConeRToOp
  map_mul' T₁ T₂ := by
    apply BoundedConeR.ext
    change principalRightCone (star (T₁ * T₂)) =
      principalRightCone (star T₁) * principalRightCone (star T₂)
    rw [star_mul, principalRightCone_mul]
end Theorem53
section InfiniteDimensionalWitness
/-- **Joint infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$**:
$\ell^2(\mathbb{N}, \mathbb{C})$ is infinite-dimensional, the bounded normal cone algebras
$B\mathscr{L}(\mathcal{S})$ and $B\mathscr{R}(\mathcal{S})$ are nontrivial, and the normal cone
$\gamma^T$ of Example 5.1 is unbounded ($\gamma^T \notin B\mathscr{F}(\ell^2)$). -/
theorem infiniteDimensional_l2_bounded_and_unbounded_cones :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      Nontrivial (BoundedConeL ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      Nontrivial (BoundedConeR ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ∃ γ : Cone (FinDimSubspace ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
        ¬ IsBoundedNormalConeF γ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let M : Submodule ℂ H := Submodule.span ℂ {l2BasisVec (𝕜 := ℂ) 0}
  have hM_ne : M ≠ ⊥ := by
    intro hbot
    have hmem : l2BasisVec (𝕜 := ℂ) 0 ∈ (⊥ : Submodule ℂ H) :=
      hbot ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : H ↦ v 0) hmem
    rw [l2BasisVec_apply, lp.coeFn_zero] at h0
    simp at h0
  let P : FiniteRankOp ℂ H := projOp M
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hn : ‖P‖ = 1 := norm_projOp_of_ne_bot hM_ne
    rw [h0, norm_zero] at hn; norm_num at hn
  refine ⟨lp.not_finiteDimensional_l2_nat_complex, ?_, ?_, ?_⟩
  · refine ⟨⟨principalConeL 0, principalConeL P, fun hEq ↦ hP_ne ?_⟩⟩
    exact (principalCone_injective (congrArg BoundedConeL.toCone hEq)).symm
  · refine ⟨⟨principalRightConeR 0, principalRightConeR P, fun hEq ↦ hP_ne ?_⟩⟩
    exact (principalRightCone_star_injective (congrArg BoundedConeR.toCone hEq)).symm
  · obtain ⟨γ, ρ, lam, hγ_eq, _, _, _⟩ := example51NormalCones (𝕜 := ℂ)
    refine ⟨γ, fun ⟨α, hα⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt α
    let Mn : FinDimSubspace ℂ H := ⟨Submodule.span ℂ {l2BasisVec (𝕜 := ℂ) n}, inferInstance⟩
    let en : Mn.carrier := ⟨l2BasisVec (𝕜 := ℂ) n, Submodule.mem_span_singleton_self _⟩
    have hnorm_e0 : ‖l2BasisVec (𝕜 := ℂ) 0‖ = 1 := norm_l2BasisVec ℂ 0
    have hnorm_en : ‖en‖ = 1 := norm_l2BasisVec ℂ n
    have h1 : (n : ℝ) + 1 ≤ ‖γ.app Mn‖ := by
      have hle1 := FinDimSubspace.le_opNorm_apply (γ.app Mn) en
      rw [hnorm_en, mul_one] at hle1
      change ‖(FinDimSubspace.lin (γ.app Mn) en : H)‖ ≤ ‖γ.app Mn‖ at hle1
      rw [hγ_eq, coneOfUnboundedFiniteRankOp_app_coe,
        example51UnboundedOp_apply_basis, norm_smul, hnorm_e0, mul_one] at hle1
      have hnat : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := Nat.cast_add_one n
      rw [← hnat, RCLike.norm_natCast, Nat.cast_add_one] at hle1
      rwa [← hγ_eq] at hle1
    linarith [hα Mn]

end InfiniteDimensionalWitness

end Papers.arxiv_2310_19613

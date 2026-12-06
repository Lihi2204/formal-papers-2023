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

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import Papers.arxiv_2310_19613.IdealCategories

/-!
# Finite-Dimensional Subspace Categories $\mathscr{F}(H)$, $\mathscr{F}(H')$, and Isomorphisms

This module formalizes Section 4 of Romeo and Anju (`arXiv:2310.19613`):

1. **Normal category $\mathscr{F}(H)$ of finite-dimensional subspaces** (`FinDimSubspace`,
   `FinDimSubspace.instSmallCategory`, `FinDimSubspace.instSubobjectCategory`,
   `FinDimSubspace.instNormalCategory`, `FinDimSubspace.instNormedAddCommGroupHom`,
   `FinDimSubspace.instNormedSpaceHom`): objects are finite-dimensional subspaces $M \le H$,
   morphisms are linear maps $M \toₗ[𝕜] N$ equipped with the operator norm, inclusions are
   subspace inclusions, and normal cones are given by restrictions of orthogonal projections
   $\gamma_M(N) = P_M|_N$.
2. **Isomorphism $\mathscr{L}(\mathcal{S}) \cong \mathscr{F}(H)$**
   (`leftIdealNormalCatIsoFinDimSubspace`, `leftIdealFinDimSubspaceHomEquiv`): Theorem 4.1
   showing that $\mathcal{S} P_M \mapsto M$, $\rho(P_M, T, P_N) \mapsto T|_M$ is a normal category
   isomorphism and a `𝕜`-linear isometric equivalence on every hom-set.
3. **Hilbert-space duality isomorphism $\mathscr{F}(H) \cong \mathscr{F}(H')$**
   (`finDimSubspaceNormalCatIsoDual`, `finDimSubspaceDualHomEquiv`): Theorem 4.2 using Riesz
   representation (`ContinuousLinearMap.HilbertDual.toDualEquiv 𝕜 H`) to construct a normal
   category isomorphism $\mathscr{F}(H) \cong \mathscr{F}(H')$ that is a conjugate-linear isometry
   on every hom-set.
4. **Isomorphism $\mathscr{R}(\mathcal{S}) \cong \mathscr{F}(H')$**
   (`rightIdealNormalCatIsoDualFinDimSubspace`, `rightIdealDualFinDimSubspaceHomEquiv`):
   Theorem 4.3 mapping $P_M \mathcal{S} \mapsto M'$ and $\lambda(P_M, T, P_N) \mapsto T'|_{M'}$
   as a normal category isomorphism and `𝕜`-linear isometric equivalence on every hom-set.
5. **Adjoint isomorphism $\mathscr{L}(\mathcal{S}) \cong \mathscr{R}(\mathcal{S})$**
   (`leftIdealNormalCatIsoRightIdeal`, `leftIdealRightIdealHomEquiv`): Theorem 4.4 mapping
   $\mathcal{S} P_M \mapsto P_M \mathcal{S}$ and
   $\rho(P_M, T, P_N) \mapsto \lambda(P_M, T^*, P_N)$ as a normal category isomorphism and
   conjugate-linear isometric equivalence on every hom-set.

## Main declarations

- `Papers.arxiv_2310_19613.FinDimSubspace`
- `Papers.arxiv_2310_19613.FinDimSubspace.instNormalCategory`
- `Papers.arxiv_2310_19613.leftIdealNormalCatIsoFinDimSubspace`
- `Papers.arxiv_2310_19613.leftIdealFinDimSubspaceHomEquiv`
- `Papers.arxiv_2310_19613.finDimSubspaceNormalCatIsoDual`
- `Papers.arxiv_2310_19613.finDimSubspaceDualHomEquiv`
- `Papers.arxiv_2310_19613.rightIdealNormalCatIsoDualFinDimSubspace`
- `Papers.arxiv_2310_19613.rightIdealDualFinDimSubspaceHomEquiv`
- `Papers.arxiv_2310_19613.leftIdealNormalCatIsoRightIdeal`
- `Papers.arxiv_2310_19613.leftIdealRightIdealHomEquiv`

## Source correspondence

- `main.tex` (Section 4, lines 253–347):
  - Normal category $\mathscr{F}(H)$ (lines 255–258): `FinDimSubspace`,
    `FinDimSubspace.instSmallCategory`, `FinDimSubspace.instSubobjectCategory`,
    `FinDimSubspace.instNormalCategory`, `FinDimSubspace.instNormedAddCommGroupHom`,
    `FinDimSubspace.instNormedSpaceHom`
  - Theorem 4.1 (lines 261–303): `leftIdealNormalCatIsoFinDimSubspace`,
    `leftIdealFinDimSubspaceHomEquiv`
  - Theorem 4.2 (lines 305–323): `finDimSubspaceNormalCatIsoDual`,
    `finDimSubspaceDualHomEquiv`
  - Theorem 4.3 (lines 326–337): `rightIdealNormalCatIsoDualFinDimSubspace`,
    `rightIdealDualFinDimSubspaceHomEquiv`
  - Theorem 4.4 (lines 339–346): `leftIdealNormalCatIsoRightIdeal`,
    `leftIdealRightIdealHomEquiv`
-/

public section

namespace Papers.arxiv_2310_19613

open CategoryTheory Semigroup ContinuousLinearMap

section FinDimSubspaceCategory

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An object of the category $\mathscr{F}(H)$: a finite-dimensional subspace $M \le H$. -/
@[ext]
structure FinDimSubspace where
  /-- The underlying finite-dimensional submodule of $H$. -/
  carrier : Submodule 𝕜 H
  /-- Proof that `carrier` is finite-dimensional over `𝕜`. -/
  finiteDimensional : FiniteDimensional 𝕜 carrier

attribute [instance] FinDimSubspace.finiteDimensional
attribute [nolint defsWithUnderscore] FinDimSubspace.carrier

namespace FinDimSubspace

variable {𝕜 H}

/-- Constructor bundling a submodule with its `FiniteDimensional` typeclass instance. -/
@[expose, nolint defsWithUnderscore]
def ofSubmodule (M : Submodule 𝕜 H) [hM : FiniteDimensional 𝕜 M] :
    FinDimSubspace 𝕜 H :=
  ⟨M, hM⟩

@[simp, grind =]
theorem carrier_ofSubmodule (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (ofSubmodule M).carrier = M := rfl

@[nolint defsWithUnderscore]
instance instSmallCategory : SmallCategory (FinDimSubspace 𝕜 H) where
  Hom M N := M.carrier →ₗ[𝕜] N.carrier
  id _ := LinearMap.id
  comp f g := g.comp f

/-- View a morphism `f : M ⟶ N` in $\mathscr{F}(H)$ as its underlying linear map. -/
@[nolint defsWithUnderscore]
abbrev lin {M N : FinDimSubspace 𝕜 H} (f : M ⟶ N) : M.carrier →ₗ[𝕜] N.carrier := f

@[nolint defsWithUnderscore]
instance instAddCommGroupHom (M N : FinDimSubspace 𝕜 H) :
    AddCommGroup (M ⟶ N) :=
  inferInstanceAs (AddCommGroup (M.carrier →ₗ[𝕜] N.carrier))

@[nolint defsWithUnderscore]
instance instModuleHom (M N : FinDimSubspace 𝕜 H) :
    Module 𝕜 (M ⟶ N) :=
  inferInstanceAs (Module 𝕜 (M.carrier →ₗ[𝕜] N.carrier))

@[simp, grind =]
theorem id_apply (M : FinDimSubspace 𝕜 H) (x : M.carrier) :
    FinDimSubspace.lin (𝟙 M : M ⟶ M) x = x := rfl

@[simp, grind =]
theorem comp_apply {M N U : FinDimSubspace 𝕜 H} (f : M ⟶ N) (g : N ⟶ U) (x : M.carrier) :
    FinDimSubspace.lin (f ≫ g) x = FinDimSubspace.lin g (FinDimSubspace.lin f x) := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroupHom (M N : FinDimSubspace 𝕜 H) :
    NormedAddCommGroup (M ⟶ N) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖(FinDimSubspace.lin f).toContinuousLinearMap‖
      map_zero' := by
        change ‖(0 : M.carrier →ₗ[𝕜] N.carrier).toContinuousLinearMap‖ = 0
        simp
      add_le' := fun f g ↦ by
        change ‖(FinDimSubspace.lin f + FinDimSubspace.lin g).toContinuousLinearMap‖ ≤ _
        rw [map_add]
        exact norm_add_le _ _
      neg' := fun f ↦ by
        change ‖(-FinDimSubspace.lin f).toContinuousLinearMap‖ = _
        rw [map_neg]
        exact norm_neg _
      eq_zero_of_map_eq_zero' := fun f h ↦ by
        have hclm : (FinDimSubspace.lin f).toContinuousLinearMap = 0 := norm_eq_zero.mp h
        exact LinearMap.ext fun m ↦ congrArg (fun L : M.carrier →L[𝕜] N.carrier ↦ L m) hclm }

theorem norm_def {M N : FinDimSubspace 𝕜 H} (f : M ⟶ N) :
    ‖f‖ = ‖(FinDimSubspace.lin f).toContinuousLinearMap‖ := rfl

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpaceHom (M N : FinDimSubspace 𝕜 H) :
    NormedSpace 𝕜 (M ⟶ N) where
  norm_smul_le c f := by
    rw [norm_def, norm_def]
    change ‖(c • FinDimSubspace.lin f).toContinuousLinearMap‖ ≤ _
    rw [map_smul]
    exact norm_smul_le c _

theorem le_opNorm_apply {M N : FinDimSubspace 𝕜 H} (f : M ⟶ N) (x : M.carrier) :
    ‖FinDimSubspace.lin f x‖ ≤ ‖f‖ * ‖x‖ := by
  rw [norm_def]
  exact (FinDimSubspace.lin f).toContinuousLinearMap.le_opNorm x

theorem opNorm_le_of_bound {M N : FinDimSubspace 𝕜 H} (f : M ⟶ N) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : M.carrier, ‖FinDimSubspace.lin f x‖ ≤ C * ‖x‖) : ‖f‖ ≤ C := by
  rw [norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC hbound

@[nolint defsWithUnderscore]
instance instSubobjectCategory : SubobjectCategory (FinDimSubspace 𝕜 H) where
  subLE M N := M.carrier ≤ N.carrier
  subLE_refl _ := le_rfl
  subLE_trans h₁ h₂ := le_trans h₁ h₂
  subLE_antisymm h₁ h₂ := FinDimSubspace.ext (le_antisymm h₁ h₂)
  incl h := Submodule.inclusion h
  incl_refl _ := LinearMap.ext fun _ ↦ rfl
  incl_comp _ _ := LinearMap.ext fun _ ↦ rfl
  mono_incl {M N} h := ⟨fun {Z} f g hEq ↦ LinearMap.ext fun z ↦ by
    have hfz : FinDimSubspace.lin (f ≫ Submodule.inclusion h) z =
        FinDimSubspace.lin (g ≫ Submodule.inclusion h) z :=
      congrArg (fun k ↦ FinDimSubspace.lin k z) hEq
    exact Subtype.ext (congrArg (fun n : N.carrier ↦ n.1) hfz)⟩
  incl_of_comp {M N U} hMN hUN k hk := by
    refine ⟨fun m hm ↦ ?_, LinearMap.ext fun m ↦ by
      have hkm : FinDimSubspace.lin (k ≫ Submodule.inclusion hUN) m =
          FinDimSubspace.lin (Submodule.inclusion hMN) m :=
        congrArg (fun k' ↦ FinDimSubspace.lin k' m) hk
      exact Subtype.ext (congrArg (fun n : N.carrier ↦ n.1) hkm)⟩
    have hm_eq : (FinDimSubspace.lin k ⟨m, hm⟩ : H) = m :=
      congrArg (fun n : N.carrier ↦ n.1)
        (congrArg (fun k' ↦ FinDimSubspace.lin k' ⟨m, hm⟩) hk)
    have hmem : (FinDimSubspace.lin k ⟨m, hm⟩ : H) ∈ U.carrier :=
      (FinDimSubspace.lin k ⟨m, hm⟩).2
    rwa [hm_eq] at hmem

@[simp, grind =]
theorem subLE_iff {M N : FinDimSubspace 𝕜 H} :
    subLE M N ↔ M.carrier ≤ N.carrier := Iff.rfl

@[simp, grind =]
theorem incl_apply_coe {M N : FinDimSubspace 𝕜 H} (h : subLE M N) (m : M.carrier) :
    (FinDimSubspace.lin (incl h : M ⟶ N) m : H) = m.1 := rfl

section NormalStructure

variable [CompleteSpace H]

/-- Canonical retraction $P_M|_N : N \to M$ of the inclusion $J_M^N : M \to N$ in $\mathscr{F}(H)$.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def projRetraction {M N : FinDimSubspace 𝕜 H} (_ : subLE M N) : N ⟶ M :=
  restrictToSubspace N.carrier M.carrier (T := projOp M.carrier) (by rw [projOp_range])

omit [CompleteSpace H] in
@[simp, grind =]
theorem projRetraction_apply_coe {M N : FinDimSubspace 𝕜 H} (h : subLE M N) (n : N.carrier) :
    (FinDimSubspace.lin (projRetraction h) n : H) = (projOp M.carrier).toOp n.1 := rfl

omit [CompleteSpace H] in
theorem incl_comp_projRetraction {M N : FinDimSubspace 𝕜 H} (h : subLE M N) :
    incl h ≫ projRetraction h = 𝟙 M := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  exact M.carrier.starProjection_eq_self_iff.mpr m.2

/-- The principal projection normal cone $\gamma_M$ in $\mathscr{F}(H)$ with vertex $M$,
defined by $\gamma_M(N) = P_M|_N : N \to M$. -/
@[nolint defsWithUnderscore]
noncomputable def projCone (M : FinDimSubspace 𝕜 H) : Cone (FinDimSubspace 𝕜 H) where
  vertex := M
  app N := restrictToSubspace N.carrier M.carrier (T := projOp M.carrier) (by rw [projOp_range])
  naturality' {N₁ N₂} h := by
    apply LinearMap.ext
    intro x
    rfl
  exists_isIso' := by
    refine ⟨M, ?_⟩
    have hid : restrictToSubspace M.carrier M.carrier (T := projOp M.carrier)
        (by rw [projOp_range]) = 𝟙 M := by
      apply LinearMap.ext
      intro m
      apply Subtype.ext
      exact M.carrier.starProjection_eq_self_iff.mpr m.2
    rw [hid]
    infer_instance

omit [CompleteSpace H] in
/-- Every linear map $T : M \to N$ between finite-dimensional subspaces of $H$ has a normal
factorization $T = q \gg u \gg j$ in $\mathscr{F}(H)$ through $U = Z(T)^\perp \le M$ and
$V = R(T) \le N$. -/
theorem hasNormalFactorization_hom {M N : FinDimSubspace 𝕜 H} (T : M ⟶ N) :
    HasNormalFactorization T := by
  let K : Submodule 𝕜 M.carrier := LinearMap.ker (FinDimSubspace.lin T)
  have : K.HasOrthogonalProjection := inferInstance
  let U_sub : Submodule 𝕜 M.carrier := Kᗮ
  let U : FinDimSubspace 𝕜 H := ⟨Submodule.map M.carrier.subtype U_sub, inferInstance⟩
  let V : FinDimSubspace 𝕜 H :=
    ⟨Submodule.map N.carrier.subtype (LinearMap.range (FinDimSubspace.lin T)), inferInstance⟩
  have hUM : subLE U M := by
    rintro _ ⟨m, _, rfl⟩
    exact m.2
  have hVN : subLE V N := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let q : M ⟶ U :=
    { toFun := fun m ↦ ⟨(U_sub.starProjection m : H), ⟨U_sub.starProjection m,
        U_sub.starProjection_apply_mem m, rfl⟩⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (by simp)
      map_smul' := fun c m ↦ Subtype.ext (by simp) }
  have hq_ret : IsRetraction q := by
    refine ⟨hUM, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
    rcases u with ⟨_, m, hmU, rfl⟩
    have hm_sub : (⟨m.1, hUM ⟨m, hmU, rfl⟩⟩ : M.carrier) = m := Subtype.ext rfl
    change (U_sub.starProjection ⟨m.1, hUM ⟨m, hmU, rfl⟩⟩ : H) = m.1
    rw [hm_sub, U_sub.starProjection_eq_self_iff.mpr hmU]
  let u : U ⟶ V :=
    { toFun := fun x ↦
        ⟨(FinDimSubspace.lin T ⟨x.1, hUM x.2⟩ : H),
          ⟨FinDimSubspace.lin T ⟨x.1, hUM x.2⟩, ⟨⟨x.1, hUM x.2⟩, rfl⟩, rfl⟩⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        have hadd : (⟨(x₁ + x₂).1, hUM (x₁ + x₂).2⟩ : M.carrier) =
            ⟨x₁.1, hUM x₁.2⟩ + ⟨x₂.1, hUM x₂.2⟩ := rfl
        change (FinDimSubspace.lin T ⟨(x₁ + x₂).1, hUM (x₁ + x₂).2⟩ : H) =
          (FinDimSubspace.lin T ⟨x₁.1, hUM x₁.2⟩ : H) +
            (FinDimSubspace.lin T ⟨x₂.1, hUM x₂.2⟩ : H)
        rw [hadd, map_add]; rfl)
      map_smul' := fun c x ↦ Subtype.ext (by
        have hsmul : (⟨(c • x).1, hUM (c • x).2⟩ : M.carrier) =
            c • ⟨x.1, hUM x.2⟩ := rfl
        change (FinDimSubspace.lin T ⟨(c • x).1, hUM (c • x).2⟩ : H) =
          c • (FinDimSubspace.lin T ⟨x.1, hUM x.2⟩ : H)
        rw [hsmul, map_smul]; rfl) }
  have hu_bij : Function.Bijective (FinDimSubspace.lin u) := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨_, m, hmU, rfl⟩ hmem
      rw [LinearMap.mem_ker, Subtype.ext_iff] at hmem
      have hm_sub : (⟨m.1, hUM ⟨m, hmU, rfl⟩⟩ : M.carrier) = m := Subtype.ext rfl
      have hTm0 : FinDimSubspace.lin T m = 0 := Subtype.ext (by simpa [u, hm_sub] using hmem)
      have hmK : m ∈ K := hTm0
      have hm0 : m = 0 := Submodule.disjoint_def.mp K.orthogonal_disjoint m hmK hmU
      apply Subtype.ext
      change m.1 = 0
      exact congrArg Subtype.val hm0
    · rintro ⟨_, _, ⟨m, rfl⟩, rfl⟩
      let mU : U_sub := U_sub.orthogonalProjectionOnto m
      have hm_diff : m - (mU : M.carrier) ∈ K := by
        have h1 : m - U_sub.starProjection m ∈ U_subᗮ := by
          rw [← Submodule.starProjection_orthogonal_val]
          exact U_subᗮ.starProjection_apply_mem m
        change m - U_sub.starProjection m ∈ K
        rwa [Submodule.orthogonal_orthogonal] at h1
      have hTm_eq : FinDimSubspace.lin T (mU : M.carrier) = FinDimSubspace.lin T m :=
        (sub_eq_zero.mp (by rw [← map_sub]; exact hm_diff)).symm
      refine ⟨⟨(mU : H), ⟨mU, mU.2, rfl⟩⟩, Subtype.ext ?_⟩
      have hm_sub : (⟨(mU : H), hUM ⟨mU, mU.2, rfl⟩⟩ : M.carrier) = mU := Subtype.ext rfl
      change (FinDimSubspace.lin T ⟨(mU : H), hUM ⟨mU, mU.2, rfl⟩⟩ : H) =
        (FinDimSubspace.lin T m : H)
      rw [hm_sub, hTm_eq]
  let uEquiv : U.carrier ≃ₗ[𝕜] V.carrier := LinearEquiv.ofBijective (FinDimSubspace.lin u) hu_bij
  have hu_iso : IsIso u :=
    ⟨⟨uEquiv.symm.toLinearMap,
      LinearMap.ext fun x ↦ uEquiv.symm_apply_apply x,
      LinearMap.ext fun y ↦ uEquiv.apply_symm_apply y⟩⟩
  refine ⟨U, V, q, u, hVN, hq_ret, hu_iso, LinearMap.ext fun m ↦ Subtype.ext ?_⟩
  let mU : U_sub := U_sub.orthogonalProjectionOnto m
  have hm_diff : m - (mU : M.carrier) ∈ K := by
    have h1 : m - U_sub.starProjection m ∈ U_subᗮ := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact U_subᗮ.starProjection_apply_mem m
    change m - U_sub.starProjection m ∈ K
    rwa [Submodule.orthogonal_orthogonal] at h1
  have hTm_eq : FinDimSubspace.lin T (mU : M.carrier) = FinDimSubspace.lin T m :=
    (sub_eq_zero.mp (by rw [← map_sub]; exact hm_diff)).symm
  have hm_sub : (⟨(mU : H), hUM ⟨mU, mU.2, rfl⟩⟩ : M.carrier) = mU := Subtype.ext rfl
  change (FinDimSubspace.lin T m : H) =
    (FinDimSubspace.lin T ⟨(mU : H), hUM ⟨mU, mU.2, rfl⟩⟩ : H)
  rw [hm_sub, hTm_eq]

@[nolint defsWithUnderscore]
noncomputable instance instNormalCategory : NormalCategory (FinDimSubspace 𝕜 H) where
  split_incl h := ⟨projRetraction h, incl_comp_projRetraction h⟩
  has_normal_fac f := hasNormalFactorization_hom f
  exists_idempotent_cone M := by
    refine ⟨projCone M, rfl, LinearMap.ext fun m ↦ Subtype.ext ?_⟩
    exact M.carrier.starProjection_eq_self_iff.mpr m.2

end NormalStructure

end FinDimSubspace

end FinDimSubspaceCategory

section Theorem41

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Extend a linear map $A : M \to N$ between finite-dimensional subspaces of $H$ to a finite-rank
operator $\widetilde{A} = P_M A P_N \in P_M \mathcal{S} P_N$ acting as $A \circ P_M$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def extendSubspaceHom {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (A : M →ₗ[𝕜] N) : SubspaceHomOp M N :=
  let op : H →L[𝕜] H :=
    (N.subtypeL.comp A.toContinuousLinearMap).comp M.orthogonalProjectionOnto
  have hrng : LinearMap.range (op : H →ₗ[𝕜] H) ≤ N := by
    rintro _ ⟨x, rfl⟩
    exact (A.toContinuousLinearMap (M.orthogonalProjectionOnto x)).2
  have hfin : ((op : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hrng)
  ⟨⟨op, hfin⟩,
   ⟨fun x hx ↦ by
      have hp0 : M.orthogonalProjectionOnto x = 0 :=
        Subtype.ext (M.starProjection_apply_eq_zero_iff.mpr hx)
      change N.subtypeL (A.toContinuousLinearMap (M.orthogonalProjectionOnto x)) = 0
      rw [hp0, map_zero, map_zero],
    by
      rintro _ ⟨x, rfl⟩
      exact (A.toContinuousLinearMap (M.orthogonalProjectionOnto x)).2⟩⟩

omit [CompleteSpace H] in
@[simp, grind =]
theorem extendSubspaceHom_apply_mem {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (A : M →ₗ[𝕜] N) (m : M) :
    ((extendSubspaceHom A).1.toOp m.1 : H) = (A m : H) := by
  have hproj : M.orthogonalProjectionOnto m.1 = m :=
    Subtype.ext (M.starProjection_eq_self_iff.mpr m.2)
  change N.subtypeL (A.toContinuousLinearMap (M.orthogonalProjectionOnto m.1)) = (A m : H)
  rw [hproj]
  rfl

omit [CompleteSpace H] in
theorem norm_extendSubspaceHom_eq {M N : FinDimSubspace 𝕜 H} (A : M ⟶ N) :
    ‖(extendSubspaceHom (FinDimSubspace.lin A) : SubspaceHomOp M.carrier N.carrier)‖ = ‖A‖ := by
  apply le_antisymm
  · change ‖(extendSubspaceHom (FinDimSubspace.lin A)).1.toOp‖ ≤ ‖A‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    have h1 : ‖(extendSubspaceHom (FinDimSubspace.lin A)).1.toOp x‖ =
        ‖FinDimSubspace.lin A (M.carrier.orthogonalProjectionOnto x)‖ := rfl
    rw [h1]
    calc ‖FinDimSubspace.lin A (M.carrier.orthogonalProjectionOnto x)‖
        ≤ ‖A‖ * ‖M.carrier.orthogonalProjectionOnto x‖ := FinDimSubspace.le_opNorm_apply A _
      _ ≤ ‖A‖ * ‖x‖ := by
          gcongr
          change ‖M.carrier.starProjection x‖ ≤ ‖x‖
          exact M.carrier.norm_starProjection_apply_le x
  · refine FinDimSubspace.opNorm_le_of_bound A (norm_nonneg _) fun m ↦ ?_
    have h1 : ‖FinDimSubspace.lin A m‖ =
        ‖(extendSubspaceHom (FinDimSubspace.lin A)).1.toOp m.1‖ := by
      change ‖(FinDimSubspace.lin A m : H)‖ = _
      rw [← extendSubspaceHom_apply_mem]
    rw [h1]
    exact (extendSubspaceHom (FinDimSubspace.lin A)).1.toOp.le_opNorm m.1

theorem leftIdealObj_gen_range (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (leftIdealObj M).gen.range = M := by
  have hL : GreenL (leftIdealObj M).gen (projOp M) :=
    (LeftIdealCat.mkObj_eq_mkObj_iff (leftIdealObj M).isIdempotentElem_gen
      (isIdempotentElem_projOp M)).mp (leftIdealObj M).mkObj_gen
  have h1 : leftPrincipalIdeal (leftIdealObj M).gen = leftPrincipalIdeal (projOp M) :=
    greenL_iff_leftPrincipalIdeal_eq.mp hL
  rwa [leftPrincipalIdeal_eq_iff, projOp_range] at h1

/-- Forward functor $F : \mathscr{L}(\mathcal{S}) \to \mathscr{F}(H)$ of Theorem 4.1 sending
$I \mapsto R(e_I)$ and $f \mapsto T_f|_{R(e_I)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftIdealToFinDimSubspaceFunctor :
    LeftIdealCat (FiniteRankOp 𝕜 H) ⥤ FinDimSubspace 𝕜 H where
  obj I := ⟨I.gen.range, inferInstance⟩
  map {I J} f :=
    restrictToSubspace I.gen.range J.gen.range
      (T := (f.toFun I.genMem).1)
      ((mem_leftIdealObj_iff J.gen.range (f.toFun I.genMem).1).mp <| by
        have hJ : J = leftIdealObj J.gen.range := by
          apply LeftIdealCat.ext
          rw [J.carrier_eq_gen, leftIdealObj_carrier,
            leftPrincipalIdeal_eq_iff, projOp_range]
        exact hJ ▸ (f.toFun I.genMem).2)
  map_id I := by
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    have hid : ((𝟙 I : I ⟶ I).toFun I.genMem).1 = I.gen := rfl
    change ((𝟙 I : I ⟶ I).toFun I.genMem).1.toOp (I.gen.toOp x) = I.gen.toOp x
    rw [hid]
    exact congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp x) I.isIdempotentElem_gen.eq
  map_comp {I J K} f g := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    have hcomp : ((f ≫ g).toFun I.genMem).1 =
        (f.toFun I.genMem).1 * (g.toFun J.genMem).1 :=
      LeftIdealCat.toFun_coe_eq_mul_genMem g (f.toFun I.genMem)
    change ((f ≫ g).toFun I.genMem).1.toOp m.1 =
      (g.toFun J.genMem).1.toOp ((f.toFun I.genMem).1.toOp m.1)
    rw [hcomp]
    rfl

/-- Inverse functor $G : \mathscr{F}(H) \to \mathscr{L}(\mathcal{S})$ of Theorem 4.1 sending
$M \mapsto \mathcal{S} P_M$ and $A \mapsto \rho(P_M, P_M A P_N, P_N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finDimSubspaceToLeftIdealFunctor :
    FinDimSubspace 𝕜 H ⥤ LeftIdealCat (FiniteRankOp 𝕜 H) where
  obj M := leftIdealObj M.carrier
  map {M N} A := leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A))
  map_id M := by
    apply LeftIdealCat.Hom.ext_val
    intro x
    rw [leftIdealHomEquiv_apply_toFun_coe, LeftIdealCat.id_toFun]
    have hx : x.1.range ≤ M.carrier := (mem_leftIdealObj_iff M.carrier x.1).mp x.2
    have hext : (extendSubspaceHom (FinDimSubspace.lin (𝟙 M : M ⟶ M))).1 = projOp M.carrier := by
      apply FiniteRankOp.ext
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hext]
    exact (mul_projOp_eq_self_iff x.1).mpr hx
  map_comp {M N U} A B := by
    apply LeftIdealCat.Hom.ext_val
    intro x
    rw [LeftIdealCat.comp_toFun, leftIdealHomEquiv_apply_toFun_coe,
      leftIdealHomEquiv_apply_toFun_coe, leftIdealHomEquiv_apply_toFun_coe, mul_assoc]
    congr 1
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    exact (extendSubspaceHom_apply_mem (FinDimSubspace.lin B)
      (FinDimSubspace.lin A (M.carrier.orthogonalProjectionOnto v))).symm

/-- **Theorem 4.1 (normal category isomorphism)**: $\mathscr{L}(\mathcal{S})$ is isomorphic to
$\mathscr{F}(H)$ as a normal category via $\mathcal{S} P_M \mapsto M$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftIdealNormalCatIsoFinDimSubspace :
    NormalCatIso (LeftIdealCat (FiniteRankOp 𝕜 H)) (FinDimSubspace 𝕜 H) where
  functor := leftIdealToFinDimSubspaceFunctor
  inverse := finDimSubspaceToLeftIdealFunctor
  inv_obj_functor I := by
    apply LeftIdealCat.ext
    change (leftIdealObj I.gen.range).carrier = I.carrier
    rw [I.carrier_eq_gen, leftIdealObj_carrier,
      leftPrincipalIdeal_eq_iff, projOp_range]
  functor_obj_inv M := FinDimSubspace.ext (leftIdealObj_gen_range M.carrier)
  inv_map_functor {I J} f := by
    apply LeftIdealCat.Hom.ext_val
    intro x
    have hI :
        finDimSubspaceToLeftIdealFunctor.obj (leftIdealToFinDimSubspaceFunctor.obj I) = I := by
      apply LeftIdealCat.ext
      change (leftIdealObj I.gen.range).carrier = I.carrier
      rw [I.carrier_eq_gen, leftIdealObj_carrier,
        leftPrincipalIdeal_eq_iff, projOp_range]
    have hJ :
        finDimSubspaceToLeftIdealFunctor.obj (leftIdealToFinDimSubspaceFunctor.obj J) = J := by
      apply LeftIdealCat.ext
      change (leftIdealObj J.gen.range).carrier = J.carrier
      rw [J.carrier_eq_gen, leftIdealObj_carrier,
        leftPrincipalIdeal_eq_iff, projOp_range]
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun]
    have heq_l : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
        ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
    let y : (leftIdealObj (leftIdealToFinDimSubspaceFunctor.obj I).carrier).carrier :=
      (eqToHom hI.symm).toFun x
    have hstep1 :
        ((eqToHom hJ).toFun ((finDimSubspaceToLeftIdealFunctor.map
          (leftIdealToFinDimSubspaceFunctor.map f)).toFun y)).1 =
        ((leftIdealHomEquiv (leftIdealToFinDimSubspaceFunctor.obj I).carrier
          (leftIdealToFinDimSubspaceFunctor.obj J).carrier
          (extendSubspaceHom (FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map f)))).toFun
          y).1 :=
      heq_l hJ _
    have hstep2 : y.1 = x.1 := heq_l hI.symm x
    rw [hstep1, leftIdealHomEquiv_apply_toFun_coe, hstep2]
    have hx_rng : x.1.range ≤ I.gen.range := by
      rw [← leftPrincipalIdeal_subset_iff, ← greenLLE_iff_leftPrincipalIdeal_subset,
        ← mem_leftPrincipalIdeal_iff, ← I.carrier_eq_gen]
      exact x.2
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    have hxv : x.1.toOp v ∈ I.gen.range := hx_rng ⟨v, rfl⟩
    have hext := extendSubspaceHom_apply_mem
      (FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map f)) ⟨x.1.toOp v, hxv⟩
    have hf_val : (f.toFun x).1 = x.1 * (f.toFun I.genMem).1 :=
      LeftIdealCat.toFun_coe_eq_mul_genMem f x
    calc (x.1 * (extendSubspaceHom
          (FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map f))).1).toOp v
        = (extendSubspaceHom (FinDimSubspace.lin (leftIdealToFinDimSubspaceFunctor.map f))).1.toOp
            (x.1.toOp v) := rfl
      _ = (f.toFun I.genMem).1.toOp (x.1.toOp v) := hext
      _ = (x.1 * (f.toFun I.genMem).1).toOp v := rfl
      _ = (f.toFun x).1.toOp v := by rw [hf_val]
  functor_map_inv {M N} A := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    let GM : FinDimSubspace 𝕜 H :=
      leftIdealToFinDimSubspaceFunctor.obj (finDimSubspaceToLeftIdealFunctor.obj M)
    let GN : FinDimSubspace 𝕜 H :=
      leftIdealToFinDimSubspaceFunctor.obj (finDimSubspaceToLeftIdealFunctor.obj N)
    have hGM : GM = M := FinDimSubspace.ext (leftIdealObj_gen_range M.carrier)
    have hGN : GN = N := FinDimSubspace.ext (leftIdealObj_gen_range N.carrier)
    have hm_GM : m.1 ∈ GM.carrier := hGM.symm ▸ m.2
    have hgen_fix : (leftIdealObj M.carrier).gen.toOp m.1 = m.1 := by
      obtain ⟨w, hw⟩ := hm_GM
      rw [← hw]
      exact congrArg (fun op : FiniteRankOp 𝕜 H ↦ op.toOp w)
        (leftIdealObj M.carrier).isIdempotentElem_gen.eq
    have heq_l : (FinDimSubspace.lin (eqToHom hGM.symm : M ⟶ GM) m : H) = m.1 := by
      clear_value GM; cases hGM; rfl
    have heq_r : ∀ y : GN.carrier, (FinDimSubspace.lin (eqToHom hGN : GN ⟶ N) y : H) = y.1 := by
      clear_value GN; cases hGN; intro _; rfl
    rw [FinDimSubspace.comp_apply, FinDimSubspace.comp_apply, heq_r]
    change (((finDimSubspaceToLeftIdealFunctor.map A).toFun
      (leftIdealObj M.carrier).genMem).1.toOp
        (FinDimSubspace.lin (eqToHom hGM.symm : M ⟶ GM) m).1) = (FinDimSubspace.lin A m : H)
    rw [heq_l]
    have hmap_gen : ((finDimSubspaceToLeftIdealFunctor.map A).toFun
        (leftIdealObj M.carrier).genMem).1 =
        (leftIdealObj M.carrier).gen * (extendSubspaceHom (FinDimSubspace.lin A)).1 :=
      leftIdealHomEquiv_apply_toFun_coe (extendSubspaceHom (FinDimSubspace.lin A))
        (leftIdealObj M.carrier).genMem
    rw [hmap_gen]
    change (extendSubspaceHom (FinDimSubspace.lin A)).1.toOp
      ((leftIdealObj M.carrier).gen.toOp m.1) = (FinDimSubspace.lin A m : H)
    rw [hgen_fix, extendSubspaceHom_apply_mem]
  isInclusionPreserving_functor :=
    { map_incl := fun {I J} h ↦ by
        have hsub : subLE (leftIdealToFinDimSubspaceFunctor.obj I)
            (leftIdealToFinDimSubspaceFunctor.obj J) := by
          change I.gen.range ≤ J.gen.range
          rw [← leftPrincipalIdeal_subset_iff,
            ← greenLLE_iff_leftPrincipalIdeal_subset, ← mem_leftPrincipalIdeal_iff,
            ← J.carrier_eq_gen]
          exact h I.genMem.2
        refine ⟨hsub, LinearMap.ext fun m ↦ Subtype.ext ?_⟩
        rcases m with ⟨_, x, rfl⟩
        have hincl : ((incl h : I ⟶ J).toFun I.genMem).1 = I.gen := rfl
        change ((incl h : I ⟶ J).toFun I.genMem).1.toOp (I.gen.toOp x) = I.gen.toOp x
        rw [hincl]
        exact congrArg (fun op : FiniteRankOp 𝕜 H ↦ op.toOp x) I.isIdempotentElem_gen.eq }
  isInclusionPreserving_inverse :=
    { map_incl := fun {M N} h ↦ by
        refine ⟨leftIdeal_subLE_iff.mpr h, LeftIdealCat.Hom.ext_val fun x ↦ ?_⟩
        change x.1 * (extendSubspaceHom (FinDimSubspace.lin (incl h : M ⟶ N))).1 = x.1
        have hext : (extendSubspaceHom (FinDimSubspace.lin (incl h : M ⟶ N))).1 =
            projOp M.carrier := by
          apply FiniteRankOp.ext
          apply ContinuousLinearMap.ext
          intro v
          rfl
        rw [hext]
        have hx : x.1.range ≤ M.carrier := (mem_leftIdealObj_iff M.carrier x.1).mp x.2
        exact (mul_projOp_eq_self_iff x.1).mpr hx }

/-- **Theorem 4.1 (normed hom-set isomorphism)**: For finite-dimensional subspaces $M, N \le H$,
the functor $F$ restricts to a `𝕜`-linear isometric equivalence
$\mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N) \simeqₗᵢ[\mathbf{K}]
\mathscr{F}(H)(M, N)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftIdealFinDimSubspaceHomEquiv (M N : FinDimSubspace 𝕜 H) :
    (leftIdealObj M.carrier ⟶ leftIdealObj N.carrier) ≃ₗᵢ[𝕜] (M ⟶ N) where
  toFun φ :=
    restrictToSubspace M.carrier N.carrier
      (T := ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1)
      ((leftIdealHomEquiv M.carrier N.carrier).symm φ).2.2
  invFun A := leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A))
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    have hadd : ((leftIdealHomEquiv M.carrier N.carrier).symm (φ₁ + φ₂)).1 =
        ((leftIdealHomEquiv M.carrier N.carrier).symm φ₁).1 +
          ((leftIdealHomEquiv M.carrier N.carrier).symm φ₂).1 :=
      congrArg Subtype.val ((leftIdealHomEquiv M.carrier N.carrier).symm_apply_apply _)
    change ((leftIdealHomEquiv M.carrier N.carrier).symm (φ₁ + φ₂)).1.toOp m.1 =
      ((leftIdealHomEquiv M.carrier N.carrier).symm φ₁).1.toOp m.1 +
        ((leftIdealHomEquiv M.carrier N.carrier).symm φ₂).1.toOp m.1
    rw [hadd]
    rfl
  map_smul' c φ := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    have hsmul : ((leftIdealHomEquiv M.carrier N.carrier).symm (c • φ)).1 =
        c • ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1 :=
      congrArg Subtype.val ((leftIdealHomEquiv M.carrier N.carrier).symm_apply_apply _)
    change ((leftIdealHomEquiv M.carrier N.carrier).symm (c • φ)).1.toOp m.1 =
      c • ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1.toOp m.1
    rw [hsmul]
    rfl
  left_inv φ := by
    set T := (leftIdealHomEquiv M.carrier N.carrier).symm φ
    have hext : extendSubspaceHom (restrictToSubspace M.carrier N.carrier T.2.2) = T := by
      apply Subtype.ext
      apply FiniteRankOp.ext
      apply ContinuousLinearMap.ext
      intro x
      have horth : x - M.carrier.starProjection x ∈ M.carrierᗮ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact M.carrierᗮ.starProjection_apply_mem x
      have hker0 : T.1.toOp (x - M.carrier.starProjection x) = 0 := T.2.1 horth
      have hsub0 : T.1.toOp x - T.1.toOp (M.carrier.starProjection x) = 0 := by
        rw [← map_sub]; exact hker0
      exact (sub_eq_zero.mp hsub0).symm
    change leftIdealHomEquiv M.carrier N.carrier
      (extendSubspaceHom (restrictToSubspace M.carrier N.carrier T.2.2)) = φ
    rw [hext]
    exact (leftIdealHomEquiv M.carrier N.carrier).apply_symm_apply φ
  right_inv A := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    have hsymm : ((leftIdealHomEquiv M.carrier N.carrier).symm
        (leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A)))).1 =
        (extendSubspaceHom (FinDimSubspace.lin A)).1 :=
      congrArg Subtype.val ((leftIdealHomEquiv M.carrier N.carrier).symm_apply_apply _)
    change ((leftIdealHomEquiv M.carrier N.carrier).symm
      (leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A)))).1.toOp
        m.1 = (FinDimSubspace.lin A m : H)
    rw [hsymm, extendSubspaceHom_apply_mem]
  norm_map' φ := by
    set A : M ⟶ N :=
      restrictToSubspace M.carrier N.carrier
        (T := ((leftIdealHomEquiv M.carrier N.carrier).symm φ).1)
        ((leftIdealHomEquiv M.carrier N.carrier).symm φ).2.2
    have hφ : leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A)) =
        φ := by
      set T := (leftIdealHomEquiv M.carrier N.carrier).symm φ
      have hext : extendSubspaceHom (restrictToSubspace M.carrier N.carrier T.2.2) = T := by
        apply Subtype.ext
        apply FiniteRankOp.ext
        apply ContinuousLinearMap.ext
        intro x
        have horth : x - M.carrier.starProjection x ∈ M.carrierᗮ := by
          rw [← Submodule.starProjection_orthogonal_val]
          exact M.carrierᗮ.starProjection_apply_mem x
        have hker0 : T.1.toOp (x - M.carrier.starProjection x) = 0 := T.2.1 horth
        have hsub0 : T.1.toOp x - T.1.toOp (M.carrier.starProjection x) = 0 := by
          rw [← map_sub]; exact hker0
        exact (sub_eq_zero.mp hsub0).symm
      rw [hext]
      exact (leftIdealHomEquiv M.carrier N.carrier).apply_symm_apply φ
    calc ‖A‖
        = ‖(extendSubspaceHom (FinDimSubspace.lin A) : SubspaceHomOp M.carrier N.carrier)‖ :=
            (norm_extendSubspaceHom_eq A).symm
      _ = ‖leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A))‖ := by
            rw [leftIdealHom_norm_def
              (leftIdealHomEquiv M.carrier N.carrier (extendSubspaceHom (FinDimSubspace.lin A))),
              Equiv.symm_apply_apply]
            rfl
      _ = ‖φ‖ := by rw [hφ]

end Theorem41

end Papers.arxiv_2310_19613

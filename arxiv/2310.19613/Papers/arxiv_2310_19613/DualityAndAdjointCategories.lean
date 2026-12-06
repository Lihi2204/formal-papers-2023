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
public import Papers.arxiv_2310_19613.SubspaceCategories

/-!
# Hilbert-Space Duality and Adjoint Normal Category Isomorphisms (Theorems 4.2–4.4)

This module formalizes Theorems 4.2, 4.3, and 4.4 of Section 4 of Romeo and Anju
(`arXiv:2310.19613`):

1. **Hilbert-space duality isomorphism $\mathscr{F}(H) \cong \mathscr{F}(H')$**
   (`finDimSubspaceNormalCatIsoDual`, `finDimSubspaceDualHomEquiv`): Theorem 4.2 using Riesz
   representation (`ContinuousLinearMap.HilbertDual.toDualEquiv 𝕜 H`) to construct a normal
   category isomorphism $\mathscr{F}(H) \cong \mathscr{F}(H')$ that is a conjugate-linear isometry
   on every hom-set.
2. **Adjoint isomorphism $\mathscr{L}(\mathcal{S}) \cong \mathscr{R}(\mathcal{S})$**
   (`leftIdealNormalCatIsoRightIdeal`, `leftIdealRightIdealHomEquiv`): Theorem 4.4 mapping
   $\mathcal{S} P_M \mapsto P_M \mathcal{S}$ and
   $\rho(P_M, T, P_N) \mapsto \lambda(P_M, T^*, P_N)$ as a normal category isomorphism and
   conjugate-linear isometric equivalence on every hom-set.
3. **Isomorphism $\mathscr{R}(\mathcal{S}) \cong \mathscr{F}(H')$**
   (`rightIdealNormalCatIsoDualFinDimSubspace`, `rightIdealDualFinDimSubspaceHomEquiv`):
   Theorem 4.3 obtained by composing $\mathscr{R}(\mathcal{S}) \cong \mathscr{L}(\mathcal{S})
   \cong \mathscr{F}(H) \cong \mathscr{F}(H')$.

## Main declarations

- `Papers.arxiv_2310_19613.rieszDualSubspace`
- `Papers.arxiv_2310_19613.finDimSubspaceNormalCatIsoDual`
- `Papers.arxiv_2310_19613.finDimSubspaceDualHomEquiv`
- `Papers.arxiv_2310_19613.leftIdealRightIdealHomEquiv`
- `Papers.arxiv_2310_19613.leftIdealNormalCatIsoRightIdeal`
- `Papers.arxiv_2310_19613.rightIdealNormalCatIsoDualFinDimSubspace`
- `Papers.arxiv_2310_19613.rightIdealDualFinDimSubspaceHomEquiv`

## Source correspondence

- `main.tex` (Section 4, lines 305–347):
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

section Theorems42To44

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Riesz representation semilinear map $H \to_{\overline{\mathrm{id}}} H'$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszToSemilinear :
    H →ₛₗ[starRingEnd 𝕜] HilbertDual 𝕜 H :=
  (HilbertDual.toDualEquiv 𝕜 H).toLinearEquiv.toLinearMap

/-- Inverse Riesz representation semilinear map $H' \to_{\overline{\mathrm{id}}} H$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszFromSemilinear :
    HilbertDual 𝕜 H →ₛₗ[starRingEnd 𝕜] H :=
  (HilbertDual.toDualEquiv 𝕜 H).symm.toLinearEquiv.toLinearMap

/-- Riesz-dual subspace $M' = \{f_m \in H' : m \in M\} \in \mathbf{v}\mathscr{F}(H')$ for
$M \in \mathbf{v}\mathscr{F}(H)$, using `HilbertDual 𝕜 H` and `HilbertDual.toDualEquiv 𝕜 H`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszDualSubspace (M : FinDimSubspace 𝕜 H) :
    FinDimSubspace 𝕜 (HilbertDual 𝕜 H) :=
  ⟨Submodule.map (rieszToSemilinear (𝕜 := 𝕜) (H := H)) M.carrier, by
    have _ : FiniteDimensional 𝕜 M.carrier := M.finiteDimensional
    let e := Submodule.equivMapOfInjective (rieszToSemilinear (𝕜 := 𝕜) (H := H))
      (HilbertDual.toDualEquiv 𝕜 H).injective M.carrier
    exact Module.Finite.of_surjective e.toLinearMap e.surjective⟩

/-- Preimage subspace $e^{-1}(K) \in \mathbf{v}\mathscr{F}(H)$ for a finite-dimensional subspace
$K \in \mathbf{v}\mathscr{F}(H')$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszPreimageSubspace (K : FinDimSubspace 𝕜 (HilbertDual 𝕜 H)) :
    FinDimSubspace 𝕜 H :=
  ⟨Submodule.map (rieszFromSemilinear (𝕜 := 𝕜) (H := H)) K.carrier, by
    have _ : FiniteDimensional 𝕜 K.carrier := K.finiteDimensional
    let e := Submodule.equivMapOfInjective (rieszFromSemilinear (𝕜 := 𝕜) (H := H))
      (HilbertDual.toDualEquiv 𝕜 H).symm.injective K.carrier
    exact Module.Finite.of_surjective e.toLinearMap e.surjective⟩

@[simp]
theorem mem_rieszDualSubspace_iff {M : FinDimSubspace 𝕜 H} {f : HilbertDual 𝕜 H} :
    f ∈ (rieszDualSubspace M).carrier ↔
      f ∈ Submodule.map (rieszToSemilinear (𝕜 := 𝕜) (H := H)) M.carrier :=
  Iff.rfl

@[simp]
theorem mem_rieszPreimageSubspace_iff {K : FinDimSubspace 𝕜 (HilbertDual 𝕜 H)} {x : H} :
    x ∈ (rieszPreimageSubspace K).carrier ↔
      x ∈ Submodule.map (rieszFromSemilinear (𝕜 := 𝕜) (H := H)) K.carrier :=
  Iff.rfl

theorem rieszPreimageSubspace_rieszDualSubspace (M : FinDimSubspace 𝕜 H) :
    rieszPreimageSubspace (rieszDualSubspace M) = M := by
  apply FinDimSubspace.ext
  ext x
  rw [mem_rieszPreimageSubspace_iff, Submodule.mem_map]
  constructor
  · rintro ⟨_, hxM, rfl⟩
    rw [mem_rieszDualSubspace_iff, Submodule.mem_map] at hxM
    rcases hxM with ⟨m, hm, rfl⟩
    change (HilbertDual.toDualEquiv 𝕜 H).symm ((HilbertDual.toDualEquiv 𝕜 H) m) ∈ M.carrier
    rwa [LinearIsometryEquiv.symm_apply_apply]
  · intro hx
    refine ⟨(HilbertDual.toDualEquiv 𝕜 H) x,
      mem_rieszDualSubspace_iff.mpr (Submodule.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
    exact (HilbertDual.toDualEquiv 𝕜 H).symm_apply_apply x

theorem rieszDualSubspace_rieszPreimageSubspace (K : FinDimSubspace 𝕜 (HilbertDual 𝕜 H)) :
    rieszDualSubspace (rieszPreimageSubspace K) = K := by
  apply FinDimSubspace.ext
  ext f
  rw [mem_rieszDualSubspace_iff, Submodule.mem_map]
  constructor
  · rintro ⟨_, hfK, rfl⟩
    rw [mem_rieszPreimageSubspace_iff, Submodule.mem_map] at hfK
    rcases hfK with ⟨g, hg, rfl⟩
    change (HilbertDual.toDualEquiv 𝕜 H) ((HilbertDual.toDualEquiv 𝕜 H).symm g) ∈ K.carrier
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · intro hf
    refine ⟨(HilbertDual.toDualEquiv 𝕜 H).symm f,
      mem_rieszPreimageSubspace_iff.mpr (Submodule.mem_map.mpr ⟨f, hf, rfl⟩), ?_⟩
    exact (HilbertDual.toDualEquiv 𝕜 H).apply_symm_apply f

/-- Restriction of the Riesz isometric anti-isomorphism $H \simeqₗᵢ⋆[\mathbf{K}] H'$ to
$M \simeqₗᵢ⋆[\mathbf{K}] M'$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszSubspaceEquiv (M : FinDimSubspace 𝕜 H) :
    M.carrier ≃ₗᵢ⋆[𝕜] (rieszDualSubspace M).carrier where
  toFun m := ⟨HilbertDual.toDualEquiv 𝕜 H m.1,
    mem_rieszDualSubspace_iff.mpr (Submodule.mem_map.mpr ⟨m.1, m.2, rfl⟩)⟩
  invFun f := ⟨(HilbertDual.toDualEquiv 𝕜 H).symm f.1, by
    rcases Submodule.mem_map.mp (mem_rieszDualSubspace_iff.mp f.2) with ⟨m, hm, hfm⟩
    change (HilbertDual.toDualEquiv 𝕜 H) m = f.1 at hfm
    rw [← hfm, LinearIsometryEquiv.symm_apply_apply]
    exact hm⟩
  map_add' m₁ m₂ := Subtype.ext (map_add _ m₁.1 m₂.1)
  map_smul' c m := Subtype.ext (map_smulₛₗ _ c m.1)
  left_inv m := Subtype.ext ((HilbertDual.toDualEquiv 𝕜 H).symm_apply_apply m.1)
  right_inv f := Subtype.ext ((HilbertDual.toDualEquiv 𝕜 H).apply_symm_apply f.1)
  norm_map' m := (HilbertDual.toDualEquiv 𝕜 H).norm_map m.1

@[simp]
theorem rieszSubspaceEquiv_apply_coe (M : FinDimSubspace 𝕜 H) (m : M.carrier) :
    ((rieszSubspaceEquiv M m) : HilbertDual 𝕜 H) = HilbertDual.toDualEquiv 𝕜 H m.1 :=
  rfl

/-- Conjugate-linear isometric transport of a linear map $T : M \to N$ to
$F(T) : M' \to N'$ given by $f_m \mapsto f_{T(m)}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rieszDualMap {M N : FinDimSubspace 𝕜 H} (T : M ⟶ N) :
    rieszDualSubspace M ⟶ rieszDualSubspace N :=
  ((rieszSubspaceEquiv N).toLinearEquiv.toLinearMap.comp (FinDimSubspace.lin T)).comp
    (rieszSubspaceEquiv M).symm.toLinearEquiv.toLinearMap

@[simp, grind =]
theorem rieszDualMap_apply {M N : FinDimSubspace 𝕜 H} (T : M ⟶ N) (m : M.carrier) :
    FinDimSubspace.lin (rieszDualMap T) (rieszSubspaceEquiv M m) =
      rieszSubspaceEquiv N (FinDimSubspace.lin T m) := by
  change (rieszSubspaceEquiv N)
    (FinDimSubspace.lin T ((rieszSubspaceEquiv M).symm (rieszSubspaceEquiv M m))) = _
  rw [(rieszSubspaceEquiv M).symm_apply_apply]

omit [CompleteSpace H] in
private theorem eqToHom_finDimSubspace_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A B : FinDimSubspace 𝕜 E} (h : A = B) (x : A.carrier) :
    (FinDimSubspace.lin (eqToHom h : A ⟶ B) x : E) = x.1 := by
  cases h; rfl

/-- **Theorem 4.2 (normal category isomorphism)**: $\mathscr{F}(H)$ is isomorphic to
$\mathscr{F}(H')$ as a normal category via $M \mapsto M'$. -/
@[nolint defsWithUnderscore]
noncomputable def finDimSubspaceNormalCatIsoDual :
    NormalCatIso (FinDimSubspace 𝕜 H) (FinDimSubspace 𝕜 (HilbertDual 𝕜 H)) where
  functor :=
    { obj := rieszDualSubspace
      map := fun T ↦ rieszDualMap T
      map_id := fun M ↦ by
        apply LinearMap.ext
        intro f
        obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
        change FinDimSubspace.lin (rieszDualMap (𝟙 M : M ⟶ M)) (rieszSubspaceEquiv M m) =
          FinDimSubspace.lin (𝟙 (rieszDualSubspace M) : rieszDualSubspace M ⟶ rieszDualSubspace M)
            (rieszSubspaceEquiv M m)
        rw [rieszDualMap_apply, FinDimSubspace.id_apply, FinDimSubspace.id_apply]
      map_comp := fun {M N U} T₁ T₂ ↦ by
        apply LinearMap.ext
        intro f
        obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
        change FinDimSubspace.lin (rieszDualMap (T₁ ≫ T₂)) (rieszSubspaceEquiv M m) =
          FinDimSubspace.lin (rieszDualMap T₁ ≫ rieszDualMap T₂) (rieszSubspaceEquiv M m)
        rw [FinDimSubspace.comp_apply, rieszDualMap_apply, rieszDualMap_apply, rieszDualMap_apply,
          FinDimSubspace.comp_apply] }
  inverse :=
    { obj := rieszPreimageSubspace
      map := fun {K L} φ ↦
        ((rieszSubspaceEquiv (rieszPreimageSubspace L)).symm.toLinearEquiv.toLinearMap.comp
          ((FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace L).symm :
            L ⟶ rieszDualSubspace (rieszPreimageSubspace L))).comp
          ((FinDimSubspace.lin φ).comp (FinDimSubspace.lin
            (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
              rieszDualSubspace (rieszPreimageSubspace K) ⟶ K))))).comp
          (rieszSubspaceEquiv (rieszPreimageSubspace K)).toLinearEquiv.toLinearMap
      map_id := fun K ↦ by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have h1 : FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K).symm :
              K ⟶ rieszDualSubspace (rieszPreimageSubspace K))
            (FinDimSubspace.lin (𝟙 K : K ⟶ K) (FinDimSubspace.lin
              (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
              (rieszSubspaceEquiv (rieszPreimageSubspace K) x))) =
            rieszSubspaceEquiv (rieszPreimageSubspace K) x := by
          apply Subtype.ext
          rw [eqToHom_finDimSubspace_apply, FinDimSubspace.id_apply,
            eqToHom_finDimSubspace_apply]
        change ((rieszSubspaceEquiv (rieszPreimageSubspace K)).symm
          (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K).symm :
            K ⟶ rieszDualSubspace (rieszPreimageSubspace K))
          (FinDimSubspace.lin (𝟙 K : K ⟶ K) (FinDimSubspace.lin
            (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
              rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
            (rieszSubspaceEquiv (rieszPreimageSubspace K) x))))).1 = x.1
        rw [h1, (rieszSubspaceEquiv (rieszPreimageSubspace K)).symm_apply_apply]
      map_comp := fun {K L R} φ ψ ↦ by
        apply LinearMap.ext
        intro x
        apply (rieszSubspaceEquiv (rieszPreimageSubspace R)).injective
        apply Subtype.ext
        let lift {A B : FinDimSubspace 𝕜 (HilbertDual 𝕜 H)} (χ : A ⟶ B) :
            rieszPreimageSubspace A ⟶ rieszPreimageSubspace B :=
          ((rieszSubspaceEquiv (rieszPreimageSubspace B)).symm.toLinearEquiv.toLinearMap.comp
            ((FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace B).symm :
              B ⟶ rieszDualSubspace (rieszPreimageSubspace B))).comp
            ((FinDimSubspace.lin χ).comp (FinDimSubspace.lin
              (eqToHom (rieszDualSubspace_rieszPreimageSubspace A) :
                rieszDualSubspace (rieszPreimageSubspace A) ⟶ A))))).comp
            (rieszSubspaceEquiv (rieszPreimageSubspace A)).toLinearEquiv.toLinearMap
        have hstep : ∀ {A B : FinDimSubspace 𝕜 (HilbertDual 𝕜 H)} (χ : A ⟶ B)
            (z : (rieszPreimageSubspace A).carrier),
            (rieszSubspaceEquiv (rieszPreimageSubspace B) (FinDimSubspace.lin (lift χ) z) :
              HilbertDual 𝕜 H) =
              (FinDimSubspace.lin χ (FinDimSubspace.lin
                (eqToHom (rieszDualSubspace_rieszPreimageSubspace A) :
                  rieszDualSubspace (rieszPreimageSubspace A) ⟶ A)
                (rieszSubspaceEquiv (rieszPreimageSubspace A) z)) : HilbertDual 𝕜 H) := by
          intro A B χ z
          change (rieszSubspaceEquiv (rieszPreimageSubspace B)
            ((rieszSubspaceEquiv (rieszPreimageSubspace B)).symm
              (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace B).symm :
                B ⟶ rieszDualSubspace (rieszPreimageSubspace B))
                (FinDimSubspace.lin χ (FinDimSubspace.lin
                  (eqToHom (rieszDualSubspace_rieszPreimageSubspace A) :
                    rieszDualSubspace (rieszPreimageSubspace A) ⟶ A)
                  (rieszSubspaceEquiv (rieszPreimageSubspace A) z))))) : HilbertDual 𝕜 H) = _
          rw [(rieszSubspaceEquiv (rieszPreimageSubspace B)).apply_symm_apply,
            eqToHom_finDimSubspace_apply]
        have hmid :
            FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace L) :
              rieszDualSubspace (rieszPreimageSubspace L) ⟶ L)
              (rieszSubspaceEquiv (rieszPreimageSubspace L) (FinDimSubspace.lin (lift φ) x)) =
              FinDimSubspace.lin φ (FinDimSubspace.lin
                (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                  rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
                (rieszSubspaceEquiv (rieszPreimageSubspace K) x)) := by
          apply Subtype.ext
          rw [eqToHom_finDimSubspace_apply, hstep φ x]
        calc (rieszSubspaceEquiv (rieszPreimageSubspace R)
              (FinDimSubspace.lin (lift (φ ≫ ψ)) x) : HilbertDual 𝕜 H)
            = (FinDimSubspace.lin (φ ≫ ψ) (FinDimSubspace.lin
                (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                  rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
                (rieszSubspaceEquiv (rieszPreimageSubspace K) x)) : HilbertDual 𝕜 H) :=
                hstep (φ ≫ ψ) x
          _ = (FinDimSubspace.lin ψ (FinDimSubspace.lin φ (FinDimSubspace.lin
                (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                  rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
                (rieszSubspaceEquiv (rieszPreimageSubspace K) x))) : HilbertDual 𝕜 H) := rfl
          _ = (FinDimSubspace.lin ψ (FinDimSubspace.lin
                (eqToHom (rieszDualSubspace_rieszPreimageSubspace L) :
                  rieszDualSubspace (rieszPreimageSubspace L) ⟶ L)
                (rieszSubspaceEquiv (rieszPreimageSubspace L) (FinDimSubspace.lin (lift φ) x))) :
                  HilbertDual 𝕜 H) := by rw [hmid]
          _ = (rieszSubspaceEquiv (rieszPreimageSubspace R)
                (FinDimSubspace.lin (lift ψ) (FinDimSubspace.lin (lift φ) x)) :
                  HilbertDual 𝕜 H) := (hstep ψ _).symm }
  inv_obj_functor := rieszPreimageSubspace_rieszDualSubspace
  functor_obj_inv := rieszDualSubspace_rieszPreimageSubspace
  inv_map_functor {M N} T := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    have hM := rieszPreimageSubspace_rieszDualSubspace M
    have hN := rieszPreimageSubspace_rieszDualSubspace N
    have hy :
        FinDimSubspace.lin
          (eqToHom (rieszDualSubspace_rieszPreimageSubspace (rieszDualSubspace M)) :
            rieszDualSubspace (rieszPreimageSubspace (rieszDualSubspace M)) ⟶ rieszDualSubspace M)
          (rieszSubspaceEquiv (rieszPreimageSubspace (rieszDualSubspace M))
            (FinDimSubspace.lin (eqToHom hM.symm :
              M ⟶ rieszPreimageSubspace (rieszDualSubspace M)) m)) =
        rieszSubspaceEquiv M m := by
      apply Subtype.ext
      rw [eqToHom_finDimSubspace_apply, rieszSubspaceEquiv_apply_coe,
        rieszSubspaceEquiv_apply_coe, eqToHom_finDimSubspace_apply]
    simp only [FinDimSubspace.comp_apply, eqToHom_finDimSubspace_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    change ((rieszSubspaceEquiv (rieszPreimageSubspace (rieszDualSubspace N))).symm
      (FinDimSubspace.lin
        (eqToHom (rieszDualSubspace_rieszPreimageSubspace (rieszDualSubspace N)).symm :
          rieszDualSubspace N ⟶ rieszDualSubspace (rieszPreimageSubspace (rieszDualSubspace N)))
        (FinDimSubspace.lin (rieszDualMap T)
          (FinDimSubspace.lin
            (eqToHom (rieszDualSubspace_rieszPreimageSubspace (rieszDualSubspace M)) :
              rieszDualSubspace (rieszPreimageSubspace (rieszDualSubspace M)) ⟶
                rieszDualSubspace M)
            (rieszSubspaceEquiv (rieszPreimageSubspace (rieszDualSubspace M))
              (FinDimSubspace.lin (eqToHom hM.symm :
                M ⟶ rieszPreimageSubspace (rieszDualSubspace M)) m)))))).1 =
      (FinDimSubspace.lin T m).1
    rw [hy, rieszDualMap_apply]
    have houter :
        FinDimSubspace.lin
          (eqToHom (rieszDualSubspace_rieszPreimageSubspace (rieszDualSubspace N)).symm :
            rieszDualSubspace N ⟶ rieszDualSubspace (rieszPreimageSubspace (rieszDualSubspace N)))
          (rieszSubspaceEquiv N (FinDimSubspace.lin T m)) =
        rieszSubspaceEquiv (rieszPreimageSubspace (rieszDualSubspace N))
          (FinDimSubspace.lin (eqToHom hN.symm :
            N ⟶ rieszPreimageSubspace (rieszDualSubspace N)) (FinDimSubspace.lin T m)) := by
      apply Subtype.ext
      rw [eqToHom_finDimSubspace_apply, rieszSubspaceEquiv_apply_coe,
        rieszSubspaceEquiv_apply_coe, eqToHom_finDimSubspace_apply]
    rw [houter, (rieszSubspaceEquiv (rieszPreimageSubspace (rieszDualSubspace N))).symm_apply_apply,
      eqToHom_finDimSubspace_apply]
  functor_map_inv {K L} φ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp only [FinDimSubspace.comp_apply, eqToHom_finDimSubspace_apply]
    change ((rieszSubspaceEquiv (rieszPreimageSubspace L))
      ((rieszSubspaceEquiv (rieszPreimageSubspace L)).symm
        (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace L).symm :
          L ⟶ rieszDualSubspace (rieszPreimageSubspace L))
          (FinDimSubspace.lin φ
            (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
              rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
              ((rieszSubspaceEquiv (rieszPreimageSubspace K))
                ((rieszSubspaceEquiv (rieszPreimageSubspace K)).symm
                  (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K).symm :
                    K ⟶ rieszDualSubspace (rieszPreimageSubspace K)) f)))))))).1 =
      (FinDimSubspace.lin φ f).1
    rw [(rieszSubspaceEquiv (rieszPreimageSubspace K)).apply_symm_apply,
      (rieszSubspaceEquiv (rieszPreimageSubspace L)).apply_symm_apply,
      eqToHom_finDimSubspace_apply]
    have hf_eq :
        FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
          rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
          (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K).symm :
            K ⟶ rieszDualSubspace (rieszPreimageSubspace K)) f) = f := by
      apply Subtype.ext
      rw [eqToHom_finDimSubspace_apply, eqToHom_finDimSubspace_apply]
    rw [hf_eq]
  isInclusionPreserving_functor :=
    { map_incl := fun {M N} h ↦ by
        have hsub : subLE (rieszDualSubspace M) (rieszDualSubspace N) := by
          intro f hf
          rcases Submodule.mem_map.mp (mem_rieszDualSubspace_iff.mp hf) with ⟨m, hm, rfl⟩
          exact mem_rieszDualSubspace_iff.mpr (Submodule.mem_map.mpr ⟨m, h hm, rfl⟩)
        refine ⟨hsub, LinearMap.ext fun f ↦ Subtype.ext ?_⟩
        obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
        change (FinDimSubspace.lin (rieszDualMap (incl h : M ⟶ N))
          (rieszSubspaceEquiv M m) : HilbertDual 𝕜 H) =
          (FinDimSubspace.lin (incl hsub : rieszDualSubspace M ⟶ rieszDualSubspace N)
            (rieszSubspaceEquiv M m) : HilbertDual 𝕜 H)
        rw [rieszDualMap_apply]
        simp only [rieszSubspaceEquiv, FinDimSubspace.incl_apply_coe]
        rfl }
  isInclusionPreserving_inverse :=
    { map_incl := fun {K L} h ↦ by
        have hsub : subLE (rieszPreimageSubspace K) (rieszPreimageSubspace L) := by
          intro x hx
          rcases Submodule.mem_map.mp (mem_rieszPreimageSubspace_iff.mp hx) with ⟨f, hf, rfl⟩
          exact mem_rieszPreimageSubspace_iff.mpr (Submodule.mem_map.mpr ⟨f, h hf, rfl⟩)
        refine ⟨hsub, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toLinearEquiv]
        change ((rieszSubspaceEquiv (rieszPreimageSubspace L)).symm
          (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace L).symm :
            L ⟶ rieszDualSubspace (rieszPreimageSubspace L))
            (FinDimSubspace.lin (incl h : K ⟶ L)
              (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
                (rieszSubspaceEquiv (rieszPreimageSubspace K) x))))).1 =
          (FinDimSubspace.lin (incl hsub) x).1
        have hL_eq :
            FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace L).symm :
              L ⟶ rieszDualSubspace (rieszPreimageSubspace L))
              (FinDimSubspace.lin (incl h : K ⟶ L)
                (FinDimSubspace.lin (eqToHom (rieszDualSubspace_rieszPreimageSubspace K) :
                  rieszDualSubspace (rieszPreimageSubspace K) ⟶ K)
                  (rieszSubspaceEquiv (rieszPreimageSubspace K) x))) =
            rieszSubspaceEquiv (rieszPreimageSubspace L)
              (FinDimSubspace.lin (incl hsub : rieszPreimageSubspace K ⟶
                rieszPreimageSubspace L) x) := by
          apply Subtype.ext
          rw [eqToHom_finDimSubspace_apply, FinDimSubspace.incl_apply_coe,
            eqToHom_finDimSubspace_apply, rieszSubspaceEquiv_apply_coe,
            rieszSubspaceEquiv_apply_coe, FinDimSubspace.incl_apply_coe]
        rw [hL_eq, (rieszSubspaceEquiv (rieszPreimageSubspace L)).symm_apply_apply] }

/-- **Theorem 4.2 (conjugate-linear isometric hom-set isomorphism)**: For finite-dimensional
subspaces $M, N \le H$, `rieszDualMap` is a conjugate-linear isometric equivalence
$\mathscr{F}(H)(M, N) \simeqₗᵢ⋆[\mathbf{K}] \mathscr{F}(H')(M', N')$. -/
@[nolint defsWithUnderscore]
noncomputable def finDimSubspaceDualHomEquiv (M N : FinDimSubspace 𝕜 H) :
    (M ⟶ N) ≃ₗᵢ⋆[𝕜] (rieszDualSubspace M ⟶ rieszDualSubspace N) where
  toFun := rieszDualMap
  invFun φ :=
    ((rieszSubspaceEquiv N).symm.toLinearEquiv.toLinearMap.comp (FinDimSubspace.lin φ)).comp
      (rieszSubspaceEquiv M).toLinearEquiv.toLinearMap
  map_add' T₁ T₂ := by
    apply LinearMap.ext
    intro f
    obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
    change FinDimSubspace.lin (rieszDualMap (T₁ + T₂)) (rieszSubspaceEquiv M m) =
      FinDimSubspace.lin (rieszDualMap T₁) (rieszSubspaceEquiv M m) +
        FinDimSubspace.lin (rieszDualMap T₂) (rieszSubspaceEquiv M m)
    rw [rieszDualMap_apply]
    change rieszSubspaceEquiv N (FinDimSubspace.lin T₁ m + FinDimSubspace.lin T₂ m) = _
    rw [rieszDualMap_apply, rieszDualMap_apply, map_add]
  map_smul' c T := by
    apply LinearMap.ext
    intro f
    obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
    change FinDimSubspace.lin (rieszDualMap (c • T)) (rieszSubspaceEquiv M m) =
      (starRingEnd 𝕜 c) • FinDimSubspace.lin (rieszDualMap T) (rieszSubspaceEquiv M m)
    rw [rieszDualMap_apply]
    change rieszSubspaceEquiv N (c • FinDimSubspace.lin T m) = _
    rw [rieszDualMap_apply, map_smulₛₗ]
  left_inv T := by
    apply LinearMap.ext
    intro m
    change (rieszSubspaceEquiv N).symm
      (FinDimSubspace.lin (rieszDualMap T) (rieszSubspaceEquiv M m)) = FinDimSubspace.lin T m
    rw [rieszDualMap_apply, (rieszSubspaceEquiv N).symm_apply_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro f
    obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
    change FinDimSubspace.lin (rieszDualMap _) (rieszSubspaceEquiv M m) =
      FinDimSubspace.lin φ (rieszSubspaceEquiv M m)
    rw [rieszDualMap_apply]
    change (rieszSubspaceEquiv N) ((rieszSubspaceEquiv N).symm
      (FinDimSubspace.lin φ (rieszSubspaceEquiv M m))) =
        FinDimSubspace.lin φ (rieszSubspaceEquiv M m)
    rw [(rieszSubspaceEquiv N).apply_symm_apply]
  norm_map' T := by
    change ‖rieszDualMap T‖ = ‖T‖
    apply le_antisymm
    · refine FinDimSubspace.opNorm_le_of_bound (rieszDualMap T) (norm_nonneg T) fun f ↦ ?_
      obtain ⟨m, rfl⟩ := (rieszSubspaceEquiv M).surjective f
      rw [rieszDualMap_apply, (rieszSubspaceEquiv N).norm_map, (rieszSubspaceEquiv M).norm_map]
      exact FinDimSubspace.le_opNorm_apply T m
    · refine FinDimSubspace.opNorm_le_of_bound T (norm_nonneg _) fun m ↦ ?_
      rw [← (rieszSubspaceEquiv N).norm_map (FinDimSubspace.lin T m), ← rieszDualMap_apply,
        ← (rieszSubspaceEquiv M).norm_map m]
      exact FinDimSubspace.le_opNorm_apply (rieszDualMap T) (rieszSubspaceEquiv M m)

private theorem star_ker (T : FiniteRankOp 𝕜 H) :
    (star T).ker = T.rangeᗮ := by
  ext x
  rw [FiniteRankOp.mem_ker_iff, Submodule.mem_orthogonal]
  constructor
  · rintro hx _ ⟨y, rfl⟩
    change inner 𝕜 (T.toOp y) x = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← FiniteRankOp.toOp_star, hx, inner_zero_right]
  · intro horth
    apply ext_inner_right 𝕜
    intro y
    rw [FiniteRankOp.toOp_star, ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
      inner_eq_zero_symm]
    exact horth (T.toOp y) ⟨y, rfl⟩

private theorem star_range (T : FiniteRankOp 𝕜 H) :
    (star T).range = T.kerᗮ := by
  have h1 := star_ker (star T)
  rw [star_star] at h1
  exact (Submodule.orthogonal_orthogonal (star T).range).symm.trans
    (congrArg Submodule.orthogonal h1.symm)

theorem finiteDimensional_ker_orthogonal (T : FiniteRankOp 𝕜 H) :
    FiniteDimensional 𝕜 T.kerᗮ := by
  have hker_closed : IsClosed (T.ker : Set H) := T.toOp.isClosed_ker
  have : CompleteSpace T.ker := hker_closed.completeSpace_coe
  obtain ⟨M, hM, hR⟩ := exists_projOp_greenR T
  have hMeq : M = T.kerᗮ := by
    have hker_eq : rightPrincipalIdeal T = rightPrincipalIdeal (projOp M) :=
      greenR_iff_rightPrincipalIdeal_eq.mp hR
    rw [rightPrincipalIdeal_eq_iff, projOp_ker] at hker_eq
    rw [hker_eq, Submodule.orthogonal_orthogonal]
  exact hMeq ▸ hM

/-- The Hilbert-space adjoint $T^* \in P_N \mathcal{S} P_M$ of $T \in P_M \mathcal{S} P_N$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def SubspaceHomOp.adjoint {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] (T : SubspaceHomOp M N) :
    SubspaceHomOp N M :=
  ⟨star T.1, by
    rw [mem_subspaceHomOp_iff, star_ker, star_range]
    refine ⟨Submodule.orthogonal_le T.2.2, ?_⟩
    have h1 : T.1.kerᗮ ≤ Mᗮᗮ := Submodule.orthogonal_le T.2.1
    rwa [Submodule.orthogonal_orthogonal] at h1⟩

@[simp, grind =]
theorem SubspaceHomOp.coe_adjoint {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] (T : SubspaceHomOp M N) :
    (SubspaceHomOp.adjoint T).1 = star T.1 :=
  rfl

/-- **Theorem 4.4 (conjugate-linear isometric hom-set isomorphism)**: For finite-dimensional
subspaces $M, N \le H$, $\rho(P_M, T, P_N) \mapsto \lambda(P_M, T^*, P_N)$ is a
conjugate-linear isometric equivalence
$\mathscr{L}(\mathcal{S})(\mathcal{S} P_M, \mathcal{S} P_N) \simeqₗᵢ⋆[\mathbf{K}]
\mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S})$. -/
@[nolint defsWithUnderscore]
noncomputable def leftIdealRightIdealHomEquiv (M N : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    (leftIdealObj M ⟶ leftIdealObj N) ≃ₗᵢ⋆[𝕜] (rightIdealObj M ⟶ rightIdealObj N) where
  toFun φ :=
    let T := (leftIdealHomEquiv M N).symm φ
    have hstar : star T.1 ∈ SubspaceHomOp N M := by
      rw [mem_subspaceHomOp_iff, star_ker, star_range]
      refine ⟨Submodule.orthogonal_le T.2.2, ?_⟩
      have h1 : T.1.kerᗮ ≤ Mᗮᗮ := Submodule.orthogonal_le T.2.1
      rwa [Submodule.orthogonal_orthogonal] at h1
    rightIdealHomEquiv M N ⟨star T.1, hstar⟩
  invFun ψ :=
    let T := (rightIdealHomEquiv M N).symm ψ
    have hstar : star T.1 ∈ SubspaceHomOp M N := by
      rw [mem_subspaceHomOp_iff, star_ker, star_range]
      refine ⟨Submodule.orthogonal_le T.2.2, ?_⟩
      have h1 : T.1.kerᗮ ≤ Nᗮᗮ := Submodule.orthogonal_le T.2.1
      rwa [Submodule.orthogonal_orthogonal] at h1
    leftIdealHomEquiv M N ⟨star T.1, hstar⟩
  map_add' φ₁ φ₂ := by
    apply RightIdealCat.Hom.ext_val
    intro x
    rw [rightIdealHomEquiv_apply_toFun_coe, rightIdealHom_add_toFun_coe,
      rightIdealHomEquiv_apply_toFun_coe, rightIdealHomEquiv_apply_toFun_coe]
    dsimp only
    have hadd : ((leftIdealHomEquiv M N).symm (φ₁ + φ₂)).1 =
        ((leftIdealHomEquiv M N).symm φ₁).1 + ((leftIdealHomEquiv M N).symm φ₂).1 :=
      congrArg Subtype.val ((leftIdealHomEquiv M N).symm_apply_apply _)
    rw [hadd, star_add, add_mul]
  map_smul' c φ := by
    apply RightIdealCat.Hom.ext_val
    intro x
    rw [rightIdealHomEquiv_apply_toFun_coe, rightIdealHom_smul_toFun_coe,
      rightIdealHomEquiv_apply_toFun_coe]
    dsimp only
    have hsmul : ((leftIdealHomEquiv M N).symm (c • φ)).1 =
        c • ((leftIdealHomEquiv M N).symm φ).1 :=
      congrArg Subtype.val ((leftIdealHomEquiv M N).symm_apply_apply _)
    have hstar_smul : star (c • ((leftIdealHomEquiv M N).symm φ).1) =
        (starRingEnd 𝕜 c) • star ((leftIdealHomEquiv M N).symm φ).1 := by
      apply FiniteRankOp.ext
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_right 𝕜
      intro w
      change inner 𝕜 (ContinuousLinearMap.adjoint
          (c • ((leftIdealHomEquiv M N).symm φ).1.toOp) v) w =
        inner 𝕜 ((starRingEnd 𝕜 c) •
          ContinuousLinearMap.adjoint ((leftIdealHomEquiv M N).symm φ).1.toOp v) w
      rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
        inner_smul_right, inner_smul_left, starRingEnd_self_apply,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hsmul, hstar_smul]
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    change x.1.toOp (((starRingEnd 𝕜 c) • star ((leftIdealHomEquiv M N).symm φ).1.toOp) v) =
      ((starRingEnd 𝕜 c) • (star ((leftIdealHomEquiv M N).symm φ).1 * x.1).toOp) v
    rw [smul_apply, map_smul, smul_apply, FiniteRankOp.mul_apply]
    rfl
  left_inv φ := by
    apply (leftIdealHomEquiv M N).symm.injective
    apply Subtype.ext
    dsimp only
    simp only [(leftIdealHomEquiv M N).symm_apply_apply,
      (rightIdealHomEquiv M N).symm_apply_apply, star_star]
  right_inv ψ := by
    apply (rightIdealHomEquiv M N).symm.injective
    apply Subtype.ext
    dsimp only
    simp only [(rightIdealHomEquiv M N).symm_apply_apply,
      (leftIdealHomEquiv M N).symm_apply_apply, star_star]
  norm_map' φ := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    change ‖((rightIdealHomEquiv M N).symm
        (rightIdealHomEquiv M N ⟨star ((leftIdealHomEquiv M N).symm φ).1, _⟩)).1‖ =
      ‖((leftIdealHomEquiv M N).symm φ).1‖
    simp only [(rightIdealHomEquiv M N).symm_apply_apply, FiniteRankOp.norm_star]

theorem leftIdealRightIdealHomEquiv_apply_toFun_coe {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N]
    (φ : leftIdealObj M ⟶ leftIdealObj N) (x : (rightIdealObj M).carrier) :
    ((leftIdealRightIdealHomEquiv M N φ).toFun x).1 =
      star ((leftIdealHomEquiv M N).symm φ).1 * x.1 := by
  exact rightIdealHomEquiv_apply_toFun_coe _ x

@[simp]
theorem leftIdealRightIdealHomEquiv_leftIdealHomEquiv {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (T : SubspaceHomOp M N) :
    leftIdealRightIdealHomEquiv M N (leftIdealHomEquiv M N T) =
      rightIdealHomEquiv M N (SubspaceHomOp.adjoint T) := by
  apply RightIdealCat.Hom.ext_val
  intro x
  rw [leftIdealRightIdealHomEquiv_apply_toFun_coe, (leftIdealHomEquiv M N).symm_apply_apply,
    rightIdealHomEquiv_apply_toFun_coe, SubspaceHomOp.coe_adjoint]

omit [CompleteSpace H] in
private theorem leftIdeal_eqToHom_coe {I J : LeftIdealCat (FiniteRankOp 𝕜 H)}
    (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).1 = x.1 := by
  cases h; rfl

omit [CompleteSpace H] in
private theorem rightIdeal_eqToHom_coe {I J : RightIdealCat (FiniteRankOp 𝕜 H)}
    (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).1 = x.1 := by
  cases h; rfl

theorem leftIdealObj_range_gen (I : LeftIdealCat (FiniteRankOp 𝕜 H)) :
    leftIdealObj I.gen.range = I := by
  apply LeftIdealCat.ext
  rw [I.carrier_eq_gen, leftIdealObj_carrier,
    leftPrincipalIdeal_eq_iff, projOp_range]

theorem rightIdealObj_gen_ker_orth (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (rightIdealObj M).gen.kerᗮ = M := by
  have hker : IsClosed ((rightIdealObj M).gen.ker : Set H) :=
    (rightIdealObj M).gen.toOp.isClosed_ker
  have : CompleteSpace (rightIdealObj M).gen.ker := hker.completeSpace_coe
  have hR : GreenR (rightIdealObj M).gen (projOp M) :=
    (RightIdealCat.mkObj_eq_mkObj_iff (rightIdealObj M).isIdempotentElem_gen
      (isIdempotentElem_projOp M)).mp (rightIdealObj M).mkObj_gen
  have h1 : rightPrincipalIdeal (rightIdealObj M).gen = rightPrincipalIdeal (projOp M) :=
    greenR_iff_rightPrincipalIdeal_eq.mp hR
  rw [rightPrincipalIdeal_eq_iff, projOp_ker] at h1
  rw [h1, Submodule.orthogonal_orthogonal]

theorem rightIdealObj_ker_orth_gen (J : RightIdealCat (FiniteRankOp 𝕜 H)) :
    let _ : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
    rightIdealObj J.gen.kerᗮ = J := by
  intro _
  have hkerJ : IsClosed (J.gen.ker : Set H) := J.gen.toOp.isClosed_ker
  have : CompleteSpace J.gen.ker := hkerJ.completeSpace_coe
  apply RightIdealCat.ext
  rw [J.carrier_eq_gen]
  change rightPrincipalIdeal (projOp J.gen.kerᗮ) = rightPrincipalIdeal J.gen
  rw [rightPrincipalIdeal_eq_iff, projOp_ker, Submodule.orthogonal_orthogonal]

private theorem leftIdealRightIdealHomEquiv_id (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    leftIdealRightIdealHomEquiv M M (𝟙 (leftIdealObj M)) = 𝟙 (rightIdealObj M) := by
  apply RightIdealCat.Hom.ext_val
  intro x
  rw [leftIdealRightIdealHomEquiv_apply_toFun_coe, RightIdealCat.id_toFun]
  have hsymm : ((leftIdealHomEquiv M M).symm (𝟙 (leftIdealObj M))).1 = projOp M := by
    have h1 : leftIdealHomEquiv M M ⟨projOp M, by
          rw [mem_subspaceHomOp_iff, projOp_ker, projOp_range]
          exact ⟨le_rfl, le_rfl⟩⟩ = 𝟙 (leftIdealObj M) := by
      apply LeftIdealCat.Hom.ext_val
      intro y
      rw [leftIdealHomEquiv_apply_toFun_coe, LeftIdealCat.id_toFun]
      exact (mul_projOp_eq_self_iff y.1).mpr ((mem_leftIdealObj_iff M y.1).mp y.2)
    have h2 := congrArg (fun φ ↦ ((leftIdealHomEquiv M M).symm φ).1) h1
    simpa only [(leftIdealHomEquiv M M).symm_apply_apply] using h2.symm
  rw [hsymm, star_projOp]
  exact (projOp_mul_eq_self_iff x.1).mpr ((mem_rightIdealObj_iff M x.1).mp x.2)

private theorem leftIdealRightIdealHomEquiv_comp {M N U : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] [FiniteDimensional 𝕜 U]
    (f : leftIdealObj M ⟶ leftIdealObj N) (g : leftIdealObj N ⟶ leftIdealObj U) :
    leftIdealRightIdealHomEquiv M U (f ≫ g) =
      leftIdealRightIdealHomEquiv M N f ≫ leftIdealRightIdealHomEquiv N U g := by
  apply RightIdealCat.Hom.ext_val
  intro x
  rw [RightIdealCat.comp_toFun, leftIdealRightIdealHomEquiv_apply_toFun_coe,
    leftIdealRightIdealHomEquiv_apply_toFun_coe, leftIdealRightIdealHomEquiv_apply_toFun_coe]
  have hfg : ((leftIdealHomEquiv M U).symm (f ≫ g)).1 =
      ((leftIdealHomEquiv M N).symm f).1 * ((leftIdealHomEquiv N U).symm g).1 := by
    have h1 : leftIdealHomEquiv M U ⟨((leftIdealHomEquiv M N).symm f).1 *
          ((leftIdealHomEquiv N U).symm g).1, by
        rw [mem_subspaceHomOp_iff]
        refine ⟨fun v hv ↦ ?_, ?_⟩
        · have hf0 : ((leftIdealHomEquiv M N).symm f).1.toOp v = 0 :=
            ((leftIdealHomEquiv M N).symm f).2.1 hv
          rw [FiniteRankOp.mem_ker_iff, FiniteRankOp.mul_apply, hf0, map_zero]
        · rintro _ ⟨v, rfl⟩
          exact ((leftIdealHomEquiv N U).symm g).2.2 ⟨_, rfl⟩⟩ = f ≫ g := by
      apply LeftIdealCat.Hom.ext_val
      intro y
      rw [LeftIdealCat.comp_toFun, leftIdealHomEquiv_apply_toFun_coe, ← mul_assoc]
      have hf := leftIdealHomEquiv_apply_toFun_coe ((leftIdealHomEquiv M N).symm f) y
      rw [(leftIdealHomEquiv M N).apply_symm_apply] at hf
      have hg := leftIdealHomEquiv_apply_toFun_coe ((leftIdealHomEquiv N U).symm g) (f.toFun y)
      rw [(leftIdealHomEquiv N U).apply_symm_apply] at hg
      rw [← hf, ← hg]
    have h2 := congrArg (fun φ ↦ ((leftIdealHomEquiv M U).symm φ).1) h1
    simpa only [(leftIdealHomEquiv M U).symm_apply_apply] using h2.symm
  rw [hfg, star_mul, mul_assoc]

private theorem leftIdealRightIdealHomEquiv_symm_congr
    {M₁ M₂ N₁ N₂ : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M₁] [FiniteDimensional 𝕜 M₂]
    [FiniteDimensional 𝕜 N₁] [FiniteDimensional 𝕜 N₂]
    (hM : M₁ = N₁) (hN : M₂ = N₂)
    (ψ : rightIdealObj M₁ ⟶ rightIdealObj M₂)
    (φ : leftIdealObj N₁ ⟶ leftIdealObj N₂)
    (hψ : ∀ (z₁ : (rightIdealObj M₁).carrier) (z₂ : (rightIdealObj N₁).carrier),
      z₁.1 = z₂.1 → (ψ.toFun z₁).1 = ((leftIdealRightIdealHomEquiv N₁ N₂ φ).toFun z₂).1)
    (y₁ : (leftIdealObj M₁).carrier) (y₂ : (leftIdealObj N₁).carrier)
    (hy : y₁.1 = y₂.1) :
    (((leftIdealRightIdealHomEquiv M₁ M₂).symm ψ).toFun y₁).1 = (φ.toFun y₂).1 := by
  subst M₁ M₂
  have hy_eq : y₁ = y₂ := Subtype.ext hy
  subst hy_eq
  have hψ_eq : ψ = leftIdealRightIdealHomEquiv _ _ φ :=
    RightIdealCat.Hom.ext_val fun z ↦ hψ z z rfl
  rw [hψ_eq, (leftIdealRightIdealHomEquiv _ _).symm_apply_apply]

private theorem leftIdealRightIdealHomEquiv_congr
    {M₁ M₂ N₁ N₂ : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M₁] [FiniteDimensional 𝕜 M₂]
    [FiniteDimensional 𝕜 N₁] [FiniteDimensional 𝕜 N₂]
    (hM : M₁ = N₁) (hN : M₂ = N₂)
    (φ : leftIdealObj M₁ ⟶ leftIdealObj M₂)
    (ψ : rightIdealObj N₁ ⟶ rightIdealObj N₂)
    (hφ : ∀ (z₁ : (leftIdealObj M₁).carrier) (z₂ : (leftIdealObj N₁).carrier),
      z₁.1 = z₂.1 → (φ.toFun z₁).1 = (((leftIdealRightIdealHomEquiv N₁ N₂).symm ψ).toFun z₂).1)
    (y₁ : (rightIdealObj M₁).carrier) (y₂ : (rightIdealObj N₁).carrier)
    (hy : y₁.1 = y₂.1) :
    ((leftIdealRightIdealHomEquiv M₁ M₂ φ).toFun y₁).1 = (ψ.toFun y₂).1 := by
  subst M₁ M₂
  have hy_eq : y₁ = y₂ := Subtype.ext hy
  subst hy_eq
  have hφ_eq : φ = (leftIdealRightIdealHomEquiv _ _).symm ψ :=
    LeftIdealCat.Hom.ext_val fun z ↦ hφ z z rfl
  rw [hφ_eq, (leftIdealRightIdealHomEquiv _ _).apply_symm_apply]

/-- **Theorem 4.4 (adjoint isomorphism of normal categories)**: $\mathscr{L}(\mathcal{S})$ is
isomorphic to $\mathscr{R}(\mathcal{S})$ as a normal category via
$\mathcal{S} P_M \mapsto P_M \mathcal{S}$ and
$\rho(P_M, T, P_N) \mapsto \lambda(P_M, T^*, P_N)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def leftIdealNormalCatIsoRightIdeal :
    NormalCatIso (LeftIdealCat (FiniteRankOp 𝕜 H)) (RightIdealCat (FiniteRankOp 𝕜 H)) where
  functor :=
    { obj := fun I ↦ rightIdealObj I.gen.range
      map := fun {I J} f ↦
        leftIdealRightIdealHomEquiv I.gen.range J.gen.range
          (eqToHom (leftIdealObj_range_gen I) ≫ f ≫ eqToHom (leftIdealObj_range_gen J).symm)
      map_id := fun I ↦ by
        simp [leftIdealRightIdealHomEquiv_id]
      map_comp := fun {I J K} f g ↦ by
        have hassoc :
            eqToHom (leftIdealObj_range_gen I) ≫ (f ≫ g) ≫
              eqToHom (leftIdealObj_range_gen K).symm =
            (eqToHom (leftIdealObj_range_gen I) ≫ f ≫
              eqToHom (leftIdealObj_range_gen J).symm) ≫
            (eqToHom (leftIdealObj_range_gen J) ≫ g ≫
              eqToHom (leftIdealObj_range_gen K).symm) := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [hassoc, leftIdealRightIdealHomEquiv_comp] }
  inverse :=
    { obj := fun J ↦
        have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
        leftIdealObj J.gen.kerᗮ
      map := fun {J K} g ↦
        have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
        have : FiniteDimensional 𝕜 K.gen.kerᗮ := finiteDimensional_ker_orthogonal K.gen
        (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm
          (eqToHom (rightIdealObj_ker_orth_gen J) ≫ g ≫
            eqToHom (rightIdealObj_ker_orth_gen K).symm)
      map_id := fun J ↦ by
        have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
        apply (leftIdealRightIdealHomEquiv J.gen.kerᗮ J.gen.kerᗮ).injective
        simp [leftIdealRightIdealHomEquiv_id]
      map_comp := fun {J K L} g h ↦ by
        have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
        have : FiniteDimensional 𝕜 K.gen.kerᗮ := finiteDimensional_ker_orthogonal K.gen
        have : FiniteDimensional 𝕜 L.gen.kerᗮ := finiteDimensional_ker_orthogonal L.gen
        apply (leftIdealRightIdealHomEquiv J.gen.kerᗮ L.gen.kerᗮ).injective
        rw [(leftIdealRightIdealHomEquiv J.gen.kerᗮ L.gen.kerᗮ).apply_symm_apply,
          leftIdealRightIdealHomEquiv_comp,
          (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).apply_symm_apply,
          (leftIdealRightIdealHomEquiv K.gen.kerᗮ L.gen.kerᗮ).apply_symm_apply]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  inv_obj_functor I := by
    let hI := (rightIdealObj I.gen.range).gen
    have : FiniteDimensional 𝕜 hI.kerᗮ := finiteDimensional_ker_orthogonal hI
    apply LeftIdealCat.ext
    rw [I.carrier_eq_gen]
    change leftPrincipalIdeal (projOp hI.kerᗮ) = leftPrincipalIdeal I.gen
    rw [leftPrincipalIdeal_eq_iff, projOp_range, rightIdealObj_gen_ker_orth]
  functor_obj_inv J := by
    have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
    have hkerJ : IsClosed (J.gen.ker : Set H) := J.gen.toOp.isClosed_ker
    have : CompleteSpace J.gen.ker := hkerJ.completeSpace_coe
    apply RightIdealCat.ext
    rw [J.carrier_eq_gen]
    change rightPrincipalIdeal (projOp (leftIdealObj J.gen.kerᗮ).gen.range) =
      rightPrincipalIdeal J.gen
    rw [rightPrincipalIdeal_eq_iff, projOp_ker, leftIdealObj_gen_range,
      Submodule.orthogonal_orthogonal]
  inv_map_functor {I J} f := by
    have : FiniteDimensional 𝕜 (rightIdealObj I.gen.range).gen.kerᗮ :=
      finiteDimensional_ker_orthogonal _
    have : FiniteDimensional 𝕜 (rightIdealObj J.gen.range).gen.kerᗮ :=
      finiteDimensional_ker_orthogonal _
    have hM : (rightIdealObj I.gen.range).gen.kerᗮ = I.gen.range :=
      rightIdealObj_gen_ker_orth I.gen.range
    have hN : (rightIdealObj J.gen.range).gen.kerᗮ = J.gen.range :=
      rightIdealObj_gen_ker_orth J.gen.range
    apply LeftIdealCat.Hom.ext_val
    intro x
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun]
    have houterL : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
        ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
    have houterR : ∀ {A B : RightIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
        ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
    rw [houterL _ _]
    let φ := eqToHom (leftIdealObj_range_gen I) ≫ f ≫ eqToHom (leftIdealObj_range_gen J).symm
    let y₂ : (leftIdealObj I.gen.range).carrier :=
      ⟨x.1, (leftIdealObj_range_gen I).symm ▸ x.2⟩
    let y₁ : (leftIdealObj (rightIdealObj I.gen.range).gen.kerᗮ).carrier :=
      (eqToHom (by
        apply LeftIdealCat.ext
        rw [I.carrier_eq_gen, leftIdealObj_carrier,
          leftPrincipalIdeal_eq_iff, projOp_range, hM]) :
        I ⟶ leftIdealObj (rightIdealObj I.gen.range).gen.kerᗮ).toFun x
    have hcongr := leftIdealRightIdealHomEquiv_symm_congr hM hN
      (eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj I.gen.range)) ≫
        leftIdealRightIdealHomEquiv I.gen.range J.gen.range φ ≫
        eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj J.gen.range)).symm)
      φ
      (fun z₁ z₂ hz ↦ by
        rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun, houterR _ _]
        have hz1 : ((eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj I.gen.range))).toFun z₁) =
            z₂ := Subtype.ext ((houterR _ z₁).trans hz)
        rw [hz1])
      y₁ y₂ (houterL _ x)
    change (((leftIdealRightIdealHomEquiv (rightIdealObj I.gen.range).gen.kerᗮ
      (rightIdealObj J.gen.range).gen.kerᗮ).symm
      (eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj I.gen.range)) ≫
        leftIdealRightIdealHomEquiv I.gen.range J.gen.range φ ≫
        eqToHom (rightIdealObj_ker_orth_gen (rightIdealObj J.gen.range)).symm)).toFun
      y₁).1 = (f.toFun x).1
    rw [hcongr]
    dsimp only [φ]
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, houterL _ _]
    have hy₂ : ((eqToHom (leftIdealObj_range_gen I)).toFun y₂) = x :=
      Subtype.ext (houterL _ _)
    rw [hy₂]
  functor_map_inv {J K} g := by
    have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
    have : FiniteDimensional 𝕜 K.gen.kerᗮ := finiteDimensional_ker_orthogonal K.gen
    have hkerJ : IsClosed (J.gen.ker : Set H) := J.gen.toOp.isClosed_ker
    have : CompleteSpace J.gen.ker := hkerJ.completeSpace_coe
    have hM : (leftIdealObj J.gen.kerᗮ).gen.range = J.gen.kerᗮ :=
      leftIdealObj_gen_range J.gen.kerᗮ
    have hN : (leftIdealObj K.gen.kerᗮ).gen.range = K.gen.kerᗮ :=
      leftIdealObj_gen_range K.gen.kerᗮ
    apply RightIdealCat.Hom.ext_val
    intro x
    rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun]
    have houterL : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
        ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
    have houterR : ∀ {A B : RightIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
        ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
    rw [houterR _ _]
    let ψ :=
      eqToHom (rightIdealObj_ker_orth_gen J) ≫ g ≫ eqToHom (rightIdealObj_ker_orth_gen K).symm
    let y₂ : (rightIdealObj J.gen.kerᗮ).carrier :=
      ⟨x.1, (rightIdealObj_ker_orth_gen J).symm ▸ x.2⟩
    let y₁ : (rightIdealObj (leftIdealObj J.gen.kerᗮ).gen.range).carrier :=
      (eqToHom (by
        apply RightIdealCat.ext
        rw [J.carrier_eq_gen]
        change rightPrincipalIdeal J.gen =
          rightPrincipalIdeal (projOp (leftIdealObj J.gen.kerᗮ).gen.range)
        rw [rightPrincipalIdeal_eq_iff, projOp_ker, hM, Submodule.orthogonal_orthogonal]) :
        J ⟶ rightIdealObj (leftIdealObj J.gen.kerᗮ).gen.range).toFun x
    have hcongr := leftIdealRightIdealHomEquiv_congr hM hN
      (eqToHom (leftIdealObj_range_gen (leftIdealObj J.gen.kerᗮ)) ≫
        (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm ψ ≫
        eqToHom (leftIdealObj_range_gen (leftIdealObj K.gen.kerᗮ)).symm)
      ψ
      (fun z₁ z₂ hz ↦ by
        rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, houterL _ _]
        have hz1 : ((eqToHom (leftIdealObj_range_gen (leftIdealObj J.gen.kerᗮ))).toFun z₁) =
            z₂ := Subtype.ext ((houterL _ z₁).trans hz)
        rw [hz1])
      y₁ y₂ (houterR _ x)
    change ((leftIdealRightIdealHomEquiv (leftIdealObj J.gen.kerᗮ).gen.range
      (leftIdealObj K.gen.kerᗮ).gen.range
      (eqToHom (leftIdealObj_range_gen (leftIdealObj J.gen.kerᗮ)) ≫
        (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm ψ ≫
        eqToHom (leftIdealObj_range_gen (leftIdealObj K.gen.kerᗮ)).symm)).toFun
      y₁).1 = (g.toFun x).1
    rw [hcongr]
    dsimp only [ψ]
    rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun, houterR _ _]
    have hy₂ : ((eqToHom (rightIdealObj_ker_orth_gen J)).toFun y₂) = x :=
      Subtype.ext (houterR _ _)
    rw [hy₂]
  isInclusionPreserving_functor :=
    { map_incl := fun {I J} h ↦ by
        have hsub : subLE (rightIdealObj I.gen.range) (rightIdealObj J.gen.range) := by
          apply rightIdeal_subLE_iff.mpr
          rw [← leftPrincipalIdeal_subset_iff, ← greenLLE_iff_leftPrincipalIdeal_subset,
            ← mem_leftPrincipalIdeal_iff, ← J.carrier_eq_gen]
          exact h I.genMem.2
        refine ⟨hsub, RightIdealCat.Hom.ext_val fun x ↦ ?_⟩
        rw [RightIdealCat.incl_toFun_coe, leftIdealRightIdealHomEquiv_apply_toFun_coe]
        have hsymm :
            ((leftIdealHomEquiv I.gen.range J.gen.range).symm
              (eqToHom (leftIdealObj_range_gen I) ≫ incl h ≫
                eqToHom (leftIdealObj_range_gen J).symm)).1 = projOp I.gen.range := by
          have h1 : leftIdealHomEquiv I.gen.range J.gen.range ⟨projOp I.gen.range, by
                rw [mem_subspaceHomOp_iff, projOp_ker, projOp_range]
                exact ⟨le_rfl, rightIdeal_subLE_iff.mp hsub⟩⟩ =
              eqToHom (leftIdealObj_range_gen I) ≫ incl h ≫
                eqToHom (leftIdealObj_range_gen J).symm := by
            apply LeftIdealCat.Hom.ext_val
            intro y
            have houter : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (z : A.carrier),
                ((eqToHom h).toFun z).1 = z.1 := fun h _ ↦ by cases h; rfl
            rw [leftIdealHomEquiv_apply_toFun_coe, LeftIdealCat.comp_toFun,
              LeftIdealCat.comp_toFun]
            have hstep1 :
                ((eqToHom (leftIdealObj_range_gen J).symm).toFun
                  ((incl h).toFun ((eqToHom (leftIdealObj_range_gen I)).toFun y))).1 =
                ((incl h).toFun ((eqToHom (leftIdealObj_range_gen I)).toFun y)).1 :=
              houter _ _
            rw [hstep1, LeftIdealCat.incl_toFun_coe, houter _ _]
            exact (mul_projOp_eq_self_iff y.1).mpr ((mem_leftIdealObj_iff _ y.1).mp y.2)
          have h2 := congrArg (fun φ ↦ ((leftIdealHomEquiv I.gen.range J.gen.range).symm φ).1) h1
          simpa only [(leftIdealHomEquiv I.gen.range J.gen.range).symm_apply_apply] using h2.symm
        rw [hsymm, star_projOp]
        exact (projOp_mul_eq_self_iff x.1).mpr ((mem_rightIdealObj_iff _ x.1).mp x.2) }
  isInclusionPreserving_inverse :=
    { map_incl := fun {J K} h ↦ by
        have : FiniteDimensional 𝕜 J.gen.kerᗮ := finiteDimensional_ker_orthogonal J.gen
        have : FiniteDimensional 𝕜 K.gen.kerᗮ := finiteDimensional_ker_orthogonal K.gen
        have hsub : subLE (leftIdealObj J.gen.kerᗮ) (leftIdealObj K.gen.kerᗮ) := by
          apply leftIdeal_subLE_iff.mpr
          apply Submodule.orthogonal_le
          rw [← rightPrincipalIdeal_subset_iff, ← greenRLE_iff_rightPrincipalIdeal_subset,
            ← mem_rightPrincipalIdeal_iff, ← K.carrier_eq_gen]
          exact h J.genMem.2
        refine ⟨hsub, LeftIdealCat.Hom.ext_val fun x ↦ ?_⟩
        rw [LeftIdealCat.incl_toFun_coe]
        have heq_f :
            (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm
              (eqToHom (rightIdealObj_ker_orth_gen J) ≫ incl h ≫
                eqToHom (rightIdealObj_ker_orth_gen K).symm) = incl hsub := by
          apply (leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).injective
          rw [(leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).apply_symm_apply]
          apply RightIdealCat.Hom.ext_val
          intro y
          have houter : ∀ {A B : RightIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (z : A.carrier),
              ((eqToHom h).toFun z).1 = z.1 := fun h _ ↦ by cases h; rfl
          rw [RightIdealCat.comp_toFun, RightIdealCat.comp_toFun]
          have hstep1 :
              ((eqToHom (rightIdealObj_ker_orth_gen K).symm).toFun
                ((incl h).toFun ((eqToHom (rightIdealObj_ker_orth_gen J)).toFun y))).1 =
              ((incl h).toFun ((eqToHom (rightIdealObj_ker_orth_gen J)).toFun y)).1 :=
            houter _ _
          rw [hstep1, RightIdealCat.incl_toFun_coe, houter _ _,
            leftIdealRightIdealHomEquiv_apply_toFun_coe]
          have hsymm : ((leftIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm (incl hsub)).1 =
              projOp J.gen.kerᗮ := by
            have h1 : leftIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ ⟨projOp J.gen.kerᗮ, by
                  rw [mem_subspaceHomOp_iff, projOp_ker, projOp_range]
                  exact ⟨le_rfl, leftIdeal_subLE_iff.mp hsub⟩⟩ = incl hsub := by
              apply LeftIdealCat.Hom.ext_val
              intro z
              rw [leftIdealHomEquiv_apply_toFun_coe, LeftIdealCat.incl_toFun_coe]
              exact (mul_projOp_eq_self_iff z.1).mpr ((mem_leftIdealObj_iff _ z.1).mp z.2)
            have h2 := congrArg (fun φ ↦ ((leftIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm φ).1) h1
            simpa only [(leftIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm_apply_apply] using h2.symm
          rw [hsymm, star_projOp]
          exact ((projOp_mul_eq_self_iff y.1).mpr ((mem_rightIdealObj_iff _ y.1).mp y.2)).symm
        change (((leftIdealRightIdealHomEquiv J.gen.kerᗮ K.gen.kerᗮ).symm
          (eqToHom (rightIdealObj_ker_orth_gen J) ≫ incl h ≫
            eqToHom (rightIdealObj_ker_orth_gen K).symm)).toFun x).1 = x.1
        rw [heq_f, LeftIdealCat.incl_toFun_coe] }

/-- **Theorem 4.3 (normal category isomorphism)**: $\mathscr{R}(\mathcal{S})$ is isomorphic to
$\mathscr{F}(H')$ as a normal category via $P_M \mathcal{S} \mapsto M'$, obtained by composing
$\mathscr{R}(\mathcal{S}) \cong \mathscr{L}(\mathcal{S}) \cong \mathscr{F}(H) \cong
\mathscr{F}(H')$. -/
@[nolint defsWithUnderscore] noncomputable def rightIdealNormalCatIsoDualFinDimSubspace :
    NormalCatIso (RightIdealCat (FiniteRankOp 𝕜 H)) (FinDimSubspace 𝕜 (HilbertDual 𝕜 H)) :=
  ((NormalCatIso.symm leftIdealNormalCatIsoRightIdeal).trans
    leftIdealNormalCatIsoFinDimSubspace).trans finDimSubspaceNormalCatIsoDual

/-- **Theorem 4.3 (`𝕜`-linear isometric hom-set isomorphism)**: For finite-dimensional subspaces
$M, N \le H$, $\mathscr{R}(\mathcal{S})(P_M \mathcal{S}, P_N \mathcal{S})$ is `𝕜`-linearly
isometrically isomorphic to $\mathscr{F}(H')(M', N')$ via the composition of the
conjugate-linear isometries in Theorems 4.4 and 4.2 with the `𝕜`-linear isometry in Theorem 4.1. -/
@[nolint defsWithUnderscore]
noncomputable def rightIdealDualFinDimSubspaceHomEquiv (M N : FinDimSubspace 𝕜 H) :
    (rightIdealObj M.carrier ⟶ rightIdealObj N.carrier) ≃ₗᵢ[𝕜]
      (rieszDualSubspace M ⟶ rieszDualSubspace N) where
  toFun ψ :=
    finDimSubspaceDualHomEquiv M N
      (leftIdealFinDimSubspaceHomEquiv M N
        ((leftIdealRightIdealHomEquiv M.carrier N.carrier).symm ψ))
  invFun φ :=
    leftIdealRightIdealHomEquiv M.carrier N.carrier
      ((leftIdealFinDimSubspaceHomEquiv M N).symm
        ((finDimSubspaceDualHomEquiv M N).symm φ))
  map_add' ψ₁ ψ₂ := by simp
  map_smul' c ψ := by
    rw [map_smulₛₗ, map_smul, map_smulₛₗ, starRingEnd_self_apply, RingHom.id_apply]
  left_inv ψ := by simp
  right_inv φ := by simp
  norm_map' ψ := by simp

end Theorems42To44

end Papers.arxiv_2310_19613

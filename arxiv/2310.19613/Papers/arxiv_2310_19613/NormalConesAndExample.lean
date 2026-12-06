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

public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import Papers.arxiv_2310_19613.DualityAndAdjointCategories

/-!
# Normal Cones of $\mathscr{F}(H)$, Regularity of Finite-Rank Operators, and Example 5.1

This module formalizes the first half of Section 5 of Romeo and Anju (`arXiv:2310.19613`):

1. **Semigroup $\mathcal{S}'$ of all finite-rank linear operators** (`UnboundedFiniteRankOp`):
   linear operators $T : H \to_𝕜 H$ (not necessarily bounded) with finite-dimensional range,
   equipped with diagrammatic composition $(T_1 T_2)(x) = T_2(T_1(x))$, and the canonical
   semigroup embedding $\mathcal{S} \hookrightarrow \mathcal{S}'$
   (`FiniteRankOp.toUnbounded`).
2. **Theorem 5.1 (normal cone semigroup isomorphism)**: The cone semigroup
   $T\mathscr{F}(H)$ of all normal cones in $\mathscr{F}(H)$ is isomorphic to $\mathcal{S}'$ via
   $T \mapsto \gamma^T$ where $\gamma^T(M) = T|_M : M \to R(T)$, with inverse constructed from a
   Hamel basis $\mathscr{B}$ of $H$ via $T(b) = \gamma(\langle b \rangle)(b)$
   (`coneOfUnboundedFiniteRankOp`, `unboundedFiniteRankMulEquivCone`).
3. **Corollary 5.1 (regularity of $\mathcal{S}'$)**: Since $T\mathscr{F}(H)$ is a regular
   semigroup, $\mathcal{S}'$ is a regular semigroup (`isRegularSemigroup_unboundedFiniteRankOp`).
4. **Example 5.1 (unbounded finite-rank operator and normal cones on $\ell^2$)**: On
   $H = \ell^2(\mathbb{N}, \mathbf{K})$, extending $e_n \mapsto (n + 1)e_0$ from
   $\mathrm{span}\{e_n : n \in \mathbb{N}\}$ to $\ell^2(\mathbb{N}, \mathbf{K})$ by projecting
   along a direct-sum complement produces an unbounded rank-1 linear operator $T \in \mathcal{S}'$
   together with normal cones $\gamma^T$ in $\mathscr{F}(H)$, $\rho^T$ in
   $\mathscr{L}(\mathcal{S})$, and $\lambda^T$ in $\mathscr{R}(\mathcal{S})$
   (`example51UnboundedOp`, `example51UnboundedOp_not_bounded`, `example51NormalCones`).

## Main declarations

- `Papers.arxiv_2310_19613.UnboundedFiniteRankOp`
- `Papers.arxiv_2310_19613.coneOfUnboundedFiniteRankOp`
- `Papers.arxiv_2310_19613.unboundedFiniteRankMulEquivCone`
- `Papers.arxiv_2310_19613.isRegularSemigroup_unboundedFiniteRankOp`
- `Papers.arxiv_2310_19613.example51UnboundedOp`
- `Papers.arxiv_2310_19613.example51UnboundedOp_not_bounded`
- `Papers.arxiv_2310_19613.example51NormalCones`

## Source correspondence

- `main.tex` (Section 5, lines 348–389):
  - Theorem 5.1 (lines 350–371): `UnboundedFiniteRankOp`,
    `coneOfUnboundedFiniteRankOp`, `unboundedFiniteRankMulEquivCone`
  - Corollary 5.1 (lines 372–375): `isRegularSemigroup_unboundedFiniteRankOp`
  - Example 5.1 (lines 376–389): `example51UnboundedOp`,
    `example51UnboundedOp_not_bounded`, `example51NormalCones`
-/

public section

namespace Papers.arxiv_2310_19613

open CategoryTheory Semigroup ContinuousLinearMap

section UnboundedFiniteRankSemigroup

variable (𝕜 H : Type*) [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H]

/-- The semigroup $\mathcal{S}'$ of all finite-rank linear operators $T : H \to_𝕜 H$ (not
necessarily continuous). -/
@[ext]
structure UnboundedFiniteRankOp where
  /-- The underlying `𝕜`-linear endomorphism of $H$. -/
  toLinearMap : H →ₗ[𝕜] H
  /-- Proof that `toLinearMap` has finite-dimensional range. -/
  hasFiniteRange : toLinearMap.HasFiniteRange

attribute [nolint defsWithUnderscore] UnboundedFiniteRankOp.toLinearMap

variable {𝕜 H}

@[nolint defsWithUnderscore]
instance instSemigroupUnboundedFiniteRankOp : Semigroup (UnboundedFiniteRankOp 𝕜 H) where
  mul T₁ T₂ :=
    { toLinearMap := T₂.toLinearMap.comp T₁.toLinearMap
      hasFiniteRange := LinearMap.hasFiniteRange_iff_range.mpr
        (LinearMap.range_comp T₁.toLinearMap T₂.toLinearMap ▸
          (LinearMap.hasFiniteRange_iff_range.mp T₁.hasFiniteRange).map T₂.toLinearMap) }
  mul_assoc _ _ _ := UnboundedFiniteRankOp.ext (LinearMap.ext fun _ ↦ rfl)

@[simp, grind =]
theorem UnboundedFiniteRankOp.mul_apply (T₁ T₂ : UnboundedFiniteRankOp 𝕜 H) (x : H) :
    (T₁ * T₂).toLinearMap x = T₂.toLinearMap (T₁.toLinearMap x) := rfl

end UnboundedFiniteRankSemigroup

section Theorem51AndCorollary51

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Forget continuity to embed a bounded finite-rank operator $T \in \mathcal{S}$ into the
semigroup $\mathcal{S}'$ of all finite-rank linear operators. -/
@[expose, nolint defsWithUnderscore]
def FiniteRankOp.toUnbounded (T : FiniteRankOp 𝕜 H) : UnboundedFiniteRankOp 𝕜 H :=
  ⟨(T.toOp : H →ₗ[𝕜] H), T.hasFiniteRange⟩

@[simp, grind =]
theorem FiniteRankOp.toUnbounded_apply (T : FiniteRankOp 𝕜 H) (x : H) :
    T.toUnbounded.toLinearMap x = T.toOp x := rfl

theorem FiniteRankOp.toUnbounded_mul (T₁ T₂ : FiniteRankOp 𝕜 H) :
    (T₁ * T₂).toUnbounded = T₁.toUnbounded * T₂.toUnbounded :=
  UnboundedFiniteRankOp.ext (LinearMap.ext fun _ ↦ rfl)

theorem FiniteRankOp.toUnbounded_injective :
    Function.Injective (FiniteRankOp.toUnbounded (𝕜 := 𝕜) (H := H)) := by
  intro T₁ T₂ h
  apply FiniteRankOp.ext
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun (congrArg UnboundedFiniteRankOp.toLinearMap h) x

/-- The range $R(T)$ of a finite-rank linear operator $T \in \mathcal{S}'$ as an object of
$\mathscr{F}(H)$. -/
@[expose, nolint defsWithUnderscore]
def UnboundedFiniteRankOp.range (T : UnboundedFiniteRankOp 𝕜 H) :
    FinDimSubspace 𝕜 H :=
  ⟨LinearMap.range T.toLinearMap,
    Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp T.hasFiniteRange)⟩

@[simp, grind =]
theorem UnboundedFiniteRankOp.carrier_range (T : UnboundedFiniteRankOp 𝕜 H) :
    T.range.carrier = LinearMap.range T.toLinearMap := rfl

/-- The normal cone $\gamma^T$ in $\mathscr{F}(H)$ associated to a finite-rank linear operator
$T \in \mathcal{S}'$, defined by $\gamma^T(M) = T|_M : M \to R(T)$ with vertex $R(T)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coneOfUnboundedFiniteRankOp (T : UnboundedFiniteRankOp 𝕜 H) :
    Cone (FinDimSubspace 𝕜 H) where
  vertex := T.range
  app M :=
    { toFun := fun m ↦ ⟨T.toLinearMap m.1, ⟨m.1, rfl⟩⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (map_add T.toLinearMap m₁.1 m₂.1)
      map_smul' := fun c m ↦ Subtype.ext (map_smul T.toLinearMap c m.1) }
  naturality' _ := LinearMap.ext fun _ ↦ rfl
  exists_isIso' := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker T.toLinearMap)
    let f : C →ₗ[𝕜] T.range.carrier := T.toLinearMap.rangeRestrict.comp C.subtype
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro c hc
        rw [LinearMap.mem_ker, Subtype.ext_iff] at hc
        have hker : (c : H) ∈ LinearMap.ker T.toLinearMap ⊓ C := ⟨hc, c.2⟩
        rw [hC.inf_eq_bot] at hker
        exact Subtype.ext hker
      · rintro ⟨_, x, rfl⟩
        have hx : x ∈ LinearMap.ker T.toLinearMap ⊔ C := by
          rw [hC.sup_eq_top]
          trivial
        rcases Submodule.mem_sup.mp hx with ⟨k, hk, c, hc, rfl⟩
        refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
        change T.toLinearMap c = T.toLinearMap (k + c)
        rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
    let e : C ≃ₗ[𝕜] T.range.carrier := LinearEquiv.ofBijective f hbij
    have _ : FiniteDimensional 𝕜 C := LinearEquiv.finiteDimensional e.symm
    refine ⟨⟨C, inferInstance⟩, IsIso.mk ⟨e.symm.toLinearMap, ?_, ?_⟩⟩
    · apply LinearMap.ext
      intro c
      exact e.symm_apply_apply c
    · apply LinearMap.ext
      intro y
      exact e.apply_symm_apply y

private theorem eqToHom_apply_coe {M N : FinDimSubspace 𝕜 H} (h : M = N) (m : M.carrier) :
    (FinDimSubspace.lin (eqToHom h) m : H) = m.1 := by
  subst h
  rfl

private theorem surjective_lin_of_epi {M N : FinDimSubspace 𝕜 H} (g : M ⟶ N) [Epi g] :
    Function.Surjective (FinDimSubspace.lin g) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  let K : Submodule 𝕜 N.carrier := LinearMap.range (FinDimSubspace.lin g)
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  let p : N ⟶ N := L.subtype.comp (Submodule.projectionOnto L K hKL.symm)
  have hgp : g ≫ p = g ≫ (0 : N ⟶ N) := by
    apply LinearMap.ext
    intro m
    have hmem : FinDimSubspace.lin g m ∈ K := ⟨m, rfl⟩
    have hproj : Submodule.projectionOnto L K hKL.symm (FinDimSubspace.lin g m) = 0 :=
      Submodule.projectionOnto_apply_right hKL.symm ⟨_, hmem⟩
    exact congrArg L.subtype hproj
  have hp0 : p = 0 := (cancel_epi g).mp hgp
  have hpz : FinDimSubspace.lin p z = 0 := congrArg (fun φ ↦ FinDimSubspace.lin φ z) hp0
  have hpz' : (Submodule.projectionOnto L K hKL.symm z : N.carrier) = 0 := hpz
  have hprojz : Submodule.projectionOnto L K hKL.symm z = 0 := Subtype.ext hpz'
  have hz_sup : z ∈ K ⊔ L := by
    rw [hKL.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hz_sup with ⟨k, hk, l, hl, rfl⟩
  have hpk : Submodule.projectionOnto L K hKL.symm k = 0 :=
    Submodule.projectionOnto_apply_right hKL.symm ⟨k, hk⟩
  have hpl : Submodule.projectionOnto L K hKL.symm l = ⟨l, hl⟩ :=
    Submodule.projectionOnto_apply_left hKL.symm ⟨l, hl⟩
  rw [map_add, hpk, hpl, zero_add] at hprojz
  have hl0 : l = 0 := congrArg Subtype.val hprojz
  rw [hl0, add_zero]
  exact hk

@[simp, grind =]
theorem coneOfUnboundedFiniteRankOp_vertex (T : UnboundedFiniteRankOp 𝕜 H) :
    (coneOfUnboundedFiniteRankOp T).vertex = T.range := rfl

@[grind =]
theorem coneOfUnboundedFiniteRankOp_app_coe (T : UnboundedFiniteRankOp 𝕜 H)
    (M : FinDimSubspace 𝕜 H) (m : M.carrier) :
    (FinDimSubspace.lin ((coneOfUnboundedFiniteRankOp T).app M) m : H) = T.toLinearMap m.1 := rfl

/-- Multiplicativity $\gamma^{T_1} \cdot \gamma^{T_2} = \gamma^{T_1 T_2}$ in Theorem 5.1. -/
theorem coneOfUnboundedFiniteRankOp_mul (T₁ T₂ : UnboundedFiniteRankOp 𝕜 H) :
    coneOfUnboundedFiniteRankOp T₁ * coneOfUnboundedFiniteRankOp T₂ =
      coneOfUnboundedFiniteRankOp (T₁ * T₂) := by
  set γ₁ := coneOfUnboundedFiniteRankOp T₁
  set γ₂ := coneOfUnboundedFiniteRankOp T₂
  set f : γ₁.vertex ⟶ γ₂.vertex := γ₂.app γ₁.vertex
  have hepi_coe : ∀ y : γ₁.vertex.carrier,
      (FinDimSubspace.lin (epiPart f) y : H) = T₂.toLinearMap y.1 := by
    intro y
    have hfac : epiPart f ≫ incl (im_subLE f) = f := epiPart_comp_incl f
    have h1 := congrArg (fun φ ↦ (FinDimSubspace.lin φ y : H)) hfac
    rw [FinDimSubspace.comp_apply, FinDimSubspace.incl_apply_coe] at h1
    exact h1
  have hv_carrier : (im f).carrier = (T₁ * T₂).range.carrier := by
    apply le_antisymm
    · intro z hz
      have hsurj : Function.Surjective (FinDimSubspace.lin (epiPart f)) :=
        surjective_lin_of_epi (epiPart f)
      obtain ⟨y, hy⟩ := hsurj ⟨z, hz⟩
      obtain ⟨x, hx⟩ := y.2
      refine ⟨x, ?_⟩
      have hz_eq : z = (FinDimSubspace.lin (epiPart f) y : H) := congrArg Subtype.val hy.symm
      rw [hz_eq, hepi_coe, UnboundedFiniteRankOp.mul_apply, hx]
    · rintro _ ⟨x, rfl⟩
      let y : γ₁.vertex.carrier := ⟨T₁.toLinearMap x, ⟨x, rfl⟩⟩
      have hmem : (FinDimSubspace.lin (epiPart f) y : H) ∈ (im f).carrier :=
        (FinDimSubspace.lin (epiPart f) y).2
      rw [hepi_coe y] at hmem
      exact hmem
  have hv : (γ₁ * γ₂).vertex = (coneOfUnboundedFiniteRankOp (T₁ * T₂)).vertex :=
    FinDimSubspace.ext hv_carrier
  refine Cone.ext_of_vertex_eq hv fun M ↦ LinearMap.ext fun m ↦ Subtype.ext ?_
  rw [FinDimSubspace.comp_apply, eqToHom_apply_coe hv, cone_mul_app]
  exact (hepi_coe (FinDimSubspace.lin (γ₁.app M) m)).trans
    (congrArg T₂.toLinearMap (coneOfUnboundedFiniteRankOp_app_coe T₁ M m))

/-- Recover the finite-rank linear operator $T_\gamma \in \mathcal{S}'$ from a normal cone
$\gamma \in T\mathscr{F}(H)$ by $T_\gamma(b) = \gamma(\langle b \rangle)(b)$ on a Hamel basis
$\mathscr{B}$ of $H$. -/
@[nolint defsWithUnderscore]
noncomputable def unboundedFiniteRankOpOfCone (γ : Cone (FinDimSubspace 𝕜 H)) :
    UnboundedFiniteRankOp 𝕜 H :=
  let b := Module.Free.chooseBasis 𝕜 H
  let spanB : Module.Free.ChooseBasisIndex 𝕜 H → FinDimSubspace 𝕜 H :=
    fun i ↦ ⟨Submodule.span 𝕜 {b i}, inferInstance⟩
  let T : H →ₗ[𝕜] H :=
    b.constr 𝕜 fun i ↦
      (FinDimSubspace.lin (γ.app (spanB i)) ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H)
  have hdom : ∀ (M : FinDimSubspace 𝕜 H) (m : M.carrier),
      (FinDimSubspace.lin (γ.app M) m : H) = T m.1 := by
    intro M m
    have _ : FiniteDimensional 𝕜 M.carrier := M.finiteDimensional
    let s : Finset (Module.Free.ChooseBasisIndex 𝕜 H) := (b.repr m.1).support
    have _ : FiniteDimensional 𝕜
        (Submodule.span 𝕜 (b '' (s : Set (Module.Free.ChooseBasisIndex 𝕜 H)))) :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image b)
    let U : FinDimSubspace 𝕜 H :=
      ⟨M.carrier ⊔ Submodule.span 𝕜 (b '' (s : Set (Module.Free.ChooseBasisIndex 𝕜 H))),
        inferInstance⟩
    have hMU : subLE M U := le_sup_left
    have hbiU : ∀ i ∈ s, b i ∈ U.carrier := fun i hi ↦
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hspanU : ∀ i ∈ s, subLE (spanB i) U := fun i hi ↦
      (Submodule.span_singleton_le_iff_mem (b i) U.carrier).mpr (hbiU i hi)
    have hmU : m.1 ∈ U.carrier := hMU m.2
    have hU_basis : ∀ i (hi : i ∈ s),
        (FinDimSubspace.lin (γ.app U) ⟨b i, hbiU i hi⟩ : H) = T (b i) := by
      intro i hi
      have hnat := congrArg (fun φ ↦
        (FinDimSubspace.lin φ ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H))
        (γ.naturality (hspanU i hi))
      have hTb : T (b i) =
          (FinDimSubspace.lin (γ.app (spanB i))
            ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H) :=
        b.constr_basis 𝕜 _ i
      rw [FinDimSubspace.comp_apply] at hnat
      change (FinDimSubspace.lin (γ.app U) ⟨b i, hbiU i hi⟩ : H) =
        (FinDimSubspace.lin (γ.app (spanB i)) ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H)
        at hnat
      rw [hTb]
      exact hnat
    have hrep : Finset.sum s (fun i ↦ b.repr m.1 i • b i) = m.1 := by
      change (b.repr m.1).sum (fun i c ↦ c • b i) = m.1
      rw [← Finsupp.linearCombination_apply]
      exact b.linearCombination_repr m.1
    have hsum_eq : (⟨m.1, hmU⟩ : U.carrier) =
        Finset.sum s.attach fun i ↦ b.repr m.1 i.1 • (⟨b i.1, hbiU i.1 i.2⟩ : U.carrier) := by
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach s (fun j ↦ b.repr m.1 j • b j)]
      exact hrep.symm
    have hU_m : (FinDimSubspace.lin (γ.app U) ⟨m.1, hmU⟩ : H) = T m.1 := by
      calc (FinDimSubspace.lin (γ.app U) ⟨m.1, hmU⟩ : H)
          = (FinDimSubspace.lin (γ.app U)
              (Finset.sum s.attach fun i ↦ b.repr m.1 i.1 • (⟨b i.1, hbiU i.1 i.2⟩ : U.carrier)) :
              H) := by rw [hsum_eq]
        _ = Finset.sum s.attach fun i ↦
              b.repr m.1 i.1 • (FinDimSubspace.lin (γ.app U) ⟨b i.1, hbiU i.1 i.2⟩ : H) := by
              rw [map_sum (FinDimSubspace.lin (γ.app U)) _ s.attach]
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, Submodule.coe_smul]
        _ = Finset.sum s.attach fun i ↦ b.repr m.1 i.1 • T (b i.1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hU_basis i.1 i.2]
        _ = Finset.sum s fun i ↦ b.repr m.1 i • T (b i) :=
              Finset.sum_attach s (fun j ↦ b.repr m.1 j • T (b j))
        _ = T (Finset.sum s fun i ↦ b.repr m.1 i • b i) := by
              rw [map_sum T _ s]
              refine Finset.sum_congr rfl fun i _ ↦ (map_smul T _ _).symm
        _ = T m.1 := by rw [hrep]
    have hnatM := congrArg (fun φ ↦ (FinDimSubspace.lin φ m : H)) (γ.naturality hMU)
    rw [FinDimSubspace.comp_apply] at hnatM
    have hm_eq : FinDimSubspace.lin (incl hMU) m = ⟨m.1, hmU⟩ := Subtype.ext rfl
    rw [hm_eq, hU_m] at hnatM
    exact hnatM.symm
  have hrng : LinearMap.range T = γ.vertex.carrier := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let M : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {x}, inferInstance⟩
      rw [← hdom M ⟨x, Submodule.mem_span_singleton_self x⟩]
      exact (FinDimSubspace.lin (γ.app M) ⟨x, Submodule.mem_span_singleton_self x⟩).2
    · intro y hy
      obtain ⟨M₀, hM₀⟩ := γ.exists_isIso
      let m : M₀.carrier := FinDimSubspace.lin (inv (γ.app M₀)) ⟨y, hy⟩
      refine ⟨m.1, ?_⟩
      have hm : (FinDimSubspace.lin (γ.app M₀) m : H) = y := by
        have hcomp : FinDimSubspace.lin (inv (γ.app M₀) ≫ γ.app M₀) ⟨y, hy⟩ =
            FinDimSubspace.lin (𝟙 _) ⟨y, hy⟩ := by rw [IsIso.inv_hom_id]
        exact congrArg Subtype.val hcomp
      rw [← hdom M₀ m, hm]
  have hfin : T.HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, hrng]
    exact Module.Finite.iff_fg.mp γ.vertex.finiteDimensional
  ⟨T, hfin⟩

theorem coneOfUnboundedFiniteRankOp_ofCone (γ : Cone (FinDimSubspace 𝕜 H)) :
    coneOfUnboundedFiniteRankOp (unboundedFiniteRankOpOfCone γ) = γ := by
  let b := Module.Free.chooseBasis 𝕜 H
  let spanB : Module.Free.ChooseBasisIndex 𝕜 H → FinDimSubspace 𝕜 H :=
    fun i ↦ ⟨Submodule.span 𝕜 {b i}, inferInstance⟩
  have hdom : ∀ (M : FinDimSubspace 𝕜 H) (m : M.carrier),
      (FinDimSubspace.lin (γ.app M) m : H) = (unboundedFiniteRankOpOfCone γ).toLinearMap m.1 := by
    intro M m
    have _ : FiniteDimensional 𝕜 M.carrier := M.finiteDimensional
    let s : Finset (Module.Free.ChooseBasisIndex 𝕜 H) := (b.repr m.1).support
    have _ : FiniteDimensional 𝕜
        (Submodule.span 𝕜 (b '' (s : Set (Module.Free.ChooseBasisIndex 𝕜 H)))) :=
      FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image b)
    let U : FinDimSubspace 𝕜 H :=
      ⟨M.carrier ⊔ Submodule.span 𝕜 (b '' (s : Set (Module.Free.ChooseBasisIndex 𝕜 H))),
        inferInstance⟩
    have hMU : subLE M U := le_sup_left
    have hbiU : ∀ i ∈ s, b i ∈ U.carrier := fun i hi ↦
      Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hspanU : ∀ i ∈ s, subLE (spanB i) U := fun i hi ↦
      (Submodule.span_singleton_le_iff_mem (b i) U.carrier).mpr (hbiU i hi)
    have hmU : m.1 ∈ U.carrier := hMU m.2
    have hU_basis : ∀ i (hi : i ∈ s),
        (FinDimSubspace.lin (γ.app U) ⟨b i, hbiU i hi⟩ : H) =
          (unboundedFiniteRankOpOfCone γ).toLinearMap (b i) := by
      intro i hi
      have hnat := congrArg (fun φ ↦
        (FinDimSubspace.lin φ ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H))
        (γ.naturality (hspanU i hi))
      have hTb : (unboundedFiniteRankOpOfCone γ).toLinearMap (b i) =
          (FinDimSubspace.lin (γ.app (spanB i))
            ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H) :=
        b.constr_basis 𝕜 _ i
      rw [FinDimSubspace.comp_apply] at hnat
      change (FinDimSubspace.lin (γ.app U) ⟨b i, hbiU i hi⟩ : H) =
        (FinDimSubspace.lin (γ.app (spanB i)) ⟨b i, Submodule.mem_span_singleton_self (b i)⟩ : H)
        at hnat
      rw [hTb]
      exact hnat
    have hrep : Finset.sum s (fun i ↦ b.repr m.1 i • b i) = m.1 := by
      change (b.repr m.1).sum (fun i c ↦ c • b i) = m.1
      rw [← Finsupp.linearCombination_apply]
      exact b.linearCombination_repr m.1
    have hsum_eq : (⟨m.1, hmU⟩ : U.carrier) =
        Finset.sum s.attach fun i ↦ b.repr m.1 i.1 • (⟨b i.1, hbiU i.1 i.2⟩ : U.carrier) := by
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach s (fun j ↦ b.repr m.1 j • b j)]
      exact hrep.symm
    have hU_m : (FinDimSubspace.lin (γ.app U) ⟨m.1, hmU⟩ : H) =
        (unboundedFiniteRankOpOfCone γ).toLinearMap m.1 := by
      calc (FinDimSubspace.lin (γ.app U) ⟨m.1, hmU⟩ : H)
          = (FinDimSubspace.lin (γ.app U)
              (Finset.sum s.attach fun i ↦ b.repr m.1 i.1 • (⟨b i.1, hbiU i.1 i.2⟩ : U.carrier)) :
              H) := by rw [hsum_eq]
        _ = Finset.sum s.attach fun i ↦
              b.repr m.1 i.1 • (FinDimSubspace.lin (γ.app U) ⟨b i.1, hbiU i.1 i.2⟩ : H) := by
              rw [map_sum (FinDimSubspace.lin (γ.app U)) _ s.attach]
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, Submodule.coe_smul]
        _ = Finset.sum s.attach fun i ↦
              b.repr m.1 i.1 • (unboundedFiniteRankOpOfCone γ).toLinearMap (b i.1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hU_basis i.1 i.2]
        _ = Finset.sum s fun i ↦
              b.repr m.1 i • (unboundedFiniteRankOpOfCone γ).toLinearMap (b i) :=
              Finset.sum_attach s
                (fun j ↦ b.repr m.1 j • (unboundedFiniteRankOpOfCone γ).toLinearMap (b j))
        _ = (unboundedFiniteRankOpOfCone γ).toLinearMap
              (Finset.sum s fun i ↦ b.repr m.1 i • b i) := by
              rw [map_sum (unboundedFiniteRankOpOfCone γ).toLinearMap _ s]
              refine Finset.sum_congr rfl fun i _ ↦
                (map_smul (unboundedFiniteRankOpOfCone γ).toLinearMap _ _).symm
        _ = (unboundedFiniteRankOpOfCone γ).toLinearMap m.1 := by rw [hrep]
    have hnatM := congrArg (fun φ ↦ (FinDimSubspace.lin φ m : H)) (γ.naturality hMU)
    rw [FinDimSubspace.comp_apply] at hnatM
    have hm_eq : FinDimSubspace.lin (incl hMU) m = ⟨m.1, hmU⟩ := Subtype.ext rfl
    rw [hm_eq, hU_m] at hnatM
    exact hnatM.symm
  have hv_carrier : (unboundedFiniteRankOpOfCone γ).range.carrier = γ.vertex.carrier := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      let M : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {x}, inferInstance⟩
      rw [← hdom M ⟨x, Submodule.mem_span_singleton_self x⟩]
      exact (FinDimSubspace.lin (γ.app M) ⟨x, Submodule.mem_span_singleton_self x⟩).2
    · intro y hy
      obtain ⟨M₀, hM₀⟩ := γ.exists_isIso
      let m : M₀.carrier := FinDimSubspace.lin (inv (γ.app M₀)) ⟨y, hy⟩
      refine ⟨m.1, ?_⟩
      have hm : (FinDimSubspace.lin (γ.app M₀) m : H) = y := by
        have hcomp : FinDimSubspace.lin (inv (γ.app M₀) ≫ γ.app M₀) ⟨y, hy⟩ =
            FinDimSubspace.lin (𝟙 _) ⟨y, hy⟩ := by rw [IsIso.inv_hom_id]
        exact congrArg Subtype.val hcomp
      rw [← hdom M₀ m, hm]
  have hv : (coneOfUnboundedFiniteRankOp (unboundedFiniteRankOpOfCone γ)).vertex = γ.vertex :=
    FinDimSubspace.ext hv_carrier
  refine Cone.ext_of_vertex_eq hv fun M ↦ LinearMap.ext fun m ↦ Subtype.ext ?_
  rw [FinDimSubspace.comp_apply, eqToHom_apply_coe hv, coneOfUnboundedFiniteRankOp_app_coe]
  exact (hdom M m).symm

theorem coneOfUnboundedFiniteRankOp_injective :
    Function.Injective (coneOfUnboundedFiniteRankOp (𝕜 := 𝕜) (H := H)) := by
  intro T₁ T₂ h
  let b := Module.Free.chooseBasis 𝕜 H
  apply UnboundedFiniteRankOp.ext
  apply b.ext
  intro i
  let spanB : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {b i}, inferInstance⟩
  let bi : spanB.carrier := ⟨b i, Submodule.mem_span_singleton_self (b i)⟩
  have h1 := congrArg (fun γ : Cone (FinDimSubspace 𝕜 H) ↦
    (FinDimSubspace.lin (γ.app spanB) bi : H)) h
  simpa only [coneOfUnboundedFiniteRankOp_app_coe] using h1

/-- **Theorem 5.1 (semigroup isomorphism $T\mathscr{F}(H) \cong \mathcal{S}'$)**:
The semigroup $\mathcal{S}'$ of all finite-rank linear operators on $H$ is isomorphic to the cone
semigroup $T\mathscr{F}(H)$ of all normal cones in $\mathscr{F}(H)$ via $T \mapsto \gamma^T$. -/
@[nolint defsWithUnderscore]
noncomputable def unboundedFiniteRankMulEquivCone :
    UnboundedFiniteRankOp 𝕜 H ≃* Cone (FinDimSubspace 𝕜 H) where
  toFun := coneOfUnboundedFiniteRankOp
  invFun := unboundedFiniteRankOpOfCone
  left_inv _ := coneOfUnboundedFiniteRankOp_injective (coneOfUnboundedFiniteRankOp_ofCone _)
  right_inv := coneOfUnboundedFiniteRankOp_ofCone
  map_mul' T₁ T₂ := (coneOfUnboundedFiniteRankOp_mul T₁ T₂).symm

/-- **Corollary 5.1**: The semigroup $\mathcal{S}'$ of all finite-rank linear operators on $H$ is
a regular semigroup, obtained from Theorem 5.1 and regularity of the cone semigroup
$T\mathscr{F}(H)$. -/
theorem isRegularSemigroup_unboundedFiniteRankOp :
    IsRegularSemigroup (UnboundedFiniteRankOp 𝕜 H) := by
  refine ⟨fun T ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := isRegular_cone (unboundedFiniteRankMulEquivCone T)
  refine ⟨unboundedFiniteRankMulEquivCone.symm γ, unboundedFiniteRankMulEquivCone.injective ?_⟩
  rw [map_mul, map_mul, unboundedFiniteRankMulEquivCone.apply_symm_apply]
  exact hγ

end Theorem51AndCorollary51

section Example51

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Standard unit basis vectors $e_n \in \ell^2(\mathbb{N}, \mathbf{K})$ ($n \in \mathbb{N}$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def l2BasisVec (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single 2 n 1

@[simp]
theorem l2BasisVec_apply (n m : ℕ) :
    (l2BasisVec 𝕜 n) m = Pi.single (M := fun _ : ℕ ↦ 𝕜) n (1 : 𝕜) m := by
  simp [l2BasisVec]

@[simp]
theorem norm_l2BasisVec (n : ℕ) :
    ‖l2BasisVec 𝕜 n‖ = 1 := by
  simp [l2BasisVec, lp.norm_single]

theorem linearIndependent_l2BasisVec :
    LinearIndependent 𝕜 (l2BasisVec 𝕜) := by
  rw [linearIndependent_iff]
  intro g hg
  ext n
  have h0 : (Finsupp.linearCombination 𝕜 (l2BasisVec 𝕜) g) n =
      (0 : lp (fun _ : ℕ ↦ 𝕜) 2) n :=
    congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f n) hg
  rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at h0
  by_cases hn : n ∈ g.support
  · have hsum : (∑ x ∈ g.support, (g x • l2BasisVec 𝕜 x) n) = g n := by
      rw [Finset.sum_eq_single n]
      · simp [l2BasisVec]
      · intro b _ hbn
        rw [lp.coeFn_smul, Pi.smul_apply, l2BasisVec, lp.single_apply,
          Pi.single_eq_of_ne hbn.symm, smul_zero]
      · intro hnot
        exact absurd hn hnot
    rw [hsum] at h0
    exact h0
  · exact Finsupp.notMem_support_iff.mp hn

/-- **Example 5.1 (unbounded rank-1 operator on $\ell^2(\mathbb{N}, \mathbf{K})$)**: Extending
$e_n \mapsto (n + 1) e_0$ from the span of $\{e_n\}_{n \in \mathbb{N}}$ and $0$ on a complement
produces a rank-1 linear operator $T \in \mathcal{S}'$ that is unbounded. -/
@[nolint defsWithUnderscore]
noncomputable def example51UnboundedOp :
    UnboundedFiniteRankOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  let hli := linearIndependent_l2BasisVec 𝕜
  let S₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 (Set.range (l2BasisVec 𝕜))
  let b₀ : Module.Basis ℕ 𝕜 S₀ := Module.Basis.span hli
  let hC := Classical.choose_spec (Submodule.exists_isCompl S₀)
  let proj : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] S₀ :=
    Submodule.projectionOnto S₀ (Classical.choose (Submodule.exists_isCompl S₀)) hC
  let T : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    (b₀.constr 𝕜 fun n ↦ ((n + 1 : 𝕜) • l2BasisVec 𝕜 0)).comp proj
  have hrng : LinearMap.range T ≤ Submodule.span 𝕜 {l2BasisVec 𝕜 0} := by
    rintro _ ⟨x, rfl⟩
    let y : S₀ := proj x
    have hrep : Finset.sum (b₀.repr y).support (fun n ↦ b₀.repr y n • b₀ n) = y := by
      change (b₀.repr y).sum (fun n c ↦ c • b₀ n) = y
      rw [← Finsupp.linearCombination_apply]
      exact b₀.linearCombination_repr y
    change b₀.constr 𝕜 (fun n ↦ ((n + 1 : 𝕜) • l2BasisVec 𝕜 0)) y ∈
      Submodule.span 𝕜 {l2BasisVec 𝕜 0}
    rw [← hrep, map_sum (b₀.constr 𝕜 _) _ (b₀.repr y).support]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [map_smul, b₀.constr_basis 𝕜 _ n]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hfin : T.HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hrng)
  ⟨T, hfin⟩

theorem example51UnboundedOp_apply_basis (n : ℕ) :
    (example51UnboundedOp 𝕜).toLinearMap (l2BasisVec 𝕜 n) =
      ((n + 1 : 𝕜) • l2BasisVec 𝕜 0) := by
  let hli := linearIndependent_l2BasisVec 𝕜
  let S₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 (Set.range (l2BasisVec 𝕜))
  let b₀ : Module.Basis ℕ 𝕜 S₀ := Module.Basis.span hli
  let hC := Classical.choose_spec (Submodule.exists_isCompl S₀)
  have hb₀ : (b₀ n : lp (fun _ : ℕ ↦ 𝕜) 2) = l2BasisVec 𝕜 n :=
    congrArg Subtype.val (Module.Basis.span_apply hli n)
  have hproj : Submodule.projectionOnto S₀
      (Classical.choose (Submodule.exists_isCompl S₀)) hC (l2BasisVec 𝕜 n) = b₀ n := by
    rw [← hb₀]
    exact Submodule.projectionOnto_apply_left hC (b₀ n)
  change (b₀.constr 𝕜 fun k ↦ ((k + 1 : 𝕜) • l2BasisVec 𝕜 0))
    (Submodule.projectionOnto S₀
      (Classical.choose (Submodule.exists_isCompl S₀)) hC (l2BasisVec 𝕜 n)) =
    ((n + 1 : 𝕜) • l2BasisVec 𝕜 0)
  rw [hproj, b₀.constr_basis 𝕜 _ n]

theorem example51UnboundedOp_range :
    (example51UnboundedOp 𝕜).range =
      ⟨Submodule.span 𝕜 {l2BasisVec 𝕜 0}, inferInstance⟩ := by
  apply FinDimSubspace.ext
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    let hli := linearIndependent_l2BasisVec 𝕜
    let S₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 (Set.range (l2BasisVec 𝕜))
    let b₀ : Module.Basis ℕ 𝕜 S₀ := Module.Basis.span hli
    let hC := Classical.choose_spec (Submodule.exists_isCompl S₀)
    let y : S₀ := Submodule.projectionOnto S₀
      (Classical.choose (Submodule.exists_isCompl S₀)) hC x
    have hrep : Finset.sum (b₀.repr y).support (fun n ↦ b₀.repr y n • b₀ n) = y := by
      change (b₀.repr y).sum (fun n c ↦ c • b₀ n) = y
      rw [← Finsupp.linearCombination_apply]
      exact b₀.linearCombination_repr y
    change b₀.constr 𝕜 (fun n ↦ ((n + 1 : 𝕜) • l2BasisVec 𝕜 0)) y ∈
      Submodule.span 𝕜 {l2BasisVec 𝕜 0}
    rw [← hrep, map_sum (b₀.constr 𝕜 _) _ (b₀.repr y).support]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [map_smul, b₀.constr_basis 𝕜 _ n]
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨l2BasisVec 𝕜 0, ?_⟩
    rw [example51UnboundedOp_apply_basis]
    norm_num

/-- **Example 5.1 (unboundedness)**: The finite-rank operator $T$ on
$\ell^2(\mathbb{N}, \mathbf{K})$ is not bounded, since $\|T(e_n)\| = n + 1$ while $\|e_n\| = 1$. -/
theorem example51UnboundedOp_not_bounded :
    ¬ ∃ C : ℝ, ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2,
      ‖(example51UnboundedOp 𝕜).toLinearMap x‖ ≤ C * ‖x‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hnorm_e : ∀ m : ℕ, ‖l2BasisVec 𝕜 m‖ = 1 := fun m ↦ by
    simp [l2BasisVec, lp.norm_single]
  have hbound := hC (l2BasisVec 𝕜 n)
  rw [example51UnboundedOp_apply_basis, norm_smul, hnorm_e 0, hnorm_e n, mul_one, mul_one] at hbound
  have hnorm_n : ‖(n + 1 : 𝕜)‖ = (n : ℝ) + 1 := by
    have hnat : ((n + 1 : ℕ) : 𝕜) = (n : 𝕜) + 1 := Nat.cast_add_one n
    rw [← hnat, RCLike.norm_natCast, Nat.cast_add_one]
  rw [hnorm_n] at hbound
  linarith

/-- For a finite-dimensional subspace $M \le \ell^2(\mathbb{N}, \mathbf{K})$, the bounded
finite-rank operator $P_M T \in P_M \mathcal{S} P_{\langle e_0 \rangle}$ given by
$x \mapsto T(P_M x)$ for the unbounded rank-1 operator $T$ of Example 5.1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def example51ProjMulOp
    (M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) [FiniteDimensional 𝕜 M] :
    SubspaceHomOp M (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) :=
  extendSubspaceHom
    (((example51UnboundedOp 𝕜).toLinearMap.domRestrict M).codRestrict
      (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) fun m ↦ by
      have hmem : (example51UnboundedOp 𝕜).toLinearMap m.1 ∈
          (example51UnboundedOp 𝕜).range.carrier := ⟨m.1, rfl⟩
      rwa [congrArg FinDimSubspace.carrier (example51UnboundedOp_range 𝕜)] at hmem)

@[simp]
theorem example51ProjMulOp_apply
    (M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) [FiniteDimensional 𝕜 M]
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (example51ProjMulOp 𝕜 M).1.toOp x =
      (example51UnboundedOp 𝕜).toLinearMap (M.starProjection x) :=
  rfl

private theorem example51ConeL_vertex :
    (leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
      (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜))).vertex =
      leftIdealObj (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) := by
  apply LeftIdealCat.ext
  change (leftIdealObj (example51UnboundedOp 𝕜).range.carrier).carrier =
    (leftIdealObj (Submodule.span 𝕜 {l2BasisVec 𝕜 0})).carrier
  rw [leftIdealObj_carrier, leftIdealObj_carrier, leftPrincipalIdeal_eq_iff,
    projOp_range, projOp_range, congrArg FinDimSubspace.carrier (example51UnboundedOp_range 𝕜)]

private theorem example51ConeR_vertex :
    (leftIdealNormalCatIsoRightIdeal.coneMulEquiv
      (leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
        (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜)))).vertex =
      rightIdealObj (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) := by
  let ρ := leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
    (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜))
  have hρv : ρ.vertex = leftIdealObj (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) :=
    example51ConeL_vertex 𝕜
  apply RightIdealCat.ext
  change rightPrincipalIdeal (projOp ρ.vertex.gen.range) =
    rightPrincipalIdeal (projOp (Submodule.span 𝕜 {l2BasisVec 𝕜 0}))
  rw [rightPrincipalIdeal_eq_iff, projOp_ker, projOp_ker,
    (by rw [hρv, leftIdealObj_gen_range] : ρ.vertex.gen.range = Submodule.span 𝕜 {l2BasisVec 𝕜 0})]

private theorem example51ConeL_app
    (M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) [FiniteDimensional 𝕜 M] :
    (leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
      (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜))).app (leftIdealObj M) ≫
      eqToHom (example51ConeL_vertex 𝕜) =
      leftIdealHomEquiv M (Submodule.span 𝕜 {l2BasisVec 𝕜 0}) (example51ProjMulOp 𝕜 M) := by
  let γ := coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜)
  apply LeftIdealCat.Hom.ext_val
  intro x
  have houter : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))}
      (h : A = B) (y : A.carrier), ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
  rw [LeftIdealCat.comp_toFun, houter (example51ConeL_vertex 𝕜)]
  have happ : (leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm γ).app (leftIdealObj M) =
      eqToHom (leftIdealNormalCatIsoFinDimSubspace.inv_obj_functor (leftIdealObj M)).symm ≫
        leftIdealNormalCatIsoFinDimSubspace.inverse.map
          (γ.app (leftIdealNormalCatIsoFinDimSubspace.functor.obj (leftIdealObj M))) := rfl
  rw [happ, LeftIdealCat.comp_toFun, leftIdealHomEquiv_apply_toFun_coe]
  let M' : FinDimSubspace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    leftIdealNormalCatIsoFinDimSubspace.functor.obj (leftIdealObj M)
  have hM' : M'.carrier = M := leftIdealObj_gen_range M
  let y : (leftIdealObj M'.carrier).carrier :=
    (eqToHom (leftIdealNormalCatIsoFinDimSubspace.inv_obj_functor
      (leftIdealObj M)).symm).toFun x
  have hy_val : y.1 = x.1 := houter _ x
  change ((leftIdealHomEquiv M'.carrier γ.vertex.carrier
    (extendSubspaceHom (FinDimSubspace.lin (γ.app M')))).toFun y).1 =
    x.1 * (example51ProjMulOp 𝕜 M).1
  rw [leftIdealHomEquiv_apply_toFun_coe, hy_val]
  apply FiniteRankOp.ext
  apply ContinuousLinearMap.ext
  intro v
  simp only [FiniteRankOp.mul_apply, example51ProjMulOp_apply]
  have hx_rng : x.1.toOp v ∈ M := ((mem_leftIdealObj_iff M x.1).mp x.2) ⟨v, rfl⟩
  have hx_rng' : x.1.toOp v ∈ M'.carrier := hM'.symm ▸ hx_rng
  rw [extendSubspaceHom_apply_mem _ ⟨x.1.toOp v, hx_rng'⟩,
    coneOfUnboundedFiniteRankOp_app_coe, M.starProjection_eq_self_iff.mpr hx_rng]

private theorem example51ConeR_app
    (M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) [FiniteDimensional 𝕜 M] :
    (leftIdealNormalCatIsoRightIdeal.coneMulEquiv
      (leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
        (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜)))).app (rightIdealObj M) ≫
      eqToHom (example51ConeR_vertex 𝕜) =
      rightIdealHomEquiv M (Submodule.span 𝕜 {l2BasisVec 𝕜 0})
        (SubspaceHomOp.adjoint (example51ProjMulOp 𝕜 M)) := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  let ρ := leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm
    (coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜))
  let lam := leftIdealNormalCatIsoRightIdeal.coneMulEquiv ρ
  apply RightIdealCat.Hom.ext_val
  intro x
  have houterR : ∀ {A B : RightIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
      ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
  have houterL : ∀ {A B : LeftIdealCat (FiniteRankOp 𝕜 H)} (h : A = B) (y : A.carrier),
      ((eqToHom h).toFun y).1 = y.1 := fun h _ ↦ by cases h; rfl
  rw [RightIdealCat.comp_toFun, houterR (example51ConeR_vertex 𝕜)]
  let K : Submodule 𝕜 H := (rightIdealObj M).gen.kerᗮ
  have hK_fd : FiniteDimensional 𝕜 K := finiteDimensional_ker_orthogonal (rightIdealObj M).gen
  have hKM : K = M := rightIdealObj_gen_ker_orth M
  have hT_eq : (example51ProjMulOp 𝕜 K).1 = (example51ProjMulOp 𝕜 M).1 := by
    apply FiniteRankOp.ext
    apply ContinuousLinearMap.ext
    intro v
    simp only [example51ProjMulOp_apply, hKM]
  let I : LeftIdealCat (FiniteRankOp 𝕜 H) := leftIdealObj K
  let φ : leftIdealObj I.gen.range ⟶ leftIdealObj ρ.vertex.gen.range :=
    eqToHom (leftIdealObj_range_gen I) ≫ ρ.app I ≫ eqToHom (leftIdealObj_range_gen ρ.vertex).symm
  have hI_range : I.gen.range = M := (leftIdealObj_gen_range K).trans hKM
  let y : (rightIdealObj I.gen.range).carrier :=
    ⟨x.1, (mem_rightIdealObj_iff I.gen.range x.1).mpr
      (by rw [hI_range]; exact (mem_rightIdealObj_iff M x.1).mp x.2)⟩
  have hlam_val : ((lam.app (rightIdealObj M)).toFun x).1 =
      ((leftIdealRightIdealHomEquiv I.gen.range ρ.vertex.gen.range φ).toFun y).1 := by
    have h1 : lam.app (rightIdealObj M) =
        eqToHom (leftIdealNormalCatIsoRightIdeal.functor_obj_inv (rightIdealObj M)).symm ≫
          leftIdealNormalCatIsoRightIdeal.functor.map
            (ρ.app (leftIdealNormalCatIsoRightIdeal.inverse.obj (rightIdealObj M))) := rfl
    rw [h1, RightIdealCat.comp_toFun]
    have hxy : (eqToHom (leftIdealNormalCatIsoRightIdeal.functor_obj_inv
        (rightIdealObj M)).symm).toFun x = y := Subtype.ext (houterR _ x)
    rw [hxy]
    rfl
  have hA_eq : ((leftIdealHomEquiv I.gen.range ρ.vertex.gen.range).symm φ).1 =
      (example51ProjMulOp 𝕜 M).1 := by
    set A := (leftIdealHomEquiv I.gen.range ρ.vertex.gen.range).symm φ
    have hφ_eq : leftIdealHomEquiv I.gen.range ρ.vertex.gen.range A = φ :=
      (leftIdealHomEquiv _ _).apply_symm_apply φ
    have hmul : ∀ z : (leftIdealObj I.gen.range).carrier,
        z.1 * A.1 = z.1 * (example51ProjMulOp 𝕜 M).1 := by
      intro z
      have h1 : (φ.toFun z).1 = z.1 * A.1 := by
        rw [← hφ_eq, leftIdealHomEquiv_apply_toFun_coe]
      rw [← h1]
      dsimp only [φ]
      rw [LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, houterL _ _]
      let z' : (leftIdealObj K).carrier := (eqToHom (leftIdealObj_range_gen I)).toFun z
      have hz' : z'.1 = z.1 := houterL _ z
      have h2 : ((ρ.app I).toFun z').1 =
          ((ρ.app I ≫ eqToHom (example51ConeL_vertex 𝕜)).toFun z').1 :=
        (houterL (example51ConeL_vertex 𝕜) _).symm
      rw [h2, example51ConeL_app 𝕜 K, leftIdealHomEquiv_apply_toFun_coe, hz', hT_eq]
    let p : (leftIdealObj I.gen.range).carrier :=
      ⟨projOp I.gen.range, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl _)⟩
    have hp : projOp I.gen.range * A.1 = projOp I.gen.range * (example51ProjMulOp 𝕜 M).1 := hmul p
    have hA_fix : projOp I.gen.range * A.1 = A.1 := (projOp_mul_eq_self_iff A.1).mpr A.2.1
    have hT_ker : I.gen.rangeᗮ ≤ (example51ProjMulOp 𝕜 M).1.ker := by
      rw [hI_range]; exact (example51ProjMulOp 𝕜 M).2.1
    have hT_fix : projOp I.gen.range * (example51ProjMulOp 𝕜 M).1 =
        (example51ProjMulOp 𝕜 M).1 :=
      (projOp_mul_eq_self_iff (example51ProjMulOp 𝕜 M).1).mpr hT_ker
    exact hA_fix.symm.trans (hp.trans hT_fix)
  rw [hlam_val, leftIdealRightIdealHomEquiv_apply_toFun_coe, hA_eq,
    rightIdealHomEquiv_apply_toFun_coe, SubspaceHomOp.coe_adjoint]

private theorem example51ProjMulOp_unbounded (α : ℝ) :
    ∃ n : ℕ,
      let Mn : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 {l2BasisVec 𝕜 n}
      α < ‖(example51ProjMulOp 𝕜 Mn).1‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt α
  refine ⟨n, ?_⟩
  intro Mn
  have hnorm_e0 : ‖l2BasisVec 𝕜 0‖ = 1 := norm_l2BasisVec 𝕜 0
  have hnorm_en : ‖l2BasisVec 𝕜 n‖ = 1 := norm_l2BasisVec 𝕜 n
  have hen_mem : l2BasisVec 𝕜 n ∈ Mn := Submodule.mem_span_singleton_self _
  have hle : (n : ℝ) + 1 ≤ ‖(example51ProjMulOp 𝕜 Mn).1‖ := by
    have h1 : ‖(example51ProjMulOp 𝕜 Mn).1.toOp (l2BasisVec 𝕜 n)‖ ≤
        ‖(example51ProjMulOp 𝕜 Mn).1.toOp‖ * ‖l2BasisVec 𝕜 n‖ :=
      (example51ProjMulOp 𝕜 Mn).1.toOp.le_opNorm _
    rw [hnorm_en, mul_one, example51ProjMulOp_apply, Mn.starProjection_eq_self_iff.mpr hen_mem,
      example51UnboundedOp_apply_basis, norm_smul, hnorm_e0, mul_one] at h1
    have hnat : ((n + 1 : ℕ) : 𝕜) = (n : 𝕜) + 1 := Nat.cast_add_one n
    rw [← hnat, RCLike.norm_natCast, Nat.cast_add_one] at h1
    exact h1
  linarith

/-- **Example 5.1 (normal cones $\gamma^T, \rho^T, \lambda^T$)**: The unbounded rank-1 operator
$T$ induces normal cones $\gamma^T$ in $\mathscr{F}(\ell^2)$ with vertex
$\mathrm{span}\{e_0\}$ and components $\gamma^T(M) = T|_M$, $\rho^T$ in $\mathscr{L}(\mathcal{S})$
with vertex $\mathcal{S} P_{\mathrm{span}\{e_0\}}$ and components
$\rho^T(\mathcal{S} P_M) = \rho(P_M, P_M T, P_{\mathrm{span}\{e_0\}})$, and $\lambda^T$ in
$\mathscr{R}(\mathcal{S})$ with vertex $P_{\mathrm{span}\{e_0\}} \mathcal{S}$ and components
$\lambda^T(P_M \mathcal{S}) = \lambda(P_M, (P_M T)^*, P_{\mathrm{span}\{e_0\}})$, all three
of which are unbounded. -/
theorem example51NormalCones :
    let H := lp (fun _ : ℕ ↦ 𝕜) 2
    let V : Submodule 𝕜 H := Submodule.span 𝕜 {l2BasisVec 𝕜 0}
    let γ : Cone (FinDimSubspace 𝕜 H) :=
      coneOfUnboundedFiniteRankOp (example51UnboundedOp 𝕜)
    let ρ : Cone (LeftIdealCat (FiniteRankOp 𝕜 H)) :=
      leftIdealNormalCatIsoFinDimSubspace.coneMulEquiv.symm γ
    let lam : Cone (RightIdealCat (FiniteRankOp 𝕜 H)) :=
      leftIdealNormalCatIsoRightIdeal.coneMulEquiv ρ
    ∃ (hγv : γ.vertex = ⟨V, inferInstance⟩)
      (hρv : ρ.vertex = leftIdealObj V)
      (hlamv : lam.vertex = rightIdealObj V),
      (∀ (M : FinDimSubspace 𝕜 H) (m : M.carrier),
        (FinDimSubspace.lin (γ.app M ≫ eqToHom hγv) m : H) =
          (example51UnboundedOp 𝕜).toLinearMap m.1) ∧
      (∀ (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M],
        ρ.app (leftIdealObj M) ≫ eqToHom hρv =
          leftIdealHomEquiv M V (example51ProjMulOp 𝕜 M)) ∧
      (∀ (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M],
        lam.app (rightIdealObj M) ≫ eqToHom hlamv =
          rightIdealHomEquiv M V (SubspaceHomOp.adjoint (example51ProjMulOp 𝕜 M))) ∧
      (¬ ∃ α : ℝ, ∀ M : FinDimSubspace 𝕜 H, ‖γ.app M‖ ≤ α) ∧
      (¬ ∃ α : ℝ, ∀ (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M],
        ‖ρ.app (leftIdealObj M) ≫ eqToHom hρv‖ ≤ α) ∧
      (¬ ∃ α : ℝ, ∀ (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M],
        ‖lam.app (rightIdealObj M) ≫ eqToHom hlamv‖ ≤ α) := by
  intro H V γ ρ lam
  have hγv : γ.vertex = ⟨V, inferInstance⟩ := example51UnboundedOp_range 𝕜
  refine ⟨hγv, example51ConeL_vertex 𝕜, example51ConeR_vertex 𝕜,
    ?_, example51ConeL_app 𝕜, example51ConeR_app 𝕜, ?_, ?_, ?_⟩
  · intro M m
    have heq : ∀ {A B : FinDimSubspace 𝕜 H} (h : A = B) (y : A.carrier),
        (FinDimSubspace.lin (eqToHom h) y : H) = y.1 := fun h _ ↦ by cases h; rfl
    rw [FinDimSubspace.comp_apply, heq hγv, coneOfUnboundedFiniteRankOp_app_coe]
  · rintro ⟨α, hα⟩
    obtain ⟨n, hn⟩ := exists_nat_gt α
    let Mn : FinDimSubspace 𝕜 H := ⟨Submodule.span 𝕜 {l2BasisVec 𝕜 n}, inferInstance⟩
    let en : Mn.carrier := ⟨l2BasisVec 𝕜 n, Submodule.mem_span_singleton_self _⟩
    have hnorm_e0 : ‖l2BasisVec 𝕜 0‖ = 1 := norm_l2BasisVec 𝕜 0
    have hnorm_en : ‖en‖ = 1 := norm_l2BasisVec 𝕜 n
    have h1 : (n : ℝ) + 1 ≤ ‖γ.app Mn‖ := by
      have hle := FinDimSubspace.le_opNorm_apply (γ.app Mn) en
      rw [hnorm_en, mul_one] at hle
      change ‖(FinDimSubspace.lin (γ.app Mn) en : H)‖ ≤ ‖γ.app Mn‖ at hle
      rw [coneOfUnboundedFiniteRankOp_app_coe, example51UnboundedOp_apply_basis, norm_smul,
        hnorm_e0, mul_one] at hle
      have hnat : ((n + 1 : ℕ) : 𝕜) = (n : 𝕜) + 1 := Nat.cast_add_one n
      rw [← hnat, RCLike.norm_natCast, Nat.cast_add_one] at hle
      exact hle
    linarith [hα Mn]
  · rintro ⟨α, hα⟩
    obtain ⟨n, hn⟩ := example51ProjMulOp_unbounded 𝕜 α
    let Mn : Submodule 𝕜 H := Submodule.span 𝕜 {l2BasisVec 𝕜 n}
    have hnorm : ‖ρ.app (leftIdealObj Mn) ≫ eqToHom (example51ConeL_vertex 𝕜)‖ =
        ‖(example51ProjMulOp 𝕜 Mn).1‖ := by
      rw [example51ConeL_app 𝕜 Mn, leftIdealHom_norm_def, (leftIdealHomEquiv Mn V).symm_apply_apply]
    linarith [hα Mn]
  · rintro ⟨α, hα⟩
    obtain ⟨n, hn⟩ := example51ProjMulOp_unbounded 𝕜 α
    let Mn : Submodule 𝕜 H := Submodule.span 𝕜 {l2BasisVec 𝕜 n}
    have hnorm : ‖lam.app (rightIdealObj Mn) ≫ eqToHom (example51ConeR_vertex 𝕜)‖ =
        ‖(example51ProjMulOp 𝕜 Mn).1‖ := by
      rw [example51ConeR_app 𝕜 Mn, rightIdealHom_norm_def,
        (rightIdealHomEquiv Mn V).symm_apply_apply, SubspaceHomOp.coe_adjoint,
        FiniteRankOp.norm_star]
    linarith [hα Mn]

end Example51

end Papers.arxiv_2310_19613

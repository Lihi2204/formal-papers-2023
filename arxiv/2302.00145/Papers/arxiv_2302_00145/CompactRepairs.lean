module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145v6, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Subgroups
public import TauCeti.Geometry.Lie.Adjoint.Compact

import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded

/-!
# Sharp Compact Lie Group Repairs (`Proposition compactsubgroup` and `Corollary`)

This module formalizes the sharp compact Lie group repairs for `Proposition compactsubgroup` and
its `Corollary` (`main.tex:241-261`) in Cavalheiro, Santana, Cossich, and Ayala, *Controllability
of discrete-time linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* `norm_eigenvalue_eq_one_of_preserves_posDef`: complex eigenvalues of maps preserving a
  symmetric positive-definite bilinear form lie on the unit circle;
* `derivedSeries_one_le_centerSubalgebra_of_compactSpace`: `[𝔤, 𝔤] ≤ 𝔤⁰` for any compact Lie
  group `G` and continuous automorphism `φ : G ≃ₜ* G`;
* `corollary_compact_aut_eigenvalues_of_center_eq_bot`: sharp `Corollary` repair for centerless
  compact Lie groups;
* `compact_subgroup_derived_le_centerSubalgebra` and
  `compact_subgroup_le_centerSubgroup_of_center_eq_bot`: sharp `Proposition compactsubgroup`
  repairs for compact subgroups (`[𝔨, 𝔨] ≤ 𝔤⁰`, and `K ≤ G⁰` when `K` is connected and
  centerless).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open scoped ContDiff Manifold TensorProduct

section CompactRepairs

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma finiteDimensional_lieAlg_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  Module.Finite.equiv
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G)).toLinearEquiv.symm

/-- Any complex eigenvalue of a real linear map preserving a symmetric positive-definite bilinear
form has modulus `1`. -/
theorem norm_eigenvalue_eq_one_of_preserves_posDef
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    (B : LinearMap.BilinForm ℝ L) (hsymm : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (T : L →ₗ[ℝ] L) (hinv : ∀ x y : L, B (T x) (T y) = B x y)
    {α : ℂ} {v : ℂ ⊗[ℝ] L} (hv : v ≠ 0) (heig : T.baseChange ℂ v = α • v) :
    ‖α‖ = 1 := by
  let x : L := TauCeti.realPart L v
  let y : L := TauCeti.imaginaryPart L v
  have hTx : T x = α.re • x - α.im • y := by
    have h1 := congrArg (TauCeti.realPart L) heig
    simpa only [TauCeti.realPart_baseChange, TauCeti.realPart_smul] using h1
  have hTy : T y = α.re • y + α.im • x := by
    have h1 := congrArg (TauCeti.imaginaryPart L) heig
    simpa only [TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_smul] using h1
  have hq_eq : B x x + B y y = B (T x) (T x) + B (T y) (T y) := by
    rw [hinv x x, hinv y y]
  rw [hTx, hTy] at hq_eq
  have hBxy : B x y = B y x := hsymm.eq x y
  have hexpand :
      B (α.re • x - α.im • y) (α.re • x - α.im • y) +
        B (α.re • y + α.im • x) (α.re • y + α.im • x) =
      (α.re ^ 2 + α.im ^ 2) * (B x x + B y y) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, hBxy]
    ring
  have hnonneg : ∀ w : L, 0 ≤ B w w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos w hw).le
  have hposB : ∀ {w : L}, w ≠ 0 → 0 < B w w := fun {w} hw ↦ hpos w hw
  have hsum_pos : 0 < B x x + B y y := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy ↦ hv (TauCeti.complexification_ext_iff.mpr
        ⟨by simpa [x] using hx, by simpa [y] using hy⟩)
      linarith [hnonneg x, hposB hy]
    · linarith [hposB hx, hnonneg y]
  have hsq : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h1 : B x x + B y y = (α.re ^ 2 + α.im ^ 2) * (B x x + B y y) := hq_eq.trans hexpand
    nlinarith
  have hnorm_sq : ‖α‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hsq]
  nlinarith [norm_nonneg α]

private theorem centerSubalgebra_eq_top_of_preserves_posDef
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (ξ : L ≃ₗ⁅ℝ⁆ L) (B : LinearMap.BilinForm ℝ L) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (hinv : ∀ x y : L, B (ξ x) (ξ y) = B x y) :
    ξ.centerSubalgebra = ⊤ := by
  let f : Module.End ℂ (ℂ ⊗[ℝ] L) :=
    ((LieEquiv.complexifiedMap ξ : ℂ ⊗[ℝ] L →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] L) : Module.End ℂ (ℂ ⊗[ℝ] L))
  have hunit : ∀ α : ℂ, f.maxGenEigenspace α ≠ ⊥ → ‖α‖ = 1 := by
    intro α hne
    obtain ⟨u, hu, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_maxGenEigenspace] at hu
    obtain ⟨m, hm⟩ := hu
    have heig : f.HasEigenvalue α :=
      Module.End.hasEigenvalue_of_hasGenEigenvalue (k := m) fun hbot ↦ by
        apply hu_ne
        have hm' : u ∈ f.genEigenspace α m := by
          rw [Module.End.mem_genEigenspace_nat]
          exact hm
        rw [hbot] at hm'
        exact hm'
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hveig : ξ.toLinearMap.baseChange ℂ v = α • v := by
      have hbc : ∀ w : ℂ ⊗[ℝ] L, ξ.toLinearMap.baseChange ℂ w = f w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul c x =>
          rw [LinearMap.baseChange_tmul]
          exact (LieEquiv.complexifiedMap_tmul ξ c x).symm
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      exact (hbc v).trans hv.apply_eq_smul
    exact norm_eigenvalue_eq_one_of_preserves_posDef B hsymm hpos ξ.toLinearMap hinv
      hv.2 hveig
  rw [eq_top_iff]; intro X _
  rw [LieEquiv.centerSubalgebra_def]
  have htop : (⨆ α : ℂ, f.maxGenEigenspace α) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have hsup : (⨆ α : ℂ, f.maxGenEigenspace α) =
      ⨆ α : {α : ℂ // ‖α‖ = 1}, f.maxGenEigenspace α.1 := by
    refine le_antisymm (iSup_le fun α ↦ ?_) (iSup_le fun α ↦ le_iSup _ α.1)
    by_cases hne : f.maxGenEigenspace α = ⊥
    · rw [hne]; exact bot_le
    · exact le_iSup_of_le ⟨α, hunit α hne⟩ le_rfl
  rw [← hsup, htop]
  exact Submodule.mem_top

/-- Sharp repair of Proposition `compactsubgroup` (`main.tex:241-255`) on a compact Lie group `G`:
the derived ideal `[𝔤, 𝔤]` of the Lie algebra is always contained in `𝔤⁰` for any continuous
automorphism `φ : G ≃ₜ* G`. -/
theorem derivedSeries_one_le_centerSubalgebra_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] (φ : G ≃ₜ* G) :
    (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toLieSubalgebra ≤
      (lieAut I φ).centerSubalgebra := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := finiteDimensional_lieAlg_compact I (G := G)
  let 𝔤 := LeftInvariantDerivation I G
  let D : LieIdeal ℝ 𝔤 := LieAlgebra.derivedSeries ℝ 𝔤 1
  let ξ := lieAut I φ
  have hD_inv : ∀ X ∈ D, ξ X ∈ D := by
    intro X hX
    dsimp only [D] at hX ⊢
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hX ⊢
    induction hX using LieSubmodule.lieSpan_induction with
    | mem _ h =>
      obtain ⟨a, b, rfl⟩ := h
      rw [LieEquiv.map_lie]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
    | lie x _ _ ihy => rw [LieEquiv.map_lie]; exact LieSubmodule.lie_mem _ ihy
  have hD_inv_symm : ∀ X ∈ D, ξ.symm X ∈ D := by
    intro X hX
    let res := ξ.toLinearEquiv.restrict hD_inv
    have hinj : Function.Injective res := fun a b h ↦
      Subtype.ext (ξ.injective (congrArg Subtype.val h))
    obtain ⟨⟨Y, hY⟩, hYX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      hinj ⟨X, hX⟩
    have h1 : ξ Y = X := congrArg Subtype.val hYX
    rw [← h1, ξ.symm_apply_apply]
    exact hY
  let ξD : D ≃ₗ⁅ℝ⁆ D :=
    { toFun := fun X ↦ ⟨ξ X.1, hD_inv X.1 X.2⟩
      invFun := fun X ↦ ⟨ξ.symm X.1, hD_inv_symm X.1 X.2⟩
      left_inv := fun X ↦ Subtype.ext (ξ.symm_apply_apply X.1)
      right_inv := fun X ↦ Subtype.ext (ξ.apply_symm_apply X.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ξ a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul ξ r a.1)
      map_lie' := fun {a b} ↦ Subtype.ext (LieEquiv.map_lie ξ a.1 b.1) }
  let B : LinearMap.BilinForm ℝ D := -(killingForm ℝ D)
  have hsymm : B.IsSymm := ⟨fun x y ↦ congrArg Neg.neg ((LieModule.traceForm_isSymm ℝ D D).eq x y)⟩
  have hpos : B.toQuadraticMap.PosDef := fun x hx ↦ by
    change 0 < -(killingForm ℝ D x x)
    exact neg_pos.mpr (TauCeti.Lie.killingForm_derivedSeries_one_self_neg_of_compactSpace_of_ne_zero
      x hx)
  have hinvB : ∀ x y : D, B (ξD x) (ξD y) = B x y := fun x y ↦
    congrArg Neg.neg (LieAlgebra.killingForm_of_equiv_apply ξD x y)
  have htop : ξD.centerSubalgebra = ⊤ :=
    centerSubalgebra_eq_top_of_preserves_posDef ξD B hsymm hpos hinvB
  have hmap : ξD.centerSubalgebra.map D.toLieSubalgebra.incl =
      D.toLieSubalgebra ⊓ ξ.centerSubalgebra :=
    ξ.map_incl_centerSubalgebra_eq D.toLieSubalgebra ξD (fun _ ↦ rfl)
  intro X hX
  have hmem : X ∈ ξD.centerSubalgebra.map D.toLieSubalgebra.incl :=
    ⟨⟨X, hX⟩, htop ▸ LieSubalgebra.mem_top _, rfl⟩
  rw [hmap] at hmem
  exact hmem.2

/-- Sharp repair of the `Corollary` (`main.tex:259-261`) for centerless compact Lie groups: if
`G` is compact and `center ℝ 𝔤 = ⊥` (in particular if `G` is compact semisimple), then every
complex eigenvalue of `d(φ)_1` has modulus `1` and `𝔤⁰ = ⊤`. -/
theorem corollary_compact_aut_eigenvalues_of_center_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] (φ : G ≃ₜ* G)
    (hZ : LieAlgebra.center ℝ (LeftInvariantDerivation I G) = ⊥) :
    (lieAut I φ).centerSubalgebra = ⊤ ∧
      ∀ (α : ℂ) (v : ℂ ⊗[ℝ] LeftInvariantDerivation I G),
        v ≠ 0 → (lieAut I φ).complexifiedMap v = α • v → ‖α‖ = 1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := finiteDimensional_lieAlg_compact I (G := G)
  have hcompl : IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1) :=
    TauCeti.Lie.isCompl_center_derivedSeries_one_of_compactSpace
  rw [hZ] at hcompl
  have htop_der := hcompl.sup_eq_top
  rw [bot_sup_eq] at htop_der
  have hder : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1).toLieSubalgebra = ⊤ :=
    eq_top_iff.mpr fun X _ ↦ by
      change X ∈ LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1
      rw [htop_der]; trivial
  have hcent : (lieAut I φ).centerSubalgebra = ⊤ :=
    eq_top_iff.mpr (hder ▸ derivedSeries_one_le_centerSubalgebra_of_compactSpace I φ)
  refine ⟨hcent, fun α v hv heig ↦ ?_⟩
  let 𝔤 := LeftInvariantDerivation I G
  let f : Module.End ℂ (ℂ ⊗[ℝ] 𝔤) :=
    ((LieEquiv.complexifiedMap (lieAut I φ) : ℂ ⊗[ℝ] 𝔤 →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] 𝔤) : Module.End ℂ (ℂ ⊗[ℝ] 𝔤))
  have hv_mem : v ∈ f.maxGenEigenspace α := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa [f, pow_one, sub_eq_zero] using heig⟩
  by_contra hne1
  have hsub : (⨆ μ : {μ : ℂ // ‖μ‖ = 1}, f.maxGenEigenspace μ.1) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart 𝔤 u ∈
        ⨆ μ : {μ : ℂ // ‖μ‖ = 1}, f.maxGenEigenspace μ.1 :=
      (LieEquiv.centerSubalgebra_def (lieAut I φ) _).mp (hcent ▸ trivial)
    have h2 : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart 𝔤 u ∈
        ⨆ μ : {μ : ℂ // ‖μ‖ = 1}, f.maxGenEigenspace μ.1 :=
      (LieEquiv.centerSubalgebra_def (lieAut I φ) _).mp (hcent ▸ trivial)
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u, ← mul_one Complex.I,
      ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.add_mem _ h1 (Submodule.smul_mem _ Complex.I h2)
  have hindep := Module.End.independent_maxGenEigenspace f
  have hdisj : Disjoint (f.maxGenEigenspace α)
      (⨆ μ : {μ : ℂ // ‖μ‖ = 1}, f.maxGenEigenspace μ.1) := by
    rw [show (⨆ μ : {μ : ℂ // ‖μ‖ = 1}, f.maxGenEigenspace μ.1) =
        ⨆ μ ∈ {μ : ℂ | ‖μ‖ = 1}, f.maxGenEigenspace μ by simp [iSup_subtype]]
    exact hindep.disjoint_biSup hne1
  have hmem_inf : v ∈ f.maxGenEigenspace α ⊓ ⊤ := ⟨hv_mem, Submodule.mem_top⟩
  rw [← hsub, hdisj.eq_bot, Submodule.mem_bot] at hmem_inf
  exact hv hmem_inf

/-- Sharp repair of `Proposition compactsubgroup` (`main.tex:241-243`) at the Lie-algebra level:
for any compact `φ`-invariant subgroup `K ≤ G`, the derived ideal `[𝔨, 𝔨]` of `𝔨 = Lie(K)` lies
in `𝔤⁰`. -/
theorem compact_subgroup_derived_le_centerSubalgebra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (φ : G ≃ₜ* G) (K : Subgroup G)
    (hK_comp : IsCompact (K : Set G)) (hK_map : K.map φ.toMonoidHom = K) :
    (LieAlgebra.derivedSeries ℝ
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) 1).toLieSubalgebra.map
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).incl ≤
      (lieAut I φ).centerSubalgebra := by
  have hK_closed : IsClosed (K : Set G) := hK_comp.isClosed
  have := finiteDimensional_lieAlg_compact I (G := G)
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : T2Space K := inferInstance
  let 𝔨 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K
  have hK_inv : ∀ k : K, φ (k : G) ∈ K := fun k ↦ by
    have hk : φ.toMonoidHom (k : G) ∈ K.map φ.toMonoidHom := Subgroup.mem_map_of_mem _ k.2
    rw [hK_map] at hk
    exact hk
  have hK_inv_symm : ∀ k : K, φ.symm (k : G) ∈ K := fun k ↦ by
    have hk : (k : G) ∈ K.map φ.toMonoidHom := by rw [hK_map]; exact k.2
    obtain ⟨y, hy, hyk⟩ := hk
    have hyk' : φ y = k := hyk
    have hy' : y = φ.symm (k : G) := by rw [← hyk', φ.symm_apply_apply]
    exact hy' ▸ hy
  let φK : K ≃ₜ* K :=
    { toFun := fun k ↦ ⟨φ k.1, hK_inv k⟩
      invFun := fun k ↦ ⟨φ.symm k.1, hK_inv_symm k⟩
      left_inv := fun k ↦ Subtype.ext (φ.symm_apply_apply k.1)
      right_inv := fun k ↦ Subtype.ext (φ.apply_symm_apply k.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.1 b.1)
      continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let IK := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  let eK : LeftInvariantDerivation IK K ≃ₗ⁅ℝ⁆ 𝔨 := d.lieEquivLieSubalgebraOfSubgroup
  have : FiniteDimensional ℝ 𝔨 := TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup K
  have : FiniteDimensional ℝ (LeftInvariantDerivation IK K) :=
    Module.Finite.equiv eK.toLinearEquiv.symm
  have hderK : (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation IK K) 1).toLieSubalgebra ≤
      (lieAut IK φK).centerSubalgebra :=
    derivedSeries_one_le_centerSubalgebra_of_compactSpace IK φK
  have h𝔨_inv : ∀ X ∈ 𝔨, lieAut I φ X ∈ 𝔨 := fun X hX ↦ by
    rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK_closed] at hX ⊢
    intro t
    have hmem : φ (lieExp (I := I) (t • X)) ∈ K.map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ (hX t)
    rwa [hK_map, map_lieExp_lieAut I φ, map_smul] at hmem
  have h𝔨_inv_symm : ∀ X ∈ 𝔨, (lieAut I φ).symm X ∈ 𝔨 := fun X hX ↦ by
    let res := (lieAut I φ).toLinearEquiv.restrict h𝔨_inv
    have hinj : Function.Injective res := fun a b h ↦
      Subtype.ext ((lieAut I φ).injective (congrArg Subtype.val h))
    obtain ⟨⟨Y, hY⟩, hYX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
      hinj ⟨X, hX⟩
    have h1 : lieAut I φ Y = X := congrArg Subtype.val hYX
    rw [← h1, (lieAut I φ).symm_apply_apply]
    exact hY
  let ξ𝔨 : 𝔨 ≃ₗ⁅ℝ⁆ 𝔨 :=
    { toFun := fun X ↦ ⟨lieAut I φ X.1, h𝔨_inv X.1 X.2⟩
      invFun := fun X ↦ ⟨(lieAut I φ).symm X.1, h𝔨_inv_symm X.1 X.2⟩
      left_inv := fun X ↦ Subtype.ext ((lieAut I φ).symm_apply_apply X.1)
      right_inv := fun X ↦ Subtype.ext ((lieAut I φ).apply_symm_apply X.1)
      map_add' := fun a b ↦ Subtype.ext (map_add (lieAut I φ) a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (lieAut I φ) r a.1)
      map_lie' := fun {a b} ↦ Subtype.ext (LieEquiv.map_lie (lieAut I φ) a.1 b.1) }
  have hinter : ∀ X : LeftInvariantDerivation IK K, eK (lieAut IK φK X) = ξ𝔨 (eK X) := fun X ↦ by
    apply Subtype.ext
    change (d.lieEquivLieSubalgebraOfSubgroup (lieAut IK φK X) : LeftInvariantDerivation I G) =
      lieAut I φ (d.lieEquivLieSubalgebraOfSubgroup X : LeftInvariantDerivation I G)
    rw [d.lieEquivLieSubalgebraOfSubgroup_apply, d.lieEquivLieSubalgebraOfSubgroup_apply]
    let subHom : K →ₜ* G :=
      { toMonoidHom := K.subtype
        continuous_toFun := continuous_subtype_val }
    have hsub_mor : subHom.toContMDiffMonoidMorphism IK I = d.subtypeVal :=
      DFunLike.coe_injective (funext fun k ↦
        (congrFun (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism (I := IK) (I' := I) subHom)
          k).trans (d.subtypeVal_apply k).symm)
    have h1 := ContinuousMonoidHom.lieMap_comp (I := IK) (I' := IK) (I'' := I)
      (continuousMulEquivToHom φK) subHom
    have h2 := ContinuousMonoidHom.lieMap_comp (I := IK) (I' := I) (I'' := I)
      subHom (continuousMulEquivToHom φ)
    have hcomm : subHom.comp (continuousMulEquivToHom φK) =
        (continuousMulEquivToHom φ).comp subHom :=
      DFunLike.coe_injective <| funext fun k ↦ by
        change subHom (continuousMulEquivToHom φK k) = continuousMulEquivToHom φ (subHom k)
        simp only [continuousMulEquivToHom_apply]; rfl
    have hX1 := congrArg (fun f ↦ f X) h1
    have hX2 := congrArg (fun f ↦ f X) h2
    rw [hcomm] at hX1
    have heq := hX1.symm.trans hX2
    simpa only [LieHom.comp_apply, TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply,
      ContinuousMonoidHom.lieMap_def, lieAut_apply, hsub_mor] using heq
  have hmap_cent : (lieAut IK φK).centerSubalgebra.map eK.toLieHom = ξ𝔨.centerSubalgebra :=
    (lieAut IK φK).map_centerSubalgebra_eq ξ𝔨 eK.toLieHom eK.surjective hinter
  have hmap_incl : ξ𝔨.centerSubalgebra.map 𝔨.incl = 𝔨 ⊓ (lieAut I φ).centerSubalgebra :=
    (lieAut I φ).map_incl_centerSubalgebra_eq 𝔨 ξ𝔨 (fun _ ↦ rfl)
  rintro _ ⟨X, hX, rfl⟩
  change X ∈ LieAlgebra.derivedSeries ℝ 𝔨 1 at hX
  obtain ⟨Y, hY⟩ : ∃ Y ∈ LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation IK K) 1,
      eK Y = X := by
    have hX' : eK (eK.symm X) = X := eK.apply_symm_apply X
    refine ⟨eK.symm X, ?_, hX'⟩
    have h1 : ∀ Z ∈ LieAlgebra.derivedSeries ℝ 𝔨 1,
        eK.symm Z ∈ LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation IK K) 1 := by
      intro Z hZ
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hZ ⊢
      induction hZ using LieSubmodule.lieSpan_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        rw [LieEquiv.map_lie]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => simp
      | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
      | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
      | lie x _ _ ihy => rw [LieEquiv.map_lie]; exact LieSubmodule.lie_mem _ ihy
    exact h1 X hX
  have hY_cent : Y ∈ (lieAut IK φK).centerSubalgebra := hderK hY.1
  have hX_cent : X ∈ ξ𝔨.centerSubalgebra := by
    rw [← hmap_cent, LieSubalgebra.mem_map]
    exact ⟨Y, hY_cent, hY.2⟩
  have hmem_inf : 𝔨.incl X ∈ 𝔨 ⊓ (lieAut I φ).centerSubalgebra :=
    hmap_incl ▸ ⟨X, hX_cent, rfl⟩
  exact hmem_inf.2

/-- Sharp repair of `Proposition compactsubgroup` (`main.tex:241-243`) for centerless compact
connected subgroups: if `K ≤ G` is compact, connected, `φ`-invariant, and `center ℝ Lie(K) = ⊥`,
then `K ≤ G⁰`. -/
theorem compact_subgroup_le_centerSubgroup_of_center_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (φ : G ≃ₜ* G) (K : Subgroup G)
    (hK_comp : IsCompact (K : Set G)) (hK_conn : IsConnected (K : Set G))
    (hK_map : K.map φ.toMonoidHom = K)
    (hZ : LieAlgebra.center ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) = ⊥) :
    K ≤ centerSubgroup I φ := by
  have hK_closed : IsClosed (K : Set G) := hK_comp.isClosed
  have := finiteDimensional_lieAlg_compact I (G := G)
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK_closed
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK_conn
  let IK := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  let 𝔨 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K
  let eK : LeftInvariantDerivation IK K ≃ₗ⁅ℝ⁆ 𝔨 := d.lieEquivLieSubalgebraOfSubgroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : T2Space K := inferInstance
  have hZK : LieAlgebra.center ℝ (LeftInvariantDerivation IK K) = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    have heX : eK X ∈ LieAlgebra.center ℝ 𝔨 := by
      change eK X ∈ LieModule.maxTrivSubmodule ℝ 𝔨 𝔨
      rw [LieModule.mem_maxTrivSubmodule]
      intro Y
      have hY0 := (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hX (eK.symm Y)
      have h1 := congrArg eK hY0
      simpa only [LieEquiv.map_lie, eK.apply_symm_apply, map_zero] using h1
    rw [hZ, LieSubmodule.mem_bot] at heX
    rw [LieSubmodule.mem_bot]
    exact eK.injective (heX.trans (map_zero eK).symm)
  have hcompl := TauCeti.Lie.isCompl_center_derivedSeries_one_of_compactSpace (I := IK) (G := K)
  rw [hZK] at hcompl
  have htop_der := hcompl.sup_eq_top
  rw [bot_sup_eq] at htop_der
  have hmem_derK : ∀ X : LeftInvariantDerivation IK K,
      X ∈ LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation IK K) 1 := fun X ↦ by
    rw [htop_der]; trivial
  have hmap_der : ∀ X : LeftInvariantDerivation IK K,
      eK X ∈ LieAlgebra.derivedSeries ℝ 𝔨 1 := fun X ↦ by
    have hX := hmem_derK X
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hX ⊢
    induction hX using LieSubmodule.lieSpan_induction with
    | mem _ h =>
      obtain ⟨a, b, rfl⟩ := h
      rw [LieEquiv.map_lie]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    | zero => simp
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
    | lie u _ _ ihv => rw [LieEquiv.map_lie]; exact LieSubmodule.lie_mem _ ihv
  have hder_sub := compact_subgroup_derived_le_centerSubalgebra I φ K hK_comp hK_map
  have hmem_cent : ∀ X : LeftInvariantDerivation IK K,
      (eK X : LeftInvariantDerivation I G) ∈ (lieAut I φ).centerSubalgebra := fun X ↦ by
    apply hder_sub
    rw [LieSubalgebra.mem_map]
    exact ⟨eK X, hmap_der X, rfl⟩
  have htopK : Subgroup.closure (Set.range (lieExp (I := IK) (G := K))) = ⊤ :=
    TauCeti.closure_range_lieExp_eq_top (I := IK) (G := K)
  intro g hg
  have hgK : (⟨g, hg⟩ : K) ∈ (⊤ : Subgroup K) := trivial
  rw [← htopK] at hgK
  have hg_img : g ∈ (Subgroup.closure (Set.range (lieExp (I := IK) (G := K)))).map K.subtype :=
    ⟨⟨g, hg⟩, hgK, rfl⟩
  rw [MonoidHom.map_closure] at hg_img
  have hle : Subgroup.closure (K.subtype '' Set.range (lieExp (I := IK) (G := K))) ≤
      centerSubgroup I φ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    have hmap : d.subtypeVal (lieExp (I := IK) X) =
        lieExp (I := I) (d.lieMapSubtypeVal X) := by
      simpa only [TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply] using
        map_lieExp d.subtypeVal X
    have hval : K.subtype (lieExp (I := IK) X) =
        lieExp (I := I) (eK X : LeftInvariantDerivation I G) := by
      change ((lieExp (I := IK) X : K) : G) = lieExp (I := I) (eK X : LeftInvariantDerivation I G)
      rw [← d.subtypeVal_apply, hmap, d.lieEquivLieSubalgebraOfSubgroup_apply]
    rw [hval, centerSubgroup_def]
    exact Subgroup.subset_closure ⟨(eK X : LeftInvariantDerivation I G), hmem_cent X, rfl⟩
  exact hle hg_img

end CompactRepairs

end Papers.arxiv_2302_00145

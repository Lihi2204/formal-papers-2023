module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.ExamplesCotangent
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Atlas

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Global Projective Cotangent Bundle `ℙ(T*Q)` for an Arbitrary Smooth Manifold `Q`

Constructs the global smooth manifold structure and principal `ℝˣ`-bundle quotient
`p : T*Q \ 0_Q → ℙ(T*Q)` for an arbitrary finite-dimensional smooth manifold `Q` of positive
dimension (`arXiv:2307.04177v3`, Example 2.3, Example 3.3, Example 4.5, Example 5.6, and Section
7.2).

## Main declarations

- `Papers.arxiv_2307_04177.ProjCotangent`: global projective cotangent bundle `ℙ(T*Q)` with fibers
  `ℙ ℝ (TangentSpace IQ q →L[ℝ] ℝ)`.
- `Papers.arxiv_2307_04177.slitCotangentProj`: canonical open quotient projection
  `T*Q \ 0_Q → ℙ(T*Q)`.
- `Papers.arxiv_2307_04177.ProjCotangent.instTopologicalSpace`,
  `Papers.arxiv_2307_04177.ProjCotangent.instT2Space`,
  `Papers.arxiv_2307_04177.ProjCotangent.instChartedSpace`,
  `Papers.arxiv_2307_04177.ProjCotangent.instIsManifold`: global Hausdorff smooth manifold
  structure on `ℙ(T*Q)` modelled on `IQ.prod 𝓘(ℝ, Fin (dim Q - 1) → ℝ)`.
- `Papers.arxiv_2307_04177.projCotangentQuotient`: global `SmoothPrincipalQuotient` for the
  `ℝˣ` fiberwise scaling action on `T*Q \ 0_Q` onto `ℙ(T*Q)`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Carrier `ProjCotangent`, quotient topology, open quotient map, and `T2Space` -/

/-- Total space of the global projective cotangent bundle `ℙ(T*Q)` of a manifold `Q`, whose fiber
over `q : Q` is `ℙ ℝ (TangentSpace IQ q →L[ℝ] ℝ)`. -/
@[ext]
structure ProjCotangent
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] where
  /-- Base point in `Q`. -/
  proj : Q
  /-- Projective covector line in `ℙ(T*_q Q)`. -/
  fiber : ℙ ℝ (TangentSpace IQ proj →L[ℝ] ℝ)

/-- Canonical projection `p : T*Q \ 0_Q → ℙ(T*Q)` sending `(q, α)` (`α ≠ 0`) to `(q, [α])`. -/
@[expose] def slitCotangentProj
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
    (z : SlitCotangent IQ Q) : ProjCotangent IQ Q :=
  ⟨z.val.proj, Projectivization.mk ℝ z.val.2 z.ne_zero⟩

@[simp] theorem slitCotangentProj_proj
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
    (z : SlitCotangent IQ Q) :
    (slitCotangentProj IQ Q z).proj = z.val.proj :=
  rfl

theorem surjective_slitCotangentProj
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] :
    Function.Surjective (slitCotangentProj IQ Q) := by
  rintro ⟨q, p⟩
  induction p using Projectivization.ind with
  | h α hα =>
      exact ⟨⟨TotalSpace.mk' (EQ →L[ℝ] ℝ) q α, hα⟩, rfl⟩

theorem slitCotangentProj_eq_iff
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
    (z₁ z₂ : SlitCotangent IQ Q) :
    slitCotangentProj IQ Q z₁ = slitCotangentProj IQ Q z₂ ↔ ∃ s : ℝˣ, s • z₁ = z₂ := by
  constructor
  · intro h
    rcases z₁ with ⟨⟨q₁, α₁⟩, h₁⟩
    rcases z₂ with ⟨⟨q₂, α₂⟩, h₂⟩
    have hq : q₁ = q₂ := congrArg ProjCotangent.proj h
    subst hq
    have hf : Projectivization.mk ℝ α₁ h₁ = Projectivization.mk ℝ α₂ h₂ :=
      (ProjCotangent.mk.inj h).2
    rw [Projectivization.mk_eq_mk_iff] at hf
    obtain ⟨s, hs⟩ := hf
    refine ⟨s⁻¹, SlitCotangent.ext <| CotangentBundle.ext rfl fun v ↦ ?_⟩
    change (s⁻¹ • α₁) v = α₂ v
    rw [← hs, inv_smul_smul]
  · rintro ⟨s, rfl⟩
    refine ProjCotangent.ext rfl ?_
    change Projectivization.mk ℝ z₁.val.2 _ = Projectivization.mk ℝ ((s : ℝ) • z₁.val.2) _
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨s⁻¹, by
      rw [Units.smul_def, Units.val_inv_eq_inv_val, ← smul_assoc, smul_eq_mul,
        inv_mul_cancel₀ s.ne_zero, one_smul]⟩

@[simp] theorem slitCotangentProj_units_smul
    {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q]
    (s : ℝˣ) (z : SlitCotangent IQ Q) :
    slitCotangentProj IQ Q (s • z) = slitCotangentProj IQ Q z :=
  (slitCotangentProj_eq_iff IQ Q (s • z) z).mpr ⟨s⁻¹, inv_smul_smul s z⟩

namespace ProjCotangent

section Topology

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ 1 Q]

/-- Quotient topology on `ProjCotangent IQ Q` coinduced from `SlitCotangent IQ Q` along
`slitCotangentProj`. -/
instance instTopologicalSpace : TopologicalSpace (ProjCotangent IQ Q) :=
  TopologicalSpace.coinduced (slitCotangentProj IQ Q) inferInstance

private lemma continuous_real_smul_cotangent (c : ℝ) :
    Continuous (fun z : CotangentBundle IQ Q ↦
      (⟨z.proj, c • z.2⟩ : CotangentBundle IQ Q)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let e := trivializationAt (EQ →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ) z₀.proj
  have hz₀_src : z₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hz₀_base : z₀.proj ∈ e.baseSet := e.mem_source.mp hz₀_src
  have hcont_base : ContinuousAt (fun z : CotangentBundle IQ Q ↦ z.proj) z₀ :=
    (FiberBundle.continuous_proj (EQ →L[ℝ] ℝ)
      (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ)).continuousAt
  have hcont_e : ContinuousAt (fun z : CotangentBundle IQ Q ↦ e z) z₀ :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hz₀_src)
  have hcont_pair : ContinuousAt (fun z : CotangentBundle IQ Q ↦ (z.proj, c • (e z).2)) z₀ :=
    hcont_base.prodMk ((continuous_const_smul c).continuousAt.comp
      (continuous_snd.continuousAt.comp hcont_e))
  have hmem_tgt : (z₀.proj, c • (e z₀).2) ∈ e.target := by
    rw [e.mem_target]
    exact hz₀_base
  have hcont_base_symm :
      ContinuousAt e.toOpenPartialHomeomorph.symm (z₀.proj, c • (e z₀).2) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.continuousAt (e.open_target.mem_nhds hmem_tgt)
  have hcont_symm : ContinuousAt
      (fun z : CotangentBundle IQ Q ↦
        e.toOpenPartialHomeomorph.symm (z.proj, c • (e z).2)) z₀ :=
    ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
      (f := fun z : CotangentBundle IQ Q ↦ (z.proj, c • (e z).2))
      hcont_base_symm hcont_pair
  refine hcont_symm.congr ?_
  filter_upwards [e.open_source.mem_nhds hz₀_src] with z hz_src
  have hz_base : z.proj ∈ e.baseSet := e.mem_source.mp hz_src
  have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hz_base) z.2
  have heq : e.toOpenPartialHomeomorph.symm (z.proj, c • (e z).2) =
      (⟨z.proj, e.symmₗ ℝ z.proj (c • (e z).2)⟩ : CotangentBundle IQ Q) := by
    rw [e.symmₗ_apply hz_base, e.mk_symm hz_base]
  rw [heq, ← hlin, ← map_smul, Trivialization.symmₗ_linearMapAt e hz_base]

private def unitsSmulHomeomorph (s : ℝˣ) :
    SlitCotangent IQ Q ≃ₜ SlitCotangent IQ Q where
  toFun z := s • z
  invFun z := s⁻¹ • z
  left_inv z := inv_smul_smul s z
  right_inv z := smul_inv_smul s z
  continuous_toFun := by
    rw [SlitCotangent.isOpenEmbedding_val.isInducing.continuous_iff]
    exact (continuous_real_smul_cotangent IQ Q s).comp SlitCotangent.isOpenEmbedding_val.continuous
  continuous_invFun := by
    rw [SlitCotangent.isOpenEmbedding_val.isInducing.continuous_iff]
    exact (continuous_real_smul_cotangent IQ Q (s⁻¹ : ℝˣ)).comp
      SlitCotangent.isOpenEmbedding_val.continuous

/-- The canonical projection `slitCotangentProj : T*Q \ 0_Q → ℙ(T*Q)` is an open quotient map. -/
theorem isOpenQuotientMap_slitCotangentProj :
    IsOpenQuotientMap (slitCotangentProj IQ Q) := by
  refine ⟨surjective_slitCotangentProj IQ Q, continuous_coinduced_rng, fun U hU ↦ ?_⟩
  rw [isOpen_coinduced]
  have hpre : slitCotangentProj IQ Q ⁻¹' (slitCotangentProj IQ Q '' U) =
      ⋃ s : ℝˣ, (unitsSmulHomeomorph IQ Q s) '' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨s, rfl⟩ := (slitCotangentProj_eq_iff IQ Q w z).mp hwz
      exact ⟨s, w, hw, rfl⟩
    · rintro ⟨s, w, hw, rfl⟩
      exact ⟨w, hw, (slitCotangentProj_units_smul IQ Q s w).symm⟩
  rw [hpre]
  exact isOpen_iUnion fun s ↦ (unitsSmulHomeomorph IQ Q s).isOpenMap U hU

theorem continuous_slitCotangentProj : Continuous (slitCotangentProj IQ Q) :=
  (isOpenQuotientMap_slitCotangentProj IQ Q).continuous

theorem continuous_proj : Continuous (ProjCotangent.proj : ProjCotangent IQ Q → Q) := by
  rw [(isOpenQuotientMap_slitCotangentProj IQ Q).isQuotientMap.continuous_iff]
  exact (FiberBundle.continuous_proj (EQ →L[ℝ] ℝ)
    (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ)).comp SlitCotangent.isOpenEmbedding_val.continuous

/-- Hausdorff separation on `ℙ(T*Q)` whenever `Q` is Hausdorff. -/
instance instT2Space [T2Space Q] : T2Space (ProjCotangent IQ Q) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_slitCotangentProj IQ Q)]
  have hopen : IsOpen {p : SlitCotangent IQ Q × SlitCotangent IQ Q |
      slitCotangentProj IQ Q p.1 ≠ slitCotangentProj IQ Q p.2} := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨z₁, z₂⟩ hne
    by_cases hq : z₁.val.proj = z₂.val.proj
    · let q₀ := z₁.val.proj
      let e₀ := trivializationAt (EQ →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ) q₀
      have hq₁ : z₁.val.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt _ _ q₀
      have hq₂ : z₂.val.proj ∈ e₀.baseSet := hq ▸ hq₁
      let Φ : SlitCotangent IQ Q → EQ →L[ℝ] ℝ := fun w ↦ (e₀ w.val).2
      have hΦ_cont : ContinuousOn Φ {w : SlitCotangent IQ Q | w.val.proj ∈ e₀.baseSet} := by
        have hv : ContinuousOn (fun w : SlitCotangent IQ Q ↦ (e₀ w.val).2)
            {w : SlitCotangent IQ Q | w.val.proj ∈ e₀.baseSet} := by
          have he : ContinuousOn e₀ e₀.source := e₀.continuousOn
          have hsub : Set.MapsTo SlitCotangent.val
              {w : SlitCotangent IQ Q | w.val.proj ∈ e₀.baseSet} e₀.source := by
            intro w hw
            rwa [e₀.mem_source]
          exact continuous_snd.comp_continuousOn
            (he.comp SlitCotangent.isOpenEmbedding_val.continuous.continuousOn hsub)
        exact hv
      have hΦ_ne : ∀ w : SlitCotangent IQ Q, w.val.proj ∈ e₀.baseSet → Φ w ≠ 0 := by
        intro w hw h0
        apply w.ne_zero
        have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e₀ hw) w.val.2
        have hlin0 : e₀.linearMapAt ℝ w.val.proj w.val.2 = 0 := by rw [hlin]; exact h0
        have hsym := congrArg (e₀.symmₗ ℝ w.val.proj) hlin0
        rwa [Trivialization.symmₗ_linearMapAt e₀ hw, map_zero] at hsym
      let p₁ : ℙ ℝ (EQ →L[ℝ] ℝ) := Projectivization.mk ℝ (Φ z₁) (hΦ_ne z₁ hq₁)
      let p₂ : ℙ ℝ (EQ →L[ℝ] ℝ) := Projectivization.mk ℝ (Φ z₂) (hΦ_ne z₂ hq₂)
      have hp_ne : p₁ ≠ p₂ := by
        intro hp
        apply hne
        rw [Projectivization.mk_eq_mk_iff] at hp
        obtain ⟨s, hs⟩ := hp
        rw [slitCotangentProj_eq_iff]
        rcases z₁ with ⟨⟨q₁, α₁⟩, h₁⟩
        rcases z₂ with ⟨⟨q₂, α₂⟩, h₂⟩
        dsimp only at hq
        subst hq
        refine ⟨s⁻¹, SlitCotangent.ext <| CotangentBundle.ext rfl fun v ↦ ?_⟩
        have hsmul : (e₀ ⟨q₁, (s⁻¹ : ℝ) • α₁⟩).2 = (s⁻¹ : ℝ) • Φ ⟨⟨q₁, α₁⟩, h₁⟩ :=
          Bundle.Trivialization.snd_apply_mk_smul e₀ hq₁ (s⁻¹ : ℝ) α₁
        have hlin1 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e₀ hq₁)
          ((s⁻¹ : ℝ) • α₁)
        have hlin2 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e₀ hq₂) α₂
        have he2 : (e₀ ⟨q₁, (s⁻¹ : ℝ) • α₁⟩).2 = (e₀ ⟨q₁, α₂⟩).2 := by
          rw [hsmul, ← hs, Units.smul_def, ← smul_assoc, smul_eq_mul,
            inv_mul_cancel₀ s.ne_zero, one_smul]
        have hlin_eq : e₀.linearMapAt ℝ q₁ ((s⁻¹ : ℝ) • α₁) = e₀.linearMapAt ℝ q₁ α₂ := by
          rw [hlin1, hlin2]; exact he2
        have hsym := congrArg (e₀.symmₗ ℝ q₁) hlin_eq
        simp only [Trivialization.symmₗ_linearMapAt e₀ hq₁] at hsym
        change ((s⁻¹ : ℝˣ) • α₁) v = α₂ v
        rw [Units.smul_def, Units.val_inv_eq_inv_val, hsym]
      obtain ⟨W₁, W₂, hW₁, hW₂, hp₁, hp₂, hdisj⟩ := t2_separation hp_ne
      let Ubase : Set (SlitCotangent IQ Q) := {w | w.val.proj ∈ e₀.baseSet}
      have hUbase : IsOpen Ubase :=
        e₀.open_baseSet.preimage
          ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
      let ψ : Ubase → ℙ ℝ (EQ →L[ℝ] ℝ) := fun w ↦
        Projectivization.mk ℝ (Φ w.1) (hΦ_ne w.1 w.2)
      have hψ_cont : Continuous ψ := by
        refine Projectivization.continuous_mk (continuousOn_iff_continuous_domRestrict.mp hΦ_cont)
          fun w ↦ hΦ_ne w.1 w.2
      let V₁ : Set (SlitCotangent IQ Q) := Subtype.val '' (ψ ⁻¹' W₁)
      let V₂ : Set (SlitCotangent IQ Q) := Subtype.val '' (ψ ⁻¹' W₂)
      have hV₁ : IsOpen V₁ := hUbase.isOpenEmbedding_subtypeVal.isOpenMap _ (hW₁.preimage hψ_cont)
      have hV₂ : IsOpen V₂ := hUbase.isOpenEmbedding_subtypeVal.isOpenMap _ (hW₂.preimage hψ_cont)
      refine ⟨V₁ ×ˢ V₂, ?_, hV₁.prod hV₂, ⟨⟨⟨z₁, hq₁⟩, hp₁, rfl⟩, ⟨⟨z₂, hq₂⟩, hp₂, rfl⟩⟩⟩
      rintro ⟨w₁, w₂⟩ ⟨⟨⟨w₁', hw₁'⟩, h1, rfl⟩, ⟨⟨w₂', hw₂'⟩, h2, rfl⟩⟩ hw_eq
      obtain ⟨s, hs⟩ := (slitCotangentProj_eq_iff IQ Q w₁' w₂').mp hw_eq
      have hproj_w : w₁'.val.proj = w₂'.val.proj := by
        simpa using congrArg (fun z : SlitCotangent IQ Q ↦ z.val.proj) hs
      have hΦ_eq : (s : ℝ) • Φ w₁' = Φ w₂' := by
        rcases w₁' with ⟨⟨qw₁, β₁⟩, hb₁⟩
        rcases w₂' with ⟨⟨qw₂, β₂⟩, hb₂⟩
        dsimp only at hproj_w
        subst hproj_w
        have hs_val : (s • (⟨⟨qw₁, β₁⟩, hb₁⟩ : SlitCotangent IQ Q)).val = ⟨qw₁, β₂⟩ :=
          congrArg SlitCotangent.val hs
        have hβ : (s : ℝ) • β₁ = β₂ := eq_of_heq (TotalSpace.mk.inj hs_val).2
        change (s : ℝ) • (e₀ ⟨qw₁, β₁⟩).2 = (e₀ ⟨qw₁, β₂⟩).2
        rw [← hβ]
        exact (Bundle.Trivialization.snd_apply_mk_smul e₀ hw₁' (s : ℝ) β₁).symm
      have hmk_eq : ψ ⟨w₁', hw₁'⟩ = ψ ⟨w₂', hw₂'⟩ := by
        change Projectivization.mk ℝ (Φ w₁') _ = Projectivization.mk ℝ (Φ w₂') _
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨s⁻¹, inv_smul_eq_iff.mpr hΦ_eq.symm⟩
      exact hdisj.le_bot ⟨h1, hmk_eq ▸ h2⟩
    · obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hq
      let V₁ : Set (SlitCotangent IQ Q) := {w | w.val.proj ∈ U₁}
      let V₂ : Set (SlitCotangent IQ Q) := {w | w.val.proj ∈ U₂}
      have hV₁ : IsOpen V₁ := hU₁.preimage
        ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
      have hV₂ : IsOpen V₂ := hU₂.preimage
        ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
      refine ⟨V₁ ×ˢ V₂, ?_, hV₁.prod hV₂, ⟨hz₁, hz₂⟩⟩
      rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩ hw_eq
      have hq_w : w₁.val.proj = w₂.val.proj := congrArg ProjCotangent.proj hw_eq
      exact hdisj.le_bot ⟨hw₁, hq_w ▸ hw₂⟩
  simpa [Set.compl_def, ne_eq] using hopen.isClosed_compl

end Topology

/-! ### 2. Smooth manifold atlas on `ProjCotangent IQ Q` and `projCotangentQuotient` -/

section Manifold

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [Nontrivial EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

private lemma dim_pos : 0 < Module.finrank ℝ EQ := Module.finrank_pos

private instance neZero_dim : NeZero (Module.finrank ℝ EQ) := ⟨(dim_pos (EQ := EQ)).ne'⟩

/-- Coordinate basis of `EQ` indexed by `Fin (Module.finrank ℝ EQ)`. -/
private def basisEQ : Module.Basis (Fin (Module.finrank ℝ EQ)) ℝ EQ :=
  Module.finBasis ℝ EQ

private def dualCoordLinearEquiv :
    (EQ →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ EQ) → ℝ) :=
  let b := basisEQ (EQ := EQ)
  { toFun := fun α i ↦ α (b i)
    invFun := fun v ↦ ∑ i, v i • (b.coord i).toContinuousLinearMap
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun α ↦ by
      ext x
      conv_rhs => rw [← b.sum_repr x]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', b.coord_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    right_inv := fun v ↦ by
      ext i
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', b.coord_apply, b.repr_self, Finsupp.single_apply,
        mul_ite, mul_one, mul_zero, eq_comm (a := i)]
      simp }

/-- Canonical continuous linear equivalence `(EQ →L[ℝ] ℝ) ≃L[ℝ] (Fin (dim EQ) → ℝ)`. -/
def dualCoordCLE : (EQ →L[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ EQ) → ℝ) :=
  (dualCoordLinearEquiv (EQ := EQ)).toContinuousLinearEquiv

/-- Reindexing equivalence `(Fin (dim EQ) → ℝ) ≃L[ℝ] (Fin (dim EQ - 1 + 1) → ℝ)`. -/
def reidxDualCLE :
    (Fin (Module.finrank ℝ EQ) → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ) :=
  (Projectivization.finSubOneAddOneLinearEquiv ℝ (Module.finrank ℝ EQ)).toContinuousLinearEquiv

private def combinedDualCLE :
    (EQ →L[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ) :=
  (dualCoordCLE (EQ := EQ)).trans (reidxDualCLE (EQ := EQ))

private abbrev eCot (q₀ : Q) :
    Trivialization (EQ →L[ℝ] ℝ) (π (EQ →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ)) :=
  trivializationAt (EQ →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace IQ q →L[ℝ] ℝ) q₀

/-- Restricted chart on `Q` around `q₀` whose domain lies inside `(eCot IQ Q q₀).baseSet`. -/
private def chartQ (q₀ : Q) : OpenPartialHomeomorph Q HQ where
  toFun := chartAt HQ q₀
  invFun := (chartAt HQ q₀).symm
  source := (chartAt HQ q₀).source ∩ (eCot IQ Q q₀).baseSet
  target := (chartAt HQ q₀).target ∩ (chartAt HQ q₀).symm ⁻¹' (eCot IQ Q q₀).baseSet
  map_source' q hq := ⟨(chartAt HQ q₀).map_source hq.1, by
    simpa only [Set.mem_preimage, (chartAt HQ q₀).left_inv hq.1] using hq.2⟩
  map_target' y hy := ⟨(chartAt HQ q₀).map_target hy.1, hy.2⟩
  left_inv' q hq := (chartAt HQ q₀).left_inv hq.1
  right_inv' y hy := (chartAt HQ q₀).right_inv hy.1
  open_source := (chartAt HQ q₀).open_source.inter (eCot IQ Q q₀).open_baseSet
  open_target := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hcont : ContinuousAt (chartAt HQ q₀).symm y :=
      (chartAt HQ q₀).continuousOn_invFun.continuousAt ((chartAt HQ q₀).open_target.mem_nhds hy.1)
    exact Filter.inter_mem ((chartAt HQ q₀).open_target.mem_nhds hy.1)
      (hcont.preimage_mem_nhds ((eCot IQ Q q₀).open_baseSet.mem_nhds hy.2))
  continuousOn_toFun := (chartAt HQ q₀).continuousOn.mono Set.inter_subset_left
  continuousOn_invFun := (chartAt HQ q₀).continuousOn_invFun.mono Set.inter_subset_left

omit [FiniteDimensional ℝ EQ] [Nontrivial EQ] in
private lemma mem_chartQ_source_self (q₀ : Q) : q₀ ∈ (chartQ IQ Q q₀).source :=
  ⟨mem_chart_source HQ q₀, mem_baseSet_trivializationAt _ _ q₀⟩

omit [FiniteDimensional ℝ EQ] [Nontrivial EQ] in
private lemma chartQ_symm_trans_contDiffOn (q₁ q₂ : Q) :
    ContDiffOn ℝ ∞ (IQ ∘ (chartQ IQ Q q₁).symm.trans (chartQ IQ Q q₂) ∘ IQ.symm)
      (IQ.symm ⁻¹' ((chartQ IQ Q q₁).symm.trans (chartQ IQ Q q₂)).source ∩ Set.range IQ) := by
  have hExt : ContMDiffOn 𝓘(ℝ, EQ) 𝓘(ℝ, EQ) ∞
      ((extChartAt IQ q₂) ∘ (extChartAt IQ q₁).symm)
      ((extChartAt IQ q₁).target ∩ (extChartAt IQ q₁).symm ⁻¹' (chartAt HQ q₂).source) :=
    ContMDiffOn.comp (contMDiffOn_extChartAt (I := IQ) (n := ∞) (x := q₂))
      ((contMDiffOn_extChartAt_symm (I := IQ) (n := ∞) q₁).mono Set.inter_subset_left)
      (fun _ hx ↦ hx.2)
  have hSub : (IQ.symm ⁻¹' ((chartQ IQ Q q₁).symm.trans (chartQ IQ Q q₂)).source ∩ Set.range IQ) ⊆
      (extChartAt IQ q₁).target ∩ (extChartAt IQ q₁).symm ⁻¹' (chartAt HQ q₂).source := by
    intro u hu
    have hu1 : IQ.symm u ∈ (chartAt HQ q₁).target := hu.1.1.1
    have hu2 : (chartAt HQ q₁).symm (IQ.symm u) ∈ (chartAt HQ q₂).source := hu.1.2.1
    refine ⟨?_, hu2⟩
    simp only [extChartAt_target, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨hu1, hu.2⟩
  have hEq : Set.EqOn ((extChartAt IQ q₂) ∘ (extChartAt IQ q₁).symm)
      (IQ ∘ (chartQ IQ Q q₁).symm.trans (chartQ IQ Q q₂) ∘ IQ.symm)
      (IQ.symm ⁻¹' ((chartQ IQ Q q₁).symm.trans (chartQ IQ Q q₂)).source ∩ Set.range IQ) := by
    intro u _
    rfl
  exact ((hExt.mono hSub).congr hEq).contDiffOn

private def fiberCLE (q₀ : Q) {q : Q} (hq : q ∈ (eCot IQ Q q₀).baseSet) :
    (TangentSpace IQ q →L[ℝ] ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ) :=
  ((eCot IQ Q q₀).continuousLinearEquivAt ℝ q hq).trans (combinedDualCLE (EQ := EQ))

/-- Local trivialization of the projective fiber `ℙ(T*_q Q)` in homogeneous coordinates over `q₀`.
-/
def fiberToProj (q₀ : Q) (p : ProjCotangent IQ Q) :
    ℙ ℝ (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ) :=
  @dite _ (p.proj ∈ (eCot IQ Q q₀).baseSet) (Classical.propDecidable _)
    (fun hp ↦ (fiberCLE IQ Q q₀ hp).mapProjectivization p.fiber)
    (fun _ ↦ Projectivization.mk ℝ (Pi.single 0 1) (by simp))

private lemma fiberToProj_of_mem (q₀ : Q) {p : ProjCotangent IQ Q}
    (hp : p.proj ∈ (eCot IQ Q q₀).baseSet) :
    fiberToProj IQ Q q₀ p = (fiberCLE IQ Q q₀ hp).mapProjectivization p.fiber := by
  dsimp only [fiberToProj]
  split_ifs with h
  · rfl
  · exact absurd hp h

private lemma fiberToProj_slitCotangentProj (q₀ : Q) {z : SlitCotangent IQ Q}
    (hz : z.val.proj ∈ (eCot IQ Q q₀).baseSet) :
    fiberToProj IQ Q q₀ (slitCotangentProj IQ Q z) =
      Projectivization.mk ℝ (combinedDualCLE (EQ := EQ) ((eCot IQ Q q₀) z.val).2)
        ((combinedDualCLE (EQ := EQ)).map_ne_zero_iff.mpr
          ((Bundle.Trivialization.snd_apply_ne_zero_iff ℝ (eCot IQ Q q₀) hz).mpr z.ne_zero)) := by
  rw [fiberToProj_of_mem IQ Q q₀ hz]
  change (fiberCLE IQ Q q₀ hz).mapProjectivization (Projectivization.mk ℝ z.val.2 z.ne_zero) = _
  rw [ContinuousLinearEquiv.mapProjectivization_mk]
  congr 1

private def fallbackFiber (q : Q) : ℙ ℝ (TangentSpace IQ q →L[ℝ] ℝ) :=
  Projectivization.mk ℝ
    ((eCot IQ Q q).symmL ℝ q ((combinedDualCLE (EQ := EQ)).symm (Pi.single 0 1)))
    (by
      intro h0
      have hb := mem_baseSet_trivializationAt (EQ →L[ℝ] ℝ)
        (fun x : Q ↦ TangentSpace IQ x →L[ℝ] ℝ) q
      have h1 := congrArg ((eCot IQ Q q).continuousLinearMapAt ℝ q) h0
      rw [(eCot IQ Q q).continuousLinearMapAt_symmL hb, map_zero] at h1
      have h2 := congrArg (combinedDualCLE (EQ := EQ)) h1
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
      exact absurd (congrFun h2 0) (by simp))

private def chartInvAux (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    (yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) : ProjCotangent IQ Q :=
  @dite _ ((chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet) (Classical.propDecidable _)
    (fun hq ↦
      ⟨(chartQ IQ Q q₀).symm yw.1,
        (fiberCLE IQ Q q₀ hq).symm.mapProjectivization
          (Projectivization.mk ℝ (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2)
            (Fin.insertNth_one_ne_zero i yw.2))⟩)
    (fun _ ↦ ⟨(chartQ IQ Q q₀).symm yw.1, fallbackFiber IQ Q ((chartQ IQ Q q₀).symm yw.1)⟩)

private lemma chartInvAux_of_mem (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    {yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)}
    (hq : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet) :
    chartInvAux IQ Q q₀ i yw =
      ⟨(chartQ IQ Q q₀).symm yw.1,
        (fiberCLE IQ Q q₀ hq).symm.mapProjectivization
          (Projectivization.mk ℝ (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2)
            (Fin.insertNth_one_ne_zero i yw.2))⟩ := by
  dsimp only [chartInvAux]
  split_ifs with h
  · rfl
  · exact absurd hq h

private lemma fiberToProj_chartInvAux (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    {yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)}
    (hq : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet) :
    fiberToProj IQ Q q₀ (chartInvAux IQ Q q₀ i yw) =
      Projectivization.mk ℝ (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2)
        (Fin.insertNth_one_ne_zero i yw.2) := by
  rw [chartInvAux_of_mem IQ Q q₀ i hq, fiberToProj_of_mem IQ Q q₀ hq]
  exact ContinuousLinearEquiv.mapProjectivization_apply_symm_apply _ _

private lemma chartInvAux_eq_slitCotangentProj (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    {yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)}
    (hq : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet) :
    chartInvAux IQ Q q₀ i yw =
      slitCotangentProj IQ Q
        ⟨(⟨(chartQ IQ Q q₀).symm yw.1,
            (eCot IQ Q q₀).symm ((chartQ IQ Q q₀).symm yw.1)
              ((combinedDualCLE (EQ := EQ)).symm (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2))⟩ :
            CotangentBundle IQ Q),
          (Bundle.Trivialization.symm_apply_ne_zero_iff ℝ (eCot IQ Q q₀) hq).mpr
            ((combinedDualCLE (EQ := EQ)).symm.map_ne_zero_iff.mpr
              (Fin.insertNth_one_ne_zero i yw.2))⟩ := by
  rw [chartInvAux_of_mem IQ Q q₀ i hq]
  refine ProjCotangent.ext rfl ?_
  simp only [slitCotangentProj, ContinuousLinearEquiv.mapProjectivization_mk]
  rfl

private lemma preimage_fiberToProj_eq (q₀ : Q) :
    let U := {z : SlitCotangent IQ Q | z.val.proj ∈ (eCot IQ Q q₀).baseSet}
    ∃ ψ : U → ℙ ℝ (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ),
      Continuous ψ ∧
      ∀ (z : SlitCotangent IQ Q) (hz : z.val.proj ∈ (eCot IQ Q q₀).baseSet),
        fiberToProj IQ Q q₀ (slitCotangentProj IQ Q z) = ψ ⟨z, hz⟩ := by
  let U : Set (SlitCotangent IQ Q) := {z | z.val.proj ∈ (eCot IQ Q q₀).baseSet}
  let Φ : SlitCotangent IQ Q → Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ :=
    fun z ↦ combinedDualCLE (EQ := EQ) ((eCot IQ Q q₀) z.val).2
  have hΦ_cont : ContinuousOn Φ U := by
    have he : ContinuousOn (eCot IQ Q q₀) (eCot IQ Q q₀).source := (eCot IQ Q q₀).continuousOn
    have hsub : Set.MapsTo SlitCotangent.val U (eCot IQ Q q₀).source := fun z hz ↦ by
      rwa [(eCot IQ Q q₀).mem_source]
    exact (combinedDualCLE (EQ := EQ)).continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn
        (he.comp SlitCotangent.isOpenEmbedding_val.continuous.continuousOn hsub))
  have hΦ_ne : ∀ z : U, Φ z.1 ≠ 0 := fun z ↦
    (combinedDualCLE (EQ := EQ)).map_ne_zero_iff.mpr
      ((Bundle.Trivialization.snd_apply_ne_zero_iff ℝ (eCot IQ Q q₀) z.2).mpr z.1.ne_zero)
  refine ⟨fun z ↦ Projectivization.mk ℝ (Φ z.1) (hΦ_ne z),
    Projectivization.continuous_mk (continuousOn_iff_continuous_domRestrict.mp hΦ_cont) hΦ_ne,
    fun z hz ↦ fiberToProj_slitCotangentProj IQ Q q₀ hz⟩

omit [FiniteDimensional ℝ EQ] [Nontrivial EQ] [IsManifold IQ ∞ Q] in
private lemma projCotangent_ext_fiber {q₁ q₂ : Q} (hq : q₁ = q₂)
    {f₁ : ℙ ℝ (TangentSpace IQ q₁ →L[ℝ] ℝ)} {f₂ : ℙ ℝ (TangentSpace IQ q₂ →L[ℝ] ℝ)}
    (hf : ∀ (h : q₁ = q₂), (h ▸ f₁ : ℙ ℝ (TangentSpace IQ q₂ →L[ℝ] ℝ)) = f₂) :
    (⟨q₁, f₁⟩ : ProjCotangent IQ Q) = ⟨q₂, f₂⟩ := by
  subst hq
  exact congrArg (ProjCotangent.mk q₁) (hf rfl)

/-- Local smooth chart on `ℙ(T*Q)` over `chartQ q₀` and projective coordinate chart `i`. -/
def projCotChart (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1)) :
    OpenPartialHomeomorph (ProjCotangent IQ Q)
      (ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) where
  toFun p := (chartQ IQ Q q₀ p.proj, Projectivization.affineChart i (fiberToProj IQ Q q₀ p))
  invFun := chartInvAux IQ Q q₀ i
  source := {p : ProjCotangent IQ Q |
    p.proj ∈ (chartQ IQ Q q₀).source ∧ fiberToProj IQ Q q₀ p ∈ Projectivization.affineOpen i}
  target := (chartQ IQ Q q₀).target ×ˢ Set.univ
  map_source' p hp := ⟨(chartQ IQ Q q₀).map_source hp.1, Set.mem_univ _⟩
  map_target' yw hyw := by
    have hq_src : (chartQ IQ Q q₀).symm yw.1 ∈ (chartQ IQ Q q₀).source :=
      (chartQ IQ Q q₀).map_target hyw.1
    have hq_base : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet := hq_src.2
    refine ⟨?_, ?_⟩
    · rw [chartInvAux_of_mem IQ Q q₀ i hq_base]
      exact hq_src
    · rw [fiberToProj_chartInvAux IQ Q q₀ i hq_base, Projectivization.mk_mem_affineOpen_iff]
      simp [Fin.insertNth_apply_same]
  left_inv' p hp := by
    have hq_left : (chartQ IQ Q q₀).symm (chartQ IQ Q q₀ p.proj) = p.proj :=
      (chartQ IQ Q q₀).left_inv hp.1
    have hp_base : p.proj ∈ (eCot IQ Q q₀).baseSet := hp.1.2
    have hq_base : (chartQ IQ Q q₀).symm (chartQ IQ Q q₀ p.proj) ∈ (eCot IQ Q q₀).baseSet := by
      rwa [hq_left]
    rw [chartInvAux_of_mem IQ Q q₀ i hq_base]
    have hmk : Projectivization.mk ℝ
        (Fin.insertNth (α := fun _ ↦ ℝ) i 1
          (Projectivization.affineChart i (fiberToProj IQ Q q₀ p)))
        (Fin.insertNth_one_ne_zero i _) = fiberToProj IQ Q q₀ p := by
      rw [← Projectivization.affineChart_symm_apply]
      exact (Projectivization.affineChart (K := ℝ) i).left_inv
        (by rw [Projectivization.affineChart_source]; exact hp.2)
    refine projCotangent_ext_fiber IQ Q hq_left fun h ↦ ?_
    have hcongr : ∀ {q₁ q₂ : Q} (h' : q₁ = q₂) (hq₁ : q₁ ∈ (eCot IQ Q q₀).baseSet)
        (hq₂ : q₂ ∈ (eCot IQ Q q₀).baseSet) (f : ℙ ℝ (TangentSpace IQ q₂ →L[ℝ] ℝ)),
        (h' ▸ (fiberCLE IQ Q q₀ hq₁).symm.mapProjectivization
          ((fiberCLE IQ Q q₀ hq₂).mapProjectivization f) :
          ℙ ℝ (TangentSpace IQ q₂ →L[ℝ] ℝ)) = f := by
      rintro q₁ q₂ rfl hq₁ hq₂ f
      induction f using Projectivization.ind with
      | h α hα =>
          rw [ContinuousLinearEquiv.mapProjectivization_mk,
            ContinuousLinearEquiv.mapProjectivization_mk]
          simp only [ContinuousLinearEquiv.symm_apply_apply]
    simp_rw [hmk, fiberToProj_of_mem IQ Q q₀ hp_base]
    exact hcongr h hq_base hp_base p.fiber
  right_inv' yw hyw := by
    have hq_src : (chartQ IQ Q q₀).symm yw.1 ∈ (chartQ IQ Q q₀).source :=
      (chartQ IQ Q q₀).map_target hyw.1
    have hq_base : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet := hq_src.2
    refine Prod.ext ?_ ?_
    · rw [chartInvAux_of_mem IQ Q q₀ i hq_base]
      exact (chartQ IQ Q q₀).right_inv hyw.1
    · rw [fiberToProj_chartInvAux IQ Q q₀ i hq_base]
      ext j
      simp [Projectivization.affineChart_mk, Fin.insertNth_apply_same]
  open_source := by
    rw [← (isOpenQuotientMap_slitCotangentProj IQ Q).isQuotientMap.isOpen_preimage]
    obtain ⟨ψ, hψ_cont, hψ_eq⟩ := preimage_fiberToProj_eq IQ Q q₀
    let U : Set (SlitCotangent IQ Q) := {z | z.val.proj ∈ (eCot IQ Q q₀).baseSet}
    have hU : IsOpen U := (eCot IQ Q q₀).open_baseSet.preimage
      ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
    let V : Set (SlitCotangent IQ Q) := Subtype.val '' (ψ ⁻¹' Projectivization.affineOpen i)
    have hV : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap _
      ((Projectivization.isOpen_affineOpen i).preimage hψ_cont)
    have hbase : IsOpen {z : SlitCotangent IQ Q | z.val.proj ∈ (chartQ IQ Q q₀).source} :=
      (chartQ IQ Q q₀).open_source.preimage
        ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
    have hpre : slitCotangentProj IQ Q ⁻¹' {p : ProjCotangent IQ Q |
        p.proj ∈ (chartQ IQ Q q₀).source ∧ fiberToProj IQ Q q₀ p ∈ Projectivization.affineOpen i} =
        {z : SlitCotangent IQ Q | z.val.proj ∈ (chartQ IQ Q q₀).source} ∩ V := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, slitCotangentProj_proj, Set.mem_inter_iff, V,
        Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, z, hz1.2, ?_, rfl⟩
        simpa [hψ_eq z hz1.2] using hz2
      · rintro ⟨hz1, w, hw, hwa, rfl⟩
        refine ⟨hz1, ?_⟩
        simpa [hψ_eq w hw] using hwa
    rw [hpre]
    exact hbase.inter hV
  open_target := (chartQ IQ Q q₀).open_target.prod isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prodMk
      ((chartQ IQ Q q₀).continuousOn.comp (continuous_proj IQ Q).continuousOn (fun _ hp ↦ hp.1)) ?_
    rw [continuousOn_iff]
    intro p₀ hp₀ t ht hpt
    let S := {p : ProjCotangent IQ Q |
      p.proj ∈ (chartQ IQ Q q₀).source ∧ fiberToProj IQ Q q₀ p ∈ Projectivization.affineOpen i}
    refine ⟨S ∩ (fun p ↦ Projectivization.affineChart i (fiberToProj IQ Q q₀ p)) ⁻¹' t, ?_,
      ⟨hp₀, hpt⟩, fun _ hp ↦ hp.1.2⟩
    rw [← (isOpenQuotientMap_slitCotangentProj IQ Q).isQuotientMap.isOpen_preimage]
    obtain ⟨ψ, hψ_cont, hψ_eq⟩ := preimage_fiberToProj_eq IQ Q q₀
    let U : Set (SlitCotangent IQ Q) := {z | z.val.proj ∈ (eCot IQ Q q₀).baseSet}
    have hU : IsOpen U := (eCot IQ Q q₀).open_baseSet.preimage
      ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
    let W : Set (ℙ ℝ (Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ)) :=
      Projectivization.affineOpen i ∩ Projectivization.affineChart i ⁻¹' t
    have hW : IsOpen W := by
      have h := (Projectivization.affineOpenPartialHomeomorph (K := ℝ) i).isOpen_inter_preimage ht
      simpa [W, Projectivization.affineOpenPartialHomeomorph_toPartialEquiv,
        Projectivization.coe_affineOpenPartialHomeomorph, Projectivization.affineChart_source] using
        h
    let V : Set (SlitCotangent IQ Q) := Subtype.val '' (ψ ⁻¹' W)
    have hV : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hψ_cont)
    have hbase : IsOpen {z : SlitCotangent IQ Q | z.val.proj ∈ (chartQ IQ Q q₀).source} :=
      (chartQ IQ Q q₀).open_source.preimage
        ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
    have hpre : slitCotangentProj IQ Q ⁻¹'
        (S ∩ (fun p ↦ Projectivization.affineChart i (fiberToProj IQ Q q₀ p)) ⁻¹' t) =
        {z : SlitCotangent IQ Q | z.val.proj ∈ (chartQ IQ Q q₀).source} ∩ V := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, slitCotangentProj_proj,
        S, V, W, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, hz3⟩
        refine ⟨hz1, z, hz1.2, ⟨?_, ?_⟩, rfl⟩
        · simpa [hψ_eq z hz1.2] using hz2
        · simpa [hψ_eq z hz1.2] using hz3
      · rintro ⟨hz1, w, hw, ⟨hw1, hw2⟩, rfl⟩
        refine ⟨⟨hz1, ?_⟩, ?_⟩
        · simpa [hψ_eq w hw] using hw1
        · simpa [hψ_eq w hw] using hw2
    rw [hpre]
    exact hbase.inter hV
  continuousOn_invFun := by
    let F : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ) → CotangentBundle IQ Q :=
      fun yw ↦ (⟨(chartQ IQ Q q₀).symm yw.1,
        (eCot IQ Q q₀).symm ((chartQ IQ Q q₀).symm yw.1)
          ((combinedDualCLE (EQ := EQ)).symm
            (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2))⟩ : CotangentBundle IQ Q)
    have hF_cont : ContinuousOn F ((chartQ IQ Q q₀).target ×ˢ Set.univ) := by
      have hins : Continuous fun w : Fin (Module.finrank ℝ EQ - 1) → ℝ ↦
          Fin.insertNth (α := fun _ ↦ ℝ) i 1 w :=
        ((contDiff_const (𝕜 := ℝ) (n := ∞) (c := (1 : ℝ))).finInsertNth (F := fun _ ↦ ℝ) i
          contDiff_id).continuous
      have hpair : ContinuousOn
          (fun yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
            ((chartQ IQ Q q₀).symm yw.1,
              (combinedDualCLE (EQ := EQ)).symm (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2)))
          ((chartQ IQ Q q₀).target ×ˢ Set.univ) :=
        ((chartQ IQ Q q₀).continuousOn_invFun.comp continuousOn_fst
          (fun _ (hy : _ ∈ (chartQ IQ Q q₀).target ×ˢ Set.univ) ↦ hy.1)).prodMk
          (((combinedDualCLE (EQ := EQ)).symm.continuous.comp hins).comp_continuousOn
            continuousOn_snd)
      refine (eCot IQ Q q₀).continuousOn_symm.comp hpair fun yw hy ↦ ?_
      exact ⟨((chartQ IQ Q q₀).map_target hy.1).2, Set.mem_univ _⟩
    rw [continuousOn_iff]
    intro yw₀ hyw₀ t ht hyt
    have hq₀_base : (chartQ IQ Q q₀).symm yw₀.1 ∈ (eCot IQ Q q₀).baseSet :=
      ((chartQ IQ Q q₀).map_target hyw₀.1).2
    have hne₀ : (F yw₀).2 ≠ 0 :=
      (Bundle.Trivialization.symm_apply_ne_zero_iff ℝ (eCot IQ Q q₀) hq₀_base).mpr
        ((combinedDualCLE (EQ := EQ)).symm.map_ne_zero_iff.mpr
          (Fin.insertNth_one_ne_zero i yw₀.2))
    let p₀ : SlitCotangent IQ Q := ⟨F yw₀, hne₀⟩
    have hp₀_t : p₀ ∈ slitCotangentProj IQ Q ⁻¹' t := by
      have heq := chartInvAux_eq_slitCotangentProj IQ Q q₀ i hq₀_base
      simpa [p₀, F, heq] using hyt
    let U : Set (CotangentBundle IQ Q) :=
      SlitCotangent.val '' (slitCotangentProj IQ Q ⁻¹' t)
    have hU : IsOpen U :=
      SlitCotangent.isOpenEmbedding_val.isOpenMap _
        (ht.preimage (continuous_slitCotangentProj IQ Q))
    obtain ⟨u, hu, hyw₀_u, hu_sub⟩ :=
      continuousOn_iff.mp hF_cont yw₀ hyw₀ U hU ⟨p₀, hp₀_t, rfl⟩
    refine ⟨u, hu, hyw₀_u, fun yw hyw ↦ ?_⟩
    obtain ⟨z, hz_t, hz_val⟩ := hu_sub hyw
    have hq_base : (chartQ IQ Q q₀).symm yw.1 ∈ (eCot IQ Q q₀).baseSet :=
      ((chartQ IQ Q q₀).map_target hyw.2.1).2
    have heq := chartInvAux_eq_slitCotangentProj IQ Q q₀ i hq_base
    have hzeq : z = ⟨F yw,
        (Bundle.Trivialization.symm_apply_ne_zero_iff ℝ (eCot IQ Q q₀) hq_base).mpr
          ((combinedDualCLE (EQ := EQ)).symm.map_ne_zero_iff.mpr
            (Fin.insertNth_one_ne_zero i yw.2))⟩ :=
      SlitCotangent.ext hz_val
    simpa only [Set.mem_preimage, heq, hzeq] using hz_t

@[simp]
private theorem projCotChart_source (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1)) :
    (projCotChart IQ Q q₀ i).source = {p : ProjCotangent IQ Q |
      p.proj ∈ (chartQ IQ Q q₀).source ∧
        fiberToProj IQ Q q₀ p ∈ Projectivization.affineOpen i} :=
  rfl

@[simp]
private theorem projCotChart_apply (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    (p : ProjCotangent IQ Q) :
    projCotChart IQ Q q₀ i p =
      (chartQ IQ Q q₀ p.proj, Projectivization.affineChart i (fiberToProj IQ Q q₀ p)) :=
  rfl

@[simp]
private theorem projCotChart_symm_apply (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1))
    (yw : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) :
    (projCotChart IQ Q q₀ i).symm yw = chartInvAux IQ Q q₀ i yw :=
  rfl

/-- Smooth charted-space atlas on `ℙ(T*Q)` modeled on `HQ × Fin (dim EQ - 1) → ℝ`. -/
instance instChartedSpace :
    ChartedSpace (ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) (ProjCotangent IQ Q) where
  atlas := Set.range fun qi : Q × Fin (Module.finrank ℝ EQ - 1 + 1) ↦
    projCotChart IQ Q qi.1 qi.2
  chartAt p :=
    projCotChart IQ Q p.proj
      (Projectivization.exists_mem_affineOpen (fiberToProj IQ Q p.proj p)).choose
  mem_chart_source p := by
    rw [projCotChart_source]
    exact ⟨mem_chartQ_source_self IQ Q p.proj,
      (Projectivization.exists_mem_affineOpen (fiberToProj IQ Q p.proj p)).choose_spec⟩
  chart_mem_atlas p := ⟨(p.proj, _), rfl⟩

theorem mem_atlas_iff
    (e : OpenPartialHomeomorph (ProjCotangent IQ Q)
      (ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ))) :
    e ∈ atlas (ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) (ProjCotangent IQ Q) ↔
      ∃ qi : Q × Fin (Module.finrank ℝ EQ - 1 + 1), projCotChart IQ Q qi.1 qi.2 = e :=
  Iff.rfl

theorem projCotChart_mem_atlas (q₀ : Q) (i : Fin (Module.finrank ℝ EQ - 1 + 1)) :
    projCotChart IQ Q q₀ i ∈
      atlas (ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ)) (ProjCotangent IQ Q) :=
  ⟨(q₀, i), rfl⟩

private def transCoordPhi (q₁ q₂ : Q) (i₁ : Fin (Module.finrank ℝ EQ - 1 + 1))
    (yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ)) : Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ :=
  combinedDualCLE (EQ := EQ)
    ((eCot IQ Q q₁).coordChangeL ℝ (eCot IQ Q q₂) ((chartQ IQ Q q₁).symm (IQ.symm yw.1))
      ((combinedDualCLE (EQ := EQ)).symm (Fin.insertNth (α := fun _ ↦ ℝ) i₁ 1 yw.2)))

/-- Smooth manifold structure on `ℙ(T*Q)` for any smooth finite-dimensional manifold `Q` of
positive dimension. -/
instance instIsManifold :
    IsManifold (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) ∞ (ProjCotangent IQ Q) := by
  let Iprod := IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)
  refine isManifold_of_contDiffOn Iprod ∞ (ProjCotangent IQ Q) ?_
  intro e₁ e₂ he₁ he₂
  rw [mem_atlas_iff] at he₁ he₂
  rcases he₁ with ⟨⟨q₁, i₁⟩, rfl⟩
  rcases he₂ with ⟨⟨q₂, i₂⟩, rfl⟩
  let S := Iprod.symm ⁻¹' ((projCotChart IQ Q q₁ i₁).symm.trans
    (projCotChart IQ Q q₂ i₂)).source ∩ Set.range Iprod
  have hS_base1 : ∀ yw ∈ S, (chartQ IQ Q q₁).symm (IQ.symm yw.1) ∈ (eCot IQ Q q₁).baseSet :=
    fun yw hyw ↦ ((chartQ IQ Q q₁).map_target hyw.1.1.1).2
  have hS_base2 : ∀ yw ∈ S, (chartQ IQ Q q₁).symm (IQ.symm yw.1) ∈ (eCot IQ Q q₂).baseSet := by
    intro yw hyw
    have hmem : (projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw) ∈
        (projCotChart IQ Q q₂ i₂).source := hyw.1.2
    rw [projCotChart_symm_apply, chartInvAux_of_mem IQ Q q₁ i₁ (hS_base1 yw hyw),
      projCotChart_source] at hmem
    exact hmem.1.2
  have hfst : ContDiffOn ℝ ∞
      (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
        IQ ((chartQ IQ Q q₂) ((chartQ IQ Q q₁).symm (IQ.symm yw.1)))) S := by
    have hq := chartQ_symm_trans_contDiffOn IQ Q q₁ q₂
    refine hq.comp contDiffOn_fst fun yw hyw ↦ ?_
    have hmem : (projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw) ∈
        (projCotChart IQ Q q₂ i₂).source := hyw.1.2
    rw [projCotChart_symm_apply, chartInvAux_of_mem IQ Q q₁ i₁ (hS_base1 yw hyw),
      projCotChart_source] at hmem
    refine ⟨⟨hyw.1.1.1, hmem.1⟩, ?_⟩
    have hr : (⟨yw.1, yw.2⟩ : EQ × _) ∈ Set.range Iprod := hyw.2
    rcases hr with ⟨⟨x, w⟩, hxw⟩
    exact ⟨x, congrArg Prod.fst hxw⟩
  have hq_map : ContMDiffOn 𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ)) IQ ∞
      (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
        (chartQ IQ Q q₁).symm (IQ.symm yw.1)) S := by
    have hSub : Set.MapsTo Prod.fst S (extChartAt IQ q₁).target := by
      intro yw hyw
      have hmem1 : IQ.symm yw.1 ∈ (chartAt HQ q₁).target := hyw.1.1.1.1
      have hmem2 : yw.1 ∈ Set.range IQ := by
        rcases hyw.2 with ⟨⟨x, _⟩, hxw⟩
        exact ⟨x, congrArg Prod.fst hxw⟩
      simp only [extChartAt_target, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨hmem1, hmem2⟩
    refine ((contMDiffOn_extChartAt_symm (I := IQ) q₁).comp
      contDiff_fst.contMDiff.contMDiffOn hSub).congr ?_
    intro _ _
    rfl
  have hcoord : ContMDiffOn 𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ))
      𝓘(ℝ, (EQ →L[ℝ] ℝ) →L[ℝ] (EQ →L[ℝ] ℝ)) ∞
      (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
        ((eCot IQ Q q₁).coordChangeL ℝ (eCot IQ Q q₂) ((chartQ IQ Q q₁).symm (IQ.symm yw.1)) :
          (EQ →L[ℝ] ℝ) →L[ℝ] (EQ →L[ℝ] ℝ))) S :=
    hq_map.coordChangeL hS_base1 hS_base2
  have hvec : ContMDiffOn 𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ))
      𝓘(ℝ, EQ →L[ℝ] ℝ) ∞
      (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
        (combinedDualCLE (EQ := EQ)).symm (Fin.insertNth (α := fun _ ↦ ℝ) i₁ 1 yw.2)) S :=
    (combinedDualCLE (EQ := EQ)).symm.contDiff.contMDiff.comp_contMDiffOn
      (((contDiff_const (c := (1 : ℝ))).finInsertNth (F := fun _ ↦ ℝ) i₁
        contDiff_id).contMDiff.comp_contMDiffOn contDiff_snd.contMDiff.contMDiffOn)
  have hPhi : ContDiffOn ℝ ∞ (transCoordPhi IQ Q q₁ q₂ i₁) S :=
    ((combinedDualCLE (EQ := EQ)).contDiff.contMDiff.comp_contMDiffOn
      (hcoord.clm_apply hvec)).contDiffOn
  have hfib_eq : ∀ yw ∈ S,
      fiberToProj IQ Q q₂ ((projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw)) =
        Projectivization.mk ℝ (transCoordPhi IQ Q q₁ q₂ i₁ yw) (by
          intro h0
          have h1 := (combinedDualCLE (EQ := EQ)).injective (h0.trans (map_zero _).symm)
          have h2 := ((eCot IQ Q q₁).coordChangeL ℝ (eCot IQ Q q₂)
            ((chartQ IQ Q q₁).symm (IQ.symm yw.1))).injective (h1.trans (map_zero _).symm)
          have h3 := (combinedDualCLE (EQ := EQ)).symm.injective (h2.trans (map_zero _).symm)
          exact Fin.insertNth_one_ne_zero i₁ yw.2 h3) := by
    intro yw hyw
    have hq₁ := hS_base1 yw hyw
    have hq₂ := hS_base2 yw hyw
    rw [projCotChart_symm_apply, chartInvAux_of_mem IQ Q q₁ i₁ hq₁, fiberToProj_of_mem IQ Q q₂ hq₂]
    change (fiberCLE IQ Q q₂ hq₂).mapProjectivization
        ((fiberCLE IQ Q q₁ hq₁).symm.mapProjectivization _) = _
    rw [ContinuousLinearEquiv.mapProjectivization_mk,
      ContinuousLinearEquiv.mapProjectivization_mk]
    congr 1
    dsimp only [transCoordPhi, fiberCLE]
    change (combinedDualCLE (EQ := EQ))
        ((eCot IQ Q q₂).continuousLinearEquivAt ℝ ((chartQ IQ Q q₁).symm (IQ.symm yw.1)) hq₂
          (((eCot IQ Q q₁).continuousLinearEquivAt ℝ ((chartQ IQ Q q₁).symm (IQ.symm yw.1))
            hq₁).symm
            ((combinedDualCLE (EQ := EQ)).symm
              (Fin.insertNth (α := fun _ ↦ ℝ) i₁ 1 yw.2)))) = _
    congr 1
    have htriv := Bundle.Trivialization.continuousLinearEquivAt_trans_coordChangeL ℝ
      (eCot IQ Q q₁) (eCot IQ Q q₂) hq₁ hq₂
    have happ := congrArg
      (fun f : ((TangentSpace IQ ((chartQ IQ Q q₁).symm (IQ.symm yw.1)) →L[ℝ] ℝ) ≃L[ℝ]
          (EQ →L[ℝ] ℝ)) ↦
        f (((eCot IQ Q q₁).continuousLinearEquivAt ℝ
          ((chartQ IQ Q q₁).symm (IQ.symm yw.1)) hq₁).symm
          ((combinedDualCLE (EQ := EQ)).symm (Fin.insertNth (α := fun _ ↦ ℝ) i₁ 1 yw.2)))) htriv
    simpa [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      (eCot IQ Q q₁).apply_mk_symm hq₁] using happ.symm
  have hPhi_ne : ∀ yw ∈ S, transCoordPhi IQ Q q₁ q₂ i₁ yw i₂ ≠ 0 := by
    intro yw hyw
    have haff : fiberToProj IQ Q q₂ ((projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw)) ∈
        Projectivization.affineOpen i₂ := hyw.1.2.2
    rw [hfib_eq yw hyw, Projectivization.mk_mem_affineOpen_iff] at haff
    exact haff
  have hsnd : ContDiffOn ℝ ∞ (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
      fun j : Fin (Module.finrank ℝ EQ - 1) ↦
        transCoordPhi IQ Q q₁ q₂ i₁ yw (i₂.succAbove j) /
          transCoordPhi IQ Q q₁ q₂ i₁ yw i₂) S :=
    contDiffOn_pi.2 fun j ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) (i₂.succAbove j)).contDiffOn (s := Set.univ).comp hPhi
        (fun _ _ ↦ Set.mem_univ _)).div
        ((contDiff_apply ℝ (fun _ ↦ ℝ) i₂).contDiffOn (s := Set.univ).comp hPhi
          (fun _ _ ↦ Set.mem_univ _)) hPhi_ne
  refine (hfst.prodMk hsnd).congr fun yw hyw ↦ ?_
  have hq₁ := hS_base1 yw hyw
  refine Prod.ext ?_ ?_
  · change IQ ((chartQ IQ Q q₂)
        ((projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw)).proj) = _
    rw [projCotChart_symm_apply, chartInvAux_of_mem IQ Q q₁ i₁ hq₁]
    rfl
  · ext j
    change Projectivization.affineChart i₂
        (fiberToProj IQ Q q₂ ((projCotChart IQ Q q₁ i₁).symm (Iprod.symm yw))) j = _
    rw [hfib_eq yw hyw, Projectivization.affineChart_mk]

/-- `ℙ(T*Q)` is boundaryless whenever the base model `IQ` is boundaryless. -/
instance instBoundarylessManifold [IQ.Boundaryless] :
    BoundarylessManifold (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ))
      (ProjCotangent IQ Q) :=
  inferInstance

end Manifold

end ProjCotangent

section ProjCotangentQuotient

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [Nontrivial EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

private lemma contMDiff_slitCotangentProj :
    ContMDiff (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
      (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) ∞ (slitCotangentProj IQ Q) := by
  let IP := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)
  let IK := IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)
  intro z₀
  rw [contMDiffAt_iff]
  refine ⟨(ProjCotangent.continuous_slitCotangentProj IQ Q).continuousAt, ?_⟩
  let p₀ := slitCotangentProj IQ Q z₀
  let q₀ := z₀.val.proj
  let i₀ := (Projectivization.exists_mem_affineOpen
    (ProjCotangent.fiberToProj IQ Q q₀ p₀)).choose
  let e₀ := ProjCotangent.eCot IQ Q q₀
  have hq₀_base : z₀.val.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt _ _ q₀
  have hz₀_e : z₀.val ∈ e₀.source := e₀.mem_source.mpr hq₀_base
  have hval_z₀ : ContMDiffAt IP (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ SlitCotangent.val z₀ :=
    SlitCotangent.contMDiff_val z₀
  have he_snd : ContMDiffAt IP 𝓘(ℝ, EQ →L[ℝ] ℝ) ∞
      (fun z : SlitCotangent IQ Q ↦ (e₀ z.val).2) z₀ :=
    (contMDiffAt_snd (I := IQ) (J := 𝓘(ℝ, EQ →L[ℝ] ℝ))).comp z₀
      ((e₀.contMDiffAt (IB := IQ) hz₀_e).comp z₀ hval_z₀)
  have hcomb : ContMDiffAt IP 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ) ∞
      (fun z : SlitCotangent IQ Q ↦ (ProjCotangent.combinedDualCLE (EQ := EQ)) (e₀ z.val).2)
      z₀ :=
    (ProjCotangent.combinedDualCLE (EQ := EQ)).contDiff.contMDiff.contMDiffAt.comp z₀ he_snd
  have hi₀_mem : ProjCotangent.fiberToProj IQ Q q₀ p₀ ∈ Projectivization.affineOpen i₀ :=
    (Projectivization.exists_mem_affineOpen (ProjCotangent.fiberToProj IQ Q q₀ p₀)).choose_spec
  have hi₀_ne :
      (ProjCotangent.combinedDualCLE (EQ := EQ)) (e₀ z₀.val).2 i₀ ≠ 0 := by
    have hfib := ProjCotangent.fiberToProj_slitCotangentProj IQ Q q₀ hq₀_base
    rw [hfib, Projectivization.mk_mem_affineOpen_iff] at hi₀_mem
    exact hi₀_mem
  have hfst : ContDiffWithinAt ℝ ∞
      (fun u ↦ (extChartAt IQ q₀) ((extChartAt IP z₀).symm u).val.proj)
      (Set.range IP) (extChartAt IP z₀ z₀) := by
    have hproj : ContMDiffAt IP IQ ∞ (fun z : SlitCotangent IQ Q ↦ z.val.proj) z₀ :=
      (Bundle.contMDiff_proj _ z₀.val).comp z₀ hval_z₀
    have hcomp := (contMDiffAt_extChartAt (I := IQ) (x := q₀)).comp z₀ hproj
    exact (contMDiffAt_iff.mp hcomp).2
  have hsnd : ContDiffWithinAt ℝ ∞
      (fun u ↦ fun j : Fin (Module.finrank ℝ EQ - 1) ↦
        (ProjCotangent.combinedDualCLE (EQ := EQ))
          (e₀ ((extChartAt IP z₀).symm u).val).2 (i₀.succAbove j) /
          (ProjCotangent.combinedDualCLE (EQ := EQ))
          (e₀ ((extChartAt IP z₀).symm u).val).2 i₀)
      (Set.range IP) (extChartAt IP z₀ z₀) := by
    have hratio : ContMDiffAt IP 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ) ∞
        (fun z : SlitCotangent IQ Q ↦ fun j : Fin (Module.finrank ℝ EQ - 1) ↦
          (ProjCotangent.combinedDualCLE (EQ := EQ)) (e₀ z.val).2 (i₀.succAbove j) /
            (ProjCotangent.combinedDualCLE (EQ := EQ)) (e₀ z.val).2 i₀) z₀ :=
      contMDiffAt_pi_module_iff.mpr fun j ↦
        ((contDiff_apply ℝ (fun _ ↦ ℝ) (i₀.succAbove j)).contDiffAt.contMDiffAt.comp z₀
          hcomb).div₀
          ((contDiff_apply ℝ (fun _ ↦ ℝ) i₀).contDiffAt.contMDiffAt.comp z₀ hcomb) hi₀_ne
    exact (contMDiffAt_iff.mp hratio).2
  have hprod := hfst.prodMk hsnd
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · have hopen_pre : IsOpen {z : SlitCotangent IQ Q | z.val.proj ∈ e₀.baseSet} :=
      e₀.open_baseSet.preimage
        ((FiberBundle.continuous_proj _ _).comp SlitCotangent.isOpenEmbedding_val.continuous)
    have hmem_pre : (extChartAt IP z₀).symm (extChartAt IP z₀ z₀) ∈
        {z : SlitCotangent IQ Q | z.val.proj ∈ e₀.baseSet} := by
      rw [(extChartAt IP z₀).left_inv (mem_extChartAt_source z₀)]
      exact hq₀_base
    filter_upwards [nhdsWithin_le_nhds
      ((continuousAt_extChartAt_symm (I := IP) z₀).preimage_mem_nhds
        (hopen_pre.mem_nhds hmem_pre))] with u hu
    have hz_base : ((extChartAt IP z₀).symm u).val.proj ∈ e₀.baseSet := hu
    have hfib := ProjCotangent.fiberToProj_slitCotangentProj IQ Q q₀ hz_base
    refine Prod.ext rfl ?_
    ext j
    change (Projectivization.affineChart i₀ (ProjCotangent.fiberToProj IQ Q q₀
      (slitCotangentProj IQ Q ((extChartAt IP z₀).symm u)))) j = _
    rw [hfib, Projectivization.affineChart_mk]
  · dsimp only [Function.comp_def]
    rw [(extChartAt IP z₀).left_inv (mem_extChartAt_source z₀)]
    refine Prod.ext rfl ?_
    ext j
    have hfib := ProjCotangent.fiberToProj_slitCotangentProj IQ Q q₀ hq₀_base
    change Projectivization.affineChart i₀ (ProjCotangent.fiberToProj IQ Q q₀ p₀) j = _
    rw [hfib, Projectivization.affineChart_mk]

/-- Global smooth principal `ℝˣ`-quotient `p : T*Q \ 0_Q → ℙ(T*Q)` for an arbitrary smooth
finite-dimensional manifold `Q` of positive dimension (Examples 2.3, 3.3). -/
def projCotangentQuotient :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ
      (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) (SlitCotangent IQ Q)
      (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)) (ProjCotangent IQ Q) where
  proj := slitCotangentProj IQ Q
  contMDiff_proj := contMDiff_slitCotangentProj IQ Q
  surjective_proj := surjective_slitCotangentProj IQ Q
  proj_smul := slitCotangentProj_units_smul IQ Q
  exists_smul_eq h := (slitCotangentProj_eq_iff IQ Q _ _).mp h
  smul_injective {s₁ s₂ z} h := by
    have hval : (s₁ : ℝ) • z.val.2 = (s₂ : ℝ) • z.val.2 := by
      have h1 := congrArg SlitCotangent.val h
      exact eq_of_heq (TotalSpace.mk.inj h1).2
    exact Units.ext (smul_left_injective ℝ z.ne_zero hval)
  exists_local_section p₀ := by
    let q₀ := p₀.proj
    let e₀ := ProjCotangent.eCot IQ Q q₀
    let i := (Projectivization.exists_mem_affineOpen (ProjCotangent.fiberToProj IQ Q q₀ p₀)).choose
    have hi : ProjCotangent.fiberToProj IQ Q q₀ p₀ ∈ Projectivization.affineOpen i :=
      (Projectivization.exists_mem_affineOpen (ProjCotangent.fiberToProj IQ Q q₀ p₀)).choose_spec
    let ch := ProjCotangent.projCotChart IQ Q q₀ i
    let U : Set (ProjCotangent IQ Q) := ch.source
    let F : ModelProd HQ (Fin (Module.finrank ℝ EQ - 1) → ℝ) → CotangentBundle IQ Q :=
      fun yw ↦ (⟨(ProjCotangent.chartQ IQ Q q₀).symm yw.1,
        e₀.symm ((ProjCotangent.chartQ IQ Q q₀).symm yw.1)
          ((ProjCotangent.combinedDualCLE (EQ := EQ)).symm
            (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2))⟩ : CotangentBundle IQ Q)
    let σ₀ : ProjCotangent IQ Q → CotangentBundle IQ Q := fun p ↦ F (ch p)
    let σ : ProjCotangent IQ Q → SlitCotangent IQ Q := fun p ↦
      @dite _ ((σ₀ p).2 ≠ 0) (Classical.propDecidable _)
        (fun h ↦ ⟨σ₀ p, h⟩)
        (fun _ ↦ ⟨⟨p.proj, (ProjCotangent.eCot IQ Q p.proj).symmL ℝ p.proj
          ((ProjCotangent.combinedDualCLE (EQ := EQ)).symm (Pi.single 0 1))⟩, by
            intro h0
            have hb := mem_baseSet_trivializationAt (EQ →L[ℝ] ℝ)
              (fun x : Q ↦ TangentSpace IQ x →L[ℝ] ℝ) p.proj
            have h1 := congrArg
              ((ProjCotangent.eCot IQ Q p.proj).continuousLinearMapAt ℝ p.proj) h0
            rw [(ProjCotangent.eCot IQ Q p.proj).continuousLinearMapAt_symmL hb, map_zero] at h1
            have h2 := congrArg (ProjCotangent.combinedDualCLE (EQ := EQ)) h1
            rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
            exact absurd (congrFun h2 0) (by simp)⟩)
    have hσ₀_ne : ∀ p ∈ U, (σ₀ p).2 ≠ 0 := by
      intro p hp
      have hq_base : (ProjCotangent.chartQ IQ Q q₀).symm (ch p).1 ∈ e₀.baseSet :=
        ((ProjCotangent.chartQ IQ Q q₀).map_target (ch.map_source hp).1).2
      exact (Bundle.Trivialization.symm_apply_ne_zero_iff ℝ e₀ hq_base).mpr
        ((ProjCotangent.combinedDualCLE (EQ := EQ)).symm.map_ne_zero_iff.mpr
          (Fin.insertNth_one_ne_zero i (ch p).2))
    have hσ_eq : ∀ (p : ProjCotangent IQ Q) (hp : p ∈ U), σ p = ⟨σ₀ p, hσ₀_ne p hp⟩ :=
      fun p hp ↦ by
        dsimp only [σ]
        split_ifs with h
        · rfl
        · exact absurd (hσ₀_ne p hp) h
    have hσ_smooth : ContMDiffOn
        (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ))
        (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ σ U := by
      let Iprod := IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ)
      have hch_mem : ch ∈ IsManifold.maximalAtlas Iprod ∞ (ProjCotangent IQ Q) :=
        IsManifold.subset_maximalAtlas (I := Iprod) (n := ∞) (M := ProjCotangent IQ Q)
          (ProjCotangent.projCotChart_mem_atlas IQ Q q₀ i)
      have hch_smooth : ContMDiffOn Iprod
          𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ)) ∞
          (fun p ↦ Iprod (ch p)) U :=
        Iprod.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hch_mem)
      let S₀ : Set (EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ)) :=
        (IQ.symm ⁻¹' (ProjCotangent.chartQ IQ Q q₀).target ∩ Set.range IQ) ×ˢ Set.univ
      have hq_inv : ContMDiffOn 𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ)) IQ ∞
          (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
            (ProjCotangent.chartQ IQ Q q₀).symm (IQ.symm yw.1)) S₀ := by
        have hSub : Set.MapsTo Prod.fst S₀ (extChartAt IQ q₀).target := by
          rintro ⟨y, w⟩ ⟨⟨hy1, hy2⟩, _⟩
          rw [extChartAt_target]
          exact ⟨hy1.1, hy2⟩
        exact ((contMDiffOn_extChartAt_symm (I := IQ) q₀).comp
          contDiff_fst.contMDiff.contMDiffOn hSub).congr fun _ _ ↦ rfl
      have hfib_inv : ContMDiffOn 𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ))
          𝓘(ℝ, EQ →L[ℝ] ℝ) ∞
          (fun yw : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) ↦
            (ProjCotangent.combinedDualCLE (EQ := EQ)).symm
              (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2)) S₀ :=
        (ProjCotangent.combinedDualCLE (EQ := EQ)).symm.contDiff.contMDiff.comp_contMDiffOn
          (((contDiff_const (c := (1 : ℝ))).finInsertNth (F := fun _ ↦ ℝ) i
            contDiff_id).contMDiff.comp_contMDiffOn contDiff_snd.contMDiff.contMDiffOn)
      let G : EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ) → CotangentBundle IQ Q := fun yw ↦
        e₀.toOpenPartialHomeomorph.symm ((ProjCotangent.chartQ IQ Q q₀).symm (IQ.symm yw.1),
          (ProjCotangent.combinedDualCLE (EQ := EQ)).symm
            (Fin.insertNth (α := fun _ ↦ ℝ) i 1 yw.2))
      have hG_smooth : ContMDiffOn
          𝓘(ℝ, EQ × (Fin (Module.finrank ℝ EQ - 1) → ℝ))
          (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ G S₀ := by
        refine (e₀.contMDiffOn_symm (IB := IQ)).comp (hq_inv.prodMk hfib_inv) ?_
        rintro ⟨y, w⟩ ⟨⟨hy1, _⟩, _⟩
        exact e₀.mem_target.mpr ((ProjCotangent.chartQ IQ Q q₀).map_target hy1).2
      have hσ₀_smooth : ContMDiffOn Iprod (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ σ₀ U := by
        refine (hG_smooth.comp hch_smooth fun p hp ↦ ⟨⟨?_, ?_⟩, Set.mem_univ _⟩).congr ?_
        · change IQ.symm (IQ (ch p).1) ∈ (ProjCotangent.chartQ IQ Q q₀).target
          rw [IQ.left_inv]
          exact (ch.map_source hp).1
        · exact ⟨(ch p).1, rfl⟩
        · intro p hp
          have hq_base : (ProjCotangent.chartQ IQ Q q₀).symm (ch p).1 ∈ e₀.baseSet :=
            ((ProjCotangent.chartQ IQ Q q₀).map_target (ch.map_source hp).1).2
          change σ₀ p = G (IQ (ch p).1, (ch p).2)
          dsimp only [G, σ₀, F]
          rw [IQ.left_inv, e₀.mk_symm hq_base]
      have hVal_smooth : ContMDiffOn Iprod (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞
          (SlitCotangent.val ∘ σ) U :=
        hσ₀_smooth.congr fun p hp ↦ by rw [Function.comp_apply, hσ_eq p hp]
      intro p hp
      exact SlitCotangent.isLocalHomeomorph_val.contMDiffWithinAt_chartedSpaceComap_iff.mpr
        ⟨SlitCotangent.isOpenEmbedding_val.isInducing.continuousWithinAt_iff.mpr
          (hVal_smooth p hp).continuousWithinAt, hVal_smooth p hp⟩
    have hproj_σ : ∀ p ∈ U, slitCotangentProj IQ Q (σ p) = p := by
      intro p hp
      have hq_base : (ProjCotangent.chartQ IQ Q q₀).symm (ch p).1 ∈ e₀.baseSet :=
        ((ProjCotangent.chartQ IQ Q q₀).map_target (ch.map_source hp).1).2
      rw [hσ_eq p hp, ← ProjCotangent.chartInvAux_eq_slitCotangentProj IQ Q q₀ i hq_base]
      exact ch.left_inv hp
    let c : SlitCotangent IQ Q → Fin (Module.finrank ℝ EQ - 1 + 1) → ℝ := fun z ↦
      ProjCotangent.combinedDualCLE (EQ := EQ) (e₀ z.val).2
    let τ : SlitCotangent IQ Q → ℝˣ := fun z ↦
      @dite _ (c z i ≠ 0) (Classical.propDecidable _)
        (fun h ↦ Units.mk0 (c z i) h) (fun _ ↦ 1)
    have hτ_ne : ∀ z ∈ slitCotangentProj IQ Q ⁻¹' U, c z i ≠ 0 := by
      intro z hz
      have hz' := hz
      rw [Set.mem_preimage] at hz'
      dsimp only [U, ch] at hz'
      rw [ProjCotangent.projCotChart_source] at hz'
      have hz_src : z.val.proj ∈ (ProjCotangent.chartQ IQ Q q₀).source := hz'.1
      have hz_aff : ProjCotangent.fiberToProj IQ Q q₀ (slitCotangentProj IQ Q z) ∈
          Projectivization.affineOpen i := hz'.2
      rw [ProjCotangent.fiberToProj_slitCotangentProj IQ Q q₀ hz_src.2,
        Projectivization.mk_mem_affineOpen_iff] at hz_aff
      exact hz_aff
    have hτ_on : ContMDiffOn (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ τ
        (slitCotangentProj IQ Q ⁻¹' U) := by
      let IP := IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)
      intro z₀ hz₀
      have hz₀' := hz₀
      rw [Set.mem_preimage] at hz₀'
      dsimp only [U, ch] at hz₀'
      rw [ProjCotangent.projCotChart_source] at hz₀'
      have hz₀_base : z₀.val.proj ∈ e₀.baseSet := hz₀'.1.2
      have hz₀_e : z₀.val ∈ e₀.source := e₀.mem_source.mpr hz₀_base
      have hne := hτ_ne z₀ hz₀
      have hval_z₀ : ContMDiffAt IP (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ)) ∞ SlitCotangent.val z₀ :=
        SlitCotangent.contMDiff_val z₀
      have hc_at : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (fun z : SlitCotangent IQ Q ↦ c z i) z₀ :=
        (contDiff_apply ℝ (fun _ ↦ ℝ) i).contDiffAt.contMDiffAt.comp z₀
          ((ProjCotangent.combinedDualCLE (EQ := EQ)).contDiff.contMDiff.contMDiffAt.comp z₀
            ((contMDiffAt_snd (I := IQ) (J := 𝓘(ℝ, EQ →L[ℝ] ℝ))).comp z₀
              ((e₀.contMDiffAt (IB := IQ) hz₀_e).comp z₀ hval_z₀)))
      have hnhds : ∀ᶠ z in 𝓝 z₀, c z i ≠ 0 := hc_at.continuousAt.eventually_ne hne
      have hval_at : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ (fun z : SlitCotangent IQ Q ↦ (τ z : ℝ)) z₀ :=
        hc_at.congr_of_eventuallyEq (hnhds.mono fun z hz ↦ by
          dsimp only [τ]
          split_ifs
          rfl)
      have hτ_cont : ContinuousAt τ z₀ :=
        Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hval_at.continuousAt
      have hτ_at : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ τ z₀ := by
        rw [contMDiffAt_iff]
        refine ⟨hτ_cont, ?_⟩
        simpa [Function.comp_def, Units.chartAt_apply] using (contMDiffAt_iff.mp hval_at).2
      exact hτ_at.contMDiffWithinAt
    refine ⟨U, σ, ch.open_source, ?_, hσ_smooth, hproj_σ, τ, hτ_on, fun z hz ↦ ?_⟩
    · dsimp only [U, ch]
      rw [ProjCotangent.projCotChart_source]
      exact ⟨ProjCotangent.mem_chartQ_source_self IQ Q q₀, hi⟩
    · have hne := hτ_ne z hz
      have hz' := hz
      dsimp only [U, ch] at hz'
      rw [ProjCotangent.projCotChart_source] at hz'
      have hz_base : z.val.proj ∈ e₀.baseSet := hz'.1.2
      have hτ_eq : (τ z : ℝ) = c z i := by
        dsimp only [τ]
        split_ifs
        rfl
      have hch_mem : slitCotangentProj IQ Q z ∈ U := hz
      have hq_left : (ProjCotangent.chartQ IQ Q q₀).symm (ch (slitCotangentProj IQ Q z)).1 =
          z.val.proj := (ProjCotangent.chartQ IQ Q q₀).left_inv hz'.1
      have hfib_eq : Fin.insertNth (α := fun _ ↦ ℝ) i 1 (ch (slitCotangentProj IQ Q z)).2 =
          (c z i)⁻¹ • c z := by
        have hfib := ProjCotangent.fiberToProj_slitCotangentProj IQ Q q₀ hz_base
        change Fin.insertNth (α := fun _ ↦ ℝ) i 1
            (Projectivization.affineChart i
              (ProjCotangent.fiberToProj IQ Q q₀ (slitCotangentProj IQ Q z))) = _
        rw [hfib, Projectivization.affineChart_mk]
        exact Fin.insertNth_one_div_eq_inv_smul i (c z) hne
      have heCot_congr : ∀ {q₁ q₂ : Q} (h : q₁ = q₂) (v : EQ →L[ℝ] ℝ),
          (⟨q₁, e₀.symm q₁ v⟩ : CotangentBundle IQ Q) = ⟨q₂, e₀.symm q₂ v⟩ := by
        rintro q₁ q₂ rfl v; rfl
      have hσ_val : (σ (slitCotangentProj IQ Q z)).val =
          (⟨z.val.proj, (c z i)⁻¹ • z.val.2⟩ : CotangentBundle IQ Q) := by
        rw [hσ_eq _ hch_mem]
        change (⟨_, _⟩ : CotangentBundle IQ Q) = _
        rw [heCot_congr hq_left _, hfib_eq, map_smul, ContinuousLinearEquiv.symm_apply_apply]
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        change e₀.symm z.val.proj ((c z i)⁻¹ • (e₀ z.val).2) = (c z i)⁻¹ • z.val.2
        rw [Bundle.Trivialization.symm_apply_smul e₀ hz_base]
        congr 1
        have hlin := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e₀ hz_base) z.val.2
        rw [← hlin, ← e₀.symmₗ_apply (R := ℝ) hz_base]
        exact e₀.symmₗ_linearMapAt hz_base z.val.2
      have hmul : (τ z • σ (slitCotangentProj IQ Q z)).val =
          (⟨z.val.proj, (τ z : ℝ) • (c z i)⁻¹ • z.val.2⟩ : CotangentBundle IQ Q) := by
        have h1 := congrArg (fun w : CotangentBundle IQ Q ↦
          (⟨w.proj, (τ z : ℝ) • w.2⟩ : CotangentBundle IQ Q)) hσ_val
        exact h1
      refine SlitCotangent.ext (hmul.trans ?_)
      refine TotalSpace.ext rfl (heq_of_eq (ContinuousLinearMap.ext fun v ↦ ?_))
      change ((τ z : ℝ) • (c z i)⁻¹ • z.val.2) v = z.val.2 v
      rw [hτ_eq, smul_smul, mul_inv_cancel₀ hne, one_smul]

@[simp] theorem projCotangentQuotient_proj :
    (projCotangentQuotient IQ Q).proj = slitCotangentProj IQ Q := by rfl

end ProjCotangentQuotient

section ProjCotangentReduction

variable {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [FiniteDimensional ℝ EQ] [Nontrivial EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [T2Space Q]

omit [T2Space Q] in
/-- Every fiberwise-linear Hamiltonian `Y^ℓ` (`Y ∈ 𝔛(Q)`) defines a global symplectic scaling
symmetry on `SlitCotangent IQ Q → ℙ(T*Q)` (Examples 2.3, 3.3, `main.tex:658-684`). -/
theorem isSymplecticScalingAction_projCotangent
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    IsSymplecticScalingAction (projCotangentQuotient IQ Q) unitsRealCharacter
      (slitCotangentSymplecticForm IQ Q) (slitCotangentLinearFun Y) where
  isSymplectic := isSymplectic_slitCotangentSymplecticForm IQ Q
  mpullback_symplectic s := by
    rw [unitsRealCharacter_eval]
    exact mpullback_units_slitCotangentSymplecticForm IQ Q s
  hamiltonian_mem := slitCotangentLinearFun_mem_units_homogeneousFunctions Y

/-- Global reduced dual-line-bundle section `h_{Y^ℓ} ∈ Γ(L*)` over `ℙ(T*Q)` associated to a smooth
vector field `Y ∈ 𝔛(Q)`. -/
@[expose] def projCotangentReducedSection
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    Cₛ^∞⟮IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ); ℝ,
      (projCotangentQuotient IQ Q).AssociatedDualLine unitsRealCharacter⟯ :=
  (projCotangentQuotient IQ Q).homogeneousToSectionFun unitsRealCharacter
    ⟨slitCotangentLinearFun Y, slitCotangentLinearFun_mem_units_homogeneousFunctions Y⟩

/-- Global Kirillov bracket on `Γ(L*) → ℙ(T*Q)` evaluated on linear sections (Example 3.3,
`main.tex:679`): `[h_{Y^ℓ}, h_{Z^ℓ}]_{scaling} = h_{[Y, Z]^ℓ}` (`scalingKirillovBracket`), while
`[h_{Y^ℓ}, h_{Z^ℓ}]_{paper} = -h_{[Y, Z]^ℓ}` (`paperKirillovBracket`). -/
theorem projCotangent_kirillovBracket_linearFun
    (Y Z : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) :
    (projCotangentQuotient IQ Q).scalingKirillovBracket unitsRealCharacter
        (isSymplecticScalingAction_projCotangent IQ Q Y).isPoissonScalingAction.isHomogeneousBracket
        (projCotangentReducedSection IQ Q Y) (projCotangentReducedSection IQ Q Z) =
      projCotangentReducedSection IQ Q (mlieBracketSection Y Z) ∧
    (isSymplecticScalingAction_projCotangent IQ Q Y).isPoissonScalingAction.paperKirillovBracket
        (projCotangentReducedSection IQ Q Y) (projCotangentReducedSection IQ Q Z) =
      -projCotangentReducedSection IQ Q (mlieBracketSection Y Z) := by
  constructor
  · apply ((projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections
      unitsRealCharacter).symm.injective
    apply Subtype.ext; ext z
    rw [(projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections_symm_apply,
      (projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections_symm_apply,
      (projCotangentQuotient IQ Q).sectionToHomogeneousFun_scalingKirillovBracket]
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, projCotangentReducedSection,
      SmoothPrincipalQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      SmoothTwoForm.symplecticPoissonBracket_apply,
      poissonBracket_slitCotangentLinearFun, neg_neg]
  · apply ((projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections
      unitsRealCharacter).symm.injective
    apply Subtype.ext; ext z
    rw [map_neg,
      (projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections_symm_apply,
      (projCotangentQuotient IQ Q).homogeneousFunctionsEquivSections_symm_apply,
      IsPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket]
    simp only [Submodule.coe_neg, ContMDiffMap.coe_neg, Pi.neg_apply,
      projCotangentReducedSection,
      SmoothPrincipalQuotient.sectionToHomogeneousFun_homogeneousToSectionFun,
      SmoothTwoForm.symplecticPoissonBracket_apply,
      poissonBracket_slitCotangentLinearFun]

/-- **Scaling reduction of Hamiltonian dynamics on `T*Q \ 0_Q → ℙ(T*Q)`** (`main.tex:681`):
for every smooth vector field `Y ∈ 𝔛(Q)`, `X_{Y^ℓ}^{ω_Q}` projects along `p : T*Q \ 0_Q → ℙ(T*Q)`
onto the Kirillov symbol vector field `X_{h_{Y^ℓ}}` on `ℙ(T*Q)`. -/
theorem mfderiv_slitCotangentProj_hamiltonianVectorField [IQ.Boundaryless]
    (Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯) (z : SlitCotangent IQ Q) :
    mfderiv (IQ.prod 𝓘(ℝ, EQ →L[ℝ] ℝ))
        (IQ.prod 𝓘(ℝ, Fin (Module.finrank ℝ EQ - 1) → ℝ))
        (slitCotangentProj IQ Q) z
        ((slitCotangentSymplecticForm IQ Q).hamiltonianVectorField (slitCotangentLinearFun Y) z) =
      (((isSymplecticScalingAction_projCotangent IQ Q Y).isPoissonScalingAction
          |>.isKirillovBracket_paperKirillovBracket).symbolVectorField)
        (isSymplecticScalingAction_projCotangent IQ Q Y).isPoissonScalingAction.reducedSection
        (slitCotangentProj IQ Q z) :=
  (isSymplecticScalingAction_projCotangent IQ Q Y).mfderiv_proj_hamiltonianVectorField z

end ProjCotangentReduction

end Papers.arxiv_2307_04177

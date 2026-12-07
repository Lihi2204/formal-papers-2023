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

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Transporting Smooth Vector Bundles Along a CLE of Model Fibers

General helper lemmas transporting `FiberBundle`, `VectorBundle`, and `ContMDiffVectorBundle`
structures along a fiberwise `ℝ`-linear equivalence `V₂ b ≃ₗ[ℝ] V₁ b`, a total-space
homeomorphism `TotalSpace F₂ V₂ ≃ₜ TotalSpace F₁ V₁`, and a continuous linear equivalence of model
fibers `F₁ ≃L[ℝ] F₂`.
-/

public section

noncomputable section

open Bundle Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2307_04177

section TransportModelFiber

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  (V₁ : B → Type*) [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℝ (V₁ b)]
  [∀ b, TopologicalSpace (V₁ b)]
  (V₂ : B → Type*) [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℝ (V₂ b)]
  [∀ b, TopologicalSpace (V₂ b)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  (eFiber : ∀ b, V₂ b ≃ₗ[ℝ] V₁ b)
  (hFiber : ∀ b, IsInducing (eFiber b))
  (hTS : TotalSpace F₂ V₂ ≃ₜ TotalSpace F₁ V₁)
  (hTS_apply : ∀ z : TotalSpace F₂ V₂, hTS z = ⟨z.proj, eFiber z.proj z.2⟩)
  (φ : F₁ ≃L[ℝ] F₂)

section
omit [TopologicalSpace B] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [∀ b, TopologicalSpace (V₁ b)] [∀ b, TopologicalSpace (V₂ b)]
include eFiber hTS_apply

private lemma hTS_proj (z : TotalSpace F₂ V₂) : (hTS z).proj = z.proj := by
  rw [hTS_apply]

private lemma hTS_symm_proj (w : TotalSpace F₁ V₁) : (hTS.symm w).proj = w.proj := by
  have h := hTS_proj V₁ V₂ eFiber hTS hTS_apply (hTS.symm w)
  rw [hTS.apply_symm_apply] at h
  exact h.symm
end

/-- Transport an `OpenPartialHomeomorph` trivialization from `V₁` to `V₂` along `hTS` and `φ`. -/
@[expose]
def transportOpenPartialHomeomorph
    (e : Trivialization F₁ (π F₁ V₁)) :
    OpenPartialHomeomorph (TotalSpace F₂ V₂) (B × F₂) :=
  (hTS.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans
    (Homeomorph.prodCongr (Homeomorph.refl B) φ.toHomeomorph).toOpenPartialHomeomorph

include eFiber hTS_apply in
/-- Transport a bundle `Trivialization` from `V₁` to `V₂` along `hTS` and `φ`. -/
@[expose]
def transportTrivialization
    (e : Trivialization F₁ (π F₁ V₁)) :
    Trivialization F₂ (π F₂ V₂) where
  toOpenPartialHomeomorph := transportOpenPartialHomeomorph V₁ V₂ hTS φ e
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    ext z
    simp only [transportOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, Set.preimage_univ, and_true, true_and, e.source_eq]
    change (hTS z).proj ∈ e.baseSet ↔ z.proj ∈ e.baseSet
    rw [hTS_proj V₁ V₂ eFiber hTS hTS_apply]
  target_eq := by
    ext ⟨b, w⟩
    simp only [transportOpenPartialHomeomorph, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_symm,
      Homeomorph.refl_apply, id_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
      and_true, e.target_eq, Set.mem_prod]
  proj_toFun z hz := by
    have hz₁ : hTS z ∈ e.source := by
      rw [transportOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_source] at hz
      exact hz.1.2
    have hp := e.proj_toFun (hTS z) hz₁
    have hpr : (hTS z).proj = z.proj := hTS_proj V₁ V₂ eFiber hTS hTS_apply z
    simpa [transportOpenPartialHomeomorph, hpr] using hp

section
omit [∀ b, TopologicalSpace (V₁ b)] [∀ b, TopologicalSpace (V₂ b)]

@[simp] private theorem transportTrivialization_baseSet
    (e : Trivialization F₁ (π F₁ V₁)) :
    (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e).baseSet = e.baseSet := rfl

@[simp] private theorem transportTrivialization_apply
    (e : Trivialization F₁ (π F₁ V₁)) (z : TotalSpace F₂ V₂) :
    transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e z =
      ((e (hTS z)).1, φ (e (hTS z)).2) := rfl

@[simp] private theorem transportTrivialization_toOpenPartialHomeomorph_symm
    (e : Trivialization F₁ (π F₁ V₁)) (p : B × F₂) :
    (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e).toOpenPartialHomeomorph.symm p =
      hTS.symm (e.toOpenPartialHomeomorph.symm (p.1, φ.symm p.2)) := rfl

end

omit [∀ b, TopologicalSpace (V₁ b)] [∀ b, TopologicalSpace (V₂ b)] in
private theorem transportTrivialization_isLinear
    (e : Trivialization F₁ (π F₁ V₁)) [e.IsLinear ℝ] :
    (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e).IsLinear ℝ where
  linear b hb :=
    { map_add := fun v₁ v₂ ↦ by
        change φ (e (hTS ⟨b, v₁ + v₂⟩)).2 =
          φ (e (hTS ⟨b, v₁⟩)).2 + φ (e (hTS ⟨b, v₂⟩)).2
        rw [hTS_apply, hTS_apply, hTS_apply, map_add, (e.linear ℝ hb).map_add, map_add]
      map_smul := fun c v ↦ by
        change φ (e (hTS ⟨b, c • v⟩)).2 = c • φ (e (hTS ⟨b, v⟩)).2
        rw [hTS_apply, hTS_apply]
        dsimp only
        rw [map_smul, (e.linear ℝ hb).map_smul, map_smul] }

include hFiber in
/-- Transport a `FiberBundle F₁ V₁` instance to `FiberBundle F₂ V₂` along `hTS` and `φ`. -/
@[instance_reducible, expose]
def transportFiberBundle [fb : FiberBundle F₁ V₁] : FiberBundle F₂ V₂ where
  totalSpaceMk_isInducing' b := by
    have h1 : IsInducing (fun v : V₁ b ↦ (⟨b, v⟩ : TotalSpace F₁ V₁)) :=
      fb.totalSpaceMk_isInducing' b
    have hcomp : (hTS ∘ fun v : V₂ b ↦ (⟨b, v⟩ : TotalSpace F₂ V₂)) =
        (fun v : V₁ b ↦ (⟨b, v⟩ : TotalSpace F₁ V₁)) ∘ eFiber b := by
      funext v; exact hTS_apply ⟨b, v⟩
    exact (hTS.isInducing.of_comp_iff).mp (hcomp ▸ h1.comp (hFiber b))
  trivializationAtlas' :=
    {e' | ∃ e ∈ trivializationAtlas F₁ V₁,
      transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e = e'}
  trivializationAt' b :=
    transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ (trivializationAt F₁ V₁ b)
  mem_baseSet_trivializationAt' b := mem_baseSet_trivializationAt F₁ V₁ b
  trivialization_mem_atlas' b :=
    ⟨trivializationAt F₁ V₁ b, trivialization_mem_atlas F₁ V₁ b, rfl⟩

private theorem transportTrivialization_coordChangeL_of
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [fb₂ : FiberBundle F₂ V₂]
    (hAtlas : trivializationAtlas F₂ V₂ =
      {e' | ∃ e ∈ trivializationAtlas F₁ V₁,
        transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e = e'})
    (e₁ e₂ : Trivialization F₁ (π F₁ V₁))
    (he₁ : e₁ ∈ trivializationAtlas F₁ V₁) (he₂ : e₂ ∈ trivializationAtlas F₁ V₁)
    {b : B} (hb : b ∈ e₁.baseSet ∩ e₂.baseSet) :
    have : MemTrivializationAtlas e₁ := ⟨he₁⟩
    have : MemTrivializationAtlas e₂ := ⟨he₂⟩
    let := transportTrivialization_isLinear V₁ V₂ eFiber hTS hTS_apply φ e₁
    let := transportTrivialization_isLinear V₁ V₂ eFiber hTS hTS_apply φ e₂
    (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁).coordChangeL ℝ
        (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₂) b =
      φ.toContinuousLinearMap ∘L (e₁.coordChangeL ℝ e₂ b) ∘L φ.symm.toContinuousLinearMap := by
  have hmem₁ : transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁ ∈
      trivializationAtlas F₂ V₂ := by
    rw [hAtlas]; exact ⟨e₁, he₁, rfl⟩
  have hmem₂ : transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₂ ∈
      trivializationAtlas F₂ V₂ := by
    rw [hAtlas]; exact ⟨e₂, he₂, rfl⟩
  have : MemTrivializationAtlas e₁ := ⟨he₁⟩
  have : MemTrivializationAtlas e₂ := ⟨he₂⟩
  have : MemTrivializationAtlas (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁) :=
    ⟨hmem₁⟩
  have : MemTrivializationAtlas (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₂) :=
    ⟨hmem₂⟩
  have := transportTrivialization_isLinear V₁ V₂ eFiber hTS hTS_apply φ e₁
  have := transportTrivialization_isLinear V₁ V₂ eFiber hTS hTS_apply φ e₂
  ext w
  have hb' : b ∈ (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁).baseSet ∩
      (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₂).baseSet := hb
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply _ _ hb', e₁.coordChangeL_apply e₂ hb]
  have heq : hTS ⟨b, (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁).symm b w⟩ =
      ⟨b, e₁.symm b (φ.symm w)⟩ := by
    let e₁' := transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₁
    have hs1 : (⟨b, e₁'.symm b w⟩ : TotalSpace F₂ V₂) =
        e₁'.toOpenPartialHomeomorph.symm (b, w) :=
      Trivialization.mk_symm e₁' hb.1 w
    have hs2 : (⟨b, e₁.symm b (φ.symm w)⟩ : TotalSpace F₁ V₁) =
        e₁.toOpenPartialHomeomorph.symm (b, φ.symm w) :=
      Trivialization.mk_symm e₁ hb.1 (φ.symm w)
    rw [hs1, hs2, transportTrivialization_toOpenPartialHomeomorph_symm, hTS.apply_symm_apply]
  simp only [transportTrivialization_apply, heq]

/-- Transport a `VectorBundle ℝ F₁ V₁` instance to `VectorBundle ℝ F₂ V₂` for any
compatible `FiberBundle F₂ V₂` whose atlas consists of transported trivializations. -/
theorem transportVectorBundleOf
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [fb₂ : FiberBundle F₂ V₂]
    (hAtlas : trivializationAtlas F₂ V₂ =
      {e' | ∃ e ∈ trivializationAtlas F₁ V₁,
        transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e = e'}) :
    VectorBundle ℝ F₂ V₂ := by
  refine ⟨?_, ?_⟩
  · intro e' he'
    have hmem : e' ∈ trivializationAtlas F₂ V₂ := he'.out
    rw [hAtlas] at hmem
    obtain ⟨e, he, rfl⟩ := hmem
    have : MemTrivializationAtlas e := ⟨he⟩
    exact transportTrivialization_isLinear V₁ V₂ eFiber hTS hTS_apply φ e
  · intro e₁' e₂' he₁' he₂'
    have hmem₁ : e₁' ∈ trivializationAtlas F₂ V₂ := he₁'.out
    have hmem₂ : e₂' ∈ trivializationAtlas F₂ V₂ := he₂'.out
    rw [hAtlas] at hmem₁ hmem₂
    obtain ⟨e₁, he₁, rfl⟩ := hmem₁
    obtain ⟨e₂, he₂, rfl⟩ := hmem₂
    have : MemTrivializationAtlas e₁ := ⟨he₁⟩
    have : MemTrivializationAtlas e₂ := ⟨he₂⟩
    have hc : ContinuousOn (fun b ↦ (e₁.coordChangeL ℝ e₂ b : F₁ →L[ℝ] F₁))
        (e₁.baseSet ∩ e₂.baseSet) :=
      VectorBundle.continuousOn_coordChange' e₁ e₂
    let ψ : (F₁ →L[ℝ] F₁) →L[ℝ] (F₂ →L[ℝ] F₂) :=
      (ContinuousLinearMap.compL ℝ F₂ F₁ F₂ φ.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ F₂ F₁ F₁).flip φ.symm.toContinuousLinearMap)
    have hcomp : ContinuousOn (fun b ↦ ψ (e₁.coordChangeL ℝ e₂ b : F₁ →L[ℝ] F₁))
        (e₁.baseSet ∩ e₂.baseSet) :=
      ψ.continuous.comp_continuousOn hc
    refine hcomp.congr fun b hb ↦ ?_
    rw [transportTrivialization_coordChangeL_of V₁ V₂ eFiber hTS hTS_apply φ hAtlas
      e₁ e₂ he₁ he₂ hb]
    rfl

include hFiber in
/-- Transport a `VectorBundle ℝ F₁ V₁` instance to `VectorBundle ℝ F₂ V₂`. -/
theorem transportVectorBundle [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] :
    let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
    VectorBundle ℝ F₂ V₂ :=
  let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
  transportVectorBundleOf V₁ V₂ eFiber hTS hTS_apply φ rfl

/-- Transport a `ContMDiffVectorBundle ∞ F₁ V₁ IB` instance to `ContMDiffVectorBundle ∞ F₂ V₂ IB`
for any compatible `FiberBundle F₂ V₂` and `VectorBundle ℝ F₂ V₂`. -/
theorem transportContMDiffVectorBundleOf
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ IB]
    [fb₂ : FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    (hAtlas : trivializationAtlas F₂ V₂ =
      {e' | ∃ e ∈ trivializationAtlas F₁ V₁,
        transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e = e'}) :
    ContMDiffVectorBundle ∞ F₂ V₂ IB := by
  refine ⟨fun e₁' e₂' he₁' he₂' ↦ ?_⟩
  have hmem₁ : e₁' ∈ trivializationAtlas F₂ V₂ := he₁'.out
  have hmem₂ : e₂' ∈ trivializationAtlas F₂ V₂ := he₂'.out
  rw [hAtlas] at hmem₁ hmem₂
  obtain ⟨e₁, he₁, rfl⟩ := hmem₁
  obtain ⟨e₂, he₂, rfl⟩ := hmem₂
  have : MemTrivializationAtlas e₁ := ⟨he₁⟩
  have : MemTrivializationAtlas e₂ := ⟨he₂⟩
  have hc : ContMDiffOn IB 𝓘(ℝ, F₁ →L[ℝ] F₁) ∞
      (fun b ↦ (e₁.coordChangeL ℝ e₂ b : F₁ →L[ℝ] F₁)) (e₁.baseSet ∩ e₂.baseSet) :=
    contMDiffOn_coordChangeL e₁ e₂
  let ψ : (F₁ →L[ℝ] F₁) →L[ℝ] (F₂ →L[ℝ] F₂) :=
    (ContinuousLinearMap.compL ℝ F₂ F₁ F₂ φ.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ F₂ F₁ F₁).flip φ.symm.toContinuousLinearMap)
  have hcomp : ContMDiffOn IB 𝓘(ℝ, F₂ →L[ℝ] F₂) ∞
      (fun b ↦ ψ (e₁.coordChangeL ℝ e₂ b : F₁ →L[ℝ] F₁)) (e₁.baseSet ∩ e₂.baseSet) :=
    ψ.contDiff.contMDiff.comp_contMDiffOn hc
  refine hcomp.congr fun b hb ↦ ?_
  rw [transportTrivialization_coordChangeL_of V₁ V₂ eFiber hTS hTS_apply φ hAtlas
    e₁ e₂ he₁ he₂ hb]
  rfl

include hFiber in
/-- Transport a `ContMDiffVectorBundle ∞ F₁ V₁ IB` instance to `ContMDiffVectorBundle ∞ F₂ V₂ IB`.
-/
theorem transportContMDiffVectorBundle
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ IB] :
    let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
    let := transportVectorBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
    ContMDiffVectorBundle ∞ F₂ V₂ IB :=
  let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
  let := transportVectorBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
  transportContMDiffVectorBundleOf IB V₁ V₂ eFiber hTS hTS_apply φ rfl

/-- Smoothness of the transported total-space homeomorphism `hTS` for any compatible
`FiberBundle F₂ V₂`. -/
theorem contMDiff_transportSwapOf
    [FiberBundle F₁ V₁] [fb₂ : FiberBundle F₂ V₂]
    (hAt : ∀ b, trivializationAt F₂ V₂ b =
      transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ (trivializationAt F₁ V₁ b)) :
    ContMDiff (IB.prod 𝓘(ℝ, F₂)) (IB.prod 𝓘(ℝ, F₁)) ∞ hTS := by
  intro z₀
  let b₀ := z₀.proj
  let e₀ := trivializationAt F₁ V₁ b₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨?_, ?_⟩
  · have hp : (fun z : TotalSpace F₂ V₂ ↦ (hTS z).proj) = TotalSpace.proj :=
      funext (hTS_proj V₁ V₂ eFiber hTS hTS_apply)
    rw [hp]
    exact (contMDiff_proj V₂).contMDiffAt
  · have hb : (hTS z₀).proj = b₀ := hTS_proj V₁ V₂ eFiber hTS hTS_apply z₀
    have hbase : ContMDiffAt (IB.prod 𝓘(ℝ, F₂)) 𝓘(ℝ, F₂) ∞
        (fun z : TotalSpace F₂ V₂ ↦
          (transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₀ z).2) z₀ := by
      have hid := contMDiffAt_id (I := IB.prod 𝓘(ℝ, F₂)) (n := ∞) (x := z₀)
      rw [contMDiffAt_totalSpace_iff] at hid
      dsimp only [id_eq] at hid
      rw [hAt z₀.proj] at hid
      exact hid.2
    have hmap : ContMDiffAt (IB.prod 𝓘(ℝ, F₂)) 𝓘(ℝ, F₁) ∞
        (fun z : TotalSpace F₂ V₂ ↦
          φ.symm ((transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ e₀ z).2)) z₀ :=
      φ.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp z₀ hbase
    refine hmap.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    have he₀ : trivializationAt F₁ V₁ (hTS z₀).proj = e₀ := by simp only [hb, e₀]
    dsimp only
    rw [he₀, transportTrivialization_apply, φ.symm_apply_apply]

/-- Smoothness of the transported total-space homeomorphism `hTS`. -/
theorem contMDiff_transportSwap
    [FiberBundle F₁ V₁] :
    let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
    ContMDiff (IB.prod 𝓘(ℝ, F₂)) (IB.prod 𝓘(ℝ, F₁)) ∞ hTS :=
  let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
  contMDiff_transportSwapOf IB V₁ V₂ eFiber hTS hTS_apply φ (fun _ ↦ rfl)

/-- Smoothness of the inverse transported total-space homeomorphism `hTS.symm` for any compatible
`FiberBundle F₂ V₂`. -/
theorem contMDiff_transportSwap_symmOf
    [FiberBundle F₁ V₁] [fb₂ : FiberBundle F₂ V₂]
    (hAt : ∀ b, trivializationAt F₂ V₂ b =
      transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ (trivializationAt F₁ V₁ b)) :
    ContMDiff (IB.prod 𝓘(ℝ, F₁)) (IB.prod 𝓘(ℝ, F₂)) ∞ hTS.symm := by
  intro w₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨?_, ?_⟩
  · have hp : (fun w : TotalSpace F₁ V₁ ↦ (hTS.symm w).proj) = TotalSpace.proj :=
      funext (hTS_symm_proj V₁ V₂ eFiber hTS hTS_apply)
    rw [hp]
    exact (contMDiff_proj V₁).contMDiffAt
  · have hbase : ContMDiffAt (IB.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, F₁) ∞
        (fun w : TotalSpace F₁ V₁ ↦ (trivializationAt F₁ V₁ w₀.proj w).2) w₀ := by
      have hid := contMDiffAt_id (I := IB.prod 𝓘(ℝ, F₁)) (n := ∞) (x := w₀)
      rw [contMDiffAt_totalSpace_iff] at hid
      exact hid.2
    have hmap : ContMDiffAt (IB.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, F₂) ∞
        (fun w : TotalSpace F₁ V₁ ↦ φ ((trivializationAt F₁ V₁ w₀.proj w).2)) w₀ :=
      φ.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp w₀ hbase
    refine hmap.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    have he₀ : trivializationAt F₂ V₂ (hTS.symm w₀).proj =
        transportTrivialization V₁ V₂ eFiber hTS hTS_apply φ (trivializationAt F₁ V₁ w₀.proj) := by
      rw [hAt, hTS_symm_proj V₁ V₂ eFiber hTS hTS_apply w₀]
    dsimp only
    rw [he₀, transportTrivialization_apply, hTS.apply_symm_apply]

/-- Smoothness of the inverse transported total-space homeomorphism `hTS.symm`. -/
theorem contMDiff_transportSwap_symm
    [FiberBundle F₁ V₁] :
    let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
    ContMDiff (IB.prod 𝓘(ℝ, F₁)) (IB.prod 𝓘(ℝ, F₂)) ∞ hTS.symm :=
  let := transportFiberBundle V₁ V₂ eFiber hFiber hTS hTS_apply φ
  contMDiff_transportSwap_symmOf IB V₁ V₂ eFiber hTS hTS_apply φ (fun _ ↦ rfl)

end TransportModelFiber

end Papers.arxiv_2307_04177

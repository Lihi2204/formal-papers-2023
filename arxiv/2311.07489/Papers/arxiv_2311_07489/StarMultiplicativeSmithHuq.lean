module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Shan Deval, Tim Van der Linden, "Twisted
   Commutators and Internal Crossed Modules", arXiv:2311.07489,
   https://arxiv.org/abs/2311.07489v1, DOI: https://doi.org/10.32513/asetmj/1932200824027.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.SemiAbelian.SmithIsHuq
public import Papers.arxiv_2311_07489.CrossedModules

/-!
# Equivalence of `(SM)` and `(SH)` and Twisted Commutator Characterization of Crossed Modules

This module formalizes `\label{thm:(SM) = (SH)}` (Martins-Ferreira and Van der Linden `[MVdL12]`),
the `(SH)`-sufficiency half of `\label{thm:charact cross mod}`, and
`\label{cor:charact cross mod combined}` of Bo Shan Deval and Tim Van der Linden, *Twisted
Commutators and Internal Crossed Modules* (`arXiv:2311.07489v1`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2311_07489.StarMultiplicativeIsMultiplicative`: condition `(SM)` that every
  star-multiplicative internal reflexive graph in `C` is multiplicative.
- `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_of_huqCooperate_kernels`,
  `Papers.arxiv_2311_07489.huqCooperate_kernel_normalization_of_isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.huqCooperate_kernels_of_isStarMultiplicativeGraph`: equivalence
  between star-multiplicativity and Huq cooperation `HuqCooperate (kernel.ι G.d) (kernel.ι G.c)`
  in semi-abelian categories.
- `Papers.arxiv_2311_07489.starMultiplicativeIsMultiplicative_iff_smithIsHuq`: Martins-Ferreira--
  Van der Linden theorem `(SM) ↔ (SH)` for semi-abelian categories.
- `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_actionCommutator_conjAction_eq_bot`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_actionCommutators_eq_bot`: characterization
  of internal crossed modules in semi-abelian categories satisfying `SmithIsHuq` via the vanishing
  of `[del, 𝟙 B]_ξ` and `[semidirectKer ξ, del ≫ semidirectSec ξ]_{conjAction X}`.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- `\label{thm:(SM) = (SH)}` ↔ `Papers.arxiv_2311_07489.StarMultiplicativeIsMultiplicative`,
  `Papers.arxiv_2311_07489.starMultiplicativeIsMultiplicative_iff_smithIsHuq`
- `\label{thm:charact cross mod}` (second paragraph, `(SH)` sufficiency) ↔
  `Papers.arxiv_2311_07489.isInternalCrossedModule_of_actionCommute_conjAction`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_of_actionCommutator_conjAction_eq_bot`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_actionCommutator_conjAction_eq_bot`
- `\label{cor:charact cross mod combined}` ↔
  `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_actionCommute_and_peiffer`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_actionCommutators_eq_bot`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc equalizer.lift_ι equalizer.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

section StarMultiplicativeAndSmithIsHuq

/-- Condition `(SM)`: every star-multiplicative internal reflexive graph in `C` is multiplicative.
-/
def StarMultiplicativeIsMultiplicative (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasPullbacks C] [HasKernels C] : Prop :=
  ∀ G : InternalReflGraph C, IsStarMultiplicativeGraph G → IsMultiplicativeGraph G

/-- Definitional characterization of `StarMultiplicativeIsMultiplicative`. -/
@[simp, grind =]
lemma starMultiplicativeIsMultiplicative_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasPullbacks C] [HasKernels C] :
    StarMultiplicativeIsMultiplicative C ↔
      ∀ G : InternalReflGraph C, IsStarMultiplicativeGraph G → IsMultiplicativeGraph G := Iff.rfl

variable {C : Type u} [Category.{v} C]

/-- In a homological category, if the kernels `kernel.ι G.d` and `kernel.ι G.c` of an internal
reflexive graph `G` cooperate in the sense of Huq, then `G` is star-multiplicative. -/
theorem isStarMultiplicativeGraph_of_huqCooperate_kernels [HasZeroMorphisms C]
    [HasFiniteLimits C] (hH : IsHomological C) {G : InternalReflGraph C}
    (hcoop : HuqCooperate (kernel.ι G.d) (kernel.ι G.c)) : IsStarMultiplicativeGraph G := by
  have := hH.hasZeroObject
  let _ := hH.regular
  have hP := hH.isProtomodular
  rw [huqCooperate_iff] at hcoop
  obtain ⟨φ, hφL, hφR⟩ := hcoop
  let prodExtY : SplitExtOverCat (kernel G.d) (kernel G.c) :=
    { A := kernel G.d ⨯ kernel G.c
      k := Limits.prod.lift 0 (𝟙 (kernel G.c))
      α := Limits.prod.fst
      β := Limits.prod.lift (𝟙 (kernel G.d)) 0
      w := Limits.prod.lift_fst _ _
      isKernel := KernelFork.IsLimit.ofι _ _
        (fun {_} u _ ↦ u ≫ Limits.prod.snd)
        (fun {_} u hu ↦ Limits.prod.hom_ext (by simp [hu]) (by simp))
        (fun {_} _ _ _ hm ↦ by simpa using hm =≫ Limits.prod.snd)
      sec := Limits.prod.lift_fst _ _ }
  have hφ_c : φ ≫ G.c = Limits.prod.fst ≫ reflGraphNormalization G :=
    prodExtY.toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hP
      (by change Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ φ ≫ G.c =
            Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ _
          rw [← assoc, hφR, kernel.condition, Limits.prod.lift_fst_assoc, zero_comp])
      (by change Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ φ ≫ G.c =
            Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ _
          rw [← assoc, hφL, reflGraphNormalization_def, Limits.prod.lift_fst_assoc, id_comp])
  let pExt : SplitExtOverCat (kernel G.d) (kernel G.c) :=
    { A := pullback G.c (reflGraphNormalization G)
      k := pullback.lift (kernel.ι G.c) 0 (by simp)
      α := pullback.snd G.c (reflGraphNormalization G)
      β := pullback.lift (reflGraphNormalization G ≫ G.e) (𝟙 (kernel G.d)) (by simp)
      w := pullback.lift_snd _ _ _
      isKernel := KernelFork.IsLimit.ofι _ _
        (fun {_} u hu ↦ kernel.lift G.c (u ≫ pullback.fst G.c (reflGraphNormalization G))
          (by rw [assoc, pullback.condition, ← assoc, hu, zero_comp]))
        (fun {_} _ hu ↦ pullback.hom_ext (by simp) (by simp [hu]))
        (fun {_} _ _ _ hm ↦ equalizer.hom_ext
          (by simpa using hm =≫ pullback.fst G.c (reflGraphNormalization G)))
      sec := pullback.lift_snd _ _ _ }
  let liftPb : kernel G.d ⨯ kernel G.c ⟶ pullback G.c (reflGraphNormalization G) :=
    pullback.lift φ Limits.prod.fst hφ_c
  have hSE₁ : IsShortExact prodExtY.k prodExtY.α :=
    prodExtY.toSplitExtCat.isSplitShortExact.isShortExact
  have hSE₂ : IsShortExact pExt.k pExt.α :=
    pExt.toSplitExtCat.isSplitShortExact.isShortExact
  have hcomm_k : 𝟙 (kernel G.c) ≫ pExt.k = prodExtY.k ≫ liftPb :=
    pullback.hom_ext
      (by change (𝟙 (kernel G.c) ≫ _) ≫ _ = (Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ liftPb) ≫ _
          rw [id_comp, pullback.lift_fst, assoc, pullback.lift_fst, hφR])
      (by change (𝟙 (kernel G.c) ≫ _) ≫ _ = (Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ liftPb) ≫ _
          rw [id_comp, pullback.lift_snd, assoc, pullback.lift_snd, Limits.prod.lift_fst])
  have hcomm_f : liftPb ≫ pExt.α = prodExtY.α ≫ 𝟙 (kernel G.d) := by
    change liftPb ≫ pullback.snd G.c (reflGraphNormalization G) = Limits.prod.fst ≫ 𝟙 (kernel G.d)
    rw [pullback.lift_snd, comp_id]
  have : IsIso liftPb :=
    hSE₁.isIso_mid_of_isProtomodular hP hSE₂ (𝟙 (kernel G.c)) liftPb (𝟙 (kernel G.d))
      hcomm_k hcomm_f
  let s : kernel G.d ⟶ kernel G.d ⨯ kernel G.c := pExt.β ≫ inv liftPb
  have hs_lift : s ≫ liftPb = pExt.β := by dsimp only [s]; rw [assoc, IsIso.inv_hom_id, comp_id]
  have hs_φ : s ≫ φ = reflGraphNormalization G ≫ G.e := by
    simpa [liftPb, pExt] using hs_lift =≫ pullback.fst G.c (reflGraphNormalization G)
  have hs_fst : s ≫ Limits.prod.fst = 𝟙 (kernel G.d) := by
    simpa [liftPb, pExt] using hs_lift =≫ pullback.snd G.c (reflGraphNormalization G)
  let ψ : kernel G.d ⨯ kernel G.d ⟶ G.G₁ :=
    Limits.prod.map (𝟙 (kernel G.d)) (s ≫ Limits.prod.snd) ≫ φ
  have hψ_k : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ ψ = kernel.ι G.d := by
    have h1 : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫
        Limits.prod.map (𝟙 (kernel G.d)) (s ≫ Limits.prod.snd) =
        Limits.prod.lift (𝟙 (kernel G.d)) 0 := Limits.prod.hom_ext (by simp) (by simp)
    dsimp only [ψ]; rw [← assoc, h1, hφL]
  have hψ_s : Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ ψ =
      reflGraphNormalization G ≫ G.e := by
    have h1 : Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫
        Limits.prod.map (𝟙 (kernel G.d)) (s ≫ Limits.prod.snd) = s :=
      Limits.prod.hom_ext (by simp [hs_fst]) (by simp)
    dsimp only [ψ]; rw [← assoc, h1, hs_φ]
  have hψ_d : ψ ≫ G.d = Limits.prod.snd ≫ reflGraphNormalization G :=
    (conjSplitExt (kernel G.d)).toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hP
      (by change Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ ψ ≫ G.d =
            Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ _
          rw [← assoc, hψ_k, kernel.condition, Limits.prod.lift_snd_assoc, zero_comp])
      (by change Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ ψ ≫ G.d =
            Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ _
          rw [← assoc, hψ_s, assoc, G.ed, comp_id, Limits.prod.lift_snd_assoc, id_comp])
  let dExt : SplitExtCat (kernel G.d) :=
    { A := G.G₁
      B := G.G₀
      k := kernel.ι G.d
      α := G.d
      β := G.e
      w := kernel.condition G.d
      isKernel := kernelIsKernel G.d
      sec := G.ed }
  let homD : (conjSplitExt (kernel G.d)).toSplitExtCat ⟶ dExt :=
    { θ := ψ
      g := reflGraphNormalization G
      comm_k := hψ_k
      comm_α := hψ_d
      comm_β := hψ_s.symm }
  have hpb : IsPullback ψ Limits.prod.snd G.d (reflGraphNormalization G) :=
    SplitExtCat.Hom.isPullback_of_isProtomodular hP homD
  let θ : pullback G.d (reflGraphNormalization G) ⟶ kernel G.d ⨯ kernel G.d :=
    hpb.lift (pullback.fst G.d (reflGraphNormalization G))
      (pullback.snd G.d (reflGraphNormalization G)) pullback.condition
  have hInl_θ : starInl G ≫ θ = Limits.prod.lift (𝟙 (kernel G.d)) 0 :=
    hpb.hom_ext
      (by rw [assoc, hpb.lift_fst, starInl_fst, hψ_k])
      (by rw [assoc, hpb.lift_snd, starInl_snd, Limits.prod.lift_snd])
  have hInr_θ : starInr G ≫ θ = Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) :=
    hpb.hom_ext
      (by rw [assoc, hpb.lift_fst, starInr_fst, hψ_s])
      (by rw [assoc, hpb.lift_snd, starInr_snd, Limits.prod.lift_snd])
  rw [isStarMultiplicativeGraph_iff]
  refine ⟨θ ≫ Limits.prod.fst, ?_, ?_⟩
  · rw [← assoc, hInl_θ, Limits.prod.lift_fst]
  · rw [← assoc, hInr_θ, Limits.prod.lift_fst]

/-- For every star-multiplicative internal reflexive graph `G`, `𝟙 (kernel G.d)` cooperates in the
sense of Huq with `kernel.ι (reflGraphNormalization G)`. -/
theorem huqCooperate_kernel_normalization_of_isStarMultiplicativeGraph
    [HasZeroMorphisms C] [HasBinaryProducts C] [HasPullbacks C] [HasKernels C]
    {G : InternalReflGraph C} (hG : IsStarMultiplicativeGraph G) :
    HuqCooperate (𝟙 (kernel G.d)) (kernel.ι (reflGraphNormalization G)) := by
  rw [isStarMultiplicativeGraph_iff] at hG
  obtain ⟨ζ, hζL, hζR⟩ := hG
  let ψ : kernel G.d ⨯ kernel (reflGraphNormalization G) ⟶
      pullback G.d (reflGraphNormalization G) :=
    pullback.lift (Limits.prod.fst ≫ kernel.ι G.d)
      (Limits.prod.snd ≫ kernel.ι (reflGraphNormalization G))
      (by rw [assoc, kernel.condition, comp_zero, assoc, kernel.condition, comp_zero])
  have hL : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ ψ = starInl G :=
    pullback.hom_ext
      (by dsimp only [ψ]; simp)
      (by dsimp only [ψ]; simp)
  have hR : Limits.prod.lift 0 (𝟙 (kernel (reflGraphNormalization G))) ≫ ψ =
      kernel.ι (reflGraphNormalization G) ≫ starInr G :=
    pullback.hom_ext
      (by dsimp only [ψ]
          rw [assoc, pullback.lift_fst, Limits.prod.lift_fst_assoc, zero_comp, assoc, starInr_fst,
            ← assoc, kernel.condition, zero_comp])
      (by dsimp only [ψ]; simp)
  rw [huqCooperate_iff]
  refine ⟨ψ ≫ ζ, ?_, ?_⟩
  · rw [← assoc, hL, hζL]
  · rw [← assoc, hR, assoc, hζR, comp_id]

/-- In a semi-abelian category, if an internal reflexive graph `G` is star-multiplicative, then its
kernels `kernel.ι G.d` and `kernel.ι G.c` cooperate in the sense of Huq. -/
theorem huqCooperate_kernels_of_isStarMultiplicativeGraph [HasZeroMorphisms C]
    [HasFiniteLimits C] (hC : IsSemiAbelian C) {G : InternalReflGraph C}
    (hG : IsStarMultiplicativeGraph G) : HuqCooperate (kernel.ι G.d) (kernel.ι G.c) := by
  have := hC.hasZeroObject
  let _ := hC.regular
  have hP := hC.isProtomodular
  have hcent := huqCooperate_kernel_normalization_of_isStarMultiplicativeGraph hG
  rw [isStarMultiplicativeGraph_iff] at hG
  obtain ⟨ζ, hζL, hζR⟩ := hG
  let θ : starSplitExtOver G ⟶ conjSplitExt (kernel G.d) :=
    { θ := Limits.prod.lift ζ (pullback.snd G.d (reflGraphNormalization G))
      comm_k := Limits.prod.hom_ext
        (by change (starInl G ≫ Limits.prod.lift ζ
              (pullback.snd G.d (reflGraphNormalization G))) ≫ Limits.prod.fst =
              Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ Limits.prod.fst
            rw [assoc, Limits.prod.lift_fst, hζL, Limits.prod.lift_fst])
        (by change (starInl G ≫ Limits.prod.lift ζ
              (pullback.snd G.d (reflGraphNormalization G))) ≫ Limits.prod.snd =
              Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ Limits.prod.snd
            rw [assoc, Limits.prod.lift_snd, starInl_snd, Limits.prod.lift_snd])
      comm_α := Limits.prod.lift_snd _ _
      comm_β := Limits.prod.hom_ext
        (by change (starInr G ≫ Limits.prod.lift ζ
              (pullback.snd G.d (reflGraphNormalization G))) ≫ Limits.prod.fst =
              Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ Limits.prod.fst
            rw [assoc, Limits.prod.lift_fst, hζR, Limits.prod.lift_fst])
        (by change (starInr G ≫ Limits.prod.lift ζ
              (pullback.snd G.d (reflGraphNormalization G))) ≫ Limits.prod.snd =
              Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ Limits.prod.snd
            rw [assoc, Limits.prod.lift_snd, starInr_snd, Limits.prod.lift_snd]) }
  have : IsIso θ := SplitExtOverCat.isIso_of_isProtomodular hP θ
  let θInv : conjSplitExt (kernel G.d) ⟶ starSplitExtOver G := inv θ
  have hθ_inv : θ.θ ≫ θInv.θ = 𝟙 (starSplitExtOver G).A :=
    congrArg SplitExtOverCat.Hom.θ (IsIso.hom_inv_id θ)
  let θHom : pullback G.d (reflGraphNormalization G) ⟶ kernel G.d ⨯ kernel G.d := θ.θ
  let φ' : kernel G.d ⨯ kernel G.d ⟶ G.G₁ :=
    θInv.θ ≫ pullback.fst G.d (reflGraphNormalization G)
  have hθHom_inv : θHom ≫ φ' = pullback.fst G.d (reflGraphNormalization G) :=
    (assoc θ.θ θInv.θ _).symm.trans ((congrArg (· ≫ _) hθ_inv).trans (id_comp _))
  have hk_φ' : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ φ' = kernel.ι G.d := by
    have hk_inv : (conjSplitExt (kernel G.d)).k ≫ θInv.θ = starInl G := by
      rw [← θ.comm_k, assoc, hθ_inv, comp_id, starSplitExtOver_k]
    exact (assoc (conjSplitExt (kernel G.d)).k θInv.θ _).symm.trans
      ((congrArg (· ≫ _) hk_inv).trans (starInl_fst G))
  have hs_φ' : Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ φ' =
      reflGraphNormalization G ≫ G.e := by
    have hs_inv : (conjSplitExt (kernel G.d)).β ≫ θInv.θ = starInr G := by
      rw [← θ.comm_β, assoc, hθ_inv, comp_id, starSplitExtOver_β]
    exact (assoc (conjSplitExt (kernel G.d)).β θInv.θ _).symm.trans
      ((congrArg (· ≫ _) hs_inv).trans (starInr_fst G))
  have hφ'_c : φ' ≫ G.c = Limits.prod.fst ≫ reflGraphNormalization G :=
    (conjSplitExt (kernel G.d)).toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hP
      (by change Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ φ' ≫ G.c =
            Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ Limits.prod.fst ≫ reflGraphNormalization G
          rw [← assoc, hk_φ', ← reflGraphNormalization_def, Limits.prod.lift_fst_assoc, id_comp])
      (by change Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫ φ' ≫ G.c =
            Limits.prod.lift (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) ≫
              Limits.prod.fst ≫ reflGraphNormalization G
          rw [← assoc, hs_φ', assoc, G.ec, comp_id, Limits.prod.lift_fst_assoc, id_comp])
  let facDC := Regular.strongEpiMonoFactorisation (Limits.prod.lift G.d G.c)
  let t₀ : facDC.I ⟶ G.G₀ := facDC.m ≫ Limits.prod.fst
  let t₁ : facDC.I ⟶ G.G₀ := facDC.m ≫ Limits.prod.snd
  have het₀ : facDC.e ≫ t₀ = G.d := by
    dsimp only [t₀]; rw [← assoc, facDC.fac, Limits.prod.lift_fst]
  have het₁ : facDC.e ≫ t₁ = G.c := by
    dsimp only [t₁]; rw [← assoc, facDC.fac, Limits.prod.lift_snd]
  have hmono_t : Mono (Limits.prod.lift t₀ t₁) := by
    have heq : Limits.prod.lift t₀ t₁ = facDC.m :=
      Limits.prod.hom_ext (by simp [t₀]) (by simp [t₁])
    rw [heq]; exact facDC.m_mono
  have hδt₀ : (G.e ≫ facDC.e) ≫ t₀ = 𝟙 G.G₀ := by rw [assoc, het₀, G.ed]
  have hδt₁ : (G.e ≫ facDC.e) ≫ t₁ = 𝟙 G.G₀ := by rw [assoc, het₁, G.ec]
  obtain ⟨Q, q, hkp⟩ := hC.isBarrExact.exists_isKernelPair
    (isInternalEqRel_of_reflexive_of_isBournProtomodular hP.isBournProtomodular hmono_t hδt₀ hδt₁)
  have hkq : (0 : kernel G.c ⟶ G.G₀) ≫ q = (kernel.ι G.c ≫ G.d) ≫ q := by
    have hc_eq : kernel.ι G.c ≫ G.c = kernel.ι G.c ≫ facDC.e ≫ t₁ :=
      congrArg (kernel.ι G.c ≫ ·) het₁.symm
    calc (0 : kernel G.c ⟶ G.G₀) ≫ q = 0 := zero_comp
      _ = (kernel.ι G.c ≫ G.c) ≫ q := by rw [kernel.condition, zero_comp]
      _ = kernel.ι G.c ≫ facDC.e ≫ t₁ ≫ q := by rw [hc_eq]; simp only [assoc]
      _ = kernel.ι G.c ≫ facDC.e ≫ t₀ ≫ q := by rw [hkp.w]
      _ = (kernel.ι G.c ≫ G.d) ≫ q := by rw [← assoc facDC.e, het₀, assoc]
  let v : kernel G.c ⟶ facDC.I := (hkp.lift' 0 (kernel.ι G.c ≫ G.d) hkq).1
  have hv₀ : v ≫ t₀ = 0 := (hkp.lift' 0 (kernel.ι G.c ≫ G.d) hkq).2.1
  have hv₁ : v ≫ t₁ = kernel.ι G.c ≫ G.d := (hkp.lift' 0 (kernel.ι G.c ≫ G.d) hkq).2.2
  have : StrongEpi facDC.e := facDC.e_strong_epi
  have hRegE : IsRegularEpi facDC.e := isRegularEpi_of_strongEpi facDC.e
  let P := pullback v facDC.e
  let pY : P ⟶ kernel G.c := pullback.fst v facDC.e
  let gP : P ⟶ G.G₁ := pullback.snd v facDC.e
  have : IsRegularEpi pY :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback v facDC.e).flip hRegE
  have hgP_d : gP ≫ G.d = 0 := by
    rw [← het₀, ← assoc, ← pullback.condition, assoc, hv₀, comp_zero]
  let pX : P ⟶ kernel G.d := kernel.lift G.d gP hgP_d
  have hpX_norm : (pY ≫ kernel.ι G.c) ≫ G.d = pX ≫ reflGraphNormalization G := by
    have hgP_c : gP ≫ G.c = gP ≫ facDC.e ≫ t₁ := congrArg (gP ≫ ·) het₁.symm
    calc (pY ≫ kernel.ι G.c) ≫ G.d
      _ = pY ≫ v ≫ t₁ := by rw [hv₁, assoc]
      _ = (pY ≫ v) ≫ t₁ := (assoc _ _ _).symm
      _ = (gP ≫ facDC.e) ≫ t₁ := by rw [pullback.condition]
      _ = gP ≫ G.c := (assoc gP facDC.e t₁).trans hgP_c.symm
      _ = (pX ≫ kernel.ι G.d) ≫ G.c := by rw [kernel.lift_ι]
      _ = pX ≫ reflGraphNormalization G := by rw [assoc, reflGraphNormalization_def]
  let w : P ⟶ kernel G.d ⨯ kernel G.d :=
    pullback.lift (pY ≫ kernel.ι G.c) pX hpX_norm ≫ θHom
  have hw_φ' : w ≫ φ' = pY ≫ kernel.ι G.c := by
    dsimp only [w]
    rw [assoc, hθHom_inv, pullback.lift_fst]
  have hw_snd : w ≫ Limits.prod.snd = pX := by
    change (pullback.lift (pY ≫ kernel.ι G.c) pX hpX_norm ≫
      Limits.prod.lift ζ (pullback.snd G.d (reflGraphNormalization G))) ≫ Limits.prod.snd = pX
    rw [assoc, Limits.prod.lift_snd, pullback.lift_snd]
  have ha_norm : (w ≫ Limits.prod.fst) ≫ reflGraphNormalization G = 0 := by
    rw [assoc, ← hφ'_c, ← assoc, hw_φ', assoc, kernel.condition, comp_zero]
  let a₀ : P ⟶ kernel (reflGraphNormalization G) :=
    kernel.lift (reflGraphNormalization G) (w ≫ Limits.prod.fst) ha_norm
  have hcoop_a : HuqCooperate (𝟙 (kernel G.d)) (w ≫ Limits.prod.fst) := by
    have h1 := hcent.comp_left (𝟙 (kernel G.d)) a₀
    rwa [id_comp, kernel.lift_ι] at h1
  rw [huqCooperate_iff] at hcoop_a
  obtain ⟨χ, hχL, hχR⟩ := hcoop_a
  have hcoop_w :
      HuqCooperate (Limits.prod.lift (𝟙 (kernel G.d)) (0 : kernel G.d ⟶ kernel G.d)) w := by
    rw [huqCooperate_iff]
    refine ⟨Limits.prod.lift χ (Limits.prod.snd ≫ pX), ?_, ?_⟩
    · exact Limits.prod.hom_ext (by simp [hχL]) (by simp)
    · exact Limits.prod.hom_ext (by simp [hχR]) (by simp [hw_snd])
  have hcoop_pY : HuqCooperate (kernel.ι G.d) (pY ≫ kernel.ι G.c) := by
    have h1 := hcoop_w.comp_right φ'
    rwa [hk_φ', hw_φ'] at h1
  exact HuqCooperate.of_comp_regularEpi_right hP hcoop_pY

/-- Any Smith connector between the kernel pairs `(pullback.fst G.d G.d, pullback.snd G.d G.d)`
and `(pullback.fst G.c G.c, pullback.snd G.c G.c)` induces a multiplication on `G`. -/
lemma isMultiplicativeGraph_of_hasSmithConnector [HasPullbacks C] {G : InternalReflGraph C}
    (hconn : HasSmithConnector (pullback.fst G.d G.d) (pullback.snd G.d G.d)
      (pullback.fst G.c G.c) (pullback.snd G.c G.c)) : IsMultiplicativeGraph G := by
  rw [hasSmithConnector_iff] at hconn
  obtain ⟨p, hp⟩ := hconn
  rw [isSmithConnector_iff] at hp
  obtain ⟨δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, hp₁, hp₂⟩ := hp
  let uR : pullback G.d G.c ⟶ pullback G.d G.d :=
    pullback.lift (pullback.fst G.d G.c) (pullback.fst G.d G.c ≫ G.d ≫ G.e) (by simp)
  let uS : pullback G.d G.c ⟶ pullback G.c G.c :=
    pullback.lift (pullback.snd G.d G.c ≫ G.c ≫ G.e) (pullback.snd G.d G.c) (by simp)
  let μ : pullback G.d G.c ⟶ pullback (pullback.snd G.d G.d) (pullback.fst G.c G.c) :=
    pullback.lift uR uS (by
      dsimp only [uR, uS]
      rw [pullback.lift_snd, pullback.lift_fst, ← assoc, ← assoc, pullback.condition])
  have hμ_fst : μ ≫ pullback.fst (pullback.snd G.d G.d) (pullback.fst G.c G.c) = uR :=
    pullback.lift_fst _ _ _
  have hμ_snd : μ ≫ pullback.snd (pullback.snd G.d G.d) (pullback.fst G.c G.c) = uS :=
    pullback.lift_snd _ _ _
  let iL₁ : G.G₁ ⟶ pullback G.d G.d := pullback.lift (𝟙 G.G₁) (G.d ≫ G.e) (by simp)
  have hiL₁_snd : iL₁ ≫ pullback.snd G.d G.d = G.d ≫ G.e := pullback.lift_snd _ _ _
  have huR_inl : multInl G ≫ uR = iL₁ :=
    pullback.hom_ext (by dsimp only [uR, iL₁]; simp) (by dsimp only [uR, iL₁]; simp)
  have huS_inl : multInl G ≫ uS = iL₁ ≫ pullback.snd G.d G.d ≫ δS :=
    pullback.hom_ext
      (by dsimp only [uS]
          rw [assoc, pullback.lift_fst, multInl_snd_assoc]
          simp only [assoc]
          rw [← assoc G.e G.c, G.ec, id_comp, hδS₁, comp_id, hiL₁_snd])
      (by dsimp only [uS]
          rw [assoc, pullback.lift_snd, multInl_snd]
          simp only [assoc]
          rw [hδS₂, comp_id, hiL₁_snd])
  have hInl_μ : multInl G ≫ μ =
      iL₁ ≫ pullback.lift (𝟙 (pullback G.d G.d)) (pullback.snd G.d G.d ≫ δS)
        (by rw [id_comp, assoc, hδS₁, comp_id]) :=
    pullback.hom_ext
      (by rw [assoc, hμ_fst, huR_inl, assoc, pullback.lift_fst, comp_id])
      (by rw [assoc, hμ_snd, huS_inl, assoc, pullback.lift_snd])
  let iR₁ : G.G₁ ⟶ pullback G.c G.c := pullback.lift (G.c ≫ G.e) (𝟙 G.G₁) (by simp)
  have hiR₁_fst : iR₁ ≫ pullback.fst G.c G.c = G.c ≫ G.e := pullback.lift_fst _ _ _
  have huR_inr : multInr G ≫ uR = iR₁ ≫ pullback.fst G.c G.c ≫ δR :=
    pullback.hom_ext
      (by dsimp only [uR]
          rw [assoc, pullback.lift_fst, multInr_fst]
          simp only [assoc]
          rw [hδR₁, comp_id, hiR₁_fst])
      (by dsimp only [uR]
          rw [assoc, pullback.lift_snd, multInr_fst_assoc]
          simp only [assoc]
          rw [← assoc G.e G.d, G.ed, id_comp, hδR₂, comp_id, hiR₁_fst])
  have huS_inr : multInr G ≫ uS = iR₁ :=
    pullback.hom_ext (by dsimp only [uS, iR₁]; simp) (by dsimp only [uS, iR₁]; simp)
  have hInr_μ : multInr G ≫ μ =
      iR₁ ≫ pullback.lift (pullback.fst G.c G.c ≫ δR) (𝟙 (pullback G.c G.c))
        (by rw [assoc, hδR₂, comp_id, id_comp]) :=
    pullback.hom_ext
      (by rw [assoc, hμ_fst, huR_inr, assoc, pullback.lift_fst])
      (by rw [assoc, hμ_snd, huS_inr, assoc, pullback.lift_snd, comp_id])
  rw [isMultiplicativeGraph_iff]
  refine ⟨μ ≫ p, ?_, ?_⟩
  · rw [← assoc, hInl_μ, assoc, hp₁]; exact pullback.lift_fst _ _ _
  · rw [← assoc, hInr_μ, assoc, hp₂]; exact pullback.lift_snd _ _ _

/-- **Equivalence of `(SM)` and `(SH)`** (Martins-Ferreira and Van der Linden `[MVdL12]`): in any
semi-abelian category `C`, condition `(SM)` (`StarMultiplicativeIsMultiplicative C`, every
star-multiplicative reflexive graph is multiplicative) is equivalent to condition `(SH)`
(`SmithIsHuq hC`, two effective equivalence relations centralize each other iff their normalizations
Huq-cooperate). -/
theorem starMultiplicativeIsMultiplicative_iff_smithIsHuq [HasZeroMorphisms C]
    [HasFiniteLimits C] (hC : IsSemiAbelian C) :
    StarMultiplicativeIsMultiplicative C ↔ SmithIsHuq hC := by
  have := hC.hasZeroObject
  let _ := hC.regular
  have hP := hC.isProtomodular
  have hB := hP.isBournProtomodular
  rw [starMultiplicativeIsMultiplicative_iff, smithIsHuq_iff_huqCooperate]
  refine ⟨fun hSM A R S ↦ ?_, fun hSH G hG ↦ ?_⟩
  · refine ⟨fun h ↦ h.huqCooperate_normalization hC.isHomological, fun hcoop_norm ↦ ?_⟩
    induction R, S using EffEqRel.ind₂ with | @h R₀ S₀ r₁ r₂ hr s₁ s₂ hs =>
    have := hr.isNormalMono_kernel_comp.mono
    have := hs.isNormalMono_kernel_comp.mono
    rw [effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hC.isHomological r₁ r₂ hr,
      effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hC.isHomological s₁ s₂ hs,
      NormalSubobject.toSubobject_mk_of_mono, NormalSubobject.toSubobject_mk_of_mono] at hcoop_norm
    have hcoop₁ : HuqCooperate (kernel.ι r₁ ≫ r₂) (kernel.ι s₁ ≫ s₂) := by
      have h' := hcoop_norm.comp_left (Subobject.underlyingIso (kernel.ι r₁ ≫ r₂)).inv
        (Subobject.underlyingIso (kernel.ι s₁ ≫ s₂)).inv
      rwa [Subobject.underlyingIso_arrow, Subobject.underlyingIso_arrow] at h'
    obtain ⟨δR, hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl
    obtain ⟨δS, hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl
    obtain ⟨σR, hσR₁, hσR₂⟩ := hr.isInternalEqRel.symm
    obtain ⟨σS, hσS₁, hσS₂⟩ := hs.isInternalEqRel.symm
    let sKS : kernel s₂ ⟶ kernel s₁ :=
      kernel.lift s₁ (kernel.ι s₂ ≫ σS) (by rw [assoc, hσS₁, kernel.condition])
    have hcoop₂ : HuqCooperate (kernel.ι r₁ ≫ r₂) (kernel.ι s₂ ≫ s₁) := by
      have h' := hcoop₁.comp_left (𝟙 (kernel r₁)) sKS
      rwa [id_comp, ← assoc, kernel.lift_ι, assoc, hσS₂] at h'
    rw [huqCooperate_iff] at hcoop₂
    obtain ⟨φ, hφL, hφR⟩ := hcoop₂
    obtain ⟨hcoeqR, hkpR⟩ := hr.hasCoequalizer_and_isKernelPair
    obtain ⟨hcoeqS, hkpS⟩ := hs.hasCoequalizer_and_isKernelPair
    have : HasCoequalizer r₁ r₂ := hcoeqR
    have : HasCoequalizer s₁ s₂ := hcoeqS
    have hiX_qR : (kernel.ι r₁ ≫ r₂) ≫ coequalizer.π r₁ r₂ = 0 := by
      rw [assoc, ← hkpR.w, ← assoc, kernel.condition, zero_comp]
    have hiY_qS : (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π s₁ s₂ = 0 := by
      rw [assoc, hkpS.w, ← assoc, kernel.condition, zero_comp]
    let prodXY : SplitExtOverCat (kernel s₂) (kernel r₁) := trivSplitExt (kernel s₂) (kernel r₁)
    have hφ_qR : φ ≫ coequalizer.π r₁ r₂ =
        Limits.prod.snd ≫ (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π r₁ r₂ :=
      prodXY.toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hP
        (by change Limits.prod.lift (𝟙 (kernel r₁)) 0 ≫ φ ≫ coequalizer.π r₁ r₂ =
              Limits.prod.lift (𝟙 (kernel r₁)) 0 ≫
                Limits.prod.snd ≫ (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π r₁ r₂
            rw [← assoc, hφL, hiX_qR, Limits.prod.lift_snd_assoc, zero_comp])
        (by change Limits.prod.lift 0 (𝟙 (kernel s₂)) ≫ φ ≫ coequalizer.π r₁ r₂ =
              Limits.prod.lift 0 (𝟙 (kernel s₂)) ≫
                Limits.prod.snd ≫ (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π r₁ r₂
            rw [← assoc, hφR, assoc, Limits.prod.lift_snd_assoc, id_comp])
    have hφ_qS : φ ≫ coequalizer.π s₁ s₂ =
        Limits.prod.fst ≫ (kernel.ι r₁ ≫ r₂) ≫ coequalizer.π s₁ s₂ :=
      prodXY.toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hP
        (by change Limits.prod.lift (𝟙 (kernel r₁)) 0 ≫ φ ≫ coequalizer.π s₁ s₂ =
              Limits.prod.lift (𝟙 (kernel r₁)) 0 ≫
                Limits.prod.fst ≫ (kernel.ι r₁ ≫ r₂) ≫ coequalizer.π s₁ s₂
            rw [← assoc, hφL, assoc, Limits.prod.lift_fst_assoc, id_comp])
        (by change Limits.prod.lift 0 (𝟙 (kernel s₂)) ≫ φ ≫ coequalizer.π s₁ s₂ =
              Limits.prod.lift 0 (𝟙 (kernel s₂)) ≫
                Limits.prod.fst ≫ (kernel.ι r₁ ≫ r₂) ≫ coequalizer.π s₁ s₂
            rw [← assoc, hφR, hiY_qS, Limits.prod.lift_fst_assoc, zero_comp])
    let G : InternalReflGraph C :=
      { G₁ := pullback r₂ s₁
        G₀ := A
        d := pullback.fst r₂ s₁ ≫ r₁
        c := pullback.snd r₂ s₁ ≫ s₂
        e := pullback.lift δR δS (hδR₂.trans hδS₁.symm)
        ed := by rw [pullback.lift_fst_assoc, hδR₁]
        ec := by rw [pullback.lift_snd_assoc, hδS₂] }
    let uR : kernel G.d ⟶ R₀ := kernel.ι G.d ≫ pullback.fst r₂ s₁
    let uS : kernel G.d ⟶ S₀ := kernel.ι G.d ≫ pullback.snd r₂ s₁
    have huR_r₁ : uR ≫ r₁ = 0 := by dsimp only [uR]; rw [assoc]; exact kernel.condition G.d
    let xd : kernel G.d ⟶ kernel r₁ := kernel.lift r₁ uR huR_r₁
    have hxd_r₂ : xd ≫ kernel.ι r₁ ≫ r₂ = uR ≫ r₂ := by rw [← assoc, kernel.lift_ι]
    have huS_s₁ : uS ≫ s₁ = xd ≫ kernel.ι r₁ ≫ r₂ := by
      calc uS ≫ s₁ = kernel.ι G.d ≫ pullback.snd r₂ s₁ ≫ s₁ := assoc _ _ _
        _ = kernel.ι G.d ≫ pullback.fst r₂ s₁ ≫ r₂ := by rw [pullback.condition]
        _ = uR ≫ r₂ := (assoc _ _ _).symm
        _ = xd ≫ kernel.ι r₁ ≫ r₂ := hxd_r₂.symm
    let vR : kernel G.c ⟶ R₀ := kernel.ι G.c ≫ pullback.fst r₂ s₁
    let vS : kernel G.c ⟶ S₀ := kernel.ι G.c ≫ pullback.snd r₂ s₁
    have hvS_s₂ : vS ≫ s₂ = 0 := by dsimp only [vS]; rw [assoc]; exact kernel.condition G.c
    let yc : kernel G.c ⟶ kernel s₂ := kernel.lift s₂ vS hvS_s₂
    have hyc_s₁ : yc ≫ kernel.ι s₂ ≫ s₁ = vS ≫ s₁ := by rw [← assoc, kernel.lift_ι]
    have hvR_r₂ : vR ≫ r₂ = yc ≫ kernel.ι s₂ ≫ s₁ := by
      calc vR ≫ r₂ = kernel.ι G.c ≫ pullback.fst r₂ s₁ ≫ r₂ := assoc _ _ _
        _ = kernel.ι G.c ≫ pullback.snd r₂ s₁ ≫ s₁ := by rw [pullback.condition]
        _ = vS ≫ s₁ := (assoc _ _ _).symm
        _ = yc ≫ kernel.ι s₂ ≫ s₁ := hyc_s₁.symm
    let mid : kernel G.d ⨯ kernel G.c ⟶ A := Limits.prod.map xd yc ≫ φ
    have hΦR_eq : (Limits.prod.snd ≫ vR ≫ r₁) ≫ coequalizer.π r₁ r₂ =
        mid ≫ coequalizer.π r₁ r₂ := by
      calc (Limits.prod.snd ≫ vR ≫ r₁) ≫ coequalizer.π r₁ r₂
        _ = Limits.prod.snd ≫ vR ≫ r₁ ≫ coequalizer.π r₁ r₂ := by simp only [assoc]
        _ = Limits.prod.snd ≫ vR ≫ r₂ ≫ coequalizer.π r₁ r₂ := by rw [hkpR.w]
        _ = Limits.prod.snd ≫ (vR ≫ r₂) ≫ coequalizer.π r₁ r₂ := by simp only [assoc]
        _ = Limits.prod.snd ≫ yc ≫ (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π r₁ r₂ := by
            rw [hvR_r₂]; simp only [assoc]
        _ = Limits.prod.map xd yc ≫ Limits.prod.snd ≫
              (kernel.ι s₂ ≫ s₁) ≫ coequalizer.π r₁ r₂ := by rw [Limits.prod.map_snd_assoc]
        _ = Limits.prod.map xd yc ≫ φ ≫ coequalizer.π r₁ r₂ := by rw [hφ_qR]
        _ = mid ≫ coequalizer.π r₁ r₂ := (assoc _ _ _).symm
    let ΦR : kernel G.d ⨯ kernel G.c ⟶ R₀ := (hkpR.lift' (Limits.prod.snd ≫ vR ≫ r₁) mid hΦR_eq).1
    have hΦR₁ : ΦR ≫ r₁ = Limits.prod.snd ≫ vR ≫ r₁ :=
      (hkpR.lift' (Limits.prod.snd ≫ vR ≫ r₁) mid hΦR_eq).2.1
    have hΦR₂ : ΦR ≫ r₂ = mid := (hkpR.lift' (Limits.prod.snd ≫ vR ≫ r₁) mid hΦR_eq).2.2
    have hΦS_eq : mid ≫ coequalizer.π s₁ s₂ =
        (Limits.prod.fst ≫ uS ≫ s₂) ≫ coequalizer.π s₁ s₂ := by
      calc mid ≫ coequalizer.π s₁ s₂
        _ = Limits.prod.map xd yc ≫ φ ≫ coequalizer.π s₁ s₂ := assoc _ _ _
        _ = Limits.prod.map xd yc ≫ Limits.prod.fst ≫
              (kernel.ι r₁ ≫ r₂) ≫ coequalizer.π s₁ s₂ := by rw [hφ_qS]
        _ = Limits.prod.fst ≫ (xd ≫ kernel.ι r₁ ≫ r₂) ≫ coequalizer.π s₁ s₂ := by
            rw [Limits.prod.map_fst_assoc]; simp only [assoc]
        _ = Limits.prod.fst ≫ (uS ≫ s₁) ≫ coequalizer.π s₁ s₂ := by rw [← huS_s₁]
        _ = Limits.prod.fst ≫ uS ≫ s₁ ≫ coequalizer.π s₁ s₂ := by simp only [assoc]
        _ = Limits.prod.fst ≫ uS ≫ s₂ ≫ coequalizer.π s₁ s₂ := by rw [hkpS.w]
        _ = (Limits.prod.fst ≫ uS ≫ s₂) ≫ coequalizer.π s₁ s₂ := by simp only [assoc]
    let ΦS : kernel G.d ⨯ kernel G.c ⟶ S₀ := (hkpS.lift' mid (Limits.prod.fst ≫ uS ≫ s₂) hΦS_eq).1
    have hΦS₁ : ΦS ≫ s₁ = mid := (hkpS.lift' mid (Limits.prod.fst ≫ uS ≫ s₂) hΦS_eq).2.1
    have hΦS₂ : ΦS ≫ s₂ = Limits.prod.fst ≫ uS ≫ s₂ :=
      (hkpS.lift' mid (Limits.prod.fst ≫ uS ≫ s₂) hΦS_eq).2.2
    let Φ : kernel G.d ⨯ kernel G.c ⟶ G.G₁ := pullback.lift ΦR ΦS (hΦR₂.trans hΦS₁.symm)
    have hL_map : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ Limits.prod.map xd yc =
        xd ≫ Limits.prod.lift (𝟙 (kernel r₁)) 0 :=
      Limits.prod.hom_ext (by simp) (by simp)
    have hR_map : Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ Limits.prod.map xd yc =
        yc ≫ Limits.prod.lift 0 (𝟙 (kernel s₂)) :=
      Limits.prod.hom_ext (by simp) (by simp)
    have hL_ΦR : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ ΦR = uR :=
      hr.isInternalEqRel.hom_ext
        (by rw [assoc, hΦR₁, Limits.prod.lift_snd_assoc, zero_comp, huR_r₁])
        (by rw [assoc, hΦR₂]; dsimp only [mid]; rw [← assoc, hL_map, assoc, hφL, hxd_r₂])
    have hL_ΦS : Limits.prod.lift (𝟙 (kernel G.d)) 0 ≫ ΦS = uS :=
      hs.isInternalEqRel.hom_ext
        (by rw [assoc, hΦS₁]; dsimp only [mid]; rw [← assoc, hL_map, assoc, hφL, ← huS_s₁])
        (by rw [assoc, hΦS₂, Limits.prod.lift_fst_assoc, id_comp])
    have hR_ΦR : Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ ΦR = vR :=
      hr.isInternalEqRel.hom_ext
        (by rw [assoc, hΦR₁, Limits.prod.lift_snd_assoc, id_comp])
        (by rw [assoc, hΦR₂]; dsimp only [mid]; rw [← assoc, hR_map, assoc, hφR, ← hvR_r₂])
    have hR_ΦS : Limits.prod.lift 0 (𝟙 (kernel G.c)) ≫ ΦS = vS :=
      hs.isInternalEqRel.hom_ext
        (by rw [assoc, hΦS₁]; dsimp only [mid]; rw [← assoc, hR_map, assoc, hφR, hyc_s₁])
        (by rw [assoc, hΦS₂, Limits.prod.lift_fst_assoc, zero_comp, hvS_s₂])
    have hcoop_G : HuqCooperate (kernel.ι G.d) (kernel.ι G.c) := by
      rw [huqCooperate_iff]
      refine ⟨Φ, ?_, ?_⟩
      · exact pullback.hom_ext
          (by dsimp only [Φ]; rw [assoc, pullback.lift_fst, hL_ΦR])
          (by dsimp only [Φ]; rw [assoc, pullback.lift_snd, hL_ΦS])
      · exact pullback.hom_ext
          (by dsimp only [Φ]; rw [assoc, pullback.lift_fst, hR_ΦR])
          (by dsimp only [Φ]; rw [assoc, pullback.lift_snd, hR_ΦS])
    have hGpd : G.IsInternalGroupoid :=
      (isInternalGroupoid_iff_isMultiplicativeGraph hB G).mpr
        (hSM G (isStarMultiplicativeGraph_of_huqCooperate_kernels hC.isHomological hcoop_G))
    obtain ⟨m', _, _, _, _, _, hL, hR, _, _, _⟩ := hGpd
    let v₁ : pullback r₂ s₁ ⟶ G.G₁ :=
      pullback.lift (pullback.snd r₂ s₁ ≫ s₂ ≫ δR) (pullback.snd r₂ s₁ ≫ σS)
        (by rw [assoc, assoc, hδR₂, comp_id, assoc, hσS₁])
    let v₂ : pullback r₂ s₁ ⟶ G.G₁ :=
      pullback.lift (pullback.fst r₂ s₁ ≫ σR) (pullback.fst r₂ s₁ ≫ r₁ ≫ δS)
        (by rw [assoc, hσR₂, assoc, assoc, hδS₁, comp_id])
    have hv₁_fst : v₁ ≫ pullback.fst r₂ s₁ = pullback.snd r₂ s₁ ≫ s₂ ≫ δR :=
      pullback.lift_fst _ _ _
    have hv₁_snd : v₁ ≫ pullback.snd r₂ s₁ = pullback.snd r₂ s₁ ≫ σS :=
      pullback.lift_snd _ _ _
    have hv₂_fst : v₂ ≫ pullback.fst r₂ s₁ = pullback.fst r₂ s₁ ≫ σR :=
      pullback.lift_fst _ _ _
    have hv₂_snd : v₂ ≫ pullback.snd r₂ s₁ = pullback.fst r₂ s₁ ≫ r₁ ≫ δS :=
      pullback.lift_snd _ _ _
    have hd_eq : G.d = pullback.fst r₂ s₁ ≫ r₁ := rfl
    have hc_eq : G.c = pullback.snd r₂ s₁ ≫ s₂ := rfl
    have he_fst : G.e ≫ pullback.fst r₂ s₁ = δR := pullback.lift_fst _ _ _
    have he_snd : G.e ≫ pullback.snd r₂ s₁ = δS := pullback.lift_snd _ _ _
    have hv_cd : v₁ ≫ G.c = v₂ ≫ G.d := by
      rw [hc_eq, hd_eq, ← assoc v₁, hv₁_snd, assoc, hσS₂, ← assoc v₂, hv₂_fst, assoc, hσR₁,
        pullback.condition]
    have hv_fst : pullback.lift v₁ v₂ hv_cd ≫ pullback.fst G.c G.d = v₁ :=
      pullback.lift_fst _ _ _
    have hv_snd : pullback.lift v₁ v₂ hv_cd ≫ pullback.snd G.c G.d = v₂ :=
      pullback.lift_snd _ _ _
    let p : pullback r₂ s₁ ⟶ A := pullback.lift v₁ v₂ hv_cd ≫ m' ≫ pullback.fst r₂ s₁ ≫ r₂
    rw [EffEqRel.smithCentralize_mk_iff hr hs,
      smithCentralize_iff_hasSmithConnector hB hr.isInternalEqRel hs.isInternalEqRel,
      hasSmithConnector_iff]
    refine ⟨p, (isSmithConnector_iff _ _ _ _ _).mpr
      ⟨δR, δS, hδR₁, hδS₂, hδR₂, hδS₁, ?_, ?_⟩⟩
    · let j₁ : R₀ ⟶ pullback r₂ s₁ :=
        pullback.lift (𝟙 R₀) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id])
      have hj₁_fst : j₁ ≫ pullback.fst r₂ s₁ = 𝟙 R₀ := pullback.lift_fst _ _ _
      have hj₁_snd : j₁ ≫ pullback.snd r₂ s₁ = r₂ ≫ δS := pullback.lift_snd _ _ _
      have hi₁_v : j₁ ≫ pullback.lift v₁ v₂ hv_cd = (σR ≫ j₁) ≫ G.unitLeft := by
        refine pullback.hom_ext ?_ ?_
        · rw [assoc, hv_fst, assoc, G.unitLeft_fst]
          refine pullback.hom_ext ?_ ?_
          · rw [assoc, hv₁_fst, ← assoc j₁, hj₁_snd, assoc, ← assoc δS s₂, hδS₂, id_comp, hd_eq]
            simp only [assoc]
            rw [he_fst, ← assoc j₁, hj₁_fst, id_comp, ← assoc σR, hσR₁]
          · have hσS_δ : δS ≫ σS = δS := hs.isInternalEqRel.hom_ext
              (by rw [assoc, hσS₁, hδS₂, hδS₁]) (by rw [assoc, hσS₂, hδS₁, hδS₂])
            rw [assoc, hv₁_snd, ← assoc j₁, hj₁_snd, assoc, hσS_δ, hd_eq]
            simp only [assoc]
            rw [he_snd, ← assoc j₁, hj₁_fst, id_comp, ← assoc σR, hσR₁]
        · rw [assoc, hv_snd, assoc, G.unitLeft_snd, comp_id]
          refine pullback.hom_ext ?_ ?_
          · rw [assoc, hv₂_fst, ← assoc j₁, hj₁_fst, id_comp, assoc, hj₁_fst, comp_id]
          · rw [assoc, hv₂_snd, ← assoc j₁, hj₁_fst, id_comp, assoc, hj₁_snd, ← assoc σR, hσR₂]
      calc j₁ ≫ p
        _ = ((j₁ ≫ pullback.lift v₁ v₂ hv_cd) ≫ m') ≫ pullback.fst r₂ s₁ ≫ r₂ := by
              dsimp only [p]; simp only [assoc]
        _ = (σR ≫ j₁) ≫ (G.unitLeft ≫ m') ≫ pullback.fst r₂ s₁ ≫ r₂ := by
              rw [hi₁_v]; simp only [assoc]
        _ = r₁ := by rw [hL, id_comp, assoc, ← assoc j₁, hj₁_fst, id_comp, hσR₂]
    · let j₂ : S₀ ⟶ pullback r₂ s₁ :=
        pullback.lift (s₁ ≫ δR) (𝟙 S₀) (by rw [assoc, hδR₂, comp_id, id_comp])
      let j₂' : S₀ ⟶ G.G₁ :=
        pullback.lift (s₂ ≫ δR) σS (by rw [assoc, hδR₂, comp_id, hσS₁])
      have hj₂_fst : j₂ ≫ pullback.fst r₂ s₁ = s₁ ≫ δR := pullback.lift_fst _ _ _
      have hj₂_snd : j₂ ≫ pullback.snd r₂ s₁ = 𝟙 S₀ := pullback.lift_snd _ _ _
      have hj₂'_fst : j₂' ≫ pullback.fst r₂ s₁ = s₂ ≫ δR := pullback.lift_fst _ _ _
      have hj₂'_snd : j₂' ≫ pullback.snd r₂ s₁ = σS := pullback.lift_snd _ _ _
      have hi₂_v : j₂ ≫ pullback.lift v₁ v₂ hv_cd = j₂' ≫ G.unitRight := by
        refine pullback.hom_ext ?_ ?_
        · rw [assoc, hv_fst, assoc, G.unitRight_fst, comp_id]
          refine pullback.hom_ext ?_ ?_
          · rw [assoc, hv₁_fst, ← assoc j₂, hj₂_snd, id_comp, hj₂'_fst]
          · rw [assoc, hv₁_snd, ← assoc j₂, hj₂_snd, id_comp, hj₂'_snd]
        · rw [assoc, hv_snd, assoc, G.unitRight_snd]
          refine pullback.hom_ext ?_ ?_
          · have hσR_δ : δR ≫ σR = δR := hr.isInternalEqRel.hom_ext
              (by rw [assoc, hσR₁, hδR₂, hδR₁]) (by rw [assoc, hσR₂, hδR₁, hδR₂])
            rw [assoc, hv₂_fst, ← assoc j₂, hj₂_fst, assoc, hσR_δ, hc_eq]
            simp only [assoc]
            rw [he_fst, ← assoc j₂', hj₂'_snd, ← assoc σS, hσS₂]
          · rw [assoc, hv₂_snd, ← assoc j₂, hj₂_fst, assoc, ← assoc δR r₁, hδR₁, id_comp, hc_eq]
            simp only [assoc]
            rw [he_snd, ← assoc j₂', hj₂'_snd, ← assoc σS, hσS₂]
      calc j₂ ≫ p
        _ = ((j₂ ≫ pullback.lift v₁ v₂ hv_cd) ≫ m') ≫ pullback.fst r₂ s₁ ≫ r₂ := by
              dsimp only [p]; simp only [assoc]
        _ = j₂' ≫ (G.unitRight ≫ m') ≫ pullback.fst r₂ s₁ ≫ r₂ := by
              rw [hi₂_v]; simp only [assoc]
        _ = s₂ := by rw [hR, id_comp, ← assoc j₂', hj₂'_fst, assoc, hδR₂, comp_id]
  · have : IsSplitEpi G.d := ⟨⟨G.e, G.ed⟩⟩
    have : IsSplitEpi G.c := ⟨⟨G.e, G.ec⟩⟩
    have : IsRegularEpi G.d := isRegularEpi_of_strongEpi G.d
    have : IsRegularEpi G.c := isRegularEpi_of_strongEpi G.c
    have hcoop := huqCooperate_kernels_of_isStarMultiplicativeGraph hC hG
    have hcoop_sub :
        HuqCooperate
          (effEqRelOrderIsoNormalSubobject hC.isHomological G.G₁
            (EffEqRel.ofKernelPair G.d)).toSubobject.arrow
          (effEqRelOrderIsoNormalSubobject hC.isHomological G.G₁
            (EffEqRel.ofKernelPair G.c)).toSubobject.arrow := by
      rw [normalization_ofKernelPair hC.isHomological G.d,
        normalization_ofKernelPair hC.isHomological G.c,
        NormalSubobject.toSubobject_ofKernel, NormalSubobject.toSubobject_ofKernel]
      have h' := hcoop.comp_left (kernelSubobjectIso G.d).hom (kernelSubobjectIso G.c).hom
      rwa [kernelSubobject_arrow, kernelSubobject_arrow] at h'
    have hcent : (EffEqRel.ofKernelPair G.d).SmithCentralize (EffEqRel.ofKernelPair G.c) :=
      (hSH (EffEqRel.ofKernelPair G.d) (EffEqRel.ofKernelPair G.c)).mpr hcoop_sub
    have hcent_raw : SmithCentralize (pullback.fst G.d G.d) (pullback.snd G.d G.d)
        (pullback.fst G.c G.c) (pullback.snd G.c G.c) :=
      (EffEqRel.smithCentralize_mk_iff _ _).mp hcent
    exact isMultiplicativeGraph_of_hasSmithConnector
      (hcent_raw.hasSmithConnector (IsKernelPair.of_hasPullback G.d).isInternalEqRel
        (IsKernelPair.of_hasPullback G.c).isInternalEqRel)

end StarMultiplicativeAndSmithIsHuq

section CrossedModuleCharacterization
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C]

/-- In a semi-abelian category satisfying `SmithIsHuq hC`, an internal precrossed module
`hP : IsInternalPrecrossedModule ξ del` satisfying
`ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)` is an internal crossed
module. -/
theorem isInternalCrossedModule_of_actionCommute_conjAction [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hP : IsInternalPrecrossedModule ξ del)
    (hpff : ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)) :
    IsInternalCrossedModule ξ del := by
  have hSM : StarMultiplicativeIsMultiplicative C :=
    (starMultiplicativeIsMultiplicative_iff_smithIsHuq hC).mpr hSH
  have hStar : IsStarMultiplicativeGraph (precrossedReflGraph hP) :=
    (actionCommute_conjAction_iff_isStarMultiplicativeGraph hC hP).mp hpff
  rw [isInternalCrossedModule_iff]
  exact ⟨hP, (isInternalGroupoid_iff_isMultiplicativeGraph hC.isProtomodular.isBournProtomodular
    (precrossedReflGraph hP)).mpr (hSM (precrossedReflGraph hP) hStar)⟩

/-- Subobject commutator form of `isInternalCrossedModule_of_actionCommute_conjAction`. -/
theorem isInternalCrossedModule_of_actionCommutator_conjAction_eq_bot [HasZeroObject C] [Regular C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hP : IsInternalPrecrossedModule ξ del)
    (hpff : actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥) :
    IsInternalCrossedModule ξ del :=
  isInternalCrossedModule_of_actionCommute_conjAction hC hSH hP
    ((actionCommute_iff_actionCommutator_eq_bot hC (conjAction X) (semidirectKer ξ)
      (del ≫ semidirectSec ξ)).mpr hpff)

/-- In a semi-abelian category satisfying `SmithIsHuq hC`, an internal precrossed module `(del, ξ)`
is an internal crossed module if and only if the Peiffer commutator
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)` vanishes. -/
theorem isInternalCrossedModule_iff_actionCommutator_conjAction_eq_bot [HasZeroObject C] [Regular C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hP : IsInternalPrecrossedModule ξ del) :
    IsInternalCrossedModule ξ del ↔
      actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ :=
  ⟨fun hX ↦ hX.actionCommutator_conjAction_eq_bot hC,
    isInternalCrossedModule_of_actionCommutator_conjAction_eq_bot hC hSH hP⟩

/-- **Combined Twisted Commutativity Characterization of Internal Crossed Modules**: in a
semi-abelian category satisfying `SmithIsHuq hC`, `(del, ξ)` is an internal crossed module if and
only if `ActionCommute ξ del (𝟙 B)` and
`ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)`. -/
theorem isInternalCrossedModule_iff_actionCommute_and_peiffer [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalCrossedModule ξ del ↔
      ActionCommute ξ del (𝟙 B) ∧
      ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) := by
  refine ⟨fun hX ↦ ⟨(isInternalPrecrossedModule_iff_actionCommute ξ del).mp
      hX.isInternalPrecrossedModule, hX.actionCommute_conjAction hC⟩,
    fun ⟨hpcm, hpff⟩ ↦ isInternalCrossedModule_of_actionCommute_conjAction hC hSH
      ((isInternalPrecrossedModule_iff_actionCommute ξ del).mpr hpcm) hpff⟩

/-- **Combined Twisted Commutator Characterization of Internal Crossed Modules**: in a semi-abelian
category satisfying `SmithIsHuq hC`, `(del, ξ)` is an internal crossed module if and only if both
twisted commutators `actionCommutator ξ del (𝟙 B)` and
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)` vanish. -/
theorem isInternalCrossedModule_iff_actionCommutators_eq_bot [HasZeroObject C] [Regular C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalCrossedModule ξ del ↔
      actionCommutator ξ del (𝟙 B) = ⊥ ∧
      actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ := by
  rw [isInternalCrossedModule_iff_actionCommute_and_peiffer hC hSH ξ del,
    actionCommute_iff_actionCommutator_eq_bot hC ξ del (𝟙 B),
    actionCommute_iff_actionCommutator_eq_bot hC (conjAction X) (semidirectKer ξ)
      (del ≫ semidirectSec ξ)]

end CrossedModuleCharacterization

end Papers.arxiv_2311_07489

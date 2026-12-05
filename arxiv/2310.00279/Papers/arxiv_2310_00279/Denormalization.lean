module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.Normalization
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Denormalization, Strong Cokernel/Kernel Coincidence, and Equivalence with Arrows

This module formalizes the denormalization construction and normalization–denormalization
equivalence from Section 5 of *Completion under strong homotopy cokernels* (Enrico M. Vitale,
`arXiv:2310.00279`) under standard Lean axioms:

- the denormalization functor `denormalizationFunctor`
  ($\mathcal{D} : \mathrm{Arr}(\mathcal{A}) \to \mathrm{RG}(\mathcal{A})$) on an additive
  category, together with its compatibility isomorphisms `gammaCompDenormalizationIso` and
  `lambdaCompDenormalizationIso` with the pre-denormalization functors $\Gamma'$ and $\Lambda'$;
- the canonical kernel identification `kernelDenormFstIso` for `biprod.fst`, the lift
  `denormalization` of $\mathcal{D}$ to a `NullhomotopyFunctor`, and the bijection
  `denormalization_mapNullhomotopy_bijective` on nullhomotopies;
- the splitting morphism `reflGraphKernelDelta` ($\delta : G_1 \to \ker(d)$ characterized by
  $\delta \cdot k_d = \mathrm{id} - d \cdot e$), the explicit reflexive-graph isomorphism
  `reflGraphIsoDenormalizationNormalization`, the natural isomorphisms
  `denormalizationNormalizationIso` and `normalizationDenormalizationIso`, the category
  equivalence `arrowEquivInternalReflGraph : Arrow A ≌ InternalReflGraph A`, and the lifted
  2-isomorphisms `denormalizationCompNormalizationIso` and
  `normalizationCompDenormalizationIso` in `NullhomotopyCat`;
- the coincidence of the strong $\Theta$-homotopy cokernel of $\Gamma'(a)$
  (`denormalization_isStrongHomotopyCokernel_gammaPrime`) and the strong $\Theta$-homotopy kernel
  of $\Lambda'(a)$ (`denormalization_isStrongHomotopyKernel_lambdaPrime`) on the common object
  `(denormalizationFunctor A).obj a`.

## Main declarations

- `Papers.arxiv_2310_00279.denormalizationFunctor`, `gammaCompDenormalizationIso`,
  `lambdaCompDenormalizationIso`
- `Papers.arxiv_2310_00279.kernelDenormFstIso`, `denormalization`,
  `denormalizationNullhomotopyEquiv`, `denormalization_mapNullhomotopy_bijective`
- `Papers.arxiv_2310_00279.reflGraphKernelDelta`,
  `reflGraphIsoDenormalizationNormalization`, `denormalizationNormalizationIso`,
  `normalizationDenormalizationIso`, `arrowEquivInternalReflGraph`,
  `denormalizationCompNormalizationIso`, `normalizationCompDenormalizationIso`
- `Papers.arxiv_2310_00279.denormCokernelLeg`, `denormCokernelNullhomotopy`,
  `denormalization_isStrongHomotopyCokernel_gammaPrime`,
  `denormKernelLeg`, `denormKernelNullhomotopy`,
  `denormalization_isStrongHomotopyKernel_lambdaPrime`,
  `denormalization_isStrongHomotopyCokernel_and_kernel`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{TextCof=Nof}` -> `denormalizationFunctor`, `denormalization`,
  `denormalization_mapNullhomotopy_bijective`, `denormCokernelLeg`, `denormCokernelNullhomotopy`,
  `denormalization_isStrongHomotopyCokernel_gammaPrime`, `denormKernelLeg`,
  `denormKernelNullhomotopy`, `denormalization_isStrongHomotopyKernel_lambdaPrime`,
  `reflGraphKernelDelta`, `reflGraphIsoDenormalizationNormalization`,
  `denormalizationNormalizationIso`, `normalizationDenormalizationIso`,
  `arrowEquivInternalReflGraph`, `denormalizationCompNormalizationIso`,
  `normalizationCompDenormalizationIso`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

/-! ## The denormalization functor `𝒟 : Arrow A ⥤ InternalReflGraph A` -/

section DenormalizationFunctor

universe v u

variable (A : Type u) [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]

/-- The denormalization functor `Arrow A ⥤ InternalReflGraph A` sending an arrow
`a : a.left ⟶ a.right` to the reflexive graph
`(a.right ⊞ a.left ⇉ a.right, biprod.fst, biprod.desc (𝟙 a.right) a.hom, biprod.inl)`. -/
@[expose, implicit_reducible]
noncomputable def denormalizationFunctor : Arrow A ⥤ InternalReflGraph A where
  obj a :=
    { G₁ := a.right ⊞ a.left
      G₀ := a.right
      d := biprod.fst
      c := biprod.desc (𝟙 a.right) a.hom
      e := biprod.inl
      ed := by simp
      ec := by simp }
  map {a b} sq :=
    { φ₁ := biprod.map sq.right sq.left
      φ₀ := sq.right
      comm_d := by simp
      comm_c := by
        apply biprod.hom_ext'
        · simp
        · simp
      comm_e := by simp }
  map_id a := by
    apply InternalReflGraph.hom_ext
    · apply biprod.hom_ext <;> simp
    · rfl
  map_comp {a b c} sq₁ sq₂ := by
    apply InternalReflGraph.hom_ext
    · apply biprod.hom_ext <;> simp
    · rfl

@[simp]
lemma denormalizationFunctor_obj_G₁ (a : Arrow A) :
    ((denormalizationFunctor A).obj a).G₁ = (a.right ⊞ a.left) := rfl

@[simp]
lemma denormalizationFunctor_obj_G₀ (a : Arrow A) :
    ((denormalizationFunctor A).obj a).G₀ = a.right := rfl

@[simp]
lemma denormalizationFunctor_obj_d (a : Arrow A) :
    ((denormalizationFunctor A).obj a).d = biprod.fst := rfl

@[simp]
lemma denormalizationFunctor_obj_c (a : Arrow A) :
    ((denormalizationFunctor A).obj a).c = biprod.desc (𝟙 a.right) a.hom := rfl

@[simp]
lemma denormalizationFunctor_obj_e (a : Arrow A) :
    ((denormalizationFunctor A).obj a).e = biprod.inl := rfl

@[simp]
lemma denormalizationFunctor_map_φ₁ {a b : Arrow A} (sq : a ⟶ b) :
    ((denormalizationFunctor A).map sq).φ₁ = biprod.map sq.right sq.left := rfl

@[simp]
lemma denormalizationFunctor_map_φ₀ {a b : Arrow A} (sq : a ⟶ b) :
    ((denormalizationFunctor A).map sq).φ₀ = sq.right := rfl

/-- Compatibility isomorphism `gammaFunctor A ⋙ denormalizationFunctor A ≅ gammaPrimeFunctor A`.
-/
noncomputable def gammaCompDenormalizationIso [HasZeroObject A] :
    gammaFunctor A ⋙ denormalizationFunctor A ≅ gammaPrimeFunctor A :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { φ₁ := biprod.fst
            φ₀ := 𝟙 X
            comm_d := by
              change biprod.fst ≫ 𝟙 X = biprod.fst ≫ 𝟙 X
              rfl
            comm_c := by
              change biprod.fst ≫ 𝟙 X = biprod.desc (𝟙 X) (initial.to X) ≫ 𝟙 X
              apply biprod.hom_ext'
              · simp
              · exact initial.hom_ext _ _
            comm_e := by
              change biprod.inl ≫ biprod.fst = 𝟙 X ≫ 𝟙 X
              simp }
        inv :=
          { φ₁ := biprod.inl
            φ₀ := 𝟙 X
            comm_d := by
              change biprod.inl ≫ biprod.fst = 𝟙 X ≫ 𝟙 X
              simp
            comm_c := by
              change biprod.inl ≫ biprod.desc (𝟙 X) (initial.to X) = 𝟙 X ≫ 𝟙 X
              simp
            comm_e := by
              change 𝟙 X ≫ biprod.inl = 𝟙 X ≫ biprod.inl
              rfl }
        hom_inv_id := by
          apply InternalReflGraph.hom_ext
          · change biprod.fst ≫ biprod.inl = 𝟙 (X ⊞ ⊥_ A)
            apply biprod.hom_ext'
            · simp
            · exact initial.hom_ext _ _
          · simp
        inv_hom_id := by
          apply InternalReflGraph.hom_ext
          · change biprod.inl ≫ biprod.fst = 𝟙 X
            simp
          · simp })
    (fun {X Y} f ↦ by
      apply InternalReflGraph.hom_ext
      · change biprod.map f (𝟙 (⊥_ A)) ≫ biprod.fst = biprod.fst ≫ f
        simp
      · simp)

@[simp]
lemma gammaCompDenormalizationIso_hom_app_φ₁ [HasZeroObject A] (X : A) :
    ((gammaCompDenormalizationIso A).hom.app X).φ₁ = biprod.fst := by rfl

@[simp]
lemma gammaCompDenormalizationIso_hom_app_φ₀ [HasZeroObject A] (X : A) :
    ((gammaCompDenormalizationIso A).hom.app X).φ₀ = 𝟙 X := by rfl

@[simp]
lemma gammaCompDenormalizationIso_inv_app_φ₁ [HasZeroObject A] (X : A) :
    ((gammaCompDenormalizationIso A).inv.app X).φ₁ = biprod.inl := by rfl

@[simp]
lemma gammaCompDenormalizationIso_inv_app_φ₀ [HasZeroObject A] (X : A) :
    ((gammaCompDenormalizationIso A).inv.app X).φ₀ = 𝟙 X := by rfl

/-- Compatibility isomorphism
`lambdaFunctor A ⋙ denormalizationFunctor A ≅ lambdaPrimeFunctor A`. -/
noncomputable def lambdaCompDenormalizationIso [HasZeroObject A] :
    lambdaFunctor A ⋙ denormalizationFunctor A ≅ lambdaPrimeFunctor A :=
  let eTerm : ⊤_ A ≅ (0 : A) := terminalIsTerminal.uniqueUpToIso (isZero_zero A).isTerminal
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { φ₁ := biprod.snd
            φ₀ := eTerm.hom
            comm_d := (isZero_zero A).eq_of_tgt _ _
            comm_c := (isZero_zero A).eq_of_tgt _ _
            comm_e := by
              change biprod.inl ≫ biprod.snd = eTerm.hom ≫ (isZero_zero A).to_ X
              rw [biprod.inl_snd, (isZero_zero A).eq_of_src ((isZero_zero A).to_ X) 0, comp_zero] }
        inv :=
          { φ₁ := biprod.inr
            φ₀ := eTerm.inv
            comm_d := terminal.hom_ext _ _
            comm_c := terminal.hom_ext _ _
            comm_e := by
              have hto : (isZero_zero A).to_ X = 0 := (isZero_zero A).eq_of_src _ _
              have heinv : eTerm.inv = 0 := (isZero_zero A).eq_of_src _ _
              change (isZero_zero A).to_ X ≫ biprod.inr = eTerm.inv ≫ biprod.inl
              rw [hto, heinv, zero_comp, zero_comp] }
        hom_inv_id := by
          apply InternalReflGraph.hom_ext
          · change biprod.snd ≫ biprod.inr = 𝟙 ((⊤_ A) ⊞ X)
            apply biprod.hom_ext
            · exact terminal.hom_ext _ _
            · simp
          · exact terminal.hom_ext _ _
        inv_hom_id := by
          apply InternalReflGraph.hom_ext
          · change biprod.inr ≫ biprod.snd = 𝟙 X
            simp
          · exact (isZero_zero A).eq_of_tgt _ _ })
    (fun {X Y} f ↦ by
      apply InternalReflGraph.hom_ext
      · change biprod.map (𝟙 (⊤_ A)) f ≫ biprod.snd = biprod.snd ≫ f
        simp
      · exact (isZero_zero A).eq_of_tgt _ _)

@[simp]
lemma lambdaCompDenormalizationIso_hom_app_φ₁ [HasZeroObject A] (X : A) :
    ((lambdaCompDenormalizationIso A).hom.app X).φ₁ = biprod.snd := by rfl

@[simp]
lemma lambdaCompDenormalizationIso_inv_app_φ₁ [HasZeroObject A] (X : A) :
    ((lambdaCompDenormalizationIso A).inv.app X).φ₁ = biprod.inr := by rfl

end DenormalizationFunctor

/-! ## Kernel of `biprod.fst` and nullhomotopy functor `denormalization` -/

section DenormalizationNullhomotopy

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A] [HasKernels A]

omit [HasKernels A] in
private lemma comp_snd_inr_eq_of_comp_fst_eq_zero {X Y Z : A} (f : Z ⟶ X ⊞ Y)
    (hf : f ≫ biprod.fst = 0) : f ≫ biprod.snd ≫ biprod.inr = f := by
  calc
    f ≫ biprod.snd ≫ biprod.inr
      = f ≫ biprod.fst ≫ biprod.inl + f ≫ biprod.snd ≫ biprod.inr := by
          rw [← Category.assoc f biprod.fst biprod.inl, hf, zero_comp, zero_add]
    _ = f ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          rw [Preadditive.comp_add]
    _ = f ≫ 𝟙 (X ⊞ Y) := by rw [biprod.total]
    _ = f := Category.comp_id f

/-- Canonical isomorphism `kernel ((denormalizationFunctor A).obj a).d ≅ a.left` given by
`kernel.ι _ ≫ biprod.snd` and the kernel lift of `biprod.inr`. -/
noncomputable def kernelDenormFstIso (a : Arrow A) :
    kernel ((denormalizationFunctor A).obj a).d ≅ a.left where
  hom := kernel.ι ((denormalizationFunctor A).obj a).d ≫ biprod.snd
  inv := kernel.lift ((denormalizationFunctor A).obj a).d biprod.inr (by simp)
  hom_inv_id := by
    apply equalizer.hom_ext
    rw [Category.assoc, Category.assoc, kernel.lift_ι, Category.id_comp]
    exact comp_snd_inr_eq_of_comp_fst_eq_zero _
      (kernel.condition (f := ((denormalizationFunctor A).obj a).d))
  inv_hom_id := by
    rw [← Category.assoc, kernel.lift_ι, biprod.inr_snd]

@[simp]
lemma kernelDenormFstIso_hom (a : Arrow A) :
    (kernelDenormFstIso a).hom = kernel.ι ((denormalizationFunctor A).obj a).d ≫ biprod.snd := by
  rfl

@[reassoc]
lemma kernelDenormFstIso_inv_comp_ι (a : Arrow A) :
    (kernelDenormFstIso a).inv ≫ kernel.ι ((denormalizationFunctor A).obj a).d = biprod.inr :=
  kernel.lift_ι _ _ _

@[reassoc]
lemma kernelDenormFstIso_hom_comp_inr (a : Arrow A) :
    (kernelDenormFstIso a).hom ≫ biprod.inr = kernel.ι ((denormalizationFunctor A).obj a).d := by
  rw [kernelDenormFstIso_hom, Category.assoc]
  exact comp_snd_inr_eq_of_comp_fst_eq_zero _
    (kernel.condition (f := ((denormalizationFunctor A).obj a).d))

@[reassoc]
lemma kernel_ι_denormalizationFunctor_comp_c (a : Arrow A) :
    kernel.ι ((denormalizationFunctor A).obj a).d ≫ ((denormalizationFunctor A).obj a).c =
      (kernelDenormFstIso a).hom ≫ a.hom := by
  rw [← kernelDenormFstIso_hom_comp_inr a, Category.assoc, denormalizationFunctor_obj_c,
    biprod.inr_desc]

variable (A)

/-- The denormalization morphism of categories with nullhomotopies
`(Arrow A, Θ_Δ) → (InternalReflGraph A, reflGraphNullhomotopyStructure A)`. -/
@[expose]
noncomputable def denormalization :
    NullhomotopyFunctor (Arrow.nullhomotopyStructure A) (reflGraphNullhomotopyStructure A) where
  toFunctor := denormalizationFunctor A
  mapNullhomotopy {a b sq} φ :=
    ⟨φ.1 ≫ biprod.inr,
      ⟨by simp,
       by simp [φ.2.2],
       by
         refine Eq.trans ?_ (normalizationFunctor_map_left_comp_ι A _).symm
         rw [← Category.assoc, kernel_ι_denormalizationFunctor_comp_c, Category.assoc,
           ← Category.assoc a.hom φ.1 biprod.inr, φ.2.1, ← biprod.inr_map sq.right sq.left,
           kernelDenormFstIso_hom_comp_inr_assoc]
         rfl⟩⟩
  map_whisker {w a b c} {sq} f φ h := by
    apply Subtype.ext
    refine Eq.trans ?_ (reflGraphNullhomotopy_congr_val _ _).symm
    rw [reflGraphNullhomotopy_whisker_val]
    change ((Arrow.nullhomotopyStructure A).whisker f φ h).1 ≫ biprod.inr =
      f.right ≫ (φ.1 ≫ biprod.inr) ≫ biprod.map h.right h.left
    rw [Arrow.nullhomotopyStructure_whisker_val]
    simp [Category.assoc]

@[simp]
lemma denormalization_toFunctor :
    (denormalization A).toFunctor = denormalizationFunctor A := rfl

@[simp]
lemma denormalization_mapNullhomotopy_val {a b : Arrow A} {sq : a ⟶ b}
    (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    ((denormalization A).mapNullhomotopy φ).1 = φ.1 ≫ biprod.inr := rfl

/-- Equivalence witnessing that `(denormalization A).mapNullhomotopy` is bijective on every
morphism of arrows. -/
noncomputable def denormalizationNullhomotopyEquiv {a b : Arrow A} (sq : a ⟶ b) :
    (Arrow.nullhomotopyStructure A).hom sq ≃
      (reflGraphNullhomotopyStructure A).hom ((denormalizationFunctor A).map sq) where
  toFun := (denormalization A).mapNullhomotopy
  invFun ψ :=
    ⟨ψ.1 ≫ biprod.snd,
      ⟨by
         let ψ₁ : a.right ⟶ b.right ⊞ b.left := ψ.1
         have hk := congrArg (fun k ↦ (kernelDenormFstIso a).inv ≫ k ≫ biprod.snd) ψ.2.2.2
         have hL : (kernelDenormFstIso a).inv ≫
             (kernel.ι ((denormalizationFunctor A).obj a).d ≫
               ((denormalizationFunctor A).obj a).c ≫ ψ₁) ≫ biprod.snd =
             a.hom ≫ ψ₁ ≫ biprod.snd := by
           rw [← Category.assoc, ← Category.assoc, kernelDenormFstIso_inv_comp_ι,
             denormalizationFunctor_obj_c, Category.assoc, Category.assoc, biprod.inr_desc_assoc]
         have hR : (kernelDenormFstIso a).inv ≫
             (((normalizationFunctor A).map ((denormalizationFunctor A).map sq)).left ≫
               kernel.ι ((denormalizationFunctor A).obj b).d) ≫ biprod.snd =
             sq.left := by
           let m : kernel ((denormalizationFunctor A).obj a).d ⟶
               kernel ((denormalizationFunctor A).obj b).d :=
             ((normalizationFunctor A).map ((denormalizationFunctor A).map sq)).left
           have hnorm : m ≫ kernel.ι ((denormalizationFunctor A).obj b).d =
               kernel.ι ((denormalizationFunctor A).obj a).d ≫
                 ((denormalizationFunctor A).map sq).φ₁ :=
             normalizationFunctor_map_left_comp_ι A ((denormalizationFunctor A).map sq)
           change (kernelDenormFstIso a).inv ≫
               (m ≫ kernel.ι ((denormalizationFunctor A).obj b).d) ≫ biprod.snd = sq.left
           rw [hnorm, ← Category.assoc, ← Category.assoc, kernelDenormFstIso_inv_comp_ι,
             denormalizationFunctor_map_φ₁, Category.assoc, biprod.inr_map_assoc,
             biprod.inr_snd, Category.comp_id]
         exact hL.symm.trans (hk.trans hR),
       by
         have hψ := comp_snd_inr_eq_of_comp_fst_eq_zero ψ.1 ψ.2.1
         calc
           (ψ.1 ≫ biprod.snd) ≫ b.hom
             = (ψ.1 ≫ biprod.snd ≫ biprod.inr) ≫ ((denormalizationFunctor A).obj b).c := by
                 simp [Category.assoc]
           _ = ψ.1 ≫ ((denormalizationFunctor A).obj b).c := by rw [hψ]
           _ = sq.right := ψ.2.2.1⟩⟩
  left_inv φ := Subtype.ext (by simp)
  right_inv ψ := reflGraphNullhomotopy_hom_ext (by
    change (ψ.1 ≫ biprod.snd) ≫ biprod.inr = ψ.1
    rw [Category.assoc]
    exact comp_snd_inr_eq_of_comp_fst_eq_zero ψ.1 ψ.2.1)

@[simp]
lemma denormalizationNullhomotopyEquiv_apply {a b : Arrow A} {sq : a ⟶ b}
    (φ : (Arrow.nullhomotopyStructure A).hom sq) :
    denormalizationNullhomotopyEquiv A sq φ = (denormalization A).mapNullhomotopy φ := by rfl

@[simp]
lemma denormalizationNullhomotopyEquiv_symm_val {a b : Arrow A} {sq : a ⟶ b}
    (ψ : (reflGraphNullhomotopyStructure A).hom ((denormalizationFunctor A).map sq)) :
    ((denormalizationNullhomotopyEquiv A sq).symm ψ).1 = ψ.1 ≫ biprod.snd := by rfl

/-- For every morphism `sq : a ⟶ b` in `Arrow A`, `(denormalization A).mapNullhomotopy` is a
bijection. -/
theorem denormalization_mapNullhomotopy_bijective {a b : Arrow A} (sq : a ⟶ b) :
    Function.Bijective (fun φ ↦ (denormalization A).mapNullhomotopy (g := sq) φ) :=
  (denormalizationNullhomotopyEquiv A sq).bijective

end DenormalizationNullhomotopy

/-! ## Equivalence of categories and 2-equivalence in `NullhomotopyCat` -/

section Equivalence

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasKernels A]

/-- The splitting morphism `δ : G.G₁ ⟶ kernel G.d` associated to an internal reflexive graph `G`
in an additive category with kernels, uniquely characterized by
`reflGraphKernelDelta G ≫ kernel.ι G.d = 𝟙 G.G₁ - G.d ≫ G.e`. -/
noncomputable def reflGraphKernelDelta (G : InternalReflGraph A) : G.G₁ ⟶ kernel G.d :=
  kernel.lift G.d (𝟙 G.G₁ - G.d ≫ G.e) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, G.ed, Category.comp_id, sub_self])

@[reassoc (attr := simp)]
lemma reflGraphKernelDelta_comp_ι (G : InternalReflGraph A) :
    reflGraphKernelDelta G ≫ kernel.ι G.d = 𝟙 G.G₁ - G.d ≫ G.e :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
lemma e_comp_reflGraphKernelDelta (G : InternalReflGraph A) :
    G.e ≫ reflGraphKernelDelta G = 0 := by
  apply (cancel_mono (kernel.ι G.d)).1
  rw [Category.assoc, reflGraphKernelDelta_comp_ι, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, G.ed, Category.id_comp, sub_self, zero_comp]

@[reassoc (attr := simp)]
lemma kernel_ι_comp_reflGraphKernelDelta (G : InternalReflGraph A) :
    kernel.ι G.d ≫ reflGraphKernelDelta G = 𝟙 (kernel G.d) := by
  apply (cancel_mono (kernel.ι G.d)).1
  rw [Category.assoc, reflGraphKernelDelta_comp_ι, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, kernel.condition, zero_comp, sub_zero, Category.id_comp]

lemma d_comp_e_add_reflGraphKernelDelta_comp_ι (G : InternalReflGraph A) :
    G.d ≫ G.e + reflGraphKernelDelta G ≫ kernel.ι G.d = 𝟙 G.G₁ := by
  rw [reflGraphKernelDelta_comp_ι, add_sub_cancel]

lemma reflGraphKernelDelta_naturality {G H : InternalReflGraph A} (f : G ⟶ H) :
    f.φ₁ ≫ reflGraphKernelDelta H =
      reflGraphKernelDelta G ≫ ((normalizationFunctor A).map f).left := by
  let m : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map f).left
  have hm : m ≫ kernel.ι H.d = kernel.ι G.d ≫ f.φ₁ := normalizationFunctor_map_left_comp_ι A f
  apply (cancel_mono (kernel.ι H.d)).1
  change (f.φ₁ ≫ reflGraphKernelDelta H) ≫ kernel.ι H.d =
    (reflGraphKernelDelta G ≫ m) ≫ kernel.ι H.d
  rw [Category.assoc, reflGraphKernelDelta_comp_ι, Category.assoc, hm,
    reflGraphKernelDelta_comp_ι_assoc, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.id_comp, ← Category.assoc f.φ₁ H.d H.e, f.comm_d,
    Category.assoc G.d f.φ₀ H.e, ← f.comm_e, Category.assoc]

variable [HasBinaryBiproducts A]

/-- The explicit isomorphism
`G ≅ (denormalizationFunctor A).obj ((normalizationFunctor A).obj G)` of internal reflexive graphs
given by `(biprod.lift G.d (reflGraphKernelDelta G), 𝟙 G.G₀)` and
`(biprod.desc G.e (kernel.ι G.d), 𝟙 G.G₀)`. -/
noncomputable def reflGraphIsoDenormalizationNormalization (G : InternalReflGraph A) :
    G ≅ (denormalizationFunctor A).obj ((normalizationFunctor A).obj G) where
  hom :=
    { φ₁ := biprod.lift G.d (reflGraphKernelDelta G)
      φ₀ := 𝟙 G.G₀
      comm_d := by
        change biprod.lift G.d (reflGraphKernelDelta G) ≫ biprod.fst = G.d ≫ 𝟙 G.G₀
        simp
      comm_c := by
        change biprod.lift G.d (reflGraphKernelDelta G) ≫
            biprod.desc (𝟙 G.G₀) (kernel.ι G.d ≫ G.c) = G.c ≫ 𝟙 G.G₀
        rw [biprod.lift_desc, Category.comp_id, Category.comp_id,
          reflGraphKernelDelta_comp_ι_assoc, Preadditive.sub_comp, Category.id_comp,
          Category.assoc, G.ec, Category.comp_id, add_sub_cancel]
      comm_e := by
        change G.e ≫ biprod.lift G.d (reflGraphKernelDelta G) = 𝟙 G.G₀ ≫ biprod.inl
        apply biprod.hom_ext <;> simp }
  inv :=
    { φ₁ := biprod.desc G.e (kernel.ι G.d)
      φ₀ := 𝟙 G.G₀
      comm_d := by
        change biprod.desc G.e (kernel.ι G.d) ≫ G.d = biprod.fst ≫ 𝟙 G.G₀
        apply biprod.hom_ext' <;> simp
      comm_c := by
        change biprod.desc G.e (kernel.ι G.d) ≫ G.c =
          biprod.desc (𝟙 G.G₀) (kernel.ι G.d ≫ G.c) ≫ 𝟙 G.G₀
        apply biprod.hom_ext' <;> simp
      comm_e := by
        change biprod.inl ≫ biprod.desc G.e (kernel.ι G.d) = 𝟙 G.G₀ ≫ G.e
        simp }
  hom_inv_id := by
    apply InternalReflGraph.hom_ext
    · change biprod.lift G.d (reflGraphKernelDelta G) ≫ biprod.desc G.e (kernel.ι G.d) = 𝟙 G.G₁
      rw [biprod.lift_desc, d_comp_e_add_reflGraphKernelDelta_comp_ι]
    · simp
  inv_hom_id := by
    apply InternalReflGraph.hom_ext
    · change biprod.desc G.e (kernel.ι G.d) ≫ biprod.lift G.d (reflGraphKernelDelta G) =
        𝟙 (G.G₀ ⊞ kernel G.d)
      apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp
      · apply biprod.hom_ext <;> simp
    · simp

@[simp]
lemma reflGraphIsoDenormalizationNormalization_hom_φ₁ (G : InternalReflGraph A) :
    (reflGraphIsoDenormalizationNormalization G).hom.φ₁ =
      biprod.lift G.d (reflGraphKernelDelta G) := by rfl

@[simp]
lemma reflGraphIsoDenormalizationNormalization_hom_φ₀ (G : InternalReflGraph A) :
    (reflGraphIsoDenormalizationNormalization G).hom.φ₀ = 𝟙 G.G₀ := by rfl

@[simp]
lemma reflGraphIsoDenormalizationNormalization_inv_φ₁ (G : InternalReflGraph A) :
    (reflGraphIsoDenormalizationNormalization G).inv.φ₁ = biprod.desc G.e (kernel.ι G.d) := by rfl

@[simp]
lemma reflGraphIsoDenormalizationNormalization_inv_φ₀ (G : InternalReflGraph A) :
    (reflGraphIsoDenormalizationNormalization G).inv.φ₀ = 𝟙 G.G₀ := by rfl

variable (A)

/-- Natural isomorphism
`normalizationFunctor A ⋙ denormalizationFunctor A ≅ 𝟭 (InternalReflGraph A)`. -/
noncomputable def denormalizationNormalizationIso :
    normalizationFunctor A ⋙ denormalizationFunctor A ≅ 𝟭 (InternalReflGraph A) :=
  NatIso.ofComponents
    (fun G ↦ (reflGraphIsoDenormalizationNormalization G).symm)
    (fun {G H} f ↦ by
      let m : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map f).left
      have hm : m ≫ kernel.ι H.d = kernel.ι G.d ≫ f.φ₁ := normalizationFunctor_map_left_comp_ι A f
      apply InternalReflGraph.hom_ext
      · change biprod.map f.φ₀ m ≫ biprod.desc H.e (kernel.ι H.d) =
          biprod.desc G.e (kernel.ι G.d) ≫ f.φ₁
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, f.comm_e]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, hm]
      · simp)

@[simp]
lemma denormalizationNormalizationIso_hom_app (G : InternalReflGraph A) :
    (denormalizationNormalizationIso A).hom.app G =
      (reflGraphIsoDenormalizationNormalization G).inv := by rfl

@[simp]
lemma denormalizationNormalizationIso_inv_app (G : InternalReflGraph A) :
    (denormalizationNormalizationIso A).inv.app G =
      (reflGraphIsoDenormalizationNormalization G).hom := by rfl

/-- Natural isomorphism
`denormalizationFunctor A ⋙ normalizationFunctor A ≅ 𝟭 (Arrow A)`. -/
noncomputable def normalizationDenormalizationIso :
    denormalizationFunctor A ⋙ normalizationFunctor A ≅ 𝟭 (Arrow A) :=
  NatIso.ofComponents
    (fun a ↦ Arrow.isoMk (kernelDenormFstIso a) (Iso.refl a.right) (by
      change (kernelDenormFstIso a).hom ≫ a.hom =
        (kernel.ι ((denormalizationFunctor A).obj a).d ≫ ((denormalizationFunctor A).obj a).c) ≫
          𝟙 a.right
      simpa using (kernel_ι_denormalizationFunctor_comp_c a).symm))
    (fun {a b} sq ↦ by
      apply Arrow.hom_ext
      · let m : kernel ((denormalizationFunctor A).obj a).d ⟶
            kernel ((denormalizationFunctor A).obj b).d :=
          ((normalizationFunctor A).map ((denormalizationFunctor A).map sq)).left
        have hm : m ≫ kernel.ι ((denormalizationFunctor A).obj b).d =
            kernel.ι ((denormalizationFunctor A).obj a).d ≫ biprod.map sq.right sq.left :=
          normalizationFunctor_map_left_comp_ι A ((denormalizationFunctor A).map sq)
        change m ≫ kernel.ι ((denormalizationFunctor A).obj b).d ≫ biprod.snd =
          (kernel.ι ((denormalizationFunctor A).obj a).d ≫ biprod.snd) ≫ sq.left
        rw [← Category.assoc, hm, Category.assoc, biprod.map_snd, Category.assoc]
      · change sq.right ≫ 𝟙 b.right = 𝟙 a.right ≫ sq.right
        simp)

@[simp]
lemma normalizationDenormalizationIso_hom_app_left (a : Arrow A) :
    ((normalizationDenormalizationIso A).hom.app a).left = (kernelDenormFstIso a).hom := by rfl

@[simp]
lemma normalizationDenormalizationIso_hom_app_right (a : Arrow A) :
    ((normalizationDenormalizationIso A).hom.app a).right = 𝟙 a.right := by rfl

@[simp]
lemma normalizationDenormalizationIso_inv_app_left (a : Arrow A) :
    ((normalizationDenormalizationIso A).inv.app a).left = (kernelDenormFstIso a).inv := by rfl

@[simp]
lemma normalizationDenormalizationIso_inv_app_right (a : Arrow A) :
    ((normalizationDenormalizationIso A).inv.app a).right = 𝟙 a.right := by rfl

/-- Equivalence of categories `Arrow A ≌ InternalReflGraph A` given by `denormalizationFunctor A`
and `normalizationFunctor A`. -/
@[expose]
noncomputable def arrowEquivInternalReflGraph : Arrow A ≌ InternalReflGraph A where
  functor := denormalizationFunctor A
  inverse := normalizationFunctor A
  unitIso := (normalizationDenormalizationIso A).symm
  counitIso := denormalizationNormalizationIso A
  functor_unitIso_comp a := by
    apply InternalReflGraph.hom_ext
    · change biprod.map (𝟙 a.right) (kernelDenormFstIso a).inv ≫
          biprod.desc biprod.inl (kernel.ι ((denormalizationFunctor A).obj a).d) =
        𝟙 (a.right ⊞ a.left)
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_desc, Category.id_comp, Category.comp_id]
      · rw [biprod.inr_map_assoc, biprod.inr_desc, kernelDenormFstIso_inv_comp_ι, Category.comp_id]
    · simp

@[simp]
lemma arrowEquivInternalReflGraph_functor :
    (arrowEquivInternalReflGraph A).functor = denormalizationFunctor A := rfl

@[simp]
lemma arrowEquivInternalReflGraph_inverse :
    (arrowEquivInternalReflGraph A).inverse = normalizationFunctor A := rfl

@[simp]
lemma arrowEquivInternalReflGraph_unitIso :
    (arrowEquivInternalReflGraph A).unitIso = (normalizationDenormalizationIso A).symm := rfl

@[simp]
lemma arrowEquivInternalReflGraph_counitIso :
    (arrowEquivInternalReflGraph A).counitIso = denormalizationNormalizationIso A := rfl

private noncomputable def nullhomotopyIsoOfFunctorIso
    {C : Type*} [Category C] {D : Type*} [Category D]
    {Θ₁ : NullhomotopyStructure C} {Θ₂ : NullhomotopyStructure D}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} {F' G' : C ⥤ D}
    (hF : F.toFunctor = F') (hG : G.toFunctor = G') (e : F' ≅ G')
    (hHom : ∀ ⦃X Y : C⦄ {g : X ⟶ Y} (φ : Θ₁.hom g)
      (ψF : Θ₂.hom (F'.map g)) (ψG : Θ₂.hom (G'.map g)),
      HEq ψF (F.mapNullhomotopy φ) → HEq ψG (G.mapNullhomotopy φ) →
      HEq (Θ₂.whiskerLeft (e.hom.app X) ψG) (Θ₂.whiskerRight ψF (e.hom.app Y))) :
    F ≅ G := by
  subst hF; subst hG
  let α : F ⟶ G :=
    { toNatTrans := e.hom
      naturality_nullhomotopy {X Y g} φ := by
        have h := hHom φ (F.mapNullhomotopy φ) (G.mapNullhomotopy φ) HEq.rfl HEq.rfl
        exact eq_of_heq (h.trans (heq_congr_eq _ _).symm) }
  have : IsIso α.toNatTrans := show IsIso e.hom from inferInstance
  have : IsIso α := NullhomotopyNatTrans.isIso_of_isIso_toNatTrans α
  exact asIso α

private lemma heq_nullhomotopyIsoOfFunctorIso_hom_app
    {C : Type*} [Category C] {D : Type*} [Category D]
    {Θ₁ : NullhomotopyStructure C} {Θ₂ : NullhomotopyStructure D}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} {F' G' : C ⥤ D}
    (hF : F.toFunctor = F') (hG : G.toFunctor = G') (e : F' ≅ G')
    (hHom : ∀ ⦃X Y : C⦄ {g : X ⟶ Y} (φ : Θ₁.hom g)
      (ψF : Θ₂.hom (F'.map g)) (ψG : Θ₂.hom (G'.map g)),
      HEq ψF (F.mapNullhomotopy φ) → HEq ψG (G.mapNullhomotopy φ) →
      HEq (Θ₂.whiskerLeft (e.hom.app X) ψG) (Θ₂.whiskerRight ψF (e.hom.app Y)))
    (X : C) :
    HEq ((nullhomotopyIsoOfFunctorIso hF hG e hHom).hom.toNatTrans.app X) (e.hom.app X) := by
  subst hF; subst hG; exact HEq.rfl

/-- 2-isomorphism in `NullhomotopyCat` lifting `normalizationDenormalizationIso A`:
`(denormalization A).comp (normalization A) ≅ NullhomotopyFunctor.id _`. -/
noncomputable def denormalizationCompNormalizationIso :
    (denormalization A).comp (normalization A) ≅
      NullhomotopyFunctor.id (Arrow.nullhomotopyStructure A) :=
  nullhomotopyIsoOfFunctorIso
    (by rw [NullhomotopyFunctor.comp_toFunctor, denormalization_toFunctor,
      normalization_toFunctor])
    (NullhomotopyFunctor.id_toFunctor _)
    (normalizationDenormalizationIso A)
    (fun {a b sq} φ ψF ψG hψF hψG ↦ by
      have hvalF : ψF.1 =
          kernel.lift ((denormalizationFunctor A).obj b).d (φ.1 ≫ biprod.inr)
            (by change (φ.1 ≫ biprod.inr) ≫ biprod.fst = 0; simp) := by
        have h1 : HEq ψF ((normalization A).mapNullhomotopy
            ((denormalization A).mapNullhomotopy φ)) :=
          hψF.trans (by rw [NullhomotopyFunctor.comp_mapNullhomotopy]; exact HEq.rfl)
        have h2 : HEq ψF.1 ((normalization A).mapNullhomotopy
            ((denormalization A).mapNullhomotopy φ)).1 := by
          cases h1; exact HEq.rfl
        exact eq_of_heq h2
      have hvalG : ψG.1 = φ.1 := by
        have h1 : HEq ψG φ :=
          hψG.trans (by rw [NullhomotopyFunctor.id_mapNullhomotopy]; exact HEq.rfl)
        have h2 : HEq ψG.1 φ.1 := by cases h1; exact HEq.rfl
        exact eq_of_heq h2
      have hcomm : (normalizationDenormalizationIso A).hom.app a ≫ sq =
          ((normalizationFunctor A).map ((denormalizationFunctor A).map sq)) ≫
            (normalizationDenormalizationIso A).hom.app b :=
        ((normalizationDenormalizationIso A).hom.naturality sq).symm
      refine (heq_congr_eq hcomm _).symm.trans ?_
      apply heq_of_eq
      apply Subtype.ext
      rw [Arrow.nullhomotopyStructure_congr_val, Arrow.nullhomotopyStructure_whiskerLeft_val,
        Arrow.nullhomotopyStructure_whiskerRight_val, hvalF, hvalG]
      change 𝟙 a.right ≫ φ.1 =
        kernel.lift ((denormalizationFunctor A).obj b).d (φ.1 ≫ biprod.inr) _ ≫
          (kernel.ι ((denormalizationFunctor A).obj b).d ≫ biprod.snd)
      rw [Category.id_comp, ← Category.assoc, kernel.lift_ι, Category.assoc, biprod.inr_snd,
        Category.comp_id])

lemma heq_denormalizationCompNormalizationIso_hom_app (a : Arrow A) :
    HEq ((denormalizationCompNormalizationIso A).hom.toNatTrans.app a)
      ((normalizationDenormalizationIso A).hom.app a) :=
  heq_nullhomotopyIsoOfFunctorIso_hom_app _ _ _ _ a

/-- 2-isomorphism in `NullhomotopyCat` lifting `denormalizationNormalizationIso A`:
`(normalization A).comp (denormalization A) ≅ NullhomotopyFunctor.id _`. -/
noncomputable def normalizationCompDenormalizationIso :
    (normalization A).comp (denormalization A) ≅
      NullhomotopyFunctor.id (reflGraphNullhomotopyStructure A) :=
  nullhomotopyIsoOfFunctorIso
    (by rw [NullhomotopyFunctor.comp_toFunctor, normalization_toFunctor,
      denormalization_toFunctor])
    (NullhomotopyFunctor.id_toFunctor _)
    (denormalizationNormalizationIso A)
    (fun {G H f} φ ψF ψG hψF hψG ↦ by
      have hvalF : ψF.1 = kernel.lift H.d φ.1 φ.2.1 ≫ biprod.inr := by
        have h1 : HEq ψF ((denormalization A).mapNullhomotopy
            ((normalization A).mapNullhomotopy φ)) :=
          hψF.trans (by rw [NullhomotopyFunctor.comp_mapNullhomotopy]; exact HEq.rfl)
        have h2 : HEq ψF.1 ((denormalization A).mapNullhomotopy
            ((normalization A).mapNullhomotopy φ)).1 := by
          cases h1; exact HEq.rfl
        exact eq_of_heq h2
      have hvalG : ψG.1 = φ.1 := by
        have h1 : HEq ψG φ :=
          hψG.trans (by rw [NullhomotopyFunctor.id_mapNullhomotopy]; exact HEq.rfl)
        have h2 : HEq ψG.1 φ.1 := by cases h1; exact HEq.rfl
        exact eq_of_heq h2
      have hcomm : (denormalizationNormalizationIso A).hom.app G ≫ f =
          ((denormalizationFunctor A).map ((normalizationFunctor A).map f)) ≫
            (denormalizationNormalizationIso A).hom.app H :=
        ((denormalizationNormalizationIso A).hom.naturality f).symm
      refine (heq_congr_eq hcomm _).symm.trans ?_
      apply heq_of_eq
      apply reflGraphNullhomotopy_hom_ext
      rw [reflGraphNullhomotopy_congr_val, reflGraphNullhomotopy_whiskerLeft_val,
        reflGraphNullhomotopy_whiskerRight_val, hvalF, hvalG]
      change 𝟙 G.G₀ ≫ φ.1 =
        (kernel.lift H.d φ.1 φ.2.1 ≫ biprod.inr) ≫ biprod.desc H.e (kernel.ι H.d)
      rw [Category.id_comp, Category.assoc, biprod.inr_desc, kernel.lift_ι])

lemma heq_normalizationCompDenormalizationIso_hom_app (G : InternalReflGraph A) :
    HEq ((normalizationCompDenormalizationIso A).hom.toNatTrans.app G)
      ((denormalizationNormalizationIso A).hom.app G) :=
  heq_nullhomotopyIsoOfFunctorIso_hom_app _ _ _ _ G

end Equivalence

/-! ## Strong `Θ`-cokernel of `Γ'(a)` and strong `Θ`-kernel of `Λ'(a)` -/

section StrongCokernelAndKernel

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A] [HasKernels A]

omit [HasBinaryBiproducts A] in
private lemma reflGraphNullhomotopy_heq_iff {G H : InternalReflGraph A} {f₁ f₂ : G ⟶ H}
    (hf : f₁ = f₂) (φ : (reflGraphNullhomotopyStructure A).hom f₁)
    (ψ : (reflGraphNullhomotopyStructure A).hom f₂) :
    HEq φ ψ ↔ φ.1 = ψ.1 := by
  subst hf
  exact ⟨fun h ↦ congrArg Subtype.val (eq_of_heq h), fun h ↦ heq_of_eq (Subtype.ext h)⟩

omit [HasBinaryBiproducts A] in
private lemma kernel_ι_id_eq_zero (X : A) : kernel.ι (𝟙 X) = 0 := by
  simpa using (kernel.condition (f := 𝟙 X))

omit [HasKernels A] in
/-- The canonical cokernel leg
`(gammaPrimeFunctor A).obj a.right ⟶ (denormalizationFunctor A).obj a` given by
`(biprod.inl, 𝟙 a.right)`. -/
noncomputable def denormCokernelLeg (a : Arrow A) :
    (gammaPrimeFunctor A).obj a.right ⟶ (denormalizationFunctor A).obj a where
  φ₁ := biprod.inl
  φ₀ := 𝟙 a.right
  comm_d := by simp
  comm_c := by simp
  comm_e := by simp

omit [HasKernels A] in
@[simp]
lemma denormCokernelLeg_φ₁ (a : Arrow A) : (denormCokernelLeg a).φ₁ = biprod.inl := by rfl

omit [HasKernels A] in
@[simp]
lemma denormCokernelLeg_φ₀ (a : Arrow A) : (denormCokernelLeg a).φ₀ = 𝟙 a.right := by rfl

/-- The structural nullhomotopy `biprod.inr` on
`(gammaPrimeFunctor A).map a.hom ≫ denormCokernelLeg a`. -/
noncomputable def denormCokernelNullhomotopy (a : Arrow A) :
    (reflGraphNullhomotopyStructure A).hom
      ((gammaPrimeFunctor A).map a.hom ≫ denormCokernelLeg a) :=
  reflGraphNullhomotopyMk biprod.inr
    (by
      change biprod.inr ≫ biprod.fst = 0
      exact biprod.inr_fst)
    (by
      change biprod.inr ≫ biprod.desc (𝟙 a.right) a.hom = a.hom ≫ 𝟙 a.right
      simp)
    (by
      refine Eq.trans ?_ (normalizationFunctor_map_left_comp_ι A _).symm
      have hk0 : kernel.ι ((gammaPrimeFunctor A).obj a.left).d = 0 := kernel_ι_id_eq_zero a.left
      rw [hk0, zero_comp, zero_comp])

@[simp]
lemma denormCokernelNullhomotopy_val (a : Arrow A) :
    (denormCokernelNullhomotopy a).1 = biprod.inr :=
  reflGraphNullhomotopyMk_val _ _ _ _

/-- For every arrow `a : Arrow A`, `(denormalizationFunctor A).obj a` equipped with
`denormCokernelLeg a` and `denormCokernelNullhomotopy a` is a strong `Θ`-homotopy cokernel of
`(gammaPrimeFunctor A).map a.hom` in `(InternalReflGraph A, reflGraphNullhomotopyStructure A)`. -/
theorem denormalization_isStrongHomotopyCokernel_gammaPrime (a : Arrow A) :
    (reflGraphNullhomotopyStructure A).IsStrongHomotopyCokernel
      ((gammaPrimeFunctor A).map a.hom) (denormCokernelLeg a) (denormCokernelNullhomotopy a) := by
  refine ⟨fun {Z} h ψ ↦ ?_, fun {Z} h ψ hcompat ↦ ?_⟩
  · let h₁ : a.right ⟶ Z.G₁ := h.φ₁
    let h₀ : a.right ⟶ Z.G₀ := h.φ₀
    let ψ₁ : a.left ⟶ Z.G₁ := ψ.1
    let h' : (denormalizationFunctor A).obj a ⟶ Z :=
      { φ₁ := biprod.desc h₁ ψ₁
        φ₀ := h₀
        comm_d := by
          change biprod.desc h₁ ψ₁ ≫ Z.d = biprod.fst ≫ h₀
          apply biprod.hom_ext'
          · rw [biprod.inl_desc_assoc, biprod.inl_fst_assoc]
            exact h.comm_d.trans (Category.id_comp h₀)
          · rw [biprod.inr_desc_assoc, biprod.inr_fst_assoc, zero_comp]
            exact ψ.2.1
        comm_c := by
          change biprod.desc h₁ ψ₁ ≫ Z.c = biprod.desc (𝟙 a.right) a.hom ≫ h₀
          apply biprod.hom_ext'
          · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc]
            exact h.comm_c
          · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
            exact ψ.2.2.1
        comm_e := by
          change biprod.inl ≫ biprod.desc h₁ ψ₁ = h₀ ≫ Z.e
          rw [biprod.inl_desc]
          exact (Category.id_comp h₁).symm.trans h.comm_e }
    have hcomp : denormCokernelLeg a ≫ h' = h := by
      apply InternalReflGraph.hom_ext
      · exact biprod.inl_desc h₁ ψ₁
      · exact Category.id_comp h₀
    refine ⟨h', ⟨hcomp, ?_⟩, fun k ⟨hk, hψk⟩ ↦ ?_⟩
    · rw [reflGraphNullhomotopy_heq_iff (by rw [Category.assoc, hcomp])]
      rw [reflGraphNullhomotopy_whiskerRight_val, denormCokernelNullhomotopy_val]
      exact biprod.inr_desc h₁ ψ₁
    · have h0 : k.φ₀ = h₀ :=
        (Category.id_comp k.φ₀).symm.trans (congrArg InternalReflGraph.Hom.φ₀ hk)
      have h1l : biprod.inl ≫ k.φ₁ = h₁ := congrArg InternalReflGraph.Hom.φ₁ hk
      have h1r : biprod.inr ≫ k.φ₁ = ψ₁ := by
        have hv := (reflGraphNullhomotopy_heq_iff (by rw [Category.assoc, hk]) _ _).1 hψk
        simpa [reflGraphNullhomotopy_whiskerRight_val, ψ₁] using hv
      apply InternalReflGraph.hom_ext
      · apply biprod.hom_ext'
        · exact h1l.trans (biprod.inl_desc h₁ ψ₁).symm
        · exact h1r.trans (biprod.inr_desc h₁ ψ₁).symm
      · exact h0
  · let ψ₁ : a.right ⟶ Z.G₁ := ψ.1
    let h₁ : a.right ⊞ a.left ⟶ Z.G₁ := h.φ₁
    have hcompatVal : a.hom ≫ ψ₁ = biprod.inr ≫ h₁ := by
      have hv := (reflGraphNullhomotopy_heq_iff (Category.assoc _ _ _).symm _ _).1 hcompat
      simpa [reflGraphNullhomotopy_whiskerLeft_val, reflGraphNullhomotopy_whiskerRight_val, ψ₁, h₁]
        using hv
    let k : kernel ((denormalizationFunctor A).obj a).d ⟶ a.right ⊞ a.left :=
      kernel.ι ((denormalizationFunctor A).obj a).d
    have hkc : k ≫ biprod.desc (𝟙 a.right) a.hom = (kernelDenormFstIso a).hom ≫ a.hom :=
      kernel_ι_denormalizationFunctor_comp_c a
    have hkinr : (kernelDenormFstIso a).hom ≫ biprod.inr = k :=
      kernelDenormFstIso_hom_comp_inr a
    let ξ : (reflGraphNullhomotopyStructure A).hom h :=
      reflGraphNullhomotopyMk ψ₁
        ψ.2.1
        (ψ.2.2.1.trans (Category.id_comp h.φ₀))
        (by
          refine Eq.trans ?_ (normalizationFunctor_map_left_comp_ι A h).symm
          change k ≫ biprod.desc (𝟙 a.right) a.hom ≫ ψ₁ = k ≫ h₁
          rw [← Category.assoc, hkc, Category.assoc, hcompatVal, ← Category.assoc, hkinr])
    refine ⟨ξ, ?_, fun ξ' hξ' ↦ ?_⟩
    · apply reflGraphNullhomotopy_hom_ext
      let u : a.right ⟶ Z.G₁ := ξ.1
      have hu : u = ψ₁ := reflGraphNullhomotopyMk_val _ _ _ _
      rw [reflGraphNullhomotopy_whiskerLeft_val, denormCokernelLeg_φ₀]
      change 𝟙 a.right ≫ u = ψ₁
      rw [Category.id_comp, hu]
    · apply reflGraphNullhomotopy_hom_ext
      let u' : a.right ⟶ Z.G₁ := ξ'.1
      have hv : 𝟙 a.right ≫ u' = ψ₁ := by
        have h1 := congrArg Subtype.val hξ'
        rw [reflGraphNullhomotopy_whiskerLeft_val, denormCokernelLeg_φ₀] at h1
        exact h1
      rw [Category.id_comp] at hv
      have hu : ξ.1 = ψ₁ := reflGraphNullhomotopyMk_val _ _ _ _
      exact hv.trans hu.symm

omit [HasKernels A] in
/-- The canonical kernel leg
`(denormalizationFunctor A).obj a ⟶ (lambdaPrimeFunctor A).obj a.left` given by
`(biprod.snd, (isZero_zero A).from_ a.right)`. -/
noncomputable def denormKernelLeg [HasZeroObject A] (a : Arrow A) :
    (denormalizationFunctor A).obj a ⟶ (lambdaPrimeFunctor A).obj a.left where
  φ₁ := biprod.snd
  φ₀ := (isZero_zero A).from_ a.right
  comm_d := (isZero_zero A).eq_of_tgt _ _
  comm_c := (isZero_zero A).eq_of_tgt _ _
  comm_e := by
    change biprod.inl ≫ biprod.snd = (isZero_zero A).from_ a.right ≫ (isZero_zero A).to_ a.left
    rw [biprod.inl_snd, (isZero_zero A).eq_of_src ((isZero_zero A).to_ a.left) 0, comp_zero]

omit [HasKernels A] in
@[simp]
lemma denormKernelLeg_φ₁ [HasZeroObject A] (a : Arrow A) :
    (denormKernelLeg a).φ₁ = biprod.snd := by rfl

omit [HasKernels A] in
@[simp]
lemma denormKernelLeg_φ₀ [HasZeroObject A] (a : Arrow A) :
    (denormKernelLeg a).φ₀ = (isZero_zero A).from_ a.right := by rfl

/-- The structural nullhomotopy `𝟙 a.right` on
`denormKernelLeg a ≫ (lambdaPrimeFunctor A).map a.hom`. -/
noncomputable def denormKernelNullhomotopy [HasZeroObject A] (a : Arrow A) :
    (reflGraphNullhomotopyStructure A).hom
      (denormKernelLeg a ≫ (lambdaPrimeFunctor A).map a.hom) :=
  reflGraphNullhomotopyMk (𝟙 a.right)
    ((isZero_zero A).eq_of_tgt _ _)
    ((isZero_zero A).eq_of_tgt _ _)
    (by
      refine Eq.trans ?_ (normalizationFunctor_map_left_comp_ι A _).symm
      let k : kernel ((denormalizationFunctor A).obj a).d ⟶ a.right ⊞ a.left :=
        kernel.ι ((denormalizationFunctor A).obj a).d
      have hkc : k ≫ biprod.desc (𝟙 a.right) a.hom = (kernelDenormFstIso a).hom ≫ a.hom :=
        kernel_ι_denormalizationFunctor_comp_c a
      have hksnd : (kernelDenormFstIso a).hom = k ≫ biprod.snd := kernelDenormFstIso_hom a
      change k ≫ biprod.desc (𝟙 a.right) a.hom ≫ 𝟙 a.right = k ≫ biprod.snd ≫ a.hom
      rw [Category.comp_id, hkc, hksnd, Category.assoc])

@[simp]
lemma denormKernelNullhomotopy_val [HasZeroObject A] (a : Arrow A) :
    (denormKernelNullhomotopy a).1 = 𝟙 a.right :=
  reflGraphNullhomotopyMk_val _ _ _ _

/-- For every arrow `a : Arrow A`, `(denormalizationFunctor A).obj a` equipped with
`denormKernelLeg a` and `denormKernelNullhomotopy a` is a strong `Θ`-homotopy kernel of
`(lambdaPrimeFunctor A).map a.hom` in `(InternalReflGraph A, reflGraphNullhomotopyStructure A)`. -/
theorem denormalization_isStrongHomotopyKernel_lambdaPrime [HasZeroObject A] (a : Arrow A) :
    (reflGraphNullhomotopyStructure A).IsStrongHomotopyKernel
      (denormKernelLeg a) ((lambdaPrimeFunctor A).map a.hom) (denormKernelNullhomotopy a) := by
  refine ⟨fun {W} f φ ↦ ?_, fun {W} f φ hcompat ↦ ?_⟩
  · let φ₁ : W.G₀ ⟶ a.right := φ.1
    let f₁ : W.G₁ ⟶ a.left := f.φ₁
    have hef : W.e ≫ f₁ = 0 := by
      have hzero : f.φ₀ ≫ ((lambdaPrimeFunctor A).obj a.left).e = 0 := by
        rw [lambdaPrimeFunctor_obj_e_eq_zero, comp_zero]
      exact f.comm_e.trans hzero
    have hkφ : kernel.ι W.d ≫ W.c ≫ φ₁ = kernel.ι W.d ≫ f₁ ≫ a.hom :=
      φ.2.2.2.trans (normalizationFunctor_map_left_comp_ι A (f ≫ (lambdaPrimeFunctor A).map a.hom))
    let f' : W ⟶ (denormalizationFunctor A).obj a :=
      { φ₁ := biprod.lift (W.d ≫ φ₁) f₁
        φ₀ := φ₁
        comm_d := by
          change biprod.lift (W.d ≫ φ₁) f₁ ≫ biprod.fst = W.d ≫ φ₁
          exact biprod.lift_fst _ _
        comm_c := by
          change biprod.lift (W.d ≫ φ₁) f₁ ≫ biprod.desc (𝟙 a.right) a.hom = W.c ≫ φ₁
          rw [biprod.lift_desc, Category.comp_id]
          calc
            W.d ≫ φ₁ + f₁ ≫ a.hom
              = W.d ≫ (W.e ≫ W.c) ≫ φ₁ + (𝟙 W.G₁ - W.d ≫ W.e) ≫ f₁ ≫ a.hom := by
                  rw [W.ec, Category.id_comp, Preadditive.sub_comp, Category.id_comp,
                    Category.assoc, ← Category.assoc W.e f₁ a.hom, hef, zero_comp, comp_zero,
                    sub_zero]
            _ = (W.d ≫ W.e) ≫ W.c ≫ φ₁ +
                  reflGraphKernelDelta W ≫ kernel.ι W.d ≫ f₁ ≫ a.hom := by
                  rw [← reflGraphKernelDelta_comp_ι_assoc, Category.assoc, Category.assoc]
            _ = (W.d ≫ W.e + reflGraphKernelDelta W ≫ kernel.ι W.d) ≫ W.c ≫ φ₁ := by
                  rw [← hkφ, Preadditive.add_comp, Category.assoc, Category.assoc]
            _ = W.c ≫ φ₁ := by
                  rw [d_comp_e_add_reflGraphKernelDelta_comp_ι, Category.id_comp]
        comm_e := by
          change W.e ≫ biprod.lift (W.d ≫ φ₁) f₁ = φ₁ ≫ biprod.inl
          apply biprod.hom_ext
          · simp
          · simp [hef] }
    have hcomp : f' ≫ denormKernelLeg a = f := by
      apply InternalReflGraph.hom_ext
      · exact biprod.lift_snd (W.d ≫ φ₁) f₁
      · exact (isZero_zero A).eq_of_tgt _ _
    refine ⟨f', ⟨hcomp, ?_⟩, fun k ⟨hk, hφk⟩ ↦ ?_⟩
    · rw [reflGraphNullhomotopy_heq_iff (by rw [← Category.assoc, hcomp])]
      rw [reflGraphNullhomotopy_whiskerLeft_val, denormKernelNullhomotopy_val]
      exact Category.comp_id φ₁
    · have h0 : k.φ₀ = φ₁ := by
        have hv := (reflGraphNullhomotopy_heq_iff (by rw [← Category.assoc, hk]) _ _).1 hφk
        rw [reflGraphNullhomotopy_whiskerLeft_val, denormKernelNullhomotopy_val] at hv
        exact (Category.comp_id k.φ₀).symm.trans hv
      have h1r : k.φ₁ ≫ biprod.snd = f₁ := congrArg InternalReflGraph.Hom.φ₁ hk
      apply InternalReflGraph.hom_ext
      · apply biprod.hom_ext
        · exact (k.comm_d.trans (congrArg (W.d ≫ ·) h0)).trans
            (biprod.lift_fst (W.d ≫ φ₁) f₁).symm
        · exact h1r.trans (biprod.lift_snd (W.d ≫ φ₁) f₁).symm
      · exact h0
  · let φ₁ : W.G₀ ⟶ a.left := φ.1
    let f₀ : W.G₀ ⟶ a.right := f.φ₀
    let f₁ : W.G₁ ⟶ a.right ⊞ a.left := f.φ₁
    have hcompatVal : φ₁ ≫ a.hom = f₀ := by
      have hv := (reflGraphNullhomotopy_heq_iff (Category.assoc _ _ _) _ _).1 hcompat
      rw [reflGraphNullhomotopy_whiskerRight_val, reflGraphNullhomotopy_whiskerLeft_val,
        lambdaPrimeFunctor_map_φ₁, denormKernelNullhomotopy_val] at hv
      change φ₁ ≫ a.hom = f₀ ≫ 𝟙 a.right at hv
      exact hv.trans (Category.comp_id f₀)
    have hkφ : kernel.ι W.d ≫ W.c ≫ φ₁ = kernel.ι W.d ≫ f₁ ≫ biprod.snd :=
      φ.2.2.2.trans (normalizationFunctor_map_left_comp_ι A (f ≫ denormKernelLeg a))
    let ξ : (reflGraphNullhomotopyStructure A).hom f :=
      reflGraphNullhomotopyMk (φ₁ ≫ biprod.inr)
        (by
          change (φ₁ ≫ biprod.inr) ≫ biprod.fst = 0
          rw [Category.assoc, biprod.inr_fst, comp_zero])
        (by
          change (φ₁ ≫ biprod.inr) ≫ biprod.desc (𝟙 a.right) a.hom = f₀
          rw [Category.assoc, biprod.inr_desc, hcompatVal])
        (by
          refine Eq.trans ?_ (normalizationFunctor_map_left_comp_ι A f).symm
          change kernel.ι W.d ≫ W.c ≫ φ₁ ≫ biprod.inr = kernel.ι W.d ≫ f₁
          apply biprod.hom_ext
          · have hfd : kernel.ι W.d ≫ f₁ ≫ biprod.fst = 0 := by
              have hcomm : f₁ ≫ biprod.fst = W.d ≫ f₀ := f.comm_d
              rw [hcomm, kernel.condition_assoc, zero_comp]
            rw [Category.assoc, Category.assoc, Category.assoc, biprod.inr_fst, comp_zero,
              comp_zero, comp_zero, Category.assoc, hfd]
          · rw [Category.assoc, Category.assoc, Category.assoc, biprod.inr_snd, Category.comp_id,
              Category.assoc]
            exact hkφ)
    refine ⟨ξ, ?_, fun ξ' hξ' ↦ ?_⟩
    · apply reflGraphNullhomotopy_hom_ext
      rw [reflGraphNullhomotopy_whiskerRight_val, denormKernelLeg_φ₁, reflGraphNullhomotopyMk_val]
      change (φ₁ ≫ biprod.inr) ≫ biprod.snd = φ₁
      rw [Category.assoc, biprod.inr_snd, Category.comp_id]
    · apply reflGraphNullhomotopy_hom_ext
      let u' : W.G₀ ⟶ a.right ⊞ a.left := ξ'.1
      have hv : u' ≫ biprod.snd = φ₁ := by
        have h1 := congrArg Subtype.val hξ'
        rw [reflGraphNullhomotopy_whiskerRight_val, denormKernelLeg_φ₁] at h1
        exact h1
      have hd : u' ≫ biprod.fst = 0 := ξ'.2.1
      rw [reflGraphNullhomotopyMk_val]
      change u' = φ₁ ≫ biprod.inr
      apply biprod.hom_ext
      · rw [hd, Category.assoc, biprod.inr_fst, comp_zero]
      · rw [hv, Category.assoc, biprod.inr_snd, Category.comp_id]

/-- In an additive category with kernels and a zero object, the strong `Θ`-homotopy cokernel of
`Γ'(a)` and the strong `Θ`-homotopy kernel of `Λ'(a)` coincide on `(denormalizationFunctor A).obj a`
for every arrow `a : Arrow A`. -/
theorem denormalization_isStrongHomotopyCokernel_and_kernel [HasZeroObject A] (a : Arrow A) :
    (reflGraphNullhomotopyStructure A).IsStrongHomotopyCokernel
        ((gammaPrimeFunctor A).map a.hom) (denormCokernelLeg a) (denormCokernelNullhomotopy a) ∧
      (reflGraphNullhomotopyStructure A).IsStrongHomotopyKernel
        (denormKernelLeg a) ((lambdaPrimeFunctor A).map a.hom) (denormKernelNullhomotopy a) :=
  ⟨denormalization_isStrongHomotopyCokernel_gammaPrime a,
    denormalization_isStrongHomotopyKernel_lambdaPrime a⟩

end StrongCokernelAndKernel

end Papers.arxiv_2310_00279

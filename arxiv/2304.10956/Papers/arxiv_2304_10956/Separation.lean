module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Order.Category.BoolAlg
public import Papers.arxiv_2304_10956.Duality
public import Papers.arxiv_2304_10956.ZeroDimensional

/-! # Separation Properties, Algebraic Adjunction, Priestley/Stone Dualities, and Master Diagram
Sections 7–8 (`\label{sec:sep}`, lines 870–998) of Lingyuan Ye
(`arXiv:2304.10956v1`), proved under standard Lean axioms:
- `\label{lem:evultra}`, `\label{thm:uldladj}`: `evalModOmegaUltrafunctor`, `omegaUltModUnit`,
  `omegaUltModCounitIso`, `omegaUltModAdjunction`, `omegaUltHomOrderIsoMod`,
  `instReflectiveModFunctor`.
- `\label{lem:zeroinclcul}`, `\label{thm:culdl}`:
  `isZeroDimUltraposet_mod`, `CUltPos.isZeroDimUltraposet`,
  `IsZeroDimUltraposet.evalModOmegaUltraposetIso`, `inEssImageMod_iff_isZeroDimUltraposet`,
  `cUltPosEquivZeroDimUltPos`, `cUltLPosEquivZeroDimUltLPos`, `bddDistLatOpEquivPriestleyCat`,
  `coherentLocaleEquivZeroDimUltLPos`.
- `\label{rem:zerobool}` & Stone duality (980–987): `isUltraset_mod_iff_isCompl`,
  `boolModToZeroDimUltSet`, `boolModToProfinite`, `boolAlgOpEquivZeroDimUltSet`,
  `profiniteEquivBoolAlgOp`.
- `\label{sec:concfuture}` (991–998): `profiniteToUltSet`, `profiniteToCUltPos`,
  `masterTopLeftIso`, `masterTopRightIso`, `masterBotLeftIso`, `masterBotRightIso`,
  `masterOuterIso`. Errata: None. -/

public section
open CategoryTheory Opposite
namespace Papers.arxiv_2304_10956
universe u

/-! ### 1. Evaluation Ultrafunctor and Algebraic Adjunction $\Omega_u \dashv \mathrm{Mod}$ -/
/-- Evaluation strict ultrafunctor $\eta_P : P \to \mathrm{Mod}(\Omega_u(P))$, $p \mapsto (· p)$. -/
noncomputable def evalModOmegaUltrafunctor (P : Type u) [PartialOrder P] [Ultraposet P] :
    Ultrafunctor P (BoundedLatticeHom (Ultrafunctor P TwoPoset.{u}) TwoPoset.{u}) where
  toFun p := { toFun := fun φ ↦ φ p, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl,
               map_top' := rfl, map_bot' := rfl }
  monotone' _ _ hpq := boundedLatticeHom_le_def.mpr fun φ ↦ φ.monotone hpq
  map_ultraprod' f μ := BoundedLatticeHom.ext fun φ ↦ φ.map_ultraprod f μ
theorem evalModOmegaUltrafunctor_coe (P : Type u) [PartialOrder P] [Ultraposet P] (p : P) :
    (evalModOmegaUltrafunctor P p : Ultrafunctor P TwoPoset.{u} → TwoPoset.{u}) =
      fun φ ↦ φ p := by rfl
@[simp, grind =] theorem evalModOmegaUltrafunctor_apply {P : Type u} [PartialOrder P]
    [Ultraposet P] (p : P) (φ : Ultrafunctor P TwoPoset.{u}) :
    evalModOmegaUltrafunctor P p φ = φ p := by rfl
theorem modMap_omegaUltMap_comp_evalModOmegaUltrafunctor {P Q : Type u} [PartialOrder P]
    [Ultraposet P] [PartialOrder Q] [Ultraposet Q] (f : Ultrafunctor P Q) :
    (modMap (omegaUltMap f)).comp (evalModOmegaUltrafunctor P) =
      (evalModOmegaUltrafunctor Q).comp f :=
  Ultrafunctor.ext fun _ ↦ BoundedLatticeHom.ext fun _ ↦ by simp [omegaUltMap_apply]

/-- Unit natural transformation `𝟭 UltPos ⟶ omegaUltFunctor ⋙ modFunctor`. -/
@[expose] noncomputable def omegaUltModUnit :
    𝟭 UltPos.{u} ⟶ omegaUltFunctor.{u} ⋙ modFunctor.{u} where
  app P := ⟨evalModOmegaUltrafunctor P⟩
  naturality _ _ f := UltPos.Hom.ext (modMap_omegaUltMap_comp_evalModOmegaUltrafunctor f.hom).symm
@[simp, grind =] theorem omegaUltModUnit_app_hom (P : UltPos.{u}) :
    (omegaUltModUnit.app P).hom = evalModOmegaUltrafunctor P := by rfl
@[grind =] theorem omegaUltModUnit_app_apply (P : UltPos.{u}) (p : P) :
    (omegaUltModUnit.app P p : BoundedLatticeHom (Ultrafunctor P TwoPoset.{u}) TwoPoset.{u}) =
      evalModOmegaUltrafunctor P p := by rfl

private lemma counit_naturality_aux {C D : Type u} [DistribLattice C] [BoundedOrder C]
    [DistribLattice D] [BoundedOrder D] (σ : BoundedLatticeHom D C) :
    (omegaUltMap (modMap σ)).comp ((modUltrafunctorTwoOrderIso D).symm : BoundedLatticeHom D _) =
      ((modUltrafunctorTwoOrderIso C).symm : BoundedLatticeHom C _).comp σ :=
  BoundedLatticeHom.ext fun _ ↦ Ultrafunctor.ext fun _ ↦ by simp [omegaUltMap_apply]
private lemma left_triangle_aux (P : Type u) [PartialOrder P] [Ultraposet P] :
    (omegaUltMap (evalModOmegaUltrafunctor P)).comp
        ((modUltrafunctorTwoOrderIso (Ultrafunctor P TwoPoset.{u})).symm :
          BoundedLatticeHom _ _) = BoundedLatticeHom.id (Ultrafunctor P TwoPoset.{u}) :=
  BoundedLatticeHom.ext fun _ ↦ Ultrafunctor.ext fun _ ↦ by simp [omegaUltMap_apply]
private lemma right_triangle_aux (D : Type u) [DistribLattice D] [BoundedOrder D] :
    (modMap ((modUltrafunctorTwoOrderIso D).symm : BoundedLatticeHom D _)).comp
        (evalModOmegaUltrafunctor (BoundedLatticeHom D TwoPoset.{u})) =
      Ultrafunctor.id (BoundedLatticeHom D TwoPoset.{u}) :=
  Ultrafunctor.ext fun x ↦ BoundedLatticeHom.ext fun d ↦
    modUltrafunctorTwoOrderIso_symm_apply_apply D d x

/-- Counit natural isomorphism `modFunctor ⋙ omegaUltFunctor ≅ 𝟭 BddDistLatᵒᵖ`. -/
noncomputable def omegaUltModCounitIso :
    modFunctor.{u} ⋙ omegaUltFunctor.{u} ≅ 𝟭 BddDistLat.{u}ᵒᵖ :=
  NatIso.ofComponents
    (fun D ↦ (BddDistLat.Iso.mk (α := D.unop)
      (β := BddDistLat.of (Ultrafunctor (BoundedLatticeHom D.unop TwoPoset.{u}) TwoPoset.{u}))
      (modUltrafunctorTwoOrderIso D.unop).symm).op)
    (fun f ↦ Quiver.Hom.unop_inj (BddDistLat.hom_ext (counit_naturality_aux f.unop.hom)))
@[grind =] theorem omegaUltModCounitIso_hom_app_unop_apply (D : BddDistLat.{u}ᵒᵖ)
    (d : D.unop) : ((omegaUltModCounitIso.hom.app D).unop d :
        Ultrafunctor (BoundedLatticeHom D.unop TwoPoset.{u}) TwoPoset.{u}) =
      (modUltrafunctorTwoOrderIso D.unop).symm d := by dsimp [omegaUltModCounitIso]; rfl
@[grind =] theorem omegaUltModCounitIso_inv_app_unop_apply (D : BddDistLat.{u}ᵒᵖ)
    (φ : Ultrafunctor (BoundedLatticeHom D.unop TwoPoset.{u}) TwoPoset.{u}) :
    (omegaUltModCounitIso.inv.app D).unop φ = modUltrafunctorTwoOrderIso D.unop φ := by
  dsimp [omegaUltModCounitIso]; rfl

/-- Algebraic adjunction `omegaUltFunctor ⊣ modFunctor` between `UltPos` and `BddDistLatᵒᵖ`. -/
noncomputable def omegaUltModAdjunction : omegaUltFunctor.{u} ⊣ modFunctor.{u} :=
  Adjunction.mkOfUnitCounit
    { unit := omegaUltModUnit, counit := omegaUltModCounitIso.hom
      left_triangle := NatTrans.ext <| funext fun P ↦ by
        dsimp only [omegaUltModCounitIso, NatIso.ofComponents_hom_app]
        exact Quiver.Hom.unop_inj (BddDistLat.hom_ext (left_triangle_aux P))
      right_triangle := NatTrans.ext <| funext fun D ↦ by
        dsimp only [omegaUltModCounitIso, NatIso.ofComponents_hom_app]
        exact UltPos.Hom.ext (right_triangle_aux D.unop) }
@[simp, grind =] theorem omegaUltModAdjunction_unit :
    omegaUltModAdjunction.{u}.unit = omegaUltModUnit := by rfl
@[simp, grind =] theorem omegaUltModAdjunction_counit :
    omegaUltModAdjunction.{u}.counit = omegaUltModCounitIso.hom := by rfl
/-- The counit of `omegaUltModAdjunction` is a natural isomorphism. -/
noncomputable instance instIsIsoOmegaUltModAdjunctionCounit :
    IsIso omegaUltModAdjunction.{u}.counit := by
  rw [omegaUltModAdjunction_counit]; infer_instance
/-- `modFunctor : BddDistLatᵒᵖ ⥤ UltPos` exhibits `BddDistLatᵒᵖ` as reflective in `UltPos`. -/
noncomputable instance instReflectiveModFunctor : Reflective modFunctor.{u} where
  L := omegaUltFunctor; adj := omegaUltModAdjunction
/-- Pointwise partial order on morphisms `C ⟶ D` in `BddDistLat.{u}ᵒᵖ`. -/
scoped instance instPartialOrderBddDistLatOpHom (C D : BddDistLat.{u}ᵒᵖ) :
    PartialOrder (C ⟶ D) :=
  PartialOrder.lift (fun f : C ⟶ D ↦ (f.unop : D.unop → C.unop))
    fun _ _ h ↦ Quiver.Hom.unop_inj (BddDistLat.ext (congrFun h))

/-- Carrier-level hom-poset order isomorphism `DL(D, Ω_u(P)) ≃o UltPos(P, Mod(D))`. -/
noncomputable def boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod (P : Type u) [PartialOrder P]
    [Ultraposet P] (D : Type u) [DistribLattice D] [BoundedOrder D] :
    BoundedLatticeHom D (Ultrafunctor P TwoPoset.{u}) ≃o
      Ultrafunctor P (BoundedLatticeHom D TwoPoset.{u}) where
  toFun g := (modMap g).comp (evalModOmegaUltrafunctor P)
  invFun f := (omegaUltMap f).comp ((modUltrafunctorTwoOrderIso D).symm : BoundedLatticeHom D _)
  left_inv g := BoundedLatticeHom.ext fun _ ↦ Ultrafunctor.ext fun _ ↦ by simp [omegaUltMap_apply]
  right_inv f :=
    Ultrafunctor.ext fun _ ↦ BoundedLatticeHom.ext fun _ ↦ by simp [omegaUltMap_apply]
  map_rel_iff' {g₁ g₂} := by
    change (∀ p : P, (modMap g₁ (evalModOmegaUltrafunctor P p) :
        BoundedLatticeHom D TwoPoset.{u}) ≤ modMap g₂ (evalModOmegaUltrafunctor P p)) ↔
        ∀ d : D, g₁ d ≤ g₂ d
    simp only [boundedLatticeHom_le_def, Ultrafunctor.le_def, modMap_apply,
      evalModOmegaUltrafunctor_apply]
    exact forall_comm
@[simp, grind =] theorem boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod_apply
    {P : Type u} [PartialOrder P] [Ultraposet P] {D : Type u} [DistribLattice D] [BoundedOrder D]
    (g : BoundedLatticeHom D (Ultrafunctor P TwoPoset.{u})) (p : P) (d : D) :
    boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D g p d = g d p := by rfl
@[simp, grind =] theorem boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod_symm_apply
    {P : Type u} [PartialOrder P] [Ultraposet P] {D : Type u} [DistribLattice D] [BoundedOrder D]
    (f : Ultrafunctor P (BoundedLatticeHom D TwoPoset.{u})) (d : D) (p : P) :
    (boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D).symm f d p = f p d := by
  simp [boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod, omegaUltMap_apply]

/-- Hom-poset order isomorphism `(omegaUltFunctor.obj P ⟶ D) ≃o (P ⟶ modFunctor.obj D)`. -/
noncomputable def omegaUltHomOrderIsoMod (P : UltPos.{u}) (D : BddDistLat.{u}ᵒᵖ) :
    (omegaUltFunctor.obj P ⟶ D) ≃o (P ⟶ modFunctor.obj D) where
  toFun α := ⟨boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D.unop α.unop.hom⟩
  invFun f :=
    (BddDistLat.ofHom ((boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D.unop).symm f.hom)).op
  left_inv α := Quiver.Hom.unop_inj <| BddDistLat.hom_ext <|
    (boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D.unop).left_inv α.unop.hom
  right_inv f := UltPos.Hom.ext <|
    (boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D.unop).right_inv f.hom
  map_rel_iff' := (boundedLatticeHomOmegaUltOrderIsoUltrafunctorMod P D.unop).map_rel_iff
@[simp, grind =] theorem omegaUltHomOrderIsoMod_toEquiv (P : UltPos.{u}) (D : BddDistLat.{u}ᵒᵖ) :
    (omegaUltHomOrderIsoMod P D).toEquiv = omegaUltModAdjunction.homEquiv P D :=
  Equiv.ext fun α ↦ by rw [Adjunction.homEquiv_unit]; exact UltPos.Hom.ext rfl

/-! ### 2. Zero-Dimensionality of `Mod(D)`, `CUltPos`, and `CUltLPos` -/
theorem coe_modClosedIdeal_kerTwoIdeal {D : Type u} [DistribLattice D] [BoundedOrder D]
    (y : BoundedLatticeHom D TwoPoset.{u}) :
    (modClosedIdeal (kerTwoIdeal y) : Set (BoundedLatticeHom D TwoPoset.{u})) = Set.Iic y := by
  ext x; simp only [SetLike.mem_coe, mem_modClosedIdeal_iff_forall_eq_bot, mem_kerTwoIdeal_iff,
    Set.mem_Iic, boundedLatticeHom_le_def, TwoPoset.le_iff_eq_bot_imp]
theorem isZeroDimUltraposet_mod (D : Type u) [DistribLattice D] [BoundedOrder D] :
    IsZeroDimUltraposet (BoundedLatticeHom D TwoPoset.{u}) := by
  rw [isZeroDimUltraposet_iff]; intro x y hxy
  have hx : x ∉ modClosedIdeal (kerTwoIdeal y) := by
    rwa [← SetLike.mem_coe, coe_modClosedIdeal_kerTwoIdeal, Set.mem_Iic]
  obtain ⟨p, hyp, hxp⟩ := exists_modPrim_sep_of_notMem (modClosedIdeal (kerTwoIdeal y)) hx
  exact ⟨modPrimClopenPair p, (upSet_modPrimClopenPair p).symm ▸ hxp,
    (downSet_modPrimClopenPair p).symm ▸ hyp (mem_modClosedIdeal_iff.mpr le_rfl)⟩
theorem isZeroDimUltraposet_of_inEssImageMod {P : Type u} [PartialOrder P] [Ultraposet P]
    (hP : InEssImageMod P) : IsZeroDimUltraposet P := by
  obtain ⟨D, ⟨i⟩⟩ := inEssImageMod_iff.mp hP
  exact (UltLPos.ultraposetIsoOfIso (ultPosToUltLPos.mapIso i)).isZeroDimUltraposet_iff.mp
    (isZeroDimUltraposet_mod D)
theorem isZeroDimUltraposet_of_inEssImagePt {P : Type u} [PartialOrder P] [Ultraposet P]
    (hP : InEssImagePt P) : IsZeroDimUltraposet P :=
  isZeroDimUltraposet_of_inEssImageMod (inEssImageMod_iff_inEssImagePt.mpr hP)
theorem CUltPos.isZeroDimUltraposet (X : CUltPos.{u}) : IsZeroDimUltraposet X :=
  isZeroDimUltraposet_of_inEssImageMod X.inEssImageMod
theorem CUltLPos.isZeroDimUltraposet (X : CUltLPos.{u}) : IsZeroDimUltraposet X :=
  isZeroDimUltraposet_of_inEssImagePt X.inEssImagePt
theorem isZeroDimUltraposet_pt (L : Type u) [Order.Frame L] [Order.IsCoherentFrame L] :
    IsZeroDimUltraposet (FrameHom L TwoPoset.{u}) :=
  isZeroDimUltraposet_of_inEssImagePt (inEssImagePt_pt (CoherentLocale.of L))

/-! ### 3. Unit Isomorphism on Zero-Dimensional Ultraposets -/
namespace IsZeroDimUltraposet
section EvalUnitIso
variable {P : Type u} [PartialOrder P] [Ultraposet P] (hP : IsZeroDimUltraposet P)
include hP
theorem evalModOmegaUltrafunctor_le_iff {p q : P} :
    evalModOmegaUltrafunctor P p ≤ evalModOmegaUltrafunctor P q ↔ p ≤ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ (evalModOmegaUltrafunctor P).monotone h⟩
  by_contra hpq
  obtain ⟨φ, hφp, hφq⟩ := isZeroDimUltraposet_iff_exists_ultrafunctor_two.mp hP hpq
  exact top_ne_bot (TwoPoset.le_bot_iff.mp (hφp ▸ hφq ▸ boundedLatticeHom_le_def.mp h φ))
theorem evalModOmegaUltrafunctor_injective : Function.Injective (evalModOmegaUltrafunctor P) :=
  fun _ _ h ↦ le_antisymm (hP.evalModOmegaUltrafunctor_le_iff.mp h.le)
    (hP.evalModOmegaUltrafunctor_le_iff.mp h.ge)
end EvalUnitIso

private lemma map_finset_sup_twoPoset {D : Type u} [DistribLattice D] [BoundedOrder D] {ι : Type*}
    (x : BoundedLatticeHom D TwoPoset.{u}) (t : Finset ι) (g : ι → D) :
    x (t.sup g) = t.sup (fun i ↦ x (g i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [map_bot] | insert _ _ _ ih => simp [map_sup, ih]
private lemma map_finset_inf_twoPoset {D : Type u} [DistribLattice D] [BoundedOrder D] {ι : Type*}
    (x : BoundedLatticeHom D TwoPoset.{u}) (t : Finset ι) (g : ι → D) :
    x (t.inf g) = t.inf (fun i ↦ x (g i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [map_top] | insert _ _ _ ih => simp [map_inf, ih]

theorem evalModOmegaUltrafunctor_surjective {P : Type u} [PartialOrder P] [Ultraposet P] :
    Function.Surjective (evalModOmegaUltrafunctor P) := by
  intro x; classical
  have hFIP : ∀ t : Finset (Ultrafunctor P TwoPoset.{u}),
      (⋂ φ ∈ t, {q : P | φ q = x φ}).Nonempty := fun t ↦ by
    let φ₀ : Ultrafunctor P TwoPoset.{u} := t.sup fun φ ↦ if x φ = ⊥ then φ else ⊥
    let ψ₀ : Ultrafunctor P TwoPoset.{u} := t.inf fun φ ↦ if x φ = ⊤ then φ else ⊤
    have hxφ₀ : x φ₀ = ⊥ := by
      rw [map_finset_sup_twoPoset]
      exact TwoPoset.le_bot_iff.mp (Finset.sup_le fun φ _ ↦ by split_ifs with h <;> simp [h])
    have hxψ₀ : x ψ₀ = ⊤ := by
      rw [map_finset_inf_twoPoset]
      exact top_le_iff.mp (Finset.le_inf fun φ _ ↦ by split_ifs with h <;> simp [h])
    have hnotle : ¬ ψ₀ ≤ φ₀ := fun hle ↦
      top_ne_bot (TwoPoset.le_bot_iff.mp (hxψ₀ ▸ hxφ₀ ▸ OrderHomClass.mono x hle))
    have ⟨q, hq⟩ : ∃ q : P, ¬ ψ₀ q ≤ φ₀ q := by by_contra! hall; exact hnotle hall
    have hψq : ψ₀ q = ⊤ := TwoPoset.ne_bot_iff.mp fun hb ↦ hq (hb ▸ bot_le)
    have hφq : φ₀ q = ⊥ := TwoPoset.ne_top_iff.mp fun ht ↦ hq (ht ▸ le_top)
    refine ⟨q, Set.mem_iInter₂.mpr fun φ hφt ↦ ?_⟩
    rcases TwoPoset.eq_bot_or_eq_top (x φ) with hx | hx
    · exact (TwoPoset.le_bot_iff.mp
        (((Finset.le_sup_of_le hφt (by simp [hx]) : φ ≤ φ₀) q).trans_eq hφq)).trans hx.symm
    · exact (top_le_iff.mp
        (hψq ▸ (Finset.inf_le_of_le hφt (by simp [hx]) : ψ₀ ≤ φ) q)).trans hx.symm
  obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_finite_iInter_nonempty hFIP
  refine ⟨Ultraposet.ultraprod id μ, BoundedLatticeHom.ext fun φ ↦ ?_⟩
  rw [evalModOmegaUltrafunctor_apply, φ.map_ultraprod id μ]
  rcases TwoPoset.eq_bot_or_eq_top (x φ) with hx | hx
  · rw [hx]; exact (TwoPoset.ultraprod_eq_bot_iff φ μ).mpr
      (Filter.mem_of_superset (hμ φ) fun _ hq ↦ hq.trans hx)
  · rw [hx]; exact (TwoPoset.ultraprod_eq_top_iff φ μ).mpr
      (Filter.mem_of_superset (hμ φ) fun _ hq ↦ hq.trans hx)
theorem evalModOmegaUltrafunctor_bijective {P : Type u} [PartialOrder P] [Ultraposet P]
    (hP : IsZeroDimUltraposet P) : Function.Bijective (evalModOmegaUltrafunctor P) :=
  ⟨hP.evalModOmegaUltrafunctor_injective, evalModOmegaUltrafunctor_surjective⟩

/-- On a zero-dimensional ultraposet `P`, `evalModOmegaUltrafunctor P` is an `UltraposetIso`. -/
noncomputable def evalModOmegaUltraposetIso {P : Type u} [PartialOrder P] [Ultraposet P]
    (hP : IsZeroDimUltraposet P) :
    UltraposetIso P (BoundedLatticeHom (Ultrafunctor P TwoPoset.{u}) TwoPoset.{u}) :=
  UltraposetIso.ofBijectiveOrderEmbedding (evalModOmegaUltrafunctor P)
    hP.evalModOmegaUltrafunctor_bijective fun _ _ ↦ hP.evalModOmegaUltrafunctor_le_iff
@[simp, grind =] theorem evalModOmegaUltraposetIso_apply {P : Type u} [PartialOrder P]
    [Ultraposet P] (hP : IsZeroDimUltraposet P) (p : P) :
    hP.evalModOmegaUltraposetIso p = evalModOmegaUltrafunctor P p := by rfl
theorem isIso_omegaUltModUnit_app {P : UltPos.{u}} (hP : IsZeroDimUltraposet P) :
    IsIso (omegaUltModUnit.app P) :=
  ⟨⟨⟨hP.evalModOmegaUltraposetIso.symm.toUltrafunctor⟩,
    UltPos.Hom.ext (Ultrafunctor.ext hP.evalModOmegaUltraposetIso.symm_apply_apply),
    UltPos.Hom.ext (Ultrafunctor.ext hP.evalModOmegaUltraposetIso.apply_symm_apply)⟩⟩
theorem isIso_omegaUltModAdjunction_unit_app {P : UltPos.{u}} (hP : IsZeroDimUltraposet P) :
    IsIso (omegaUltModAdjunction.unit.app P) := hP.isIso_omegaUltModUnit_app
end IsZeroDimUltraposet

/-! ### 4. Intrinsic Characterizations of `CUltPos`/`CUltLPos` and Priestley Duality -/
theorem inEssImageMod_iff_isZeroDimUltraposet {P : Type u} [PartialOrder P] [Ultraposet P] :
    InEssImageMod P ↔ IsZeroDimUltraposet P :=
  ⟨isZeroDimUltraposet_of_inEssImageMod, fun hP ↦ inEssImageMod_iff.mpr
    ⟨BddDistLat.of (Ultrafunctor P TwoPoset.{u}),
      ⟨(UltPos.isoOfUltraposetIso hP.evalModOmegaUltraposetIso).symm⟩⟩⟩
theorem inEssImagePt_iff_isZeroDimUltraposet {P : Type u} [PartialOrder P] [Ultraposet P] :
    InEssImagePt P ↔ IsZeroDimUltraposet P :=
  inEssImageMod_iff_inEssImagePt.symm.trans inEssImageMod_iff_isZeroDimUltraposet
theorem isIso_omegaUltModUnit_iff_isZeroDimUltraposet (P : UltPos.{u}) :
    IsIso (omegaUltModUnit.app P) ↔ IsZeroDimUltraposet P :=
  ⟨fun _ ↦ isZeroDimUltraposet_of_inEssImageMod <| inEssImageMod_iff.mpr
    ⟨BddDistLat.of (Ultrafunctor P TwoPoset.{u}), ⟨(asIso (omegaUltModUnit.app P)).symm⟩⟩,
    IsZeroDimUltraposet.isIso_omegaUltModUnit_app⟩

/-- Functor identifying `CUltPos.{u}` with `ZeroDimUltPos.{u}`. -/
@[expose] def cUltPosToZeroDimUltPos : CUltPos.{u} ⥤ ZeroDimUltPos.{u} where
  obj X := ZeroDimUltPos.of X X.isZeroDimUltraposet; map f := ⟨f.hom⟩
@[simp, grind =] theorem cUltPosToZeroDimUltPos_obj (X : CUltPos.{u}) :
    cUltPosToZeroDimUltPos.obj X = ZeroDimUltPos.of X X.isZeroDimUltraposet := by rfl
@[grind =] theorem cUltPosToZeroDimUltPos_map_apply {X Y : CUltPos.{u}} (f : X ⟶ Y) (x : X) :
    cUltPosToZeroDimUltPos.map f x = f x := by rfl
/-- Inverse functor identifying `ZeroDimUltPos.{u}` with `CUltPos.{u}`. -/
@[expose] def zeroDimUltPosToCUltPos : ZeroDimUltPos.{u} ⥤ CUltPos.{u} where
  obj P := CUltPos.of P (inEssImageMod_iff_isZeroDimUltraposet.mpr P.isZeroDimUltraposet)
  map f := ⟨f.hom⟩
@[simp, grind =] theorem zeroDimUltPosToCUltPos_obj (P : ZeroDimUltPos.{u}) :
    zeroDimUltPosToCUltPos.obj P =
      CUltPos.of P (inEssImageMod_iff_isZeroDimUltraposet.mpr P.isZeroDimUltraposet) := by rfl
@[grind =] theorem zeroDimUltPosToCUltPos_map_apply {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q)
    (x : P) : zeroDimUltPosToCUltPos.map f x = f x := by rfl
/-- Equivalence of categories `CUltPos.{u} ≌ ZeroDimUltPos.{u}`. -/
@[expose] def cUltPosEquivZeroDimUltPos : CUltPos.{u} ≌ ZeroDimUltPos.{u} :=
  CategoryTheory.Equivalence.mk cUltPosToZeroDimUltPos zeroDimUltPosToCUltPos
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)
@[simp, grind =] theorem cUltPosEquivZeroDimUltPos_functor :
    cUltPosEquivZeroDimUltPos.{u}.functor = cUltPosToZeroDimUltPos := by rfl
@[simp, grind =] theorem cUltPosEquivZeroDimUltPos_inverse :
    cUltPosEquivZeroDimUltPos.{u}.inverse = zeroDimUltPosToCUltPos := by rfl

/-- Functor identifying `CUltLPos.{u}` with `ZeroDimUltLPos.{u}`. -/
@[expose] def cUltLPosToZeroDimUltLPos : CUltLPos.{u} ⥤ ZeroDimUltLPos.{u} where
  obj X := ZeroDimUltLPos.of X X.isZeroDimUltraposet; map f := ⟨f.hom⟩
@[simp, grind =] theorem cUltLPosToZeroDimUltLPos_obj (X : CUltLPos.{u}) :
    cUltLPosToZeroDimUltLPos.obj X = ZeroDimUltLPos.of X X.isZeroDimUltraposet := by rfl
@[grind =] theorem cUltLPosToZeroDimUltLPos_map_apply {X Y : CUltLPos.{u}} (f : X ⟶ Y) (x : X) :
    cUltLPosToZeroDimUltLPos.map f x = f x := by rfl
/-- Inverse functor identifying `ZeroDimUltLPos.{u}` with `CUltLPos.{u}`. -/
@[expose] def zeroDimUltLPosToCUltLPos : ZeroDimUltLPos.{u} ⥤ CUltLPos.{u} where
  obj P := CUltLPos.of P (inEssImagePt_iff_isZeroDimUltraposet.mpr P.isZeroDimUltraposet)
  map f := ⟨f.hom⟩
@[simp, grind =] theorem zeroDimUltLPosToCUltLPos_obj (P : ZeroDimUltLPos.{u}) :
    zeroDimUltLPosToCUltLPos.obj P =
      CUltLPos.of P (inEssImagePt_iff_isZeroDimUltraposet.mpr P.isZeroDimUltraposet) := by rfl
@[grind =] theorem zeroDimUltLPosToCUltLPos_map_apply {P Q : ZeroDimUltLPos.{u}} (f : P ⟶ Q)
    (x : P) : zeroDimUltLPosToCUltLPos.map f x = f x := by rfl
/-- Equivalence of categories `CUltLPos.{u} ≌ ZeroDimUltLPos.{u}`. -/
@[expose] def cUltLPosEquivZeroDimUltLPos : CUltLPos.{u} ≌ ZeroDimUltLPos.{u} :=
  CategoryTheory.Equivalence.mk cUltLPosToZeroDimUltLPos zeroDimUltLPosToCUltLPos
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)
@[simp, grind =] theorem cUltLPosEquivZeroDimUltLPos_functor :
    cUltLPosEquivZeroDimUltLPos.{u}.functor = cUltLPosToZeroDimUltLPos := by rfl
@[simp, grind =] theorem cUltLPosEquivZeroDimUltLPos_inverse :
    cUltLPosEquivZeroDimUltLPos.{u}.inverse = zeroDimUltLPosToCUltLPos := by rfl

/-- Categorical duality `BddDistLat.{u}ᵒᵖ ≌ ZeroDimUltPos.{u}`. -/
noncomputable def bddDistLatOpEquivZeroDimUltPos : BddDistLat.{u}ᵒᵖ ≌ ZeroDimUltPos.{u} :=
  bddDistLatOpEquivCUltPos.trans cUltPosEquivZeroDimUltPos
theorem bddDistLatOpEquivZeroDimUltPos_def :
    bddDistLatOpEquivZeroDimUltPos.{u} =
      bddDistLatOpEquivCUltPos.trans cUltPosEquivZeroDimUltPos := by rfl
/-- Classical Priestley duality `BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` via `ZeroDimUltPos`. -/
noncomputable def bddDistLatOpEquivPriestleyCat : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u} :=
  bddDistLatOpEquivZeroDimUltPos.trans priestleyCatEquivZeroDimUltPos.symm
theorem bddDistLatOpEquivPriestleyCat_def :
    bddDistLatOpEquivPriestleyCat.{u} =
      bddDistLatOpEquivZeroDimUltPos.trans priestleyCatEquivZeroDimUltPos.symm := by rfl
/-- Categorical equivalence `CoherentLocale.{u} ≌ ZeroDimUltLPos.{u}`. -/
noncomputable def coherentLocaleEquivZeroDimUltLPos : CoherentLocale.{u} ≌ ZeroDimUltLPos.{u} :=
  coherentLocaleEquivCUltLPos.trans cUltLPosEquivZeroDimUltLPos
theorem coherentLocaleEquivZeroDimUltLPos_def :
    coherentLocaleEquivZeroDimUltLPos.{u} =
      coherentLocaleEquivCUltLPos.trans cUltLPosEquivZeroDimUltLPos := by rfl

/-! ### 5. Boolean Algebras, Discrete Model Ultrasets, and Stone Duality -/
theorem isUltraset_mod_iff_isCompl {D : Type u} [DistribLattice D] [BoundedOrder D] :
    IsUltraset (BoundedLatticeHom D TwoPoset.{u}) ↔ ∀ p : D, ∃ q : D, IsCompl p q := by
  refine ⟨fun hU p ↦ ?_, fun hCompl x y hxy ↦ BoundedLatticeHom.ext fun p ↦ ?_⟩
  · let K : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u}) :=
      ⟨modPrimO p, isUltraClosed_modPrimO p, fun _ _ hxy hx ↦ hU hxy ▸ hx,
        (modPrimB_eq_compl p).symm ▸ isUltraClosed_modPrimB p⟩
    obtain ⟨q, hq⟩ := exists_modPrimClopenPair_eq K
    have hBq : modPrimB q = modPrimO p :=
      (downSet_modPrimClopenPair q).symm.trans (congrArg UltraClopenPair.downSet hq)
    refine ⟨q, isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
    · apply modPrimClopenPair_injective; apply UltraClopenPair.ext
      rw [downSet_modPrimClopenPair, downSet_modPrimClopenPair, modPrimB_inf, hBq,
        modPrimO_eq_compl, Set.union_compl_self, modPrimB_bot]
    · apply modPrimClopenPair_injective; apply UltraClopenPair.ext
      rw [downSet_modPrimClopenPair, downSet_modPrimClopenPair, modPrimB_sup, hBq,
        modPrimO_eq_compl, Set.inter_compl_self, modPrimB_top]
  · rcases TwoPoset.eq_bot_or_eq_top (x p) with hxp | hxp
    · obtain ⟨q, hpq⟩ := hCompl p
      have hxq : x q = ⊤ := by
        have htop : x (p ⊔ q) = ⊤ := by rw [hpq.sup_eq_top, map_top]
        rwa [map_sup, hxp, bot_sup_eq] at htop
      have hyq : y q = ⊤ := top_le_iff.mp (hxq ▸ boundedLatticeHom_le_def.mp hxy q)
      have hbot : y (p ⊓ q) = ⊥ := by rw [hpq.inf_eq_bot, map_bot]
      rw [map_inf, hyq, inf_top_eq] at hbot; exact hxp.trans hbot.symm
    · exact hxp.trans (top_le_iff.mp (hxp ▸ boundedLatticeHom_le_def.mp hxy p)).symm
theorem isUltraset_mod_of_booleanAlgebra (B : Type u) [BooleanAlgebra B] :
    IsUltraset (BoundedLatticeHom B TwoPoset.{u}) :=
  isUltraset_mod_iff_isCompl.mpr fun p ↦ ⟨pᶜ, isCompl_compl⟩

@[instance_reducible]
private noncomputable def booleanAlgebraOfForallIsCompl (D : Type u) [instDL : DistribLattice D]
    [instBO : BoundedOrder D] (h : ∀ p : D, ∃ q : D, IsCompl p q) : BooleanAlgebra D :=
  { instDL, instBO with
    compl := fun p ↦ (h p).choose, sdiff := fun p q ↦ p ⊓ (h q).choose,
    himp := fun p q ↦ q ⊔ (h p).choose,
    inf_compl_le_bot := fun p ↦ (h p).choose_spec.inf_eq_bot.le,
    top_le_sup_compl := fun p ↦ (h p).choose_spec.sup_eq_top.ge,
    sdiff_eq := fun _ _ ↦ rfl, himp_eq := fun _ _ ↦ rfl }
theorem mem_essImage_forget₂_boolAlg_iff_isUltraset_mod (D : BddDistLat.{u}) :
    (forget₂ BoolAlg.{u} BddDistLat.{u}).essImage D ↔
      IsUltraset (BoundedLatticeHom D TwoPoset.{u}) := by
  refine ⟨fun ⟨B, ⟨i⟩⟩ x y hxy ↦ ?_, fun hU ↦ ?_⟩
  · let e : UltPos.of (BoundedLatticeHom D TwoPoset.{u}) ≅
        UltPos.of (BoundedLatticeHom B TwoPoset.{u}) := modFunctor.mapIso i.op
    have heq : e.hom x = e.hom y :=
      isUltraset_mod_of_booleanAlgebra B (OrderHomClass.mono e.hom hxy)
    have hx := congrArg (fun k : modFunctor.obj (op D) ⟶ modFunctor.obj (op D) ↦ k x) e.hom_inv_id
    have hy := congrArg (fun k : modFunctor.obj (op D) ⟶ modFunctor.obj (op D) ↦ k y) e.hom_inv_id
    exact hx.symm.trans ((congrArg e.inv heq).trans hy)
  · let _ : BooleanAlgebra D := booleanAlgebraOfForallIsCompl D (isUltraset_mod_iff_isCompl.mp hU)
    exact ⟨BoolAlg.of D, ⟨BddDistLat.Iso.mk { toEquiv := Equiv.refl D, map_rel_iff' := Iff.rfl }⟩⟩

/-- Bundled full-faithfulness witness for `forget₂ BoolAlg BddDistLat`. -/
def fullyFaithfulForget₂BoolAlgBddDistLat :
    (forget₂ BoolAlg.{u} BddDistLat.{u}).FullyFaithful where preimage f := BoolAlg.ofHom f.hom

/-- Contravariant model functor `BoolAlg.{u}ᵒᵖ ⥤ ZeroDimUltSet.{u}`. -/
@[expose] noncomputable def boolModToZeroDimUltSet : BoolAlg.{u}ᵒᵖ ⥤ ZeroDimUltSet.{u} where
  obj B := ZeroDimUltSet.of (BoundedLatticeHom B.unop TwoPoset.{u})
    (isUltraset_mod_of_booleanAlgebra B.unop) (isZeroDimUltraposet_mod B.unop)
  map f := ⟨modMap f.unop.hom⟩
@[simp, grind =] theorem boolModToZeroDimUltSet_obj (B : BoolAlg.{u}ᵒᵖ) :
    boolModToZeroDimUltSet.obj B = ZeroDimUltSet.of (BoundedLatticeHom B.unop TwoPoset.{u})
      (isUltraset_mod_of_booleanAlgebra B.unop) (isZeroDimUltraposet_mod B.unop) := by rfl
@[grind =] theorem boolModToZeroDimUltSet_map_apply {A B : BoolAlg.{u}ᵒᵖ} (f : A ⟶ B)
    (x : BoundedLatticeHom A.unop TwoPoset.{u}) :
    boolModToZeroDimUltSet.map f x = x.comp f.unop.hom := by rfl
private noncomputable def ffBoolModToZeroDimUltSet : boolModToZeroDimUltSet.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (F := boolModToZeroDimUltSet.{u})
    (G := ZeroDimUltSet.toUltSet.{u} ⋙ UltSet.toUltPos.{u})
    (fullyFaithfulForget₂BoolAlgBddDistLat.{u}.op.comp fullyFaithfulModFunctor.{u})
private noncomputable instance : boolModToZeroDimUltSet.{u}.Full := ffBoolModToZeroDimUltSet.full
private noncomputable instance : boolModToZeroDimUltSet.{u}.Faithful :=
  ffBoolModToZeroDimUltSet.faithful
private noncomputable instance : boolModToZeroDimUltSet.{u}.EssSurj where
  mem_essImage X := by
    let e := X.isZeroDimUltraposet.evalModOmegaUltraposetIso
    have hU : IsUltraset (BoundedLatticeHom (Ultrafunctor X TwoPoset.{u}) TwoPoset.{u}) :=
      fun _ _ hxy ↦ e.symm.toOrderIso.injective (X.isUltraset (e.symm.toOrderIso.monotone hxy))
    obtain ⟨B, ⟨i⟩⟩ := (mem_essImage_forget₂_boolAlg_iff_isUltraset_mod
      (BddDistLat.of (Ultrafunctor X TwoPoset.{u}))).mpr hU
    let j : UltPos.of (BoundedLatticeHom B TwoPoset.{u}) ≅
        UltPos.of (BoundedLatticeHom (Ultrafunctor X TwoPoset.{u}) TwoPoset.{u}) :=
      modFunctor.mapIso i.symm.op
    let eB : UltraposetIso (BoundedLatticeHom B TwoPoset.{u}) X :=
      (UltLPos.ultraposetIsoOfIso (ultPosToUltLPos.mapIso j)).trans e.symm
    exact ⟨op B, ⟨ZeroDimUltSet.isoOfUltraposetIso eB⟩⟩
/-- `boolModToZeroDimUltSet` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceBoolModToZeroDimUltSet :
    boolModToZeroDimUltSet.{u}.IsEquivalence where
/-- Categorical equivalence `BoolAlg.{u}ᵒᵖ ≌ ZeroDimUltSet.{u}`. -/
@[expose] noncomputable def boolAlgOpEquivZeroDimUltSet : BoolAlg.{u}ᵒᵖ ≌ ZeroDimUltSet.{u} :=
  boolModToZeroDimUltSet.{u}.asEquivalence
@[simp, grind =] theorem boolAlgOpEquivZeroDimUltSet_functor :
    boolAlgOpEquivZeroDimUltSet.{u}.functor = boolModToZeroDimUltSet := by rfl
/-- Contravariant Stone-space functor `BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u}`. -/
@[expose] noncomputable def boolModToProfinite : BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u} :=
  boolModToZeroDimUltSet.{u} ⋙ zeroDimUltSetToProfinite.{u}
@[simp, grind =] theorem boolModToProfinite_obj (B : BoolAlg.{u}ᵒᵖ) :
    boolModToProfinite.obj B = Profinite.of (UltraClTop (boolModToZeroDimUltSet.obj B)) := by rfl
@[grind =] theorem boolModToProfinite_map_apply {A B : BoolAlg.{u}ᵒᵖ} (f : A ⟶ B)
    (x : UltraClTop (boolModToZeroDimUltSet.obj A)) :
    boolModToProfinite.map f x = UltraClTop.ofVal (x.val.comp f.unop.hom) := by rfl
/-- Categorical equivalence `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`. -/
@[expose] noncomputable def boolAlgOpEquivProfinite : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u} :=
  boolAlgOpEquivZeroDimUltSet.trans profiniteEquivZeroDimUltSet.symm
@[simp, grind =] theorem boolAlgOpEquivProfinite_functor :
    boolAlgOpEquivProfinite.{u}.functor = boolModToProfinite := by
  change boolAlgOpEquivZeroDimUltSet.functor ⋙ profiniteEquivZeroDimUltSet.inverse = _
  rw [boolAlgOpEquivZeroDimUltSet_functor, profiniteEquivZeroDimUltSet_inverse]; rfl
/-- Classical Stone duality `Profinite.{u} ≌ BoolAlg.{u}ᵒᵖ`. -/
@[expose] noncomputable def profiniteEquivBoolAlgOp : Profinite.{u} ≌ BoolAlg.{u}ᵒᵖ :=
  boolAlgOpEquivProfinite.symm
@[simp, grind =] theorem profiniteEquivBoolAlgOp_inverse :
    profiniteEquivBoolAlgOp.{u}.inverse = boolModToProfinite := boolAlgOpEquivProfinite_functor

/-! ### 6. Master $3 \times 3$ Commuting Diagram -/
/-- Full-and-faithful embedding `Profinite.{u} ⥤ UltSet.{u}` via `CompactHausUltra`. -/
@[expose] noncomputable def profiniteToUltSet : Profinite.{u} ⥤ UltSet.{u} :=
  profiniteToZeroDimUltSet.{u} ⋙ ZeroDimUltSet.toUltSet.{u}
@[simp, grind =] theorem profiniteToUltSet_obj (Y : Profinite.{u}) :
    profiniteToUltSet.obj Y = UltSet.of (CompactHausUltra Y) CompactHausUltra.isUltraset := by rfl
@[grind =] theorem profiniteToUltSet_map_apply {X Y : Profinite.{u}} (g : X ⟶ Y)
    (x : CompactHausUltra X) : profiniteToUltSet.map g x = CompactHausUltra.ofVal (g x.val) := by
  rfl
theorem profiniteToUltSet_eq_compHaus :
    profiniteToUltSet.{u} = profiniteToCompHaus.{u} ⋙ compHausToUltSet.{u} := by rfl
/-- Bundled full-faithfulness witness for `profiniteToUltSet`. -/
noncomputable def fullyFaithfulProfiniteToUltSet : profiniteToUltSet.{u}.FullyFaithful := by
  change (profiniteToZeroDimUltSet.{u} ⋙ ZeroDimUltSet.toUltSet.{u}).FullyFaithful
  rw [← profiniteEquivZeroDimUltSet_functor]
  exact profiniteEquivZeroDimUltSet.fullyFaithfulFunctor.comp ZeroDimUltSet.fullyFaithfulToUltSet
noncomputable instance instFullProfiniteToUltSet : profiniteToUltSet.{u}.Full :=
  fullyFaithfulProfiniteToUltSet.full
noncomputable instance instFaithfulProfiniteToUltSet : profiniteToUltSet.{u}.Faithful :=
  fullyFaithfulProfiniteToUltSet.faithful
/-- Full-and-faithful vertical embedding `Profinite.{u} ⥤ CUltPos.{u}`. -/
@[expose] noncomputable def profiniteToCUltPos : Profinite.{u} ⥤ CUltPos.{u} :=
  profiniteToZeroDimUltSet.{u} ⋙ ZeroDimUltSet.toZeroDimUltPos.{u} ⋙ zeroDimUltPosToCUltPos.{u}
@[simp, grind =] theorem profiniteToCUltPos_obj (Y : Profinite.{u}) :
    profiniteToCUltPos.obj Y = CUltPos.of (CompactHausUltra Y)
      (inEssImageMod_iff_isZeroDimUltraposet.mpr CompactHausUltra.isZeroDimUltraposet) := by rfl
@[grind =] theorem profiniteToCUltPos_map_apply {X Y : Profinite.{u}} (g : X ⟶ Y)
    (x : CompactHausUltra X) : profiniteToCUltPos.map g x = CompactHausUltra.ofVal (g x.val) := by
  rfl
/-- Bundled full-faithfulness witness for `profiniteToCUltPos`. -/
noncomputable def fullyFaithfulProfiniteToCUltPos : profiniteToCUltPos.{u}.FullyFaithful := by
  change (profiniteToZeroDimUltSet.{u} ⋙
    ZeroDimUltSet.toZeroDimUltPos.{u} ⋙ zeroDimUltPosToCUltPos.{u}).FullyFaithful
  rw [← profiniteEquivZeroDimUltSet_functor, ← cUltPosEquivZeroDimUltPos_inverse]
  exact profiniteEquivZeroDimUltSet.fullyFaithfulFunctor.comp
    (ZeroDimUltSet.fullyFaithfulToZeroDimUltPos.comp
      cUltPosEquivZeroDimUltPos.fullyFaithfulInverse)
noncomputable instance instFullProfiniteToCUltPos : profiniteToCUltPos.{u}.Full :=
  fullyFaithfulProfiniteToCUltPos.full
noncomputable instance instFaithfulProfiniteToCUltPos : profiniteToCUltPos.{u}.Faithful :=
  fullyFaithfulProfiniteToCUltPos.faithful
private noncomputable def zeroDimUltSetCounitIso :
    zeroDimUltSetToProfinite.{u} ⋙ profiniteToZeroDimUltSet.{u} ≅ 𝟭 ZeroDimUltSet.{u} := by
  rw [← profiniteEquivZeroDimUltSet_inverse, ← profiniteEquivZeroDimUltSet_functor]
  exact profiniteEquivZeroDimUltSet.counitIso
/-- Top-left square `boolModToProfinite ⋙ profiniteToCUltPos ≅ forget₂.op ⋙ modToCUltPos`. -/
noncomputable def masterTopLeftIso :
    boolModToProfinite.{u} ⋙ profiniteToCUltPos.{u} ≅
      (forget₂ BoolAlg.{u} BddDistLat.{u}).op ⋙ modToCUltPos.{u} :=
  Functor.associator boolModToZeroDimUltSet zeroDimUltSetToProfinite profiniteToCUltPos ≪≫
    Functor.isoWhiskerLeft boolModToZeroDimUltSet
      ((Functor.associator zeroDimUltSetToProfinite profiniteToZeroDimUltSet
          (ZeroDimUltSet.toZeroDimUltPos ⋙ zeroDimUltPosToCUltPos)).symm ≪≫
        Functor.isoWhiskerRight zeroDimUltSetCounitIso
          (ZeroDimUltSet.toZeroDimUltPos ⋙ zeroDimUltPosToCUltPos) ≪≫
        Functor.leftUnitor (ZeroDimUltSet.toZeroDimUltPos ⋙ zeroDimUltPosToCUltPos))
/-- Top-right square `profiniteToUltSet ⋙ toUltPos ≅ profiniteToCUltPos ⋙ toUltPos`. -/
noncomputable def masterTopRightIso :
    profiniteToUltSet.{u} ⋙ UltSet.toUltPos.{u} ≅
      profiniteToCUltPos.{u} ⋙ CUltPos.toUltPos.{u} := Iso.refl _
/-- Bottom-left square `modToCUltPos ⋙ cUltPosToCUltLPos ≅ idlFunctor ⋙ ptToCUltLPos`. -/
noncomputable def masterBotLeftIso :
    modToCUltPos.{u} ⋙ cUltPosToCUltLPos.{u} ≅ idlFunctor.{u} ⋙ ptToCUltLPos.{u} :=
  NatIso.ofComponents
    (fun D ↦
      { hom := ⟨(ptIdealUltraposetIso D.unop).symm.toUltrafunctor.toLeftUltrafunctor⟩
        inv := ⟨(ptIdealUltraposetIso D.unop).toUltrafunctor.toLeftUltrafunctor⟩
        hom_inv_id := CUltLPos.ext (ptIdealUltraposetIso D.unop).apply_symm_apply
        inv_hom_id := CUltLPos.ext (ptIdealUltraposetIso D.unop).symm_apply_apply })
    (fun {C D} f ↦ CUltLPos.ext fun m ↦
      congrArg (fun k : (modFunctor ⋙ ultPosToUltLPos).obj C ⟶
          (idlFunctor ⋙ ptFunctor).obj D ↦ k m) (idlFunctorPtIsoMod.inv.naturality f))
@[simp, grind =] theorem masterBotLeftIso_whiskerRight_toUltLPos :
    Functor.isoWhiskerRight masterBotLeftIso.{u} CUltLPos.toUltLPos.{u} =
      idlFunctorPtIsoMod.{u}.symm :=
  Iso.ext <| NatTrans.ext <| funext fun D ↦ UltLPos.ext fun m ↦ by
    dsimp [masterBotLeftIso]; exact (idlFunctorPtIsoMod_inv_app_apply D m).symm
/-- Bottom-right square `CUltPos.toUltPos ⋙ ultPosToUltLPos ≅ cUltPosToCUltLPos ⋙ toUltLPos`. -/
def masterBotRightIso :
    CUltPos.toUltPos.{u} ⋙ ultPosToUltLPos.{u} ≅
      cUltPosToCUltLPos.{u} ⋙ CUltLPos.toUltLPos.{u} := Iso.refl _
/-- Composite outer natural isomorphism of the master $3 \times 3$ diagram. -/
noncomputable def masterOuterIso :
    (boolModToProfinite.{u} ⋙ profiniteToUltSet.{u}) ⋙
        (UltSet.toUltPos.{u} ⋙ ultPosToUltLPos.{u}) ≅
      ((forget₂ BoolAlg.{u} BddDistLat.{u}).op ⋙ idlFunctor.{u}) ⋙
        (ptToCUltLPos.{u} ⋙ CUltLPos.toUltLPos.{u}) :=
  Functor.isoWhiskerLeft boolModToProfinite
      (Functor.isoWhiskerRight masterTopRightIso ultPosToUltLPos ≪≫
        Functor.associator profiniteToCUltPos CUltPos.toUltPos ultPosToUltLPos ≪≫
        Functor.isoWhiskerLeft profiniteToCUltPos masterBotRightIso) ≪≫
    (Functor.associator boolModToProfinite profiniteToCUltPos
      (cUltPosToCUltLPos ⋙ CUltLPos.toUltLPos)).symm ≪≫
    Functor.isoWhiskerRight masterTopLeftIso (cUltPosToCUltLPos ⋙ CUltLPos.toUltLPos) ≪≫
    Functor.associator (forget₂ BoolAlg BddDistLat).op
      (modToCUltPos ⋙ cUltPosToCUltLPos) CUltLPos.toUltLPos ≪≫
    Functor.isoWhiskerLeft (forget₂ BoolAlg BddDistLat).op
      (Functor.isoWhiskerRight masterBotLeftIso CUltLPos.toUltLPos)

/-! ### 7. Joint Non-Vacuity Verification on Genuine Non-Degenerate Objects -/
theorem separation_nonvacuity_witness :
    let D₃ := Ultrafunctor TwoPoset.{u} TwoPoset.{u}
    Nontrivial TwoPoset.{u} ∧ IsZeroDimUltraposet TwoPoset.{u} ∧ ¬ IsUltraset TwoPoset.{u} ∧
    IsIso (omegaUltModUnit.app (UltPos.of TwoPoset.{u})) ∧ InEssImageMod TwoPoset.{u} ∧
    InEssImagePt (FrameHom (Order.Ideal D₃) TwoPoset.{u}) ∧
    IsZeroDimUltraposet (FrameHom (Order.Ideal D₃) TwoPoset.{u}) ∧
    IsUltraset (BoundedLatticeHom TwoPoset.{u} TwoPoset.{u}) ∧
    ¬ (∀ φ : D₃, ∃ ψ : D₃, IsCompl φ ψ) ∧ ¬ IsUltraset (BoundedLatticeHom D₃ TwoPoset.{u}) := by
  have hNotBool :
      ¬ (∀ φ : Ultrafunctor TwoPoset.{u} TwoPoset.{u}, ∃ ψ, IsCompl φ ψ) := fun hCompl ↦ by
    obtain ⟨ψ, hψ⟩ := hCompl (Ultrafunctor.id TwoPoset.{u})
    have hψtop : ψ ⊤ = ⊥ := by
      have hinf := congrArg (fun χ : Ultrafunctor TwoPoset.{u} TwoPoset.{u} ↦ χ ⊤) hψ.inf_eq_bot
      rwa [Ultrafunctor.twoPoset_inf_apply, Ultrafunctor.id_apply, top_inf_eq,
        Ultrafunctor.twoPoset_bot_apply] at hinf
    have hψbot : ψ ⊥ = ⊥ := TwoPoset.le_bot_iff.mp ((ψ.monotone bot_le).trans_eq hψtop)
    have hsup := congrArg (fun χ : Ultrafunctor TwoPoset.{u} TwoPoset.{u} ↦ χ ⊥) hψ.sup_eq_top
    rw [Ultrafunctor.twoPoset_sup_apply, Ultrafunctor.id_apply, hψbot, bot_sup_eq,
      Ultrafunctor.twoPoset_top_apply] at hsup
    exact bot_ne_top hsup
  exact ⟨inferInstance, TwoPoset.isZeroDimUltraposet,
    fun hU ↦ bot_ne_top (hU (bot_le : (⊥ : TwoPoset.{u}) ≤ ⊤)),
    TwoPoset.isZeroDimUltraposet.isIso_omegaUltModUnit_app,
    inEssImageMod_iff_isZeroDimUltraposet.mpr TwoPoset.isZeroDimUltraposet,
    inEssImagePt_pt (CoherentLocale.of (Order.Ideal (Ultrafunctor TwoPoset.{u} TwoPoset.{u}))),
    isZeroDimUltraposet_pt (Order.Ideal (Ultrafunctor TwoPoset.{u} TwoPoset.{u})),
    isUltraset_mod_of_booleanAlgebra TwoPoset.{u}, hNotBool,
    mt isUltraset_mod_iff_isCompl.mp hNotBool⟩

end Papers.arxiv_2304_10956

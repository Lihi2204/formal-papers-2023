module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2305_11303.BasicProperties
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Subcategory of a Localization Not Realizable as a Dilatation

Formalizes Section 5.0.5, Fact `\ref{contrexemplecat}` (`L943-972`), of Arnaud Mayeux's
"Dilatations of categories" (`arXiv:2305.11303v2`), working under standard Lean axioms.

## Main declarations

* `gammaParallel`, `isSubcatD`, `SubcatD`, `toSubcatD`, `subcatDInclusion`,
  `toSubcatD_comp_subcatDInclusion`: `Γ = {right}` on `WalkingParallelPair` and subcategory `𝒟`.
* `parallelToInt`, `parallelToIntLift`, `subcatDHomZeroOneEquivFin3`, `finite_subcatD_hom`,
  `natCard_subcatD_hom_zero_one`: integer weight functor separating the three morphisms in `𝒟`.
* `HasInfiniteParallelCenter`, `infinite_hom_zero_one_of_case1`, `full_theta_of_not_case1`,
  `faithful_theta_parallel`, `homZeroOneEquivFin2_of_not_case1`, `not_nonempty_equiv_subcatD`,
  `fact_contrexemplecat`: two-case dichotomy and non-realizability of `𝒟` as a dilatation.
-/

public section

universe w

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Localization CategoryTheory.Localization.Construction

/-- The morphism collection `Γ = {right}` in `WalkingParallelPair`. -/
inductive gammaParallel : MorphismProperty WalkingParallelPair
  | right : gammaParallel WalkingParallelPairHom.right

/-- Morphism property on `gammaParallel.Localization` defining `𝒟`: identities on `zero`/`one`,
`{right, left, left ≫ right⁻¹ ≫ left}` on `zero ⟶ one`, and empty on `one ⟶ zero`. -/
inductive isSubcatD : MorphismProperty gammaParallel.Localization
  | id (X : WalkingParallelPair) : isSubcatD (𝟙 (gammaParallel.Q.obj X))
  | right : isSubcatD (gammaParallel.Q.map WalkingParallelPairHom.right)
  | left : isSubcatD (gammaParallel.Q.map WalkingParallelPairHom.left)
  | left_inv_left :
      isSubcatD (gammaParallel.Q.map WalkingParallelPairHom.left ≫
        wInv WalkingParallelPairHom.right gammaParallel.right ≫
        gammaParallel.Q.map WalkingParallelPairHom.left)

instance instIsMultiplicativeIsSubcatD : isSubcatD.IsMultiplicative where
  id_mem A := by rcases A with ⟨⟨X⟩⟩; exact isSubcatD.id X
  comp_mem _ _ hf hg := by
    cases hf with
    | id _ => simpa only [Category.id_comp] using hg
    | right => cases hg with | id _ => simpa only [Category.comp_id] using isSubcatD.right
    | left => cases hg with | id _ => simpa only [Category.comp_id] using isSubcatD.left
    | left_inv_left =>
      cases hg with | id _ => simpa only [Category.comp_id] using isSubcatD.left_inv_left

@[simp] theorem isSubcatD_diag_iff (X : WalkingParallelPair)
    (f : gammaParallel.Q.obj X ⟶ gammaParallel.Q.obj X) :
    isSubcatD f ↔ f = 𝟙 (gammaParallel.Q.obj X) :=
  ⟨fun hf ↦ by cases hf; rfl, fun hf ↦ hf ▸ isSubcatD.id X⟩

@[simp] theorem isSubcatD_one_zero_iff
    (f : gammaParallel.Q.obj .one ⟶ gammaParallel.Q.obj .zero) : isSubcatD f ↔ False :=
  ⟨(fun hf ↦ by cases hf), False.elim⟩

@[simp] theorem isSubcatD_zero_one_iff
    (f : gammaParallel.Q.obj .zero ⟶ gammaParallel.Q.obj .one) :
    isSubcatD f ↔
      f = gammaParallel.Q.map WalkingParallelPairHom.right ∨
      f = gammaParallel.Q.map WalkingParallelPairHom.left ∨
      f = gammaParallel.Q.map WalkingParallelPairHom.left ≫
        wInv WalkingParallelPairHom.right gammaParallel.right ≫
        gammaParallel.Q.map WalkingParallelPairHom.left :=
  ⟨fun hf ↦ by cases hf; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)],
   by rintro (rfl | rfl | rfl); exacts [isSubcatD.right, isSubcatD.left, isSubcatD.left_inv_left]⟩

/-- The intermediate wide subcategory `𝒟` of `gammaParallel.Localization`. -/
abbrev SubcatD : Type := WideSubcategory isSubcatD

/-- The canonical functor `WalkingParallelPair ⥤ SubcatD` which is the identity on objects. -/
@[expose] noncomputable def toSubcatD : WalkingParallelPair ⥤ SubcatD where
  obj X := ⟨gammaParallel.Q.obj X⟩
  map {X _} f :=
    ⟨gammaParallel.Q.map f, by
      cases f with
      | id => change isSubcatD (gammaParallel.Q.map (𝟙 X)); rw [gammaParallel.Q.map_id]; exact .id X
      | left => exact isSubcatD.left
      | right => exact isSubcatD.right⟩
  map_id X := by apply WideSubcategory.hom_ext; exact gammaParallel.Q.map_id X
  map_comp f g := by apply WideSubcategory.hom_ext; exact gammaParallel.Q.map_comp f g

@[simp] theorem toSubcatD_obj (X : WalkingParallelPair) :
    toSubcatD.obj X = ⟨gammaParallel.Q.obj X⟩ := rfl
@[simp] theorem toSubcatD_map_hom {X Y : WalkingParallelPair} (f : X ⟶ Y) :
    (toSubcatD.map f).hom = gammaParallel.Q.map f := rfl

/-- The functor `toSubcatD` is bijective on objects. -/
theorem bijective_toSubcatD_obj : Function.Bijective toSubcatD.obj :=
  ⟨(fun X Y h ↦ by cases X <;> cases Y <;> first | rfl | cases h), fun ⟨⟨⟨X⟩⟩⟩ ↦ ⟨X, rfl⟩⟩

/-- The canonical faithful inclusion `SubcatD ⥤ gammaParallel.Localization`. -/
@[expose] noncomputable def subcatDInclusion : SubcatD ⥤ gammaParallel.Localization :=
  wideSubcategoryInclusion isSubcatD

@[simp] theorem subcatDInclusion_obj (X : SubcatD) : subcatDInclusion.obj X = X.obj := rfl
@[simp] theorem subcatDInclusion_map {X Y : SubcatD} (f : X ⟶ Y) :
    subcatDInclusion.map f = f.hom := rfl

instance instFaithfulSubcatDInclusion : subcatDInclusion.Faithful :=
  wideSubcategory.faithful isSubcatD

/-- The triangle `WalkingParallelPair ⥤ SubcatD ⥤ gammaParallel.Localization` commutes strictly. -/
theorem toSubcatD_comp_subcatDInclusion : toSubcatD ⋙ subcatDInclusion = gammaParallel.Q :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change gammaParallel.Q.map _ = eqToHom rfl ≫ gammaParallel.Q.map _ ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Functor `WalkingParallelPair ⥤ SingleObj (Multiplicative ℤ)` sending `left` to `1` and
`right` to `0`. -/
@[expose] def parallelToInt : WalkingParallelPair ⥤ SingleObj (Multiplicative ℤ) where
  obj _ := SingleObj.star (Multiplicative ℤ)
  map {_ _}
    | .id _ => (1 : Multiplicative ℤ)
    | .left => Multiplicative.ofAdd (1 : ℤ)
    | .right => Multiplicative.ofAdd (0 : ℤ)
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- Every morphism property on `WalkingParallelPair` is inverted by `parallelToInt`. -/
theorem isInvertedBy_parallelToInt (W : MorphismProperty WalkingParallelPair) :
    W.IsInvertedBy parallelToInt := fun _ _ _ _ ↦ inferInstance

/-- Lift of `parallelToInt` to `W.Localization` for an arbitrary morphism property `W`. -/
@[expose] noncomputable def parallelToIntLift (W : MorphismProperty WalkingParallelPair) :
    W.Localization ⥤ SingleObj (Multiplicative ℤ) :=
  Localization.Construction.lift parallelToInt (isInvertedBy_parallelToInt W)

private noncomputable def parallelWeight (W : MorphismProperty WalkingParallelPair)
    {A B : W.Localization} (f : A ⟶ B) : ℤ :=
  Multiplicative.toAdd ((parallelToIntLift W).map f)
private theorem parallelWeight_id (W : MorphismProperty WalkingParallelPair)
    (A : W.Localization) : parallelWeight W (𝟙 A) = 0 := by
  simp only [parallelWeight, (parallelToIntLift W).map_id]; rfl
private theorem parallelWeight_comp (W : MorphismProperty WalkingParallelPair)
    {A B C : W.Localization} (f : A ⟶ B) (g : B ⟶ C) :
    parallelWeight W (f ≫ g) = parallelWeight W f + parallelWeight W g := by
  let x : Multiplicative ℤ := (parallelToIntLift W).map f
  let y : Multiplicative ℤ := (parallelToIntLift W).map g
  have hmul : (parallelToIntLift W).map (f ≫ g) = y * x := (parallelToIntLift W).map_comp f g
  change Multiplicative.toAdd ((parallelToIntLift W).map (f ≫ g)) =
    Multiplicative.toAdd x + Multiplicative.toAdd y
  rw [hmul, toAdd_mul, add_comm]
private theorem parallelWeight_map (W : MorphismProperty WalkingParallelPair)
    {X Y : WalkingParallelPair} (f : X ⟶ Y) :
    parallelWeight W (W.Q.map f) = Multiplicative.toAdd (parallelToInt.map f) := by
  have hfac : W.Q ⋙ parallelToIntLift W = parallelToInt :=
    Localization.Construction.fac parallelToInt (isInvertedBy_parallelToInt W)
  have hmap : (W.Q ⋙ parallelToIntLift W).map f = parallelToInt.map f := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      CategoryTheory.Functor.congr_hom hfac f
  change Multiplicative.toAdd ((W.Q ⋙ parallelToIntLift W).map f) = _; rw [hmap]
private theorem parallelWeight_Q_eqToHom (W : MorphismProperty WalkingParallelPair)
    {X Y : WalkingParallelPair} (h : X = Y) : parallelWeight W (W.Q.map (eqToHom h)) = 0 := by
  subst h; rw [eqToHom_refl, W.Q.map_id]; exact parallelWeight_id W _
private theorem parallelWeight_wInv (W : MorphismProperty WalkingParallelPair)
    {X Y : WalkingParallelPair} (d : X ⟶ Y) (hd : W d) :
    parallelWeight W (wInv d hd) = - parallelWeight W (W.Q.map d) := by
  have hwi : W.Q.map d ≫ wInv d hd = 𝟙 (W.Q.obj X) := (wIso d hd).hom_inv_id
  have h0 : parallelWeight W (W.Q.map d ≫ wInv d hd) = 0 := by rw [hwi, parallelWeight_id]
  rw [parallelWeight_comp] at h0; omega

/-- The three morphisms in `SubcatD` from `zero` to `one` are distinct and form a `Fin 3`. -/
noncomputable def subcatDHomZeroOneEquivFin3 :
    (toSubcatD.obj .zero ⟶ toSubcatD.obj .one) ≃ Fin 3 :=
  let toFun : Fin 3 → (toSubcatD.obj .zero ⟶ toSubcatD.obj .one)
    | ⟨0, _⟩ => ⟨_, isSubcatD.right⟩ | ⟨1, _⟩ => ⟨_, isSubcatD.left⟩
    | ⟨2, _⟩ => ⟨_, isSubcatD.left_inv_left⟩
  have hw0 : parallelWeight gammaParallel (toFun ⟨0, by omega⟩).hom = 0 :=
    (parallelWeight_map gammaParallel WalkingParallelPairHom.right).trans rfl
  have hw1 : parallelWeight gammaParallel (toFun ⟨1, by omega⟩).hom = 1 :=
    (parallelWeight_map gammaParallel WalkingParallelPairHom.left).trans rfl
  have hw2 : parallelWeight gammaParallel (toFun ⟨2, by omega⟩).hom = 2 := by
    change parallelWeight gammaParallel (gammaParallel.Q.map .left ≫
      wInv .right gammaParallel.right ≫ gammaParallel.Q.map .left) = 2
    rw [parallelWeight_comp, parallelWeight_comp, parallelWeight_wInv, parallelWeight_map,
      parallelWeight_map]; rfl
  (Equiv.ofBijective toFun
    ⟨fun i j hij ↦ by
      have hw := congrArg (fun x ↦ parallelWeight gammaParallel x.hom) hij
      rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
        first | rfl | omega | (simp only [hw0, hw1, hw2] at hw; omega),
     fun f ↦ by
      rcases (isSubcatD_zero_one_iff f.hom).mp f.property with h | h | h
      · exact ⟨⟨0, by omega⟩, by apply WideSubcategory.hom_ext; exact h.symm⟩
      · exact ⟨⟨1, by omega⟩, by apply WideSubcategory.hom_ext; exact h.symm⟩
      · exact ⟨⟨2, by omega⟩, by apply WideSubcategory.hom_ext; exact h.symm⟩⟩).symm

/-- The hom-set from `zero` to `one` in `SubcatD` has cardinality `3`. -/
theorem natCard_subcatD_hom_zero_one :
    Nat.card (toSubcatD.obj .zero ⟶ toSubcatD.obj .one) = 3 := by
  rw [Nat.card_congr subcatDHomZeroOneEquivFin3, Nat.card_fin]

/-- Every hom-type in `SubcatD` is finite. -/
theorem finite_subcatD_hom (A B : SubcatD) : Finite (A ⟶ B) := by
  rcases A with ⟨⟨⟨X⟩⟩⟩; rcases B with ⟨⟨⟨Y⟩⟩⟩
  have hdiag : ∀ Z : WalkingParallelPair,
      Finite ((⟨gammaParallel.Q.obj Z⟩ : SubcatD) ⟶ ⟨gammaParallel.Q.obj Z⟩) := fun Z ↦
    Finite.of_equiv Unit ⟨fun _ ↦ ⟨𝟙 _, isSubcatD.id Z⟩, fun _ ↦ (), fun _ ↦ rfl, fun f ↦ by
      apply WideSubcategory.hom_ext; exact ((isSubcatD_diag_iff Z f.hom).mp f.property).symm⟩
  cases X <;> cases Y
  exacts [hdiag .zero, Finite.of_equiv (Fin 3) subcatDHomZeroOneEquivFin3.symm,
    Finite.of_equiv (Fin 0)
      ⟨Fin.elim0, fun f ↦ False.elim ((isSubcatD_one_zero_iff f.hom).mp f.property),
       fun i ↦ Fin.elim0 i, fun f ↦ False.elim ((isSubcatD_one_zero_iff f.hom).mp f.property)⟩,
    hdiag .one]

/-- Predicate characterizing centers on `WalkingParallelPair` whose dilatation has an infinite
hom-set from `zero` to `one`: either `right` is a denominator whose sieve contains `left`, or
`left` is a denominator whose sieve contains `right`. -/
def HasInfiniteParallelCenter (M : Center.{w} WalkingParallelPair) : Prop :=
  (∃ (i : M.index) (h0 : M.dom i = .zero) (h1 : M.cod i = .one),
    M.denom i = eqToHom h0 ≫ WalkingParallelPairHom.right ≫ eqToHom h1.symm ∧
    M.sieve i (WalkingParallelPairHom.left ≫ eqToHom h1.symm)) ∨
  (∃ (i : M.index) (h0 : M.dom i = .zero) (h1 : M.cod i = .one),
    M.denom i = eqToHom h0 ≫ WalkingParallelPairHom.left ≫ eqToHom h1.symm ∧
    M.sieve i (WalkingParallelPairHom.right ≫ eqToHom h1.symm))

private def endPow {C : Type*} [Category C] {X : C} (s : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X | n + 1 => endPow s n ≫ s

/-- Under `HasInfiniteParallelCenter M`, `Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one`
admits an injection from `ℕ` and is therefore infinite. -/
theorem infinite_hom_zero_one_of_case1 (M : Center.{w} WalkingParallelPair)
    (h : HasInfiniteParallelCenter M) :
    Infinite (Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one) := by
  let w : ∀ {A B : Dilatation M}, (A ⟶ B) → ℤ :=
    fun f ↦ parallelWeight M.denoms ((Dilatation.toLocalization M).map f)
  have w_comp : ∀ {A B C : Dilatation M} (f : A ⟶ B) (g : B ⟶ C), w (f ≫ g) = w f + w g := by
    intro _ _ _ _ _; simp only [w, (Dilatation.toLocalization M).map_comp]
    exact parallelWeight_comp M.denoms _ _
  have w_id : ∀ A : Dilatation M, w (𝟙 A) = 0 := fun _ ↦ by
    simp only [w, (Dilatation.toLocalization M).map_id]; exact parallelWeight_id M.denoms _
  have w_pow : ∀ (s : Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .zero) (n : ℕ),
      w (endPow s n) = (n : ℤ) * w s := fun s n ↦ by
    induction n with
    | zero => simp only [endPow, Nat.cast_zero, zero_mul, w_id]
    | succ n ih => simp only [endPow, w_comp, ih, Nat.cast_succ, add_mul, one_mul]
  have of_frac : ∀ {i : M.index} (h0 : M.dom i = .zero) (n : WalkingParallelPair.zero ⟶ M.cod i)
      (hn : M.sieve i n), parallelWeight M.denoms (M.denoms.Q.map n) ≠
        parallelWeight M.denoms (M.denoms.Q.map (M.denom i)) →
      Infinite (Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one) := fun {i} h0 n hn hne ↦ by
    let s : Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .zero :=
      Dilatation.frac M i n hn ≫ eqToHom (congrArg (Dilatation.mkObj M) h0)
    have hs : w s ≠ 0 := by
      have heq : ∀ {A B : Dilatation M} (e : A = B), w (eqToHom e) = 0 := fun e ↦ by
        subst e; exact w_id _
      have hfr : w (Dilatation.frac M i n hn) = parallelWeight M.denoms (M.denoms.Q.map n) -
          parallelWeight M.denoms (M.denoms.Q.map (M.denom i)) := by
        change parallelWeight M.denoms (M.denoms.Q.map n ≫ wInv (M.denom i) (.mk i)) = _
        rw [parallelWeight_comp, parallelWeight_wInv]; omega
      rw [w_comp, hfr, heq, add_zero]; omega
    refine Infinite.of_injective
      (fun k ↦ endPow s k ≫ Dilatation.ofHom M WalkingParallelPairHom.left) fun m k hmk ↦ ?_
    have hw := congrArg (fun f ↦ w f) hmk; simp only [w_comp, w_pow] at hw
    rcases mul_eq_zero.mp (show ((m : ℤ) - k) * w s = 0 by rw [sub_mul]; omega) with _ | h0'
    exacts [by omega, absurd h0' hs]
  rcases h with ⟨i, h0, h1, hden, hsieve⟩ | ⟨i, h0, h1, hden, hsieve⟩ <;>
    exact of_frac h0 _ hsieve (by
      simp only [hden, CategoryTheory.Functor.map_comp, parallelWeight_comp,
        parallelWeight_Q_eqToHom, add_zero, zero_add]
      rw [parallelWeight_map, parallelWeight_map]; decide)

/-- For any center `M` on `WalkingParallelPair`, `Dilatation.theta M` is faithful. -/
theorem faithful_theta_parallel (M : Center.{w} WalkingParallelPair) :
    (Dilatation.theta M).Faithful where
  map_injective {X Y f g} hfg := by
    have hw : parallelWeight M.denoms (M.denoms.Q.map f) =
        parallelWeight M.denoms (M.denoms.Q.map g) :=
      congrArg (fun k ↦ parallelWeight M.denoms ((Dilatation.toLocalization M).map k))
        (hfg : Dilatation.ofHom M f = Dilatation.ofHom M g)
    rw [parallelWeight_map, parallelWeight_map] at hw
    cases f with
    | id => cases g; rfl
    | left => cases g with | left => rfl | right => exact absurd hw (by decide)
    | right => cases g with | right => rfl | left => exact absurd hw (by decide)

private theorem hom_self_eq_id {X : WalkingParallelPair} (f : X ⟶ X) : f = 𝟙 X := by cases f; rfl

private theorem frac_in_image_of_zero_one (M : Center.{w} WalkingParallelPair)
    {X : WalkingParallelPair} (i : M.index) (n : X ⟶ M.cod i) (hn : M.sieve i n)
    (h0 : M.dom i = .zero) (h1 : M.cod i = .one)
    (d₀ d₁ : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
    (hd_or : ∀ u : WalkingParallelPair.zero ⟶ WalkingParallelPair.one, u = d₀ ∨ u = d₁)
    (hden : M.denom i = eqToHom h0 ≫ d₀ ≫ eqToHom h1.symm)
    (hno : ¬ M.sieve i (d₁ ≫ eqToHom h1.symm)) :
    ∃ a : X ⟶ M.dom i, Dilatation.ofHom M a = Dilatation.frac M i n hn := by
  cases X with
  | one =>
    have hs := (M.sieve i).downward_closed hn d₁
    have heq : d₁ ≫ n = d₁ ≫ eqToHom h1.symm := by
      calc d₁ ≫ n = d₁ ≫ (n ≫ eqToHom h1) ≫ eqToHom h1.symm := by
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = d₁ ≫ eqToHom h1.symm := by rw [hom_self_eq_id (n ≫ eqToHom h1), Category.id_comp]
    rw [heq] at hs; exact absurd hs hno
  | zero =>
    rcases hd_or (n ≫ eqToHom h1) with hn0 | hn1
    · refine ⟨eqToHom h0.symm, Dilatation.propdil_eq_frac M i n hn ?_⟩
      change (Dilatation.theta M).map (eqToHom h0.symm) ≫ (Dilatation.theta M).map (M.denom i) = _
      rw [← (Dilatation.theta M).map_comp, hden, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      congr 1; rw [← hn0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [← Category.comp_id n, ← eqToHom_refl _ rfl, ← eqToHom_trans h1 h1.symm] at hn
      rw [← Category.assoc, hn1] at hn; exact absurd hn hno

private theorem frac_in_image_of_not_case1 (M : Center.{w} WalkingParallelPair)
    (h : ¬ HasInfiniteParallelCenter M) {X : WalkingParallelPair} (i : M.index)
    (n : X ⟶ M.cod i) (hn : M.sieve i n) :
    ∃ a : X ⟶ M.dom i, Dilatation.ofHom M a = Dilatation.frac M i n hn := by
  have of_eq : M.dom i = M.cod i →
      ∃ a : X ⟶ M.dom i, Dilatation.ofHom M a = Dilatation.frac M i n hn := fun heq ↦ by
    have hden : M.denom i = eqToHom heq := by
      calc M.denom i = (M.denom i ≫ eqToHom heq.symm) ≫ eqToHom heq := by
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = eqToHom heq := by rw [hom_self_eq_id (M.denom i ≫ eqToHom heq.symm), Category.id_comp]
    refine ⟨n ≫ eqToHom heq.symm, Dilatation.propdil_eq_frac M i n hn ?_⟩
    change (Dilatation.theta M).map (n ≫ eqToHom heq.symm) ≫ (Dilatation.theta M).map _ = _
    rw [← (Dilatation.theta M).map_comp, hden, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  rcases (show M.dom i = .zero ∨ M.dom i = .one by cases M.dom i <;> simp) with h0 | h0 <;>
    rcases (show M.cod i = .zero ∨ M.cod i = .one by cases M.cod i <;> simp) with h1 | h1
  · exact of_eq (h0.trans h1.symm)
  · let d : WalkingParallelPair.zero ⟶ WalkingParallelPair.one :=
      eqToHom h0.symm ≫ M.denom i ≫ eqToHom h1
    have hden : M.denom i = eqToHom h0 ≫ d ≫ eqToHom h1.symm := by
      simp only [d, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp]
    cases hd : d with
    | left =>
      rw [hd] at hden
      exact frac_in_image_of_zero_one M i n hn h0 h1 .left .right (fun u ↦ by cases u <;> simp)
        hden (fun hs ↦ h (Or.inr ⟨i, h0, h1, hden, hs⟩))
    | right =>
      rw [hd] at hden
      exact frac_in_image_of_zero_one M i n hn h0 h1 .right .left (fun u ↦ by cases u <;> simp)
        hden (fun hs ↦ h (Or.inl ⟨i, h0, h1, hden, hs⟩))
  · exact nomatch (eqToHom h0.symm ≫ M.denom i ≫ eqToHom h1 :
      WalkingParallelPair.one ⟶ WalkingParallelPair.zero)
  · exact of_eq (h0.trans h1.symm)

/-- Under `¬ HasInfiniteParallelCenter M`, `Dilatation.theta M` is full. -/
theorem full_theta_of_not_case1 (M : Center.{w} WalkingParallelPair)
    (h : ¬ HasInfiniteParallelCenter M) : (Dilatation.theta M).Full := by
  have hall : ∀ {A B : Dilatation M} (f : A ⟶ B),
      ∃ a : Dilatation.objEquiv M A ⟶ Dilatation.objEquiv M B,
        (Dilatation.ofHom M a).hom = f.hom := fun f ↦
    Dilatation.induction_hom M
      (P := fun {A B} f ↦ ∃ a : Dilatation.objEquiv M A ⟶ Dilatation.objEquiv M B,
        (Dilatation.ofHom M a).hom = f.hom)
      (fun a ↦ ⟨a, rfl⟩)
      (fun i n hn ↦ let ⟨a, ha⟩ := frac_in_image_of_not_case1 M h i n hn
        ⟨a, congrArg (fun k ↦ k.hom) ha⟩)
      (fun {A B D f g} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a ≫ b, by
        change M.denoms.Q.map (a ≫ b) = f.hom ≫ g.hom
        rw [M.denoms.Q.map_comp, ← ha, ← hb]; rfl⟩) f
  exact ⟨fun {X Y} f ↦ let ⟨a, ha⟩ := hall (A := .mkObj M X) (B := .mkObj M Y) f
    ⟨a, by apply WideSubcategory.hom_ext; exact ha⟩⟩

private def homZeroOneEquivFin2 : (WalkingParallelPair.zero ⟶ WalkingParallelPair.one) ≃ Fin 2 where
  toFun | .left => 0 | .right => 1
  invFun | ⟨0, _⟩ => .left | ⟨1, _⟩ => .right
  left_inv f := by cases f <;> rfl
  right_inv := by rintro ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Under `¬ HasInfiniteParallelCenter M`, `Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one`
is equivalent to `Fin 2`. -/
noncomputable def homZeroOneEquivFin2_of_not_case1 (M : Center.{w} WalkingParallelPair)
    (h : ¬ HasInfiniteParallelCenter M) :
    (Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one) ≃ Fin 2 :=
  (Equiv.ofBijective (Dilatation.theta M).map
    ⟨(faithful_theta_parallel M).map_injective,
      (full_theta_of_not_case1 M h).map_surjective⟩).symm.trans homZeroOneEquivFin2

private theorem natCard_walkingParallelPair_hom_le_two (X Y : WalkingParallelPair) :
    Nat.card (X ⟶ Y) ≤ 2 := by
  have hdiag : ∀ Z : WalkingParallelPair, Nat.card (Z ⟶ Z) ≤ 2 := fun Z ↦ by
    rw [Nat.card_congr (⟨fun _ ↦ (), fun _ ↦ 𝟙 _, fun f ↦ (hom_self_eq_id f).symm, fun () ↦ rfl⟩
      : (Z ⟶ Z) ≃ Unit), Nat.card_unique]; omega
  cases X <;> cases Y
  · exact hdiag .zero
  · rw [Nat.card_congr homZeroOneEquivFin2, Nat.card_fin]
  · rw [Nat.card_congr (⟨(fun f ↦ by cases f), Fin.elim0, (fun f ↦ by cases f),
      fun i ↦ Fin.elim0 i⟩ : (WalkingParallelPair.one ⟶ WalkingParallelPair.zero) ≃ Fin 0),
      Nat.card_fin]; omega
  · exact hdiag .one

/-- For any center `M` on `WalkingParallelPair`, `Dilatation M` is not equivalent to `SubcatD`. -/
theorem not_nonempty_equiv_subcatD (M : Center.{w} WalkingParallelPair) :
    IsEmpty (Dilatation M ≌ SubcatD) := by
  refine ⟨fun E ↦ ?_⟩
  by_cases h : HasInfiniteParallelCenter M
  · have := infinite_hom_zero_one_of_case1 M h
    have := finite_subcatD_hom (E.functor.obj (.mkObj M .zero)) (E.functor.obj (.mkObj M .one))
    have : Finite (Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one) :=
      Finite.of_equiv _ E.fullyFaithfulFunctor.homEquiv.symm
    exact not_finite (Dilatation.mkObj M .zero ⟶ Dilatation.mkObj M .one)
  · have hcard1 : Nat.card (toSubcatD.obj .zero ⟶ toSubcatD.obj .one) =
        Nat.card (E.inverse.obj (toSubcatD.obj .zero) ⟶ E.inverse.obj (toSubcatD.obj .one)) :=
      Nat.card_congr E.fullyFaithfulInverse.homEquiv
    rcases hU : E.inverse.obj (toSubcatD.obj .zero) with ⟨⟨⟨X⟩⟩⟩
    rcases hV : E.inverse.obj (toSubcatD.obj .one) with ⟨⟨⟨Y⟩⟩⟩
    rw [hU, hV] at hcard1
    have hcard2 := Nat.card_congr (Equiv.ofBijective (Dilatation.theta M).map
      ⟨(faithful_theta_parallel M).map_injective, (full_theta_of_not_case1 M h).map_surjective⟩
      : (X ⟶ Y) ≃ (Dilatation.mkObj M X ⟶ Dilatation.mkObj M Y))
    have := natCard_walkingParallelPair_hom_le_two X Y; have := natCard_subcatD_hom_zero_one
    change Nat.card (toSubcatD.obj .zero ⟶ toSubcatD.obj .one) =
      Nat.card (Dilatation.mkObj M X ⟶ Dilatation.mkObj M Y) at hcard1; omega

/-- The intermediate subcategory `SubcatD` of `gammaParallel.Localization` fits into a strictly
commuting triangle with `toSubcatD` bijective on objects and `subcatDInclusion` faithful, yet is
neither equivalent to `Dilatation M` nor strictly isomorphic to `Dilatation M` under
`WalkingParallelPair` for any center `M`. -/
theorem fact_contrexemplecat :
    toSubcatD ⋙ subcatDInclusion = gammaParallel.Q ∧
    Function.Bijective toSubcatD.obj ∧
    subcatDInclusion.Faithful ∧
    ∀ (M : Center.{w} WalkingParallelPair),
      IsEmpty (Dilatation M ≌ SubcatD) ∧
      ¬ ∃ (E : Dilatation M ⥤ SubcatD) (E' : SubcatD ⥤ Dilatation M),
        E ⋙ E' = 𝟭 _ ∧ E' ⋙ E = 𝟭 _ ∧ Dilatation.theta M ⋙ E = toSubcatD := by
  refine ⟨toSubcatD_comp_subcatDInclusion, bijective_toSubcatD_obj,
    instFaithfulSubcatDInclusion, fun M ↦ ⟨not_nonempty_equiv_subcatD M, ?_⟩⟩
  rintro ⟨E, E', hEE', hE'E, _⟩
  exact (not_nonempty_equiv_subcatD M).false
    (CategoryTheory.Equivalence.mk E E' (eqToIso hEE'.symm) (eqToIso hE'E))

end Papers.arxiv_2305_11303

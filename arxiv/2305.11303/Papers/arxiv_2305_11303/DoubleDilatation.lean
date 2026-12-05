module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11303.UniversalProperty

/-!
# Double Dilatations and Union of Sieves

Formalizes Section 3 (`L766-853`) of Arnaud Mayeux's "Dilatations of categories"
(`arXiv:2305.11303v2`, `Dil_Cat_12112024arxiv.tex`), working under standard Lean axioms.

## Main declarations

* `Center.sum`, `phiLeftFunctor`, `pushforwardCenter`: disjoint sum and pushforward center.
* `isRegOver_phiLeftFunctor`, `prop_indu_existsUnique_alphaPrime`, `doubleDilatationFunctor`,
  `instFullDoubleDilatationFunctor`, `instEssSurjDoubleDilatationFunctor`: unconditional parts (1),
  (4), fullness, and essential surjectivity in Proposition `\ref{indu}`.
* `dilatationExcProp_theta_comp_beta`, `prop_indu_existsUnique_alpha_of_isRegOver`,
  `prop_indu_comp_eq_id_of_isRegOver`, `doubleDilatationEquiv_of_faithful`: conditional parts (3),
  (5), and (6) of Proposition `\ref{indu}` under part (2) (`IsRegOver`) or faithfulness.
* `sum_withSieves_denoms_eq`, `prop_union_sieves_existsUnique_alpha`,
  `prop_union_sieves_existsUnique_alphaPrime`, `prop_union_sieves_iso`, `equivUnionSieves`:
  Proposition 3.18 (`L836-853`).

## Formalization notes

* Parts (2), (3), (5), and (6) of Proposition `\ref{indu}` (`L766-822`) fail unconditionally and
  are refuted in `Papers.arxiv_2305_11303.DoubleDilatationCounterexample`; parts (1) and (4)
  hold unconditionally, and (3), (5), (6) hold whenever part (2) (`IsRegOver`) holds.
-/

public section

universe w w₁ w₂ v u v' u'

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction

section DisjointSumAndPushforward

variable {C : Type u} [Category.{v} C]

/-- Disjoint sum `M₁ ⊔ M₂` of two centers in `C`, indexed by `M₁.index ⊕ M₂.index`. -/
@[expose] def Center.sum (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    Center.{max w₁ w₂, v, u} C where
  index := M₁.index ⊕ M₂.index
  dom := Sum.elim M₁.dom M₂.dom
  cod := Sum.elim M₁.cod M₂.cod
  denom := fun | .inl i => M₁.denom i | .inr j => M₂.denom j
  sieve := fun | .inl i => M₁.sieve i | .inr j => M₂.sieve j

theorem Center.sum_denoms (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    (M₁.sum M₂).denoms = M₁.denoms ⊔ M₂.denoms := by
  funext X Y f
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i | j⟩
    · exact Or.inl (Center.denoms.mk i)
    · exact Or.inr (Center.denoms.mk j)
  · rintro (h | h)
    · rcases h with ⟨i⟩; exact Center.denoms.mk (M := M₁.sum M₂) (.inl i)
    · rcases h with ⟨j⟩; exact Center.denoms.mk (M := M₁.sum M₂) (.inr j)

theorem Center.le_sum_denoms_left (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    M₁.denoms ≤ (M₁.sum M₂).denoms := by rw [Center.sum_denoms]; exact le_sup_left
theorem Center.le_sum_denoms_right (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    M₂.denoms ≤ (M₁.sum M₂).denoms := by rw [Center.sum_denoms]; exact le_sup_right

private theorem isDilFraction_eqToHom_comp {D : Type u'} [Category.{v'} D]
    {M : Center.{w, v', u'} D} {A₁ A₂ B₁ B₂ : M.denoms.Localization} (hA : A₁ = A₂)
    (hB : B₁ = B₂) {g : A₂ ⟶ B₂} (hg : IsDilFraction M g) :
    IsDilFraction M (eqToHom hA ≫ g ≫ eqToHom hB.symm) := by
  subst hA hB; simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hg

private theorem isDilFraction_eqToHom_single {M : Center.{w, v, u} C}
    {A₁ B₁ : M.denoms.Localization} {X : C} (i : M.index) {n : X ⟶ M.cod i}
    (hA : A₁ = M.denoms.Q.obj X) (hB : B₁ = M.denoms.Q.obj (M.dom i)) (hn : M.sieve i n) :
    IsDilFraction M (eqToHom hA ≫ M.denoms.Q.map n ≫
      wInv (M.denom i) (Center.denoms.mk i) ≫ eqToHom hB.symm) := by
  subst hA hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using IsDilFraction.single i n hn

theorem isDilFraction_locFunctorOfLe_sum_left
    (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C)
    {A B : M₁.denoms.Localization} {f : A ⟶ B} (hf : IsDilFraction M₁ f) :
    IsDilFraction (M₁.sum M₂) ((locFunctorOfLe (Center.le_sum_denoms_left M₁ M₂)).map f) := by
  induction hf with
  | @ofHom X Y a =>
    rw [locFunctorOfLe_map_Q]
    exact isDilFraction_eqToHom_comp (locFunctorOfLe_obj _ X) (locFunctorOfLe_obj _ Y)
      (IsDilFraction.ofHom a)
  | @single X i n hn =>
    rw [Functor.map_comp, locFunctorOfLe_map_Q, locFunctorOfLe_map_wInv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact isDilFraction_eqToHom_single (M := M₁.sum M₂) (Sum.inl i)
      (locFunctorOfLe_obj (Center.le_sum_denoms_left M₁ M₂) X)
      (locFunctorOfLe_obj (Center.le_sum_denoms_left M₁ M₂) (M₁.dom i)) hn
  | comp _ _ ih₁ ih₂ => rw [Functor.map_comp]; exact IsDilFraction.comp ih₁ ih₂

/-- Canonical functor `Φ : Dilatation M₁ ⥤ Dilatation (M₁.sum M₂)` induced by inclusion of
centers (`Prop \ref{fi}`). -/
@[expose] noncomputable def phiLeftFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) : Dilatation M₁ ⥤ Dilatation (M₁.sum M₂) :=
  subcenterFunctorOfMap (Center.le_sum_denoms_left M₁ M₂)
    (isDilFraction_locFunctorOfLe_sum_left M₁ M₂)

theorem phiLeftFunctor_comp_toLocalization (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    phiLeftFunctor M₁ M₂ ⋙ Dilatation.toLocalization (M₁.sum M₂) =
      Dilatation.toLocalization M₁ ⋙ locFunctorOfLe (Center.le_sum_denoms_left M₁ M₂) := rfl
theorem theta_comp_phiLeftFunctor (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    Dilatation.theta M₁ ⋙ phiLeftFunctor M₁ M₂ = Dilatation.theta (M₁.sum M₂) :=
  theta_comp_subcenterFunctorOfMap _ _

/-- The pushforward center `{[S_{Θ(N_j)}, Θ(d_j)]}_{j ∈ M₂.index}` on `Dilatation M₁`. -/
@[expose] noncomputable def pushforwardCenter (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) : Center.{w₂} (Dilatation M₁) where
  index := M₂.index
  dom j := Dilatation.mkObj M₁ (M₂.dom j); cod j := Dilatation.mkObj M₁ (M₂.cod j)
  denom j := (Dilatation.theta M₁).map (M₂.denom j)
  sieve j := (M₂.sieve j).functorPushforward (Dilatation.theta M₁)

theorem pushforwardCenter_denoms_le_map (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    (pushforwardCenter M₁ M₂).denoms ≤ M₂.denoms.map (Dilatation.theta M₁) := by
  rintro _ _ _ ⟨j⟩
  exact M₂.denoms.map_mem_map (Dilatation.theta M₁) (M₂.denom j) (Center.denoms.mk (M := M₂) j)

private theorem phiLeft_map_theta {M₁ : Center.{w₁, v, u} C} {M₂ : Center.{w₂, v, u} C}
    {X Y : C} (a : X ⟶ Y) :
    (phiLeftFunctor M₁ M₂).map ((Dilatation.theta M₁).map a) =
      (Dilatation.theta (M₁.sum M₂)).map a := by
  have h := Functor.congr_hom (theta_comp_phiLeftFunctor M₁ M₂) a
  change (phiLeftFunctor M₁ M₂).map ((Dilatation.theta M₁).map a) =
    eqToHom rfl ≫ (Dilatation.theta (M₁.sum M₂)).map a ≫ eqToHom rfl at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

theorem pushforwardCenter_denoms_map_phiLeft_le (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    (pushforwardCenter M₁ M₂).denoms.map (phiLeftFunctor M₁ M₂) ≤
      (M₁.sum M₂).denoms.map (Dilatation.theta (M₁.sum M₂)) := by
  rintro A B f ⟨_, _, _, hg, ⟨iso⟩⟩
  rcases hg with ⟨j⟩
  dsimp only [pushforwardCenter] at iso
  exact ⟨M₂.dom j, M₂.cod j, M₂.denom j, Center.denoms.mk (M := M₁.sum M₂) (.inr j),
    ⟨(eqToIso (congrArg Arrow.mk (phiLeft_map_theta (M₂.denom j)))).symm ≪≫ iso⟩⟩

end DisjointSumAndPushforward

section PropositionIndu

variable {C : Type u} [Category.{v} C]

/-- Proposition `\ref{indu}` (1): `phiLeftFunctor M₁ M₂` is `(pushforwardCenter M₁ M₂).denoms`-
regular. -/
theorem isRegOver_phiLeftFunctor (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    IsRegOver (pushforwardCenter M₁ M₂).denoms (phiLeftFunctor M₁ M₂) :=
  faithful_Q_of_le (pushforwardCenter_denoms_map_phiLeft_le M₁ M₂)
    (isRegOver_theta (M₁.sum M₂))

theorem dilatationExcProp_phiLeftFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    DilatationExcProp (pushforwardCenter M₁ M₂) (phiLeftFunctor M₁ M₂) := by
  rw [dilatationExcProp_iff_exists_lift]
  rintro j A n ⟨X, n₀, s, hn₀, rfl⟩
  let s' : (phiLeftFunctor M₁ M₂).obj A ⟶ Dilatation.mkObj (M₁.sum M₂) X :=
    (phiLeftFunctor M₁ M₂).map s
  have h1 : (s' ≫ Dilatation.frac (M₁.sum M₂) (.inr j) n₀ hn₀) ≫
        (phiLeftFunctor M₁ M₂).map ((Dilatation.theta M₁).map (M₂.denom j)) =
      s' ≫ (phiLeftFunctor M₁ M₂).map ((Dilatation.theta M₁).map n₀) := by
    rw [phiLeft_map_theta, phiLeft_map_theta]
    change (s' ≫ Dilatation.frac (M₁.sum M₂) (.inr j) n₀ hn₀) ≫
        Dilatation.ofHom (M₁.sum M₂) (M₂.denom j) = s' ≫ Dilatation.ofHom (M₁.sum M₂) n₀
    rw [Category.assoc]; congr 1
    exact Dilatation.frac_comp_ofHom (M₁.sum M₂) (.inr j) n₀ hn₀
  exact ⟨s' ≫ Dilatation.frac (M₁.sum M₂) (.inr j) n₀ hn₀,
    h1.trans ((phiLeftFunctor M₁ M₂).map_comp s ((Dilatation.theta M₁).map n₀)).symm⟩

private noncomputable def phiLeftCatOverReg (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    CatOverReg.{max u v, u, max u v, u} (Dilatation M₁) (pushforwardCenter M₁ M₂).denoms :=
  ⟨Dilatation (M₁.sum M₂), phiLeftFunctor M₁ M₂, isRegOver_phiLeftFunctor M₁ M₂⟩

/-- Proposition `\ref{indu}` (4): there exists a unique functor `α'` factoring
`phiLeftFunctor M₁ M₂` through `Dilatation.theta (pushforwardCenter M₁ M₂)`. -/
theorem prop_indu_existsUnique_alphaPrime (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    ∃! α' : Dilatation (pushforwardCenter M₁ M₂) ⥤ Dilatation (M₁.sum M₂),
      Dilatation.theta (pushforwardCenter M₁ M₂) ⋙ α' = phiLeftFunctor M₁ M₂ :=
  prop_uni_existsUnique (pushforwardCenter M₁ M₂) (phiLeftCatOverReg M₁ M₂)
    (dilatationExcProp_phiLeftFunctor M₁ M₂)

/-- Canonical functor `α' : Dilatation (pushforwardCenter M₁ M₂) ⥤ Dilatation (M₁.sum M₂)`
from Proposition `\ref{indu}` (4). -/
noncomputable def doubleDilatationFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    Dilatation (pushforwardCenter M₁ M₂) ⥤ Dilatation (M₁.sum M₂) :=
  dilatationLift (pushforwardCenter M₁ M₂) (phiLeftCatOverReg M₁ M₂)
    (dilatationExcProp_phiLeftFunctor M₁ M₂)
theorem theta_comp_doubleDilatationFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    Dilatation.theta (pushforwardCenter M₁ M₂) ⋙ doubleDilatationFunctor M₁ M₂ =
      phiLeftFunctor M₁ M₂ :=
  theta_comp_dilatationLift (pushforwardCenter M₁ M₂) (phiLeftCatOverReg M₁ M₂)
    (dilatationExcProp_phiLeftFunctor M₁ M₂)
theorem theta_comp_beta_comp_doubleDilatationFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    (Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂)) ⋙
        doubleDilatationFunctor M₁ M₂ =
      Dilatation.theta (M₁.sum M₂) := by
  rw [Functor.assoc, theta_comp_doubleDilatationFunctor, theta_comp_phiLeftFunctor]

private theorem doubleDilatationFunctor_obj_mkObj (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) (X : C) :
    (doubleDilatationFunctor M₁ M₂).obj
        (Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ X)) =
      Dilatation.mkObj (M₁.sum M₂) X :=
  Functor.congr_obj (theta_comp_beta_comp_doubleDilatationFunctor M₁ M₂) X
private theorem doubleDilatationFunctor_map_ofHom (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) {X Y : C} (a : X ⟶ Y) :
    (doubleDilatationFunctor M₁ M₂).map
        (Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ a)) =
      eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ X) ≫
        Dilatation.ofHom (M₁.sum M₂) a ≫
        eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ Y).symm :=
  Functor.congr_hom (theta_comp_beta_comp_doubleDilatationFunctor M₁ M₂) a

private theorem doubleDilatationFunctor_map_eq_frac (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) {X : C} (k : (M₁.sum M₂).index) (n : X ⟶ (M₁.sum M₂).cod k)
    (hn : (M₁.sum M₂).sieve k n)
    (g : Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ X) ⟶
      Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ ((M₁.sum M₂).dom k)))
    (hg : g ≫ (Dilatation.theta (pushforwardCenter M₁ M₂)).map
        ((Dilatation.theta M₁).map ((M₁.sum M₂).denom k)) =
      (Dilatation.theta (pushforwardCenter M₁ M₂)).map ((Dilatation.theta M₁).map n)) :
    (doubleDilatationFunctor M₁ M₂).map g =
      eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ X) ≫
        Dilatation.frac (M₁.sum M₂) k n hn ≫
        eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ ((M₁.sum M₂).dom k)).symm := by
  let hobj := doubleDilatationFunctor_obj_mkObj M₁ M₂
  let b : Dilatation.mkObj (M₁.sum M₂) X ⟶ Dilatation.mkObj (M₁.sum M₂) ((M₁.sum M₂).dom k) :=
    eqToHom (hobj X).symm ≫ (doubleDilatationFunctor M₁ M₂).map g ≫
      eqToHom (hobj ((M₁.sum M₂).dom k))
  have hb : b ≫ Dilatation.ofHom (M₁.sum M₂) ((M₁.sum M₂).denom k) =
      Dilatation.ofHom (M₁.sum M₂) n := by
    have hg' : g ≫ Dilatation.ofHom (pushforwardCenter M₁ M₂)
          (Dilatation.ofHom M₁ ((M₁.sum M₂).denom k)) =
        Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ n) := hg
    have h1 : eqToHom (hobj ((M₁.sum M₂).dom k)) ≫
          Dilatation.ofHom (M₁.sum M₂) ((M₁.sum M₂).denom k) =
        (doubleDilatationFunctor M₁ M₂).map (Dilatation.ofHom (pushforwardCenter M₁ M₂)
            (Dilatation.ofHom M₁ ((M₁.sum M₂).denom k))) ≫
          eqToHom (hobj ((M₁.sum M₂).cod k)) := by
      rw [doubleDilatationFunctor_map_ofHom]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [Category.assoc, Category.assoc, h1,
      ← Category.assoc ((doubleDilatationFunctor M₁ M₂).map g),
      ← Functor.map_comp, hg', doubleDilatationFunctor_map_ofHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hbeq := Dilatation.propdil_eq_frac (M₁.sum M₂) k n hn hb
  dsimp only [b] at hbeq; rw [← hbeq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id]

private theorem exists_preimage_doubleDilatationFunctor_mkObj
    (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C) :
    ∀ {A B : Dilatation (M₁.sum M₂)} (f : A ⟶ B),
      ∀ (X Y : C) (hA : A = Dilatation.mkObj (M₁.sum M₂) X)
        (hB : B = Dilatation.mkObj (M₁.sum M₂) Y),
      ∃ g : Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ X) ⟶
          Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ Y),
        (doubleDilatationFunctor M₁ M₂).map g =
          eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ X) ≫
            eqToHom hA.symm ≫ f ≫ eqToHom hB ≫
            eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ Y).symm := by
  intro A B f
  refine Dilatation.induction_hom (M₁.sum M₂) (P := fun {A B} f ↦
    ∀ (X Y : C) (hA : A = Dilatation.mkObj (M₁.sum M₂) X)
      (hB : B = Dilatation.mkObj (M₁.sum M₂) Y),
    ∃ g : Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ X) ⟶
        Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ Y),
      (doubleDilatationFunctor M₁ M₂).map g =
        eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ X) ≫
          eqToHom hA.symm ≫ f ≫ eqToHom hB ≫
          eqToHom (doubleDilatationFunctor_obj_mkObj M₁ M₂ Y).symm) ?_ ?_ ?_ f
  · intro X₀ Y₀ a X Y hA hB
    have hX : X₀ = X := congrArg (Dilatation.objEquiv (M₁.sum M₂)) hA
    have hY : Y₀ = Y := congrArg (Dilatation.objEquiv (M₁.sum M₂)) hB
    subst hX hY; obtain rfl : hA = rfl := Subsingleton.elim _ _
    obtain rfl : hB = rfl := Subsingleton.elim _ _
    simp only [eqToHom_refl, Category.id_comp]
    exact ⟨_, doubleDilatationFunctor_map_ofHom M₁ M₂ a⟩
  · intro X₀ k n hn X Y hA hB
    have hX : X₀ = X := congrArg (Dilatation.objEquiv (M₁.sum M₂)) hA
    have hD : (M₁.sum M₂).dom k = Y := congrArg (Dilatation.objEquiv (M₁.sum M₂)) hB
    subst hX hD; obtain rfl : hA = rfl := Subsingleton.elim _ _
    obtain rfl : hB = rfl := Subsingleton.elim _ _
    simp only [eqToHom_refl, Category.id_comp]
    rcases k with i | j
    · dsimp only [Center.sum, Sum.elim] at n hn
      refine ⟨Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.frac M₁ i n hn),
        doubleDilatationFunctor_map_eq_frac M₁ M₂ (.inl i) n hn _ ?_⟩
      change Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.frac M₁ i n hn) ≫
          Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ (M₁.denom i)) =
        Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ n)
      rw [← Dilatation.ofHom_comp, Dilatation.frac_comp_ofHom]
    · let hn' : (pushforwardCenter M₁ M₂).sieve j (Dilatation.ofHom M₁ n) :=
        ⟨X₀, n, 𝟙 _, hn, (Category.id_comp _).symm⟩
      exact ⟨Dilatation.frac (pushforwardCenter M₁ M₂) j (Dilatation.ofHom M₁ n) hn',
        doubleDilatationFunctor_map_eq_frac M₁ M₂ (.inr j) n hn _
          (Dilatation.frac_comp_ofHom (pushforwardCenter M₁ M₂) j (Dilatation.ofHom M₁ n) hn')⟩
  · intro A B D f₁ f₂ ih₁ ih₂ X Y hA hD
    rcases ih₁ X _ hA (Dilatation.mkObj_objEquiv (M₁.sum M₂) B).symm with ⟨g₁, hg₁⟩
    rcases ih₂ _ Y (Dilatation.mkObj_objEquiv (M₁.sum M₂) B).symm hD with ⟨g₂, hg₂⟩
    refine ⟨g₁ ≫ g₂, ?_⟩
    rw [Functor.map_comp, hg₁, hg₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

instance instFullDoubleDilatationFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) : (doubleDilatationFunctor M₁ M₂).Full where
  map_surjective {A B} f := by
    obtain ⟨A', rfl⟩ := (Dilatation.objEquiv (pushforwardCenter M₁ M₂)).symm.surjective A
    obtain ⟨X, rfl⟩ := (Dilatation.objEquiv M₁).symm.surjective A'
    obtain ⟨B', rfl⟩ := (Dilatation.objEquiv (pushforwardCenter M₁ M₂)).symm.surjective B
    obtain ⟨Y, rfl⟩ := (Dilatation.objEquiv M₁).symm.surjective B'
    change (doubleDilatationFunctor M₁ M₂).obj
        (Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ X)) ⟶
      (doubleDilatationFunctor M₁ M₂).obj
        (Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ Y)) at f
    have hA := doubleDilatationFunctor_obj_mkObj M₁ M₂ X
    have hB := doubleDilatationFunctor_obj_mkObj M₁ M₂ Y
    obtain ⟨g, hg⟩ := exists_preimage_doubleDilatationFunctor_mkObj M₁ M₂
      (eqToHom hA.symm ≫ f ≫ eqToHom hB) X Y rfl rfl
    refine ⟨g, ?_⟩; change (doubleDilatationFunctor M₁ M₂).map g = f; rw [hg]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

instance instEssSurjDoubleDilatationFunctor (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) : (doubleDilatationFunctor M₁ M₂).EssSurj where
  mem_essImage Y := by
    obtain ⟨Y₀, rfl⟩ := (Dilatation.objEquiv (M₁.sum M₂)).symm.surjective Y
    exact ⟨Dilatation.mkObj (pushforwardCenter M₁ M₂) (Dilatation.mkObj M₁ Y₀),
      ⟨eqToIso (doubleDilatationFunctor_obj_mkObj M₁ M₂ Y₀)⟩⟩

theorem dilatationExcProp_theta_comp_beta (M₁ : Center.{w₁, v, u} C)
    (M₂ : Center.{w₂, v, u} C) :
    DilatationExcProp (M₁.sum M₂)
      (Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂)) := by
  rw [dilatationExcProp_iff_exists_lift]
  rintro (i | j) X n hn
  · dsimp only [Center.sum, Sum.elim] at n hn
    refine ⟨(Dilatation.theta (pushforwardCenter M₁ M₂)).map (Dilatation.frac M₁ i n hn), ?_⟩
    change Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.frac M₁ i n hn) ≫
        Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ (M₁.denom i)) =
      Dilatation.ofHom (pushforwardCenter M₁ M₂) (Dilatation.ofHom M₁ n)
    rw [← Dilatation.ofHom_comp, Dilatation.frac_comp_ofHom]
  · let hn' : (pushforwardCenter M₁ M₂).sieve j ((Dilatation.theta M₁).map n) :=
      ⟨X, n, 𝟙 _, hn, (Category.id_comp _).symm⟩
    exact ⟨Dilatation.frac (pushforwardCenter M₁ M₂) j ((Dilatation.theta M₁).map n) hn',
      Dilatation.frac_comp_ofHom (pushforwardCenter M₁ M₂) j ((Dilatation.theta M₁).map n) hn'⟩

/-- Conditional Proposition `\ref{indu}` (3): assuming part (2) (`IsRegOver`), `α` exists
uniquely. -/
theorem prop_indu_existsUnique_alpha_of_isRegOver
    (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C)
    (hreg : IsRegOver (M₁.sum M₂).denoms
      (Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂))) :
    ∃! α : Dilatation (M₁.sum M₂) ⥤ Dilatation (pushforwardCenter M₁ M₂),
      Dilatation.theta (M₁.sum M₂) ⋙ α =
        Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂) :=
  prop_uni_existsUnique (M₁.sum M₂) ⟨Dilatation (pushforwardCenter M₁ M₂),
    Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂), hreg⟩
    (dilatationExcProp_theta_comp_beta M₁ M₂)

/-- Conditional Proposition `\ref{indu}` (5): assuming part (2) (`IsRegOver`), `α` and
`doubleDilatationFunctor M₁ M₂` are strict two-sided inverses. -/
theorem prop_indu_comp_eq_id_of_isRegOver
    (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C)
    (hreg : IsRegOver (M₁.sum M₂).denoms
      (Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂))) :
    ∃ α : Dilatation (M₁.sum M₂) ⥤ Dilatation (pushforwardCenter M₁ M₂),
      Dilatation.theta (M₁.sum M₂) ⋙ α =
          Dilatation.theta M₁ ⋙ Dilatation.theta (pushforwardCenter M₁ M₂) ∧
        α ⋙ doubleDilatationFunctor M₁ M₂ = 𝟭 _ ∧
        doubleDilatationFunctor M₁ M₂ ⋙ α = 𝟭 _ := by
  obtain ⟨α, hα, _⟩ := prop_indu_existsUnique_alpha_of_isRegOver M₁ M₂ hreg
  have h1 : α ⋙ doubleDilatationFunctor M₁ M₂ = 𝟭 _ := by
    refine dilatationLift_unique (M₁.sum M₂)
      ⟨Dilatation (M₁.sum M₂), Dilatation.theta (M₁.sum M₂), isRegOver_theta _⟩ ?_
      (Functor.comp_id _)
    rw [← Functor.assoc, hα, theta_comp_beta_comp_doubleDilatationFunctor]
  have hΦα : phiLeftFunctor M₁ M₂ ⋙ α = Dilatation.theta (pushforwardCenter M₁ M₂) := by
    let D₁ : CatOverReg.{max u v, u, v, u} C M₁.denoms :=
      ⟨Dilatation (pushforwardCenter M₁ M₂), _,
        isRegOver_of_le (Center.le_sum_denoms_left M₁ M₂) hreg⟩
    refine dilatationLift_unique M₁ D₁ ?_ rfl
    rw [← Functor.assoc, theta_comp_phiLeftFunctor, hα]
  have h2 : doubleDilatationFunctor M₁ M₂ ⋙ α = 𝟭 _ := by
    refine dilatationLift_unique (pushforwardCenter M₁ M₂) ⟨Dilatation (pushforwardCenter M₁ M₂),
      Dilatation.theta (pushforwardCenter M₁ M₂), isRegOver_theta _⟩ ?_ (Functor.comp_id _)
    rw [← Functor.assoc, theta_comp_doubleDilatationFunctor, hΦα]
  exact ⟨α, hα, h1, h2⟩

/-- Whenever `doubleDilatationFunctor M₁ M₂` is faithful, it induces an equivalence of
categories `Dilatation (pushforwardCenter M₁ M₂) ≌ Dilatation (M₁.sum M₂)` (`Prop \ref{indu}`
(6)). -/
noncomputable def doubleDilatationEquiv_of_faithful
    (M₁ : Center.{w₁, v, u} C) (M₂ : Center.{w₂, v, u} C)
    (hf : (doubleDilatationFunctor M₁ M₂).Faithful) :
    Dilatation (pushforwardCenter M₁ M₂) ≌ Dilatation (M₁.sum M₂) :=
  have : (doubleDilatationFunctor M₁ M₂).IsEquivalence := {}
  (doubleDilatationFunctor M₁ M₂).asEquivalence

end PropositionIndu

section UnionOfSieves

variable {C : Type u} [Category.{v} C]

theorem sum_withSieves_denoms_eq (M : Center.{w, v, u} C)
    (N' : ∀ i : M.index, Sieve (M.cod i)) :
    (M.sum (M.withSieves N')).denoms = M.denoms := by
  rw [Center.sum_denoms, Center.withSieves_denoms, sup_idem]

/-- Proposition 3.18 (`L836-853`): unique `C`-functor from the union-sieve dilatation to the
sum-center dilatation. -/
theorem prop_union_sieves_existsUnique_alpha (M : Center.{w, v, u} C)
    (N' : ∀ i : M.index, Sieve (M.cod i)) :
    ∃! α : Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i) ⥤
        Dilatation (M.sum (M.withSieves N')),
      Dilatation.theta _ ⋙ α = Dilatation.theta _ := by
  let M'' := M.withSieves fun i ↦ M.sieve i ⊔ N' i; let Msum := M.sum (M.withSieves N')
  let D₁ : CatOverReg.{max u v, u, v, u} C M''.denoms :=
    ⟨Dilatation Msum, Dilatation.theta Msum,
      isRegOver_of_le (Center.le_sum_denoms_left M (M.withSieves N')) (isRegOver_theta Msum)⟩
  have hsup (i : M.index) : (M.sieve i ⊔ N' i).functorPushforward (Dilatation.theta Msum) ≤
      generatedSieveOver ((Dilatation.theta Msum).map (M.denom i)) := by
    rw [Sieve.functorPushforward_union]
    exact sup_le (Dilatation.prop_exc Msum (.inl i)) (Dilatation.prop_exc Msum (.inr i))
  refine prop_uni_existsUnique M'' D₁ ((dilatationExcProp_iff_exists_lift _ _).mpr fun i X n hn ↦
    let ⟨t, ht⟩ := (generatedSieveOver_apply _ _).mp
      (hsup i _ ⟨X, n, 𝟙 _, hn, (Category.id_comp _).symm⟩)
    ⟨t, ht.symm⟩)

/-- Proposition 3.18 (`L836-853`): unique `C`-functor from the sum-center dilatation to the
union-sieve dilatation. -/
theorem prop_union_sieves_existsUnique_alphaPrime (M : Center.{w, v, u} C)
    (N' : ∀ i : M.index, Sieve (M.cod i)) :
    ∃! α' : Dilatation (M.sum (M.withSieves N')) ⥤
        Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i),
      Dilatation.theta _ ⋙ α' = Dilatation.theta _ := by
  let M'' := M.withSieves fun i ↦ M.sieve i ⊔ N' i; let Msum := M.sum (M.withSieves N')
  let D₂ : CatOverReg.{max u v, u, v, u} C Msum.denoms :=
    ⟨Dilatation M'', Dilatation.theta M'',
      isRegOver_of_le (sum_withSieves_denoms_eq M N').le (isRegOver_theta M'')⟩
  refine prop_uni_existsUnique Msum D₂ ((dilatationExcProp_iff_exists_lift _ _).mpr ?_)
  rintro (i | i) X n hn
  · exact ⟨Dilatation.frac M'' i n (Or.inl hn), Dilatation.frac_comp_ofHom M'' i n (Or.inl hn)⟩
  · exact ⟨Dilatation.frac M'' i n (Or.inr hn), Dilatation.frac_comp_ofHom M'' i n (Or.inr hn)⟩

theorem prop_union_sieves_iso (M : Center.{w, v, u} C)
    (N' : ∀ i : M.index, Sieve (M.cod i)) :
    ∃ (α : Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i) ⥤
          Dilatation (M.sum (M.withSieves N')))
      (α' : Dilatation (M.sum (M.withSieves N')) ⥤
          Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i)),
      Dilatation.theta _ ⋙ α = Dilatation.theta _ ∧
        Dilatation.theta _ ⋙ α' = Dilatation.theta _ ∧
        α ⋙ α' = 𝟭 _ ∧ α' ⋙ α = 𝟭 _ := by
  obtain ⟨α, hα, _⟩ := prop_union_sieves_existsUnique_alpha M N'
  obtain ⟨α', hα', _⟩ := prop_union_sieves_existsUnique_alphaPrime M N'
  let M'' := M.withSieves fun i ↦ M.sieve i ⊔ N' i; let Msum := M.sum (M.withSieves N')
  refine ⟨α, α', hα, hα',
    dilatationLift_unique M'' ⟨Dilatation M'', Dilatation.theta M'', isRegOver_theta M''⟩
      (by rw [← Functor.assoc, hα, hα']) (Functor.comp_id _),
    dilatationLift_unique Msum ⟨Dilatation Msum, Dilatation.theta Msum, isRegOver_theta Msum⟩
      (by rw [← Functor.assoc, hα', hα]) (Functor.comp_id _)⟩

/-- Equivalence of categories between `Dilatation (M.sum (M.withSieves N'))` and
`Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i)` (`Prop 3.18`, `L836-853`). -/
noncomputable def equivUnionSieves (M : Center.{w, v, u} C)
    (N' : ∀ i : M.index, Sieve (M.cod i)) :
    Dilatation (M.sum (M.withSieves N')) ≌
      Dilatation (M.withSieves fun i ↦ M.sieve i ⊔ N' i) :=
  let h := (prop_union_sieves_iso M N').choose_spec
  CategoryTheory.Equivalence.mk h.choose (prop_union_sieves_iso M N').choose
    (eqToIso h.choose_spec.2.2.2.symm) (eqToIso h.choose_spec.2.2.1)

end UnionOfSieves

end Papers.arxiv_2305_11303

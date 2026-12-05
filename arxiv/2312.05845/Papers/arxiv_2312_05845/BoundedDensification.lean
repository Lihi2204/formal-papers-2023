module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Papers.arxiv_2312_05845.Densification

import Mathlib.Algebra.Order.Group.Defs

/-!
# Bounded Odd Involutive $\mathrm{FL}_e$-Chains and Bounded Densification (Remark 4.6, Cor. 4.7)

This module formalizes Remark 4.6 (`TOPos`, lines 1946–1963) characterizing bounded
nontrivial odd or even involutive $\mathrm{FL}_e$-chains via their bunch skeletons, proves that
the bounded varieties `iulFpVariety` ($\mathbf{IUL}^{fp}$) and `boundedIdempSymmIulFpVariety` are
densifiable, proves the repaired Corollary 4.7 (`EzaTuTtIDENSIFIABLEchainsBOUNDED`, lines
1965–1986) for nontrivial countable bounded chains, and constructs the counterexample
`cor4_6_counterexample` on the trivial one-element chain showing why `Nontrivial X` is required.

## Main declarations

- `IsBoundedPoset`, `exists_top_iff_exists_bot`, `isBoundedPoset_iff_exists_top`,
  `top_le_of_topLayer`, `botLayer_le_of_topLayer`, `boundedFLeAlgebraOfTopLayer`: boundedness
  characterizations and top-layer `BoundedFLeAlgebra` construction on `ChainCarrier ℬ`.
- `remark4_5_chainCarrier_bounded_iff`, `remark4_5_bounded_iff`: Remark 4.5 (`TOPos`) for
  nontrivial odd or even involutive $\mathrm{FL}_e$-chains.
- `boundedIdempSymmIulFpVariety`, `instIsLatticeVarietyBoundedIdempSymmIulFp`,
  `models_boundedIdempSymmIulFp_of_isIULfpChain`: idempotent-symmetric subvariety of
  $\mathbf{IUL}^{fp}$.
- `isDensifiable_iulFpVariety`, `isDensifiable_boundedIdempSymmIulFpVariety`: densifiability of
  bounded semilinear varieties via gap filling preserving the top layer.
- `exists_countable_bounded_dense_iulFpChain`,
  `exists_countable_bounded_dense_idempSymm_iulFpChain`: repaired Corollary 4.6.
- `punitBoundedFLeAlgebra`, `cor4_6_counterexample`: counterexample to the unamended Corollary 4.6
  when `X` is trivial (`PUnit`).

## Source correspondence

- `IULfp_SSC.tex` (Section 4, lines 1946–1986):
  - Remark 4.6 (`TOPos`, lines 1946–1963).
  - Corollary 4.7 (`EzaTuTtIDENSIFIABLEchainsBOUNDED`, lines 1965–1986).

## Formalization notes

- Corollary 4.7 (`EzaTuTtIDENSIFIABLEchainsBOUNDED`, lines 1965–1973) omits the nontriviality
  hypothesis on $\mathbf{X}$ (in contrast to Proposition 4.1's $|X| = \delta > 1$ and Section 2's
  definition of $\mathbf{IUL}^{fp}$-chains as nontrivial bounded odd involutive
  $\mathrm{FL}_e$-chains). On the trivial one-element algebra `PUnit` (`cor4_6_counterexample`),
  $\bot = \top$, so no top- and bottom-preserving embedding into a dense (hence nontrivial) chain
  exists. Adding `[Nontrivial X]` yields the repaired theorems
  `exists_countable_bounded_dense_iulFpChain` and
  `exists_countable_bounded_dense_idempSymm_iulFpChain`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

open FirstOrder FirstOrder.Language

universe u v w

section BoundedFLeLanguageHelpers

theorem latLe_boundedFLe_iff {M : Type*} [BoundedFLeAlgebra M] [CompatibleBoundedFLe M]
    {x y : M} : latLe BoundedFLeLanguage x y ↔ x ≤ y := by
  change Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.sup ![x, y] = y ↔ x ≤ y
  rw [CompatibleBoundedFLe.funMap_sup, sup_eq_right]

theorem latLt_boundedFLe_iff {M : Type*} [BoundedFLeAlgebra M] [CompatibleBoundedFLe M]
    {x y : M} : latLt BoundedFLeLanguage x y ↔ x < y := by
  change (latLe BoundedFLeLanguage x y ∧ ¬ latLe BoundedFLeLanguage y x) ↔ x < y
  rw [latLe_boundedFLe_iff, latLe_boundedFLe_iff, lt_iff_le_not_ge]

theorem isLatGap_boundedFLe_iff {M : Type*} [BoundedFLeAlgebra M] [CompatibleBoundedFLe M]
    {x y : M} : IsLatGap BoundedFLeLanguage x y ↔ IsGap x y := by
  change (latLt BoundedFLeLanguage x y ∧
      ¬ ∃ z : M, latLt BoundedFLeLanguage x z ∧ latLt BoundedFLeLanguage z y) ↔
    (x < y ∧ ¬ ∃ z : M, x < z ∧ z < y)
  simp only [latLt_boundedFLe_iff]

theorem isLatDenseOrder_boundedFLe_iff {M : Type*} [BoundedFLeAlgebra M]
    [CompatibleBoundedFLe M] :
    IsLatDenseOrder BoundedFLeLanguage M ↔ IsDenseOrder M := by
  change (Nontrivial M ∧ ∀ x y : M, latLt BoundedFLeLanguage x y →
      ∃ z : M, latLt BoundedFLeLanguage x z ∧ latLt BoundedFLeLanguage z y) ↔
    (Nontrivial M ∧ DenselyOrdered M)
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun x y hxy ↦ ?_⟩, fun h x y hxy ↦ ?_⟩
  · obtain ⟨z, hz1, hz2⟩ := h x y (latLt_boundedFLe_iff.mpr hxy)
    exact ⟨z, latLt_boundedFLe_iff.mp hz1, latLt_boundedFLe_iff.mp hz2⟩
  · obtain ⟨z, hz1, hz2⟩ := h.dense x y (latLt_boundedFLe_iff.mp hxy)
    exact ⟨z, latLt_boundedFLe_iff.mpr hz1, latLt_boundedFLe_iff.mpr hz2⟩

end BoundedFLeLanguageHelpers

section Remark4_5

/-- A poset is bounded if it has both a greatest element and a least element. -/
def IsBoundedPoset (X : Type*) [PartialOrder X] : Prop :=
  (∃ t : X, ∀ x : X, x ≤ t) ∧ (∃ b : X, ∀ x : X, b ≤ x)

@[simp, grind =] theorem isBoundedPoset_iff {X : Type*} [PartialOrder X] :
    IsBoundedPoset X ↔ (∃ t : X, ∀ x : X, x ≤ t) ∧ (∃ b : X, ∀ x : X, b ≤ x) := Iff.rfl

theorem isBoundedPoset_of_boundedOrder {X : Type*} [PartialOrder X] [BoundedOrder X] :
    IsBoundedPoset X :=
  ⟨⟨⊤, fun _ ↦ le_top⟩, ⟨⊥, fun _ ↦ bot_le⟩⟩

theorem isBoundedPoset_iff_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) : IsBoundedPoset X ↔ IsBoundedPoset Y := by
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨b, hb⟩⟩
    exact ⟨⟨e t, fun y ↦ by simpa using e.monotone (ht (e.symm y))⟩,
      ⟨e b, fun y ↦ by simpa using e.monotone (hb (e.symm y))⟩⟩
  · rintro ⟨⟨t, ht⟩, ⟨b, hb⟩⟩
    exact ⟨⟨e.symm t, fun x ↦ by simpa using e.symm.monotone (ht (e x))⟩,
      ⟨e.symm b, fun x ↦ by simpa using e.symm.monotone (hb (e x))⟩⟩

/-- In an involutive $\mathrm{FL}_e$-algebra, having a top element is equivalent to having a
bottom element (via `resCompl`). -/
theorem exists_top_iff_exists_bot {X : Type*} [FLeAlgebra X] [IsInvolutiveFLe X] :
    (∃ t : X, ∀ x : X, x ≤ t) ↔ (∃ b : X, ∀ x : X, b ≤ x) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨resCompl t, fun x ↦ ?_⟩
    rw [← resCompl_resCompl x]
    exact resCompl_antitone (ht (resCompl x))
  · rintro ⟨b, hb⟩
    refine ⟨resCompl b, fun x ↦ ?_⟩
    rw [← resCompl_resCompl x]
    exact resCompl_antitone (hb (resCompl x))

/-- In an involutive $\mathrm{FL}_e$-algebra, boundedness is equivalent to existence of a greatest
element. -/
theorem isBoundedPoset_iff_exists_top {X : Type*} [FLeAlgebra X] [IsInvolutiveFLe X] :
    IsBoundedPoset X ↔ ∃ t : X, ∀ x : X, x ≤ t :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, exists_top_iff_exists_bot.mp h⟩⟩

/-- If `top` is greatest in `ℬ.κ`, `top ∈ κ_I`, and `ℬ.G top` is trivial, then `⟨top, .grp 1⟩`
is the greatest element of `ChainCarrier ℬ`. -/
theorem top_le_of_topLayer {ℬ : BunchOfLayerGroups.{u, v}} {top : ℬ.κ}
    (htop : ∀ u : ℬ.κ, u ≤ top) (_htopI : ℬ.part top = .I) (hsub : Subsingleton (ℬ.G top))
    (x : ChainCarrier ℬ) : x ≤ ⟨top, .grp 1⟩ := by
  rcases x with ⟨u, ex⟩
  rw [le_iff_lt_or_eq, ChainCarrier.lt_iff_chainLt, chainLt_def]
  rcases eq_or_lt_of_le (htop u) with rfl | hult
  · have hγ : ex.gamma = (1 : ℬ.G u) := Subsingleton.elim _ _
    cases ex with
    | grp g =>
      have hg : g = 1 := hγ
      subst hg; exact Or.inr rfl
    | dot hu a =>
      refine Or.inl (Or.inr ⟨?_, Or.inr (Or.inl ⟨rfl, trivial, trivial⟩)⟩)
      rw [zeta_max_self_eq_iff, LayerElem.gamma_grp]
      exact hγ
  · refine Or.inl (Or.inr ⟨?_, Or.inl ⟨hult, LayerElem.isGrp_grp _⟩⟩)
    have hmax : max u top = top := max_eq_right hult.le
    rw [zeta_eq_iff_of_max_eq (a := ⟨u, ex⟩) (b := ⟨top, .grp 1⟩) hmax hult.le (le_refl top)]
    exact Subsingleton.elim _ _

/-- If `top` is greatest in `ℬ.κ`, `top ∈ κ_I`, and `ℬ.G top` is trivial, then
`⟨top, .dot htopI 1⟩` is the least element of `ChainCarrier ℬ`. -/
theorem botLayer_le_of_topLayer {ℬ : BunchOfLayerGroups.{u, v}} {top : ℬ.κ}
    (htop : ∀ u : ℬ.κ, u ≤ top) (htopI : ℬ.part top = .I) (hsub : Subsingleton (ℬ.G top))
    (x : ChainCarrier ℬ) : ⟨top, .dot htopI 1⟩ ≤ x := by
  rcases x with ⟨u, ex⟩
  rw [le_iff_lt_or_eq, ChainCarrier.lt_iff_chainLt, chainLt_def]
  rcases eq_or_lt_of_le (htop u) with rfl | hult
  · have hγ : ex.gamma = (1 : ℬ.G u) := Subsingleton.elim _ _
    cases ex with
    | grp g =>
      refine Or.inl (Or.inr ⟨?_, Or.inr (Or.inl ⟨rfl, trivial, trivial⟩)⟩)
      rw [zeta_max_self_eq_iff, LayerElem.gamma_dot, Subgroup.coe_one]
      exact hγ.symm
    | dot hu a =>
      have ha : a = 1 := Subtype.ext hγ
      subst ha; exact Or.inr rfl
  · refine Or.inl (Or.inr ⟨?_, Or.inr (Or.inr ⟨hult, trivial⟩)⟩)
    have hmax : max top u = top := max_eq_left hult.le
    rw [zeta_eq_iff_of_max_eq (a := ⟨top, .dot htopI 1⟩) (b := ⟨u, ex⟩) hmax (le_refl top) hult.le]
    exact Subsingleton.elim _ _

/-- `⟨top, .dot htopI 1⟩ < ⟨top, .grp 1⟩` whenever `top ∈ κ_I`. -/
theorem botLayer_lt_topLayer {ℬ : BunchOfLayerGroups.{u, v}} {top : ℬ.κ}
    (htopI : ℬ.part top = .I) :
    (⟨top, .dot htopI 1⟩ : ChainCarrier ℬ) < ⟨top, .grp 1⟩ := by
  rw [ChainCarrier.lt_same_layer_iff]
  exact Or.inr ⟨rfl, trivial, trivial⟩

/-- Equip `ChainCarrier ℬ` with a `BoundedFLeAlgebra` when `ℬ` has a greatest trivial `κ_I`
layer. -/
@[instance_reducible]
noncomputable def boundedFLeAlgebraOfTopLayer (ℬ : BunchOfLayerGroups.{u, v}) {top : ℬ.κ}
    (htop : ∀ u : ℬ.κ, u ≤ top) (htopI : ℬ.part top = .I) (hsub : Subsingleton (ℬ.G top)) :
    BoundedFLeAlgebra (ChainCarrier ℬ) where
  toFLeAlgebra := instFLeAlgebraChainCarrier ℬ
  top := ⟨top, .grp 1⟩
  bot := ⟨top, .dot htopI 1⟩
  le_top := top_le_of_topLayer htop htopI hsub
  bot_le := botLayer_le_of_topLayer htop htopI hsub

/-- **Remark 4.5 (`TOPos`, bunch form, `IULfp_SSC.tex`, lines 1946–1963)**:
a nontrivial `ChainCarrier ℬ` is bounded if and only if its skeleton `ℬ.κ` has a greatest element
`top` belonging to $\kappa_I$ with trivial layer group `Subsingleton (ℬ.G top)`. -/
theorem remark4_5_chainCarrier_bounded_iff (ℬ : BunchOfLayerGroups.{u, v})
    [hnt : Nontrivial (ChainCarrier ℬ)] :
    IsBoundedPoset (ChainCarrier ℬ) ↔
      ∃ (top : ℬ.κ) (_ : ∀ u : ℬ.κ, u ≤ top) (_ : ℬ.part top = .I),
        Subsingleton (ℬ.G top) := by
  constructor
  · rintro ⟨⟨⟨top, e⟩, htop_x⟩, _⟩
    have htop_sk : ∀ u : ℬ.κ, u ≤ top := by
      intro u
      by_contra hnot
      have htu : top < u := lt_of_not_ge hnot
      let y : ChainCarrier ℬ := ⟨u, .grp (ℬ.tr htu.le e.gamma)⟩
      have hxy : (⟨top, e⟩ : ChainCarrier ℬ) < y := by
        rw [ChainCarrier.lt_iff_chainLt, chainLt_def]
        refine Or.inr ⟨?_, Or.inl ⟨htu, LayerElem.isGrp_grp _⟩⟩
        have hmax : max top u = u := max_eq_right htu.le
        rw [zeta_eq_iff_of_max_eq (a := ⟨top, e⟩) (b := y) hmax htu.le (le_refl u)]
        simp [y, zeta_def]
      exact not_lt_of_ge (htop_x y) hxy
    have hsub : Subsingleton (ℬ.G top) := by
      refine ⟨fun g₁ g₂ ↦ ?_⟩
      by_contra hne
      have hex_pos : ∃ g : ℬ.G top, (1 : ℬ.G top) < g := by
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact ⟨g₁⁻¹ * g₂, by simpa using (mul_lt_mul_iff_left (g₁⁻¹)).mpr h12⟩
        · exact ⟨g₂⁻¹ * g₁, by simpa using (mul_lt_mul_iff_left (g₂⁻¹)).mpr h21⟩
      obtain ⟨g, hg⟩ := hex_pos
      have hlt_g : e.gamma < e.gamma * g := by
        simpa using (mul_lt_mul_iff_left e.gamma).mpr hg
      have hlt_x : (⟨top, e⟩ : ChainCarrier ℬ) < ⟨top, .grp (e.gamma * g)⟩ := by
        rw [ChainCarrier.lt_same_layer_iff]
        exact Or.inl hlt_g
      exact not_lt_of_ge (htop_x _) hlt_x
    have hpart : ℬ.part top = .I := by
      rcases hp : ℬ.part top with _ | _ | _
      · have hbot_eq : top = ⊥ := ℬ.kappaO_sub_bot hp
        have hsub_all : Subsingleton (ChainCarrier ℬ) := by
          refine ⟨fun ⟨u, ex⟩ ⟨v, ey⟩ ↦ ?_⟩
          have hu : u = ⊥ := le_antisymm (htop_sk u |>.trans_eq hbot_eq) bot_le
          have hv : v = ⊥ := le_antisymm (htop_sk v |>.trans_eq hbot_eq) bot_le
          subst hu hv
          have hp0 : ℬ.part ⊥ = .o := hbot_eq ▸ hp
          cases ex with
          | dot hx _ => rw [hp0] at hx; cases hx
          | grp gx =>
            cases ey with
            | dot hy _ => rw [hp0] at hy; cases hy
            | grp gy =>
              have hgx : gx = gy :=
                @Subsingleton.elim (ℬ.G ⊥) (hbot_eq ▸ hsub) gx gy
              subst hgx; rfl
        exact False.elim (let ⟨a, b, hab⟩ := hnt; hab (hsub_all.elim a b))
      · exact False.elim ((ℬ.discrete_of_kappaJ hp 1).1.ne (hsub.elim _ _))
      · rfl
    exact ⟨top, htop_sk, hpart, hsub⟩
  · rintro ⟨top, htop_sk, hpart, hsub⟩
    exact ⟨⟨⟨top, .grp 1⟩, top_le_of_topLayer htop_sk hpart hsub⟩,
      ⟨⟨top, .dot hpart 1⟩, botLayer_le_of_topLayer htop_sk hpart hsub⟩⟩

/-- **Remark 4.5 (`TOPos`, `IULfp_SSC.tex`, lines 1946–1963)**: a nontrivial odd or even
involutive $\mathrm{FL}_e$-chain `X` is bounded iff its associated bunch skeleton has a greatest
element lying in $\kappa_I$ whose layer group is trivial. -/
theorem remark4_5_bounded_iff {X : Type*} [FLeAlgebra X] [IsInvolutiveFLe X] [IsLinearFLe X]
    [Nontrivial X] (hoe : IsOddOrEvenFLe X) :
    IsBoundedPoset X ↔
      ∃ (top : (chainToBunch X hoe).κ) (_ : ∀ u : (chainToBunch X hoe).κ, u ≤ top)
        (_ : (chainToBunch X hoe).part top = .I), Subsingleton ((chainToBunch X hoe).G top) := by
  let eIso := fleIsoChainToBunch X hoe
  have _ : Nontrivial (ChainCarrier (chainToBunch X hoe)) := eIso.toEquiv.symm.injective.nontrivial
  exact (isBoundedPoset_iff_of_orderIso eIso.symm.toOrderIso).trans
    (remark4_5_chainCarrier_bounded_iff (chainToBunch X hoe))

end Remark4_5

section BoundedDensificationCor4_6

/-- The idempotent-symmetric subvariety of $\mathbf{IUL}^{fp}$. -/
def boundedIdempSymmIulFpVariety : BoundedFLeLanguage.Variety :=
  ⟨insert (liftFLeEquation idempSymmEquation) iulFpVariety.equations⟩

/-- Definitional equality for `boundedIdempSymmIulFpVariety`. -/
theorem boundedIdempSymmIulFpVariety_def :
    boundedIdempSymmIulFpVariety =
      ⟨insert (liftFLeEquation idempSymmEquation) iulFpVariety.equations⟩ := rfl

/-- `boundedIdempSymmIulFpVariety` is a lattice variety. -/
instance instIsLatticeVarietyBoundedIdempSymmIulFp :
    IsLatticeVariety boundedIdempSymmIulFpVariety where
  models_lattice i M :=
    (instIsLatticeVarietyIulFp.models_lattice i)
      (M.subtheoryModel (Set.image_mono (Set.subset_insert _ _)))

/-- Every $\mathbf{IUL}^{fp}$-chain that is `IsIdempSymmetric` models
`boundedIdempSymmIulFpVariety`. -/
theorem models_boundedIdempSymmIulFp_of_isIULfpChain {M : Type*} [BoundedFLeAlgebra M]
    [CompatibleBoundedFLe M] (hM : IsIULfpChain M) (hsymm : IsIdempSymmetric M) :
    boundedIdempSymmIulFpVariety.Models M := by
  let _ := compatibleFLeOfCompatibleBoundedFLe M
  have _ : IsInvolutiveFLe M := hM.2.1
  have _ : IsOddFLe M := hM.2.2.1
  have _ : IsLinearFLe M := hM.2.2.2
  have hsl : semilinearOddInvolutiveFLeVariety.Models M := models_semilinear_of_isLinear
  intro e he
  rcases he with rfl | he
  · simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using (idempSymm_eq_iff_isIdempSymmetric hsl).mpr hsymm
  · exact models_iulFpVariety_of_isIULfpChain hM e he

private lemma gap_fill_bounded_odd_chain_base
    {X : Type w} [BoundedFLeAlgebra X] [IsInvolutiveFLe X] [IsOddFLe X] [IsLinearFLe X]
    {x₁ x₂ : X} (hgap : IsGap x₁ x₂) :
    ∃ (Y : Type w) (instY : BoundedFLeAlgebra Y)
      (ι : @BoundedFLeEmbedding X Y _ instY) (z : Y),
      @IsIULfpChain Y instY ∧ (@IsIdempSymmetric X _ → @IsIdempSymmetric Y instY.toFLeAlgebra) ∧
      @LT.lt Y instY.toLT (ι x₁) z ∧ @LT.lt Y instY.toLT z (ι x₂) := by
  have hntX : Nontrivial X := ⟨⟨x₁, x₂, hgap.1.ne⟩⟩
  let hoeX : IsOddOrEvenFLe X := Or.inl inferInstance
  let ℬ : BunchOfLayerGroups.{w, w} := chainToBunch X hoeX
  let eIso := fleIsoChainToBunch X hoeX
  have _ : Nontrivial (ChainCarrier ℬ) := eIso.toEquiv.symm.injective.nontrivial
  have hbd_ℬ : IsBoundedPoset (ChainCarrier ℬ) :=
    (isBoundedPoset_iff_of_orderIso eIso.symm.toOrderIso).mp isBoundedPoset_of_boundedOrder
  obtain ⟨top, htop, htopI, hsub⟩ := (remark4_5_chainCarrier_bounded_iff ℬ).mp hbd_ℬ
  have hgap_ℬ : IsGap (eIso.symm x₁) (eIso.symm x₂) := by
    refine ⟨eIso.symm.toOrderIso.strictMono hgap.1, fun ⟨c, hc1, hc2⟩ ↦ ?_⟩
    have h1 : x₁ < eIso c := by
      have hc1' := eIso.toOrderIso.strictMono hc1
      rwa [show eIso.toOrderIso (eIso.symm x₁) = x₁ from eIso.toEquiv.apply_symm_apply x₁] at hc1'
    have h2 : eIso c < x₂ := by
      have hc2' := eIso.toOrderIso.strictMono hc2
      rwa [show eIso.toOrderIso (eIso.symm x₂) = x₂ from eIso.toEquiv.apply_symm_apply x₂] at hc2'
    exact hgap.2 ⟨eIso c, h1, h2⟩
  have hodd_ℬ : ℬ.part ⊥ = .o :=
    isOddFLe_chainCarrier_iff.mp
      ((isOddFLe_iff_of_fleEmbedding eIso.toFLeEmbedding).mpr inferInstance)
  obtain ⟨ℬ', ext, z, hodd', hnoJ, hxz, hzy, htop_pres⟩ :=
    gap_fill_chainCarrier ℬ hodd_ℬ hgap_ℬ
  let top' : ℬ'.κ := ext.skEmbed top
  have htop' : ∀ w : ℬ'.κ, w ≤ top' := htop_pres top htop htopI hsub
  have htop'I : ℬ'.part top' = .I := (ext.map_part top).trans htopI
  have hsub' : Subsingleton (ℬ'.G top') := (ext.layerIso top).symm.toEquiv.injective.subsingleton
  let instBnd' : BoundedFLeAlgebra (ChainCarrier ℬ') :=
    boundedFLeAlgebraOfTopLayer ℬ' htop' htop'I hsub'
  have he_top : eIso.symm ⊤ = ⟨top, .grp 1⟩ := by
    refine le_antisymm (top_le_of_topLayer htop htopI hsub _) ?_
    have hle := eIso.symm.toOrderIso.monotone (le_top : eIso ⟨top, .grp 1⟩ ≤ ⊤)
    change eIso.symm (eIso ⟨top, .grp 1⟩) ≤ eIso.symm ⊤ at hle
    rwa [eIso.symm_apply_apply] at hle
  have he_bot : eIso.symm ⊥ = ⟨top, .dot htopI 1⟩ := by
    refine le_antisymm ?_ (botLayer_le_of_topLayer htop htopI hsub _)
    have hle := eIso.symm.toOrderIso.monotone (bot_le : (⊥ : X) ≤ eIso ⟨top, .dot htopI 1⟩)
    change eIso.symm ⊥ ≤ eIso.symm (eIso ⟨top, .dot htopI 1⟩) at hle
    rwa [eIso.symm_apply_apply] at hle
  let ιF : FLeEmbedding X (ChainCarrier ℬ') :=
    ext.toFLeEmbedding.comp eIso.symm.toFLeEmbedding
  let ιB : @BoundedFLeEmbedding X (ChainCarrier ℬ') _ instBnd' :=
    { toFLeEmbedding := ιF
      map_bot' := by
        change ext.toFLeEmbedding (eIso.symm ⊥) = ⟨top', .dot htop'I 1⟩
        rw [he_bot, ext.toFLeEmbedding_apply_dot]
        congr 1
        exact LayerElem.ext_iff.mpr ⟨by simp, by simp⟩
      map_top' := by
        change ext.toFLeEmbedding (eIso.symm ⊤) = ⟨top', .grp 1⟩
        rw [he_top, ext.toFLeEmbedding_apply_grp]
        congr 1
        exact LayerElem.ext_iff.mpr ⟨by simp, by simp⟩ }
  have hodd_Y : IsOddFLe (ChainCarrier ℬ') := isOddFLe_chainCarrier_iff.mpr hodd'
  have hnt_Y : Nontrivial (ChainCarrier ℬ') := ⟨⟨_, _, (botLayer_lt_topLayer htop'I).ne⟩⟩
  refine ⟨ChainCarrier ℬ', instBnd', ιB, z,
    ⟨hnt_Y, inferInstance, hodd_Y, inferInstance⟩, fun hsymmX ↦ ?_, hxz, hzy⟩
  have hsymm_ℬ : IsIdempSymmetric (ChainCarrier ℬ) :=
    (isIdempSymmetric_iff_of_fleIso eIso).mpr hsymmX
  rw [isIdempSymmetric_chainCarrier_iff] at hsymm_ℬ ⊢
  exact hnoJ hsymm_ℬ

/-- $\mathbf{IUL}^{fp}$ (`iulFpVariety`) is densifiable. -/
theorem isDensifiable_iulFpVariety : IsDensifiable.{0, w} iulFpVariety := by
  intro X _ hX x₁ x₂ hgap
  have hbdX : boundedOddInvolutiveFLeVariety.Models X :=
    fun e he ↦ hX.1 e (Set.mem_insert_of_mem _ he)
  let _ := boundedFLeAlgebraOfModels X hbdX
  let _ := compatibleBoundedFLeOfModels X hbdX
  let _ := @compatibleFLeOfCompatibleBoundedFLe X _ _
  have hoddX : oddInvolutiveFLeVariety.Models X := fun e he ↦ by
    have h1 := hbdX (liftFLeEquation e)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ he)))
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  have hi_ho := mem_oddInvolutiveFLeVariety_iff.mp hoddX
  have _ : IsInvolutiveFLe X := hi_ho.1
  have _ : IsOddFLe X := hi_ho.2
  have _ : IsLinearFLe X := ⟨fun a b ↦ by simpa [latLe_boundedFLe_iff] using hX.2 a b⟩
  obtain ⟨Y, instY, ιB, z, hY_iul, _, h1, h2⟩ :=
    gap_fill_bounded_odd_chain_base (isLatGap_boundedFLe_iff.mp hgap)
  let _ := instY
  let _ := compatibleBoundedFLeOfBoundedFLeAlgebra Y
  refine ⟨Y, inferInstance, langEmbeddingOfBoundedFLeEmbedding ιB, z,
    ⟨models_iulFpVariety_of_isIULfpChain hY_iul, fun a b ↦ ?_⟩,
    latLt_boundedFLe_iff.mpr h1, latLt_boundedFLe_iff.mpr h2⟩
  have _ : IsLinearFLe Y := hY_iul.2.2.2
  simpa [latLe_boundedFLe_iff] using linearFLe_le_total a b

/-- `boundedIdempSymmIulFpVariety` is densifiable. -/
theorem isDensifiable_boundedIdempSymmIulFpVariety :
    IsDensifiable.{0, w} boundedIdempSymmIulFpVariety := by
  intro X _ hX x₁ x₂ hgap
  have hiulX : iulFpVariety.Models X := fun e he ↦ hX.1 e (Set.mem_insert_of_mem _ he)
  have hbdX : boundedOddInvolutiveFLeVariety.Models X :=
    fun e he ↦ hiulX e (Set.mem_insert_of_mem _ he)
  let _ := boundedFLeAlgebraOfModels X hbdX
  let _ := compatibleBoundedFLeOfModels X hbdX
  let _ := @compatibleFLeOfCompatibleBoundedFLe X _ _
  have hoddX : oddInvolutiveFLeVariety.Models X := fun e he ↦ by
    have h1 := hbdX (liftFLeEquation e)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ he)))
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  have hi_ho := mem_oddInvolutiveFLeVariety_iff.mp hoddX
  have _ : IsInvolutiveFLe X := hi_ho.1
  have _ : IsOddFLe X := hi_ho.2
  have _ : IsLinearFLe X := ⟨fun a b ↦ by simpa [latLe_boundedFLe_iff] using hX.2 a b⟩
  have hslX : semilinearOddInvolutiveFLeVariety.Models X := models_semilinear_of_isLinear
  have hsymmX : IsIdempSymmetric X := by
    refine (idempSymm_eq_iff_isIdempSymmetric hslX).mp ?_
    have h1 := hX.1 (liftFLeEquation idempSymmEquation) (Set.mem_insert _ _)
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  obtain ⟨Y, instY, ιB, z, hY_iul, hsymm_imp, h1, h2⟩ :=
    gap_fill_bounded_odd_chain_base (isLatGap_boundedFLe_iff.mp hgap)
  let _ := instY
  let _ := compatibleBoundedFLeOfBoundedFLeAlgebra Y
  refine ⟨Y, inferInstance, langEmbeddingOfBoundedFLeEmbedding ιB, z,
    ⟨models_boundedIdempSymmIulFp_of_isIULfpChain hY_iul (hsymm_imp hsymmX), fun a b ↦ ?_⟩,
    latLt_boundedFLe_iff.mpr h1, latLt_boundedFLe_iff.mpr h2⟩
  have _ : IsLinearFLe Y := hY_iul.2.2.2
  simpa [latLe_boundedFLe_iff] using linearFLe_le_total a b

/-- **Repaired Corollary 4.6, first half (`EzaTuTtIDENSIFIABLEchainsBOUNDED`, lines 1965–1986)**:
every nontrivial countable bounded chain in $\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0}}$ embeds
(preserving `⊥` and `⊤`) into a countable bounded dense $\mathbf{IUL}^{fp}$-chain. -/
theorem exists_countable_bounded_dense_iulFpChain
    {X : Type w} [BoundedFLeAlgebra X] (hX : IsIULfpChain X) [Countable X] :
    ∃ (Y : Type w) (instY : BoundedFLeAlgebra Y) (_ : @BoundedFLeEmbedding X Y _ instY),
      @IsIULfpChain Y instY ∧ IsDenseOrder Y ∧ Countable Y := by
  let _ := compatibleBoundedFLeOfBoundedFLeAlgebra X
  have _ : Nontrivial X := hX.1
  have hmod : iulFpVariety.Models X := models_iulFpVariety_of_isIULfpChain hX
  have hXc : IsChainModel iulFpVariety X := ⟨hmod, fun a b ↦ by
    have _ : IsLinearFLe X := hX.2.2.2
    simpa [latLe_boundedFLe_iff] using linearFLe_le_total a b⟩
  obtain ⟨Y, _, e, hYc, hYd, hYcnt⟩ := exists_countable_dense_chain_of_countable_densifiable
    iulFpVariety isDensifiable_iulFpVariety hXc hX.1
  have hbdY : boundedOddInvolutiveFLeVariety.Models Y :=
    fun eq heq ↦ hYc.1 eq (Set.mem_insert_of_mem _ heq)
  let instY := boundedFLeAlgebraOfModels Y hbdY
  let _ := compatibleBoundedFLeOfModels Y hbdY
  let _ := @compatibleFLeOfCompatibleBoundedFLe Y instY _
  have hoddY : oddInvolutiveFLeVariety.Models Y := fun eq heq ↦ by
    have h1 := hbdY (liftFLeEquation eq)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ heq)))
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  have hi_ho := mem_oddInvolutiveFLeVariety_iff.mp hoddY
  have _ : IsLinearFLe Y := ⟨fun a b ↦ by simpa [latLe_boundedFLe_iff] using hYc.2 a b⟩
  have hYd' : IsDenseOrder Y := isLatDenseOrder_boundedFLe_iff.mp hYd
  exact ⟨Y, instY, boundedFLeEmbeddingOfLangEmbedding e, ⟨hYd'.1, hi_ho.1, hi_ho.2, inferInstance⟩,
    hYd', hYcnt⟩

/-- **Repaired Corollary 4.6, second half (`EzaTuTtIDENSIFIABLEchainsBOUNDED`)**:
every nontrivial countable bounded chain in
$\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$ embeds (preserving `⊥` and `⊤`)
into a countable bounded dense chain in
$\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$. -/
theorem exists_countable_bounded_dense_idempSymm_iulFpChain
    {X : Type w} [BoundedFLeAlgebra X] (hX : IsIULfpChain X) (hsymm : IsIdempSymmetric X)
    [Countable X] :
    ∃ (Y : Type w) (instY : BoundedFLeAlgebra Y) (_ : @BoundedFLeEmbedding X Y _ instY),
      @IsIULfpChain Y instY ∧ @IsIdempSymmetric Y instY.toFLeAlgebra ∧
      IsDenseOrder Y ∧ Countable Y := by
  let _ := compatibleBoundedFLeOfBoundedFLeAlgebra X
  have _ : Nontrivial X := hX.1
  have hmod : boundedIdempSymmIulFpVariety.Models X :=
    models_boundedIdempSymmIulFp_of_isIULfpChain hX hsymm
  have hXc : IsChainModel boundedIdempSymmIulFpVariety X := ⟨hmod, fun a b ↦ by
    have _ : IsLinearFLe X := hX.2.2.2
    simpa [latLe_boundedFLe_iff] using linearFLe_le_total a b⟩
  obtain ⟨Y, _, e, hYc, hYd, hYcnt⟩ := exists_countable_dense_chain_of_countable_densifiable
    boundedIdempSymmIulFpVariety isDensifiable_boundedIdempSymmIulFpVariety hXc hX.1
  have hiulY : iulFpVariety.Models Y := fun eq heq ↦ hYc.1 eq (Set.mem_insert_of_mem _ heq)
  have hbdY : boundedOddInvolutiveFLeVariety.Models Y :=
    fun eq heq ↦ hiulY eq (Set.mem_insert_of_mem _ heq)
  let instY := boundedFLeAlgebraOfModels Y hbdY
  let _ := compatibleBoundedFLeOfModels Y hbdY
  let _ := @compatibleFLeOfCompatibleBoundedFLe Y instY _
  have hoddY : oddInvolutiveFLeVariety.Models Y := fun eq heq ↦ by
    have h1 := hbdY (liftFLeEquation eq)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ heq)))
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  have hi_ho := mem_oddInvolutiveFLeVariety_iff.mp hoddY
  have _ : IsInvolutiveFLe Y := hi_ho.1
  have _ : IsOddFLe Y := hi_ho.2
  have _ : IsLinearFLe Y := ⟨fun a b ↦ by simpa [latLe_boundedFLe_iff] using hYc.2 a b⟩
  have hslY : semilinearOddInvolutiveFLeVariety.Models Y := models_semilinear_of_isLinear
  have hsymmY : IsIdempSymmetric Y := by
    refine (idempSymm_eq_iff_isIdempSymmetric hslY).mp ?_
    have h1 := hYc.1 (liftFLeEquation idempSymmEquation) (Set.mem_insert _ _)
    simpa [liftFLeEquation_def, BoundedFLeTerm.ofFLe_def, satisfiesEquation_iff,
      LHom.realize_onTerm] using h1
  have hYd' : IsDenseOrder Y := isLatDenseOrder_boundedFLe_iff.mp hYd
  exact ⟨Y, instY, boundedFLeEmbeddingOfLangEmbedding e, ⟨hYd'.1, hi_ho.1, hi_ho.2, inferInstance⟩,
    hsymmY, hYd', hYcnt⟩

/-- Canonical `BoundedFLeAlgebra` structure on the trivial one-element chain `PUnit`. -/
@[instance_reducible]
def punitBoundedFLeAlgebra : BoundedFLeAlgebra PUnit.{w + 1} where
  sup _ _ := .unit
  inf _ _ := .unit
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := ⟨fun h ↦ False.elim h, fun ⟨_, h⟩ ↦ h trivial⟩
  le_antisymm _ _ _ _ := rfl
  le_sup_left _ _ := trivial
  le_sup_right _ _ := trivial
  sup_le _ _ _ _ _ := trivial
  inf_le_left _ _ := trivial
  inf_le_right _ _ := trivial
  le_inf _ _ _ _ _ := trivial
  mul _ _ := .unit
  mul_assoc _ _ _ := rfl
  one := .unit
  one_mul _ := rfl
  mul_one _ := rfl
  mul_comm _ _ := rfl
  himp _ _ := .unit
  mul_le_iff_le_himp := Iff.rfl
  falsum := .unit
  top := .unit
  bot := .unit
  le_top _ := trivial
  bot_le _ := trivial

/-- **Corollary 4.6 Counterexample (`IULfp_SSC.tex`, lines 1965–1973)**:
the trivial one-element algebra `PUnit` is countable, bounded, and belongs to
$\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}} \subseteq
\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0}}$, yet admits no `⊥`- and `⊤`-preserving
$\mathrm{FL}_e$-embedding into any dense (hence nontrivial) bounded chain. -/
theorem cor4_6_counterexample :
    Countable PUnit.{w + 1} ∧
      @IsInvolutiveFLe PUnit.{w + 1} punitBoundedFLeAlgebra.toFLeAlgebra ∧
      @IsOddFLe PUnit.{w + 1} punitBoundedFLeAlgebra.toFLeAlgebra ∧
      @IsLinearFLe PUnit.{w + 1} punitBoundedFLeAlgebra.toCommResiduatedLattice ∧
      @IsIdempSymmetric PUnit.{w + 1} punitBoundedFLeAlgebra.toFLeAlgebra ∧
      ¬ ∃ (Y : Type w) (instY : BoundedFLeAlgebra Y)
        (_ : @BoundedFLeEmbedding PUnit.{w + 1} Y punitBoundedFLeAlgebra instY),
        @IsInvolutiveFLe Y instY.toFLeAlgebra ∧
        @IsOddFLe Y instY.toFLeAlgebra ∧
        @IsLinearFLe Y instY.toCommResiduatedLattice ∧
        IsDenseOrder Y := by
  let _ := punitBoundedFLeAlgebra.{w}
  refine ⟨inferInstance, ⟨fun _ ↦ rfl⟩, ⟨rfl⟩, ⟨fun _ _ ↦ Or.inl trivial⟩,
    fun _ _ ↦ rfl, ?_⟩
  rintro ⟨Y, instY, ι, _, _, _, hnt, _⟩
  have hbot_top : (⊥ : Y) = ⊤ := by
    calc (⊥ : Y) = ι (⊥ : PUnit.{w + 1}) := ι.map_bot.symm
      _ = ι (⊤ : PUnit.{w + 1}) := rfl
      _ = ⊤ := ι.map_top
  obtain ⟨a, b, hab⟩ := hnt
  have ha : a = ⊥ := le_antisymm (le_top.trans_eq hbot_top.symm) bot_le
  have hb : b = ⊥ := le_antisymm (le_top.trans_eq hbot_top.symm) bot_le
  exact hab (ha.trans hb.symm)

end BoundedDensificationCor4_6

end Papers.arxiv_2312_05845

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

public import Mathlib.Algebra.Group.PUnit
public import Papers.arxiv_2312_05845.BoundedDensification

import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Strong Standard Completeness of $\mathbf{IUL}^{fp}$ and $\mathfrak{I}^{\mathfrak{sl}}_0$

This module formalizes the Cantor isomorphism and Dedekind–MacNeille completion step onto
`unitInterval` (`[0, 1]`) and Theorem 4.7 (`IULfp_SSC.tex`, lines 1990–2006) establishing strong
standard completeness of Involutive Uninorm Logic with Fixed Point ($\mathbf{IUL}^{fp}$,
`iulFpVariety`) as well as the literal unbounded variety `semilinearOddInvolutiveFLeVariety`
($\mathfrak{I}^{\mathfrak{sl}}_0$) from Section 4 of Sándor Jenei, *"Densification in classes of
involutive commutative residuated lattices"* (`arXiv:2312.05845`).

## Main declarations

- `IsStandardIULfpChain`, `standardBoundedFLeStructure`, `standardFLeStructure`: predicate
  asserting that a `BoundedFLeAlgebra unitInterval` reuses the canonical real `[0, 1]` lattice and
  `0, 1` bounds while forming an $\mathbf{IUL}^{fp}$-chain, plus induced language structures.
- `exists_standard_unitInterval_embedding_of_countable`: every nontrivial countable bounded odd
  involutive $\mathrm{FL}_e$-chain embeds (preserving `⊥` and `⊤`) into a standard
  `unitInterval` $\mathbf{IUL}^{fp}$-chain whose monoidal product satisfies the supremum formula
  over $\mathbb{Q} \cap [0, 1]$ (`IULfp_SSC.tex`, lines 1995–2005).
- `strong_standard_completeness_iulFp_iff`, `strong_standard_completeness_iulFp`,
  `strong_standard_completeness_iulFp_logic_iff`: Theorem 4.7 (strong standard completeness of
  $\mathbf{IUL}^{fp}$ for countable equational and logical theories, matching Section 1, lines
  386–389, and Section 4, lines 1990–2006).
- `addTopLayerBunch`, `exists_standard_unitInterval_fleEmbedding_of_countable`,
  `strong_standard_completeness_semilinearOddInvolutiveFLe_iff`: top-layer compactification
  using `WithTop`, embedding any countable chain in $\mathfrak{I}^{\mathfrak{c}}_0$ into a
  standard `[0, 1]` chain and strong standard completeness of $\mathfrak{I}^{\mathfrak{sl}}_0$.
- `exists_standardIULfpChain`: non-vacuity witness on `unitInterval`.

## Source correspondence

- `IULfp_SSC.tex`:
  - Definition of strong standard completeness (Section 1, lines 386–389; Section 2, lines
    557–565).
  - Theorem 4.7 (`lines 1990–2006`): Cantor back-and-forth isomorphism to $\mathbb{Q} \cap [0, 1]$,
    Dedekind–MacNeille extension onto $[0, 1]$ with supremum formula, and strong standard
    completeness via Birkhoff subdirect decomposition into countable chains.

## Formalization notes

None in Theorem 4.7 (note that line 1991 names $\mathfrak{I}^{\mathfrak{sl}}_0$ in the first
sentence before clarifying *"That is, Involutive Uninorm Logic with Fixed Point"* in line 1992; both
`iulFpVariety` and `semilinearOddInvolutiveFLeVariety` are proved strongly standard complete here).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

open FirstOrder FirstOrder.Language

universe u v w

section CantorAndStandardEmbedding

private lemma isDenseOrder_Ioo_of_bounded {Y : Type*} [LinearOrder Y] [BoundedOrder Y]
    [Nontrivial Y] [DenselyOrdered Y] :
    Nonempty (Set.Ioo (⊥ : Y) ⊤) ∧ NoMinOrder (Set.Ioo (⊥ : Y) ⊤) ∧
      NoMaxOrder (Set.Ioo (⊥ : Y) ⊤) := by
  refine ⟨?_, ⟨fun x ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨z, hz1, hz2⟩ := exists_between (bot_lt_top : (⊥ : Y) < ⊤)
    exact ⟨⟨z, hz1, hz2⟩⟩
  · obtain ⟨z, hz1, hz2⟩ := exists_between x.2.1
    exact ⟨⟨z, hz1, hz2.trans x.2.2⟩, hz2⟩
  · obtain ⟨z, hz1, hz2⟩ := exists_between x.2.2
    exact ⟨⟨z, x.2.1.trans hz1, hz2⟩, hz1⟩

private def ratIccIooOrderIso : Set.Ioo (⊥ : Set.Icc (0 : ℚ) 1) ⊤ ≃o Set.Ioo (0 : ℚ) 1 where
  toFun x := ⟨x.1.1, x.2.1, x.2.2⟩
  invFun y := ⟨⟨y.1, y.2.1.le, y.2.2.le⟩, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A `BoundedFLeAlgebra unitInterval` structure is a standard $\mathbf{IUL}^{fp}$-chain if its
lattice order and bottom/top bounds coincide with the standard real unit interval `[0, 1]` and it
satisfies `IsIULfpChain`. -/
def IsStandardIULfpChain (instU : BoundedFLeAlgebra unitInterval) : Prop :=
  instU.toLattice = (inferInstance : Lattice unitInterval) ∧
    instU.toBot = (inferInstance : Bot unitInterval) ∧
    instU.toTop = (inferInstance : Top unitInterval) ∧
    @IsIULfpChain unitInterval instU

/-- Definitional unfolding of `IsStandardIULfpChain`. -/
theorem isStandardIULfpChain_def (instU : BoundedFLeAlgebra unitInterval) :
    IsStandardIULfpChain instU =
      (instU.toLattice = (inferInstance : Lattice unitInterval) ∧
        instU.toBot = (inferInstance : Bot unitInterval) ∧
        instU.toTop = (inferInstance : Top unitInterval) ∧
        @IsIULfpChain unitInterval instU) := rfl

/-- Characterization of `IsStandardIULfpChain`. -/
@[simp, grind =] theorem isStandardIULfpChain_iff (instU : BoundedFLeAlgebra unitInterval) :
    IsStandardIULfpChain instU ↔
      instU.toLattice = (inferInstance : Lattice unitInterval) ∧
        instU.toBot = (inferInstance : Bot unitInterval) ∧
        instU.toTop = (inferInstance : Top unitInterval) ∧
        @IsIULfpChain unitInterval instU := Iff.rfl

/-- Order equivalence between `instU.toLE` and the standard `[0, 1]` order under
`IsStandardIULfpChain instU`. -/
theorem isStandardIULfpChain_le_iff {instU : BoundedFLeAlgebra unitInterval}
    (hU : IsStandardIULfpChain instU) {x y : unitInterval} :
    @LE.le unitInterval instU.toLE x y ↔ x ≤ y := by
  rw [hU.1]

/-- In any standard $\mathbf{IUL}^{fp}$-chain on `[0, 1]`, the algebraic neutral element `t`
satisfies `⊥ < t < ⊤`. -/
theorem bot_lt_one_lt_top_of_isStandardIULfpChain {instU : BoundedFLeAlgebra unitInterval}
    (hU : IsStandardIULfpChain instU) :
    (⊥ : unitInterval) < (@One.one unitInterval instU.toOne) ∧
      (@One.one unitInterval instU.toOne) < (⊤ : unitInterval) := by
  have hbot : (@Bot.bot unitInterval instU.toBot) = (⊥ : unitInterval) :=
    congrArg (fun (b : Bot unitInterval) ↦ @Bot.bot unitInterval b) hU.2.1
  have htop : (@Top.top unitInterval instU.toTop) = (⊤ : unitInterval) :=
    congrArg (fun (t : Top unitInterval) ↦ @Top.top unitInterval t) hU.2.2.1
  have hne : (⊥ : unitInterval) < (⊤ : unitInterval) := bot_lt_top
  have hne_top : (@One.one unitInterval instU.toOne) ≠ (⊤ : unitInterval) := by
    intro h
    have h1 : (@One.one unitInterval instU.toOne) = (@Top.top unitInterval instU.toTop) :=
      h.trans htop.symm
    let _ := instU
    have hbot_eq : (@Bot.bot unitInterval instU.toBot) = (@Top.top unitInterval instU.toTop) := by
      calc (@Bot.bot unitInterval instU.toBot)
          = resCompl (@Top.top unitInterval instU.toTop) :=
              (@resCompl_top unitInterval _ hU.2.2.2.2.1).symm
        _ = resCompl (@One.one unitInterval instU.toOne) := by rw [← h1]
        _ = (@One.one unitInterval instU.toOne) := (@resCompl_one unitInterval _ hU.2.2.2.2.2.1)
        _ = (@Top.top unitInterval instU.toTop) := h1
    rw [hbot, htop] at hbot_eq
    exact hne.ne hbot_eq
  have hne_bot : (@One.one unitInterval instU.toOne) ≠ (⊥ : unitInterval) := by
    intro h
    have h1 : (@One.one unitInterval instU.toOne) = (@Bot.bot unitInterval instU.toBot) :=
      h.trans hbot.symm
    let _ := instU
    have htop_eq : (@Top.top unitInterval instU.toTop) = (@Bot.bot unitInterval instU.toBot) := by
      calc (@Top.top unitInterval instU.toTop)
          = resCompl (@Bot.bot unitInterval instU.toBot) :=
              (@resCompl_bot unitInterval _ hU.2.2.2.2.1).symm
        _ = resCompl (@One.one unitInterval instU.toOne) := by rw [← h1]
        _ = (@One.one unitInterval instU.toOne) := (@resCompl_one unitInterval _ hU.2.2.2.2.2.1)
        _ = (@Bot.bot unitInterval instU.toBot) := h1
    rw [hbot, htop] at htop_eq
    exact hne.ne htop_eq.symm
  exact ⟨lt_of_le_of_ne bot_le hne_bot.symm, lt_of_le_of_ne le_top hne_top⟩

/-- Canonical `BoundedFLeLanguage.Structure` on `unitInterval` induced by `instU`. -/
@[instance_reducible]
def standardBoundedFLeStructure (instU : BoundedFLeAlgebra unitInterval) :
    BoundedFLeLanguage.Structure unitInterval :=
  (@compatibleBoundedFLeOfBoundedFLeAlgebra unitInterval instU).toStructure

/-- Canonical `FLeLanguage.Structure` on `unitInterval` induced by `instU`. -/
@[instance_reducible]
def standardFLeStructure (instU : BoundedFLeAlgebra unitInterval) :
    FLeLanguage.Structure unitInterval :=
  (@compatibleFLeOfFLeAlgebra unitInterval instU.toFLeAlgebra).toStructure

/-- **Standard `[0, 1]` embedding lemma (`IULfp_SSC.tex`, lines 563–565 and 1995–2005)**:
every nontrivial countable bounded odd involutive $\mathrm{FL}_e$-chain `X` embeds (preserving `⊥`
and `⊤`) into a standard `unitInterval` $\mathbf{IUL}^{fp}$-chain `instU` whose monoidal product is
given by the left-continuous supremum formula over $\mathbb{Q} \cap [0, 1]$. -/
theorem exists_standard_unitInterval_embedding_of_countable
    {X : Type w} [BoundedFLeAlgebra X] (hX : IsIULfpChain X) [Countable X] :
    ∃ (instU : BoundedFLeAlgebra unitInterval)
      (_ : @BoundedFLeEmbedding X unitInterval _ instU),
      IsStandardIULfpChain instU ∧
      ∀ a b : unitInterval,
        @HMul.hMul unitInterval unitInterval unitInterval (@instHMul unitInterval instU.toMul) a b =
          ⨆ (x : Set.Icc (0 : ℚ) 1) (_ : (x.1 : ℝ) < (a : ℝ))
            (y : Set.Icc (0 : ℚ) 1) (_ : (y.1 : ℝ) < (b : ℝ)),
            @HMul.hMul unitInterval unitInterval unitInterval
              (@instHMul unitInterval instU.toMul)
              (ratIccToUnitIntervalEmb x) (ratIccToUnitIntervalEmb y) := by
  obtain ⟨Y, instY, ι₁, hY, hdY, hcntY⟩ := exists_countable_bounded_dense_iulFpChain hX
  let _ : BoundedFLeAlgebra Y := instY
  let _ : LinearOrder Y := @IsLinearFLe.toLinearOrder Y instY.toCommResiduatedLattice hY.2.2.2
  have _ : DenselyOrdered Y := hdY.2
  have _ : Nontrivial Y := hY.1
  obtain ⟨hIoo_ne, hIoo_noMin, hIoo_noMax⟩ := isDenseOrder_Ioo_of_bounded (Y := Y)
  have _ : Countable (Set.Ioo (⊥ : Y) ⊤) := inferInstance
  have _ : DenselyOrdered (Set.Ioo (⊥ : Y) ⊤) := inferInstance
  have _ : Nonempty (Set.Ioo (⊥ : Y) ⊤) := hIoo_ne
  have _ : NoMinOrder (Set.Ioo (⊥ : Y) ⊤) := hIoo_noMin
  have _ : NoMaxOrder (Set.Ioo (⊥ : Y) ⊤) := hIoo_noMax
  have _ : Countable (Set.Ioo (0 : ℚ) 1) := ratIoo_countable
  have _ : DenselyOrdered (Set.Ioo (0 : ℚ) 1) := ratIoo_denselyOrdered
  have _ : NoMinOrder (Set.Ioo (0 : ℚ) 1) := ratIoo_noMinOrder
  have _ : NoMaxOrder (Set.Ioo (0 : ℚ) 1) := ratIoo_noMaxOrder
  have _ : Nonempty (Set.Ioo (0 : ℚ) 1) := ratIoo_nonempty
  obtain ⟨e_open⟩ := Order.iso_of_countable_dense (Set.Ioo (⊥ : Y) ⊤) (Set.Ioo (0 : ℚ) 1)
  have _ : Nontrivial (Set.Icc (0 : ℚ) 1) := ratIcc_nontrivial
  let e₀ : Y ≃o Set.Icc (0 : ℚ) 1 :=
    boundedLinearOrderIsoOfIooIso (e_open.trans ratIccIooOrderIso.symm)
  let instQ := transportBoundedFLeAlgebra e₀
  let instD := @instBoundedFLeAlgebraDedekindCut (Set.Icc (0 : ℚ) 1) instQ.toFLeAlgebra
  let instU := @transportBoundedFLeAlgebra _ unitInterval instD _ _
    dedekindCutRatIccOrderIsoUnitInterval
  let e₁ : @BoundedFLeEmbedding Y (Set.Icc (0 : ℚ) 1) instY instQ :=
    orderIsoBoundedFLeEmbedding e₀
  let e₂ : @BoundedFLeEmbedding (Set.Icc (0 : ℚ) 1) (DedekindCut (Set.Icc (0 : ℚ) 1))
      instQ instD :=
    @dedekindCutPrincipalBoundedEmbedding _ instQ
  let e₃ : @BoundedFLeEmbedding (DedekindCut (Set.Icc (0 : ℚ) 1)) unitInterval instD instU :=
    @orderIsoBoundedFLeEmbedding _ unitInterval instD _ _ dedekindCutRatIccOrderIsoUnitInterval
  let ι_cut : @BoundedFLeEmbedding (Set.Icc (0 : ℚ) 1) unitInterval instQ instU :=
    @BoundedFLeEmbedding.comp (Set.Icc (0 : ℚ) 1) (DedekindCut (Set.Icc (0 : ℚ) 1))
      unitInterval instQ instD instU e₃ e₂
  let ι : @BoundedFLeEmbedding X unitInterval _ instU :=
    @BoundedFLeEmbedding.comp X Y unitInterval _ instY instU
      (@BoundedFLeEmbedding.comp Y (Set.Icc (0 : ℚ) 1) unitInterval instY instQ instU
        ι_cut e₁) ι₁
  have hQ : @IsIULfpChain (Set.Icc (0 : ℚ) 1) instQ :=
    isIULfpChain_transportBoundedFLeAlgebra e₀ hY
  have hD : @IsIULfpChain (DedekindCut (Set.Icc (0 : ℚ) 1)) instD :=
    @isIULfpChain_dedekindCut (Set.Icc (0 : ℚ) 1) instQ hQ
  have hU : @IsIULfpChain unitInterval instU :=
    @isIULfpChain_transportBoundedFLeAlgebra (DedekindCut (Set.Icc (0 : ℚ) 1)) unitInterval
      instD _ _ dedekindCutRatIccOrderIsoUnitInterval hD
  refine ⟨instU, ι, ⟨rfl, rfl, rfl, hU⟩, fun a b ↦ ?_⟩
  rw [unitInterval_transport_mul_eq_biSup e₀ a b]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  have hx : ι_cut x = ratIccToUnitIntervalEmb x := by
    change dedekindCutRatIccOrderIsoUnitInterval (DedekindCut.principal x) =
      ratIccToUnitIntervalEmb x
    exact dedekindCutRatIccOrderIsoUnitInterval_principal x
  have hy : ι_cut y = ratIccToUnitIntervalEmb y := by
    change dedekindCutRatIccOrderIsoUnitInterval (DedekindCut.principal y) =
      ratIccToUnitIntervalEmb y
    exact dedekindCutRatIccOrderIsoUnitInterval_principal y
  rw [← hx, ← hy]
  exact @FLeHom.map_mul (Set.Icc (0 : ℚ) 1) unitInterval instQ.toFLeAlgebra instU.toFLeAlgebra
    ι_cut.toFLeEmbedding.toFLeHom x y

/-- Non-vacuity witness: there exists a genuine standard $\mathbf{IUL}^{fp}$-chain on
`unitInterval` obtained by embedding the 3-element odd Sugihara chain `cor3_2_threeEltBunch`. -/
theorem exists_standardIULfpChain :
    ∃ instU : BoundedFLeAlgebra unitInterval, IsStandardIULfpChain instU := by
  let hsub3 : Subsingleton (cor3_2_threeEltBunch.G true) := inferInstanceAs (Subsingleton Unit)
  let inst3 : BoundedFLeAlgebra (ChainCarrier cor3_2_threeEltBunch) :=
    boundedFLeAlgebraOfTopLayer cor3_2_threeEltBunch (fun u ↦ Bool.le_true u) rfl hsub3
  have hodd3 : @IsOddFLe (ChainCarrier cor3_2_threeEltBunch) inst3.toFLeAlgebra :=
    isOddFLe_chainCarrier_iff.mpr rfl
  have hnt3 : Nontrivial (ChainCarrier cor3_2_threeEltBunch) :=
    ⟨⟨_, _, (botLayer_lt_topLayer (ℬ := cor3_2_threeEltBunch) (top := true) rfl).ne⟩⟩
  have hIUL3 : @IsIULfpChain (ChainCarrier cor3_2_threeEltBunch) inst3 :=
    ⟨hnt3, inferInstance, hodd3, inferInstance⟩
  have hcnt3 : Countable (ChainCarrier cor3_2_threeEltBunch) := by
    let f : ChainCarrier cor3_2_threeEltBunch → Bool ⊕ Bool := fun x ↦
      match x with
      | ⟨u, .grp _⟩ => Sum.inl u
      | ⟨u, .dot _ _⟩ => Sum.inr u
    refine Function.Injective.countable (f := f) ?_
    have hg : ∀ (b : Bool) (x y : cor3_2_threeEltBunch.G b), x = y := by
      intro b; cases b <;> exact fun () () ↦ rfl
    rintro ⟨u₁, ex₁⟩ ⟨u₂, ex₂⟩ h
    cases ex₁ with
    | grp g₁ => cases ex₂ with
      | grp g₂ =>
        rcases Sum.inl.inj h with rfl
        cases hg u₁ g₁ g₂; rfl
      | dot _ _ => simp [f] at h
    | dot hu₁ a₁ => cases ex₂ with
      | grp _ => simp [f] at h
      | dot hu₂ a₂ =>
        rcases Sum.inr.inj h with rfl
        congr 1
        exact LayerElem.ext_iff.mpr ⟨hg u₁ a₁.1 a₂.1, Iff.rfl⟩
  obtain ⟨instU, _, hU, _⟩ :=
    @exists_standard_unitInterval_embedding_of_countable _ inst3 hIUL3 hcnt3
  exact ⟨instU, hU⟩

end CantorAndStandardEmbedding

section StrongStandardCompletenessIULfp

private lemma countable_boundedFLeFunctions :
    Countable (Σ l : ℕ, BoundedFLeLanguage.Functions l) := by
  let g : (Σ l : ℕ, BoundedFLeLanguage.Functions l) → BoundedFLeLanguage.Symbols :=
    fun p ↦ Sum.inl p
  exact Function.Embedding.countable ⟨g, fun _ _ h ↦ Sum.inl.inj h⟩

/-- **Theorem 4.7 (`IULfp_SSC.tex`, lines 1990–2006)**: strong standard completeness of
$\mathbf{IUL}^{fp}$ (`iulFpVariety`). For any countable variable type `V`, set of equations `Γ`,
and equation `(t₁, t₂)`, `Γ` holds semantically across all $\mathbf{IUL}^{fp}$-algebras iff it
holds across all standard `[0, 1]`-ordered $\mathbf{IUL}^{fp}$-chains. -/
theorem strong_standard_completeness_iulFp_iff
    {V : Type u} [Countable V]
    (Γ : Set (BoundedFLeLanguage.Term V × BoundedFLeLanguage.Term V))
    (t₁ t₂ : BoundedFLeLanguage.Term V) :
    (∀ (M : Type w) [BoundedFLeLanguage.Structure M], iulFpVariety.Models M →
      ∀ v : V → M, (∀ e ∈ Γ, e.1.realize v = e.2.realize v) →
        t₁.realize v = t₂.realize v) ↔
    (∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
      ∀ v : V → unitInterval,
        (∀ e ∈ Γ,
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.1 =
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.2) →
        @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v t₁ =
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v t₂) := by
  constructor
  · intro h_var instU hU v hΓ
    let _ : BoundedFLeLanguage.Structure unitInterval := standardBoundedFLeStructure instU
    let _ := @compatibleBoundedFLeOfBoundedFLeAlgebra unitInterval instU
    let e_ul : unitInterval ≃ ULift.{w, 0} unitInterval := Equiv.ulift.symm
    let _ : BoundedFLeLanguage.Structure (ULift.{w, 0} unitInterval) := e_ul.inducedStructure
    let e_ulL : unitInterval ≃[BoundedFLeLanguage] ULift.{w, 0} unitInterval :=
      e_ul.inducedStructureEquiv
    have hmod_U : iulFpVariety.Models unitInterval :=
      models_iulFpVariety_of_isIULfpChain hU.2.2.2
    have hmod_ul : iulFpVariety.Models (ULift.{w, 0} unitInterval) :=
      Variety.Models.of_equiv e_ulL hmod_U
    have hΓ_ul : ∀ e ∈ Γ, e.1.realize (e_ulL ∘ v) = e.2.realize (e_ulL ∘ v) := fun e he ↦ by
      rw [HomClass.realize_term, HomClass.realize_term, hΓ e he]
    have hres := h_var (ULift.{w, 0} unitInterval) hmod_ul (e_ulL ∘ v) hΓ_ul
    rw [HomClass.realize_term, HomClass.realize_term] at hres
    exact e_ulL.injective hres
  · intro h_std M _ hM v hΓ
    by_contra hne
    let S : BoundedFLeLanguage.Substructure M :=
      Substructure.closure BoundedFLeLanguage (Set.range v)
    have hmod_S : iulFpVariety.Models S := Variety.Models.substructure S hM
    let _ : Countable (Σ l : ℕ, BoundedFLeLanguage.Functions l) := countable_boundedFLeFunctions
    have hcnt_S : Countable S :=
      (Set.countable_range v).substructure_closure (L := BoundedFLeLanguage) (M := M)
    let vS : V → S := fun x ↦ ⟨v x, Substructure.subset_closure ⟨x, rfl⟩⟩
    have hv_eq : (S.subtype : S → M) ∘ vS = v := rfl
    have hΓ_S : ∀ e ∈ Γ, e.1.realize vS = e.2.realize vS := fun e he ↦ by
      apply S.subtype.injective
      rw [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype, hv_eq]
      exact hΓ e he
    have hne_S : t₁.realize vS ≠ t₂.realize vS := fun heq ↦ by
      apply hne
      have h1 := congrArg S.subtype heq
      rwa [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype, hv_eq] at h1
    obtain ⟨ι, c, e_sub, hsi, _, heval⟩ := exists_subdirect_representation BoundedFLeLanguage S
    have hne_prod : e_sub (t₁.realize vS) ≠ e_sub (t₂.realize vS) :=
      fun heq ↦ hne_S (e_sub.injective heq)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne_prod
    let Q := (c i).Quotient
    let q : S →[BoundedFLeLanguage] Q := (c i).quotMk
    have hmod_Q : iulFpVariety.Models Q := Variety.Models.quotient (c i) hmod_S
    have hbd_Q : boundedOddInvolutiveFLeVariety.Models Q :=
      fun eq heq ↦ hmod_Q eq (Set.mem_insert_of_mem _ heq)
    let instQ := boundedFLeAlgebraOfModels Q hbd_Q
    let cQ := compatibleBoundedFLeOfModels Q hbd_Q
    have hQ_iul : @IsIULfpChain Q instQ :=
      iulFp_isSubdirectlyIrreducible_isIULfpChain hmod_Q (hsi i)
    have hcnt_Q : Countable Q := Function.Surjective.countable (c i).quotMk_surjective
    obtain ⟨instU, ι_std, hU_std, _⟩ :=
      @exists_standard_unitInterval_embedding_of_countable Q instQ hQ_iul hcnt_Q
    let cU := @compatibleBoundedFLeOfBoundedFLeAlgebra unitInterval instU
    let φL : Q ↪[BoundedFLeLanguage] unitInterval :=
      @langEmbeddingOfBoundedFLeEmbedding Q unitInterval instQ instU cQ cU ι_std
    let _ : BoundedFLeLanguage.Structure unitInterval := standardBoundedFLeStructure instU
    let w : V → unitInterval := φL ∘ q ∘ vS
    have hΓ_w : ∀ e ∈ Γ, e.1.realize w = e.2.realize w := fun e he ↦ by
      have hw : w = (φL.toHom.comp q) ∘ vS := rfl
      rw [hw, HomClass.realize_term (φL.toHom.comp q), HomClass.realize_term (φL.toHom.comp q),
        hΓ_S e he]
    have h_eq := h_std instU hU_std w hΓ_w
    have hw : w = (φL.toHom.comp q) ∘ vS := rfl
    rw [hw, HomClass.realize_term (φL.toHom.comp q), HomClass.realize_term (φL.toHom.comp q)]
      at h_eq
    exact hi (by
      have hq_eq := φL.injective h_eq
      rw [heval (t₁.realize vS) i, heval (t₂.realize vS) i]
      exact hq_eq)

/-- Completeness direction of Theorem 4.7 for `iulFpVariety` ($\mathbf{IUL}^{fp}$). -/
theorem strong_standard_completeness_iulFp
    {V : Type u} [Countable V]
    (Γ : Set (BoundedFLeLanguage.Term V × BoundedFLeLanguage.Term V))
    (t₁ t₂ : BoundedFLeLanguage.Term V)
    (hstd : ∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
      ∀ v : V → unitInterval,
        (∀ e ∈ Γ,
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.1 =
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.2) →
        @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v t₁ =
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v t₂)
    {M : Type w} [BoundedFLeLanguage.Structure M] (hM : iulFpVariety.Models M)
    (v : V → M) (hΓ : ∀ e ∈ Γ, e.1.realize v = e.2.realize v) :
    t₁.realize v = t₂.realize v :=
  (strong_standard_completeness_iulFp_iff Γ t₁ t₂).mpr hstd M hM v hΓ

private lemma boundedFLe_leOne_realize_iff {V : Type u} {N : Type*}
    [BoundedFLeLanguage.Structure N] (v : V → N) (ψ : BoundedFLeLanguage.Term V) :
    (Functions.apply₂ BoundedFLeFunc.sup
        (Constants.term BoundedFLeFunc.one : BoundedFLeLanguage.Term V) ψ).realize v =
        ψ.realize v ↔
      latLe BoundedFLeLanguage
        (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one (![] : Fin 0 → N))
        (ψ.realize v) := by
  rw [Term.realize_functions_apply₂, Term.realize_constants,
    ← @funMap_eq_coe_constants BoundedFLeLanguage N _ BoundedFLeFunc.one (![] : Fin 0 → N)]
  rfl

/-- **Theorem 4.7 (logical consequence form, `IULfp_SSC.tex`, lines 386–389 and 1990–2006)**:
for any countable set of formulas `T` and formula `φ`, $T \models_{\mathbf{IUL}^{fp}} \varphi$
if and only if every standard `[0, 1]`-evaluation validating `T` (`t_U ≤ v(ψ)`) validates `φ`
(`t_U ≤ v(φ)`), where `t_U = (@One.one unitInterval instU.toOne)` is the designated monoidal
unit of the standard $\mathbf{IUL}^{fp}$-chain. -/
theorem strong_standard_completeness_iulFp_logic_iff
    {V : Type u} [Countable V]
    (T : Set (BoundedFLeLanguage.Term V)) (φ : BoundedFLeLanguage.Term V) :
    (∀ (M : Type w) [BoundedFLeLanguage.Structure M], iulFpVariety.Models M →
      ∀ v : V → M,
        (∀ ψ ∈ T, latLe BoundedFLeLanguage
          (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one (![] : Fin 0 → M))
          (ψ.realize v)) →
        latLe BoundedFLeLanguage
          (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one (![] : Fin 0 → M))
          (φ.realize v)) ↔
    (∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
      ∀ v : V → unitInterval,
        (∀ ψ ∈ T, (@One.one unitInterval instU.toOne) ≤
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v ψ) →
        (@One.one unitInterval instU.toOne) ≤
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v φ) := by
  let oneTerm : BoundedFLeLanguage.Term V := Constants.term BoundedFLeFunc.one
  let leOneEq (ψ : BoundedFLeLanguage.Term V) :
      BoundedFLeLanguage.Term V × BoundedFLeLanguage.Term V :=
    (Functions.apply₂ BoundedFLeFunc.sup oneTerm ψ, ψ)
  let Γ : Set (BoundedFLeLanguage.Term V × BoundedFLeLanguage.Term V) := leOneEq '' T
  have hiff := strong_standard_completeness_iulFp_iff.{u, w} Γ (leOneEq φ).1 (leOneEq φ).2
  have hL :
      (∀ (M : Type w) [BoundedFLeLanguage.Structure M], iulFpVariety.Models M →
        ∀ v : V → M,
          (∀ ψ ∈ T, latLe BoundedFLeLanguage
            (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one (![] : Fin 0 → M))
            (ψ.realize v)) →
          latLe BoundedFLeLanguage
            (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one (![] : Fin 0 → M))
            (φ.realize v)) ↔
      (∀ (M : Type w) [BoundedFLeLanguage.Structure M], iulFpVariety.Models M →
        ∀ v : V → M, (∀ e ∈ Γ, e.1.realize v = e.2.realize v) →
          (leOneEq φ).1.realize v = (leOneEq φ).2.realize v) := by
    refine forall_congr' fun M ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      forall_congr' fun v ↦ ⟨fun h hΓ ↦ ?_, fun h hT ↦ ?_⟩
    · exact (boundedFLe_leOne_realize_iff v φ).mpr
        (h fun ψ hψ ↦ (boundedFLe_leOne_realize_iff v ψ).mp (hΓ _ ⟨ψ, hψ, rfl⟩))
    · refine (boundedFLe_leOne_realize_iff v φ).mp (h ?_)
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (boundedFLe_leOne_realize_iff v ψ).mpr (hT ψ hψ)
  have hR :
      (∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
        ∀ v : V → unitInterval,
          (∀ ψ ∈ T, (@One.one unitInterval instU.toOne) ≤
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v ψ) →
          (@One.one unitInterval instU.toOne) ≤
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v φ) ↔
      (∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
        ∀ v : V → unitInterval,
          (∀ e ∈ Γ,
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.1 =
              @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v e.2) →
          @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v (leOneEq φ).1 =
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v
              (leOneEq φ).2) := by
    refine forall_congr' fun instU ↦ imp_congr_right fun hU ↦ forall_congr' fun v ↦ ?_
    let _ := instU
    let _ := @compatibleBoundedFLeOfBoundedFLeAlgebra unitInterval instU
    have hone_std :
        (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one
          (![] : Fin 0 → unitInterval)) =
          (@One.one unitInterval instU.toOne) :=
      CompatibleBoundedFLe.funMap_one
    have hlat_one : ∀ ψ : BoundedFLeLanguage.Term V,
        latLe BoundedFLeLanguage
            (Structure.funMap (L := BoundedFLeLanguage) BoundedFLeFunc.one
              (![] : Fin 0 → unitInterval))
            (@Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v ψ) ↔
          (@One.one unitInterval instU.toOne) ≤
            @Term.realize _ unitInterval (standardBoundedFLeStructure instU) _ v ψ := fun ψ ↦ by
      rw [hone_std]
      exact (@latLe_boundedFLe_iff unitInterval instU _ _ _).trans
        (isStandardIULfpChain_le_iff hU)
    refine ⟨fun h hΓ ↦ ?_, fun h hT ↦ ?_⟩
    · exact (boundedFLe_leOne_realize_iff v φ).mpr ((hlat_one φ).mpr (h fun ψ hψ ↦
        (hlat_one ψ).mp ((boundedFLe_leOne_realize_iff v ψ).mp (hΓ _ ⟨ψ, hψ, rfl⟩))))
    · refine (hlat_one φ).mp ((boundedFLe_leOne_realize_iff v φ).mp (h ?_))
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (boundedFLe_leOne_realize_iff v ψ).mpr ((hlat_one ψ).mpr (hT ψ hψ))
  exact hL.trans (hiff.trans hR.symm)

end StrongStandardCompletenessIULfp

section StrongStandardCompletenessSemilinear

/-- Layer groups of `addTopLayerBunch ℬ`: `PUnit` at `⊤` and `ℬ.G u` at `(u : WithTop ℬ.κ)`. -/
@[reducible]
def addTopLayerG (ℬ : BunchOfLayerGroups.{u, v}) : WithTop ℬ.κ → Type v
  | ⊤ => PUnit.{v + 1}
  | (u : ℬ.κ) => ℬ.G u

/-- Layer group structures on `addTopLayerG ℬ`. -/
@[reducible]
def addTopLayerGrp (ℬ : BunchOfLayerGroups.{u, v}) :
    ∀ x : WithTop ℬ.κ, CommGroup (addTopLayerG ℬ x)
  | ⊤ => inferInstance
  | (u : ℬ.κ) => ℬ.grp u

/-- Linear order structures on `addTopLayerG ℬ`. -/
@[reducible]
def addTopLayerOrd (ℬ : BunchOfLayerGroups.{u, v}) :
    ∀ x : WithTop ℬ.κ, LinearOrder (addTopLayerG ℬ x)
  | ⊤ => inferInstance
  | (u : ℬ.κ) => ℬ.ord u

/-- Ordered monoid property for `addTopLayerG ℬ`. -/
theorem addTopLayerMono (ℬ : BunchOfLayerGroups.{u, v}) :
    ∀ x : WithTop ℬ.κ,
      @IsOrderedMonoid (addTopLayerG ℬ x)
        (addTopLayerGrp ℬ x).toCommMonoid
        (addTopLayerOrd ℬ x).toPartialOrder.toPreorder
  | ⊤ => ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  | (u : ℬ.κ) => ℬ.mono u

/-- Transition maps for `addTopLayerBunch ℬ`. -/
def addTopLayerTr (ℬ : BunchOfLayerGroups.{u, v}) :
    ∀ {x y : WithTop ℬ.κ}, x ≤ y →
      @OrderMonoidHom (addTopLayerG ℬ x) (addTopLayerG ℬ y)
        (addTopLayerOrd ℬ x).toPartialOrder.toPreorder
        (addTopLayerOrd ℬ y).toPartialOrder.toPreorder
        (addTopLayerGrp ℬ x).toMonoid.toMulOneClass
        (addTopLayerGrp ℬ y).toMonoid.toMulOneClass
  | (_ : ℬ.κ), (_ : ℬ.κ), h => ℬ.tr (WithTop.coe_le_coe.mp h)
  | (_ : ℬ.κ), ⊤, _ =>
    { toFun _ := PUnit.unit
      map_one' := rfl
      map_mul' _ _ := rfl
      monotone' _ _ _ := le_rfl }
  | ⊤, ⊤, _ =>
    { toFun _ := PUnit.unit
      map_one' := rfl
      map_mul' _ _ := rfl
      monotone' _ _ _ := le_rfl }
  | ⊤, (a : ℬ.κ), h => False.elim ((WithTop.not_top_le_coe a) h)

/-- Adjoin a greatest trivial $\kappa_I$ layer `⊤` above `ℬ.κ` using `WithTop ℬ.κ`, embedding
`ChainCarrier ℬ` into a bounded odd/even involutive $\mathrm{FL}_e$-chain of the same type. -/
noncomputable def addTopLayerBunch (ℬ : BunchOfLayerGroups.{u, v}) :
    BunchOfLayerGroups.{u, v} where
  κ := WithTop ℬ.κ
  skOrder := inferInstance
  skBot := inferInstance
  part
    | ⊤ => .I
    | (u : ℬ.κ) => ℬ.part u
  G := addTopLayerG ℬ
  grp := addTopLayerGrp ℬ
  ord := addTopLayerOrd ℬ
  mono := addTopLayerMono ℬ
  H x hx := match x with
    | ⊤ => ⊤
    | (u : ℬ.κ) => ℬ.H u hx
  tr hxy := addTopLayerTr ℬ hxy
  tr_self x := by
    let _ := addTopLayerGrp ℬ x
    let _ := addTopLayerOrd ℬ x
    induction x using WithTop.recTopCoe with
    | top => exact OrderMonoidHom.ext fun _ ↦ rfl
    | coe u => exact ℬ.tr_self u
  tr_comp {x y z} hxy hyz := by
    let _ := addTopLayerGrp ℬ x
    let _ := addTopLayerGrp ℬ z
    let _ := addTopLayerOrd ℬ x
    let _ := addTopLayerOrd ℬ z
    induction x using WithTop.recTopCoe with
    | top =>
      induction y using WithTop.recTopCoe with
      | coe a => exact False.elim ((WithTop.not_top_le_coe a) hxy)
      | top =>
        induction z using WithTop.recTopCoe with
        | coe b => exact False.elim ((WithTop.not_top_le_coe b) hyz)
        | top => exact OrderMonoidHom.ext fun _ ↦ rfl
    | coe u =>
      induction z using WithTop.recTopCoe with
      | top => exact OrderMonoidHom.ext fun _ ↦ rfl
      | coe w =>
        induction y using WithTop.recTopCoe with
        | top => exact False.elim ((WithTop.not_top_le_coe w) hyz)
        | coe v => exact ℬ.tr_comp (WithTop.coe_le_coe.mp hxy) (WithTop.coe_le_coe.mp hyz)
  kappaO_sub_bot {x} hx := by
    induction x using WithTop.recTopCoe with
    | top => exact False.elim (by cases hx)
    | coe u => exact congrArg ((↑) : ℬ.κ → WithTop ℬ.κ) (ℬ.kappaO_sub_bot hx)
  tr_mem_H {x y} hxy hy g := by
    induction y using WithTop.recTopCoe with
    | top => exact trivial
    | coe v =>
      induction x using WithTop.recTopCoe with
      | top => exact False.elim (not_lt_of_ge le_top hxy)
      | coe u => exact ℬ.tr_mem_H (WithTop.coe_lt_coe.mp hxy) hy g
  discrete_of_kappaJ {x} hx := by
    induction x using WithTop.recTopCoe with
    | top => exact False.elim (by cases hx)
    | coe u => exact ℬ.discrete_of_kappaJ hx
  tr_lowerNeighbor_one {x y} hx hxy := by
    induction x using WithTop.recTopCoe with
    | top => exact False.elim (by cases hx)
    | coe u =>
      induction y using WithTop.recTopCoe with
      | top => rfl
      | coe v => exact ℬ.tr_lowerNeighbor_one hx (WithTop.coe_lt_coe.mp hxy)

/-- Canonical `BunchEmbedding ℬ (addTopLayerBunch ℬ)`. -/
def addTopLayerBunchEmbedding (ℬ : BunchOfLayerGroups.{u, v}) :
    BunchEmbedding ℬ (addTopLayerBunch ℬ) where
  skEmbed :=
    { toFun := ((↑) : ℬ.κ → WithTop ℬ.κ)
      inj' := WithTop.coe_injective
      map_rel_iff' := WithTop.coe_le_coe }
  map_bot := rfl
  map_part _ := rfl
  layerHom u := @OrderMonoidHom.id (ℬ.G u) (ℬ.ord u).toPreorder (ℬ.grp u).toMulOneClass
  layerHom_inj _ _ _ h := h
  comm _ _ := rfl
  mem_H_iff _ _ := Iff.rfl
  map_upperNeighbor_one _ := rfl

private lemma countable_chainCarrier_addTopLayer {ℬ : BunchOfLayerGroups.{u, v}}
    [Countable (ChainCarrier ℬ)] :
    Countable (ChainCarrier (addTopLayerBunch ℬ)) := by
  let g : ∀ (w : WithTop ℬ.κ), LayerElem (addTopLayerBunch ℬ) w → ChainCarrier ℬ ⊕ Bool :=
    WithTop.recTopCoe
      (fun e ↦ match e with | .grp _ => Sum.inr false | .dot _ _ => Sum.inr true)
      (fun u e ↦ match e with
        | .grp x => Sum.inl ⟨u, .grp x⟩
        | .dot hu a => Sum.inl ⟨u, .dot hu a⟩)
  let f : ChainCarrier (addTopLayerBunch ℬ) → ChainCarrier ℬ ⊕ Bool := fun x ↦ g x.1 x.2
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨x₁, ex₁⟩ ⟨x₂, ex₂⟩ h
  induction x₁ using WithTop.recTopCoe with
  | top =>
    induction x₂ using WithTop.recTopCoe with
    | top =>
      cases ex₁ <;> cases ex₂ <;> simp [f, g] at h
      · rfl
      · congr 1; apply LayerElem.ext_iff.mpr; exact ⟨rfl, ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩
    | coe u₂ => cases ex₁ <;> cases ex₂ <;> simp [f, g] at h
  | coe u₁ =>
    induction x₂ using WithTop.recTopCoe with
    | top => cases ex₁ <;> cases ex₂ <;> simp [f, g] at h
    | coe u₂ =>
      cases ex₁ with
      | grp g₁ => cases ex₂ with
        | grp g₂ =>
          simp only [f, g, WithTop.recTopCoe_coe] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h) with ⟨rfl, hg⟩
          cases eq_of_heq hg
          rfl
        | dot _ _ =>
          simp only [f, g, WithTop.recTopCoe_coe] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h) with ⟨rfl, hg⟩
          cases eq_of_heq hg
      | dot hu₁ a₁ => cases ex₂ with
        | grp _ =>
          simp only [f, g, WithTop.recTopCoe_coe] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h) with ⟨rfl, hg⟩
          cases eq_of_heq hg
        | dot hu₂ a₂ =>
          simp only [f, g, WithTop.recTopCoe_coe] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h) with ⟨rfl, ha⟩
          cases eq_of_heq ha
          rfl

/-- Every countable odd involutive $\mathrm{FL}_e$-chain embeds (as an `FLeEmbedding`) into a
standard `unitInterval` $\mathbf{IUL}^{fp}$-chain. -/
theorem exists_standard_unitInterval_fleEmbedding_of_countable
    {X : Type w} [FLeAlgebra X] [IsInvolutiveFLe X] [IsOddFLe X] [IsLinearFLe X] [Countable X] :
    ∃ (instU : BoundedFLeAlgebra unitInterval)
      (_ : @FLeEmbedding X unitInterval _ instU.toFLeAlgebra),
      IsStandardIULfpChain instU := by
  let hoeX : IsOddOrEvenFLe X := Or.inl inferInstance
  let ℬ := chainToBunch X hoeX
  let eIso := fleIsoChainToBunch X hoeX
  let _ : Countable (ChainCarrier ℬ) :=
    Countable.of_equiv X eIso.toEquiv.symm
  let _ : Countable (ChainCarrier (addTopLayerBunch ℬ)) := countable_chainCarrier_addTopLayer
  let ℬ' := addTopLayerBunch ℬ
  have htop : ∀ u : WithTop ℬ.κ, u ≤ (⊤ : WithTop ℬ.κ) := fun _ ↦ le_top
  have htopI : ℬ'.part (⊤ : WithTop ℬ.κ) = .I := rfl
  have hsub : Subsingleton (ℬ'.G (⊤ : WithTop ℬ.κ)) := inferInstanceAs (Subsingleton PUnit.{w + 1})
  let instB : BoundedFLeAlgebra (ChainCarrier ℬ') :=
    boundedFLeAlgebraOfTopLayer ℬ' htop htopI hsub
  have hodd_ℬ' : IsOddFLe (ChainCarrier ℬ') :=
    (isOddFLe_chainCarrier_iff (ℬ := ℬ')).mpr
      ((isOddFLe_chainCarrier_iff (ℬ := ℬ)).mp
        ((isOddFLe_iff_of_fleEmbedding eIso.toFLeEmbedding).mpr inferInstance))
  have hnt_ℬ' : Nontrivial (ChainCarrier ℬ') := ⟨⟨_, _, (botLayer_lt_topLayer htopI).ne⟩⟩
  have hIUL_ℬ' : @IsIULfpChain (ChainCarrier ℬ') instB :=
    ⟨hnt_ℬ', inferInstance, hodd_ℬ', inferInstance⟩
  obtain ⟨instU, ιB, hU, _⟩ :=
    @exists_standard_unitInterval_embedding_of_countable (ChainCarrier ℬ') instB hIUL_ℬ' _
  let ι_to : FLeEmbedding X (ChainCarrier ℬ') :=
    (fleEmbeddingOfBunchEmbedding (addTopLayerBunchEmbedding ℬ)).comp eIso.symm.toFLeEmbedding
  exact ⟨instU, @FLeEmbedding.comp X (ChainCarrier ℬ') unitInterval _ instB.toFLeAlgebra
    instU.toFLeAlgebra ιB.toFLeEmbedding ι_to, hU⟩

private lemma countable_fleFunctions :
    Countable (Σ l : ℕ, FLeLanguage.Functions l) := by
  let g : (Σ l : ℕ, FLeLanguage.Functions l) → FLeLanguage.Symbols := fun p ↦ Sum.inl p
  exact Function.Embedding.countable ⟨g, fun _ _ h ↦ Sum.inl.inj h⟩

/-- **Theorem 4.7 (`semilinearOddInvolutiveFLeVariety` form, `IULfp_SSC.tex`, line 1991)**:
the unbounded variety $\mathfrak{I}^{\mathfrak{sl}}_0$ is also strongly standard complete over
standard `unitInterval` $\mathbf{IUL}^{fp}$-chains. -/
theorem strong_standard_completeness_semilinearOddInvolutiveFLe_iff
    {V : Type u} [Countable V]
    (Γ : Set (FLeLanguage.Term V × FLeLanguage.Term V))
    (t₁ t₂ : FLeLanguage.Term V) :
    (∀ (M : Type w) [FLeLanguage.Structure M], semilinearOddInvolutiveFLeVariety.Models M →
      ∀ v : V → M, (∀ e ∈ Γ, e.1.realize v = e.2.realize v) →
        t₁.realize v = t₂.realize v) ↔
    (∀ (instU : BoundedFLeAlgebra unitInterval), IsStandardIULfpChain instU →
      ∀ v : V → unitInterval,
        (∀ e ∈ Γ,
          @Term.realize _ unitInterval (standardFLeStructure instU) _ v e.1 =
            @Term.realize _ unitInterval (standardFLeStructure instU) _ v e.2) →
        @Term.realize _ unitInterval (standardFLeStructure instU) _ v t₁ =
          @Term.realize _ unitInterval (standardFLeStructure instU) _ v t₂) := by
  constructor
  · intro h_var instU hU v hΓ
    let _ : FLeLanguage.Structure unitInterval := standardFLeStructure instU
    let _ := @compatibleFLeOfFLeAlgebra unitInterval instU.toFLeAlgebra
    have _ : IsInvolutiveFLe unitInterval := hU.2.2.2.2.1
    have _ : IsOddFLe unitInterval := hU.2.2.2.2.2.1
    have _ : IsLinearFLe unitInterval := hU.2.2.2.2.2.2
    have hmod_U : semilinearOddInvolutiveFLeVariety.Models unitInterval :=
      models_semilinear_of_isLinear
    let e_ul : unitInterval ≃ ULift.{w, 0} unitInterval := Equiv.ulift.symm
    let _ : FLeLanguage.Structure (ULift.{w, 0} unitInterval) := e_ul.inducedStructure
    let e_ulL : unitInterval ≃[FLeLanguage] ULift.{w, 0} unitInterval :=
      e_ul.inducedStructureEquiv
    have hmod_ul : semilinearOddInvolutiveFLeVariety.Models (ULift.{w, 0} unitInterval) :=
      Variety.Models.of_equiv e_ulL hmod_U
    have hΓ_ul : ∀ e ∈ Γ, e.1.realize (e_ulL ∘ v) = e.2.realize (e_ulL ∘ v) := fun e he ↦ by
      rw [HomClass.realize_term, HomClass.realize_term, hΓ e he]
    have hres := h_var (ULift.{w, 0} unitInterval) hmod_ul (e_ulL ∘ v) hΓ_ul
    rw [HomClass.realize_term, HomClass.realize_term] at hres
    exact e_ulL.injective hres
  · intro h_std M _ hM v hΓ
    by_contra hne
    let S : FLeLanguage.Substructure M := Substructure.closure FLeLanguage (Set.range v)
    have hmod_S : semilinearOddInvolutiveFLeVariety.Models S := Variety.Models.substructure S hM
    let _ : Countable (Σ l : ℕ, FLeLanguage.Functions l) := countable_fleFunctions
    have hcnt_S : Countable S :=
      (Set.countable_range v).substructure_closure (L := FLeLanguage) (M := M)
    let vS : V → S := fun x ↦ ⟨v x, Substructure.subset_closure ⟨x, rfl⟩⟩
    have hv_eq : (S.subtype : S → M) ∘ vS = v := rfl
    have hΓ_S : ∀ e ∈ Γ, e.1.realize vS = e.2.realize vS := fun e he ↦ by
      apply S.subtype.injective
      rw [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype, hv_eq]
      exact hΓ e he
    have hne_S : t₁.realize vS ≠ t₂.realize vS := fun heq ↦ by
      apply hne
      have h1 := congrArg S.subtype heq
      rwa [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype, hv_eq] at h1
    obtain ⟨ι, c, e_sub, hsi, _, heval⟩ := exists_subdirect_representation FLeLanguage S
    have hne_prod : e_sub (t₁.realize vS) ≠ e_sub (t₂.realize vS) :=
      fun heq ↦ hne_S (e_sub.injective heq)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne_prod
    let Q := (c i).Quotient
    let q : S →[FLeLanguage] Q := (c i).quotMk
    have hmod_Q : semilinearOddInvolutiveFLeVariety.Models Q := Variety.Models.quotient (c i) hmod_S
    have hodd_Q : oddInvolutiveFLeVariety.Models Q :=
      fun eq heq ↦ hmod_Q eq (Set.mem_insert_of_mem _ heq)
    let instQ := fleAlgebraOfModels Q hodd_Q
    let cQ := compatibleFLeOfModels Q hodd_Q
    have hinv_odd := isInvolutive_and_isOdd_of_models Q hodd_Q
    have _ : IsInvolutiveFLe Q := hinv_odd.1
    have _ : IsOddFLe Q := hinv_odd.2
    have _ : IsLinearFLe Q := semilinear_isSubdirectlyIrreducible_isLinear hmod_Q (hsi i)
    have hcnt_Q : Countable Q := Function.Surjective.countable (c i).quotMk_surjective
    obtain ⟨instU, ι_std, hU_std⟩ :=
      @exists_standard_unitInterval_fleEmbedding_of_countable Q instQ hinv_odd.1 hinv_odd.2 _ hcnt_Q
    let cU := @compatibleFLeOfFLeAlgebra unitInterval instU.toFLeAlgebra
    let φL : Q ↪[FLeLanguage] unitInterval :=
      @langEmbeddingOfFLeEmbedding Q unitInterval instQ instU.toFLeAlgebra cQ cU ι_std
    let _ : FLeLanguage.Structure unitInterval := standardFLeStructure instU
    let w : V → unitInterval := φL ∘ q ∘ vS
    have hΓ_w : ∀ e ∈ Γ, e.1.realize w = e.2.realize w := fun e he ↦ by
      have hw : w = (φL.toHom.comp q) ∘ vS := rfl
      rw [hw, HomClass.realize_term (φL.toHom.comp q), HomClass.realize_term (φL.toHom.comp q),
        hΓ_S e he]
    have h_eq := h_std instU hU_std w hΓ_w
    have hw : w = (φL.toHom.comp q) ∘ vS := rfl
    rw [hw, HomClass.realize_term (φL.toHom.comp q), HomClass.realize_term (φL.toHom.comp q)]
      at h_eq
    exact hi (by
      have hq_eq := φL.injective h_eq
      rw [heval (t₁.realize vS) i, heval (t₂.realize vS) i]
      exact hq_eq)

end StrongStandardCompletenessSemilinear

end Papers.arxiv_2312_05845

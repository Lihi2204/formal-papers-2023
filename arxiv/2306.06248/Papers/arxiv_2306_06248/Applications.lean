module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06248.BandsAndParts
public import Papers.arxiv_2306_06248.MaedaOgasawara

import Papers.arxiv_2306_06248.Uniqueness

/-!
# Finite-Part Restrictions, Abstract Riesz Decomposition, and Azouzi's Criteria

Further applications of the functional sup-completion representation from Section 4 of
Polavarapu–Troitsky (*A representation of sup-completion*, `arXiv:2306.06248`), proved under
standard Lean axioms:

1. **Restriction of the finite part to $C^\infty(U)$ and $(B_U)^s$**: for `u : FuncSupCompletion ρ`
   with finiteness clopen `U = u.finiteClopen`, `u.finitePart` lies in `X^s`
   (`FuncSupCompletion.finitePart_mem_range_ofCInftyGe`) and its restriction to `U` defines
   canonical elements `FuncSupCompletion.finitePartRestrictCInfty : CInfty u.finiteClopen` and
   `FuncSupCompletion.finitePartRestrictSupCompletion` in `(B_U)^s`.
2. **Abstract Riesz decomposition (`Lemma 8`, `\label{RDPs}`)**: extension of `FuncSupCompletion`
   Riesz decomposition (`x ≤ u + v` with `0 ≤ v` implies `x = y + z` with `y ≤ u` and `z ≤ v`)
   to every abstract sup-completion `IsSupCompletion C`
   (`IsSupCompletion.exists_add_eq_of_le_add_cone`).
3. **Infinite-part infimum formula (`[Azouzi:22, Thm. 19]`) and Azouzi's universal-completion
   criterion (`Theorem 9`, `\label{P-lambda}`)**: for any weak order unit `e` in `X`,
   $P_w e = \inf_{\lambda \in (0,\infty)} P_{(u - \lambda e)^+} e$ where `w = u.infinitePart`
   (`FuncSupCompletion.principalBandOnX_infinitePart_eq_sInf`), and
   $u \notin X^u \iff \inf_{\lambda \in (0,\infty)} P_{(u - \lambda e)^+} e > 0$
   (`FuncSupCompletion.not_mem_cInfty_iff_lt_sInf_principalBandOnX`), together with intrinsic
   `IsSupCompletion` formulations.

## Main declarations

- `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePart_mem_range_ofCInftyGe`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePartRestrictCInfty`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePartRestrictSupCompletion`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePartRestrictCInftySupCompletion`
- `Papers.«arxiv-2306.06248».IsSupCompletion.exists_add_eq_of_le_add_cone`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.excessPosPart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.supportClopen_infinitePart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isGLB_principalBandOnX_infinitePart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.principalBandOnX_infinitePart_eq_sInf`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.ofX_principalBandOnX_infinitePart_eq_infC`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.not_mem_cInfty_iff_lt_sInf_principalBandOnX`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.not_mem_cInfty_iff_lt_infC_principalBandOnX`,
  and `FuncSupCompletion.not_mem_range_ofCInftyGe_iff_lt_sInf_principalBandOnX`
- `Papers.«arxiv-2306.06248».IsSupCompletion.IsUniversalElem`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isUniversalElem_iff_exists_cInfty`

## Source correspondence

- Section 4 (`main.tex`, lines 590–596):
  `FuncSupCompletion.finitePart_mem_range_ofCInftyGe`,
  `FuncSupCompletion.finitePartRestrictCInfty`,
  `FuncSupCompletion.finitePartRestrictSupCompletion`,
  `FuncSupCompletion.finitePartRestrictCInftySupCompletion`.
- Section 4, `\label{RDPs}` (`main.tex`, lines 600–630):
  `IsSupCompletion.exists_add_eq_of_le_add_cone`.
- Section 4, `\label{P-lambda}` (`main.tex`, lines 632–656):
  `FuncSupCompletion.not_mem_cInfty_iff_lt_sInf_principalBandOnX`,
  `FuncSupCompletion.not_mem_range_ofCInftyGe_iff_lt_sInf_principalBandOnX`,
  `FuncSupCompletion.not_mem_cInfty_iff_lt_infC_principalBandOnX`,
  `FuncSupCompletion.isUniversalElem_iff_exists_cInfty`.
- Section 4 (`main.tex`, lines 658–665, `[Azouzi:22, Thm. 19]`):
  `FuncSupCompletion.isGLB_principalBandOnX_infinitePart`,
  `FuncSupCompletion.principalBandOnX_infinitePart_eq_sInf`,
  `FuncSupCompletion.ofX_principalBandOnX_infinitePart_eq_infC`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace
open scoped NNReal Topology Papers.arxiv_2306_06248

/-! ### Part 1: Restriction of the Finite Part to $C^\infty(U)$ and $(B_U)^s$ -/

namespace FuncSupCompletion

section FinitePartRestriction

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

/-- If `u : FuncSupCompletion ρ` satisfies `(ρ f).toContinuousMap ≤ u.toContinuousMap`, then
`ρ (clopenBandProj ρ u.finiteClopen f) ≤ u.finitePartCInfty` in `CInfty K`; in particular,
`u.finitePart` belongs to `FuncSupCompletion ρ` as an element of `CInfty K` above `X`. -/
theorem finitePart_mem_range_ofCInftyGe (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    ∃ g : X, ρ g ≤ u.finitePartCInfty := by
  obtain ⟨f, hf⟩ := u.exists_le
  refine ⟨clopenBandProj ρ u.finiteClopen f, CInfty.le_def.mpr fun t ↦ ?_⟩
  rw [rieszRep_clopenBandProj, finitePartCInfty_apply]
  by_cases ht : t ∈ u.finiteClopen
  · rw [CInfty.restrictClopen_of_mem _ _ ht, finitePart_apply_of_mem ht]
    exact hf t
  · rw [CInfty.restrictClopen_of_notMem _ _ ht, finitePart_apply_of_notMem ht]

/-- Restriction of the finite part of `u : FuncSupCompletion ρ` to `U = u.finiteClopen`, viewed as
an element of `CInfty u.finiteClopen`. -/
noncomputable def finitePartRestrictCInfty {ρ : OrderDenseRieszRep K X} (u : FuncSupCompletion ρ) :
    CInfty u.finiteClopen where
  toContinuousMap := u.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  dense_finiteLocus := by
    rw [dense_iff_inter_open]
    intro O hO ⟨t₀, ht₀O⟩
    obtain ⟨s, ⟨t₁, ht₁O, rfl⟩, hsfin⟩ :=
      u.finitePartCInfty.dense_finiteLocus.inter_open_nonempty (Subtype.val '' O)
        (u.finiteClopen.isOpen.isOpenMap_subtype_val O hO) ⟨t₀.1, t₀, ht₀O, rfl⟩
    refine ⟨t₁, ht₁O, ?_⟩
    have heq : u.toContinuousMap t₁.1 = u.finitePartCInfty t₁.1 := by
      rw [finitePartCInfty_apply, finitePart_apply_of_mem t₁.2, toContinuousMap_apply]
    simpa [CInfty.mem_finiteLocus_iff, heq] using hsfin

@[simp, grind =]
lemma finitePartRestrictCInfty_apply {ρ : OrderDenseRieszRep K X} (u : FuncSupCompletion ρ)
    (t : u.finiteClopen) : u.finitePartRestrictCInfty t = u t.1 := rfl

@[simp]
lemma finitePartRestrictCInfty_apply_eq_finitePart {ρ : OrderDenseRieszRep K X}
    (u : FuncSupCompletion ρ) (t : u.finiteClopen) :
    u.finitePartRestrictCInfty t = u.finitePart t.1 :=
  (finitePart_apply_of_mem t.2).symm

/-- Restriction of the finite part of `u : FuncSupCompletion ρ` to `U = u.finiteClopen`, viewed as
an element of the sup-completion `(B_U)^s = FuncSupCompletion (clopenBandRieszRep ρ u.finiteClopen)`
of the clopen band `B_U = clopenBand ρ u.finiteClopen`. -/
noncomputable def finitePartRestrictSupCompletion [IsOrderedAddMonoid X] [IsOrderedModule ℝ X]
    (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    FuncSupCompletion (clopenBandRieszRep ρ u.finiteClopen) :=
  FuncSupCompletion.ofCInftyGe (g := u.finitePartRestrictCInfty) <| by
    obtain ⟨f, hf⟩ := u.exists_le
    refine ⟨⟨clopenBandProj ρ u.finiteClopen f,
      by rw [mem_clopenBand_iff_clopenBandProj_eq, clopenBandProj_idem]⟩,
      CInfty.le_def.mpr fun t ↦ ?_⟩
    rw [clopenBandRieszRep_apply, rieszRep_clopenBandProj,
      CInfty.restrictClopen_of_mem _ _ t.2, finitePartRestrictCInfty_apply]
    exact hf t.1

@[simp, grind =]
lemma finitePartRestrictSupCompletion_apply [IsOrderedAddMonoid X] [IsOrderedModule ℝ X]
    (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) (t : u.finiteClopen) :
    u.finitePartRestrictSupCompletion ρ t = u t.1 := rfl

/-- Restriction of the finite part of `u : FuncSupCompletion ρ` to `U = u.finiteClopen`, viewed in
the sup-completion `FuncSupCompletion (OrderDenseRieszRep.id u.finiteClopen)` of $C^\infty(U)$. -/
noncomputable def finitePartRestrictCInftySupCompletion {ρ : OrderDenseRieszRep K X}
    (u : FuncSupCompletion ρ) : FuncSupCompletion (OrderDenseRieszRep.id u.finiteClopen) :=
  FuncSupCompletion.ofCInftyGe ⟨u.finitePartRestrictCInfty, le_rfl⟩

@[simp, grind =]
lemma finitePartRestrictCInftySupCompletion_apply {ρ : OrderDenseRieszRep K X}
    (u : FuncSupCompletion ρ) (t : u.finiteClopen) :
    u.finitePartRestrictCInftySupCompletion t = u t.1 := rfl

end FinitePartRestriction

end FuncSupCompletion

/-! ### Part 2: Abstract Riesz Decomposition in Any Sup-Completion (`Lemma 8`) -/

namespace IsSupCompletion

section AbstractRieszDecomposition

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- **Lemma 8** (`\label{RDPs}`, `main.tex`, lines 600–630) in an arbitrary sup-completion `C`:
if `x, u, v : C` satisfy `0 ≤ v` and `x ≤ u + v`, then there exist `y, z : C` with `x = y + z`,
`y ≤ u`, and `z ≤ v`. -/
theorem exists_add_eq_of_le_add_cone {x u v : C} (hv : 0 ≤ v) (hle : x ≤ u + v) :
    ∃ y z : C, x = y + z ∧ y ≤ u ∧ z ≤ v := by
  let _ : IsArchimedeanLatticeGroup (InvertiblePart C) :=
    InvertiblePart.instIsArchimedeanLatticeGroup
  let ρ := maedaOgasawaraRep (InvertiblePart C)
  let J := supCompletionOrderIso (RieszEquiv.refl (X := InvertiblePart C))
    (FuncSupCompletion.invertiblePartEquiv ρ)
  have hv' : 0 ≤ J v := by simpa [map_zero] using J.toOrderIso.monotone hv
  have hle' : J x ≤ J u + J v := by
    simpa [ConeOrderIso.map_add] using J.toOrderIso.monotone hle
  obtain ⟨y', z', hsum, hy, hz⟩ := FuncSupCompletion.exists_add_eq_of_le_add hv' hle'
  refine ⟨J.symm y', J.symm z', ?_, ?_, ?_⟩
  · have h := congrArg J.symm hsum
    simpa [ConeOrderIso.map_add] using h
  · exact ((ConeOrderIso.map_le_iff J.symm).mpr hy).trans_eq (J.symm_apply_apply u)
  · exact ((ConeOrderIso.map_le_iff J.symm).mpr hz).trans_eq (J.symm_apply_apply v)

end AbstractRieszDecomposition

end IsSupCompletion

/-! ### Part 3: Infinite-Part Infimum (`[Azouzi:22, Thm. 19]`) and Theorem 9 (`\label{P-lambda}`) -/

namespace FuncSupCompletion

section PrincipalInfimumAndCriterion

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

private lemma eq_of_eqOn_dense_app {ρ : OrderDenseRieszRep K X} {u v : FuncSupCompletion ρ}
    {U : Set K} (hU : Dense U) (huv : ∀ t ∈ U, u t = v t) : u = v :=
  FuncSupCompletion.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU u.toContinuousMap.continuous v.toContinuousMap.continuous huv

/-- The positive excess `(u - r • e)⁺ := (u + ofX ρ (-(r • e))) ⊔ 0` in `FuncSupCompletion ρ`. -/
noncomputable def excessPosPart (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ)
    (e : X) (r : ℝ) : FuncSupCompletion ρ :=
  (u + FuncSupCompletion.ofX ρ (-(r • e))) ⊔ 0

lemma excessPosPart_def (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) (e : X) (r : ℝ) :
    excessPosPart ρ u e r = (u + FuncSupCompletion.ofX ρ (-(r • e))) ⊔ 0 := rfl

lemma excessPosPart_nonneg (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) (e : X) (r : ℝ) :
    0 ≤ excessPosPart ρ u e r := le_sup_right

private lemma ereal_coe_sup_zero (r : ℝ) : ((r : EReal) ⊔ 0) = ((max r 0 : ℝ) : EReal) := by
  rw [← EReal.coe_zero]
  rcases le_total r 0 with hle | hle
  · rw [sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr hle), max_eq_right hle]
  · rw [sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr hle), max_eq_left hle]

/-- For `0 ≤ e` and `0 < r`, `(u - r • e)⁺ = ((u ⊔ 0) - r • e)⁺` in `FuncSupCompletion ρ`. -/
theorem excessPosPart_eq_sup_zero (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ)
    {e : X} (he0 : 0 ≤ e) {r : ℝ} (hr : 0 < r) :
    excessPosPart ρ u e r = excessPosPart ρ (u ⊔ 0) e r := by
  have hD : Dense ({t : K | ⊥ < u t} ∩ (ρ e).finiteLocus) :=
    u.dense_gt_bot.inter_of_isOpen_left (ρ e).dense_finiteLocus u.isOpen_gt_bot
  refine eq_of_eqOn_dense_app hD fun t ⟨hu_bot, he_fin⟩ ↦ ?_
  have he_nn : (0 : EReal) ≤ ρ e t := by simpa using ρ.le_iff.mpr he0 t
  lift ρ e t to ℝ using ⟨he_fin.2, he_fin.1⟩ with re hre
  have hre_nn : 0 ≤ re := EReal.coe_nonneg.mp he_nn
  have hneg_val : FuncSupCompletion.ofX ρ (-(r • e)) t = ((-(r * re) : ℝ) : EReal) := by
    rw [ofX_apply, map_neg, map_smul, CInfty.neg_apply, CInfty.smul_apply, ← hre,
      ← EReal.coe_mul, ← EReal.coe_neg]
  have hneg_bot : ⊥ < FuncSupCompletion.ofX ρ (-(r • e)) t := by
    rw [hneg_val]; exact EReal.bot_lt_coe _
  have hu0_bot : ⊥ < (u ⊔ 0) t :=
    (EReal.bot_lt_coe 0).trans_le ((le_sup_right : (0 : FuncSupCompletion ρ) ≤ u ⊔ 0) t)
  change ((u + ofX ρ (-(r • e))) t) ⊔ 0 = (((u ⊔ 0) + ofX ρ (-(r • e))) t) ⊔ 0
  rw [add_apply_of_gt_bot hu_bot hneg_bot, add_apply_of_gt_bot hu0_bot hneg_bot, hneg_val,
    sup_apply, zero_apply]
  rcases eq_or_ne (u t) ⊤ with htop | hne_top
  · simp [htop]
  · lift u t to ℝ using ⟨hne_top, hu_bot.ne'⟩ with ru
    rw [ereal_coe_sup_zero ru, ← EReal.coe_add, ← EReal.coe_add,
      ereal_coe_sup_zero, ereal_coe_sup_zero]
    rcases le_total ru 0 with hle | hle
    · have h1 : ru + -(r * re) ≤ 0 := by nlinarith
      have h2 : max ru 0 + -(r * re) ≤ 0 := by rw [max_eq_right hle]; nlinarith
      rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_left hle]

/-- The clopen support of `u.infinitePart` equals `u.finiteClopenᶜ`. -/
@[simp]
theorem supportClopen_infinitePart (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    supportClopen u.infinitePart.toContinuousMap = u.finiteClopenᶜ := by
  apply SetLike.coe_injective
  have hset : {t : K | u.infinitePart.toContinuousMap t ≠ 0} = (u.finiteClopenᶜ : Set K) := by
    ext t
    change u.infinitePart t ≠ 0 ↔ t ∉ u.finiteClopen
    by_cases ht : t ∈ u.finiteClopen
    · simp [ht]
    · simp [ht]
  rw [coe_supportClopen, hset]
  exact (u.finiteClopenᶜ).isClosed.closure_eq

/-- Principal band projection along `u.infinitePart` agrees with
`clopenBandProj ρ u.finiteClopenᶜ`. -/
theorem principalBandOnX_infinitePart_eq_clopenBandProj (ρ : OrderDenseRieszRep K X)
    (u : FuncSupCompletion ρ) :
    principalBandOnX ρ u.infinitePart = clopenBandProj ρ u.finiteClopenᶜ := by
  rw [principalBandOnX_def, supportClopen_infinitePart]

private lemma finiteClopen_compl_le_supportClopen_excessPosPart (ρ : OrderDenseRieszRep K X)
    (u : FuncSupCompletion ρ) (e : X) (r : ℝ) :
    u.finiteClopenᶜ ≤ supportClopen (excessPosPart ρ u e r).toContinuousMap := by
  rw [← SetLike.coe_subset_coe, coe_supportClopen]
  have hsub : (u.finiteClopenᶜ : Set K) ∩ (ρ e).finiteLocus ⊆
      {t : K | (excessPosPart ρ u e r).toContinuousMap t ≠ 0} := by
    intro t ⟨htU, he_fin⟩
    have htU' : t ∉ u.finiteClopen := htU
    have hut : u t = ⊤ := apply_eq_top_of_notMem_finiteClopen htU'
    lift ρ e t to ℝ using ⟨he_fin.2, he_fin.1⟩ with re hre
    have hneg_val : FuncSupCompletion.ofX ρ (-(r • e)) t = ((-(r * re) : ℝ) : EReal) := by
      rw [ofX_apply, map_neg, map_smul, CInfty.neg_apply, CInfty.smul_apply, ← hre,
        ← EReal.coe_mul, ← EReal.coe_neg]
    have hneg_bot : ⊥ < FuncSupCompletion.ofX ρ (-(r • e)) t := by
      rw [hneg_val]; exact EReal.bot_lt_coe _
    have hu_bot : ⊥ < u t := by
      rw [hut]; exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
    change ((u + ofX ρ (-(r • e))) t) ⊔ 0 ≠ 0
    rw [add_apply_of_gt_bot hu_bot hneg_bot, hut, hneg_val,
      EReal.top_add_coe, sup_eq_left.mpr le_top]
    exact EReal.top_ne_zero
  have hd : Dense ((ρ e).finiteLocus) := (ρ e).dense_finiteLocus
  intro t ht
  rw [mem_closure_iff]
  intro O hO htO
  obtain ⟨s, ⟨hsO, hsU⟩, hs_fin⟩ :=
    hd.inter_open_nonempty (O ∩ (u.finiteClopenᶜ : Set K))
      (hO.inter u.finiteClopenᶜ.isOpen) ⟨t, htO, ht⟩
  exact ⟨s, hsO, hsub ⟨hsU, hs_fin⟩⟩

private lemma principalBandOnX_infinitePart_le_excessPosPart (ρ : OrderDenseRieszRep K X)
    (u : FuncSupCompletion ρ) {e : X} (he0 : 0 ≤ e) (r : ℝ) :
    principalBandOnX ρ u.infinitePart e ≤ principalBandOnX ρ (excessPosPart ρ u e r) e := by
  rw [principalBandOnX_infinitePart_eq_clopenBandProj, ← ρ.le_iff, CInfty.le_def]
  intro t
  rw [rieszRep_clopenBandProj, rieszRep_principalBandOnX]
  by_cases ht : t ∈ u.finiteClopenᶜ
  · have ht' : t ∈ supportClopen (excessPosPart ρ u e r).toContinuousMap :=
      finiteClopen_compl_le_supportClopen_excessPosPart ρ u e r ht
    rw [CInfty.restrictClopen_of_mem _ _ ht, CInfty.restrictClopen_of_mem _ _ ht']
  · rw [CInfty.restrictClopen_of_notMem _ _ ht]
    by_cases ht' : t ∈ supportClopen (excessPosPart ρ u e r).toContinuousMap
    · rw [CInfty.restrictClopen_of_mem _ _ ht']
      simpa using CInfty.le_def.mp (ρ.le_iff.mpr he0) t
    · rw [CInfty.restrictClopen_of_notMem _ _ ht']

private lemma clopenBandProj_le_self_of_nonneg (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    {e : X} (he0 : 0 ≤ e) : clopenBandProj ρ U e ≤ e := by
  rw [← ρ.le_iff, CInfty.le_def]
  intro t
  rw [rieszRep_clopenBandProj]
  by_cases ht : t ∈ U
  · rw [CInfty.restrictClopen_of_mem _ _ ht]
  · rw [CInfty.restrictClopen_of_notMem _ _ ht]
    simpa using CInfty.le_def.mp (ρ.le_iff.mpr he0) t

variable [IsOrderedAddMonoid X]

private lemma isGLB_principalBandOnX_infinitePart_of_nonneg (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    IsGLB {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e}
      (principalBandOnX ρ u.infinitePart e) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨r, _, rfl⟩
    exact principalBandOnX_infinitePart_le_excessPosPart ρ u (isWeakUnit_iff.mp he).1 r
  · rw [← ρ.le_iff, CInfty.le_def]
    have hO₁_open : IsOpen {t : K | u t < ⊤} := isOpen_Iio.preimage u.toContinuousMap.continuous
    have hO₂_open : IsOpen (u.finiteClopenᶜ : Set K) := u.finiteClopenᶜ.isOpen
    have hO₁₂_dense : Dense ({t : K | u t < ⊤} ∪ (u.finiteClopenᶜ : Set K)) := by
      rw [dense_iff_inter_open]
      intro O hO ⟨t₀, ht₀O⟩
      by_cases ht₀U : t₀ ∈ u.finiteClopen
      · have ht₀_cl : t₀ ∈ closure {t : K | u t < ⊤} := by
          rwa [← coe_finiteClopen u]
        obtain ⟨t₁, ht₁O, ht₁lt⟩ := mem_closure_iff.mp ht₀_cl O hO ht₀O
        exact ⟨t₁, ht₁O, Or.inl ht₁lt⟩
      · have ht₀_compl : t₀ ∈ (u.finiteClopenᶜ : Set K) := ht₀U
        exact ⟨t₀, ht₀O, Or.inr ht₀_compl⟩
    have hDe_open : IsOpen {t : K | 0 < ρ e t ∧ ρ e t < ⊤} :=
      (isOpen_Ioi.preimage (ρ e).toContinuousMap.continuous).inter
        (isOpen_Iio.preimage (ρ e).toContinuousMap.continuous)
    have hDe_dense : Dense {t : K | 0 < ρ e t ∧ ρ e t < ⊤} :=
      ρ.dense_pos_lt_top_of_isWeakUnit he
    have hD : Dense (({t : K | u t < ⊤} ∪ (u.finiteClopenᶜ : Set K)) ∩
        {t : K | 0 < ρ e t ∧ ρ e t < ⊤}) :=
      hO₁₂_dense.inter_of_isOpen_left hDe_dense (hO₁_open.union hO₂_open)
    refine fun t ↦ closure_minimal (fun s hs ↦ ?_)
      (isClosed_le (ρ y).toContinuousMap.continuous
        (ρ (principalBandOnX ρ u.infinitePart e)).toContinuousMap.continuous) (hD t)
    rcases hs with ⟨hs₁ | hs₂, hs_e⟩
    · have hs₁_lt : u s < ⊤ := hs₁
      have hs_nn : (0 : EReal) ≤ u s := hu s
      lift u s to ℝ using ⟨hs₁_lt.ne, ((EReal.bot_lt_coe 0).trans_le hs_nn).ne'⟩ with ru hru
      lift ρ e s to ℝ using ⟨hs_e.2.ne, ((EReal.bot_lt_coe 0).trans hs_e.1).ne'⟩ with re hre
      have hru_nn : 0 ≤ ru := EReal.coe_nonneg.mp hs_nn
      have hre_pos : 0 < re := EReal.coe_pos.mp (hre ▸ hs_e.1)
      let r : ℝ := 2 * (ru + 1) / re
      have hr_pos : 0 < r := div_pos (by linarith) hre_pos
      let W : Set K := {q : K | u q < ((ru + 1 : ℝ) : EReal)} ∩
        {q : K | ((re / 2 : ℝ) : EReal) < ρ e q ∧ ρ e q < ((re + 1 : ℝ) : EReal)}
      have hW_open : IsOpen W :=
        (isOpen_Iio.preimage u.toContinuousMap.continuous).inter
          ((isOpen_Ioi.preimage (ρ e).toContinuousMap.continuous).inter
            (isOpen_Iio.preimage (ρ e).toContinuousMap.continuous))
      have hsW : s ∈ W := by
        refine ⟨?_, ?_, ?_⟩
        · change u s < ((ru + 1 : ℝ) : EReal)
          rw [← hru]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        · rw [← hre]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        · rw [← hre]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hW_zero : ∀ q ∈ W, (excessPosPart ρ u e r).toContinuousMap q = 0 := by
        intro q ⟨hq_u, hq_e1, hq_e2⟩
        have hq_ult : u q < ((ru + 1 : ℝ) : EReal) := hq_u
        have hq_e1_lt : ((re / 2 : ℝ) : EReal) < ρ e q := hq_e1
        have hq_e2_lt : ρ e q < ((re + 1 : ℝ) : EReal) := hq_e2
        have hq_unn : (0 : EReal) ≤ u q := hu q
        have hq_ubot : ⊥ < u q := (EReal.bot_lt_coe 0).trans_le hq_unn
        have hq_ebot : ⊥ < ρ e q := (EReal.bot_lt_coe (re / 2)).trans hq_e1_lt
        lift u q to ℝ using ⟨(hq_ult.trans (EReal.coe_lt_top _)).ne, hq_ubot.ne'⟩ with rqu hqu
        lift ρ e q to ℝ using ⟨(hq_e2_lt.trans (EReal.coe_lt_top _)).ne, hq_ebot.ne'⟩ with rqe hrqe
        have hrqu_lt : rqu < ru + 1 := EReal.coe_lt_coe_iff.mp hq_ult
        have hrqe_gt : re / 2 < rqe := EReal.coe_lt_coe_iff.mp hq_e1_lt
        have hneg_val : FuncSupCompletion.ofX ρ (-(r • e)) q = ((-(r * rqe) : ℝ) : EReal) := by
          rw [ofX_apply, map_neg, map_smul, CInfty.neg_apply, CInfty.smul_apply, ← hrqe,
            ← EReal.coe_mul, ← EReal.coe_neg]
        have hneg_bot : ⊥ < FuncSupCompletion.ofX ρ (-(r • e)) q := by
          rw [hneg_val]; exact EReal.bot_lt_coe _
        have hq_ubot' : ⊥ < u q := by rw [← hqu]; exact EReal.bot_lt_coe rqu
        change ((u + ofX ρ (-(r • e))) q) ⊔ 0 = 0
        rw [add_apply_of_gt_bot hq_ubot' hneg_bot, ← hqu, hneg_val, ← EReal.coe_add]
        have hprod : r * rqe > ru + 1 := by
          have h1 : r * rqe > r * (re / 2) := mul_lt_mul_of_pos_left hrqe_gt hr_pos
          have h2 : r * (re / 2) = ru + 1 := by
            dsimp [r]; field_simp [hre_pos.ne']
          linarith
        exact sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr (by linarith))
      have hs_not : s ∉ supportClopen (excessPosPart ρ u e r).toContinuousMap := by
        rw [← SetLike.mem_coe, coe_supportClopen, mem_closure_iff]; push Not
        refine ⟨W, hW_open, hsW, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
        rintro q ⟨hqW, hqne⟩
        exact hqne (hW_zero q hqW)
      have hy_le : y ≤ principalBandOnX ρ (excessPosPart ρ u e r) e :=
        hy ⟨r, hr_pos, rfl⟩
      have hys0 : ρ y s ≤ 0 := by
        have h := CInfty.le_def.mp (ρ.le_iff.mpr hy_le) s
        rwa [rieszRep_principalBandOnX_apply_of_notMem ρ _ e hs_not] at h
      have hs_not_fin : s ∉ u.finiteClopenᶜ := fun h ↦ h (mem_finiteClopen_of_lt_top hs₁)
      change ρ y s ≤ ρ (principalBandOnX ρ u.infinitePart e) s
      rw [principalBandOnX_infinitePart_eq_clopenBandProj, rieszRep_clopenBandProj,
        CInfty.restrictClopen_of_notMem _ _ hs_not_fin]
      exact hys0
    · have hy_le : y ≤ principalBandOnX ρ (excessPosPart ρ u e 1) e := hy ⟨1, zero_lt_one, rfl⟩
      have h1 : y ≤ e := by
        rw [principalBandOnX_def] at hy_le
        exact hy_le.trans (clopenBandProj_le_self_of_nonneg ρ _ (isWeakUnit_iff.mp he).1)
      have hs₂' : s ∈ u.finiteClopenᶜ := hs₂
      change ρ y s ≤ ρ (principalBandOnX ρ u.infinitePart e) s
      rw [principalBandOnX_infinitePart_eq_clopenBandProj, rieszRep_clopenBandProj,
        CInfty.restrictClopen_of_mem _ _ hs₂']
      exact CInfty.le_def.mp (ρ.le_iff.mpr h1) s

omit [IsOrderedAddMonoid X] in
private lemma finiteClopen_sup_zero (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    (u ⊔ 0).finiteClopen = u.finiteClopen := by
  apply SetLike.coe_injective
  have hset : {t : K | (u ⊔ 0) t < ⊤} = {t : K | u t < ⊤} := by
    ext t; simp [lt_top_iff_ne_top.mpr EReal.zero_ne_top]
  rw [coe_finiteClopen, coe_finiteClopen, hset]

omit [IsOrderedAddMonoid X] in
private lemma infinitePart_sup_zero (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    (u ⊔ 0).infinitePart = u.infinitePart := by
  refine DFunLike.ext _ _ fun t ↦ ?_
  by_cases ht : t ∈ u.finiteClopen
  · have ht' : t ∈ (u ⊔ 0).finiteClopen := by rwa [finiteClopen_sup_zero]
    rw [infinitePart_apply_of_mem ht', infinitePart_apply_of_mem ht]
  · have ht' : t ∉ (u ⊔ 0).finiteClopen := by rwa [finiteClopen_sup_zero]
    rw [infinitePart_apply_of_notMem ht', infinitePart_apply_of_notMem ht]

/-- **`[Azouzi:22, Thm. 19]`** (`main.tex`, lines 658–665): for any weak order unit `e` in `X` and
any `u : FuncSupCompletion ρ` (in particular `0 ≤ u`), `principalBandOnX ρ u.infinitePart e` is the
greatest lower bound of
`{principalBandOnX ρ ((u + ofX ρ (-(r • e))) ⊔ 0) e | r : ℝ, 0 < r}` in `X`. -/
theorem isGLB_principalBandOnX_infinitePart (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    IsGLB {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e}
      (principalBandOnX ρ u.infinitePart e) := by
  have hset : {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e} =
      {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ (u ⊔ 0) e r) e} := by
    ext x
    exact exists_congr fun r ↦ and_congr_right fun hr ↦
      by rw [excessPosPart_eq_sup_zero ρ u (isWeakUnit_iff.mp he).1 hr]
  rw [hset, ← infinitePart_sup_zero ρ u]
  exact isGLB_principalBandOnX_infinitePart_of_nonneg ρ he le_sup_right

/-- **`[Azouzi:22, Thm. 19]`** (`sInf` form in `X`, `main.tex`, lines 658–665): if `e` is a weak
unit in `X` and `u : FuncSupCompletion ρ`, then
`principalBandOnX ρ u.infinitePart e =
  sInf {principalBandOnX ρ ((u + ofX ρ (-(r • e))) ⊔ 0) e | r > 0}`. -/
theorem principalBandOnX_infinitePart_eq_sInf (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    principalBandOnX ρ u.infinitePart e =
      sInf {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e} :=
  ((isGLB_principalBandOnX_infinitePart ρ he u).csInf_eq
    ⟨principalBandOnX ρ (excessPosPart ρ u e 1) e, 1, zero_lt_one, rfl⟩).symm

/-- `IsSupCompletion.infC` form in `FuncSupCompletion ρ` of `[Azouzi:22, Thm. 19]`. -/
theorem ofX_principalBandOnX_infinitePart_eq_infC (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    FuncSupCompletion.ofX ρ (principalBandOnX ρ u.infinitePart e) =
      IsSupCompletion.infC
        {w : FuncSupCompletion ρ |
          ∃ r : ℝ, 0 < r ∧
            w = FuncSupCompletion.ofX ρ
              (principalBandOnX ρ (excessPosPart ρ u e r) e)} := by
  have hglb : IsGLB
      {w : FuncSupCompletion ρ |
        ∃ r : ℝ, 0 < r ∧
          w = FuncSupCompletion.ofX ρ (principalBandOnX ρ (excessPosPart ρ u e r) e)}
      (FuncSupCompletion.ofX ρ (principalBandOnX ρ u.infinitePart e)) := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact ofX_le_ofX.mpr ((isGLB_principalBandOnX_infinitePart ρ he u).1 ⟨r, hr, rfl⟩)
    · have hw_le : w ≤ FuncSupCompletion.ofX ρ (principalBandOnX ρ (excessPosPart ρ u e 1) e) :=
        hw ⟨1, zero_lt_one, rfl⟩
      have hw_e : w ≤ FuncSupCompletion.ofX ρ e := by
        refine hw_le.trans (ofX_le_ofX.mpr ?_)
        rw [principalBandOnX_def]
        exact clopenBandProj_le_self_of_nonneg ρ _ (isWeakUnit_iff.mp he).1
      have hw_unit : IsAddUnit w :=
        IsSupCompletion.isAddUnit_of_le ((isAddUnit_iff_mem_range_ofX _).mpr ⟨e, rfl⟩) hw_e
      obtain ⟨y, rfl⟩ := (isAddUnit_iff_mem_range_ofX w).mp hw_unit
      exact ofX_le_ofX.mpr ((isGLB_principalBandOnX_infinitePart ρ he u).2
        (by rintro _ ⟨r, hr, rfl⟩; exact ofX_le_ofX.mp (hw ⟨r, hr, rfl⟩)))
  have hbdd : BddBelow
      {w : FuncSupCompletion ρ |
        ∃ r : ℝ, 0 < r ∧
          w = FuncSupCompletion.ofX ρ (principalBandOnX ρ (excessPosPart ρ u e r) e)} := by
    refine ⟨(0 : FuncSupCompletion ρ), ?_⟩
    rintro _ ⟨r, _, rfl⟩
    rw [← ofX_zero ρ, ofX_le_ofX, ← ρ.le_iff, map_zero, rieszRep_principalBandOnX, CInfty.le_def]
    intro t
    by_cases ht : t ∈ supportClopen (excessPosPart ρ u e r).toContinuousMap
    · rw [CInfty.restrictClopen_of_mem _ _ ht]
      simpa using CInfty.le_def.mp (ρ.le_iff.mpr (isWeakUnit_iff.mp he).1) t
    · rw [CInfty.restrictClopen_of_notMem _ _ ht]
      exact le_rfl
  exact (IsSupCompletion.infC_eq_of_isGLB hbdd hglb).symm

/-- **Theorem 9** (`\label{P-lambda}`, `main.tex`, lines 632–656, `[Azouzi:19]`): let `e` be a
weak order unit in `X` and `u : FuncSupCompletion ρ`. Then `u` does not belong to `CInfty K` if
and only if `0 < sInf {principalBandOnX ρ ((u + ofX ρ (-(r • e))) ⊔ 0) e | r : ℝ, 0 < r}`. -/
theorem not_mem_cInfty_iff_lt_sInf_principalBandOnX (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    (¬ ∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap) ↔
      0 < sInf {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e} := by
  rw [← principalBandOnX_infinitePart_eq_sInf ρ he u, exists_cInfty_eq_iff_infinitePart_eq_zero,
    infinitePart_eq_zero_iff_finiteClopen_eq_top, principalBandOnX_infinitePart_eq_clopenBandProj]
  have hnonneg : 0 ≤ clopenBandProj ρ u.finiteClopenᶜ e := by
    rw [← ρ.le_iff, map_zero, rieszRep_clopenBandProj, CInfty.le_def]
    intro t
    by_cases ht : t ∈ u.finiteClopenᶜ
    · rw [CInfty.restrictClopen_of_mem _ _ ht]
      simpa using CInfty.le_def.mp (ρ.le_iff.mpr (isWeakUnit_iff.mp he).1) t
    · rw [CInfty.restrictClopen_of_notMem _ _ ht]
      exact le_rfl
  refine ⟨fun hne ↦ lt_of_le_of_ne hnonneg fun h0 ↦ hne ?_, fun hpos htop ↦ ?_⟩
  · have hcompl_bot : u.finiteClopenᶜ = ⊥ := by
      by_contra hnbot
      have hex_t₀ : ∃ t₀ : K, t₀ ∈ (u.finiteClopenᶜ : Set K) := by
        by_contra! hall
        exact hnbot (SetLike.coe_injective (by
          ext t
          rw [Clopens.coe_compl, Clopens.coe_bot, Set.mem_compl_iff, Set.mem_empty_iff_false,
            iff_false, not_not]
          by_contra ht
          have hmem : t ∈ (u.finiteClopenᶜ : Set K) := ht
          exact hall t hmem))
      obtain ⟨t₀, ht₀⟩ := hex_t₀
      obtain ⟨t₁, ht₁U, ht₁_pos⟩ :=
        (ρ.dense_pos_of_isWeakUnit he).inter_open_nonempty (u.finiteClopenᶜ : Set K)
          u.finiteClopenᶜ.isOpen ⟨t₀, ht₀⟩
      have h1 : ρ (clopenBandProj ρ u.finiteClopenᶜ e) t₁ = 0 := by
        rw [← h0, map_zero, CInfty.zero_apply]
      have ht₁U' : t₁ ∈ u.finiteClopenᶜ := ht₁U
      rw [rieszRep_clopenBandProj, CInfty.restrictClopen_of_mem _ _ ht₁U'] at h1
      exact ht₁_pos.ne' h1
    exact (compl_compl u.finiteClopen).symm.trans ((congrArg compl hcompl_bot).trans compl_bot)
  · rw [htop, compl_top] at hpos
    have h0 : clopenBandProj ρ (⊥ : Clopens K) e = 0 := ρ.injective <| DFunLike.ext _ _ fun t ↦ by
      rw [rieszRep_clopenBandProj, map_zero, CInfty.zero_apply,
        CInfty.restrictClopen_of_notMem _ _ (fun h ↦ h)]
    exact hpos.ne' h0

/-- Variant of **Theorem 9** (`\label{P-lambda}`) phrased via membership in the range of
`FuncSupCompletion.ofCInftyGe`. -/
theorem not_mem_range_ofCInftyGe_iff_lt_sInf_principalBandOnX (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    (¬ ∃ (g : CInfty K) (hg : ∃ f : X, ρ f ≤ g), FuncSupCompletion.ofCInftyGe hg = u) ↔
      0 < sInf {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e} := by
  have heq : (∃ (g : CInfty K) (hg : ∃ f : X, ρ f ≤ g), FuncSupCompletion.ofCInftyGe hg = u) ↔
      (∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap) := by
    refine ⟨fun ⟨g, _, hgu⟩ ↦ ⟨g, congrArg toContinuousMap hgu⟩, fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨f, hf⟩ := u.exists_le
    have hfg : ρ f ≤ g := CInfty.le_def.mpr fun t ↦ (hf t).trans_eq (DFunLike.congr_fun hg.symm t)
    exact ⟨g, ⟨f, hfg⟩, FuncSupCompletion.ext hg⟩
  rw [heq]
  exact not_mem_cInfty_iff_lt_sInf_principalBandOnX ρ he u

/-- `IsSupCompletion.infC` form in `FuncSupCompletion ρ` of **Theorem 9** (`\label{P-lambda}`). -/
theorem not_mem_cInfty_iff_lt_infC_principalBandOnX (ρ : OrderDenseRieszRep K X)
    {e : X} (he : IsWeakUnit e) (u : FuncSupCompletion ρ) :
    (¬ ∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap) ↔
      0 < IsSupCompletion.infC
        {w : FuncSupCompletion ρ |
          ∃ r : ℝ, 0 < r ∧
            w = FuncSupCompletion.ofX ρ
              (principalBandOnX ρ (excessPosPart ρ u e r) e)} := by
  rw [not_mem_cInfty_iff_lt_sInf_principalBandOnX ρ he u,
    ← ofX_principalBandOnX_infinitePart_eq_infC ρ he u,
    principalBandOnX_infinitePart_eq_sInf ρ he u]
  simpa using (ofX_lt_ofX (ρ := ρ)
    (f := 0)
    (g := sInf {x : X | ∃ r : ℝ, 0 < r ∧ x = principalBandOnX ρ (excessPosPart ρ u e r) e})).symm

end PrincipalInfimumAndCriterion

end FuncSupCompletion

/-! ### Intrinsic Universal-Completion Membership in `IsSupCompletion` -/

namespace IsSupCompletion

section UniversalMembership

/-- Intrinsic characterization of membership in the universal completion $X^u$ inside an abstract
sup-completion `C` of `X = InvertiblePart C`: `u : C` belongs to $X^u$ iff `u ⊔ 0` dominates no
non-zero Archimedean-unbounded sequence `n • (x : C)` (`0 ≤ x : InvertiblePart C`). -/
def IsUniversalElem {C : Type*} [AddCommMonoid C] [Lattice C] (u : C) : Prop :=
  ∀ x : InvertiblePart C, 0 ≤ x → (∀ n : ℕ, n • (x : C) ≤ u ⊔ 0) → x = 0

lemma isUniversalElem_def {C : Type*} [AddCommMonoid C] [Lattice C] (u : C) :
    IsUniversalElem u ↔
      ∀ x : InvertiblePart C, 0 ≤ x → (∀ n : ℕ, n • (x : C) ≤ u ⊔ 0) → x = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isUniversalElem_iff {C : Type*} [AddCommMonoid C] [Lattice C] {u : C} :
    IsUniversalElem u ↔
      ∀ x : InvertiblePart C, 0 ≤ x → (∀ n : ℕ, n • (x : C) ≤ u ⊔ 0) → x = 0 :=
  Iff.rfl

end UniversalMembership

end IsSupCompletion

namespace FuncSupCompletion

section UniversalMembershipEquiv

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

private lemma nsmul_ofX (ρ : OrderDenseRieszRep K X) (n : ℕ) (f : X) :
    n • FuncSupCompletion.ofX ρ f = FuncSupCompletion.ofX ρ (n • f) := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ofX_add, ih]

/-- Under any order-dense Riesz representation `ρ : OrderDenseRieszRep K X`, an element
`u : FuncSupCompletion ρ` satisfies the intrinsic universal-completion predicate
`IsSupCompletion.IsUniversalElem u` if and only if `u` lies in `CInfty K`. -/
theorem isUniversalElem_iff_exists_cInfty (ρ : OrderDenseRieszRep K X) (u : FuncSupCompletion ρ) :
    IsSupCompletion.IsUniversalElem u ↔
      ∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap := by
  refine ⟨fun huniv ↦ ?_, fun ⟨g, hg⟩ x hx0 hbound ↦ ?_⟩
  · rw [exists_cInfty_eq_iff_infinitePart_eq_zero, infinitePart_eq_zero_iff_finiteClopen_eq_top]
    by_contra hntop
    have hnbot : u.finiteClopenᶜ ≠ ⊥ := fun hbot ↦
      hntop ((compl_compl u.finiteClopen).symm.trans ((congrArg compl hbot).trans compl_bot))
    have hex_t₀ : ∃ t₀ : K, t₀ ∈ (u.finiteClopenᶜ : Set K) := by
      by_contra! hall
      exact hnbot (SetLike.coe_injective (by
        ext t
        rw [Clopens.coe_compl, Clopens.coe_bot, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_not]
        by_contra ht
        have hmem : t ∈ (u.finiteClopenᶜ : Set K) := ht
        exact hall t hmem))
    obtain ⟨t₀, ht₀⟩ := hex_t₀
    have hcl_pos : (0 : CInfty K) < CInfty.clopenIndicator u.finiteClopenᶜ := by
      refine lt_of_le_of_ne (fun t ↦ by by_cases ht : t ∈ u.finiteClopenᶜ <;> simp [ht]) fun h0 ↦ ?_
      have ht₀' : t₀ ∈ u.finiteClopenᶜ := ht₀
      have h1 : (0 : CInfty K) t₀ = CInfty.clopenIndicator u.finiteClopenᶜ t₀ :=
        DFunLike.congr_fun h0 t₀
      simp [ht₀'] at h1
    obtain ⟨f, hf_pos, hf_le⟩ := ρ.exists_pos_le hcl_pos
    have hf0 : 0 ≤ f := ρ.le_iff.mp (by simpa using hf_pos.le)
    have hf_ne : f ≠ 0 := fun h0 ↦ hf_pos.ne' (by simp [h0])
    let x : InvertiblePart (FuncSupCompletion ρ) := FuncSupCompletion.invertiblePartEquiv ρ f
    have hx0 : 0 ≤ x := by
      rw [← map_zero (FuncSupCompletion.invertiblePartEquiv ρ)]
      exact (FuncSupCompletion.invertiblePartEquiv ρ).map_rel_iff'.mpr hf0
    have hbound : ∀ n : ℕ, n • (x : FuncSupCompletion ρ) ≤ u ⊔ 0 := fun n t ↦ by
      rw [invertiblePartEquiv_apply_val, nsmul_ofX]
      change (ofX ρ (n • f)) t ≤ (u ⊔ 0) t
      rw [ofX_apply, ← Nat.cast_smul_eq_nsmul ℝ n f, map_smul, CInfty.smul_apply]
      by_cases ht : t ∈ u.finiteClopenᶜ
      · rw [sup_apply, apply_eq_top_of_notMem_finiteClopen ht, top_sup_eq]
        exact le_top
      · have hft0 : ρ f t = 0 :=
          le_antisymm ((hf_le t).trans_eq (CInfty.clopenIndicator_of_notMem _ ht))
            (by simpa using CInfty.le_def.mp (ρ.le_iff.mpr hf0) t)
        rw [hft0, mul_zero]
        exact (le_sup_right : (0 : FuncSupCompletion ρ) ≤ u ⊔ 0) t
    have hx_eq0 := huniv x hx0 hbound
    exact hf_ne ((FuncSupCompletion.invertiblePartEquiv ρ).injective
      (hx_eq0.trans (map_zero _).symm))
  · obtain ⟨f, hf⟩ := (isAddUnit_iff_mem_range_ofX x.val).mp x.isAddUnit
    have hf0 : 0 ≤ f := (ofX_le_ofX (ρ := ρ)).mp
      (by rw [ofX_zero, hf]; exact InvertiblePart.val_le_val.mpr hx0)
    have hρf0 : 0 ≤ ρ f := by simpa using ρ.le_iff.mpr hf0
    have hbound_c : ∀ n : ℕ, n • ρ f ≤ g ⊔ 0 := fun n ↦ by
      have h := hbound n
      rw [← hf, nsmul_ofX] at h
      refine CInfty.le_def.mpr fun t ↦ ?_
      have ht : ofX ρ (n • f) t ≤ (u ⊔ 0) t := h t
      rw [ofX_apply, ← Nat.cast_smul_eq_nsmul ℝ n f, map_smul, CInfty.smul_apply,
        sup_apply, ← toContinuousMap_apply, ← hg] at ht
      rw [← Nat.cast_smul_eq_nsmul ℝ n (ρ f), CInfty.smul_apply, CInfty.sup_apply]
      exact ht
    have hρf_eq0 : ρ f = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hρf0 le_sup_right hbound_c
    have hf_eq0 : f = 0 := ρ.injective (hρf_eq0.trans (map_zero ρ).symm)
    exact InvertiblePart.ext (by rw [← hf, hf_eq0, ofX_zero, InvertiblePart.val_zero])

end UniversalMembershipEquiv

end FuncSupCompletion

end Papers.arxiv_2306_06248

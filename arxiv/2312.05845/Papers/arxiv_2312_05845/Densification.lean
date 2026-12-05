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

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Encodable
public import Papers.arxiv_2312_05845.BaldiTerui
public import Papers.arxiv_2312_05845.BunchExtensions
public import Papers.arxiv_2312_05845.MacNeilleFLe
public import Papers.arxiv_2312_05845.Semilinearity

import Mathlib.Algebra.Order.Group.Defs

/-!
# Densification of Odd Involutive $\mathrm{FL}_e$-Varieties (Theorem 4.4 and Corollary 4.5)

This module formalizes Theorem 4.4 (`EzaTuTtIDENSIFIABLE`, lines 1695–1931) and
Corollary 4.5 (`EzaTuTtIDENSIFIABLEchains`, lines 1936–1944) of Sándor Jenei,
*"Densification in classes of involutive commutative residuated lattices"* (`arXiv:2312.05845`).
(See `BoundedDensification` for Remark 4.6 and Corollary 4.7.)

## Main declarations

- `isIdempSymmetric_chainCarrier_iff`, `isIdempSymmetric_iff_of_fleIso`,
  `isIdempSymmetric_insertAbove_iff`, `isIdempSymmetric_insertBelow_iff`: characterization of
  idempotent symmetry on bunch chains via $\kappa_J = \emptyset$ and preservation under
  $\mathcal{X}_{v^\star}$ / $\mathcal{X}_{v_\star}$.
- `isGap_falsum_one_of_isEvenFLe`, `no_dense_fleEmbedding_of_isEvenFLe`,
  `no_densifiable_subclass_of_I01_containing_Ic1`, `no_densifiable_variety_of_I01_containing_Ic1`:
  first part of Theorem 4.3 showing that no subclass of $\mathfrak{I}_{\mathfrak{01}}$ containing
  an even chain is densifiable.
- `gap_fill_chainCarrier`, `isDensifiable_semilinearOddInvolutiveFLeVariety`,
  `isDensifiable_idempSymmSemilinearOddInvolutiveFLeVariety`: second part of Theorem 4.3 proving
  densifiability of $\mathfrak{I}^{\mathfrak{sl}}_{\mathfrak{0}}$ and
  $\mathfrak{I}^{\mathfrak{sl}}_{\mathfrak{0},\mathfrak{symm}}$.
- `exists_countable_dense_oddInvolutive_chain`, `exists_countable_dense_idempSymm_chain`:
  Corollary 4.4 embedding every countable chain in $\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0}}$
  (resp. $\mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$) into a countable dense
  chain in the same class.

## Source correspondence

- `IULfp_SSC.tex` (Section 4, lines 1695–1944):
  - Theorem 4.4 (`EzaTuTtIDENSIFIABLE`, lines 1695–1931).
  - Corollary 4.5 (`EzaTuTtIDENSIFIABLEchains`, lines 1936–1944).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

open FirstOrder FirstOrder.Language

universe u v w

section IdempotentSymmetry

/-- Idempotent symmetry of `ChainCarrier ℬ` is equivalent to having an empty $\kappa_J$
partition ($\forall u \in \kappa,\; u \notin \kappa_J$). -/
theorem isIdempSymmetric_chainCarrier_iff (ℬ : BunchOfLayerGroups.{u, v}) :
    IsIdempSymmetric (ChainCarrier ℬ) ↔ ∀ u : ℬ.κ, ℬ.part u ≠ .J := by
  constructor
  · intro hsymm u hu
    have hid : (⟨u, .grp 1⟩ : ChainCarrier ℬ) * ⟨u, .grp 1⟩ = ⟨u, .grp 1⟩ :=
      ChainCarrier.layer_idemp_eq u
    have hrc := hsymm ⟨u, .grp 1⟩ hid
    have hres : resCompl (⟨u, .grp 1⟩ : ChainCarrier ℬ) = ⟨u, .grp (lowerNeighbor 1)⟩ := by
      rw [ChainCarrier.resCompl_eq_chainResCompl, chainResCompl_grp_kappaJ hu, inv_one]
    rw [hres, ChainCarrier.mk_mul_mk] at hrc
    have hgam := congrArg LayerElem.gamma (eq_of_heq (Sigma.mk.inj hrc).2)
    simp only [gamma_layerMul, LayerElem.gamma_grp] at hgam
    have hln : lowerNeighbor (1 : ℬ.G u) = 1 :=
      mul_right_cancel (b := lowerNeighbor (1 : ℬ.G u)) (hgam.trans (one_mul _).symm)
    exact (ℬ.discrete_of_kappaJ hu 1).1.ne hln
  · intro hnoJ x hx
    rcases x with ⟨u, ex⟩
    have hmul : (⟨u, ex⟩ : ChainCarrier ℬ) * ⟨u, ex⟩ = ⟨u, layerMul ex ex⟩ :=
      ChainCarrier.mk_mul_mk ex ex
    rw [hmul] at hx
    have hgam : ex.gamma * ex.gamma = ex.gamma := by
      simpa only [gamma_layerMul] using congrArg LayerElem.gamma (eq_of_heq (Sigma.mk.inj hx).2)
    have h1 : ex.gamma = 1 :=
      mul_right_cancel (b := ex.gamma) (hgam.trans (one_mul _).symm)
    rcases hpu : ℬ.part u with _ | _ | _
    · cases ex with
      | dot hu _ => rw [hpu] at hu; cases hu
      | grp g =>
        rw [LayerElem.gamma_grp] at h1; subst h1
        have hres : resCompl (⟨u, .grp 1⟩ : ChainCarrier ℬ) = ⟨u, .grp 1⟩ := by
          rw [ChainCarrier.resCompl_eq_chainResCompl, chainResCompl_grp_kappaO hpu, inv_one]
        rw [hres, ChainCarrier.layer_idemp_eq]
    · exact False.elim (hnoJ u hpu)
    · cases ex with
      | grp g =>
        rw [LayerElem.gamma_grp] at h1; subst h1
        have hres : resCompl (⟨u, .grp 1⟩ : ChainCarrier ℬ) = ⟨u, .dot hpu 1⟩ := by
          rw [ChainCarrier.resCompl_eq_chainResCompl,
            chainResCompl_grp_mem_H hpu (Subgroup.one_mem _)]
          congr 2; exact Subtype.ext inv_one
        rw [hres, ChainCarrier.mk_mul_mk]
        congr 1; apply LayerElem.ext_iff.mpr
        exact ⟨by simp, by simp [isDot_layerMul_iff, hpu]⟩
      | dot hu a =>
        have ha : a = 1 := Subtype.ext h1
        subst ha
        have hres : resCompl (⟨u, .dot hu 1⟩ : ChainCarrier ℬ) = ⟨u, .grp 1⟩ := by
          rw [ChainCarrier.resCompl_eq_chainResCompl, chainResCompl_dot hu]
          congr 2; exact inv_one
        rw [hres, ChainCarrier.layer_idemp_eq]

/-- `IsIdempSymmetric` is preserved and reflected by `FLeIso`. -/
theorem isIdempSymmetric_iff_of_fleIso {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (e : FLeIso X Y) : IsIdempSymmetric X ↔ IsIdempSymmetric Y := by
  constructor
  · intro hX y hy
    have hx : e.symm y * e.symm y = e.symm y := by
      rw [← e.symm.map_mul, hy]
    have h1 := hX (e.symm y) hx
    have h2 := congrArg e.toFLeEmbedding h1
    rw [e.toFLeEmbedding.map_mul, e.toFLeEmbedding.map_resCompl] at h2
    have he : e.toFLeEmbedding (e.symm y) = y := e.toEquiv.apply_symm_apply y
    rwa [he] at h2
  · intro hY x hx
    have hy : e x * e x = e x := by rw [← e.map_mul, hx]
    have h1 := hY (e x) hy
    refine e.toEquiv.injective ?_
    change e.toFLeEmbedding (resCompl x * resCompl x) = e.toFLeEmbedding (resCompl x)
    rw [e.toFLeEmbedding.map_mul, e.toFLeEmbedding.map_resCompl]
    exact h1

/-- `insertAboveBunch ℬ v hv` preserves idempotent symmetry (empty $\kappa_J$). -/
theorem isIdempSymmetric_insertAbove_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : ℬ.part v ≠ .J) :
    IsIdempSymmetric (ChainCarrier (insertAboveBunch ℬ v hv)) ↔
      IsIdempSymmetric (ChainCarrier ℬ) := by
  rw [isIdempSymmetric_chainCarrier_iff, isIdempSymmetric_chainCarrier_iff]
  refine ⟨fun h u ↦ h (.old u), fun h w ↦ ?_⟩
  cases w with
  | old u => exact h u
  | star => simp

/-- `insertBelowBunch ℬ v hv` preserves idempotent symmetry (empty $\kappa_J$). -/
theorem isIdempSymmetric_insertBelow_iff (ℬ : BunchOfLayerGroups.{u, v}) (v : ℬ.κ)
    (hv : (⊥ : ℬ.κ) < v) :
    IsIdempSymmetric (ChainCarrier (insertBelowBunch ℬ v hv)) ↔
      IsIdempSymmetric (ChainCarrier ℬ) := by
  rw [isIdempSymmetric_chainCarrier_iff, isIdempSymmetric_chainCarrier_iff]
  refine ⟨fun h u ↦ h (.old u), fun h w ↦ ?_⟩
  cases w with
  | old u => exact h u
  | star => simp

end IdempotentSymmetry

section Theorem4_3NonDensifiability

/-- In any even $\mathrm{FL}_e$-algebra, `(falsum, 1)` is a gap. -/
theorem isGap_falsum_one_of_isEvenFLe {X : Type*} [FLeAlgebra X] [IsEvenFLe X] :
    IsGap (FLeAlgebra.falsum : X) 1 :=
  ⟨falsum_lt_one, fun ⟨c, hfc, hc1⟩ ↦
    not_lt_of_ge ((IsEvenFLe.lt_one_iff_le_falsum c).mp hc1) hfc⟩

/-- **Theorem 4.3, non-embedding half**: an even $\mathrm{FL}_e$-algebra cannot be embedded into
any densely ordered odd-or-even $\mathrm{FL}_e$-algebra. -/
theorem no_dense_fleEmbedding_of_isEvenFLe {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    [IsEvenFLe X] (hoeY : IsOddOrEvenFLe Y) (ι : FLeEmbedding X Y) :
    ¬ DenselyOrdered Y := by
  intro hd
  have hevY : IsEvenFLe Y := (isEvenFLe_iff_of_fleEmbedding ι (Or.inr ‹_›) hoeY).mp ‹_›
  have hgap := @isGap_falsum_one_of_isEvenFLe Y _ hevY
  obtain ⟨c, h1, h2⟩ := hd.dense (FLeAlgebra.falsum : Y) 1 hgap.1
  exact hgap.2 ⟨c, h1, h2⟩

/-- **Theorem 4.3(1), subclass form**: no subclass $\mathcal{C} \subseteq \mathfrak{I}_{01}$
containing an algebra $X \in \mathfrak{I}^c_1$ admits an embedding of $X$ into a dense member
of $\mathcal{C}$, nor can the gap $(f_X, 1_X)$ be filled inside $\mathcal{C}$. -/
theorem no_densifiable_subclass_of_I01_containing_Ic1
    (𝒞 : ∀ (M : Type w) [FLeAlgebra M], Prop)
    (hsub : ∀ (M : Type w) [FLeAlgebra M], 𝒞 M → IsInvolutiveFLe M ∧ IsOddOrEvenFLe M)
    (hcont : ∃ (X : Type w) (_ : FLeAlgebra X), 𝒞 X ∧ IsEvenFLe X ∧ IsLinearFLe X) :
    (∀ (X : Type w) [FLeAlgebra X], 𝒞 X → IsEvenFLe X →
      ¬ ∃ (Y : Type w) (_ : FLeAlgebra Y) (_ : FLeEmbedding X Y),
        𝒞 Y ∧ IsDenseOrder Y) ∧
    (∃ (X : Type w) (_ : FLeAlgebra X) (x₁ x₂ : X),
      𝒞 X ∧ IsGap x₁ x₂ ∧
      ¬ ∃ (Y : Type w) (_ : FLeAlgebra Y) (ι : FLeEmbedding X Y) (y : Y),
        𝒞 Y ∧ ι x₁ < y ∧ y < ι x₂) := by
  constructor
  · rintro X _ _ _ ⟨Y, _, ι, hCY, hdY⟩
    exact no_dense_fleEmbedding_of_isEvenFLe (hsub Y hCY).2 ι hdY.2
  · obtain ⟨X, _, hCX, hEX, _⟩ := hcont
    refine ⟨X, ‹_›, FLeAlgebra.falsum, 1, hCX, isGap_falsum_one_of_isEvenFLe, ?_⟩
    rintro ⟨Y, _, ι, y, hCY, hy1, hy2⟩
    have hevY : IsEvenFLe Y := (isEvenFLe_iff_of_fleEmbedding ι (Or.inr hEX) (hsub Y hCY).2).mp hEX
    rw [ι.map_falsum] at hy1
    rw [ι.map_one] at hy2
    exact (@isGap_falsum_one_of_isEvenFLe Y _ hevY).2 ⟨y, hy1, hy2⟩

/-- **Theorem 4.3(1), variety form**: no `FLeLanguage.Variety` whose chains belong to
$\mathfrak{I}_{01}$ and which contains a chain in $\mathfrak{I}^c_1$ is densifiable. -/
theorem no_densifiable_variety_of_I01_containing_Ic1
    (V : FLeLanguage.Variety)
    (hsub : ∀ (M : Type w) [s : FLeLanguage.Structure M], IsChainModel V M →
      ∃ (inst : FLeAlgebra M) (c : @CompatibleFLe M inst),
        c.toStructure = s ∧ IsInvolutiveFLe M ∧ IsOddOrEvenFLe M)
    (hcont : ∃ (X : Type w) (_ : FLeAlgebra X) (_ : CompatibleFLe X),
      IsChainModel V X ∧ IsEvenFLe X ∧ IsInvolutiveFLe X ∧ IsLinearFLe X) :
    ¬ IsDensifiable.{0, w} V := by
  intro hdens
  obtain ⟨X, _, _, hXc, hEX, _, _⟩ := hcont
  have hgap : IsLatGap FLeLanguage (FLeAlgebra.falsum : X) 1 :=
    isLatGap_fle_iff.mpr isGap_falsum_one_of_isEvenFLe
  obtain ⟨Y, sY, ι, y, hYc, hy1, hy2⟩ := hdens X hXc FLeAlgebra.falsum 1 hgap
  obtain ⟨instY, cY, hs, _, hoeY⟩ := hsub Y hYc
  have hfun : ∀ {n} (op : FLeLanguage.Functions n) (a : Fin n → Y),
      @Structure.funMap FLeLanguage Y cY.toStructure n op a =
        @Structure.funMap FLeLanguage Y sY n op a := by
    intro n op a
    exact congrArg
      (fun (str : FLeLanguage.Structure Y) ↦ @Structure.funMap FLeLanguage Y str n op a) hs
  let _ : CompatibleFLe Y :=
    { toStructure := sY
      funMap_sup a b := (hfun .sup ![a, b]).symm.trans (cY.funMap_sup a b)
      funMap_inf a b := (hfun .inf ![a, b]).symm.trans (cY.funMap_inf a b)
      funMap_mul a b := (hfun .mul ![a, b]).symm.trans (cY.funMap_mul a b)
      funMap_himp a b := (hfun .himp ![a, b]).symm.trans (cY.funMap_himp a b)
      funMap_one := (hfun .one ![]).symm.trans cY.funMap_one
      funMap_falsum := (hfun .falsum ![]).symm.trans cY.funMap_falsum }
  let ιF : FLeEmbedding X Y := fleEmbeddingOfLangEmbedding ι
  have hevY : IsEvenFLe Y := (isEvenFLe_iff_of_fleEmbedding ιF (Or.inr hEX) hoeY).mp hEX
  rw [latLt_fle_iff] at hy1 hy2
  change ιF FLeAlgebra.falsum < y at hy1
  change y < ιF 1 at hy2
  rw [ιF.map_falsum] at hy1
  rw [ιF.map_one] at hy2
  exact (@isGap_falsum_one_of_isEvenFLe Y _ hevY).2 ⟨y, hy1, hy2⟩

end Theorem4_3NonDensifiability

section Theorem4_3Densifiability

private def mapAboveElem {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} (hv : ℬ.part v ≠ .J)
    {u : ℬ.κ} : LayerElem ℬ u → LayerElem (insertAboveBunch ℬ v hv) (.old u)
  | .grp gx => .grp gx
  | .dot hu ax => .dot hu ax

private lemma insertAboveExtension_apply {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {u : ℬ.κ} (ex : LayerElem ℬ u) :
    (insertAboveExtension ℬ v hv).toFLeEmbedding ⟨u, ex⟩ = ⟨.old u, mapAboveElem hv ex⟩ := by
  cases ex <;> rfl

@[simp] private lemma aboveGamma_mapAboveElem {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : ℬ.part v ≠ .J) {u : ℬ.κ} (ex : LayerElem ℬ u) :
    aboveGamma (mapAboveElem hv ex) = ex.gamma := by
  cases ex <;> rfl

private def mapBelowElem {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ} (hv : (⊥ : ℬ.κ) < v)
    {u : ℬ.κ} : LayerElem ℬ u → LayerElem (insertBelowBunch ℬ v hv) (.old u)
  | .grp gx => .grp gx
  | .dot hu ax => .dot hu ax

private lemma insertBelowExtension_apply {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {u : ℬ.κ} (ex : LayerElem ℬ u) :
    (insertBelowExtension ℬ v hv).toFLeEmbedding ⟨u, ex⟩ = ⟨.old u, mapBelowElem hv ex⟩ := by
  cases ex <;> rfl

@[simp] private lemma belowGamma_mapBelowElem {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {u : ℬ.κ} (ex : LayerElem ℬ u) :
    belowGamma (mapBelowElem hv ex) = ex.gamma := by
  cases ex <;> rfl

private lemma isDot_mapBelowElem {ℬ : BunchOfLayerGroups.{u, v}} {v : ℬ.κ}
    (hv : (⊥ : ℬ.κ) < v) {u : ℬ.κ} (ex : LayerElem ℬ u) :
    (mapBelowElem hv ex).IsDot ↔ ex.IsDot := by
  cases ex <;> rfl

/-- **Gap-filling lemma on `ChainCarrier ℬ`** (`IULfp_SSC.tex`, Theorem 4.3, lines 1711–1931):
given any odd bunch of layer groups `ℬ` and any gap `x < y` in `ChainCarrier ℬ`, there exists
a one-step skeleton extension `ext : BunchExtension ℬ ℬ'` (via either `insertAboveBunch` or
`insertBelowBunch`) and an element `z : ChainCarrier ℬ'` strictly between `ext.toFLeEmbedding x`
and `ext.toFLeEmbedding y`, preserving oddness, $\kappa_J = \emptyset$, and any top layer of `ℬ`. -/
theorem gap_fill_chainCarrier (ℬ : BunchOfLayerGroups.{u, v}) (hodd : ℬ.part ⊥ = .o)
    {x y : ChainCarrier ℬ} (hgap : IsGap x y) :
    ∃ (ℬ' : BunchOfLayerGroups.{u, v}) (ext : BunchExtension ℬ ℬ') (z : ChainCarrier ℬ'),
      ℬ'.part ⊥ = .o ∧
      ((∀ u : ℬ.κ, ℬ.part u ≠ .J) → ∀ w : ℬ'.κ, ℬ'.part w ≠ .J) ∧
      ext.toFLeEmbedding x < z ∧
      z < ext.toFLeEmbedding y ∧
      (∀ top : ℬ.κ, (∀ u : ℬ.κ, u ≤ top) → ℬ.part top = .I → Subsingleton (ℬ.G top) →
        ∀ w : ℬ'.κ, w ≤ ext.skEmbed top) := by
  rcases x with ⟨u, ex⟩
  rcases y with ⟨v, ey⟩
  have hxy : (⟨u, ex⟩ : ChainCarrier ℬ) < ⟨v, ey⟩ := hgap.1
  rw [ChainCarrier.lt_iff_chainLt, chainLt_def] at hxy
  dsimp only at hxy
  rcases hxy with hlt | ⟨heq, htie⟩
  · -- Case 1: ζ_{u → uv}(x) < ζ_{v → uv}(y)
    have hvu : v ≤ u := by
      by_contra huv_not
      have huv : u < v := lt_of_not_ge huv_not
      have hmax : max u v = v := max_eq_right huv.le
      rw [zeta_lt_iff_of_max_eq (a := ⟨u, ex⟩) (b := ⟨v, ey⟩) hmax huv.le (le_refl v)] at hlt
      dsimp only at hlt
      rw [zeta_self] at hlt
      let c : ChainCarrier ℬ := ⟨v, .grp (zeta huv.le ex)⟩
      have hxc : (⟨u, ex⟩ : ChainCarrier ℬ) < c := by
        rw [ChainCarrier.lt_iff_chainLt, chainLt_def]
        refine Or.inr ⟨?_, Or.inl ⟨huv, LayerElem.isGrp_grp _⟩⟩
        rw [zeta_eq_iff_of_max_eq (a := ⟨u, ex⟩) (b := c) hmax huv.le (le_refl v)]
        simp [c]
      have hcy : c < ⟨v, ey⟩ := by
        rw [ChainCarrier.lt_same_layer_iff]
        exact Or.inl hlt
      exact hgap.2 ⟨c, hxc, hcy⟩
    have hmax : max u v = u := max_eq_left hvu
    rw [zeta_lt_iff_of_max_eq (a := ⟨u, ex⟩) (b := ⟨v, ey⟩) hmax (le_refl u) hvu] at hlt
    dsimp only at hlt
    rw [zeta_self, zeta_def] at hlt
    by_cases hvJ : ℬ.part v = .J
    · -- Subcase 1J: v ∈ κ_J, use insertBelowBunch ℬ v
      have hv_ne_bot : v ≠ ⊥ := fun heq_bot ↦ by rw [heq_bot, hodd] at hvJ; cases hvJ
      have hv_bot : (⊥ : ℬ.κ) < v := bot_lt_iff_ne_bot.mpr hv_ne_bot
      cases ey with
      | dot hu _ => rw [hvJ] at hu; cases hu
      | grp gy =>
        have hgy_mem : gy ∈ belowStarSubgroup ℬ v := fun hvI ↦ by rw [hvJ] at hvI; cases hvI
        let ℬ' := insertBelowBunch ℬ v hv_bot
        let ext := insertBelowExtension ℬ v hv_bot
        let z : ChainCarrier ℬ' := ⟨.star, .grp ⟨gy, hgy_mem⟩⟩
        refine ⟨ℬ', ext, z, hodd, fun hnoJ w ↦ ?_, ?_, ?_, fun top htop _ _ w ↦ ?_⟩
        · cases w with | old a => exact hnoJ a | star => simp [ℬ']
        · have hmax' : max (InsertBelow.old u) (.star : InsertBelow ℬ.κ v) = .old u :=
            max_eq_left (insertBelow_star_le_old.mpr hvu)
          rw [insertBelowExtension_apply hv_bot ex,
            insertBelowBunch_lt_iff_of_max hv_bot hmax' rfl le_rfl hvu]
          refine Or.inl ?_
          rw [belowGamma_mapBelowElem, belowGamma_grp_star, ℬ.tr_self_apply]
          exact hlt
        · rw [insertBelowExtension_apply hv_bot (.grp gy)]
          exact (lem4_2_insertBelow_covBy ℬ hv_bot gy hgy_mem).1
        · cases w with
          | old a => exact insertBelow_old_le_old.mpr (htop a)
          | star => exact insertBelow_star_le_old.mpr (htop v)
    · -- Subcase 1nJ: v ∉ κ_J, use insertAboveBunch ℬ v with z = (ey.gamma^\star)^\bullet
      let ℬ' := insertAboveBunch ℬ v hvJ
      let ext := insertAboveExtension ℬ v hvJ
      let z : ChainCarrier ℬ' := ⟨.star, .dot rfl ⟨ey.gamma, trivial⟩⟩
      refine ⟨ℬ', ext, z, hodd, fun hnoJ w ↦ ?_, ?_, ?_, fun top htop _ hsub w ↦ ?_⟩
      · cases w with | old a => exact hnoJ a | star => simp [ℬ']
      · rcases eq_or_lt_of_le hvu with rfl | hlt_vu
        · have hmax' : max (InsertAbove.old v) (.star : InsertAbove ℬ.κ v) = .star :=
            max_eq_right (insertAbove_old_le_star.mpr le_rfl)
          rw [insertAboveExtension_apply hvJ ex,
            insertAboveBunch_lt_iff_of_max hvJ hmax' rfl le_rfl le_rfl]
          refine Or.inl ?_
          have hzγ : aboveGamma z.2 = ey.gamma := rfl
          rw [aboveGamma_mapAboveElem, hzγ, ℬ.tr_self_apply, ℬ.tr_self_apply]
          simpa [ℬ.tr_self_apply] using hlt
        · have hmax' : max (InsertAbove.old u) (.star : InsertAbove ℬ.κ v) = .old u :=
            max_eq_left (insertAbove_star_le_old.mpr hlt_vu)
          rw [insertAboveExtension_apply hvJ ex,
            insertAboveBunch_lt_iff_of_max hvJ hmax' rfl le_rfl hlt_vu.le]
          refine Or.inl ?_
          have hzγ : aboveGamma z.2 = ey.gamma := rfl
          rw [aboveGamma_mapAboveElem, hzγ, ℬ.tr_self_apply]
          exact hlt
      · have hmax' : max (.star : InsertAbove ℬ.κ v) (.old v) = .star :=
          max_eq_left (insertAbove_old_le_star.mpr le_rfl)
        rw [insertAboveExtension_apply hvJ ey,
          insertAboveBunch_lt_iff_of_max hvJ hmax' rfl le_rfl le_rfl]
        refine Or.inr ⟨?_, Or.inr (Or.inr ⟨insertAbove_old_lt_star.mpr le_rfl, ?_⟩)⟩
        · have hzγ : aboveGamma z.2 = ey.gamma := rfl
          rw [aboveGamma_mapAboveElem, hzγ]
        · exact trivial
      · have hv_lt_top : v < top := by
          refine lt_of_le_of_ne (htop v) ?_
          rintro rfl
          have hu_eq : u = v := le_antisymm (htop u) hvu
          subst hu_eq
          rw [ℬ.tr_self_apply] at hlt
          have _ := hsub
          exact hlt.ne (Subsingleton.elim _ _)
        cases w with
        | old a => exact insertAbove_old_le_old.mpr (htop a)
        | star => exact insertAbove_star_le_old.mpr hv_lt_top
  · -- Case 2: ζ_{u → uv}(x) = ζ_{v → uv}(y)
    rcases htie with ⟨huv, hyg⟩ | ⟨rfl, hxd, hyg⟩ | ⟨hvu, hxd⟩
    · -- (2a): u < v ∧ ey.IsGrp
      have hmax : max u v = v := max_eq_right huv.le
      rw [zeta_eq_iff_of_max_eq (a := ⟨u, ex⟩) (b := ⟨v, ey⟩) hmax huv.le (le_refl v)] at heq
      dsimp only at heq
      rw [zeta_def, zeta_self] at heq
      have hv_bot : (⊥ : ℬ.κ) < v := lt_of_le_of_lt bot_le huv
      cases ey with
      | dot _ _ => exact False.elim hyg
      | grp gy =>
        rw [LayerElem.gamma_grp] at heq
        have hgy_mem : gy ∈ belowStarSubgroup ℬ v := by
          rw [← heq]
          exact mem_belowStarSubgroup_of_lt huv ex.gamma
        let ℬ' := insertBelowBunch ℬ v hv_bot
        let ext := insertBelowExtension ℬ v hv_bot
        let z : ChainCarrier ℬ' := ⟨.star, .grp ⟨gy, hgy_mem⟩⟩
        refine ⟨ℬ', ext, z, hodd, fun hnoJ w ↦ ?_, ?_, ?_, fun top htop _ _ w ↦ ?_⟩
        · cases w with | old a => exact hnoJ a | star => simp [ℬ']
        · have hmax' : max (InsertBelow.old u) (.star : InsertBelow ℬ.κ v) = .star :=
            max_eq_right (insertBelow_old_le_star.mpr huv)
          rw [insertBelowExtension_apply hv_bot ex,
            insertBelowBunch_lt_iff_of_max hv_bot hmax' rfl huv.le le_rfl]
          refine Or.inr ⟨?_, Or.inl ⟨insertBelow_old_lt_star.mpr huv,
            insertBelow_isGrp_grp_star hv_bot _⟩⟩
          rw [belowGamma_mapBelowElem, belowGamma_grp_star, ℬ.tr_self_apply]
          exact heq
        · rw [insertBelowExtension_apply hv_bot (.grp gy)]
          exact (lem4_2_insertBelow_covBy ℬ hv_bot gy hgy_mem).1
        · cases w with
          | old a => exact insertBelow_old_le_old.mpr (htop a)
          | star => exact insertBelow_star_le_old.mpr (htop v)
    · -- (2b): u = v ∧ ex.IsDot ∧ ey.IsGrp
      have hvI : ℬ.part u = .I := LayerElem.part_eq_I_of_isDot hxd
      have hu_ne_bot : u ≠ ⊥ := fun hbot ↦ by rw [hbot, hodd] at hvI; cases hvI
      have hu_bot : (⊥ : ℬ.κ) < u := bot_lt_iff_ne_bot.mpr hu_ne_bot
      rw [zeta_max_self_eq_iff] at heq
      cases ey with
      | dot _ _ => exact False.elim hyg
      | grp gy =>
        rw [LayerElem.gamma_grp] at heq
        have hgy_mem : gy ∈ belowStarSubgroup ℬ u := fun hvI' ↦ by
          rw [← heq]
          exact ex.gamma_mem_H_of_isDot hvI' hxd
        let ℬ' := insertBelowBunch ℬ u hu_bot
        let ext := insertBelowExtension ℬ u hu_bot
        let z : ChainCarrier ℬ' := ⟨.star, .grp ⟨gy, hgy_mem⟩⟩
        refine ⟨ℬ', ext, z, hodd, fun hnoJ w ↦ ?_, ?_, ?_, fun top htop _ _ w ↦ ?_⟩
        · cases w with | old a => exact hnoJ a | star => simp [ℬ']
        · have hmax' : max (InsertBelow.old u) (.star : InsertBelow ℬ.κ u) = .old u :=
            max_eq_left (insertBelow_star_le_old.mpr le_rfl)
          rw [insertBelowExtension_apply hu_bot ex,
            insertBelowBunch_lt_iff_of_max hu_bot hmax' rfl le_rfl le_rfl]
          refine Or.inr ⟨?_, Or.inr (Or.inr ⟨insertBelow_star_lt_old.mpr le_rfl, ?_⟩)⟩
          · rw [belowGamma_mapBelowElem, belowGamma_grp_star, ℬ.tr_self_apply, ℬ.tr_self_apply]
            exact heq
          · exact (isDot_mapBelowElem hu_bot ex).mpr hxd
        · rw [insertBelowExtension_apply hu_bot (.grp gy)]
          exact (lem4_2_insertBelow_covBy ℬ hu_bot gy hgy_mem).1
        · cases w with
          | old a => exact insertBelow_old_le_old.mpr (htop a)
          | star => exact insertBelow_star_le_old.mpr (htop u)
    · -- (2c): v < u ∧ ex.IsDot
      have hmax : max u v = u := max_eq_left hvu.le
      rw [zeta_eq_iff_of_max_eq (a := ⟨u, ex⟩) (b := ⟨v, ey⟩) hmax (le_refl u) hvu.le] at heq
      dsimp only at heq
      rw [zeta_self, zeta_def] at heq
      have huI : ℬ.part u = .I := LayerElem.part_eq_I_of_isDot hxd
      have hu_ne_bot : u ≠ ⊥ := fun hbot ↦ by rw [hbot, hodd] at huI; cases huI
      have hu_bot : (⊥ : ℬ.κ) < u := bot_lt_iff_ne_bot.mpr hu_ne_bot
      have hex_mem : ex.gamma ∈ belowStarSubgroup ℬ u :=
        fun huI' ↦ ex.gamma_mem_H_of_isDot huI' hxd
      let ℬ' := insertBelowBunch ℬ u hu_bot
      let ext := insertBelowExtension ℬ u hu_bot
      let z : ChainCarrier ℬ' := ⟨.star, .dot rfl ⟨⟨ex.gamma, hex_mem⟩, trivial⟩⟩
      refine ⟨ℬ', ext, z, hodd, fun hnoJ w ↦ ?_, ?_, ?_, fun top htop _ _ w ↦ ?_⟩
      · cases w with | old a => exact hnoJ a | star => simp [ℬ']
      · have hmax' : max (InsertBelow.old u) (.star : InsertBelow ℬ.κ u) = .old u :=
          max_eq_left (insertBelow_star_le_old.mpr le_rfl)
        rw [insertBelowExtension_apply hu_bot ex,
          insertBelowBunch_lt_iff_of_max hu_bot hmax' rfl le_rfl le_rfl]
        refine Or.inr ⟨?_, Or.inr (Or.inr ⟨insertBelow_star_lt_old.mpr le_rfl, ?_⟩)⟩
        · have hzγ : belowGamma z.2 = ex.gamma := rfl
          rw [belowGamma_mapBelowElem, hzγ]
        · exact (isDot_mapBelowElem hu_bot ex).mpr hxd
      · have hmax' : max (.star : InsertBelow ℬ.κ u) (.old v) = .star :=
          max_eq_left (insertBelow_old_le_star.mpr hvu)
        rw [insertBelowExtension_apply hu_bot ey,
          insertBelowBunch_lt_iff_of_max hu_bot hmax' rfl le_rfl hvu.le]
        refine Or.inr ⟨?_, Or.inr (Or.inr ⟨insertBelow_old_lt_star.mpr hvu, trivial⟩)⟩
        have hzγ : belowGamma z.2 = ex.gamma := rfl
        rw [belowGamma_mapBelowElem, hzγ, ℬ.tr_self_apply]
        exact heq
      · cases w with
        | old a => exact insertBelow_old_le_old.mpr (htop a)
        | star => exact insertBelow_star_le_old.mpr (htop u)

private lemma gap_fill_odd_chain_base
    {X : Type w} [FLeAlgebra X] [IsInvolutiveFLe X] [IsOddFLe X] [IsLinearFLe X]
    {x₁ x₂ : X} (hgap : IsGap x₁ x₂) :
    ∃ (Y : Type w) (_ : FLeAlgebra Y) (ι : FLeEmbedding X Y) (z : Y),
      IsInvolutiveFLe Y ∧ IsOddFLe Y ∧ IsLinearFLe Y ∧
      (IsIdempSymmetric X → IsIdempSymmetric Y) ∧
      ι x₁ < z ∧ z < ι x₂ := by
  let hoeX : IsOddOrEvenFLe X := Or.inl inferInstance
  let ℬ : BunchOfLayerGroups.{w, w} := chainToBunch X hoeX
  let eIso := fleIsoChainToBunch X hoeX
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
  obtain ⟨ℬ', ext, z, hodd', hnoJ, hxz, hzy, _⟩ := gap_fill_chainCarrier ℬ hodd_ℬ hgap_ℬ
  let ι : FLeEmbedding X (ChainCarrier ℬ') :=
    ext.toFLeEmbedding.comp eIso.symm.toFLeEmbedding
  have hodd_Y : IsOddFLe (ChainCarrier ℬ') := isOddFLe_chainCarrier_iff.mpr hodd'
  refine ⟨ChainCarrier ℬ', inferInstance, ι, z, inferInstance, hodd_Y, inferInstance,
    fun hsymmX ↦ ?_, hxz, hzy⟩
  have hsymm_ℬ : IsIdempSymmetric (ChainCarrier ℬ) :=
    (isIdempSymmetric_iff_of_fleIso eIso).mpr hsymmX
  rw [isIdempSymmetric_chainCarrier_iff] at hsymm_ℬ ⊢
  exact hnoJ hsymm_ℬ

/-- **Theorem 4.3(2), first variety**: $\mathfrak{I}^{\mathfrak{sl}}_{\mathfrak{0}}$ is
densifiable. -/
theorem isDensifiable_semilinearOddInvolutiveFLeVariety :
    IsDensifiable.{0, w} semilinearOddInvolutiveFLeVariety := by
  intro X _ hX x₁ x₂ hgap
  have hoddX : oddInvolutiveFLeVariety.Models X := fun e he ↦ hX.1 e (Set.mem_insert_of_mem _ he)
  let _ := fleAlgebraOfModels X hoddX
  let _ := compatibleFLeOfModels X hoddX
  have _ : IsInvolutiveFLe X := (isInvolutive_and_isOdd_of_models X hoddX).1
  have _ : IsOddFLe X := (isInvolutive_and_isOdd_of_models X hoddX).2
  have _ : IsLinearFLe X := ⟨fun a b ↦ by simpa [latLe_fle_iff] using hX.2 a b⟩
  obtain ⟨Y, _, ι, z, _, _, _, _, h1, h2⟩ := gap_fill_odd_chain_base (isLatGap_fle_iff.mp hgap)
  let _ := compatibleFLeOfFLeAlgebra Y
  exact ⟨Y, inferInstance, langEmbeddingOfFLeEmbedding ι, z,
    isChainModel_of_isLinearFLe semilinearOddInvolutiveFLeVariety models_semilinear_of_isLinear,
    latLt_fle_iff.mpr h1, latLt_fle_iff.mpr h2⟩

/-- **Theorem 4.3(2), second variety**:
$\mathfrak{I}^{\mathfrak{sl}}_{\mathfrak{0},\mathfrak{symm}}$ is densifiable. -/
theorem isDensifiable_idempSymmSemilinearOddInvolutiveFLeVariety :
    IsDensifiable.{0, w} idempSymmSemilinearOddInvolutiveFLeVariety := by
  intro X _ hX x₁ x₂ hgap
  have hslX : semilinearOddInvolutiveFLeVariety.Models X :=
    fun e he ↦ hX.1 e (Set.mem_insert_of_mem _ he)
  have hoddX : oddInvolutiveFLeVariety.Models X := fun e he ↦ hslX e (Set.mem_insert_of_mem _ he)
  let _ := fleAlgebraOfModels X hoddX
  let _ := compatibleFLeOfModels X hoddX
  have hsymmX : IsIdempSymmetric X :=
    ((mem_idempSymmSemilinearOddInvolutiveFLeVariety_iff (M := X)).mp hX.1).2.2.2
  have _ : IsInvolutiveFLe X := (isInvolutive_and_isOdd_of_models X hoddX).1
  have _ : IsOddFLe X := (isInvolutive_and_isOdd_of_models X hoddX).2
  have _ : IsLinearFLe X := ⟨fun a b ↦ by simpa [latLe_fle_iff] using hX.2 a b⟩
  obtain ⟨Y, _, ι, z, _, _, _, hsymmY, h1, h2⟩ :=
    gap_fill_odd_chain_base (isLatGap_fle_iff.mp hgap)
  let _ := compatibleFLeOfFLeAlgebra Y
  have hY_mod : idempSymmSemilinearOddInvolutiveFLeVariety.Models Y := by
    rw [mem_idempSymmSemilinearOddInvolutiveFLeVariety_iff]
    obtain ⟨hinv, hodd, hpre⟩ :=
      mem_semilinearOddInvolutiveFLeVariety_iff.mp (models_semilinear_of_isLinear (M := Y))
    exact ⟨hinv, hodd, hpre, hsymmY hsymmX⟩
  exact ⟨Y, inferInstance, langEmbeddingOfFLeEmbedding ι, z,
    isChainModel_of_isLinearFLe idempSymmSemilinearOddInvolutiveFLeVariety hY_mod,
    latLt_fle_iff.mpr h1, latLt_fle_iff.mpr h2⟩

end Theorem4_3Densifiability

section Corollary4_4

/-- `ULift.{w} (Multiplicative ℚ)` inherits a linearly ordered abelian group and
idempotent-symmetric odd involutive $\mathrm{FL}_e$-chain structure for the subsingleton branch of
Corollary 4.4. -/
private def uliftRatGroupEquiv : ULift.{w} (Multiplicative ℚ) ≃ Multiplicative ℚ :=
  Equiv.ulift

@[instance_reducible]
private noncomputable def instCommGroupULiftRat : CommGroup (ULift.{w} (Multiplicative ℚ)) :=
  Equiv.commGroup uliftRatGroupEquiv

@[instance_reducible]
private noncomputable def instLinearOrderULiftRat : LinearOrder (ULift.{w} (Multiplicative ℚ)) :=
  LinearOrder.lift' Equiv.ulift (fun _ _ h ↦ Equiv.ulift.injective h)

private theorem uliftRat_isOrderedMonoid :
    @IsOrderedMonoid (ULift.{w} (Multiplicative ℚ))
      instCommGroupULiftRat.toCommMonoid
      instLinearOrderULiftRat.toPartialOrder.toPreorder :=
  let _ := instCommGroupULiftRat.{w}
  let _ := instLinearOrderULiftRat.{w}
  ⟨fun _ _ hab c ↦ mul_le_mul_left (α := Multiplicative ℚ) hab c.down,
   fun _ _ hab c ↦ mul_le_mul_right (α := Multiplicative ℚ) hab c.down⟩

private theorem uliftRat_denselyOrdered :
    @DenselyOrdered (ULift.{w} (Multiplicative ℚ)) instLinearOrderULiftRat.toPreorder.toLT := by
  let _ := instLinearOrderULiftRat.{w}
  refine ⟨fun a b hab ↦ ?_⟩
  have hq : a.down.toAdd < b.down.toAdd := hab
  obtain ⟨q, haq, hqb⟩ := exists_between hq
  exact ⟨⟨Multiplicative.ofAdd q⟩, haq, hqb⟩

private theorem uliftRat_nontrivial : Nontrivial (ULift.{w} (Multiplicative ℚ)) :=
  ⟨⟨⟨1⟩, ⟨Multiplicative.ofAdd 1⟩, fun h ↦ by
    have h0 : (0 : ℚ) = 1 := congrArg (fun x : ULift.{w} (Multiplicative ℚ) ↦ x.down.toAdd) h
    norm_num at h0⟩⟩

private theorem exists_countable_dense_subsingleton {X : Type w} [FLeAlgebra X] [Subsingleton X] :
    ∃ (Y : Type w) (_ : FLeAlgebra Y) (_ : FLeEmbedding X Y),
      IsInvolutiveFLe Y ∧ IsOddFLe Y ∧ IsLinearFLe Y ∧ IsIdempSymmetric Y ∧
      IsDenseOrder Y ∧ Countable Y := by
  let _ := instCommGroupULiftRat.{w}
  let _ := instLinearOrderULiftRat.{w}
  let _ := uliftRat_isOrderedMonoid.{w}
  let instFLe := fleAlgebraOfOrderedCommGroup (ULift.{w} (Multiplicative ℚ))
  have _ : IsInvolutiveFLe (ULift.{w} (Multiplicative ℚ)) :=
    isInvolutiveFLe_ofOrderedCommGroup _
  have _ : IsOddFLe (ULift.{w} (Multiplicative ℚ)) :=
    isOddFLe_ofOrderedCommGroup _
  have _ : IsLinearFLe (ULift.{w} (Multiplicative ℚ)) :=
    isLinearFLe_ofOrderedCommGroup _
  have hsymm : IsIdempSymmetric (ULift.{w} (Multiplicative ℚ)) :=
    isIdempSymmetric_ofOrderedCommGroup _
  have hd : DenselyOrdered (ULift.{w} (Multiplicative ℚ)) := uliftRat_denselyOrdered.{w}
  have hnt : Nontrivial (ULift.{w} (Multiplicative ℚ)) := uliftRat_nontrivial.{w}
  have hc : Countable (ULift.{w} (Multiplicative ℚ)) :=
    Countable.of_equiv ℚ (Equiv.ulift.trans Multiplicative.toAdd).symm
  let ι : FLeEmbedding X (ULift.{w} (Multiplicative ℚ)) :=
    @FLeEmbedding.mk X (ULift.{w} (Multiplicative ℚ)) _ instFLe
      (@FLeHom.mk X (ULift.{w} (Multiplicative ℚ)) _ instFLe
        (fun _ ↦ 1)
        (fun _ _ ↦ (@sup_idem _ instFLe.toSemilatticeSup 1).symm)
        (fun _ _ ↦ (@inf_idem _ instFLe.toSemilatticeInf 1).symm)
        (fun _ _ ↦ (mul_one (1 : ULift.{w} (Multiplicative ℚ))).symm)
        (fun _ _ ↦ (mul_inv_cancel (1 : ULift.{w} (Multiplicative ℚ))).symm)
        rfl
        rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨ULift.{w} (Multiplicative ℚ), instFLe, ι, inferInstance, inferInstance, inferInstance,
    hsymm, ⟨hnt, hd⟩, hc⟩

/-- **Corollary 4.4, first half (`EzaTuTtIDENSIFIABLEchains`)**: every countable chain
$\mathbf{X} \in \mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0}}$ embeds into a countable dense chain
$\mathbf{Y} \in \mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0}}$. -/
theorem exists_countable_dense_oddInvolutive_chain
    {X : Type w} [FLeAlgebra X] [IsInvolutiveFLe X] [IsOddFLe X] [IsLinearFLe X] [Countable X] :
    ∃ (Y : Type w) (_ : FLeAlgebra Y) (_ : FLeEmbedding X Y),
      IsInvolutiveFLe Y ∧ IsOddFLe Y ∧ IsLinearFLe Y ∧ IsDenseOrder Y ∧ Countable Y := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · obtain ⟨Y, instY, ι, h1, h2, h3, _, h4, h5⟩ := exists_countable_dense_subsingleton (X := X)
    exact ⟨Y, instY, ι, h1, h2, h3, h4, h5⟩
  · let _ := compatibleFLeOfFLeAlgebra X
    have hXc : IsChainModel semilinearOddInvolutiveFLeVariety X :=
      isChainModel_of_isLinearFLe semilinearOddInvolutiveFLeVariety models_semilinear_of_isLinear
    obtain ⟨Y, _, e, hYc, hYd, hYcnt⟩ := exists_countable_dense_chain_of_countable_densifiable
      semilinearOddInvolutiveFLeVariety isDensifiable_semilinearOddInvolutiveFLeVariety hXc hnt
    have hoddY : oddInvolutiveFLeVariety.Models Y :=
      fun eq heq ↦ hYc.1 eq (Set.mem_insert_of_mem _ heq)
    let instY := fleAlgebraOfModels Y hoddY
    let _ := compatibleFLeOfModels Y hoddY
    have _ : IsInvolutiveFLe Y := (isInvolutive_and_isOdd_of_models Y hoddY).1
    have _ : IsOddFLe Y := (isInvolutive_and_isOdd_of_models Y hoddY).2
    have _ : IsLinearFLe Y := ⟨fun a b ↦ by simpa [latLe_fle_iff] using hYc.2 a b⟩
    exact ⟨Y, instY, fleEmbeddingOfLangEmbedding e, inferInstance, inferInstance, inferInstance,
      isLatDenseOrder_fle_iff.mp hYd, hYcnt⟩

/-- **Corollary 4.4, second half (`EzaTuTtIDENSIFIABLEchains`)**: every countable chain
$\mathbf{X} \in \mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$ embeds into a
countable dense chain
$\mathbf{Y} \in \mathfrak{I}^{\mathfrak{c}}_{\mathfrak{0},\mathfrak{symm}}$. -/
theorem exists_countable_dense_idempSymm_chain
    {X : Type w} [FLeAlgebra X] [IsInvolutiveFLe X] [IsOddFLe X] [IsLinearFLe X]
    (hsymm : IsIdempSymmetric X) [Countable X] :
    ∃ (Y : Type w) (_ : FLeAlgebra Y) (_ : FLeEmbedding X Y),
      IsInvolutiveFLe Y ∧ IsOddFLe Y ∧ IsLinearFLe Y ∧ IsIdempSymmetric Y ∧
      IsDenseOrder Y ∧ Countable Y := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · exact exists_countable_dense_subsingleton (X := X)
  · let _ := compatibleFLeOfFLeAlgebra X
    have hmod : idempSymmSemilinearOddInvolutiveFLeVariety.Models X := by
      rw [mem_idempSymmSemilinearOddInvolutiveFLeVariety_iff]
      obtain ⟨h1, h2, h3⟩ := mem_semilinearOddInvolutiveFLeVariety_iff.mp
        (models_semilinear_of_isLinear (M := X))
      exact ⟨h1, h2, h3, hsymm⟩
    have hXc : IsChainModel idempSymmSemilinearOddInvolutiveFLeVariety X :=
      isChainModel_of_isLinearFLe idempSymmSemilinearOddInvolutiveFLeVariety hmod
    obtain ⟨Y, _, e, hYc, hYd, hYcnt⟩ := exists_countable_dense_chain_of_countable_densifiable
      idempSymmSemilinearOddInvolutiveFLeVariety
      isDensifiable_idempSymmSemilinearOddInvolutiveFLeVariety hXc hnt
    have hoddY : oddInvolutiveFLeVariety.Models Y :=
      fun eq heq ↦ hYc.1 eq (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ heq))
    let instY := fleAlgebraOfModels Y hoddY
    let _ := compatibleFLeOfModels Y hoddY
    have hsymmY : IsIdempSymmetric Y :=
      ((mem_idempSymmSemilinearOddInvolutiveFLeVariety_iff (M := Y)).mp hYc.1).2.2.2
    have _ : IsInvolutiveFLe Y := (isInvolutive_and_isOdd_of_models Y hoddY).1
    have _ : IsOddFLe Y := (isInvolutive_and_isOdd_of_models Y hoddY).2
    have _ : IsLinearFLe Y := ⟨fun a b ↦ by simpa [latLe_fle_iff] using hYc.2 a b⟩
    exact ⟨Y, instY, fleEmbeddingOfLangEmbedding e, inferInstance, inferInstance, inferInstance,
      hsymmY, isLatDenseOrder_fle_iff.mp hYd, hYcnt⟩

end Corollary4_4

end Papers.arxiv_2312_05845

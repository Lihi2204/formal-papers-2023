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
public import Mathlib.Data.Bool.Basic
public import Papers.arxiv_2312_05845.BridgeAndEmbeddings

import Mathlib.Algebra.Order.Group.Defs

/-!
# Bunch Embeddings, Corollary 3.2, and Counterexample Witness

This module lifts embeddings between bunches of layer groups (`BunchEmbedding`) to embeddings
between the associated involutive $\mathrm{FL}_e$-chains (`FLeEmbedding`) and vice versa, and
formalizes Corollary 3.2 (`HogyanLatszikCOR`, lines 1304–1367) of Sándor Jenei, *"Densification
in classes of involutive commutative residuated lattices"* (`arXiv:2312.05845`), together with
the counterexample and repaired characterization for Corollary 3.2.

## Main declarations

- `mapLayerElem`, `fleEmbeddingOfBunchEmbedding`, `bunchEmbeddingOfFLeEmbedding`:
  functorial correspondence between `BunchEmbedding` and `FLeEmbedding`.
- `SatisfiesCor32E1E2`, `SatisfiesCor32E3`, `satisfiesCor32E1E2_iff_exists_bunchEmbedding`,
  `cor3_2_repaired_iff`: literal `(E1)–(E2)` conditions, dotted-element condition `(E3)`, and
  repaired Corollary 3.2.
- `cor3_2_threeEltBunch`, `cor3_2_badMap`, `cor3_2_counterexample`: 3-element odd Sugihara chain
  counterexample to the unamended Corollary 3.2.

## Source correspondence

- `IULfp_SSC.tex` (Section 3, lines 1304–1367):
  - Corollary 3.2 (`HogyanLatszikCOR`, `(E1)`, `(E2)`, lines 1304–1367):
    `SatisfiesCor32E1E2`, `SatisfiesCor32E3`, `cor3_2_repaired_iff`.

## Formalization notes

- Corollary 3.2 (`HogyanLatszikCOR`, lines 1310–1367) omits the condition fixing the action of
  `ι` on dotted elements $\accentset{\bullet}H_u$ ($u \in \kappa_I$). On the 3-element odd
  Sugihara chain (`cor3_2_threeEltBunch`), `cor3_2_badMap` satisfies `(E1)` and `(E2)` yet fails
  injectivity (`cor3_2_counterexample`). Adding `(E3)` (`SatisfiesCor32E3`) yields the sharp
  equivalence `cor3_2_repaired_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u v u' v'

section EmbeddingsBridge

/-- Transport a `LayerElem ℬ₁ u` along a `BunchEmbedding ℬ₁ ℬ₂`. -/
def mapLayerElem {ℬ₁ : BunchOfLayerGroups.{u, v}} {ℬ₂ : BunchOfLayerGroups.{u', v'}}
    (e : BunchEmbedding ℬ₁ ℬ₂) (u : ℬ₁.κ) :
    LayerElem ℬ₁ u → LayerElem ℬ₂ (e.skEmbed u)
  | .grp g => .grp (e.layerHom u g)
  | .dot hu a => .dot (e.map_part u ▸ hu) ⟨e.layerHom u a.1, (e.mem_H_iff hu a.1).mpr a.2⟩

@[simp] theorem mapLayerElem_gamma {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) (u : ℬ₁.κ)
    (x : LayerElem ℬ₁ u) :
    (mapLayerElem e u x).gamma = e.layerHom u x.gamma := by
  cases x <;> rfl

@[simp] theorem mapLayerElem_isDot {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) (u : ℬ₁.κ)
    (x : LayerElem ℬ₁ u) :
    (mapLayerElem e u x).IsDot ↔ x.IsDot := by
  cases x <;> simp [mapLayerElem]

@[simp] theorem mapLayerElem_isGrp {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) (u : ℬ₁.κ)
    (x : LayerElem ℬ₁ u) :
    (mapLayerElem e u x).IsGrp ↔ x.IsGrp := by
  cases x <;> simp [mapLayerElem]

private lemma zeta_mapLayerElem {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) {u v : ℬ₁.κ}
    (huv : u ≤ v) (x : LayerElem ℬ₁ u) :
    zeta (e.skEmbed.monotone huv) (mapLayerElem e u x) = e.layerHom v (zeta huv x) := by
  change ℬ₂.tr (e.skEmbed.monotone huv) (mapLayerElem e u x).gamma =
    e.layerHom v (ℬ₁.tr huv x.gamma)
  rw [mapLayerElem_gamma, e.comm huv x.gamma]

private lemma chainMap_strictMono {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) :
    StrictMono (fun x : ChainCarrier ℬ₁ ↦
      (⟨e.skEmbed x.1, mapLayerElem e x.1 x.2⟩ : ChainCarrier ℬ₂)) := by
  intro x y hxy
  cases x with | mk u ex => cases y with | mk v ey =>
  rw [ChainCarrier.lt_iff_chainLt, chainLt_def] at hxy ⊢
  dsimp only at hxy
  have hm : max (e.skEmbed u) (e.skEmbed v) = e.skEmbed (max u v) :=
    (Monotone.map_max e.skEmbed.monotone).symm
  rw [zeta_lt_iff_of_max_eq hm (e.skEmbed.monotone (le_max_left u v))
      (e.skEmbed.monotone (le_max_right u v)),
    zeta_eq_iff_of_max_eq hm (e.skEmbed.monotone (le_max_left u v))
      (e.skEmbed.monotone (le_max_right u v))]
  dsimp only
  rw [zeta_mapLayerElem e (le_max_left u v) ex,
    zeta_mapLayerElem e (le_max_right u v) ey]
  have hlt_iff : ∀ a b : ℬ₁.G (max u v),
      e.layerHom (max u v) a < e.layerHom (max u v) b ↔ a < b := fun _ _ ↦
    ((OrderHomClass.mono (e.layerHom (max u v))).strictMono_of_injective
      (e.layerHom_inj (max u v))).lt_iff_lt
  have heq_iff : ∀ a b : ℬ₁.G (max u v),
      e.layerHom (max u v) a = e.layerHom (max u v) b ↔ a = b :=
    fun _ _ ↦ (e.layerHom_inj (max u v)).eq_iff
  simp only [hlt_iff, heq_iff, e.skEmbed.lt_iff_lt, e.skEmbed.injective.eq_iff,
    mapLayerElem_isGrp, mapLayerElem_isDot]
  exact hxy

private lemma chainMap_resCompl {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) (x : ChainCarrier ℬ₁) :
    (⟨e.skEmbed (chainResCompl x).1, mapLayerElem e (chainResCompl x).1 (chainResCompl x).2⟩ :
        ChainCarrier ℬ₂) =
      chainResCompl ⟨e.skEmbed x.1, mapLayerElem e x.1 x.2⟩ := by
  cases x with | mk w ex => cases ex with
  | grp g =>
    rcases hw : ℬ₁.part w with _ | _ | _
    · have hw2 : ℬ₂.part (e.skEmbed w) = .o := (e.map_part w).trans hw
      rw [chainResCompl_grp_kappaO hw g]
      change (⟨e.skEmbed w, .grp (e.layerHom w g⁻¹)⟩ : ChainCarrier ℬ₂) =
        chainResCompl ⟨e.skEmbed w, .grp (e.layerHom w g)⟩
      rw [chainResCompl_grp_kappaO hw2 (e.layerHom w g), map_inv]
    · have hw2 : ℬ₂.part (e.skEmbed w) = .J := (e.map_part w).trans hw
      rw [chainResCompl_grp_kappaJ hw g]
      change (⟨e.skEmbed w, .grp (e.layerHom w (lowerNeighbor g⁻¹))⟩ : ChainCarrier ℬ₂) =
        chainResCompl ⟨e.skEmbed w, .grp (e.layerHom w g)⟩
      have hln : e.layerHom w (lowerNeighbor g⁻¹) = lowerNeighbor (e.layerHom w g)⁻¹ := by
        rw [lowerNeighbor_eq_mul_lowerNeighbor_one (g⁻¹),
          lowerNeighbor_eq_mul_lowerNeighbor_one ((e.layerHom w g)⁻¹), map_mul, map_inv]
        congr 1
        have h1 : lowerNeighbor (1 : ℬ₁.G w) = (upperNeighbor (1 : ℬ₁.G w))⁻¹ := by
          simpa only [inv_one] using (upperNeighbor_inv (1 : ℬ₁.G w)).symm
        have h2 : lowerNeighbor (1 : ℬ₂.G (e.skEmbed w)) =
            (upperNeighbor (1 : ℬ₂.G (e.skEmbed w)))⁻¹ := by
          simpa only [inv_one] using (upperNeighbor_inv (1 : ℬ₂.G (e.skEmbed w))).symm
        rw [h1, h2, map_inv, e.map_upperNeighbor_one hw]
      rw [chainResCompl_grp_kappaJ hw2 (e.layerHom w g), hln]
    · have hw2 : ℬ₂.part (e.skEmbed w) = .I := (e.map_part w).trans hw
      by_cases hg : g ∈ ℬ₁.H w hw
      · have hg2 : e.layerHom w g ∈ ℬ₂.H (e.skEmbed w) hw2 := (e.mem_H_iff hw g).mpr hg
        rw [chainResCompl_grp_mem_H hw hg]
        change (⟨e.skEmbed w, .dot _ ⟨e.layerHom w g⁻¹, _⟩⟩ : ChainCarrier ℬ₂) =
          chainResCompl ⟨e.skEmbed w, .grp (e.layerHom w g)⟩
        rw [chainResCompl_grp_mem_H hw2 hg2]
        exact congrArg (Sigma.mk _) (LayerElem.ext_iff.mpr ⟨by simp, by simp⟩)
      · have hg2 : e.layerHom w g ∉ ℬ₂.H (e.skEmbed w) hw2 := fun h ↦
          hg ((e.mem_H_iff hw g).mp h)
        rw [chainResCompl_grp_not_mem_H hw hg]
        change (⟨e.skEmbed w, .grp (e.layerHom w g⁻¹)⟩ : ChainCarrier ℬ₂) =
          chainResCompl ⟨e.skEmbed w, .grp (e.layerHom w g)⟩
        rw [chainResCompl_grp_not_mem_H hw2 hg2, map_inv]
  | dot hu a =>
    have hw2 : ℬ₂.part (e.skEmbed w) = .I := (e.map_part w).trans hu
    rw [chainResCompl_dot hu a]
    change (⟨e.skEmbed w, .grp (e.layerHom w a.1⁻¹)⟩ : ChainCarrier ℬ₂) =
      chainResCompl ⟨e.skEmbed w, .dot hw2 _⟩
    rw [chainResCompl_dot hw2, map_inv]

private lemma chainMap_mul_of_le {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) {u v : ℬ₁.κ}
    (huv : u ≤ v) (ex : LayerElem ℬ₁ u) (ey : LayerElem ℬ₁ v) :
    (⟨e.skEmbed (⟨u, ex⟩ * ⟨v, ey⟩ : ChainCarrier ℬ₁).1,
        mapLayerElem e _ (⟨u, ex⟩ * ⟨v, ey⟩ : ChainCarrier ℬ₁).2⟩ : ChainCarrier ℬ₂) =
      ⟨e.skEmbed u, mapLayerElem e u ex⟩ * ⟨e.skEmbed v, mapLayerElem e v ey⟩ := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [ChainCarrier.mk_mul_mk, ChainCarrier.mk_mul_mk]
    congr 1; apply LayerElem.ext_iff.mpr
    refine ⟨by simp, ?_⟩
    rw [mapLayerElem_isDot, isDot_layerMul_iff, isDot_layerMul_iff]
    simp only [mapLayerElem_gamma, mapLayerElem_isGrp, ← map_mul]
    constructor
    · rintro ⟨huI, hmem, hnot⟩
      refine ⟨(e.map_part u).trans huI, (e.mem_H_iff huI _).mpr hmem,
        fun ⟨⟨hxg, hxH⟩, ⟨hyg, hyH⟩⟩ ↦ hnot
          ⟨⟨hxg, (e.mem_H_iff huI _).mp hxH⟩, ⟨hyg, (e.mem_H_iff huI _).mp hyH⟩⟩⟩
    · rintro ⟨hu2, hmem, hnot⟩
      have huI : ℬ₁.part u = .I := (e.map_part u).symm.trans hu2
      refine ⟨huI, (e.mem_H_iff huI _).mp hmem, fun ⟨⟨hxg, hxH⟩, ⟨hyg, hyH⟩⟩ ↦ hnot
        ⟨⟨hxg, (e.mem_H_iff huI _).mpr hxH⟩, ⟨hyg, (e.mem_H_iff huI _).mpr hyH⟩⟩⟩
  · rw [ChainCarrier.mk_mul_mk_of_lt hlt,
      ChainCarrier.mk_mul_mk_of_lt (e.skEmbed.lt_iff_lt.mpr hlt)]
    congr 1; apply LayerElem.ext_iff.mpr
    refine ⟨by simp [zeta_mapLayerElem e hlt.le ex], ?_⟩
    rw [mapLayerElem_isDot, isDot_layerMul_iff, isDot_layerMul_iff]
    simp only [LayerElem.gamma_grp, LayerElem.isGrp_grp, true_and,
      zeta_mapLayerElem e hlt.le ex, mapLayerElem_gamma, mapLayerElem_isGrp, ← map_mul]
    constructor
    · rintro ⟨hvI, hmem, hnot⟩
      refine ⟨(e.map_part v).trans hvI, (e.mem_H_iff hvI _).mpr hmem,
        fun ⟨hxH, ⟨hyg, hyH⟩⟩ ↦ hnot
          ⟨(e.mem_H_iff hvI _).mp hxH, ⟨hyg, (e.mem_H_iff hvI _).mp hyH⟩⟩⟩
    · rintro ⟨hv2, hmem, hnot⟩
      have hvI : ℬ₁.part v = .I := (e.map_part v).symm.trans hv2
      refine ⟨hvI, (e.mem_H_iff hvI _).mp hmem, fun ⟨hxH, ⟨hyg, hyH⟩⟩ ↦ hnot
        ⟨(e.mem_H_iff hvI _).mpr hxH, ⟨hyg, (e.mem_H_iff hvI _).mpr hyH⟩⟩⟩

private lemma chainMap_mul {ℬ₁ : BunchOfLayerGroups.{u, v}} {ℬ₂ : BunchOfLayerGroups.{u', v'}}
    (e : BunchEmbedding ℬ₁ ℬ₂) (x y : ChainCarrier ℬ₁) :
    (⟨e.skEmbed (x * y).1, mapLayerElem e (x * y).1 (x * y).2⟩ : ChainCarrier ℬ₂) =
      ⟨e.skEmbed x.1, mapLayerElem e x.1 x.2⟩ * ⟨e.skEmbed y.1, mapLayerElem e y.1 y.2⟩ := by
  cases x with | mk u ex => cases y with | mk v ey =>
  rcases le_total u v with huv | hvu
  · exact chainMap_mul_of_le e huv ex ey
  · rw [mul_comm (⟨u, ex⟩ : ChainCarrier ℬ₁) ⟨v, ey⟩,
      mul_comm (⟨e.skEmbed u, _⟩ : ChainCarrier ℬ₂) ⟨e.skEmbed v, _⟩]
    exact chainMap_mul_of_le e hvu ey ex

private lemma chainMap_one {ℬ₁ : BunchOfLayerGroups.{u, v}} {ℬ₂ : BunchOfLayerGroups.{u', v'}}
    (e : BunchEmbedding ℬ₁ ℬ₂) :
    (⟨e.skEmbed ⊥, .grp (e.layerHom ⊥ 1)⟩ : ChainCarrier ℬ₂) = ⟨⊥, .grp 1⟩ := by
  have hmk : ∀ (w : ℬ₂.κ) (_ : w = ⊥) (g : ℬ₂.G w) (_ : g = 1),
      (⟨w, .grp g⟩ : ChainCarrier ℬ₂) = ⟨⊥, .grp 1⟩ := by
    rintro w rfl g rfl; rfl
  exact hmk _ e.map_bot _ (map_one _)

/-- Lift a `BunchEmbedding ℬ₁ ℬ₂` to an `FLeEmbedding (ChainCarrier ℬ₁) (ChainCarrier ℬ₂)`. -/
def fleEmbeddingOfBunchEmbedding {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂) :
    FLeEmbedding (ChainCarrier ℬ₁) (ChainCarrier ℬ₂) where
  toFun x := ⟨e.skEmbed x.1, mapLayerElem e x.1 x.2⟩
  map_sup' x y := by
    have hmono := (chainMap_strictMono e).monotone
    rcases le_total x y with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (hmono h)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (hmono h)]
  map_inf' x y := by
    have hmono := (chainMap_strictMono e).monotone
    rcases le_total x y with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hmono h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hmono h)]
  map_mul' x y := by exact chainMap_mul e x y
  map_himp' x y := by
    change (⟨e.skEmbed (chainResCompl (x * chainResCompl y)).1,
        mapLayerElem e _ (chainResCompl (x * chainResCompl y)).2⟩ : ChainCarrier ℬ₂) =
      chainResCompl (⟨e.skEmbed x.1, mapLayerElem e x.1 x.2⟩ *
        chainResCompl ⟨e.skEmbed y.1, mapLayerElem e y.1 y.2⟩)
    rw [chainMap_resCompl e, chainMap_mul e, chainMap_resCompl e]
  map_one' := by exact chainMap_one e
  map_falsum' := by
    change (⟨e.skEmbed (chainResCompl 1).1,
        mapLayerElem e _ (chainResCompl 1).2⟩ : ChainCarrier ℬ₂) = chainResCompl 1
    rw [chainMap_resCompl e]
    exact congrArg chainResCompl (chainMap_one e)
  inj' := by exact (chainMap_strictMono e).injective

@[simp] theorem fleEmbeddingOfBunchEmbedding_apply_grp {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂)
    (u : ℬ₁.κ) (g : ℬ₁.G u) :
    fleEmbeddingOfBunchEmbedding e ⟨u, .grp g⟩ = ⟨e.skEmbed u, .grp (e.layerHom u g)⟩ := rfl

@[simp] theorem fleEmbeddingOfBunchEmbedding_apply_dot {ℬ₁ : BunchOfLayerGroups.{u, v}}
    {ℬ₂ : BunchOfLayerGroups.{u', v'}} (e : BunchEmbedding ℬ₁ ℬ₂)
    {u : ℬ₁.κ} (hu : ℬ₁.part u = .I) (a : ℬ₁.H u hu) :
    fleEmbeddingOfBunchEmbedding e ⟨u, .dot hu a⟩ =
      ⟨e.skEmbed u, .dot (e.map_part u ▸ hu) ⟨e.layerHom u a.1, (e.mem_H_iff hu a.1).mpr a.2⟩⟩ :=
  rfl

/-- An `FLeEmbedding` preserves the skeleton partition assignment `partOfSkeleton`. -/
theorem partOfSkeleton_map_fleEmbedding {X Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (ι : FLeEmbedding X Y) (w : Skeleton X) (hw : skeletonPred (ι w.val)) :
    partOfSkeleton (⟨ι w.val, hw⟩ : Skeleton Y) = partOfSkeleton w := by
  have heq_o : (ι w.val = 1 ∧ (FLeAlgebra.falsum : Y) = 1) ↔
      (w.val = 1 ∧ (FLeAlgebra.falsum : X) = 1) := by
    constructor <;> rintro ⟨h1, hf⟩
    · exact ⟨ι.injective (h1.trans ι.map_one.symm),
        ι.injective (ι.map_falsum.trans (hf.trans ι.map_one.symm))⟩
    · exact ⟨(congrArg ι h1).trans ι.map_one,
        ι.map_falsum.symm.trans ((congrArg ι hf).trans ι.map_one)⟩
  have heq_I : (resCompl (ι w.val) * resCompl (ι w.val) = resCompl (ι w.val)) ↔
      (resCompl w.val * resCompl w.val = resCompl w.val) := by
    rw [← ι.map_resCompl, ← ι.map_mul, ι.injective.eq_iff]
  classical
  change (if ι w.val = 1 ∧ (FLeAlgebra.falsum : Y) = 1 then BunchPart.o
      else if resCompl (ι w.val) * resCompl (ι w.val) = resCompl (ι w.val) then BunchPart.I
      else BunchPart.J) =
    (if w.val = 1 ∧ (FLeAlgebra.falsum : X) = 1 then BunchPart.o
      else if resCompl w.val * resCompl w.val = resCompl w.val then BunchPart.I else BunchPart.J)
  simp only [heq_o, heq_I]

/-- Extract a `BunchEmbedding (chainToBunch X hoeX) (chainToBunch Y hoeY)` from an
`FLeEmbedding X Y`. -/
noncomputable def bunchEmbeddingOfFLeEmbedding {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : FLeEmbedding X Y) :
    BunchEmbedding (chainToBunch X hoeX) (chainToBunch Y hoeY) :=
  let sk : Skeleton X ↪o Skeleton Y := {
    toFun := fun w ↦ ⟨ι w.val, ⟨by rw [← ι.map_one, ι.map_le_map_iff]; exact w.one_le,
      by rw [← ι.map_mul, w.mul_self]⟩⟩
    inj' := fun w₁ w₂ h ↦ Skeleton.ext (ι.injective (congrArg Skeleton.val h))
    map_rel_iff' := fun {w₁ w₂} ↦ by
      change ι w₁.val ≤ ι w₂.val ↔ w₁.val ≤ w₂.val; exact ι.map_le_map_iff
  }
  have hsk_val : ∀ w : Skeleton X, (sk w).val = ι w.val := fun _ ↦ rfl
  let lHom (w : Skeleton X) :
      @OrderMonoidHom (LayerGroupCarrier X w) (LayerGroupCarrier Y (sk w))
        (LayerGroupCarrier.instLinearOrder w).toPreorder
        (LayerGroupCarrier.instLinearOrder (sk w)).toPreorder
        (LayerGroupCarrier.commGroup hoeX w).toMonoid.toMulOneClass
        (LayerGroupCarrier.commGroup hoeY (sk w)).toMonoid.toMulOneClass := by
    let _ := LayerGroupCarrier.commGroup hoeX w
    let _ := LayerGroupCarrier.commGroup hoeY (sk w)
    exact {
      toFun := fun x ↦ ⟨ι x.val, by
        refine ⟨by rw [mem_layerSet_iff, hsk_val, ← ι.map_himp, mem_layerSet_iff.mp x.mem_layerSet],
          fun hwI hdot ↦ ?_⟩
        have hwI_X : partOfSkeleton w = .I :=
          (partOfSkeleton_map_fleEmbedding ι w _).symm.trans hwI
        have hfix : ((ι x.val ⇨ ι w.val) ⇨ ι w.val) = ι x.val := by
          rw [← ι.map_himp, ← ι.map_himp,
            (not_mem_dotSet_iff_himp_himp_eq hoeX hwI_X x.mem_layerSet).mp
              (x.not_mem_dotSet hwI_X)]
        exact ((not_mem_dotSet_iff_himp_himp_eq hoeY hwI
          (by rw [mem_layerSet_iff, hsk_val, ← ι.map_himp, mem_layerSet_iff.mp x.mem_layerSet])).mpr
          hfix) hdot⟩
      map_one' := LayerGroupCarrier.ext rfl
      map_mul' := fun x y ↦ by
        apply LayerGroupCarrier.ext
        change ι (LayerGroupCarrier.mulCarrier hoeX w x y).val =
          (LayerGroupCarrier.mulCarrier hoeY (sk w) _ _).val
        by_cases hwI : partOfSkeleton w = .I
        · have hwI_Y : partOfSkeleton (sk w) = .I :=
            (partOfSkeleton_map_fleEmbedding ι w _).trans hwI
          rw [LayerGroupCarrier.mulCarrier_val_of_I hoeX hwI,
            LayerGroupCarrier.mulCarrier_val_of_I hoeY hwI_Y]
          simp only [ι.map_himp, ι.map_mul, hsk_val]
        · have hwI_Y : partOfSkeleton (sk w) ≠ .I :=
            fun h ↦ hwI ((partOfSkeleton_map_fleEmbedding ι w _).symm.trans h)
          rw [LayerGroupCarrier.mulCarrier_val_of_not_I hoeX hwI,
            LayerGroupCarrier.mulCarrier_val_of_not_I hoeY hwI_Y, ι.map_mul]
      monotone' := fun _ _ hxy ↦ ι.map_le_map_iff.mpr hxy
    }
  {
    skEmbed := sk
    map_bot := Skeleton.ext ι.map_one
    map_part := fun w ↦ partOfSkeleton_map_fleEmbedding ι w _
    layerHom := lHom
    layerHom_inj := fun _ _ _ h ↦
      LayerGroupCarrier.ext (ι.injective (congrArg LayerGroupCarrier.val h))
    comm := fun {u v} _ x ↦ LayerGroupCarrier.ext (ι.map_mul v.val x.val)
    mem_H_iff := fun {w} _ x ↦ by
      let w' : Skeleton X := w; let x' : LayerGroupCarrier X w' := x
      change invertibleSubPred Y (sk w') (ι x'.val) ↔ invertibleSubPred X w' x'.val
      simp only [invertibleSubPred_iff, mem_layerSet_iff, hsk_val, ← ι.map_himp,
        ← ι.map_resCompl, ← ι.map_mul, ι.injective.eq_iff, ι.map_lt_map_iff]
    map_upperNeighbor_one := fun {w} hw ↦ by
      let w' : Skeleton X := w
      have hw' : partOfSkeleton w' = .J := hw
      have hwY : partOfSkeleton (sk w') = .J :=
        (partOfSkeleton_map_fleEmbedding ι w' _).trans hw'
      let _ := LayerGroupCarrier.commGroup hoeX w'
      let _ := LayerGroupCarrier.commGroup hoeY (sk w')
      let _ := LayerGroupCarrier.isOrderedMonoid hoeX w'
      let _ := LayerGroupCarrier.isOrderedMonoid hoeY (sk w')
      have hupX : upperNeighbor (1 : LayerGroupCarrier X w') =
          (lowerNeighbor (1 : LayerGroupCarrier X w'))⁻¹ := by rw [lowerNeighbor_inv, inv_one]
      have hupY : upperNeighbor (1 : LayerGroupCarrier Y (sk w')) =
          (lowerNeighbor (1 : LayerGroupCarrier Y (sk w')))⁻¹ := by rw [lowerNeighbor_inv, inv_one]
      change lHom w' (upperNeighbor (1 : LayerGroupCarrier X w')) =
        upperNeighbor (1 : LayerGroupCarrier Y (sk w'))
      rw [hupX, hupY, map_inv]
      congr 1; apply LayerGroupCarrier.ext
      change ι (@lowerNeighbor (LayerGroupCarrier X w')
          (LayerGroupCarrier.instLinearOrder w').toPartialOrder
          (LayerGroupCarrier.oneCarrier hoeX w')).val =
        (@lowerNeighbor (LayerGroupCarrier Y (sk w'))
          (LayerGroupCarrier.instLinearOrder (sk w')).toPartialOrder
          (LayerGroupCarrier.oneCarrier hoeY (sk w'))).val
      rw [lowerNeighbor_one_of_kappaJ hoeX hw', lowerNeighbor_one_of_kappaJ hoeY hwY]
      exact ι.map_resCompl w'.val
  }

@[simp] theorem bunchEmbeddingOfFLeEmbedding_skEmbed_val {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : FLeEmbedding X Y)
    (u : Skeleton X) :
    ((bunchEmbeddingOfFLeEmbedding hoeX hoeY ι).skEmbed u).val = ι u.val := rfl

@[simp] theorem bunchEmbeddingOfFLeEmbedding_layerHom_val {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : FLeEmbedding X Y)
    (u : Skeleton X) (x : LayerGroupCarrier X u) :
    ((bunchEmbeddingOfFLeEmbedding hoeX hoeY ι).layerHom u x).val = ι x.val := rfl

end EmbeddingsBridge

section Corollary32

/-- Literal conditions `(E1)` and `(E2)` of Corollary 3.2 (`HogyanLatszikCOR`) on the
restrictions of `ι : X → Y` to `Skeleton X` and each layer group `LayerGroupCarrier X u`. -/
def SatisfiesCor32E1E2 {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : X → Y) : Prop :=
  ∃ (hsk : ∀ u : Skeleton X, skeletonPred (ι u.val)),
    (∀ u v : Skeleton X, ι u.val ≤ ι v.val ↔ u.val ≤ v.val) ∧
    (ι (⊥ : Skeleton X).val = (⊥ : Skeleton Y).val) ∧
    (∀ u : Skeleton X, partOfSkeleton ⟨ι u.val, hsk u⟩ = partOfSkeleton u) ∧
    (∃ (hgrp : ∀ (u : Skeleton X) (x : LayerGroupCarrier X u),
        ι x.val ∈ layerSet Y ⟨ι u.val, hsk u⟩ ∧
          (partOfSkeleton ⟨ι u.val, hsk u⟩ = .I → ι x.val ∉ dotSet Y ⟨ι u.val, hsk u⟩)),
      (∀ (u : Skeleton X) (x y : LayerGroupCarrier X u), ι x.val ≤ ι y.val ↔ x.val ≤ y.val) ∧
      (∀ (u : Skeleton X) (x y : LayerGroupCarrier X u),
        ι (LayerGroupCarrier.mulCarrier hoeX u x y).val =
          (LayerGroupCarrier.mulCarrier hoeY ⟨ι u.val, hsk u⟩
            ⟨ι x.val, hgrp u x⟩ ⟨ι y.val, hgrp u y⟩).val) ∧
      (∀ {u v : Skeleton X}, u ≤ v → ∀ x : LayerGroupCarrier X u,
        ι (v.val * x.val) = ι v.val * ι x.val) ∧
      (∀ (u : Skeleton X), partOfSkeleton u = .I → ∀ x : LayerGroupCarrier X u,
        invertibleSubPred Y ⟨ι u.val, hsk u⟩ (ι x.val) ↔ invertibleSubPred X u x.val) ∧
      (∀ (u : Skeleton X), partOfSkeleton u = .J →
        ι (@upperNeighbor (LayerGroupCarrier X u)
            (LayerGroupCarrier.instLinearOrder u).toPartialOrder
            (LayerGroupCarrier.oneCarrier hoeX u)).val =
          (@upperNeighbor (LayerGroupCarrier Y ⟨ι u.val, hsk u⟩)
            (LayerGroupCarrier.instLinearOrder ⟨ι u.val, hsk u⟩).toPartialOrder
            (LayerGroupCarrier.oneCarrier hoeY ⟨ι u.val, hsk u⟩)).val))

/-- Additional condition `(E3)` fixing the action of `ι` on dotted elements $a \cdot u'$ for
$u \in \kappa_I$ and $a \in H_u$. -/
def SatisfiesCor32E3 {X : Type*} {Y : Type*} [FLeAlgebra X] [FLeAlgebra Y]
    (ι : X → Y) : Prop :=
  ∀ u : Skeleton X, partOfSkeleton u = .I → ∀ a : X, invertibleSubPred X u a →
    ι (a * resCompl u.val) = ι a * resCompl (ι u.val)

private lemma mulCarrier_val_congr {Y : Type*} [FLeAlgebra Y] [IsLinearFLe Y]
    [IsInvolutiveFLe Y] (hoeY : IsOddOrEvenFLe Y) {v₁ v₂ : Skeleton Y} (hv : v₁ = v₂)
    {x₁ y₁ : LayerGroupCarrier Y v₁} {x₂ y₂ : LayerGroupCarrier Y v₂}
    (hx : x₁.val = x₂.val) (hy : y₁.val = y₂.val) :
    (LayerGroupCarrier.mulCarrier hoeY v₁ x₁ y₁).val =
      (LayerGroupCarrier.mulCarrier hoeY v₂ x₂ y₂).val := by
  subst hv; rw [LayerGroupCarrier.ext hx, LayerGroupCarrier.ext hy]

private lemma upperNeighbor_one_val_congr {Y : Type*} [FLeAlgebra Y] [IsLinearFLe Y]
    [IsInvolutiveFLe Y] (hoeY : IsOddOrEvenFLe Y) {v₁ v₂ : Skeleton Y} (hv : v₁ = v₂) :
    (@upperNeighbor (LayerGroupCarrier Y v₁) (LayerGroupCarrier.instLinearOrder v₁).toPartialOrder
        (LayerGroupCarrier.oneCarrier hoeY v₁)).val =
      (@upperNeighbor (LayerGroupCarrier Y v₂)
        (LayerGroupCarrier.instLinearOrder v₂).toPartialOrder
        (LayerGroupCarrier.oneCarrier hoeY v₂)).val := by
  subst hv; rfl

/-- `SatisfiesCor32E1E2` is equivalent to the existence of a `BunchEmbedding` extending the
restrictions of `ι` to `Skeleton X` and `LayerGroupCarrier X u`. -/
theorem satisfiesCor32E1E2_iff_exists_bunchEmbedding {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : X → Y) :
    SatisfiesCor32E1E2 hoeX hoeY ι ↔
      ∃ e : BunchEmbedding (chainToBunch X hoeX) (chainToBunch Y hoeY),
        (∀ u : Skeleton X, (e.skEmbed u).val = ι u.val) ∧
        (∀ (u : Skeleton X) (x : LayerGroupCarrier X u), (e.layerHom u x).val = ι x.val) := by
  constructor
  · rintro ⟨hsk, hsk_ord, hsk_bot, hsk_part, hgrp, hgrp_ord, hgrp_mul, hcomm, hmemH, hup⟩
    refine ⟨{
      skEmbed := {
        toFun := fun u ↦ ⟨ι u.val, hsk u⟩
        inj' := fun u₁ u₂ h ↦ Skeleton.ext (le_antisymm
          ((hsk_ord u₁ u₂).mp (congrArg Skeleton.val h).le)
          ((hsk_ord u₂ u₁).mp (congrArg Skeleton.val h).ge))
        map_rel_iff' := fun {u₁ u₂} ↦ hsk_ord u₁ u₂
      }
      map_bot := Skeleton.ext hsk_bot
      map_part := hsk_part
      layerHom := fun u ↦ {
        toFun := fun x ↦ ⟨ι x.val, hgrp u x⟩
        map_one' := LayerGroupCarrier.ext rfl
        map_mul' := fun x y ↦ LayerGroupCarrier.ext (hgrp_mul u x y)
        monotone' := fun x y hxy ↦ (hgrp_ord u x y).mpr hxy
      }
      layerHom_inj := fun u x y h ↦ LayerGroupCarrier.ext (le_antisymm
        ((hgrp_ord u x y).mp (congrArg LayerGroupCarrier.val h).le)
        ((hgrp_ord u y x).mp (congrArg LayerGroupCarrier.val h).ge))
      comm := fun {_ _} huv x ↦ LayerGroupCarrier.ext (hcomm huv x)
      mem_H_iff := fun {u} hu x ↦ hmemH u hu x
      map_upperNeighbor_one := fun {u} hu ↦ LayerGroupCarrier.ext (hup u hu)
    }, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨e, hsk_eq, hgrp_eq⟩
    have hsk : ∀ u : Skeleton X, skeletonPred (ι u.val) := fun u ↦
      hsk_eq u ▸ (e.skEmbed u).prop
    have hskel_eq : ∀ u : Skeleton X, (⟨ι u.val, hsk u⟩ : Skeleton Y) = e.skEmbed u :=
      fun u ↦ Skeleton.ext (hsk_eq u).symm
    refine ⟨hsk, fun u v ↦ ?_, ?_, fun u ↦ ?_, ?_⟩
    · let u' : (chainToBunch X hoeX).κ := u; let v' : (chainToBunch X hoeX).κ := v
      rw [← hsk_eq u, ← hsk_eq v]; exact e.skEmbed.le_iff_le (a := u') (b := v')
    · have hbot : (e.skEmbed (⊥ : (chainToBunch X hoeX).κ) : Skeleton Y).val =
          (⊥ : Skeleton Y).val := congrArg Skeleton.val e.map_bot
      rw [← hsk_eq ⊥]; exact hbot
    · let u' : (chainToBunch X hoeX).κ := u
      have hp : partOfSkeleton (e.skEmbed u' : Skeleton Y) = partOfSkeleton u := e.map_part u'
      rw [hskel_eq u]; exact hp
    · have hgrp : ∀ (u : Skeleton X) (x : LayerGroupCarrier X u),
          ι x.val ∈ layerSet Y ⟨ι u.val, hsk u⟩ ∧
            (partOfSkeleton ⟨ι u.val, hsk u⟩ = .I → ι x.val ∉ dotSet Y ⟨ι u.val, hsk u⟩) := by
        intro u x
        let u' : (chainToBunch X hoeX).κ := u; let x' : (chainToBunch X hoeX).G u' := x
        rw [hskel_eq u, ← hgrp_eq u x]
        exact (e.layerHom u' x' : LayerGroupCarrier Y (e.skEmbed u')).prop
      refine ⟨hgrp, fun u x y ↦ ?_, fun u x y ↦ ?_, fun {u v} huv x ↦ ?_,
        fun u hu x ↦ ?_, fun u hu ↦ ?_⟩
      · let u' : (chainToBunch X hoeX).κ := u
        let x' : (chainToBunch X hoeX).G u' := x; let y' : (chainToBunch X hoeX).G u' := y
        have hl := ((OrderHomClass.mono (e.layerHom u')).strictMono_of_injective
          (e.layerHom_inj u')).le_iff_le (a := x') (b := y')
        rw [← hgrp_eq u x, ← hgrp_eq u y]; exact hl
      · let u' : (chainToBunch X hoeX).κ := u
        let x' : (chainToBunch X hoeX).G u' := x; let y' : (chainToBunch X hoeX).G u' := y
        have hmul : (e.layerHom u' (LayerGroupCarrier.mulCarrier hoeX u x y :
            (chainToBunch X hoeX).G u') : LayerGroupCarrier Y (e.skEmbed u')).val =
            (LayerGroupCarrier.mulCarrier hoeY (e.skEmbed u')
              (e.layerHom u' x') (e.layerHom u' y')).val :=
          congrArg LayerGroupCarrier.val ((e.layerHom u').map_mul x' y')
        exact (hgrp_eq u (LayerGroupCarrier.mulCarrier hoeX u x y)).symm.trans
          (hmul.trans (mulCarrier_val_congr hoeY (hskel_eq u).symm (hgrp_eq u x) (hgrp_eq u y)))
      · let u' : (chainToBunch X hoeX).κ := u; let v' : (chainToBunch X hoeX).κ := v
        let x' : (chainToBunch X hoeX).G u' := x
        let tx : LayerGroupCarrier X v := (chainToBunch X hoeX).tr (huv : u' ≤ v') x'
        have hcm : (e.layerHom v' tx : LayerGroupCarrier Y (e.skEmbed v')).val =
            ((chainToBunch Y hoeY).tr (e.skEmbed.monotone (huv : u' ≤ v'))
              (e.layerHom u' x') : LayerGroupCarrier Y (e.skEmbed v')).val :=
          congrArg LayerGroupCarrier.val (e.comm (huv : u' ≤ v') x')
        have h1 : ι (v.val * x.val) =
            (e.layerHom v' tx : LayerGroupCarrier Y (e.skEmbed v')).val :=
          (hgrp_eq v tx).symm
        have h2 : ((chainToBunch Y hoeY).tr (e.skEmbed.monotone (huv : u' ≤ v'))
              (e.layerHom u' x') : LayerGroupCarrier Y (e.skEmbed v')).val =
            ι v.val * ι x.val := by
          change (e.skEmbed v' : Skeleton Y).val *
            (e.layerHom u' x' : LayerGroupCarrier Y _).val = ι v.val * ι x.val
          rw [hsk_eq v, hgrp_eq u x]
        exact h1.trans (hcm.trans h2)
      · let u' : (chainToBunch X hoeX).κ := u; let x' : (chainToBunch X hoeX).G u' := x
        have hm : invertibleSubPred Y (e.skEmbed u')
            (e.layerHom u' x' : LayerGroupCarrier Y (e.skEmbed u')).val ↔
            invertibleSubPred X u x.val := e.mem_H_iff (hu : (chainToBunch X hoeX).part u' = .I) x'
        have hl : invertibleSubPred Y ⟨ι u.val, hsk u⟩ (ι x.val) ↔
            invertibleSubPred Y (e.skEmbed u')
              (e.layerHom u' x' : LayerGroupCarrier Y (e.skEmbed u')).val := by
          rw [hskel_eq u, hgrp_eq u x]
        exact hl.trans hm
      · let u' : (chainToBunch X hoeX).κ := u
        let ux : LayerGroupCarrier X u := @upperNeighbor (LayerGroupCarrier X u)
          (LayerGroupCarrier.instLinearOrder u).toPartialOrder (LayerGroupCarrier.oneCarrier hoeX u)
        have hup : (e.layerHom u' ux : LayerGroupCarrier Y (e.skEmbed u')).val =
            (@upperNeighbor ((chainToBunch Y hoeY).G (e.skEmbed u'))
              ((chainToBunch Y hoeY).ord (e.skEmbed u')).toPartialOrder 1 :
              LayerGroupCarrier Y (e.skEmbed u')).val :=
          congrArg LayerGroupCarrier.val
            (e.map_upperNeighbor_one (hu : (chainToBunch X hoeX).part u' = .J))
        exact (hgrp_eq u ux).symm.trans
          (hup.trans (upperNeighbor_one_val_congr hoeY (hskel_eq u).symm))

/-- Congruence of `SatisfiesCor32E1E2` under maps agreeing on `Skeleton X` and
`LayerGroupCarrier X u`. -/
theorem satisfiesCor32E1E2_of_eq_on {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) {ι₁ ι₂ : X → Y}
    (hsk : ∀ u : Skeleton X, ι₁ u.val = ι₂ u.val)
    (hgrp : ∀ (u : Skeleton X) (x : LayerGroupCarrier X u), ι₁ x.val = ι₂ x.val)
    (h : SatisfiesCor32E1E2 hoeX hoeY ι₁) : SatisfiesCor32E1E2 hoeX hoeY ι₂ := by
  obtain ⟨e, he_sk, he_grp⟩ := (satisfiesCor32E1E2_iff_exists_bunchEmbedding hoeX hoeY ι₁).mp h
  exact (satisfiesCor32E1E2_iff_exists_bunchEmbedding hoeX hoeY ι₂).mpr
    ⟨e, fun u ↦ (he_sk u).trans (hsk u), fun u x ↦ (he_grp u x).trans (hgrp u x)⟩

/-- Repaired Corollary 3.2 (`HogyanLatszikCOR`): for odd or even involutive
$\mathrm{FL}_e$-chains $X, Y$, a map $\iota : X \to Y$ is the underlying function of an
`FLeEmbedding X Y` if and only if it satisfies `(E1)–(E2)` (`SatisfiesCor32E1E2`) together with
`(E3)` (`SatisfiesCor32E3`). -/
theorem cor3_2_repaired_iff {X : Type u} {Y : Type v}
    [FLeAlgebra X] [FLeAlgebra Y] [IsLinearFLe X] [IsLinearFLe Y]
    [IsInvolutiveFLe X] [IsInvolutiveFLe Y]
    (hoeX : IsOddOrEvenFLe X) (hoeY : IsOddOrEvenFLe Y) (ι : X → Y) :
    (∃ e : FLeEmbedding X Y, (e : X → Y) = ι) ↔
      SatisfiesCor32E1E2 hoeX hoeY ι ∧ SatisfiesCor32E3 ι := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨?_, fun u _ a _ ↦ by rw [e.map_mul, e.map_resCompl]⟩
    exact (satisfiesCor32E1E2_iff_exists_bunchEmbedding hoeX hoeY e).mpr
      ⟨bunchEmbeddingOfFLeEmbedding hoeX hoeY e, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨h12, h3⟩
    obtain ⟨e_ℬ, hsk, hgrp⟩ :=
      (satisfiesCor32E1E2_iff_exists_bunchEmbedding hoeX hoeY ι).mp h12
    let e_chain : FLeEmbedding (ChainCarrier (chainToBunch X hoeX))
        (ChainCarrier (chainToBunch Y hoeY)) := fleEmbeddingOfBunchEmbedding e_ℬ
    let e : FLeEmbedding X Y :=
      (fleIsoChainToBunch Y hoeY).toFLeEmbedding.comp
        (e_chain.comp (fleIsoChainToBunch X hoeX).symm.toFLeEmbedding)
    refine ⟨e, funext fun x ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (fleIsoChainToBunch X hoeX).toEquiv.surjective x
    have hsymm : (fleIsoChainToBunch X hoeX).symm (fleIsoChainToBunch X hoeX z) = z :=
      (fleIsoChainToBunch X hoeX).symm_apply_apply z
    change (fleIsoChainToBunch Y hoeY)
      (e_chain ((fleIsoChainToBunch X hoeX).symm (fleIsoChainToBunch X hoeX z))) =
        ι (fleIsoChainToBunch X hoeX z)
    rw [hsymm]
    cases z with | mk u ez => cases ez with
    | grp g =>
      let u' : Skeleton X := u; let g' : LayerGroupCarrier X u' := g
      have h1 : (fleIsoChainToBunch Y hoeY) (e_chain ⟨u, .grp g⟩) =
          (e_ℬ.layerHom u' g').val := rfl
      have h2 : (fleIsoChainToBunch X hoeX) ⟨u, .grp g⟩ = g'.val := rfl
      exact h1.trans ((hgrp u' g').trans (congrArg ι h2.symm))
    | dot hu a =>
      let u' : Skeleton X := u; let a' : LayerGroupCarrier X u' := a.1
      let vY : Skeleton Y := e_ℬ.skEmbed u
      have h1 : (fleIsoChainToBunch Y hoeY) (e_chain ⟨u, .dot hu a⟩) =
          (e_ℬ.layerHom u' a').val * resCompl vY.val := rfl
      have h2 : (fleIsoChainToBunch X hoeX) ⟨u, .dot hu a⟩ = a'.val * resCompl u'.val := rfl
      rw [h1, h2, hgrp u' a', hsk u']
      exact (h3 u' hu a'.val a.2).symm

end Corollary32

section Cor32Counterexample

/-- The 3-element odd Sugihara chain $\mathbf{S}_3$ presented as a bunch of layer groups over
`Bool`: $\kappa = \{\mathrm{false} < \mathrm{true}\}$, $\kappa_o = \{\mathrm{false}\}$,
$\kappa_I = \{\mathrm{true}\}$, trivial layer groups `Unit`, and `H true = Set.univ`. -/
def cor3_2_threeEltBunch : BunchOfLayerGroups.{0, 0} where
  κ := Bool
  skOrder := inferInstance
  skBot := { bot := false, bot_le := Bool.false_le }
  part := fun b ↦ if b then .I else .o
  G := fun _ ↦ Unit
  grp := fun _ ↦ inferInstance
  ord := fun _ ↦ inferInstance
  mono := fun _ ↦ ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  H := fun _ _ ↦
    { carrier := Set.univ
      mul_mem' := fun _ _ ↦ trivial
      one_mem' := trivial
      inv_mem' := fun _ ↦ trivial }
  tr := fun {_ _} _ ↦ OrderMonoidHom.id Unit
  tr_self := fun _ ↦ rfl
  tr_comp := fun _ _ ↦ rfl
  kappaO_sub_bot := fun {u} hu ↦ by cases u with | false => rfl | true => simp at hu
  tr_mem_H := fun _ _ _ ↦ trivial
  discrete_of_kappaJ := fun {u} hu ↦ by cases u <;> simp at hu
  tr_lowerNeighbor_one := fun {u _} hu _ ↦ by cases u <;> simp at hu

/-- A self-map of `ChainCarrier cor3_2_threeEltBunch` acting as the identity on the skeleton and
on every layer group while mapping the dotted element `⟨true, .dot _ 1⟩` to `⟨false, .grp ()⟩`. -/
def cor3_2_badMap :
    ChainCarrier cor3_2_threeEltBunch → ChainCarrier cor3_2_threeEltBunch
  | ⟨u, .grp g⟩ => ⟨u, .grp g⟩
  | ⟨true, .dot _ _⟩ => ⟨false, .grp ()⟩
  | ⟨false, .dot hu _⟩ => False.elim (by cases hu)

/-- Counterexample to the unamended Corollary 3.2 (`HogyanLatszikCOR`): `cor3_2_badMap` satisfies
`(E1)` and `(E2)` (`SatisfiesCor32E1E2`), yet fails injectivity and is not the underlying
function of any `FLeEmbedding`. -/
theorem cor3_2_counterexample :
    SatisfiesCor32E1E2 (isOddOrEvenFLe_chainCarrier cor3_2_threeEltBunch)
        (isOddOrEvenFLe_chainCarrier cor3_2_threeEltBunch) cor3_2_badMap ∧
      ¬ Function.Injective cor3_2_badMap ∧
      ¬ ∃ e : FLeEmbedding (ChainCarrier cor3_2_threeEltBunch)
          (ChainCarrier cor3_2_threeEltBunch), (e : _ → _) = cor3_2_badMap := by
  let hoe := isOddOrEvenFLe_chainCarrier cor3_2_threeEltBunch
  have hid : SatisfiesCor32E1E2 hoe hoe id :=
    ((cor3_2_repaired_iff hoe hoe id).mp ⟨FLeEmbedding.refl, rfl⟩).1
  have h12 : SatisfiesCor32E1E2 hoe hoe cor3_2_badMap := by
    refine satisfiesCor32E1E2_of_eq_on hoe hoe (fun u ↦ ?_) (fun u x ↦ ?_) hid
    · rw [skeleton_val_eq u]; cases u.val.fst <;> rfl
    · rcases x with ⟨⟨w, e⟩, hxprop⟩
      have hg := (layerGroupCarrier_chainCarrier_prop ⟨⟨w, e⟩, hxprop⟩).2
      cases e with
      | grp _ => cases w <;> rfl
      | dot _ _ => exact False.elim hg
  have hnot_inj : ¬ Function.Injective cor3_2_badMap := by
    intro hinj
    have hdot : cor3_2_badMap ⟨true, .dot rfl 1⟩ = cor3_2_badMap ⟨false, .grp ()⟩ := rfl
    exact Bool.noConfusion (congrArg Sigma.fst (hinj hdot))
  refine ⟨h12, hnot_inj, ?_⟩
  rintro ⟨e, he⟩
  exact hnot_inj (he ▸ e.injective)

end Cor32Counterexample

end Papers.arxiv_2312_05845

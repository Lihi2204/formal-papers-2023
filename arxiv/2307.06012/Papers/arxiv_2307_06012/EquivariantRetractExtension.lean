module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Yu. M. Smirnov's
   General Equivariant Shape Theory", arXiv:2307.06012 (v4), https://arxiv.org/abs/2307.06012,
   DOI: https://doi.org/10.1016/j.topol.2013.04.015. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.EquivariantRetract.ArensEells
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Extension
public import PaperLib.Topology.FixedPoint.EquivariantRetract.RightShift
public import Papers.arxiv_2307_06012.EquivariantRetractDefs

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Section 2–3 Recalls: Antonian–Mardešić Characterization, Theorem 1, and Arens–Eells Basics

This module provides 1:1 recalls inside `namespace Papers.arxiv_2307_06012` of the cited
Antonian–Mardešić and Arens–Eells results in `main.tex` (`arXiv:2307.06012v4`, lines 132–257),
delegating to `PaperLib.Topology.FixedPoint.EquivariantRetract.{Extension, ArensEells, RightShift}`:

* `Papers.arxiv_2307_06012.dugundji_extension_space`: Dugundji's extension theorem for metrizable
  spaces into normed spaces.
* `Papers.arxiv_2307_06012.isEquivariantANR_iff_isEquivariantANE` ($G$-ANR $\iff$ metrizable and
  $G$-ANE), `Papers.arxiv_2307_06012.isEquivariantAR_iff_isEquivariantAE` ($G$-AR $\iff$
  metrizable and $G$-AE), `TopologicalSpace.IsEquivariantANR.isEquivariantANE`,
  `TopologicalSpace.IsEquivariantANR.exists_extension`, `isEquivariantAR_imp_isEquivariantAE`,
  `IsOpen.isEquivariantANE_subMulAction`, `IsOpen.isEquivariantANR_subMulAction`, and
  `TopologicalSpace.IsEquivariantANR.of_equivariantRetract` (`main.tex:132-133`).
* `Papers.arxiv_2307_06012.TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict`:
  **Theorem 1** (`main.tex:140-148`), equivariant homotopy extension to an open invariant
  neighborhood.
* `Papers.arxiv_2307_06012.isEquivariantAE_rightShiftSpace`,
  `Papers.arxiv_2307_06012.isEquivariantANR_rightShiftSpace_open`: right-shift spaces
  `RightShiftSpace G E` are $G$-AE/$G$-AR and their open invariant subsets are $G$-ANR spaces.
* `Papers.arxiv_2307_06012.pointBasis`, `arensEellsNorm_eq_norm`, `isometry_diracSub`,
  `isClosedEmbedding_diracSub`: Section 3 **Lemma 1** (`main.tex:233-235`), **Eq. (1)**
  (`main.tex:239-242`), and **Eq. (2) & Theorem 2** (`main.tex:248-257`).
-/

public section

open Filter Metric MulAction OptimalTransport PaperLib PaperLib.MulAction
  PaperLib.OptimalTransport PaperLib.TopologicalSpace Set TopologicalSpace Topology

universe u v w

namespace Papers.arxiv_2307_06012

/-! ### 0. Dugundji Extension Theorem for Metrizable Spaces -/

section Dugundji

variable {Z E : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dugundji's extension theorem: any continuous map `f : s → E` from a closed subset `s` of a
metrizable space `Z` into a real normed space `E` extends to a continuous map `F : Z → E` whose
values lie in `convexHull ℝ (Set.range f)` whenever `s` is nonempty. -/
theorem dugundji_extension_space {s : Set Z} (hs : IsClosed s) (f : C(s, E)) :
    ∃ F : C(Z, E),
      F.comp ⟨Subtype.val, continuous_subtype_val⟩ = f ∧
      (s.Nonempty → Set.range F ⊆ convexHull ℝ (Set.range f)) :=
  _root_.TopologicalSpace.dugundji_extension_space hs f

end Dugundji

/-! ### 1. Antonian–Mardešić Characterization ($G$-ANR $\iff$ $G$-ANE, $G$-AR $\iff$ $G$-AE)
(`main.tex:132-133`) -/

section AntonianMardesic

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- **Antonian–Mardešić characterization of $G$-ANR spaces (`main.tex:132-133`)**: for a compact
topological group `G`, a topological $G$-space is a $G$-ANR iff it is metrizable and a $G$-ANE. -/
theorem isEquivariantANR_iff_isEquivariantANE (Y : Type u) [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantANR G Y ↔ MetrizableSpace Y ∧ IsEquivariantANE G Y :=
  PaperLib.TopologicalSpace.isEquivariantANR_iff_isEquivariantANE Y

/-- **Antonian–Mardešić characterization of $G$-AR spaces (`main.tex:132-133`)**: for a compact
topological group `G`, a topological $G$-space is a $G$-AR iff it is metrizable and a $G$-AE. -/
theorem isEquivariantAR_iff_isEquivariantAE (Y : Type u) [TopologicalSpace Y] [MulAction G Y] :
    IsEquivariantAR G Y ↔ MetrizableSpace Y ∧ IsEquivariantAE G Y :=
  PaperLib.TopologicalSpace.isEquivariantAR_iff_isEquivariantAE Y

/-- Forward implication of Antonian–Mardešić for $G$-ANR (`main.tex:132-133`): every $G$-ANR is
a $G$-ANE. -/
theorem TopologicalSpace.IsEquivariantANR.isEquivariantANE {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y) : IsEquivariantANE G Y :=
  PaperLib.TopologicalSpace.IsEquivariantANR.isEquivariantANE hY

/-- Forward implication of Antonian–Mardešić for $G$-AR (`main.tex:132-133`): every $G$-AR is
a $G$-AE. -/
theorem isEquivariantAR_imp_isEquivariantAE {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantAR G Y) : IsEquivariantAE G Y :=
  PaperLib.TopologicalSpace.IsEquivariantAR.isEquivariantAE hY

/-- Cross-universe $G$-ANE extension property of any $G$-ANR space (`main.tex:132-133`). -/
theorem TopologicalSpace.IsEquivariantANR.exists_extension {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y) {Z : Type w} [TopologicalSpace Z]
    [MetrizableSpace Z] [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z}
    (hA : IsClosed (A : Set Z)) (f : EquivariantMap G A Y) :
    ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
      (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.1, hAU a.2⟩ = f a :=
  PaperLib.TopologicalSpace.IsEquivariantANR.exists_extension hY hA f

/-- Cross-universe $G$-AE global extension property of any $G$-AR space (`main.tex:132-133`). -/
theorem isEquivariantAR_exists_extension {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantAR G Y) {Z : Type w} [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z} (hA : IsClosed (A : Set Z))
    (f : EquivariantMap G A Y) :
    ∃ F : EquivariantMap G Z Y, ∀ a : A, F a.1 = f a :=
  PaperLib.TopologicalSpace.IsEquivariantAR.exists_extension hY hA f

/-- Every right-shift space `RightShiftSpace G E` over a compact topological group `G` and real
normed space `E` is a $G$-AE space. -/
theorem isEquivariantAE_rightShiftSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEquivariantAE G (RightShiftSpace G E) :=
  PaperLib.TopologicalSpace.isEquivariantAE_rightShiftSpace

/-- Every right-shift space `RightShiftSpace G E` over a compact topological group `G` and real
normed space `E` is a $G$-AR space. -/
theorem isEquivariantAR_rightShiftSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEquivariantAR G (RightShiftSpace G E) :=
  PaperLib.TopologicalSpace.isEquivariantAR_rightShiftSpace

omit [CompactSpace G] [IsTopologicalGroup G] in
/-- An open $G$-invariant subset of a $G$-ANE is a $G$-ANE. -/
theorem IsOpen.isEquivariantANE_subMulAction {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {U : SubMulAction G Y} (hU : IsOpen (U : Set Y)) (hY : IsEquivariantANE G Y) :
    IsEquivariantANE G U := by
  have : ContinuousSMul G Y := hY.1
  refine ⟨inferInstance, fun {Z _ _ _ _ A} hA f ↦ ?_⟩
  obtain ⟨W, hW_open, hAW, F, hF⟩ :=
    hY.2 hA ((PaperLib.EquivariantMap.subtypeVal G U).comp f)
  let V_set : Set Z := Subtype.val '' (F ⁻¹' (U : Set Y))
  have hV_open : IsOpen V_set := hW_open.isOpenMap_subtype_val _ (hU.preimage F.continuous)
  have hV_inv : ∀ (g : G) (z : Z), z ∈ V_set → g • z ∈ V_set := by
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨g • w, ?_, rfl⟩
    change F (g • w) ∈ (U : Set Y)
    rw [F.map_smul]
    exact U.smul_mem g hw
  let V : SubMulAction G Z := ⟨V_set, hV_inv⟩
  have hAV : (A : Set Z) ⊆ (V : Set Z) := fun z hz ↦ by
    refine ⟨⟨z, hAW hz⟩, ?_, rfl⟩
    change F ⟨z, hAW hz⟩ ∈ (U : Set Y)
    rw [hF ⟨z, hz⟩]
    exact (f ⟨z, hz⟩).2
  have hVW : ∀ v : V, v.1 ∈ (W : Set Z) := fun v ↦ by
    obtain ⟨w, -, hwv⟩ := v.2
    exact hwv ▸ w.2
  have hFV : ∀ v : V, F ⟨v.1, hVW v⟩ ∈ (U : Set Y) := fun v ↦ by
    obtain ⟨w, hw, hwv⟩ := v.2
    have hweq : (⟨v.1, hVW v⟩ : W) = w := Subtype.ext hwv.symm
    exact hweq ▸ hw
  let F' : EquivariantMap G V U :=
    { toContinuousMap :=
        ⟨fun v ↦ ⟨F ⟨v.1, hVW v⟩, hFV v⟩,
          (F.continuous.comp (continuous_subtype_val.subtype_mk hVW)).subtype_mk hFV⟩
      map_smul' := fun g v ↦ Subtype.ext (F.map_smul g ⟨v.1, hVW v⟩) }
  refine ⟨V, hV_open, hAV, F', fun a ↦ Subtype.ext ?_⟩
  exact hF a

/-- Every open $G$-invariant subset of `RightShiftSpace G E` is a $G$-ANR space. -/
theorem isEquivariantANR_rightShiftSpace_open {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : SubMulAction G (RightShiftSpace G E)}
    (hU : IsOpen (U : Set (RightShiftSpace G E))) :
    IsEquivariantANR G U :=
  PaperLib.TopologicalSpace.isEquivariantANR_rightShiftSpace_open hU

/-- Every open $G$-invariant subset of a $G$-ANR space is a $G$-ANR space. -/
theorem IsOpen.isEquivariantANR_subMulAction {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {U : SubMulAction G Y} (hU : IsOpen (U : Set Y)) (hY : IsEquivariantANR G Y) :
    IsEquivariantANR G U :=
  PaperLib.TopologicalSpace.IsOpen.isEquivariantANR_subMulAction hY hU

/-- Every $G$-equivariant retract of a $G$-ANR space is a $G$-ANR space. -/
theorem TopologicalSpace.IsEquivariantANR.of_equivariantRetract {X : Type w} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hY : IsEquivariantANR G Y) (hret : IsEquivariantRetract G X Y) : IsEquivariantANR G X :=
  PaperLib.TopologicalSpace.IsEquivariantANR.of_equivariantRetract hY hret

/-- **Theorem 1 (`main.tex:140-148`)**: if $X$ is a metrizable $G$-space,
$A \subset X$ is closed and $G$-invariant, $Y$ is a $G$-ANR, and $f, g : X \to Y$ are equivariant
maps whose restrictions to $A$ are connected by an equivariant homotopy $H : A \times I \to Y$,
then $H$ extends to an equivariant homotopy $\tilde{H} : V \times I \to Y$ between $f|_V$ and
$g|_V$ on some open $G$-invariant neighborhood $V \supseteq A$. -/
theorem TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict {X : Type u}
    {Y : Type w} [TopologicalSpace X] [MetrizableSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] (hY : IsEquivariantANR G Y)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (f g : EquivariantMap G X Y)
    (H : EquivariantHomotopy (f.comp (PaperLib.EquivariantMap.subtypeVal G A))
      (g.comp (PaperLib.EquivariantMap.subtypeVal G A))) :
    ∃ (V : SubMulAction G X) (_ : IsOpen (V : Set X)) (hAV : (A : Set X) ⊆ (V : Set X))
      (Htilde : EquivariantHomotopy (f.comp (PaperLib.EquivariantMap.subtypeVal G V))
        (g.comp (PaperLib.EquivariantMap.subtypeVal G V))),
      ∀ (t : unitInterval) (a : A), Htilde (t, ⟨a.1, hAV a.2⟩) = H (t, a) :=
  PaperLib.TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict hY hA f g H

end AntonianMardesic

/-! ### 2. Section 3 Classical Arens–Eells Recalls (`main.tex:225-257`) -/

section ArensEellsRecalls

/-- **Lemma 1 (`main.tex:233-235`)**: the pointed differences $B_{x^0} = \{\delta_x - \delta_{x^0}
\mid x \neq x^0\}$ form a Hamel basis of $M(X)$. -/
noncomputable abbrev pointBasis {X : Type u} (x₀ : X) :=
  ZeroMassSignedMeasure.pointBasis x₀

/-- **Eq. (1) (`main.tex:239-242`)**: the projective Arens–Eells norm agrees with the
Kantorovich–Rubinstein norm on $M(X)$. -/
theorem arensEellsNorm_eq_norm {X : Type u} [MetricSpace X] (m : ZeroMassSignedMeasure X) :
    ZeroMassSignedMeasure.arensEellsNorm m = ‖m‖ :=
  ZeroMassSignedMeasure.arensEellsNorm_eq_norm m

/-- **Eq. (2) & Theorem 2 (isometry part, `main.tex:248-257`)**: $i(x) = \delta_x - \delta_{x_0}$
is an isometric embedding of any metric space $X$ into $M(X)$. -/
theorem isometry_diracSub {X : Type u} [MetricSpace X] (x₀ : X) :
    Isometry (ZeroMassSignedMeasure.diracSub x₀) :=
  ZeroMassSignedMeasure.isometry_diracSub x₀

/-- **Eq. (2) & Theorem 2 (closed embedding part, `main.tex:248-257`)**:
$i(x) = \delta_x - \delta_{x_0}$ is a closed embedding of any metric space $X$ into $M(X)$. -/
theorem isClosedEmbedding_diracSub {X : Type u} [MetricSpace X] (x₀ : X) :
    IsClosedEmbedding (ZeroMassSignedMeasure.diracSub x₀) :=
  ZeroMassSignedMeasure.isClosedEmbedding_diracSub x₀

end ArensEellsRecalls

end Papers.arxiv_2307_06012

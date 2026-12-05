module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_01354.Margulis

import PaperLib.Analysis.Convex.ChoquetRepresentation
import PaperLib.Analysis.Convex.MilmanConverse
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Multiplicative Extreme Points, Liouville Property, and Eigenfunction Families

This module formalizes Section 3.1 (`\label{supersubharm}`, `\label{MKlem}`, `\label{MKisexK}`, and
the Liouville corollary) and the `λ`-parameterized eigenfunction sets introduced at the start of
Section 3.2 of Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*,
`arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `WeightedDigraph.normPosHarmonicClosure_eq_posHarmonicSetOne`: on a locally finite graph,
  `ℋ₁⁺` is closed and hence `𝒦 = ℋ₁⁺`.
* `WeightedDigraph.multNormPosHarmonicClosure`,
  `WeightedDigraph.isClosed_multNormPosHarmonicClosure`,
  `WeightedDigraph.isCompact_multNormPosHarmonicClosure`: the set `ℳ` of `G`-multiplicative
  elements of `𝒦` and its closedness and compactness.
* `WeightedDigraph.eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic`: comparison and
  rigidity of normalized positive multiplicative superharmonic and subharmonic functions sharing a
  character (`Lemma supersubharm`).
* `WeightedDigraph.multNormPosHarmonicClosure_eq_extremePoints_closure_convexHull`:
  `ℳ = ex(closure(conv ℳ))` on locally finite connected graphs (`Lemma MKlem`).
* `WeightedDigraph.multNormPosHarmonicClosure_eq_extremePoints`: characterization `ℳ = ex 𝒦` on
  locally finite connected graphs with cocompact nilpotent group actions (`Theorem MKisexK`).
* `WeightedDigraph.liouville_of_potential_zero`: bounded harmonic functions on `(b, 0)` are
  constant (`Corollary 3.2`, Liouville property).
* `WeightedDigraph.posHarmonicSetLambda`, `WeightedDigraph.posSuperharmonicSetOneLambda`,
  `WeightedDigraph.normPosHarmonicClosureLambda`,
  `WeightedDigraph.multNormPosHarmonicClosureLambda`, `WeightedDigraph.posHarmonicSetUnion`,
  `WeightedDigraph.normPosHarmonicClosureUnion`,
  `WeightedDigraph.multNormPosHarmonicClosureUnion`: `λ`-harmonic cones, compact sections, and
  disjoint parameter unions (`Section 3.2`).

## Source correspondence

* Section 3.1 (`main.tex` lines 528–544): `WeightedDigraph.multNormPosHarmonicClosure`,
  `WeightedDigraph.isClosed_posHarmonicSetOne_of_isLocallyFinite`,
  `WeightedDigraph.normPosHarmonicClosure_eq_posHarmonicSetOne`,
  `WeightedDigraph.isClosed_multNormPosHarmonicClosure`,
  `WeightedDigraph.isCompact_multNormPosHarmonicClosure`.
* `\label{MKisexK}` (`main.tex` lines 546–549, proof lines 616–621):
  `WeightedDigraph.multNormPosHarmonicClosure_eq_extremePoints`.
* Liouville property (`main.tex` lines 554–562): `WeightedDigraph.liouville_of_potential_zero`.
* `\label{supersubharm}` (`main.tex` lines 581–590):
  `WeightedDigraph.eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic`,
  `WeightedDigraph.eq_of_mem_multNormPosHarmonicClosure_of_character_eq`.
* `\label{MKlem}` (`main.tex` lines 595–614):
  `WeightedDigraph.multNormPosHarmonicClosure_eq_extremePoints_closure_convexHull`.
* Section 3.2 definitions (`main.tex` lines 625–628): `WeightedDigraph.posHarmonicSetLambda`,
  `WeightedDigraph.posSuperharmonicSetOneLambda`, `WeightedDigraph.normPosHarmonicClosureLambda`,
  `WeightedDigraph.multNormPosHarmonicClosureLambda`, `WeightedDigraph.posHarmonicSetUnion`,
  `WeightedDigraph.normPosHarmonicClosureUnion`,
  `WeightedDigraph.multNormPosHarmonicClosureUnion`,
  `WeightedDigraph.eq_of_mem_posHarmonicSetLambda`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology ENNReal

namespace WeightedDigraph

section LocallyFiniteClosureAndMultiplicativeSet

variable {X : Type*}

/-- On a locally finite graph, the normalized positive harmonic section `ℋ₁⁺` is closed in the
product topology on `X → ℝ` (`main.tex` lines 534–540). -/
theorem isClosed_posHarmonicSetOne_of_isLocallyFinite (W : WeightedDigraph X)
    (hLF : W.IsLocallyFinite) (x₀ : X) :
    IsClosed (W.posHarmonicSetOne x₀) := by
  have heq : W.posHarmonicSetOne x₀ =
      W.harmonicSet ∩ (⋂ y : X, {f : X → ℝ | 0 ≤ f y}) ∩ {f : X → ℝ | f x₀ = 1} := by
    ext f
    simp only [mem_posHarmonicSetOne_iff, mem_posHarmonicSet_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hharm, hnonneg, _⟩, hx₀⟩
      exact ⟨⟨hharm, hnonneg⟩, hx₀⟩
    · rintro ⟨⟨hharm, hnonneg⟩, hx₀⟩
      exact ⟨⟨hharm, hnonneg, ⟨x₀, by linarith⟩⟩, hx₀⟩
  rw [heq]
  exact ((W.isClosed_harmonicSet_of_isLocallyFinite hLF).inter
    (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y))).inter
    (isClosed_eq (continuous_apply x₀) continuous_const)

/-- On a locally finite graph, `𝒦 = ℋ₁⁺` (`main.tex` lines 534–540). -/
theorem normPosHarmonicClosure_eq_posHarmonicSetOne (W : WeightedDigraph X)
    (hLF : W.IsLocallyFinite) (x₀ : X) :
    W.normPosHarmonicClosure x₀ = W.posHarmonicSetOne x₀ := by
  rw [W.normPosHarmonicClosure_def]
  exact (W.isClosed_posHarmonicSetOne_of_isLocallyFinite hLF x₀).closure_eq

/-- On a locally finite graph, every element of `𝒦` is harmonic (`main.tex` line 534). -/
theorem mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) {x₀ : X} {f : X → ℝ}
    (hf : f ∈ W.normPosHarmonicClosure x₀) :
    f ∈ W.harmonicSet := by
  rw [W.normPosHarmonicClosure_eq_posHarmonicSetOne hLF x₀, W.mem_posHarmonicSetOne_iff,
    W.mem_posHarmonicSet_iff] at hf
  exact hf.1.1

/-- The set `ℳ = {f ∈ 𝒦 | ∃ γ : G →* ℝ, IsMultiplicative f γ}` of normalized `G`-multiplicative
elements of `𝒦` (`main.tex` line 532). -/
def multNormPosHarmonicClosure (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) : Set (X → ℝ) :=
  {f ∈ W.normPosHarmonicClosure x₀ | ∃ γ : G →* ℝ, IsMultiplicative (G := G) f γ}

@[simp]
theorem mem_multNormPosHarmonicClosure_iff (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) {f : X → ℝ} :
    f ∈ W.multNormPosHarmonicClosure G x₀ ↔
      f ∈ W.normPosHarmonicClosure x₀ ∧ ∃ γ : G →* ℝ, IsMultiplicative (G := G) f γ :=
  Iff.rfl

theorem multNormPosHarmonicClosure_subset (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) :
    W.multNormPosHarmonicClosure G x₀ ⊆ W.normPosHarmonicClosure x₀ :=
  fun _ hf ↦ hf.1

/-- On a connected graph, `ℳ` is closed in `X → ℝ` (`main.tex` lines 541–544). -/
theorem isClosed_multNormPosHarmonicClosure (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (x₀ : X) :
    IsClosed (W.multNormPosHarmonicClosure G x₀) := by
  have heq : W.multNormPosHarmonicClosure G x₀ =
      W.normPosHarmonicClosure x₀ ∩
        (⋂ (g : G) (h : G), {f : X → ℝ | f ((g * h) • x₀) = f (g • x₀) * f (h • x₀)}) ∩
        ⋂ (g : G) (x : X), {f : X → ℝ | f (g • x) = f (g • x₀) * f x} := by
    ext f
    simp only [mem_multNormPosHarmonicClosure_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfK, hex⟩
      have hf1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp
        (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hfK)
      have hpos : ∀ x, 0 < f x := W.pos_of_mem_posSuperharmonicSet hconn hf1.1
      have hm := (exists_isMultiplicative_iff_eval (G := G) hf1.2 hpos).mp hex
      exact ⟨⟨hfK, hm.1⟩, hm.2⟩
    · rintro ⟨⟨hfK, hmul⟩, hact⟩
      have hf1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp
        (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hfK)
      have hpos : ∀ x, 0 < f x := W.pos_of_mem_posSuperharmonicSet hconn hf1.1
      exact ⟨hfK, (exists_isMultiplicative_iff_eval (G := G) hf1.2 hpos).mpr ⟨hmul, hact⟩⟩
  rw [heq]
  refine ((W.isClosed_normPosHarmonicClosure x₀).inter ?_).inter ?_
  · exact isClosed_iInter fun g ↦ isClosed_iInter fun h ↦
      isClosed_eq (continuous_apply ((g * h) • x₀))
        ((continuous_apply (g • x₀)).mul (continuous_apply (h • x₀)))
  · exact isClosed_iInter fun g ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_apply (g • x))
        ((continuous_apply (g • x₀)).mul (continuous_apply x))

/-- On a connected graph, `ℳ` is compact in the product topology on `X → ℝ` (`main.tex` line
544). -/
theorem isCompact_multNormPosHarmonicClosure (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (hconn : W.IsConnected) (x₀ : X) :
    IsCompact (W.multNormPosHarmonicClosure G x₀) :=
  (W.isCompact_normPosHarmonicClosure hconn x₀).of_isClosed_subset
    (W.isClosed_multNormPosHarmonicClosure G hconn x₀)
    (W.multNormPosHarmonicClosure_subset G x₀)

end LocallyFiniteClosureAndMultiplicativeSet

section SuperSubHarmonicAndExtremePoints

variable {G X : Type*} [Group G] [MulAction G X]

/-- `Lemma supersubharm` (`main.tex` lines 581–590): on a connected graph `(b, c)` with a cocompact
`G`-action, if `f₁, f₂ ∈ Dom(H_{b, c})` are strictly positive, normalized at `x₀`, and
`G`-multiplicative with the same character `γ`, and `f₁` is superharmonic while `f₂` is
subharmonic, then `f₁ = f₂` and both are harmonic. -/
theorem eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic
    (W : WeightedDigraph X) (hconn : W.IsConnected) (hcocomp : IsCocompactAction G X)
    {x₀ : X} {f₁ f₂ : X → ℝ} {γ : G →* ℝ}
    (hf₁_pos : ∀ x, 0 < f₁ x) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hf₁_norm : f₁ x₀ = 1) (hf₂_norm : f₂ x₀ = 1)
    (hf₁_mult : IsMultiplicative (G := G) f₁ γ) (hf₂_mult : IsMultiplicative (G := G) f₂ γ)
    (hf₁_super : f₁ ∈ W.superharmonicSet) (hf₂_sub : W.IsSubharmonic f₂) :
    f₁ = f₂ ∧ f₁ ∈ W.harmonicSet ∧ f₂ ∈ W.harmonicSet := by
  obtain ⟨V, hV, hx₀V⟩ := exists_isFundamentalDomain_mem hcocomp x₀
  have hV_fin : V.Finite := (isFundamentalDomain_def.mp hV).1
  let Vfin : Finset X := hV_fin.toFinset
  have hV_ne : Vfin.Nonempty := ⟨x₀, hV_fin.mem_toFinset.mpr hx₀V⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Vfin.exists_min_image (fun v ↦ f₁ v / f₂ v) hV_ne
  let C : ℝ := f₁ v₀ / f₂ v₀
  have hC_pos : 0 < C := div_pos (hf₁_pos v₀) (hf₂_pos v₀)
  have hm₁ := (isMultiplicative_iff_eval f₁ γ).mp hf₁_mult
  have hm₂ := (isMultiplicative_iff_eval f₂ γ).mp hf₂_mult
  let h : X → ℝ := f₁ - C • f₂
  have hh_nonneg : ∀ x : X, 0 ≤ h x := by
    intro x
    obtain ⟨g, v, hvV, rfl⟩ := hV.exists_smul_eq x
    have hv_fin : v ∈ Vfin := hV_fin.mem_toFinset.mpr hvV
    have hC_le : C ≤ f₁ v / f₂ v := hv₀_min v hv_fin
    have hv_ineq : 0 ≤ f₁ v - C * f₂ v := by
      have hmul : C * f₂ v ≤ f₁ v := (le_div_iff₀ (hf₂_pos v)).mp hC_le
      linarith
    change 0 ≤ f₁ (g • v) - C * f₂ (g • v)
    rw [hm₁.2 g v, hm₂.2 g v]
    have hγ_pos : 0 < γ g := hm₁.1 g
    have hfactor : γ g * f₁ v - C * (γ g * f₂ v) = γ g * (f₁ v - C * f₂ v) := by ring
    rw [hfactor]
    exact mul_nonneg hγ_pos.le hv_ineq
  have hCf₂_sub : W.IsSubharmonic (C • f₂) := by
    rw [W.isSubharmonic_def] at hf₂_sub ⊢
    have hneg : -(C • f₂) = C • (-f₂) := by ext x; simp
    rw [hneg]
    exact W.smul_mem_superharmonicSet hC_pos.le hf₂_sub
  have hh_super : h ∈ W.superharmonicSet :=
    W.sub_mem_superharmonicSet_of_isSubharmonic hf₁_super hCf₂_sub
  have hh_v₀ : h v₀ = 0 := by
    change f₁ v₀ - (f₁ v₀ / f₂ v₀) * f₂ v₀ = 0
    rw [div_mul_cancel₀ _ (hf₂_pos v₀).ne', sub_self]
  have hh_zero : ∀ x : X, h x = 0 := by
    intro x
    by_contra hx_ne
    have hx_pos : 0 < h x := (hh_nonneg x).lt_of_ne' hx_ne
    have hh_posSuper : h ∈ W.posSuperharmonicSet :=
      (W.mem_posSuperharmonicSet_iff).mpr ⟨hh_super, hh_nonneg, ⟨x, hx_pos⟩⟩
    have hv₀_pos : 0 < h v₀ := W.pos_of_mem_posSuperharmonicSet hconn hh_posSuper v₀
    linarith
  have hC_eq_one : C = 1 := by
    have hx₀_eq : f₁ x₀ - C * f₂ x₀ = 0 := hh_zero x₀
    rw [hf₁_norm, hf₂_norm, mul_one] at hx₀_eq
    linarith
  have hf_eq : f₁ = f₂ := by
    ext x
    have hx_eq : f₁ x - C * f₂ x = 0 := hh_zero x
    rw [hC_eq_one, one_mul] at hx_eq
    linarith
  have hf₁_harm : f₁ ∈ W.harmonicSet := by
    rw [W.mem_harmonicSet_iff_superharmonic_and_subharmonic]
    exact ⟨hf₁_super, hf_eq.symm ▸ hf₂_sub⟩
  exact ⟨hf_eq, hf₁_harm, hf_eq ▸ hf₁_harm⟩

/-- Uniqueness of normalized positive multiplicative harmonic functions with a given character
(`main.tex` line 593). -/
theorem eq_of_mem_multNormPosHarmonicClosure_of_character_eq
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) {x₀ : X} {f₁ f₂ : X → ℝ} {γ : G →* ℝ}
    (hf₁ : f₁ ∈ W.normPosHarmonicClosure x₀) (hf₂ : f₂ ∈ W.normPosHarmonicClosure x₀)
    (hm₁ : IsMultiplicative (G := G) f₁ γ) (hm₂ : IsMultiplicative (G := G) f₂ γ) :
    f₁ = f₂ := by
  have h₁_harm := W.mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite hLF hf₁
  have h₂_harm := W.mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite hLF hf₂
  have h₁_s := (W.mem_posSuperharmonicSetOne_iff x₀).mp
    (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf₁)
  have h₂_s := (W.mem_posSuperharmonicSetOne_iff x₀).mp
    (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf₂)
  exact (W.eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic hconn hcocomp
    (W.pos_of_mem_posSuperharmonicSet hconn h₁_s.1)
    (W.pos_of_mem_posSuperharmonicSet hconn h₂_s.1)
    h₁_s.2 h₂_s.2 hm₁ hm₂
    (W.harmonicSet_subset_superharmonicSet h₁_harm)
    ((W.mem_harmonicSet_iff_superharmonic_and_subharmonic.mp h₂_harm).2)).1

/-- `Lemma MKlem` (`main.tex` lines 595–614): on a countable locally finite connected graph with a
cocompact `G`-action, `ℳ = ex(closure(conv ℳ))`. -/
theorem multNormPosHarmonicClosure_eq_extremePoints_closure_convexHull [Countable X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (x₀ : X) :
    W.multNormPosHarmonicClosure G x₀ =
      (closure (convexHull ℝ (W.multNormPosHarmonicClosure G x₀))).extremePoints ℝ := by
  let M : Set (X → ℝ) := W.multNormPosHarmonicClosure G x₀
  let K : Set (X → ℝ) := W.normPosHarmonicClosure x₀
  let KM : Set (X → ℝ) := closure (convexHull ℝ M)
  have hM_closed : IsClosed M := W.isClosed_multNormPosHarmonicClosure G hconn x₀
  have hM_comp : IsCompact M := W.isCompact_multNormPosHarmonicClosure G hconn x₀
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  have hK_comp : IsCompact K := W.isCompact_normPosHarmonicClosure hconn x₀
  have hK_conv : Convex ℝ K := W.convex_normPosHarmonicClosure x₀
  have hMK : M ⊆ K := W.multNormPosHarmonicClosure_subset G x₀
  have hext_sub_M : KM.extremePoints ℝ ⊆ M :=
    Convex.extremePoints_closure_convexHull_subset_of_subset hM_comp hK_comp hK_conv hMK
  refine Subset.antisymm ?_ hext_sub_M
  intro h hhM
  by_contra hh_not_ext
  have hKM_sub : KM ⊆ K := closure_minimal (convexHull_min hMK hK_conv) hK_comp.isClosed
  have hKM_comp : IsCompact KM := hK_comp.of_isClosed_subset isClosed_closure hKM_sub
  have hKM_conv : Convex ℝ KM := (convex_convexHull ℝ M).closure
  have hhKM : h ∈ KM := subset_closure (subset_convexHull ℝ M hhM)
  obtain ⟨ν, hν_prob, h_ext_meas, hν_ext, -, hν_bary⟩ :=
    hKM_conv.exists_measure_extremePoints_barycenter hKM_comp hhKM
  have h_emb : MeasurableEmbedding (Subtype.val : M → (X → ℝ)) :=
    MeasurableEmbedding.subtype_coe hM_closed.measurableSet
  let μM : Measure M := ν.comap Subtype.val
  have hνM_one : ν M = 1 :=
    le_antisymm prob_le_one (hν_ext ▸ measure_mono hext_sub_M)
  have hμM_univ : μM Set.univ = 1 := by
    rw [h_emb.comap_apply, Set.image_univ, Subtype.range_coe, hνM_one]
  have hμM_prob : IsProbabilityMeasure μM := ⟨hμM_univ⟩
  let h₀ : M := ⟨h, hhM⟩
  have hν_singleton : ν {h} = 0 := by
    have hdisj : {h} ⊆ (KM.extremePoints ℝ)ᶜ := fun z hz hext ↦ by
      rw [Set.mem_singleton_iff.mp hz] at hext
      exact hh_not_ext hext
    have hcompl_zero : ν (KM.extremePoints ℝ)ᶜ = 0 :=
      (prob_compl_eq_zero_iff h_ext_meas).mpr hν_ext
    exact measure_mono_null hdisj hcompl_zero
  have hμM_singleton : μM {h₀} = 0 := by
    rw [h_emb.comap_apply]
    have himg : (Subtype.val : M → (X → ℝ)) '' ({h₀} : Set M) = {h} := Set.image_singleton
    rw [himg]
    exact hν_singleton
  have hmap_eq : μM.map Subtype.val = ν := by
    rw [h_emb.map_comap, Subtype.range_coe]
    have hcompl : ν Mᶜ = 0 :=
      (prob_compl_eq_zero_iff hM_closed.measurableSet).mpr hνM_one
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  let φ : G →* C(M, ℝ) :=
    { toFun := fun g ↦ ⟨fun k : M ↦ k.1 (g • x₀),
        (continuous_apply (g • x₀)).comp continuous_subtype_val⟩
      map_one' := by
        ext k
        have hk1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp
          (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ k.2.1)
        simpa using hk1.2
      map_mul' := fun g₁ g₂ ↦ by
        ext k
        obtain ⟨γ, hγ⟩ := k.2.2
        have hm := (isMultiplicative_iff_eval k.1 γ).mp hγ
        have hk1 := (W.mem_posSuperharmonicSetOne_iff x₀).mp
          (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ k.2.1)
        have hγ_eq : ∀ g : G, γ g = k.1 (g • x₀) := fun g ↦ by
          simpa [hk1.2] using (hm.2 g x₀).symm
        change k.1 ((g₁ * g₂) • x₀) = k.1 (g₁ • x₀) * k.1 (g₂ • x₀)
        rw [← hγ_eq, ← hγ_eq, ← hγ_eq, map_mul] }
  have hφ_int_eq : ∀ g : G, ∫ k : M, φ g k ∂μM = φ g h₀ := by
    intro g
    let l : StrongDual ℝ (X → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) (g • x₀)
    have hl := (hν_bary l).2
    have hmap_int : ∫ f : X → ℝ, l f ∂ν = ∫ k : M, l k.1 ∂μM := by
      rw [← hmap_eq, integral_map h_emb.measurable.aemeasurable l.continuous.aestronglyMeasurable]
    simpa [φ, h₀, l] using (hl.trans hmap_int).symm
  let A : Subalgebra ℝ C(M, ℝ) := Algebra.adjoin ℝ (Set.range φ)
  have hA_eq_span : A.toSubmodule = Submodule.span ℝ (Set.range φ) := by
    rw [Algebra.adjoin_eq_span]
    have hcl : Submonoid.closure (Set.range φ) = MonoidHom.mrange φ :=
      Submonoid.closure_eq (MonoidHom.mrange φ)
    rw [hcl]
    rfl
  have hA_int_eq : ∀ ψ ∈ A, ∫ k : M, ψ k ∂μM = ψ h₀ := by
    intro ψ hψ
    have hψ_span : ψ ∈ Submodule.span ℝ (Set.range φ) := by
      rwa [← hA_eq_span]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ_span
    · rintro _ ⟨g, rfl⟩
      exact hφ_int_eq g
    · simp
    · intro ψ₁ ψ₂ _ _ ih₁ ih₂
      have hi₁ : Integrable (fun k : M ↦ ψ₁ k) μM := ψ₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hi₂ : Integrable (fun k : M ↦ ψ₂ k) μM := ψ₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      change ∫ k : M, (ψ₁ k + ψ₂ k) ∂μM = ψ₁ h₀ + ψ₂ h₀
      rw [integral_add hi₁ hi₂, ih₁, ih₂]
    · intro c ψ₁ _ ih₁
      change ∫ k : M, c * ψ₁ k ∂μM = c * ψ₁ h₀
      rw [integral_const_mul, ih₁]
  have hA_sep : A.SeparatesPoints := by
    intro k₁ k₂ hne
    have hval_ne : k₁.1 ≠ k₂.1 := Subtype.coe_ne_coe.mpr hne
    obtain ⟨γ₁, hγ₁⟩ := k₁.2.2
    obtain ⟨γ₂, hγ₂⟩ := k₂.2.2
    have hγ_ne : γ₁ ≠ γ₂ := fun hγ_eq ↦ hval_ne <|
      W.eq_of_mem_multNormPosHarmonicClosure_of_character_eq hLF hconn hcocomp
        k₁.2.1 k₂.2.1 hγ₁ (hγ_eq ▸ hγ₂)
    have hex_g : ∃ g : G, γ₁ g ≠ γ₂ g := by
      by_contra! hall
      exact hγ_ne (MonoidHom.ext hall)
    obtain ⟨g, hg_ne⟩ := hex_g
    have hk₁_one := ((W.mem_posSuperharmonicSetOne_iff x₀).mp
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ k₁.2.1)).2
    have hk₂_one := ((W.mem_posSuperharmonicSetOne_iff x₀).mp
      (W.normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ k₂.2.1)).2
    have hm₁ := (isMultiplicative_iff_eval k₁.1 γ₁).mp hγ₁
    have hm₂ := (isMultiplicative_iff_eval k₂.1 γ₂).mp hγ₂
    refine ⟨⇑(φ g), ⟨φ g, Algebra.subset_adjoin (Set.mem_range_self g), rfl⟩, ?_⟩
    have he₁ : φ g k₁ = γ₁ g := by simpa [φ, hk₁_one] using hm₁.2 g x₀
    have he₂ : φ g k₂ = γ₂ g := by simpa [φ, hk₂_one] using hm₂.2 g x₀
    rw [he₁, he₂]
    exact hg_ne
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hcont_int : Continuous (fun ψ : C(M, ℝ) ↦ ∫ k : M, ψ k ∂μM) := by
    refine continuous_iff_continuousAt.mpr fun ψ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε, hε, fun {ψ} hdist ↦ ?_⟩
    have hi : Integrable (fun k : M ↦ ψ k) μM :=
      ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi₀ : Integrable (fun k : M ↦ ψ₀ k) μM :=
      ψ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub hi hi₀]
    calc
      |∫ k : M, (ψ k - ψ₀ k) ∂μM|
          ≤ ∫ k : M, |ψ k - ψ₀ k| ∂μM := abs_integral_le_integral_abs
      _ ≤ ∫ _ : M, dist ψ ψ₀ ∂μM := by
          refine integral_mono (hi.sub hi₀).abs (integrable_const _) fun k ↦ ?_
          have hk_le : dist (ψ k) (ψ₀ k) ≤ dist ψ ψ₀ := ContinuousMap.dist_apply_le_dist k
          simpa [Real.dist_eq] using hk_le
      _ = dist ψ ψ₀ := by simp [measureReal_def, hμM_univ]
      _ < ε := hdist
  have hcont_eval : Continuous (fun ψ : C(M, ℝ) ↦ ψ h₀) :=
    (ContinuousMap.evalCLM ℝ h₀).continuous
  have h_all_eq : ∀ ψ : C(M, ℝ), ∫ k : M, ψ k ∂μM = ψ h₀ := by
    have heq_closed : IsClosed {ψ : C(M, ℝ) | ∫ k : M, ψ k ∂μM = ψ h₀} :=
      isClosed_eq hcont_int hcont_eval
    have htop_sub : (A.topologicalClosure : Set C(M, ℝ)) ⊆
        {ψ : C(M, ℝ) | ∫ k : M, ψ k ∂μM = ψ h₀} :=
      closure_minimal hA_int_eq heq_closed
    intro ψ
    have hmem : ψ ∈ A.topologicalClosure := by rw [hA_dense]; trivial
    exact htop_sub hmem
  have h_dirac : μM = Measure.dirac h₀ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    change ∫ k : M, f.toContinuousMap k ∂μM = ∫ k : M, f.toContinuousMap k ∂Measure.dirac h₀
    rw [h_all_eq f.toContinuousMap, integral_dirac]
  have h1 : μM {h₀} = 1 := by
    rw [h_dirac, Measure.dirac_apply' h₀ (measurableSet_singleton h₀)]
    simp
  exact zero_ne_one (hμM_singleton.symm.trans h1)

/-- **`Theorem MKisexK`** (`main.tex` lines 546–549, proof lines 616–621): on a countable locally
finite connected graph `(b, c)` with a nilpotent cocompact group action `G` such that `H_{b, c}` is
`G`-invariant, the extreme points of `𝒦` are precisely its `G`-multiplicative elements:
`ℳ = ex 𝒦`. -/
theorem multNormPosHarmonicClosure_eq_extremePoints [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X) :
    W.multNormPosHarmonicClosure G x₀ = (W.normPosHarmonicClosure x₀).extremePoints ℝ := by
  have hext_sub : (W.normPosHarmonicClosure x₀).extremePoints ℝ ⊆
      W.multNormPosHarmonicClosure G x₀ := by
    intro k hk_ext
    have hkK : k ∈ W.normPosHarmonicClosure x₀ := extremePoints_subset hk_ext
    have hk_harm : k ∈ W.harmonicSet :=
      W.mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite hLF hkK
    exact ⟨hkK,
      W.exists_isMultiplicative_of_mem_extremePoints_normPosHarmonicClosure
        hconn hcocomp hG hk_ext hk_harm⟩
  have hcl_eq : closure (convexHull ℝ (W.multNormPosHarmonicClosure G x₀)) =
      W.normPosHarmonicClosure x₀ :=
    (Convex.closure_convexHull_eq_iff_extremePoints_subset
      (W.isCompact_normPosHarmonicClosure hconn x₀)
      (W.convex_normPosHarmonicClosure x₀)
      (W.isClosed_multNormPosHarmonicClosure G hconn x₀)
      (W.multNormPosHarmonicClosure_subset G x₀)).mpr hext_sub
  rw [← hcl_eq]
  exact W.multNormPosHarmonicClosure_eq_extremePoints_closure_convexHull hLF hconn hcocomp x₀

/-- **Liouville property (`Corollary 3.2`, `main.tex` lines 554–562)**: on a countable locally
finite connected graph `(b, 0)` with vanishing potential and a nilpotent cocompact group action `G`
such that `H_{b, 0}` is `G`-invariant, every bounded harmonic function is constant. -/
theorem liouville_of_potential_zero [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G))
    (hc0 : ∀ x : X, W.c x = 0) {f : X → ℝ} (hf_harm : f ∈ W.harmonicSet)
    (hbdd : ∃ M : ℝ, ∀ x : X, |f x| ≤ M) (x₀ x : X) :
    f x = f x₀ := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let C : ℝ := max M₀ 0 + 1
  have hC_pos : 0 < C := by positivity
  have hf_lt : ∀ z : X, -C < f z ∧ f z < C := by
    intro z
    have habs := abs_le.mp (hM₀ z)
    have hle : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
    exact ⟨by linarith, by linarith⟩
  let oneFun : X → ℝ := fun _ ↦ 1
  have hone_harm : oneFun ∈ W.harmonicSet := by
    rw [W.mem_harmonicSet_iff]
    refine ⟨W.const_mem_schrodingerDom 1, fun z ↦ ?_⟩
    simp [oneFun, hc0 z]
  have hone_K : oneFun ∈ W.normPosHarmonicClosure x₀ := by
    refine W.subset_normPosHarmonicClosure x₀ ?_
    exact (W.mem_posHarmonicSetOne_iff x₀).mpr
      ⟨(W.mem_posHarmonicSet_iff).mpr ⟨hone_harm, fun _ ↦ zero_le_one, ⟨x₀, zero_lt_one⟩⟩, rfl⟩
  have hone_mult : oneFun ∈ W.multNormPosHarmonicClosure G x₀ := by
    refine ⟨hone_K, 1, ?_⟩
    rw [isMultiplicative_iff_eval]
    exact ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp [oneFun]⟩
  have hone_ext : oneFun ∈ (W.normPosHarmonicClosure x₀).extremePoints ℝ := by
    rwa [← W.multNormPosHarmonicClosure_eq_extremePoints hLF hconn hcocomp hG x₀]
  let h : X → ℝ := (2 * C)⁻¹ • (C • oneFun + f)
  have hh_harm : h ∈ W.harmonicSet :=
    W.smul_mem_harmonicSet (2 * C)⁻¹
      (W.add_mem_harmonicSet (W.smul_mem_harmonicSet C hone_harm) hf_harm)
  have hh_bounds : ∀ z : X, 0 < h z ∧ h z < 1 := by
    intro z
    have hz := hf_lt z
    have hval : h z = (C + f z) / (2 * C) := by
      simp only [h, oneFun, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hval]
    exact ⟨div_pos (by linarith) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hhx₀_pos : 0 < h x₀ := (hh_bounds x₀).1
  have h1hx₀_pos : 0 < 1 - h x₀ := sub_pos.mpr (hh_bounds x₀).2
  let u : X → ℝ := (h x₀)⁻¹ • h
  let w : X → ℝ := (1 - h x₀)⁻¹ • (oneFun - h)
  have hu_K : u ∈ W.normPosHarmonicClosure x₀ := by
    refine W.subset_normPosHarmonicClosure x₀ ((W.mem_posHarmonicSetOne_iff x₀).mpr ⟨?_, ?_⟩)
    · exact W.smul_mem_posHarmonicSet (inv_pos.mpr hhx₀_pos)
        ((W.mem_posHarmonicSet_iff).mpr
          ⟨hh_harm, fun z ↦ (hh_bounds z).1.le, ⟨x₀, hhx₀_pos⟩⟩)
    · exact inv_mul_cancel₀ hhx₀_pos.ne'
  have hw_K : w ∈ W.normPosHarmonicClosure x₀ := by
    have hsub_harm : oneFun - h ∈ W.harmonicSet := W.sub_mem_harmonicSet hone_harm hh_harm
    refine W.subset_normPosHarmonicClosure x₀ ((W.mem_posHarmonicSetOne_iff x₀).mpr ⟨?_, ?_⟩)
    · exact W.smul_mem_posHarmonicSet (inv_pos.mpr h1hx₀_pos)
        ((W.mem_posHarmonicSet_iff).mpr
          ⟨hsub_harm, fun z ↦ (sub_pos.mpr (hh_bounds z).2).le, ⟨x₀, h1hx₀_pos⟩⟩)
    · change (1 - h x₀)⁻¹ * (1 - h x₀) = 1
      exact inv_mul_cancel₀ h1hx₀_pos.ne'
  have hseg : oneFun ∈ openSegment ℝ u w := by
    refine ⟨h x₀, 1 - h x₀, hhx₀_pos, h1hx₀_pos, by ring, ?_⟩
    ext z
    simp only [u, w, oneFun, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      h x₀ * ((h x₀)⁻¹ * h z) + (1 - h x₀) * ((1 - h x₀)⁻¹ * (1 - h z))
          = (h x₀ * (h x₀)⁻¹) * h z + ((1 - h x₀) * (1 - h x₀)⁻¹) * (1 - h z) := by ring
      _ = 1 := by
          rw [mul_inv_cancel₀ hhx₀_pos.ne', mul_inv_cancel₀ h1hx₀_pos.ne']
          ring
  have hu_eq : u = oneFun := ((mem_extremePoints.mp hone_ext).2 u hu_K w hw_K hseg).1
  have hh_eq : h x = h x₀ := by
    have hux := congrFun hu_eq x
    change (h x₀)⁻¹ * h x = 1 at hux
    calc
      h x = h x₀ * ((h x₀)⁻¹ * h x) := by rw [← mul_assoc, mul_inv_cancel₀ hhx₀_pos.ne', one_mul]
      _ = h x₀ * 1 := by rw [hux]
      _ = h x₀ := mul_one _
  have hdef_x : (2 * C)⁻¹ * (C + f x) = (2 * C)⁻¹ * (C + f x₀) := by
    simpa [h, oneFun] using hh_eq
  have h2C_ne : (2 * C)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  linarith [mul_left_cancel₀ h2C_ne hdef_x]

end SuperSubHarmonicAndExtremePoints

/-! ### Section 3.2: Parameterized `λ`-Harmonic Cones and Unions -/

section ParameterizedEigenfunctionSets

variable {X : Type*}

/-- Convex cone `ℋ⁺_λ` of positive `λ`-harmonic functions, i.e., `ℋ⁺` for `(b, c - λ)`
(`main.tex` line 627). -/
def posHarmonicSetLambda (W : WeightedDigraph X) (l : ℝ) : Set (X → ℝ) :=
  (W.subPotential l).posHarmonicSet

/-- Normalized `λ`-superharmonic conic section `𝒮⁺_{1, λ}` (`main.tex` line 627). -/
def posSuperharmonicSetOneLambda (W : WeightedDigraph X) (x₀ : X) (l : ℝ) : Set (X → ℝ) :=
  (W.subPotential l).posSuperharmonicSetOne x₀

/-- Closure `𝒦_λ` of normalized positive `λ`-harmonic functions (`main.tex` line 627). -/
def normPosHarmonicClosureLambda (W : WeightedDigraph X) (x₀ : X) (l : ℝ) : Set (X → ℝ) :=
  (W.subPotential l).normPosHarmonicClosure x₀

/-- Set `ℳ_λ` of normalized `G`-multiplicative elements in `𝒦_λ` (`main.tex` line 627). -/
def multNormPosHarmonicClosureLambda (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (l : ℝ) : Set (X → ℝ) :=
  (W.subPotential l).multNormPosHarmonicClosure G x₀

/-- Parameter union `ℋ⁺_I = ⋃_{λ ∈ I} ℋ⁺_λ` (`main.tex` line 627). -/
def posHarmonicSetUnion (W : WeightedDigraph X) (I : Set ℝ) : Set (X → ℝ) :=
  ⋃ l ∈ I, W.posHarmonicSetLambda l

/-- Parameter union `𝒦_I = ⋃_{λ ∈ I} 𝒦_λ` (`main.tex` line 627). -/
def normPosHarmonicClosureUnion (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) : Set (X → ℝ) :=
  ⋃ l ∈ I, W.normPosHarmonicClosureLambda x₀ l

/-- Parameter union `ℳ_I = ⋃_{λ ∈ I} ℳ_λ` (`main.tex` line 627). -/
def multNormPosHarmonicClosureUnion (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) : Set (X → ℝ) :=
  ⋃ l ∈ I, W.multNormPosHarmonicClosureLambda G x₀ l

theorem posHarmonicSetLambda_def (W : WeightedDigraph X) (l : ℝ) :
    W.posHarmonicSetLambda l = (W.subPotential l).posHarmonicSet := by rfl

theorem posSuperharmonicSetOneLambda_def (W : WeightedDigraph X) (x₀ : X) (l : ℝ) :
    W.posSuperharmonicSetOneLambda x₀ l = (W.subPotential l).posSuperharmonicSetOne x₀ := by rfl

theorem normPosHarmonicClosureLambda_def (W : WeightedDigraph X) (x₀ : X) (l : ℝ) :
    W.normPosHarmonicClosureLambda x₀ l = (W.subPotential l).normPosHarmonicClosure x₀ := by rfl

theorem multNormPosHarmonicClosureLambda_def (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (l : ℝ) :
    W.multNormPosHarmonicClosureLambda G x₀ l =
      (W.subPotential l).multNormPosHarmonicClosure G x₀ := by rfl

@[simp]
theorem mem_posHarmonicSetUnion_iff (W : WeightedDigraph X) (I : Set ℝ) {f : X → ℝ} :
    f ∈ W.posHarmonicSetUnion I ↔ ∃ l ∈ I, f ∈ W.posHarmonicSetLambda l := by
  simp only [posHarmonicSetUnion, Set.mem_iUnion, exists_prop]

@[simp]
theorem mem_normPosHarmonicClosureUnion_iff (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ)
    {f : X → ℝ} :
    f ∈ W.normPosHarmonicClosureUnion x₀ I ↔
      ∃ l ∈ I, f ∈ W.normPosHarmonicClosureLambda x₀ l := by
  simp only [normPosHarmonicClosureUnion, Set.mem_iUnion, exists_prop]

@[simp]
theorem mem_multNormPosHarmonicClosureUnion_iff (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) {f : X → ℝ} :
    f ∈ W.multNormPosHarmonicClosureUnion G x₀ I ↔
      ∃ l ∈ I, f ∈ W.multNormPosHarmonicClosureLambda G x₀ l := by
  simp only [multNormPosHarmonicClosureUnion, Set.mem_iUnion, exists_prop]

/-- Disjointness of `ℋ⁺_λ` across distinct parameters `λ` (`main.tex` line 628): if `f ∈ ℋ⁺_{l₁}`
and `f ∈ ℋ⁺_{l₂}`, then `l₁ = l₂`. -/
theorem eq_of_mem_posHarmonicSetLambda (W : WeightedDigraph X) {l₁ l₂ : ℝ} {f : X → ℝ}
    (h₁ : f ∈ W.posHarmonicSetLambda l₁) (h₂ : f ∈ W.posHarmonicSetLambda l₂) :
    l₁ = l₂ := by
  rw [posHarmonicSetLambda_def, mem_posHarmonicSet_iff, mem_harmonicSet_iff] at h₁ h₂
  obtain ⟨x, hx⟩ := h₁.2.2
  have he₁ := h₁.1.2 x
  have he₂ := h₂.1.2 x
  rw [W.schrodingerOp_subPotential l₁ f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_eq_zero] at he₁
  rw [W.schrodingerOp_subPotential l₂ f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_eq_zero] at he₂
  exact mul_right_cancel₀ hx.ne' (he₁.symm.trans he₂)

/-- On a locally finite graph, the sets `ℳ_λ` for distinct parameters `λ` are pairwise disjoint
(`main.tex` line 628). -/
theorem eq_of_mem_multNormPosHarmonicClosureLambda_of_isLocallyFinite
    {G : Type*} [Group G] [MulAction G X] (W : WeightedDigraph X) (hLF : W.IsLocallyFinite)
    {x₀ : X} {l₁ l₂ : ℝ} {f : X → ℝ}
    (h₁ : f ∈ W.multNormPosHarmonicClosureLambda G x₀ l₁)
    (h₂ : f ∈ W.multNormPosHarmonicClosureLambda G x₀ l₂) :
    l₁ = l₂ := by
  have hLF₁ : (W.subPotential l₁).IsLocallyFinite := (W.isLocallyFinite_subPotential l₁).mpr hLF
  have hLF₂ : (W.subPotential l₂).IsLocallyFinite := (W.isLocallyFinite_subPotential l₂).mpr hLF
  rw [multNormPosHarmonicClosureLambda_def, mem_multNormPosHarmonicClosure_iff] at h₁ h₂
  have hp₁ : f ∈ W.posHarmonicSetLambda l₁ := by
    have hk := h₁.1
    rw [(W.subPotential l₁).normPosHarmonicClosure_eq_posHarmonicSetOne hLF₁ x₀,
      mem_posHarmonicSetOne_iff] at hk
    rw [posHarmonicSetLambda_def]
    exact hk.1
  have hp₂ : f ∈ W.posHarmonicSetLambda l₂ := by
    have hk := h₂.1
    rw [(W.subPotential l₂).normPosHarmonicClosure_eq_posHarmonicSetOne hLF₂ x₀,
      mem_posHarmonicSetOne_iff] at hk
    rw [posHarmonicSetLambda_def]
    exact hk.1
  exact W.eq_of_mem_posHarmonicSetLambda hp₁ hp₂

end ParameterizedEigenfunctionSets

end WeightedDigraph

end Papers.arxiv_2305_01354

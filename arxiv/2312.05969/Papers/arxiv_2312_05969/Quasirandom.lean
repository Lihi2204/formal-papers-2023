module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Pullback
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.CutDistance

/-!
# Quasirandom Graph Sequences, Spectral Moments, and Forcing Sets

This module formalizes the quasirandomness equivalences, homomorphism-count asymptotics, spectral
even-cycle lower bounds, and forcing-set characterizations from Nikola Spasić, "A note on forcing
triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Graph sequences, skeletal representatives, and homomorphism asymptotics**:
  `GraphSeq`, `SkeletalGraph`, `toSkeletalGraph`, `toSkeletalGraphIso`, `card_toSkeletalGraph`,
  `ncard_edgeSet_toSkeletalGraph`, `mk_toSkeletalGraph_eq_toFinGraphIso`, `Iso.card_hom_left_eq`,
  `Iso.homDensityFin_left_eq`, `homCount_isLittleO_pow_iff_tendsto_homDensityFin_const`,
  `homCount_isLittleO_pow_iff_tendsto_homDensityFin`.
- **Quasirandomness and forcing sets**:
  `IsQuasirandomWith`, `IsQuasirandom`, `IsForcingSet`, `IsForcingIsoSet`,
  `isForcingIsoSet_image_mk_iff`, `isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith`,
  `isForcingSet_iff_forall_tendsto_imp_isQuasirandom`, `IsForcingSet.mono`,
  `not_isForcingSet_empty`.
- **Cycle traces, spectral bounds, Chung–Graham–Wilson equivalences, and even-cycle forcing**:
  `card_cycleGraph_hom_eq_trace_adjMatrix_pow`, `card_cycleGraph_hom_eq_sum_adjEigenvalues_pow`,
  `rayleigh_two_mul_card_edgeFinset_le_mul_adjEigenvalues_zero`,
  `homDensityFin_top_two_pow_le_cycleGraph_two_mul`, `QuasirandomP1`, `QuasirandomP2`,
  `QuasirandomP2Literal`, `QuasirandomP3`, `QuasirandomP4`, `quasirandom_seq_tfae`,
  `not_quasirandomP2Literal_of_pos`, `exists_isQuasirandomWith_and_not_quasirandomP2Literal`,
  `isForcingSet_edge_evenCycle`, `isForcingSet_edge_cycleFour`,
  `eventually_homDensityFin_top_two_le_of_tendsto_cycleGraph_two_mul`,
  `tendsto_homDensityFin_top_two_of_le_and_cycleGraph_two_mul`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 1 (Introduction, quasirandomness equivalences, forcing sets, `{e, C_4}` and `{e, C_{2a}}`
  forcing): `QuasirandomP1`, `QuasirandomP2`, `QuasirandomP2Literal`, `QuasirandomP3`,
  `QuasirandomP4`, `quasirandom_seq_tfae`, `IsForcingSet`, `IsForcingIsoSet`,
  `isForcingSet_edge_evenCycle`, `isForcingSet_edge_cycleFour`.
- Section 2 (Notation and density reformulation of forcing):
  `GraphSeq`, `SkeletalGraph`, `toSkeletalGraph`,
  `homCount_isLittleO_pow_iff_tendsto_homDensityFin`,
  `isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith`,
  `isForcingSet_iff_forall_tendsto_imp_isQuasirandom`.
- Section 4 (Even-cycle homomorphism density bounds and squeezing lemma):
  `homDensityFin_top_two_pow_le_cycleGraph_two_mul`,
  `eventually_homDensityFin_top_two_le_of_tendsto_cycleGraph_two_mul`,
  `tendsto_homDensityFin_top_two_of_le_and_cycleGraph_two_mul`.

## Formalization Notes

In Section 1 of `arXiv:2312.05969v1` (line 106), condition `(P2)` writes
`$|E(G_n)| = (p + o(1)) n^2$` alongside `$\lambda_1 = (p + o(1)) n$` and
`$hom(e, G_n) = (p + o(1)) n^2$`. Because `$hom(e, G_n) = 2 |E(G_n)|$`, edge density `$p$`
corresponds to `$|E(G_n)| = (p / 2 + o(1)) n^2$`; the literal coefficient `$p$` contradicts the
Rayleigh bound `$2 |E(G_n)| \le n \lambda_1$` for every `$p > 0$`. Accordingly, `QuasirandomP2`
uses `p / 2` in `quasirandom_seq_tfae`, while `QuasirandomP2Literal`,
`not_quasirandomP2Literal_of_pos`, and `exists_isQuasirandomWith_and_not_quasirandomP2Literal`
document the literal statement and its counterexample.
-/

public section
noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval Matrix

namespace Papers.arxiv_2312_05969

/-! ### 1. Graph Sequences, Skeletal Representatives, and Homomorphism Asymptotics -/

/-- A sequence of finite simple graphs `{G_n}_{n ≥ 0}` with `G_n` on `Fin n`. -/
abbrev GraphSeq : Type := ∀ n : ℕ, SimpleGraph (Fin n)

/-- A finite simple graph packaged with its vertex count `n` on the canonical vertex set `Fin n`. -/
abbrev SkeletalGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Associates to any finite simple graph `G` on a `Fintype` vertex set `V` a skeletal
representative on `Fin (Fintype.card V)` via `Fintype.equivFin V`. -/
noncomputable def toSkeletalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : SkeletalGraph :=
  ⟨Fintype.card V, G.comap (Fintype.equivFin V).symm⟩

/-- Definitional expansion of `toSkeletalGraph`. -/
theorem toSkeletalGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    toSkeletalGraph G = ⟨Fintype.card V, G.comap (Fintype.equivFin V).symm⟩ := by rfl
/-- Canonical graph isomorphism between `(toSkeletalGraph G).2` and `G`. -/
noncomputable def toSkeletalGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toSkeletalGraph G).2 ≃g G :=
  SimpleGraph.Iso.comap (Fintype.equivFin V).symm G
/-- The vertex count of `toSkeletalGraph G` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_toSkeletalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toSkeletalGraph G).1 = Fintype.card V := by rfl
/-- `toSkeletalGraph` preserves the edge count `edgeSet.ncard`. -/
@[simp, grind =]
theorem ncard_edgeSet_toSkeletalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toSkeletalGraph G).2.edgeSet.ncard = G.edgeSet.ncard :=
  (toSkeletalGraphIso G).ncard_edgeSet_eq
/-- Projecting `toSkeletalGraph G` to `SimpleGraph.FinGraphIso` agrees with
`SimpleGraph.toFinGraphIso G`. -/
@[simp, grind =]
theorem mk_toSkeletalGraph_eq_toFinGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph.FinGraphIso.mk (toSkeletalGraph G) = SimpleGraph.toFinGraphIso G := by
  rw [SimpleGraph.toFinGraphIso_def, SimpleGraph.mk_eq_mk_finGraphIso_iff]
  exact ⟨(toSkeletalGraphIso G).trans (SimpleGraph.Iso.comap (Finite.equivFin V).symm G).symm⟩
/-- Graph isomorphism in the left argument preserves homomorphism counts `Nat.card (H →g G)`. -/
theorem Iso.card_hom_left_eq {V₁ V₂ W : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (G : SimpleGraph W) : Nat.card (H₁ →g G) = Nat.card (H₂ →g G) :=
  Nat.card_congr
    { toFun := fun φ ↦ φ.comp e.symm.toHom
      invFun := fun ψ ↦ ψ.comp e.toHom
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
/-- Graph isomorphism in the left argument preserves `homDensityFin`. -/
theorem Iso.homDensityFin_left_eq {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin H₁ G = TauCeti.DenseGraphLimits.homDensityFin H₂ G := by
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, TauCeti.DenseGraphLimits.homDensityFin_def,
    Iso.card_hom_left_eq e G, Fintype.card_congr e.toEquiv]
private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
private lemma isLittleO_pow_iff_tendsto_div {f : ℕ → ℝ} {k : ℕ} :
    f =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) ↔
      Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ k) atTop (𝓝 0) := by
  refine ⟨fun h ↦ h.tendsto_div_nhds_zero, fun h ↦ (isLittleO_iff_tendsto' ?_).mpr h⟩
  filter_upwards [eventually_gt_atTop 0] with n hn hpow
  exact absurd hpow (pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne'))
private lemma sub_mul_pow_isLittleO_iff_tendsto_div {f : ℕ → ℝ} {c : ℝ} {k : ℕ} :
    (fun n : ℕ ↦ f n - c * (n : ℝ) ^ k) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) ↔
      Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ k) atTop (𝓝 c) := by
  rw [isLittleO_pow_iff_tendsto_div]
  have heq : (fun n : ℕ ↦ (f n - c * (n : ℝ) ^ k) / (n : ℝ) ^ k) =ᶠ[atTop]
      fun n : ℕ ↦ f n / (n : ℝ) ^ k - c := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne')
    rw [sub_div, mul_div_cancel_right₀ c hne]
  rw [tendsto_congr' heq, tendsto_sub_nhds_zero_iff]
/-- For every finite pattern graph `H` and constant `c : ℝ`,
`(hom(H, G_n) - c * n ^ |V(H)|) = o(n ^ |V(H)|)` holds if and only if
`homDensityFin H (G n)` tends to `c`. -/
theorem homCount_isLittleO_pow_iff_tendsto_homDensityFin_const {V : Type*} [Fintype V]
    (H : SimpleGraph V) (G : GraphSeq) (c : ℝ) :
    (fun n : ℕ ↦ (Nat.card (H →g G n) : ℝ) - c * (n : ℝ) ^ Fintype.card V) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card V) ↔
      Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin H (G n)) atTop (𝓝 c) := by
  rw [sub_mul_pow_isLittleO_iff_tendsto_div]
  exact tendsto_congr fun n ↦ by rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin]
/-- For every finite pattern graph `H` and any `p : ℝ`,
`(hom(H, G_n) - p ^ |E(H)| * n ^ |V(H)|) = o(n ^ |V(H)|)` holds if and only if
`homDensityFin H (G n)` tends to `p ^ |E(H)|`. -/
theorem homCount_isLittleO_pow_iff_tendsto_homDensityFin {V : Type*} [Fintype V]
    (H : SimpleGraph V) (G : GraphSeq) (p : ℝ) :
    (fun n : ℕ ↦ (Nat.card (H →g G n) : ℝ) -
        p ^ H.edgeSet.ncard * (n : ℝ) ^ Fintype.card V) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card V) ↔
      Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin H (G n)) atTop
        (𝓝 (p ^ H.edgeSet.ncard)) :=
  homCount_isLittleO_pow_iff_tendsto_homDensityFin_const H G (p ^ H.edgeSet.ncard)
/-! ### 2. Quasirandomness and Forcing Sets -/
/-- A graph sequence `G` is quasirandom with edge density `p` if `p ∈ (0, 1)` and the step
graphons `finiteGraphGraphon (G n)` converge in cut distance to the constant graphon `p` on the
unit interval. -/
def IsQuasirandomWith (G : GraphSeq) (p : ℝ) : Prop :=
  ∃ hp : p ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun n : ℕ ↦
    TauCeti.DenseGraphLimits.cutDist (TauCeti.DenseGraphLimits.finiteGraphGraphon (G n))
      (TauCeti.DenseGraphLimits.Graphon.const
        (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
        ⟨p, Set.Ioo_subset_Icc_self hp⟩)) Filter.atTop (nhds 0)
/-- Definitional expansion of `IsQuasirandomWith`. -/
theorem isQuasirandomWith_def (G : GraphSeq) (p : ℝ) :
    IsQuasirandomWith G p = ∃ hp : p ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun n : ℕ ↦
      TauCeti.DenseGraphLimits.cutDist (TauCeti.DenseGraphLimits.finiteGraphGraphon (G n))
        (TauCeti.DenseGraphLimits.Graphon.const
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
          ⟨p, Set.Ioo_subset_Icc_self hp⟩))
      Filter.atTop (nhds 0) := by rfl
/-- Unfolding characterization of `IsQuasirandomWith`. -/
@[simp, grind =]
theorem isQuasirandomWith_iff (G : GraphSeq) (p : ℝ) :
    IsQuasirandomWith G p ↔ ∃ hp : p ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun n : ℕ ↦
      TauCeti.DenseGraphLimits.cutDist (TauCeti.DenseGraphLimits.finiteGraphGraphon (G n))
        (TauCeti.DenseGraphLimits.Graphon.const
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
          ⟨p, Set.Ioo_subset_Icc_self hp⟩))
      Filter.atTop (nhds 0) := by rfl
/-- Every quasirandom sequence with parameter `p` satisfies `p ∈ (0, 1)`. -/
theorem IsQuasirandomWith.mem_Ioo {G : GraphSeq} {p : ℝ} (h : IsQuasirandomWith G p) :
    p ∈ Set.Ioo (0 : ℝ) 1 := h.1
/-- Sequential Chung–Graham–Wilson characterization of `IsQuasirandomWith G p` for `p ∈ (0, 1)` in
terms of homomorphism densities on `Fin k`. -/
theorem isQuasirandomWith_iff_forall_tendsto_homDensityFin {G : GraphSeq} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsQuasirandomWith G p ↔
      ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
        Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin F (G n))
          atTop (𝓝 (p ^ F.edgeSet.ncard)) := by
  classical
  let pI : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  have htfae :=
    TauCeti.DenseGraphLimits.tendsto_cutDist_finiteGraphGraphon_const_tfae
      (fun k : ℕ ↦ Nat.succ_pos k) (fun k : ℕ ↦ G (k + 1))
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI
  have h12 :
      Tendsto (fun k ↦ TauCeti.DenseGraphLimits.cutDist
        (TauCeti.DenseGraphLimits.finiteGraphGraphon (G (k + 1)))
        (TauCeti.DenseGraphLimits.Graphon.const
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI)) atTop (𝓝 0) ↔
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F (G (k + 1)))
          atTop (𝓝 ((pI : ℝ) ^ F.edgeFinset.card)) := htfae.out 1 2
  rw [isQuasirandomWith_iff]
  refine ⟨fun ⟨_, hcut⟩ k F ↦ ?_, fun hall ↦ ⟨hp, ?_⟩⟩
  · have hF := h12.mp ((tendsto_add_atTop_iff_nat 1).mpr hcut) k F
    rw [← ncard_edgeSet_eq_card_edgeFinset F] at hF
    exact (tendsto_add_atTop_iff_nat 1).mp hF
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine h12.mpr fun k F _ ↦ ?_
    have hF := (tendsto_add_atTop_iff_nat 1).mpr (hall k F)
    have hcard : F.edgeSet.ncard = F.edgeFinset.card := ncard_edgeSet_eq_card_edgeFinset F
    change Tendsto (fun k_1 ↦ TauCeti.DenseGraphLimits.homDensityFin F (G (k_1 + 1)))
      atTop (𝓝 (p ^ F.edgeFinset.card))
    rwa [hcard] at hF
/-- If `IsQuasirandomWith G p`, then for every finite simple graph `F`, `homDensityFin F (G n)`
tends to `p ^ F.edgeSet.ncard`. -/
theorem IsQuasirandomWith.tendsto_homDensityFin {G : GraphSeq} {p : ℝ}
    (h : IsQuasirandomWith G p) {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin F (G n))
      atTop (𝓝 (p ^ F.edgeSet.ncard)) := by
  have hskel :=
    (isQuasirandomWith_iff_forall_tendsto_homDensityFin h.mem_Ioo).mp h
      (toSkeletalGraph F).1 (toSkeletalGraph F).2
  rw [ncard_edgeSet_toSkeletalGraph] at hskel
  exact hskel.congr fun n ↦ Iso.homDensityFin_left_eq (toSkeletalGraphIso F) (G n)
private lemma ncard_edgeSet_top_fin_two : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  rw [ncard_edgeSet_eq_card_edgeFinset]; decide
/-- Uniqueness of the edge density parameter `p` for a quasirandom graph sequence. -/
theorem IsQuasirandomWith.eq_of_isQuasirandomWith {G : GraphSeq} {p q : ℝ}
    (hp : IsQuasirandomWith G p) (hq : IsQuasirandomWith G q) : p = q := by
  have h1 := hp.tendsto_homDensityFin (⊤ : SimpleGraph (Fin 2))
  have h2 := hq.tendsto_homDensityFin (⊤ : SimpleGraph (Fin 2))
  rw [ncard_edgeSet_top_fin_two, pow_one] at h1 h2
  exact tendsto_nhds_unique h1 h2
/-- A graph sequence `G` is quasirandom if it is quasirandom with density `p` for some
`p ∈ (0, 1)`. -/
def IsQuasirandom (G : GraphSeq) : Prop := ∃ p ∈ Set.Ioo (0 : ℝ) 1, IsQuasirandomWith G p
/-- Definitional expansion of `IsQuasirandom`. -/
theorem isQuasirandom_def (G : GraphSeq) :
    IsQuasirandom G = (∃ p ∈ Set.Ioo (0 : ℝ) 1, IsQuasirandomWith G p) := by rfl
/-- Unfolding characterization of `IsQuasirandom`. -/
@[simp, grind =]
theorem isQuasirandom_iff (G : GraphSeq) :
    IsQuasirandom G ↔ ∃ p ∈ Set.Ioo (0 : ℝ) 1, IsQuasirandomWith G p := by rfl
/-- Existence of a quasirandom graph sequence for every density `p ∈ (0, 1)`, obtained by
almost-sure sampling from the constant graphon `W_p`. -/
theorem exists_isQuasirandomWith {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ G : GraphSeq, IsQuasirandomWith G p := by
  let W := TauCeti.DenseGraphLimits.Graphon.const
    (MeasureTheory.volume : MeasureTheory.Measure unitInterval) ⟨p, Set.Ioo_subset_Icc_self hp⟩
  obtain ⟨G₀, hG₀⟩ := (TauCeti.DenseGraphLimits.infiniteSampleLaw_ae_tendsto_cutDist W).exists
  exact ⟨fun n ↦ G₀.restrictFin n, hp, hG₀⟩
/-- A set `ℋ` of finite graphs is **forcing** if for every graph sequence `G` and every
`p ∈ (0, 1)`, matching the random homomorphism counts `(p ^ |E(H)| + o(1)) n ^ |V(H)|` for all
`H ∈ ℋ` is equivalent to `IsQuasirandomWith G p`. -/
def IsForcingSet (ℋ : Set SkeletalGraph) : Prop :=
  ∀ (G : GraphSeq), ∀ p ∈ Set.Ioo (0 : ℝ) 1,
    (∀ H ∈ ℋ,
      (fun n : ℕ ↦ (Nat.card (H.2 →g G n) : ℝ) -
        p ^ H.2.edgeSet.ncard * (n : ℝ) ^ H.1) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ H.1)) ↔
      IsQuasirandomWith G p
/-- Definitional expansion of `IsForcingSet`. -/
theorem isForcingSet_def (ℋ : Set SkeletalGraph) :
    IsForcingSet ℋ =
      ∀ (G : GraphSeq), ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        (∀ H ∈ ℋ,
          (fun n : ℕ ↦ (Nat.card (H.2 →g G n) : ℝ) -
            p ^ H.2.edgeSet.ncard * (n : ℝ) ^ H.1) =o[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ H.1)) ↔
          IsQuasirandomWith G p := by rfl
/-- Isomorphism-quotient version of `IsForcingSet` on sets of `SimpleGraph.FinGraphIso` classes. -/
def IsForcingIsoSet (ℋ : Set SimpleGraph.FinGraphIso) : Prop :=
  IsForcingSet (SimpleGraph.FinGraphIso.mk ⁻¹' ℋ)
/-- Definitional expansion of `IsForcingIsoSet`. -/
theorem isForcingIsoSet_def (ℋ : Set SimpleGraph.FinGraphIso) :
    IsForcingIsoSet ℋ = IsForcingSet (SimpleGraph.FinGraphIso.mk ⁻¹' ℋ) := by rfl
/-- Projection to `SimpleGraph.FinGraphIso` preserves and reflects forcing sets. -/
@[simp]
theorem isForcingIsoSet_image_mk_iff (ℋ : Set SkeletalGraph) :
    IsForcingIsoSet (SimpleGraph.FinGraphIso.mk '' ℋ) ↔ IsForcingSet ℋ := by
  rw [isForcingIsoSet_def, isForcingSet_def, isForcingSet_def]
  refine forall_congr' fun G ↦ forall₂_congr fun p _ ↦ iff_congr ?_ Iff.rfl
  refine ⟨fun h H hH ↦ h H ⟨H, hH, rfl⟩, fun h H ⟨K, hK, hKH⟩ ↦ ?_⟩
  obtain ⟨e⟩ := SimpleGraph.mk_eq_mk_finGraphIso_iff.mp hKH
  have h1 : K.1 = H.1 := by simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  have he : K.2.edgeSet.ncard = H.2.edgeSet.ncard := e.ncard_edgeSet_eq
  have hhom : ∀ n : ℕ, Nat.card (K.2 →g G n) = Nat.card (H.2 →g G n) :=
    fun n ↦ Iso.card_hom_left_eq e (G n)
  simpa only [h1, he, hhom] using h K hK
/-- Reformulation of `IsForcingSet` via convergence of homomorphism densities `homDensityFin` to
`p ^ |E(H)|` implying `IsQuasirandomWith G p`. -/
theorem isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith (ℋ : Set SkeletalGraph) :
    IsForcingSet ℋ ↔
      ∀ (G : GraphSeq), ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        (∀ H ∈ ℋ,
          Filter.Tendsto (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin H.2 (G n))
            Filter.atTop (nhds (p ^ H.2.edgeSet.ncard))) →
          IsQuasirandomWith G p := by
  rw [isForcingSet_def]
  refine forall_congr' fun G ↦ forall₂_congr fun p _ ↦ ?_
  have hconv :
      (∀ H ∈ ℋ, (fun n : ℕ ↦ (Nat.card (H.2 →g G n) : ℝ) -
        p ^ H.2.edgeSet.ncard * (n : ℝ) ^ H.1) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ H.1)) ↔
      ∀ H ∈ ℋ, Filter.Tendsto (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin H.2 (G n))
        Filter.atTop (nhds (p ^ H.2.edgeSet.ncard)) :=
    forall₂_congr fun H _ ↦ by
      simpa only [Fintype.card_fin] using homCount_isLittleO_pow_iff_tendsto_homDensityFin H.2 G p
  rw [hconv]
  exact ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun hq H _ ↦ hq.tendsto_homDensityFin H.2⟩⟩
private lemma not_isQuasirandom_bot : ¬ IsQuasirandom (fun n : ℕ ↦ (⊥ : SimpleGraph (Fin n))) := by
  rintro ⟨q, hq, hqr⟩
  have hlim := hqr.tendsto_homDensityFin (⊤ : SimpleGraph (Fin 2))
  rw [ncard_edgeSet_top_fin_two, pow_one] at hlim
  have hzero : Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin
      (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin n))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      have : IsEmpty ((⊤ : SimpleGraph (Fin 2)) →g (⊥ : SimpleGraph (Fin n))) :=
        ⟨fun φ ↦ φ.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)⟩
      simp [TauCeti.DenseGraphLimits.homDensityFin_def]
  exact hq.1.ne' (tendsto_nhds_unique hlim hzero)
/-- Density-forcing characterization: `ℋ` is a forcing set if and only if for every graph sequence
`G` and every `p ∈ (0, 1)`, having `t(H, G_n) → p ^ |E(H)|` for all `H ∈ ℋ` implies that `G` is
quasirandom (with some density in `(0, 1)`, which is then necessarily `p`). -/
theorem isForcingSet_iff_forall_tendsto_imp_isQuasirandom (ℋ : Set SkeletalGraph) :
    IsForcingSet ℋ ↔
      ∀ (G : GraphSeq), ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        (∀ H ∈ ℋ,
          Filter.Tendsto (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin H.2 (G n))
            Filter.atTop (nhds (p ^ H.2.edgeSet.ncard))) →
          IsQuasirandom G := by
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith]
  refine ⟨fun h G p hp ht ↦ ⟨p, hp, h G p hp ht⟩, fun h G p hp ht ↦ ?_⟩
  have hex_edge : ∃ H₀ ∈ ℋ, 0 < H₀.2.edgeSet.ncard := by
    by_contra! hall0
    refine not_isQuasirandom_bot (h _ p hp fun H hH ↦ ?_)
    have hm0 : H.2.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero (hall0 H hH)
    have hHbot : H.2 = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
      have hpos : 0 < H.2.edgeSet.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), H.2.mem_edgeSet.mpr hadj⟩
      omega
    rw [hm0, pow_zero, hHbot]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (TauCeti.DenseGraphLimits.homDensityFin_bot_left (V := Fin H.1)
      (⊥ : SimpleGraph (Fin n))).symm
  obtain ⟨H₀, hH₀, hm₀⟩ := hex_edge
  obtain ⟨q, hq, hG⟩ := h G p hp ht
  have hpq_pow : q ^ H₀.2.edgeSet.ncard = p ^ H₀.2.edgeSet.ncard :=
    tendsto_nhds_unique (hG.tendsto_homDensityFin H₀.2) (ht H₀ hH₀)
  exact ((pow_left_inj₀ hq.1.le hp.1.le (Nat.pos_iff_ne_zero.mp hm₀)).mp hpq_pow) ▸ hG
/-- Existential-density characterization of forcing sets in terms of `IsQuasirandom`. -/
theorem isForcingSet_iff_exists_tendsto_iff_isQuasirandom (ℋ : Set SkeletalGraph) :
    IsForcingSet ℋ ↔
      ∀ (G : GraphSeq),
        (∃ p ∈ Set.Ioo (0 : ℝ) 1, ∀ H ∈ ℋ,
          (fun n : ℕ ↦ (Nat.card (H.2 →g G n) : ℝ) -
            p ^ H.2.edgeSet.ncard * (n : ℝ) ^ H.1) =o[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ H.1)) ↔
          IsQuasirandom G := by
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandom]
  refine forall_congr' fun G ↦ ⟨fun h ↦ ⟨?_, fun ⟨p, hp, hq⟩ ↦ ⟨p, hp, fun H _ ↦ ?_⟩⟩,
    fun h p hp ht ↦ h.mp ⟨p, hp, fun H hH ↦ ?_⟩⟩
  · rintro ⟨p, hp, ht⟩
    exact h p hp fun H hH ↦
      (homCount_isLittleO_pow_iff_tendsto_homDensityFin H.2 G p).mp
        (by simpa only [Fintype.card_fin] using ht H hH)
  · simpa only [Fintype.card_fin] using
      (homCount_isLittleO_pow_iff_tendsto_homDensityFin H.2 G p).mpr (hq.tendsto_homDensityFin H.2)
  · simpa only [Fintype.card_fin] using
      (homCount_isLittleO_pow_iff_tendsto_homDensityFin H.2 G p).mpr (ht H hH)
/-- Supersets of forcing sets are forcing sets. -/
theorem IsForcingSet.mono {ℋ₁ ℋ₂ : Set SkeletalGraph} (hsub : ℋ₁ ⊆ ℋ₂) (h₁ : IsForcingSet ℋ₁) :
    IsForcingSet ℋ₂ := by
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith] at h₁ ⊢
  exact fun G p hp ht ↦ h₁ G p hp fun H hH ↦ ht H (hsub hH)
/-- The empty set of graphs is not forcing. -/
theorem not_isForcingSet_empty : ¬ IsForcingSet ∅ := by
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandom]
  exact fun h ↦ not_isQuasirandom_bot (h (fun _ ↦ ⊥) (1 / 2) ⟨by norm_num, by norm_num⟩ (by simp))

/-! ### 3. Closed Walks, Cycle Traces, and Spectral Lower Bounds -/

private lemma getVert_cycle_reverse {m j : ℕ} (hj : j ≤ m + 3) :
    ((SimpleGraph.cycleGraph.cycle m).reverse.getVert j).val = j % (m + 3) := by
  rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.cycleGraph.length_cycle,
    SimpleGraph.cycleGraph.getVert_cycle (by omega : m + 3 - j ≤ m + 3)]
  have hsub : m + 3 - (m + 3 - j) = j := by omega
  simp [hsub]

private noncomputable def closedWalkOfCycleHom {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (φ : SimpleGraph.cycleGraph (m + 3) →g G) :
    {w : G.Walk (φ 0) (φ 0) // w.length = m + 3} :=
  ⟨(SimpleGraph.cycleGraph.cycle m).reverse.map φ, by
    rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_reverse,
      SimpleGraph.cycleGraph.length_cycle]⟩

private noncomputable def cycleHomOfClosedWalk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (u : V) (w : {w : G.Walk u u // w.length = m + 3}) :
    SimpleGraph.cycleGraph (m + 3) →g G where
  toFun i := w.1.getVert i.val
  map_rel' {i j} hij := by
    have hwlen : w.1.length = m + 3 := w.2
    have key :
        ∀ {a b : Fin (m + 3)}, (b - a).val = 1 →
          G.Adj (w.1.getVert a.val) (w.1.getVert b.val) := by
      intro a b hab
      rcases Nat.lt_or_ge b.val a.val with hba | hba
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hba)] at hab
        have ha : a.val = w.1.length - 1 := by omega
        have hb : b.val = 0 := by omega
        rw [ha, hb, SimpleGraph.Walk.getVert_zero]
        exact w.1.adj_penultimate (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hba)] at hab
        have hb : b.val = a.val + 1 := by omega
        rw [hb]; exact w.1.adj_getVert_succ (by omega)
    exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun h1 ↦ (key h1).symm) key

private lemma walk_eq_of_getVert_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hlen : p.length = q.length)
    (hvert : ∀ i ≤ p.length, p.getVert i = q.getVert i) : p = q := by
  apply SimpleGraph.Walk.support_injective
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [SimpleGraph.Walk.support_getElem_eq_getVert p hi₁,
    SimpleGraph.Walk.support_getElem_eq_getVert q hi₂]
  exact hvert i (by rw [SimpleGraph.Walk.length_support] at hi₁; omega)

/-- For every `k ≥ 3` and finite simple graph `G`, the number of homomorphisms from `cycleGraph k`
into `G` equals the trace of `(G.adjMatrix ℝ) ^ k`. -/
theorem card_cycleGraph_hom_eq_trace_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    (Nat.card (SimpleGraph.cycleGraph k →g G) : ℝ) = ((G.adjMatrix ℝ) ^ k).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [G.trace_adjMatrix_pow_eq_card_closedWalks (m + 3), ← Fintype.card_sigma,
    ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr
    { toFun := fun φ ↦ ⟨φ 0, closedWalkOfCycleHom φ⟩
      invFun := fun x ↦ cycleHomOfClosedWalk x.1 x.2
      left_inv := fun φ ↦ ?_
      right_inv := fun ⟨u, w, hw⟩ ↦ ?_ }
  · ext ⟨i, hi⟩
    change ((SimpleGraph.cycleGraph.cycle m).reverse.map φ).getVert i = φ ⟨i, hi⟩
    rw [SimpleGraph.Walk.getVert_map]
    congr 1; ext
    simpa [Nat.mod_eq_of_lt hi] using getVert_cycle_reverse (m := m) (j := i) (by omega)
  · have hu : cycleHomOfClosedWalk u ⟨w, hw⟩ 0 = u := w.getVert_zero
    have hcopy_eq :
        ((closedWalkOfCycleHom (cycleHomOfClosedWalk u ⟨w, hw⟩)).1.copy hu hu) = w := by
      refine walk_eq_of_getVert_eq
        (by simp [(closedWalkOfCycleHom (cycleHomOfClosedWalk u ⟨w, hw⟩)).2, hw])
        fun i hi ↦ ?_
      have hi_le : i ≤ m + 3 := by
        simpa [(closedWalkOfCycleHom (cycleHomOfClosedWalk u ⟨w, hw⟩)).2] using hi
      rw [SimpleGraph.Walk.getVert_copy]
      dsimp only [closedWalkOfCycleHom]
      rw [SimpleGraph.Walk.getVert_map]
      change w.getVert ((SimpleGraph.cycleGraph.cycle m).reverse.getVert i).val = w.getVert i
      rw [getVert_cycle_reverse (m := m) (j := i) hi_le]
      rcases lt_or_eq_of_le hi_le with hlt | rfl
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [Nat.mod_self, SimpleGraph.Walk.getVert_zero, ← hw, SimpleGraph.Walk.getVert_length]
    have hgen :
        ∀ (u' : V) (w' : {w₀ : G.Walk u' u' // w₀.length = m + 3}) (hu' : u' = u),
          w'.1.copy hu' hu' = w →
          (⟨u', w'⟩ : Σ v : V, {w₀ : G.Walk v v // w₀.length = m + 3}) = ⟨u, ⟨w, hw⟩⟩ := by
      rintro _ ⟨w', hw'⟩ rfl hcp
      simp only [SimpleGraph.Walk.copy_rfl_rfl] at hcp
      subst hcp
      rfl
    exact hgen _ _ hu hcopy_eq

/-- For every `k ≥ 3` and finite simple graph `G`, `Nat.card (cycleGraph k →g G)` equals the `k`-th
power sum of the real adjacency eigenvalues of `G`. -/
theorem card_cycleGraph_hom_eq_sum_adjEigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    (Nat.card (SimpleGraph.cycleGraph k →g G) : ℝ) =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ k := by
  rw [card_cycleGraph_hom_eq_trace_adjMatrix_pow G hk,
    G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow k]

/-- Rayleigh quotient lower bound on the leading adjacency eigenvalue: for `n > 0`,
`2 * #G.edgeFinset ≤ n * λ₀(G)`. -/
theorem rayleigh_two_mul_card_edgeFinset_le_mul_adjEigenvalues_zero {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (2 * G.edgeFinset.card : ℝ) ≤
      (n : ℝ) * G.adjEigenvalues ⟨0, by simpa only [Fintype.card_fin] using hn⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ by have := congrFun h0 ⟨0, hn⟩; norm_num [ones] at this
  have hones_dot : ones ⬝ᵥ ones = (n : ℝ) := by simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) = (2 * G.edgeFinset.card : ℝ) := by
    have hmul : G.adjMatrix ℝ *ᵥ ones = fun v ↦ (G.degree v : ℝ) :=
      funext fun v ↦ by simp [ones]
    rw [hmul]
    simp only [ones, dotProduct, one_mul, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hray := G.le_adjSpectralRadius_of_dotProduct_mulVec hones_ne
    (r := (2 * G.edgeFinset.card : ℝ) / (n : ℝ))
    (by rw [hones_dot, hquad, div_mul_cancel₀ _ hn_pos.ne'])
  rw [G.adjSpectralRadius_eq_adjEigenvalues_zero] at hray
  have hle := (div_le_iff₀ hn_pos).mp hray
  linarith

/-- Even-cycle spectral lower bound on homomorphism densities: for every `a ≥ 2` and finite simple
graph `G` on `Fin n`, `t(K₂, G) ^ (2 * a) ≤ t(C_{2a}, G)`. -/
theorem homDensityFin_top_two_pow_le_cycleGraph_two_mul {n : ℕ} (G : SimpleGraph (Fin n))
    {a : ℕ} (ha : 2 ≤ a) :
    TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ (2 * a) ≤
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) G := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G = 0 := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin]
      norm_num
    rw [h0, zero_pow (by omega : 2 * a ≠ 0)]
    exact TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _
  · have ha3 : 3 ≤ 2 * a := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa only [Fintype.card_fin] using hn⟩
    have hray := rayleigh_two_mul_card_edgeFinset_le_mul_adjEigenvalues_zero hn G
    have hdiv : (2 * G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 ≤ G.adjEigenvalues i₀ / (n : ℝ) := by
      rw [sq, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hn_pos).mpr (by linarith)) hn_pos.le
    have hpow :
        ((2 * G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2) ^ (2 * a) ≤
          (G.adjEigenvalues i₀) ^ (2 * a) / (n : ℝ) ^ (2 * a) :=
      (pow_le_pow_left₀ (by positivity) hdiv (2 * a)).trans_eq (div_pow _ _ _)
    have hle_sum :
        (G.adjEigenvalues i₀) ^ (2 * a) ≤
          ∑ i : Fin (Fintype.card (Fin n)), (G.adjEigenvalues i) ^ (2 * a) :=
      Finset.single_le_sum
        (fun i _ ↦ Even.pow_nonneg (even_two_mul a) (G.adjEigenvalues i)) (Finset.mem_univ i₀)
    rw [TauCeti.DenseGraphLimits.homDensityFin_top_fin_two, Fintype.card_fin,
      TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
      card_cycleGraph_hom_eq_sum_adjEigenvalues_pow G ha3]
    exact hpow.trans (div_le_div_of_nonneg_right hle_sum (by positivity))

/-! ### 4. Chung–Graham–Wilson Quasirandomness Equivalences and Literal `(P2)` Counterexample -/

/-- Condition `(P1)`: for every choice of vertex subsets `U_n ⊆ V(G_n)`,
`|E(G_n[U_n])| = p * (|U_n|.choose 2) + o(n ^ 2)`. -/
def QuasirandomP1 (G : GraphSeq) (p : ℝ) : Prop :=
  ∀ U : ∀ n : ℕ, Finset (Fin n),
    (fun n : ℕ ↦
      (((G n).induce (U n : Set (Fin n))).edgeSet.ncard : ℝ) -
        p * ((U n).card.choose 2 : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2)

/-- Unfolding characterization of `QuasirandomP1`. -/
@[simp, grind =]
theorem quasirandomP1_iff (G : GraphSeq) (p : ℝ) :
    QuasirandomP1 G p ↔
      ∀ U : ∀ n : ℕ, Finset (Fin n),
        (fun n : ℕ ↦
          (((G n).induce (U n : Set (Fin n))).edgeSet.ncard : ℝ) -
            p * ((U n).card.choose 2 : ℝ)) =o[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2) := by rfl

/-- Condition `(P2)` (with the `p / 2` edge-count normalization matching edge density `p`):
`|E(G_n)| = (p / 2 + o(1)) n^2`, `λ₁(G_n) = (p + o(1)) n`, and `λᵢ(G_n) = o(n)` for `i ≠ 0`. -/
def QuasirandomP2 (G : GraphSeq) (p : ℝ) : Prop :=
  ((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - (p / 2) * (n : ℝ) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
    ((fun n : ℕ ↦ (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) -
      p * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)), (∀ n hn, (idx n hn).val ≠ 0) →
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
      else 0) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))

/-- Unfolding characterization of `QuasirandomP2`. -/
@[simp, grind =]
theorem quasirandomP2_iff (G : GraphSeq) (p : ℝ) :
    QuasirandomP2 G p ↔
      ((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - (p / 2) * (n : ℝ) ^ 2) =o[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
        ((fun n : ℕ ↦ (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) -
          p * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
        (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)), (∀ n hn, (idx n hn).val ≠ 0) →
          (fun n : ℕ ↦ if hn : 2 ≤ n then
            (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
          else 0) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by rfl

/-- Literal transcription of `(P2)` with `|E(G_n)| = (p + o(1)) n^2` in place of
`(p / 2 + o(1)) n^2`. -/
def QuasirandomP2Literal (G : GraphSeq) (p : ℝ) : Prop :=
  ((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - p * (n : ℝ) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
    ((fun n : ℕ ↦ (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) -
      p * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)), (∀ n hn, (idx n hn).val ≠ 0) →
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
      else 0) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))

/-- Unfolding characterization of `QuasirandomP2Literal`. -/
@[simp, grind =]
theorem quasirandomP2Literal_iff (G : GraphSeq) (p : ℝ) :
    QuasirandomP2Literal G p ↔
      ((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - p * (n : ℝ) ^ 2) =o[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
        ((fun n : ℕ ↦ (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) -
          p * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
        (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)), (∀ n hn, (idx n hn).val ≠ 0) →
          (fun n : ℕ ↦ if hn : 2 ≤ n then
            (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
          else 0) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) := by rfl

/-- Condition `(P3)`: for every finite simple graph `H` on `Fin k`,
`hom(H, G_n) = (p ^ |E(H)| + o(1)) n ^ k`. -/
def QuasirandomP3 (G : GraphSeq) (p : ℝ) : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
    (fun n : ℕ ↦ (Nat.card (H →g G n) : ℝ) - p ^ H.edgeSet.ncard * (n : ℝ) ^ k) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ k)

/-- Unfolding characterization of `QuasirandomP3`. -/
@[simp, grind =]
theorem quasirandomP3_iff (G : GraphSeq) (p : ℝ) :
    QuasirandomP3 G p ↔ ∀ (k : ℕ) (H : SimpleGraph (Fin k)),
      (fun n : ℕ ↦ (Nat.card (H →g G n) : ℝ) - p ^ H.edgeSet.ncard * (n : ℝ) ^ k) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ k) := by rfl

/-- Condition `(P4)`: `hom(e, G_n) = (p + o(1)) n^2` and `hom(C₄, G_n) = (p^4 + o(1)) n^4`. -/
def QuasirandomP4 (G : GraphSeq) (p : ℝ) : Prop :=
  ((fun n : ℕ ↦
      (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) - p * (n : ℝ) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
    ((fun n : ℕ ↦
        (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) - p ^ 4 * (n : ℝ) ^ 4) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 4))

/-- Unfolding characterization of `QuasirandomP4`. -/
@[simp, grind =]
theorem quasirandomP4_iff (G : GraphSeq) (p : ℝ) :
    QuasirandomP4 G p ↔
      ((fun n : ℕ ↦ (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) -
        p * (n : ℝ) ^ 2) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      ((fun n : ℕ ↦ (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) -
        p ^ 4 * (n : ℝ) ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4)) := by rfl

/-- Equivalence between the indexed non-leading eigenvalue `o(n)` clause in `QuasirandomP2` and
uniform `ε * n` control over all non-leading eigenvalues `i.val ≠ 0`. -/
theorem nonprincipal_adjEigenvalues_isLittleO_iff_forall_le (G : GraphSeq) :
    (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)),
      (∀ n hn, (idx n hn).val ≠ 0) →
        (fun n : ℕ ↦
          if hn : 2 ≤ n then
            (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
          else 0) =o[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ))) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
        ∀ i : Fin (Fintype.card (Fin n)), i.val ≠ 0 →
          |(let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues i)| ≤ ε * (n : ℝ) := by
  refine ⟨fun h ε hε ↦ ?_, fun h idx hidx ↦ ?_⟩
  · by_contra hnot
    rw [Filter.not_eventually] at hnot
    classical
    let idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)) := fun n hn ↦
      if hex_n : ∃ i : Fin (Fintype.card (Fin n)), i.val ≠ 0 ∧
          ε * (n : ℝ) < |(let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues i)| then
        hex_n.choose
      else ⟨1, by rw [Fintype.card_fin]; omega⟩
    have hidx_ne : ∀ n hn, (idx n hn).val ≠ 0 := fun n hn ↦ by
      dsimp only [idx]
      split_ifs with hex_n
      · exact hex_n.choose_spec.1
      · norm_num
    obtain ⟨n, hn_freq, hbound, hn2⟩ :=
      (hnot.and_eventually (((h idx hidx_ne).bound hε).and (eventually_ge_atTop 2))).exists
    push Not at hn_freq
    obtain ⟨i, hi0, hilt⟩ := hn_freq
    have hex_n : ∃ j : Fin (Fintype.card (Fin n)), j.val ≠ 0 ∧
        ε * (n : ℝ) < |(let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues j)| :=
      ⟨i, hi0, hilt⟩
    have hchoose := hex_n.choose_spec.2
    have hd1 :
        (if hn : 2 ≤ n then
          (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
        else 0) = (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn2)) := by
      split_ifs with hc
      · rfl
      · exact absurd hn2 hc
    have hd2 : idx n hn2 = hex_n.choose := by
      dsimp only [idx]
      split_ifs with hc
      · rfl
      · exact absurd hex_n hc
    rw [hd1, hd2, Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hn_abs] at hbound
    linarith
  · refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [h ε hε, eventually_ge_atTop 2] with n hn hn2
    have hd1 :
        (if hn' : 2 ≤ n then
          (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn'))
        else 0) = (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn2)) := by
      split_ifs with hc
      · rfl
      · exact absurd hn2 hc
    rw [hd1, Real.norm_eq_abs, Real.norm_eq_abs]
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hn_abs]
    exact hn (idx n hn2) (hidx n hn2)

/-- Equivalence of the spectral radius clause in `QuasirandomP2` with the leading adjacency
eigenvalue `adjEigenvalues ⟨0, ...⟩`. -/
theorem adjSpectralRadius_sub_isLittleO_iff_adjEigenvalues_zero (G : GraphSeq) (p : ℝ) :
    ((fun n : ℕ ↦
        (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) -
          p * (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))) ↔
      ((fun n : ℕ ↦
          (if hn : 0 < n then
            (let _ := Classical.decRel (G n).Adj;
              (G n).adjEigenvalues ⟨0, by simpa only [Fintype.card_fin] using hn⟩)
          else 0) - p * (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  refine Asymptotics.isLittleO_congr ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  let _ := Classical.decRel (G n).Adj
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd :
      (if hn' : 0 < n then
        (G n).adjEigenvalues ⟨0, by simpa only [Fintype.card_fin] using hn'⟩
      else 0) = (G n).adjEigenvalues ⟨0, by simpa only [Fintype.card_fin] using hn⟩ := by
    split_ifs with hc
    · rfl
    · exact absurd hn hc
  rw [hd, (G n).adjSpectralRadius_eq_adjEigenvalues_zero]

private lemma sum_adjMatrix_induce_eq_two_mul_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then (1 : ℝ) else 0) =
      2 * ((G.induce (A : Set (Fin n))).edgeSet.ncard : ℝ) := by
  classical
  let s : Set (Fin n) := (A : Set (Fin n))
  let H : SimpleGraph s := G.induce s
  rw [ncard_edgeSet_eq_card_edgeFinset H]
  have h2 := H.two_mul_card_edgeFinset
  have hcast : (2 * H.edgeFinset.card : ℝ) =
      ∑ x : s, ∑ y : s, if G.Adj x.1 y.1 then (1 : ℝ) else 0 := by
    have hprod :
        ((Finset.univ.filter fun p : s × s ↦ H.Adj p.1 p.2).card : ℝ) =
          ∑ x : s, ∑ y : s, if H.Adj x y then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]; simp
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2, hprod]; rfl
  rw [hcast]
  have hbij : ∀ f : Fin n → ℝ, (∑ x : s, f x.1) = ∑ x ∈ A, f x := fun f ↦ by
    rw [← Finset.sum_attach A f]
    exact Fintype.sum_equiv (Equiv.refl s) _ _ fun _ ↦ rfl
  symm
  rw [hbij fun x ↦ ∑ y : s, if G.Adj x y.1 then (1 : ℝ) else 0]
  exact Finset.sum_congr rfl fun x _ ↦ hbij fun y ↦ if G.Adj x y then (1 : ℝ) else 0

private lemma sum_offDiag_const_eq_two_mul_choose {n : ℕ} (A : Finset (Fin n)) :
    (∑ x ∈ A, ∑ y ∈ A, if x = y then (0 : ℝ) else 1) = 2 * (A.card.choose 2 : ℝ) := by
  have htop := sum_adjMatrix_induce_eq_two_mul_ncard_edgeSet (⊤ : SimpleGraph (Fin n)) A
  have h1 : (∑ x ∈ A, ∑ y ∈ A, if (⊤ : SimpleGraph (Fin n)).Adj x y then (1 : ℝ) else 0) =
      ∑ x ∈ A, ∑ y ∈ A, if x = y then (0 : ℝ) else 1 :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      by_cases hxy : x = y <;> simp [hxy]
  have hcard : Fintype.card (A : Set (Fin n)) = A.card := Fintype.card_coe A
  rwa [h1, SimpleGraph.induce_top, ncard_edgeSet_eq_card_edgeFinset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard] at htop

private lemma cutNorm_finiteGraphGraphon_sub_const_eq {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (pI : unitInterval) :
    TauCeti.DenseGraphLimits.cutNorm (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
        ((TauCeti.DenseGraphLimits.finiteGraphGraphon G).toSymmKernel -
          (TauCeti.DenseGraphLimits.Graphon.const
            (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).toSymmKernel) =
      TauCeti.DenseGraphLimits.cutNorm (uniformOn Set.univ)
        ((TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin G).toSymmKernel -
          (TauCeti.DenseGraphLimits.Graphon.const (uniformOn Set.univ) pI).toSymmKernel) := by
  let K := (TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin G).toSymmKernel -
    (TauCeti.DenseGraphLimits.Graphon.const (uniformOn Set.univ) pI).toSymmKernel
  have hmp := TauCeti.unitInterval.measurePreserving_cellFin (m := n)
  have hcomap :
      (TauCeti.DenseGraphLimits.finiteGraphGraphon G).toSymmKernel -
          (TauCeti.DenseGraphLimits.Graphon.const
            (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).toSymmKernel =
        K.comap (TauCeti.unitInterval.cellFin n) hmp.measurable
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
    ext x y; rw [TauCeti.DenseGraphLimits.finiteGraphGraphon_eq_comap G]; simp [K]
  rw [hcomap, TauCeti.DenseGraphLimits.cutNorm_comap hmp K]

private lemma rectIntegral_diag_eq_induce_sub_choose {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (pI : unitInterval) (A : Finset (Fin n)) :
    let K := (TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin G).toSymmKernel -
      (TauCeti.DenseGraphLimits.Graphon.const (uniformOn Set.univ) pI).toSymmKernel
    K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (A : Set (Fin n)) =
      (2 * (((G.induce (A : Set (Fin n))).edgeSet.ncard : ℝ) -
          (pI : ℝ) * (A.card.choose 2 : ℝ)) -
        (pI : ℝ) * (A.card : ℝ)) / (n : ℝ) ^ 2 := by
  classical
  intro K
  rw [TauCeti.DenseGraphLimits.SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
  congr 1
  have hsplit : (∑ x ∈ A, ∑ y ∈ A, (K x y : ℝ)) =
      (∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then (1 : ℝ) else 0) -
        (pI : ℝ) * (∑ x ∈ A, ∑ y ∈ A, if x = y then (0 : ℝ) else 1) -
        (pI : ℝ) * (A.card : ℝ) := by
    have hK : ∀ x y : Fin n, (K x y : ℝ) =
        (if G.Adj x y then (1 : ℝ) else 0) -
          (pI : ℝ) * (if x = y then 0 else 1) - (pI : ℝ) * (if x = y then 1 else 0) := fun x y ↦ by
      simp only [K, TauCeti.DenseGraphLimits.SymmKernel.coe_sub, Pi.sub_apply,
        TauCeti.DenseGraphLimits.Graphon.coe_toSymmKernel,
        TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin_apply,
        TauCeti.DenseGraphLimits.Graphon.const_apply]
      by_cases hxy : x = y <;> by_cases hadj : G.Adj x y <;> simp [hxy, hadj]
    simp_rw [hK, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag : (∑ x ∈ A, ∑ y ∈ A, if x = y then (1 : ℝ) else 0) = (A.card : ℝ) := by
      have hinner : ∀ x ∈ A, (∑ y ∈ A, if x = y then (1 : ℝ) else 0) = 1 :=
        fun x hx ↦ by simp [hx]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag]
  rw [hsplit, sum_adjMatrix_induce_eq_two_mul_ncard_edgeSet G A,
    sum_offDiag_const_eq_two_mul_choose A]
  ring

private lemma isQuasirandomWith_imp_quasirandomP1 {G : GraphSeq} {p : ℝ}
    (h : IsQuasirandomWith G p) : QuasirandomP1 G p := by
  classical
  obtain ⟨hp, hcut⟩ := h
  let pI : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  intro U
  rw [isLittleO_pow_iff_tendsto_div]
  have hcut_norm : Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.cutNorm
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
      ((TauCeti.DenseGraphLimits.finiteGraphGraphon (G n)).toSymmKernel -
        (TauCeti.DenseGraphLimits.Graphon.const
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).toSymmKernel))
      atTop (𝓝 0) := by simpa only [TauCeti.DenseGraphLimits.cutDist_const_right] using hcut
  have hlin : Tendsto (fun n : ℕ ↦ p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ p / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := p / 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hcard : ((U n).card : ℝ) ≤ n :=
      by exact_mod_cast (U n).card_le_univ.trans_eq (Fintype.card_fin n)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp0 : 0 ≤ p := hp.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2)
        ≤ p * (n : ℝ) / (2 * (n : ℝ) ^ 2) := by gcongr
      _ = p / (2 * (n : ℝ)) := by field_simp
  refine squeeze_zero_norm' ?_ (((hcut_norm.const_mul (1 / 2)).add hlin).trans_eq (by simp))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  let K := (TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin (G n)).toSymmKernel -
    (TauCeti.DenseGraphLimits.Graphon.const (uniformOn Set.univ) pI).toSymmKernel
  have hrect := rectIntegral_diag_eq_induce_sub_choose (G n) pI (U n)
  have habs_le : |K.rectIntegral (uniformOn Set.univ) (U n : Set (Fin n)) (U n : Set (Fin n))| ≤
      TauCeti.DenseGraphLimits.cutNorm
        (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
        ((TauCeti.DenseGraphLimits.finiteGraphGraphon (G n)).toSymmKernel -
          (TauCeti.DenseGraphLimits.Graphon.const
            (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).toSymmKernel) := by
    rw [cutNorm_finiteGraphGraphon_sub_const_eq (G n) pI]
    exact TauCeti.DenseGraphLimits.abs_rectIntegral_le_cutNorm _ K _ _
  have hid :
      ((((G n).induce (U n : Set (Fin n))).edgeSet.ncard : ℝ) -
          p * ((U n).card.choose 2 : ℝ)) / (n : ℝ) ^ 2 =
        (1 / 2) * K.rectIntegral (uniformOn Set.univ) (U n : Set (Fin n)) (U n : Set (Fin n)) +
          p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2) := by
    rw [hrect]; change _ = (1 / 2) * ((2 * (_ - p * _) - p * _) / (n : ℝ) ^ 2) + _; ring
  rw [Real.norm_eq_abs, hid]
  have hp0 : 0 ≤ p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2) := by
    have := hp.1.le; positivity
  calc |(1 / 2) * K.rectIntegral (uniformOn Set.univ) (U n : Set (Fin n)) (U n : Set (Fin n)) +
          p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2)|
      ≤ |(1 / 2) * K.rectIntegral (uniformOn Set.univ) (U n : Set (Fin n)) (U n : Set (Fin n))| +
          |p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2)| := abs_add_le _ _
    _ = (1 / 2) * |K.rectIntegral (uniformOn Set.univ) (U n : Set (Fin n)) (U n : Set (Fin n))| +
          p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hp0]
    _ ≤ (1 / 2) * TauCeti.DenseGraphLimits.cutNorm
          (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
          ((TauCeti.DenseGraphLimits.finiteGraphGraphon (G n)).toSymmKernel -
            (TauCeti.DenseGraphLimits.Graphon.const
              (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).toSymmKernel) +
          p * ((U n).card : ℝ) / (2 * (n : ℝ) ^ 2) := by linarith

private noncomputable def graphSeqDiffKernel (G : GraphSeq) (pI : unitInterval)
    (n : ℕ) [NeZero n] :
    TauCeti.DenseGraphLimits.SymmKernel (Fin n) (uniformOn Set.univ) :=
  (TauCeti.DenseGraphLimits.finiteGraphGraphonOnFin (G n)).toSymmKernel -
    (TauCeti.DenseGraphLimits.Graphon.const (uniformOn Set.univ) pI).toSymmKernel

private noncomputable def graphSeqDiagRect (G : GraphSeq) (pI : unitInterval) (n : ℕ)
    (hn : 0 < n) (A : Finset (Fin n)) : ℝ :=
  let _ : NeZero n := ⟨hn.ne'⟩
  (graphSeqDiffKernel G pI n).rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (A : Set (Fin n))

private lemma quasirandomP1_imp_isQuasirandomWith {G : GraphSeq} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP1 : QuasirandomP1 G p) : IsQuasirandomWith G p := by
  classical
  let pI : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  refine ⟨hp, ?_⟩
  simp_rw [TauCeti.DenseGraphLimits.cutDist_const_right]
  have hdiag_unif : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (A : Finset (Fin n)),
      |graphSeqDiagRect G pI n hn A| ≤ ε := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    let bad (n : ℕ) (A : Finset (Fin n)) : Prop :=
      ∃ hn : 0 < n, ε < |graphSeqDiagRect G pI n hn A|
    let U : ∀ n : ℕ, Finset (Fin n) := fun n ↦
      if hex : ∃ A : Finset (Fin n), bad n A then hex.choose else ∅
    have ho := (hP1 U).bound (show 0 < ε / 4 by linarith)
    have hlin : ∀ᶠ n : ℕ in atTop, p / (n : ℝ) ≤ ε / 2 := by
      have ht : Tendsto (fun n : ℕ ↦ p / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (ht.eventually (gt_mem_nhds (by linarith : 0 < ε / 2))).mono fun _ h ↦ h.le
    obtain ⟨n, hfreq, hbound, hpn, hnpos⟩ :=
      (hnot.and_eventually (ho.and (hlin.and (eventually_gt_atTop 0)))).exists
    push Not at hfreq
    obtain ⟨hn', A, hgt⟩ := hfreq
    have hex : ∃ B : Finset (Fin n), bad n B := ⟨A, hn', hgt⟩
    have hU : U n = hex.choose := by simp only [U, hex, ↓reduceDIte]
    obtain ⟨hn_ch, hgt_choose⟩ := hex.choose_spec
    let _ : NeZero n := ⟨hnpos.ne'⟩
    have hrect := rectIntegral_diag_eq_induce_sub_choose (G n) pI (U n)
    have hn_sq_abs : ‖(n : ℝ) ^ 2‖ = (n : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hn_sq_abs, Real.norm_eq_abs] at hbound
    have hn_pos_real : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hcard : ((U n).card : ℝ) ≤ n :=
      by exact_mod_cast (U n).card_le_univ.trans_eq (Fintype.card_fin n)
    have hp0 : 0 ≤ p := hp.1.le
    have hp_term : p * ((U n).card : ℝ) / (n : ℝ) ^ 2 ≤ ε / 2 := by
      calc p * ((U n).card : ℝ) / (n : ℝ) ^ 2
          ≤ p * (n : ℝ) / (n : ℝ) ^ 2 := by gcongr
        _ = p / (n : ℝ) := by field_simp
        _ ≤ ε / 2 := hpn
    have hrect_le : |graphSeqDiagRect G pI n hn_ch (U n)| ≤ ε := by
      dsimp only [graphSeqDiagRect, graphSeqDiffKernel]
      rw [hrect, sub_div, abs_le]
      have habs1 :
          |2 * ((((G n).induce (U n : Set (Fin n))).edgeSet.ncard : ℝ) -
              p * ((U n).card.choose 2 : ℝ)) / (n : ℝ) ^ 2| ≤ ε / 2 := by
        rw [mul_div_assoc, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hn_pos_real]
        have hb' := (div_le_iff₀ hn_pos_real).mpr hbound
        linarith
      have hp_nonneg : 0 ≤ p * ((U n).card : ℝ) / (n : ℝ) ^ 2 := by positivity
      rw [abs_le] at habs1
      exact ⟨by linarith, by linarith⟩
    rw [hU] at hrect_le
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hdiag_unif (ε / 6) (by linarith), eventually_gt_atTop 0] with n hdiag hn
  let _ : NeZero n := ⟨hn.ne'⟩
  let K := graphSeqDiffKernel G pI n
  have hdiagK : ∀ C : Finset (Fin n),
      |K.rectIntegral (uniformOn Set.univ) (C : Set (Fin n)) (C : Set (Fin n))| ≤ ε / 6 :=
    fun C ↦ hdiag hn C
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TauCeti.DenseGraphLimits.cutNorm_nonneg _ _),
    cutNorm_finiteGraphGraphon_sub_const_eq (G n) pI]
  change TauCeti.DenseGraphLimits.cutNorm (uniformOn Set.univ) K < ε
  have hdisj : ∀ A B : Finset (Fin n), Disjoint A B →
      |K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (B : Set (Fin n))| ≤ ε / 4 := by
    intro A B hAB
    have hpol :
        2 * K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (B : Set (Fin n)) =
          K.rectIntegral (uniformOn Set.univ) ((A ∪ B : Finset (Fin n)) : Set (Fin n))
              ((A ∪ B : Finset (Fin n)) : Set (Fin n)) -
            K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (A : Set (Fin n)) -
            K.rectIntegral (uniformOn Set.univ) (B : Set (Fin n)) (B : Set (Fin n)) := by
      simp only [TauCeti.DenseGraphLimits.SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
      have hsum_union : (∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, (K x y : ℝ)) =
          (∑ x ∈ A, ∑ y ∈ A, (K x y : ℝ)) + (∑ x ∈ A, ∑ y ∈ B, (K x y : ℝ)) +
            (∑ x ∈ B, ∑ y ∈ A, (K x y : ℝ)) + (∑ x ∈ B, ∑ y ∈ B, (K x y : ℝ)) := by
        rw [Finset.sum_union hAB, Finset.sum_congr rfl fun x _ ↦ Finset.sum_union hAB,
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_union hAB, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        ring
      have hsymm : (∑ x ∈ B, ∑ y ∈ A, (K x y : ℝ)) = ∑ x ∈ A, ∑ y ∈ B, (K x y : ℝ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ K.symm y x
      rw [hsum_union, hsymm]; ring
    have h1 := hdiagK (A ∪ B); have h2 := hdiagK A; have h3 := hdiagK B
    have habs : |2 * K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (B : Set (Fin n))| ≤
        3 * (ε / 6) := by
      rw [hpol]
      linarith [abs_sub (K.rectIntegral (uniformOn Set.univ)
          ((A ∪ B : Finset (Fin n)) : Set (Fin n)) ((A ∪ B : Finset (Fin n)) : Set (Fin n)) -
        K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (A : Set (Fin n)))
        (K.rectIntegral (uniformOn Set.univ) (B : Set (Fin n)) (B : Set (Fin n))),
        abs_sub (K.rectIntegral (uniformOn Set.univ)
          ((A ∪ B : Finset (Fin n)) : Set (Fin n)) ((A ∪ B : Finset (Fin n)) : Set (Fin n)))
        (K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (A : Set (Fin n)))]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    linarith
  have hcut_le : TauCeti.DenseGraphLimits.cutNorm (uniformOn Set.univ) K ≤ 11 * ε / 12 := by
    refine TauCeti.DenseGraphLimits.cutNorm_le _ fun S _ T _ ↦ ?_
    let A := S.toFinite.toFinset; let B := T.toFinite.toFinset
    rw [← S.toFinite.coe_toFinset, ← T.toFinite.coe_toFinset]
    change |K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (B : Set (Fin n))| ≤ _
    have hA_eq : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
    have hB_eq : B = (B \ A) ∪ (A ∩ B) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
    have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
    have hdB : Disjoint (B \ A) (A ∩ B) := by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
    have hdecomp :
        K.rectIntegral (uniformOn Set.univ) (A : Set (Fin n)) (B : Set (Fin n)) =
          K.rectIntegral (uniformOn Set.univ) ((A \ B : Finset (Fin n)) : Set (Fin n))
              ((B \ A : Finset (Fin n)) : Set (Fin n)) +
            K.rectIntegral (uniformOn Set.univ) ((A \ B : Finset (Fin n)) : Set (Fin n))
              ((A ∩ B : Finset (Fin n)) : Set (Fin n)) +
            K.rectIntegral (uniformOn Set.univ) ((A ∩ B : Finset (Fin n)) : Set (Fin n))
              ((B \ A : Finset (Fin n)) : Set (Fin n)) +
            K.rectIntegral (uniformOn Set.univ) ((A ∩ B : Finset (Fin n)) : Set (Fin n))
              ((A ∩ B : Finset (Fin n)) : Set (Fin n)) := by
      simp only [TauCeti.DenseGraphLimits.SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
      have hinner : ∀ x : Fin n, (∑ y ∈ B, (K x y : ℝ)) =
          (∑ y ∈ B \ A, (K x y : ℝ)) + ∑ y ∈ A ∩ B, (K x y : ℝ) := fun x ↦ by
        conv_lhs => rw [hB_eq]
        exact Finset.sum_union hdB
      have houter : (∑ x ∈ A, ∑ y ∈ B, (K x y : ℝ)) =
          (∑ x ∈ A \ B, ∑ y ∈ B, (K x y : ℝ)) + ∑ x ∈ A ∩ B, ∑ y ∈ B, (K x y : ℝ) := by
        conv_lhs => rw [hA_eq]
        exact Finset.sum_union hdA
      rw [houter, Finset.sum_congr rfl fun x _ ↦ hinner x,
        Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have h1 := hdisj (A \ B) (B \ A) disjoint_sdiff_sdiff
    have h2 := hdisj (A \ B) (A ∩ B) hdA
    have h3 := hdisj (A ∩ B) (B \ A) hdB.symm
    have h4 := hdiagK (A ∩ B)
    rw [hdecomp]
    have habs_4 : ∀ w x y z : ℝ, |w + x + y + z| ≤ |w| + |x| + |y| + |z| := fun w x y z ↦ by
      linarith [abs_add_le (w + x + y) z, abs_add_le (w + x) y, abs_add_le w x]
    linarith [habs_4
      (K.rectIntegral (uniformOn Set.univ) ((A \ B : Finset (Fin n)) : Set (Fin n))
        ((B \ A : Finset (Fin n)) : Set (Fin n)))
      (K.rectIntegral (uniformOn Set.univ) ((A \ B : Finset (Fin n)) : Set (Fin n))
        ((A ∩ B : Finset (Fin n)) : Set (Fin n)))
      (K.rectIntegral (uniformOn Set.univ) ((A ∩ B : Finset (Fin n)) : Set (Fin n))
        ((B \ A : Finset (Fin n)) : Set (Fin n)))
      (K.rectIntegral (uniformOn Set.univ) ((A ∩ B : Finset (Fin n)) : Set (Fin n))
        ((A ∩ B : Finset (Fin n)) : Set (Fin n)))]
  linarith

private lemma quasirandomP2_of_tendsto_edge_and_evenCycle {G : GraphSeq} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {a : ℕ} (ha : 2 ≤ a)
    (he : Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      atTop (𝓝 p))
    (hcyc : Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n))
      atTop (𝓝 (p ^ (2 * a)))) :
    QuasirandomP2 G p := by
  have ha3 : 3 ≤ 2 * a := by omega
  have ha_pos : 0 < 2 * a := by omega
  have hedge_o :
      (fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - (p / 2) * (n : ℝ) ^ 2) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    rw [sub_mul_pow_isLittleO_iff_tendsto_div]
    have he' : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) *
        TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
        atTop (𝓝 (p / 2)) := by simpa [div_eq_inv_mul] using he.const_mul (1 / 2 : ℝ)
    refine he'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    let _ := Classical.decRel (G n).Adj
    rw [TauCeti.DenseGraphLimits.homDensityFin_top_fin_two, Fintype.card_fin,
      ncard_edgeSet_eq_card_edgeFinset]; ring
  let r : ℕ → ℝ := fun n ↦
    (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) / (n : ℝ)
  have hr_ge : ∀ᶠ n : ℕ in atTop,
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ≤ r n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ := Classical.decRel (G n).Adj
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hray := rayleigh_two_mul_card_edgeFinset_le_mul_adjEigenvalues_zero hn (G n)
    rw [← (G n).adjSpectralRadius_eq_adjEigenvalues_zero] at hray
    dsimp only [r]
    rw [TauCeti.DenseGraphLimits.homDensityFin_top_fin_two, Fintype.card_fin, sq,
      div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hn_pos).mpr (by linarith)) hn_pos.le
  have hr_pow_le : ∀ᶠ n : ℕ in atTop,
      r n ^ (2 * a) ≤
        TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ := Classical.decRel (G n).Adj
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa only [Fintype.card_fin] using hn⟩
    have hcyc_eq :
        TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) =
          (∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ (2 * a)) /
            (n : ℝ) ^ (2 * a) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def,
        card_cycleGraph_hom_eq_sum_adjEigenvalues_pow (G n) ha3]
      simp only [Fintype.card_fin]
    rw [hcyc_eq]
    dsimp only [r]
    rw [(G n).adjSpectralRadius_eq_adjEigenvalues_zero, div_pow]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ Even.pow_nonneg (even_two_mul a) ((G n).adjEigenvalues i))
        (Finset.mem_univ i₀))
      (by positivity)
  have hr_pow_tendsto : Tendsto (fun n : ℕ ↦ r n ^ (2 * a)) atTop (𝓝 (p ^ (2 * a))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (he.pow (2 * a)) hcyc ?_ hr_pow_le
    filter_upwards [hr_ge] with n hn
    exact pow_le_pow_left₀ (TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _) hn (2 * a)
  have hr_tendsto : Tendsto r atTop (𝓝 p) := by
    have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
      let _ := Classical.decRel (G n).Adj
      exact div_nonneg (G n).adjSpectralRadius_nonneg (Nat.cast_nonneg n)
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (((2 * a : ℕ) : ℝ)⁻¹)) (p ^ (2 * a)) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (pow_pos hp.1 (2 * a)).ne')
    have hcomp := hcont.tendsto.comp hr_pow_tendsto
    have hne : ((2 * a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hp_rpow : (p ^ (2 * a)) ^ (((2 * a : ℕ) : ℝ)⁻¹) = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.1.le, mul_inv_cancel₀ hne, Real.rpow_one]
    rw [hp_rpow] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_nonneg n), mul_inv_cancel₀ hne, Real.rpow_one]
  have hspec_o :
      (fun n : ℕ ↦
        (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) - p * (n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    have h1 := (sub_mul_pow_isLittleO_iff_tendsto_div (k := 1)).mpr
      (by simpa only [pow_one] using hr_tendsto)
    simpa only [pow_one] using h1
  have hnonprinc :
      ∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)),
        (∀ n hn, (idx n hn).val ≠ 0) →
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn))
            else 0) =o[atTop]
            (fun n : ℕ ↦ (n : ℝ)) := by
    rw [nonprincipal_adjEigenvalues_isLittleO_iff_forall_le]
    intro ε hε
    have hε_pos : 0 < ε ^ (2 * a) := pow_pos hε (2 * a)
    have hdiff_tendsto : Tendsto (fun n : ℕ ↦
        TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) -
          r n ^ (2 * a)) atTop (𝓝 0) := by simpa using hcyc.sub hr_pow_tendsto
    filter_upwards [hdiff_tendsto.eventually (gt_mem_nhds hε_pos), eventually_gt_atTop 0]
      with n hlt hn
    intro i hi0
    let _ := Classical.decRel (G n).Adj
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa only [Fintype.card_fin] using hn⟩
    have hii₀ : i ≠ i₀ := fun h ↦ hi0 (congrArg Fin.val h)
    have hpair_le :
        ((G n).adjEigenvalues i₀) ^ (2 * a) + ((G n).adjEigenvalues i) ^ (2 * a) ≤
          ∑ j : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues j) ^ (2 * a) := by
      have hp_eq :
          ∑ j ∈ ({i₀, i} : Finset (Fin (Fintype.card (Fin n)))),
              ((G n).adjEigenvalues j) ^ (2 * a) =
            ((G n).adjEigenvalues i₀) ^ (2 * a) + ((G n).adjEigenvalues i) ^ (2 * a) :=
        Finset.sum_pair hii₀.symm
      rw [← hp_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ Even.pow_nonneg (even_two_mul a) ((G n).adjEigenvalues j)
    have hcyc_eq :
        TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) =
          (∑ j : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues j) ^ (2 * a)) /
            (n : ℝ) ^ (2 * a) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def,
        card_cycleGraph_hom_eq_sum_adjEigenvalues_pow (G n) ha3]
      simp only [Fintype.card_fin]
    have hterm_le :
        (|(G n).adjEigenvalues i| / (n : ℝ)) ^ (2 * a) ≤
          TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) -
            r n ^ (2 * a) := by
      rw [div_pow, Even.pow_abs (even_two_mul a), hcyc_eq]
      dsimp only [r]
      rw [(G n).adjSpectralRadius_eq_adjEigenvalues_zero, div_pow, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpow_lt : (|(G n).adjEigenvalues i| / (n : ℝ)) ^ (2 * a) < ε ^ (2 * a) :=
      hterm_le.trans_lt hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_le : |(G n).adjEigenvalues i| / (n : ℝ) ≤ ε := by
      by_contra! hgt; linarith [pow_lt_pow_left₀ hgt hε.le ha_pos.ne']
    exact (div_le_iff₀ hn_pos).mp hdiv_le
  exact ⟨hedge_o, hspec_o, hnonprinc⟩

private lemma quasirandomP2_imp_quasirandomP4 {G : GraphSeq} {p : ℝ}
    (hP2 : QuasirandomP2 G p) : QuasirandomP4 G p := by
  obtain ⟨hedge, hspec, hnonprinc⟩ := hP2
  have he_hom :
      (fun n : ℕ ↦
        (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) - p * (n : ℝ) ^ 2) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    refine (hedge.const_mul_left 2).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    let _ := Classical.decRel (G n).Adj
    rw [(G n).card_top_fin_two_hom, ← ncard_edgeSet_eq_card_edgeFinset]; push_cast; ring
  have hc4_hom :
      (fun n : ℕ ↦
        (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) - p ^ 4 * (n : ℝ) ^ 4) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 4) := by
    rw [sub_mul_pow_isLittleO_iff_tendsto_div]
    have hr_tendsto : Tendsto (fun n : ℕ ↦
        (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) / (n : ℝ))
        atTop (𝓝 p) := by
      simpa only [pow_one] using
        (sub_mul_pow_isLittleO_iff_tendsto_div (k := 1)).mp (by simpa only [pow_one] using hspec)
    have hrem : Tendsto (fun n : ℕ ↦
        ((Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) / (n : ℝ) ^ 4) -
          ((let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) / (n : ℝ)) ^ 4)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif := (nonprincipal_adjEigenvalues_isLittleO_iff_forall_le G).mp hnonprinc
        (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      filter_upwards [hunif, eventually_ge_atTop 2] with n hn_eig hn2
      let _ := Classical.decRel (G n).Adj
      have hn_pos : 0 < n := by omega
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa only [Fintype.card_fin] using hn_pos⟩
      rw [card_cycleGraph_hom_eq_sum_adjEigenvalues_pow (G n) (by decide : 3 ≤ 4),
        (G n).adjSpectralRadius_eq_adjEigenvalues_zero, div_pow, ← sub_div]
      have hsplit : (∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ 4) -
          ((G n).adjEigenvalues i₀) ^ 4 =
        ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
      have hnonneg :
          0 ≤ (∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4) / (n : ℝ) ^ 4 :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (by decide : Even 4) _)
          (by positivity)
      rw [hsplit, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      have hsum_le : ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4 ≤
          (ε * (n : ℝ) ^ 2) * ∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4
            ≤ ∑ i ∈ Finset.univ.erase i₀, (ε * (n : ℝ) ^ 2) * ((G n).adjEigenvalues i) ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi0 : i.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
              have hsq : ((G n).adjEigenvalues i) ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
                calc ((G n).adjEigenvalues i) ^ 2 = |(G n).adjEigenvalues i| ^ 2 := (sq_abs _).symm
                  _ ≤ (Real.sqrt ε * (n : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) (hn_eig i hi0) 2
                  _ = ε * (n : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
              calc ((G n).adjEigenvalues i) ^ 4
                  = ((G n).adjEigenvalues i) ^ 2 * ((G n).adjEigenvalues i) ^ 2 := by ring
                _ ≤ (ε * (n : ℝ) ^ 2) * ((G n).adjEigenvalues i) ^ 2 :=
                  mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = (ε * (n : ℝ) ^ 2) * ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (ε * (n : ℝ) ^ 2) *
                ∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _)
                (by positivity)
      have h2m : ∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ 2 < (n : ℝ) ^ 2 := by
        rw [(G n).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
        have hchoose := (G n).card_edgeFinset_le_card_choose_two
        rw [Fintype.card_fin] at hchoose
        have hlt_nat : 2 * (G n).edgeFinset.card < n ^ 2 := by
          have hch := Nat.choose_two_right n
          have hmul : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
          have hlt := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hn_pos Nat.one_pos) hn_pos
          have hsq : n * n = n ^ 2 := (sq n).symm
          omega
        exact_mod_cast hlt_nat
      have hstrict :
          ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4 < ε * (n : ℝ) ^ 4 := by
        calc ∑ i ∈ Finset.univ.erase i₀, ((G n).adjEigenvalues i) ^ 4
            ≤ (ε * (n : ℝ) ^ 2) *
                ∑ i : Fin (Fintype.card (Fin n)), ((G n).adjEigenvalues i) ^ 2 := hsum_le
          _ < (ε * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_left h2m (by positivity)
          _ = ε * (n : ℝ) ^ 4 := by ring
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 4)).mpr hstrict
    have hsum_tendsto := (hr_tendsto.pow 4).add hrem
    rw [add_zero] at hsum_tendsto
    refine hsum_tendsto.congr fun n ↦ ?_
    dsimp only
    ring
  exact ⟨he_hom, hc4_hom⟩

/-- **Chung–Graham–Wilson quasirandomness theorem** for sequences of finite simple graphs:
for any `G : GraphSeq` and `p ∈ (0, 1)`, `(P0)` (`IsQuasirandomWith G p`), `(P1)`, `(P2)`, `(P3)`,
and `(P4)` are all equivalent. -/
theorem quasirandom_seq_tfae (G : GraphSeq) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    List.TFAE [IsQuasirandomWith G p,
      QuasirandomP1 G p,
      QuasirandomP2 G p,
      QuasirandomP3 G p,
      QuasirandomP4 G p] := by
  tfae_have 1 → 2 := isQuasirandomWith_imp_quasirandomP1
  tfae_have 2 → 1 := quasirandomP1_imp_isQuasirandomWith hp
  tfae_have 1 ↔ 4 := by
    rw [isQuasirandomWith_iff_forall_tendsto_homDensityFin hp, quasirandomP3_iff]
    exact forall₂_congr fun k H ↦ by
      simpa only [Fintype.card_fin] using
        (homCount_isLittleO_pow_iff_tendsto_homDensityFin H G p).symm
  tfae_have 4 → 5 := fun hP3 ↦ by
    have hc4 : (SimpleGraph.cycleGraph 4).edgeSet.ncard = 4 := by
      rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_cycleGraph (by decide)]
    have h2 := hP3 2 (⊤ : SimpleGraph (Fin 2)); have h4 := hP3 4 (SimpleGraph.cycleGraph 4)
    rw [ncard_edgeSet_top_fin_two, pow_one] at h2; rw [hc4] at h4; exact ⟨h2, h4⟩
  tfae_have 5 → 3 := fun ⟨he, hc4⟩ ↦
    quasirandomP2_of_tendsto_edge_and_evenCycle hp (by decide : 2 ≤ 2)
      ((homCount_isLittleO_pow_iff_tendsto_homDensityFin_const
        (⊤ : SimpleGraph (Fin 2)) G p).mp (by simpa only [Fintype.card_fin] using he))
      ((homCount_isLittleO_pow_iff_tendsto_homDensityFin_const
        (SimpleGraph.cycleGraph 4) G (p ^ 4)).mp (by simpa only [Fintype.card_fin] using hc4))
  tfae_have 3 → 5 := quasirandomP2_imp_quasirandomP4
  tfae_have 5 → 1 := by
    open TauCeti.DenseGraphLimits in
    rintro ⟨he, hc4⟩
    let pI : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
    have he' := (homCount_isLittleO_pow_iff_tendsto_homDensityFin_const
      (⊤ : SimpleGraph (Fin 2)) G p).mp (by simpa only [Fintype.card_fin] using he)
    have hc4' := (homCount_isLittleO_pow_iff_tendsto_homDensityFin_const
      (SimpleGraph.cycleGraph 4) G (p ^ 4)).mp (by simpa only [Fintype.card_fin] using hc4)
    refine ⟨hp, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    exact (tendsto_cutDist_finiteGraphGraphon_const_iff_top_two_and_cycleGraph_four
      (fun k : ℕ ↦ Nat.succ_pos k) (fun k : ℕ ↦ G (k + 1))
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval) pI).mpr
      ⟨(tendsto_add_atTop_iff_nat 1).mpr he', (tendsto_add_atTop_iff_nat 1).mpr hc4'⟩
  tfae_finish

/-- No graph sequence satisfies the literal condition `QuasirandomP2Literal G p` for any `p > 0`,
because `|E(G_n)| = (p + o(1)) n^2` forces `λ₁(G_n) ≥ 2|E(G_n)| / n = (2p + o(1)) n`,
contradicting `λ₁(G_n) = (p + o(1)) n`. -/
theorem not_quasirandomP2Literal_of_pos {G : GraphSeq} {p : ℝ} (hp : 0 < p) :
    ¬ QuasirandomP2Literal G p := by
  rintro ⟨hedge, hspec, -⟩
  have he_lim : Tendsto (fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 p) :=
    sub_mul_pow_isLittleO_iff_tendsto_div.mp hedge
  have hr_lim : Tendsto (fun n : ℕ ↦
      (let _ := Classical.decRel (G n).Adj; (G n).adjSpectralRadius) / (n : ℝ)) atTop (𝓝 p) := by
    simpa only [pow_one] using
      (sub_mul_pow_isLittleO_iff_tendsto_div (k := 1)).mp (by simpa only [pow_one] using hspec)
  have h2p_le_p : 2 * p ≤ p := by
    refine le_of_tendsto_of_tendsto (he_lim.const_mul 2) hr_lim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ := Classical.decRel (G n).Adj
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hray := rayleigh_two_mul_card_edgeFinset_le_mul_adjEigenvalues_zero hn (G n)
    rw [← (G n).adjSpectralRadius_eq_adjEigenvalues_zero,
      ← ncard_edgeSet_eq_card_edgeFinset] at hray
    rw [← mul_div_assoc, sq, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hn_pos).mpr (by linarith)) hn_pos.le
  linarith

/-- For every `p ∈ (0, 1)`, there exists a graph sequence `G` that is quasirandom with density `p`
(`IsQuasirandomWith G p`, hence satisfying `QuasirandomP1`, `QuasirandomP2`, `QuasirandomP3`, and
`QuasirandomP4`) yet fails the literal `(P2)` statement `QuasirandomP2Literal G p`. -/
theorem exists_isQuasirandomWith_and_not_quasirandomP2Literal {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ G : GraphSeq, IsQuasirandomWith G p ∧ ¬ QuasirandomP2Literal G p := by
  obtain ⟨G, hG⟩ := exists_isQuasirandomWith hp
  exact ⟨G, hG, not_quasirandomP2Literal_of_pos hp.1⟩
/-- Leading-eigenvalue form of `QuasirandomP2` using `adjEigenvalues ⟨0, ...⟩`. -/
theorem quasirandomP2_iff_adjEigenvalues (G : GraphSeq) (p : ℝ) : QuasirandomP2 G p ↔
    ((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - (p / 2) * (n : ℝ) ^ 2) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2) ∧ ((fun n : ℕ ↦ (if hn : 0 < n then
        (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues
          ⟨0, by simpa only [Fintype.card_fin] using hn⟩) else 0) - p * (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ)) ∧ (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)),
      (∀ n hn, (idx n hn).val ≠ 0) → (fun n : ℕ ↦ if hn : 2 ≤ n then
        (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn)) else 0)
        =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) := by
  rw [quasirandomP2_iff, adjSpectralRadius_sub_isLittleO_iff_adjEigenvalues_zero]
/-- Refutation of the literal `(P2)` condition with `adjEigenvalues ⟨0, ...⟩` for `p > 0`. -/
theorem not_quasirandomP2Literal_adjEigenvalues_of_pos {G : GraphSeq} {p : ℝ} (hp : 0 < p) :
    ¬ (((fun n : ℕ ↦ ((G n).edgeSet.ncard : ℝ) - p * (n : ℝ) ^ 2) =o[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ 2) ∧ ((fun n : ℕ ↦ (if hn : 0 < n then
          (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues
            ⟨0, by simpa only [Fintype.card_fin] using hn⟩) else 0) - p * (n : ℝ)) =o[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ)) ∧ (∀ idx : (n : ℕ) → 2 ≤ n → Fin (Fintype.card (Fin n)),
        (∀ n hn, (idx n hn).val ≠ 0) → (fun n : ℕ ↦ if hn : 2 ≤ n then
          (let _ := Classical.decRel (G n).Adj; (G n).adjEigenvalues (idx n hn)) else 0)
          =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ))) := by
  rw [← adjSpectralRadius_sub_isLittleO_iff_adjEigenvalues_zero]
  exact not_quasirandomP2Literal_of_pos hp

/-! ### 5. Even-Cycle Forcing `{e, C_{2a}}` and Asymptotic Edge-Density Squeezing -/

/-- For every integer `a ≥ 2`, the pair `{e, C_{2a}}` is a forcing set. -/
theorem isForcingSet_edge_evenCycle {a : ℕ} (ha : 2 ≤ a) :
    IsForcingSet {⟨2, ⊤⟩, ⟨2 * a, SimpleGraph.cycleGraph (2 * a)⟩} := by
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith]
  intro G p hp ht
  have ha3 : 3 ≤ 2 * a := by omega
  have hc_card : (SimpleGraph.cycleGraph (2 * a)).edgeSet.ncard = 2 * a := by
    rw [ncard_edgeSet_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_cycleGraph ha3]
  have he := ht ⟨2, ⊤⟩ (Set.mem_insert _ _)
  have hcyc := ht ⟨2 * a, SimpleGraph.cycleGraph (2 * a)⟩
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [ncard_edgeSet_top_fin_two, pow_one] at he; rw [hc_card] at hcyc
  exact ((quasirandom_seq_tfae G hp).out 3 1).mp
    (quasirandomP2_of_tendsto_edge_and_evenCycle hp ha he hcyc)

/-- The Chung–Graham–Wilson pair `{e, C₄}` is a forcing set. -/
theorem isForcingSet_edge_cycleFour :
    IsForcingSet {⟨2, ⊤⟩, ⟨4, SimpleGraph.cycleGraph 4⟩} :=
  isForcingSet_edge_evenCycle (a := 2) le_rfl

/-- Asymptotic upper bound on edge homomorphism density from an asymptotic upper bound on the even
cycle `C_{2a}` (`a ≥ 2`). -/
theorem eventually_homDensityFin_top_two_le_of_tendsto_cycleGraph_two_mul
    {G : GraphSeq} {a : ℕ} (ha : 2 ≤ a) {p : ℝ} (hp : 0 ≤ p)
    (hcyc : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) ≤
        p ^ (2 * a) + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ≤ p + ε := by
  intro ε hε
  have ha_pos : 0 < 2 * a := by omega
  let δ : ℝ := (p + ε) ^ (2 * a) - p ^ (2 * a)
  have hδ : 0 < δ := sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hp ha_pos.ne')
  filter_upwards [hcyc δ hδ] with n hn
  have hle_pow :
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ^ (2 * a) ≤
        (p + ε) ^ (2 * a) :=
    (homDensityFin_top_two_pow_le_cycleGraph_two_mul (G n) ha).trans
      (hn.trans_eq (by dsimp only [δ]; ring))
  by_contra! hgt
  linarith [pow_lt_pow_left₀ hgt (by linarith : 0 ≤ p + ε) ha_pos.ne']

/-- Squeezing lemma for edge homomorphism density: if `t(K₂, G_n) ≥ p - o(1)` and
`t(C_{2a}, G_n) ≤ p ^ (2 * a) + o(1)` for some `a ≥ 2` and `p ∈ (0, 1)`, then `t(K₂, G_n) → p`. -/
theorem tendsto_homDensityFin_top_two_of_le_and_cycleGraph_two_mul
    {G : GraphSeq} {a : ℕ} (ha : 2 ≤ a) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
    (hhigh_cyc : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * a)) (G n) ≤
        p ^ (2 * a) + ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      Filter.atTop (nhds p) := by
  have hhigh :=
    eventually_homDensityFin_top_two_le_of_tendsto_cycleGraph_two_mul ha hp.1.le hhigh_cyc
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlow (ε / 2) (by linarith), hhigh (ε / 2) (by linarith)] with n hl hh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2312_05969

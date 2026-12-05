module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.Quasirandom
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix

import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Non-Forcing Criteria and Finite Weighted Graph Models

This module formalizes the finite weighted graph model (`SymmWeightMatrix`, `symmWeightGraphon`,
`weightedHomDensity`, `weightedRootDensity`), the non-quasirandom sampling bridge
(`exists_graphSeq_tendsto_homDensity_and_not_isQuasirandom`), and Propositions 5.2 and 5.3
(`prop_forcing*`, `prop_non_forcing*`, `prop_path*`) from Nikola Spasić, "A note on forcing
triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 5: finite weighted graphs with loops, the sequential and
  weighted non-forcing criterion Proposition 5.2 (`\ref{prop:non-forcing}`), and the continuity
  path criterion Proposition 5.3 (`\ref{prop:path}`).

## Formalization Notes

None in the sections formalized by this module.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace Papers.arxiv_2312_05969

/-! ### 1. Finite Weighted Graphs with Loops and Non-Quasirandom Sampling -/

section WeightedGraphs

/-- A symmetric `[0, 1]`-valued weight matrix on `Fin n`, representing a finite weighted graph with
loops `(Fin n, w)`. -/
@[ext]
structure SymmWeightMatrix (n : ℕ) : Type where
  /-- The symmetric `[0, 1]`-valued entry function. -/
  toFun : Fin n → Fin n → unitInterval
  /-- Symmetry of the weight matrix. -/
  symm : ∀ i j : Fin n, toFun i j = toFun j i

/-- The graphon on `(Fin n, uniformOn Set.univ)` associated with a symmetric weight matrix `w`. -/
def symmWeightGraphon {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    TauCeti.DenseGraphLimits.Graphon (Fin n)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  TauCeti.DenseGraphLimits.Graphon.ofMatrix
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
    (fun i j ↦ (w.toFun i j : Set.Icc (0 : ℝ) 1)) w.symm

/-- Evaluation of `symmWeightGraphon` at matrix indices `(i, j)`. -/
@[simp]
theorem symmWeightGraphon_apply {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n) (i j : Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    symmWeightGraphon hn w i j = (w.toFun i j : ℝ) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  TauCeti.DenseGraphLimits.Graphon.ofMatrix_apply _ _ _ i j

/-- Weighted homomorphism density $t_{\mathfrak{G}}(F)$ of a finite simple graph `F` in the
weighted graph `(Fin n, w)`. -/
def weightedHomDensity {n : ℕ} (w : SymmWeightMatrix n) {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  (1 / (n : ℝ) ^ Fintype.card V) * ∑ φ : V → Fin n,
    ∏ e ∈ F.edgeFinset,
      Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
        fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e

/-- Definitional expansion of `weightedHomDensity`. -/
theorem weightedHomDensity_def {n : ℕ} (w : SymmWeightMatrix n) {V : Type*} [Fintype V]
    [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    weightedHomDensity w F = (1 / (n : ℝ) ^ Fintype.card V) * ∑ φ : V → Fin n,
      ∏ e ∈ F.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e := by
  dsimp only [weightedHomDensity]
  congr!

/-- The graphon homomorphism density of `symmWeightGraphon hn w` equals `weightedHomDensity w F`. -/
theorem homDensity_symmWeightGraphon_eq {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n)
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    TauCeti.DenseGraphLimits.homDensity F (symmWeightGraphon hn w) = weightedHomDensity w F := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : Measure (Fin n) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
  rw [TauCeti.DenseGraphLimits.homDensity_def, MeasureTheory.integral_fintype Integrable.of_finite]
  have hmass : ∀ φ : V → Fin n, (Measure.pi fun _ : V ↦ μ).real {φ} =
      1 / (n : ℝ) ^ Fintype.card V := by
    intro φ
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton]
    have hsing : ∀ v : V, μ {φ v} = (n : ENNReal)⁻¹ := fun v ↦ by
      simpa [μ, Fintype.card_fin] using
        Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin n)) (φ v)
    simp only [hsing, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, inv_pow]
  have hedge : ∀ (φ : V → Fin n) (e : Sym2 V),
      TauCeti.DenseGraphLimits.edgeFactor (symmWeightGraphon hn w) φ e =
        Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e := by
    intro φ e
    induction e using Sym2.ind with
    | _ u v =>
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk, symmWeightGraphon_apply]
      rfl
  rw [weightedHomDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [hmass φ, smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl fun e _ ↦ hedge φ e

/-- The normalized edge-root homomorphism density $f_w(F) = t_w(F)^{1/|E(F)|}$. -/
def weightedRootDensity {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n) {V : Type*} [Fintype V]
    (F : SimpleGraph V) : ℝ :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : DecidableRel F.Adj := Classical.decRel F.Adj
  (TauCeti.DenseGraphLimits.homDensity F (symmWeightGraphon hn w)) ^
    ((F.edgeSet.ncard : ℝ)⁻¹)

/-- Definitional expansion of `weightedRootDensity`. -/
theorem weightedRootDensity_def {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n) {V : Type*}
    [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    weightedRootDensity hn w F =
      (TauCeti.DenseGraphLimits.homDensity F (symmWeightGraphon hn w)) ^
        ((F.edgeSet.ncard : ℝ)⁻¹) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  dsimp only [weightedRootDensity]
  congr!

/-- Explicit formula for `weightedRootDensity` via `weightedHomDensity`. -/
theorem weightedRootDensity_eq_weightedHomDensity_rpow {n : ℕ} (hn : 0 < n)
    (w : SymmWeightMatrix n) {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    weightedRootDensity hn w F = (weightedHomDensity w F) ^ ((F.edgeSet.ncard : ℝ)⁻¹) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [weightedRootDensity_def hn w F, homDensity_symmWeightGraphon_eq]

/-- Graph isomorphism invariance of `weightedRootDensity`. -/
theorem Iso.weightedRootDensity_eq {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (e : F₁ ≃g F₂) :
    weightedRootDensity hn w F₁ = weightedRootDensity hn w F₂ := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [weightedRootDensity_def hn w F₁, weightedRootDensity_def hn w F₂, e.ncard_edgeSet_eq,
    TauCeti.DenseGraphLimits.homDensity_eq_of_iso e (symmWeightGraphon hn w)]

/-- For any symmetric weight matrix `w` and finite simple graph `F`, `f_w(F) ≤ 1`. -/
theorem weightedRootDensity_le_one {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n)
    {V : Type*} [Fintype V] (F : SimpleGraph V) :
    weightedRootDensity hn w F ≤ 1 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [weightedRootDensity_def hn w F]
  exact Real.rpow_le_one
    (TauCeti.DenseGraphLimits.homDensity_nonneg F (symmWeightGraphon hn w))
    (TauCeti.DenseGraphLimits.homDensity_le_one F (symmWeightGraphon hn w))
    (by positivity)

/-- If `f_w(F) < 1`, then `F` has at least one edge. -/
theorem pos_edgeSet_ncard_of_weightedRootDensity_lt_one {n : ℕ} {hn : 0 < n}
    {w : SymmWeightMatrix n} {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hlt : weightedRootDensity hn w F < 1) :
    0 < F.edgeSet.ncard := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra! h0
  have hm0 : F.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero h0
  rw [weightedRootDensity_def hn w F, hm0, Nat.cast_zero, inv_zero, Real.rpow_zero] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- Non-quasirandom sampling bridge: if `w` is a non-constant symmetric weight matrix on `Fin n`
(`0 < n`), then almost-sure sampling from `symmWeightGraphon hn w` produces a non-quasirandom
graph sequence `G : GraphSeq` whose finite homomorphism densities converge to
`homDensity F (symmWeightGraphon hn w)` for every finite simple graph `F`. -/
theorem exists_graphSeq_tendsto_homDensity_and_not_isQuasirandom {n : ℕ} (hn : 0 < n)
    (w : SymmWeightMatrix n)
    (hnc : ∃ i₁ j₁ i₂ j₂ : Fin n, (w.toFun i₁ j₁ : ℝ) ≠ (w.toFun i₂ j₂ : ℝ)) :
    ∃ G : GraphSeq, ¬ IsQuasirandom G ∧
      ∀ {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj],
        let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F (G k))
          Filter.atTop
          (nhds (TauCeti.DenseGraphLimits.homDensity F (symmWeightGraphon hn w))) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let W := symmWeightGraphon hn w
  obtain ⟨G₀, hG₀⟩ :=
    (TauCeti.DenseGraphLimits.tendsto_homDensityFin_infiniteSampleLaw_ae_forall W).exists
  let G : GraphSeq := fun k ↦ G₀.restrictFin k
  refine ⟨G, ?_, fun {V} _ F _ ↦ ?_⟩
  · intro hqr
    obtain ⟨p, hp, hpqr⟩ := (isQuasirandom_iff G).mp hqr
    let pI : unitInterval := ⟨p, Set.Ioo_subset_Icc_self hp⟩
    have he : TauCeti.DenseGraphLimits.homDensity (⊤ : SimpleGraph (Fin 2)) W = (pI : ℝ) := by
      have h1 := hpqr.tendsto_homDensityFin (⊤ : SimpleGraph (Fin 2))
      have h2 := hG₀ 2 (⊤ : SimpleGraph (Fin 2))
      have hncard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
      rw [hncard, pow_one] at h1
      exact tendsto_nhds_unique h2 h1
    have hc4 : TauCeti.DenseGraphLimits.homDensity (SimpleGraph.cycleGraph 4) W =
        (pI : ℝ) ^ 4 := by
      have h1 := hpqr.tendsto_homDensityFin (SimpleGraph.cycleGraph 4)
      have h2 := hG₀ 4 (SimpleGraph.cycleGraph 4)
      have hncard : (SimpleGraph.cycleGraph 4).edgeSet.ncard = 4 := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
      rw [hncard] at h1
      exact tendsto_nhds_unique h2 h1
    open TauCeti.DenseGraphLimits in
    have hae :=
      (isRegularOf_and_ae_eq_const_of_homDensity_top_two_and_cycleGraph_four W pI he hc4).2
    have hpoint : ∀ i j : Fin n, (w.toFun i j : ℝ) = p := by
      intro i j
      let μ : Measure (Fin n) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
      have hμi : μ {i} ≠ 0 := by
        rw [show μ {i} = (n : ENNReal)⁻¹ by
          simpa [μ, Fintype.card_fin] using
            Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin n)) i]
        simp
      have hμj : μ {j} ≠ 0 := by
        rw [show μ {j} = (n : ENNReal)⁻¹ by
          simpa [μ, Fintype.card_fin] using
            Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin n)) j]
        simp
      have hprod_ne : (μ.prod μ) {(i, j)} ≠ 0 := by
        rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod]
        exact mul_ne_zero hμi hμj
      by_contra hne
      have hnull : (μ.prod μ) {q : Fin n × Fin n | W q.1 q.2 ≠ (pI : ℝ)} = 0 :=
        MeasureTheory.ae_iff.mp hae
      have hmem : (i, j) ∈ {q : Fin n × Fin n | W q.1 q.2 ≠ (pI : ℝ)} := by
        simpa [W, symmWeightGraphon_apply] using hne
      exact hprod_ne (le_antisymm
        ((MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hmem)).trans hnull.le)
        bot_le)
    obtain ⟨i₁, j₁, i₂, j₂, hdiff⟩ := hnc
    exact hdiff ((hpoint i₁ j₁).trans (hpoint i₂ j₂).symm)
  · let e := toSkeletalGraphIso F
    have hskel := hG₀ (toSkeletalGraph F).1 (toSkeletalGraph F).2
    have hfin : (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin (toSkeletalGraph F).2 (G k)) =
        fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F (G k) :=
      funext fun k ↦ Iso.homDensityFin_left_eq e (G k)
    rw [hfin, ← TauCeti.DenseGraphLimits.homDensity_eq_of_iso e W] at hskel
    exact hskel

end WeightedGraphs

/-! ### 2. Non-Forcing Criteria and Continuity along Paths (Propositions 5.2 and 5.3) -/

section NonForcingCriteria

/-- Equivalence between non-forcing of `{SimpleGraph.toFinGraphIso F₁,
SimpleGraph.toFinGraphIso F₂}` and non-forcing of `{S₁, S₂}` across all isomorphic
`SkeletalGraph` representatives. -/
theorem not_isForcingIsoSet_pair_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂) :
    ¬ IsForcingIsoSet {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂} ↔
      ∀ {S₁ S₂ : SkeletalGraph}, Nonempty (S₁.2 ≃g F₁) → Nonempty (S₂.2 ≃g F₂) →
        ¬ IsForcingSet {S₁, S₂} := by
  let : Fintype V₁ := Fintype.ofFinite V₁
  let : Fintype V₂ := Fintype.ofFinite V₂
  have himg : ∀ {S₁ S₂ : SkeletalGraph}, Nonempty (S₁.2 ≃g F₁) → Nonempty (S₂.2 ≃g F₂) →
      SimpleGraph.FinGraphIso.mk '' ({S₁, S₂} : Set SkeletalGraph) =
        {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂} := by
    intro S₁ S₂ ⟨e₁⟩ ⟨e₂⟩
    have h₁ : SimpleGraph.FinGraphIso.mk S₁ = SimpleGraph.toFinGraphIso F₁ := by
      rw [← mk_toSkeletalGraph_eq_toFinGraphIso F₁, SimpleGraph.mk_eq_mk_finGraphIso_iff]
      exact ⟨e₁.trans (toSkeletalGraphIso F₁).symm⟩
    have h₂ : SimpleGraph.FinGraphIso.mk S₂ = SimpleGraph.toFinGraphIso F₂ := by
      rw [← mk_toSkeletalGraph_eq_toFinGraphIso F₂, SimpleGraph.mk_eq_mk_finGraphIso_iff]
      exact ⟨e₂.trans (toSkeletalGraphIso F₂).symm⟩
    rw [Set.image_pair, h₁, h₂]
  refine ⟨fun h S₁ S₂ h₁ h₂ hf ↦ h ?_, fun h hf ↦ ?_⟩
  · rwa [← himg h₁ h₂, isForcingIsoSet_image_mk_iff]
  · refine h ⟨toSkeletalGraphIso F₁⟩ ⟨toSkeletalGraphIso F₂⟩ ?_
    rwa [← isForcingIsoSet_image_mk_iff, himg ⟨toSkeletalGraphIso F₁⟩ ⟨toSkeletalGraphIso F₂⟩]

/-- **Proposition 5.2 (`prop:non-forcing`)**, direct positive direction (sequential form): if
`{S₁, S₂}` is forcing and `t(Fᵢ, G_k) → p ^ |E(Fᵢ)|` for some `p ∈ (0, 1)` and `i = 1, 2`, then
`G` is quasirandom with density `p`. -/
theorem prop_forcing_of_graphSeq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {G : GraphSeq}
    (ht₁ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₁ (G k))
      Filter.atTop (nhds (p ^ F₁.edgeSet.ncard)))
    (ht₂ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₂ (G k))
      Filter.atTop (nhds (p ^ F₂.edgeSet.ncard)))
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂)
    (hforc : IsForcingSet {S₁, S₂}) :
    IsQuasirandomWith G p := by
  refine (isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith {S₁, S₂}).mp hforc G p hp ?_
  intro H hH
  rcases hH with rfl | rfl
  · have heq : (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin H.2 (G k)) =
        fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₁ (G k) :=
      funext fun k ↦ Iso.homDensityFin_left_eq e₁ (G k)
    rwa [heq, e₁.ncard_edgeSet_eq]
  · have heq : (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin H.2 (G k)) =
        fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₂ (G k) :=
      funext fun k ↦ Iso.homDensityFin_left_eq e₂ (G k)
    rwa [heq, e₂.ncard_edgeSet_eq]

/-- Isomorphism-class version of `prop_forcing_of_graphSeq`. -/
theorem prop_forcing_iso_of_graphSeq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {G : GraphSeq}
    (ht₁ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₁ (G k))
      Filter.atTop (nhds (p ^ F₁.edgeSet.ncard)))
    (ht₂ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₂ (G k))
      Filter.atTop (nhds (p ^ F₂.edgeSet.ncard)))
    (hforc : IsForcingIsoSet {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂}) :
    IsQuasirandomWith G p := by
  have hforc' : IsForcingSet {toSkeletalGraph F₁, toSkeletalGraph F₂} := by
    rw [← isForcingIsoSet_image_mk_iff, Set.image_pair,
      mk_toSkeletalGraph_eq_toFinGraphIso, mk_toSkeletalGraph_eq_toFinGraphIso]
    exact hforc
  exact prop_forcing_of_graphSeq hp ht₁ ht₂
    (toSkeletalGraphIso F₁) (toSkeletalGraphIso F₂) hforc'

/-- **Proposition 5.2 (`prop:non-forcing`)**, sequential form: if a non-quasirandom sequence `G`
satisfies `t(Fᵢ, G_k) → p ^ |E(Fᵢ)|` for some `p ∈ (0, 1)` and `i = 1, 2`, then `{F₁, F₂}` is not
forcing. -/
theorem prop_non_forcing_of_graphSeq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {G : GraphSeq} (hG : ¬ IsQuasirandom G)
    (ht₁ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₁ (G k))
      Filter.atTop (nhds (p ^ F₁.edgeSet.ncard)))
    (ht₂ : Filter.Tendsto (fun k ↦ TauCeti.DenseGraphLimits.homDensityFin F₂ (G k))
      Filter.atTop (nhds (p ^ F₂.edgeSet.ncard)))
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂) :
    ¬ IsForcingSet {S₁, S₂} :=
  fun hforc ↦
    hG ((isQuasirandom_iff G).mpr ⟨p, hp, prop_forcing_of_graphSeq hp ht₁ ht₂ e₁ e₂ hforc⟩)

/-- **Proposition 5.2 (`prop:non-forcing`)**, weighted-graph form: if a non-constant symmetric
weight matrix `w` on `Fin n` (`0 < n`) gives `f_w(F₁) = f_w(F₂) = p ∈ (0, 1)` for graphs
`F₁, F₂`, then `{F₁, F₂}` is not forcing. -/
theorem prop_non_forcing_of_weight {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n)
    (hnc : ∃ i₁ j₁ i₂ j₂ : Fin n, (w.toFun i₁ j₁ : ℝ) ≠ (w.toFun i₂ j₂ : ℝ))
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf₁ : weightedRootDensity hn w F₁ = p)
    (hf₂ : weightedRootDensity hn w F₂ = p)
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂) :
    ¬ IsForcingSet {S₁, S₂} := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hm₁ : 0 < F₁.edgeSet.ncard :=
    pos_edgeSet_ncard_of_weightedRootDensity_lt_one (hf₁ ▸ hp.2)
  have hm₂ : 0 < F₂.edgeSet.ncard :=
    pos_edgeSet_ncard_of_weightedRootDensity_lt_one (hf₂ ▸ hp.2)
  obtain ⟨G, hG, ht⟩ := exists_graphSeq_tendsto_homDensity_and_not_isQuasirandom hn w hnc
  have ht₁ := ht S₁.2
  have ht₂ := ht S₂.2
  have hm₁' : 0 < S₁.2.edgeSet.ncard := e₁.ncard_edgeSet_eq ▸ hm₁
  have hm₂' : 0 < S₂.2.edgeSet.ncard := e₂.ncard_edgeSet_eq ▸ hm₂
  have hd₁ : TauCeti.DenseGraphLimits.homDensity S₁.2 (symmWeightGraphon hn w) =
      p ^ S₁.2.edgeSet.ncard := by
    have hnn := TauCeti.DenseGraphLimits.homDensity_nonneg S₁.2 (symmWeightGraphon hn w)
    rw [← hf₁, ← Iso.weightedRootDensity_eq hn w e₁, weightedRootDensity_def hn w S₁.2]
    exact (Real.rpow_inv_natCast_pow hnn hm₁'.ne').symm
  have hd₂ : TauCeti.DenseGraphLimits.homDensity S₂.2 (symmWeightGraphon hn w) =
      p ^ S₂.2.edgeSet.ncard := by
    have hnn := TauCeti.DenseGraphLimits.homDensity_nonneg S₂.2 (symmWeightGraphon hn w)
    rw [← hf₂, ← Iso.weightedRootDensity_eq hn w e₂, weightedRootDensity_def hn w S₂.2]
    exact (Real.rpow_inv_natCast_pow hnn hm₂'.ne').symm
  rw [hd₁] at ht₁
  rw [hd₂] at ht₂
  exact prop_non_forcing_of_graphSeq hp hG ht₁ ht₂ SimpleGraph.Iso.refl SimpleGraph.Iso.refl

/-- Isomorphism-class version of `prop_non_forcing_of_weight`. -/
theorem prop_non_forcing_iso_of_weight {n : ℕ} (hn : 0 < n) (w : SymmWeightMatrix n)
    (hnc : ∃ i₁ j₁ i₂ j₂ : Fin n, (w.toFun i₁ j₁ : ℝ) ≠ (w.toFun i₂ j₂ : ℝ))
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hf₁ : weightedRootDensity hn w F₁ = p)
    (hf₂ : weightedRootDensity hn w F₂ = p) :
    ¬ IsForcingIsoSet {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂} :=
  (not_isForcingIsoSet_pair_iff F₁ F₂).mpr fun ⟨e₁⟩ ⟨e₂⟩ ↦
    prop_non_forcing_of_weight hn w hnc hp hf₁ hf₂ e₁ e₂

/-- Continuity on a set `s` of `t ↦ weightedHomDensity (γ t) F` whenever all matrix entries of `γ`
are continuous on `s`. -/
theorem continuousOn_weightedHomDensity {X : Type*} [TopologicalSpace X] {s : Set X}
    {n : ℕ} (γ : X → SymmWeightMatrix n)
    (hγ : ∀ i j : Fin n, ContinuousOn (fun t ↦ ((γ t).toFun i j : ℝ)) s)
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    ContinuousOn (fun t ↦ weightedHomDensity (γ t) F) s := by
  classical
  simp_rw [weightedHomDensity_def]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun φ _ ↦ ?_)
  refine continuousOn_finsetProd _ fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact hγ (φ u) (φ v)

/-- Continuity of `t ↦ weightedHomDensity (γ t) F` when all entries of `γ` are continuous. -/
theorem continuous_weightedHomDensity {X : Type*} [TopologicalSpace X]
    {n : ℕ} (γ : X → SymmWeightMatrix n)
    (hγ : ∀ i j : Fin n, Continuous (fun t ↦ ((γ t).toFun i j : ℝ)))
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    Continuous (fun t ↦ weightedHomDensity (γ t) F) := by
  rw [← continuousOn_univ]
  exact continuousOn_weightedHomDensity γ (fun i j ↦ (hγ i j).continuousOn) F

/-- Continuity on a set `s` of `t ↦ weightedRootDensity hn (γ t) F` whenever all matrix entries of
`γ` are continuous on `s`. -/
theorem continuousOn_weightedRootDensity {X : Type*} [TopologicalSpace X] {s : Set X}
    {n : ℕ} (hn : 0 < n) (γ : X → SymmWeightMatrix n)
    (hγ : ∀ i j : Fin n, ContinuousOn (fun t ↦ ((γ t).toFun i j : ℝ)) s)
    {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ContinuousOn (fun t ↦ weightedRootDensity hn (γ t) F) s := by
  classical
  have heq : (fun t ↦ weightedRootDensity hn (γ t) F) =
      fun t ↦ (weightedHomDensity (γ t) F) ^ ((F.edgeSet.ncard : ℝ)⁻¹) :=
    funext fun t ↦ weightedRootDensity_eq_weightedHomDensity_rpow hn (γ t) F
  rw [heq]
  exact (Real.continuous_rpow_const (by positivity)).comp_continuousOn
    (continuousOn_weightedHomDensity γ hγ F)

/-- Continuity of `t ↦ weightedRootDensity hn (γ t) F` when all entries of `γ` are continuous. -/
theorem continuous_weightedRootDensity {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) (γ : X → SymmWeightMatrix n)
    (hγ : ∀ i j : Fin n, Continuous (fun t ↦ ((γ t).toFun i j : ℝ)))
    {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Continuous (fun t ↦ weightedRootDensity hn (γ t) F) := by
  rw [← continuousOn_univ]
  exact continuousOn_weightedRootDensity hn γ (fun i j ↦ (hγ i j).continuousOn) F

/-- **Proposition 5.3 (`prop:path`)**, general path statement: any continuous path
`γ : [0, 1] → SymmWeightMatrix n` from `w₁` to `w₂` with `f_{w₁}(F₁) < f_{w₁}(F₂)` and
`f_{w₂}(F₁) > f_{w₂}(F₂)` contains an intermediate `t ∈ (0, 1)` where
`f_{γ t}(F₁) = f_{γ t}(F₂)`. -/
theorem prop_path_of_continuousOn {n : ℕ} (hn : 0 < n) (γ : ℝ → SymmWeightMatrix n)
    (hγ : ∀ i j : Fin n, ContinuousOn (fun t ↦ ((γ t).toFun i j : ℝ)) (Set.Icc 0 1))
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (hlt : weightedRootDensity hn (γ 0) F₁ < weightedRootDensity hn (γ 0) F₂)
    (hgt : weightedRootDensity hn (γ 1) F₂ < weightedRootDensity hn (γ 1) F₁) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      weightedRootDensity hn (γ t) F₁ = weightedRootDensity hn (γ t) F₂ := by
  let g : ℝ → ℝ := fun t ↦ weightedRootDensity hn (γ t) F₁ - weightedRootDensity hn (γ t) F₂
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_weightedRootDensity hn γ hγ F₁).sub
      (continuousOn_weightedRootDensity hn γ hγ F₂)
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g 1) := ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  obtain ⟨t, ht, hgt0⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hg_cont hmem
  exact ⟨t, ht, sub_eq_zero.mp hgt0⟩

/-- **Proposition 5.3 (`prop:path`)**, endpoint-parameterized continuous path form: any continuous
path `γ : [0, 1] → SymmWeightMatrix n` with `γ 0 = w₁` and `γ 1 = w₂` where
`f_{w₁}(F₁) < f_{w₁}(F₂)` and `f_{w₂}(F₂) < f_{w₂}(F₁)` passes through some `t ∈ (0, 1)` where
`f_{γ t}(F₁) = f_{γ t}(F₂)`. -/
theorem prop_path_mem_Ioo {n : ℕ} (hn : 0 < n) (w₁ w₂ : SymmWeightMatrix n)
    (γ : ℝ → SymmWeightMatrix n) (hγ0 : γ 0 = w₁) (hγ1 : γ 1 = w₂)
    (hγ : ∀ i j : Fin n, ContinuousOn (fun t ↦ ((γ t).toFun i j : ℝ)) (Set.Icc 0 1))
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (hlt : weightedRootDensity hn w₁ F₁ < weightedRootDensity hn w₁ F₂)
    (hgt : weightedRootDensity hn w₂ F₂ < weightedRootDensity hn w₂ F₁) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      weightedRootDensity hn (γ t) F₁ = weightedRootDensity hn (γ t) F₂ :=
  prop_path_of_continuousOn hn γ hγ F₁ F₂ (hγ0.symm ▸ hlt) (hγ1.symm ▸ hgt)

private def pathCoeffLeft (t : ℝ) : ℝ := max 0 (1 - 2 * max 0 (min 1 t))

private def pathCoeffRight (t : ℝ) : ℝ := max 0 (2 * max 0 (min 1 t) - 1)

private def pathCoeffMid (t : ℝ) : ℝ := 1 - pathCoeffLeft t - pathCoeffRight t

private lemma pathCoeffLeft_nonneg (t : ℝ) : 0 ≤ pathCoeffLeft t := le_max_left _ _

private lemma pathCoeffRight_nonneg (t : ℝ) : 0 ≤ pathCoeffRight t := le_max_left _ _

private lemma pathCoeffMid_nonneg (t : ℝ) : 0 ≤ pathCoeffMid t := by
  dsimp only [pathCoeffMid, pathCoeffLeft, pathCoeffRight]
  set u := max 0 (min 1 t)
  rcases le_or_gt u (1 / 2 : ℝ) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith [le_max_left (0 : ℝ) (min 1 t)]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith [max_le (zero_le_one : (0 : ℝ) ≤ 1) (min_le_left (1 : ℝ) t)]

private lemma pathCoeff_sum_eq_one (t : ℝ) :
    pathCoeffLeft t + pathCoeffRight t + pathCoeffMid t = 1 := by
  dsimp only [pathCoeffMid]; ring

private noncomputable def twoSegPathMatrix {n : ℕ} (w₁ u w₂ : SymmWeightMatrix n) (t : ℝ) :
    SymmWeightMatrix n where
  toFun i j :=
    ⟨pathCoeffLeft t * (w₁.toFun i j : ℝ) + pathCoeffRight t * (w₂.toFun i j : ℝ) +
        pathCoeffMid t * (u.toFun i j : ℝ),
      ⟨by
        have hL := pathCoeffLeft_nonneg t
        have hR := pathCoeffRight_nonneg t
        have hM := pathCoeffMid_nonneg t
        nlinarith [(w₁.toFun i j).2.1, (w₂.toFun i j).2.1, (u.toFun i j).2.1],
      by
        have hL := pathCoeffLeft_nonneg t
        have hR := pathCoeffRight_nonneg t
        have hM := pathCoeffMid_nonneg t
        have hsum := pathCoeff_sum_eq_one t
        nlinarith [(w₁.toFun i j).2.2, (w₂.toFun i j).2.2, (u.toFun i j).2.2]⟩⟩
  symm i j := by
    ext
    simp only [w₁.symm i j, w₂.symm i j, u.symm i j]

private lemma twoSegPathMatrix_zero {n : ℕ} (w₁ u w₂ : SymmWeightMatrix n) :
    twoSegPathMatrix w₁ u w₂ 0 = w₁ := by
  ext i j
  simp [twoSegPathMatrix, pathCoeffLeft, pathCoeffRight, pathCoeffMid]

private lemma twoSegPathMatrix_one {n : ℕ} (w₁ u w₂ : SymmWeightMatrix n) :
    twoSegPathMatrix w₁ u w₂ 1 = w₂ := by
  ext i j
  simp [twoSegPathMatrix, pathCoeffLeft, pathCoeffRight, pathCoeffMid]
  norm_num

private lemma continuous_twoSegPathMatrix {n : ℕ} (w₁ u w₂ : SymmWeightMatrix n) (i j : Fin n) :
    Continuous (fun t ↦ ((twoSegPathMatrix w₁ u w₂ t).toFun i j : ℝ)) := by
  unfold twoSegPathMatrix pathCoeffMid pathCoeffLeft pathCoeffRight
  fun_prop

private lemma weightedHomDensity_pos_lt_one_of_entries_mem_Ioo {n : ℕ} (hn : 0 < n)
    (w : SymmWeightMatrix n) (hw : ∀ i j : Fin n, (w.toFun i j : ℝ) ∈ Set.Ioo 0 1)
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (hm : 0 < F.edgeSet.ncard) :
    weightedHomDensity w F ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have hcardE : 0 < F.edgeFinset.card := by
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hcardE
  have : Nonempty V := ⟨e₀.out.1⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hterm : ∀ φ : V → Fin n,
      (∏ e ∈ F.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro φ
    constructor
    · refine Finset.prod_pos fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).1
    · rw [← Finset.mul_prod_erase F.edgeFinset _ he₀]
      have h0 : Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e₀ < 1 := by
        induction e₀ using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).2
      have h0pos : 0 < Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e₀ := by
        induction e₀ using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).1
      have hrest_le : ∏ e ∈ F.edgeFinset.erase e₀,
          Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
            fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e ≤ 1 :=
        Finset.prod_le_one₀
          (fun e _ ↦ by induction e using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).1.le)
          (fun e _ ↦ by induction e using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).2.le)
      have hrest_nn : 0 ≤ ∏ e ∈ F.edgeFinset.erase e₀,
          Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
            fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e :=
        Finset.prod_nonneg fun e _ ↦ by
          induction e using Sym2.ind with | _ u v => exact (hw (φ u) (φ v)).1.le
      nlinarith
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ Fintype.card V := by positivity
  rw [weightedHomDensity_def]
  constructor
  · refine mul_pos (one_div_pos.mpr hden_pos) ?_
    exact Finset.sum_pos (fun φ _ ↦ (hterm φ).1) Finset.univ_nonempty
  · have hsum_lt : (∑ φ : V → Fin n,
        ∏ e ∈ F.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
            fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e) <
        (n : ℝ) ^ Fintype.card V := by
      have hlt_card : (∑ φ : V → Fin n,
          ∏ e ∈ F.edgeFinset,
            Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
              fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩ e) <
          ∑ _φ : V → Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun φ _ ↦ (hterm φ).2.le)
          ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _, (hterm _).2⟩
      simpa [Finset.sum_const, Fintype.card_fun, Fintype.card_fin] using hlt_card
    rw [one_div, inv_mul_lt_iff₀ hden_pos]
    simpa using hsum_lt

private noncomputable def basisMatrix0 (n : ℕ) : SymmWeightMatrix n where
  toFun i j := if i.val = 0 ∧ j.val = 0 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  symm i j := by simp only [and_comm]

private noncomputable def basisMatrix1 (n : ℕ) : SymmWeightMatrix n where
  toFun i j :=
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
    then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  symm i j := by simp only [or_comm, and_comm]

private noncomputable def basisMatrix2 (n : ℕ) : SymmWeightMatrix n where
  toFun i j := if i.val = 1 ∧ j.val = 1 then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  symm i j := by simp only [and_comm]

/-- **Proposition 5.3 (`prop:path`)**, existence of a non-constant balanced weight matrix:
for `2 ≤ n` and graphs `F₁, F₂` satisfying `f_{w₁}(F₁) < f_{w₁}(F₂)` and
`f_{w₂}(F₁) > f_{w₂}(F₂)`, there exists a non-constant symmetric weight matrix `w` on `Fin n` with
`f_w(F₁) = f_w(F₂) ∈ (0, 1)`. -/
theorem prop_path_exists_weight {n : ℕ} (hn2 : 2 ≤ n)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (w₁ w₂ : SymmWeightMatrix n)
    (hlt : weightedRootDensity (by omega) w₁ F₁ < weightedRootDensity (by omega) w₁ F₂)
    (hgt : weightedRootDensity (by omega) w₂ F₂ < weightedRootDensity (by omega) w₂ F₁) :
    ∃ w : SymmWeightMatrix n,
      (∃ i₁ j₁ i₂ j₂ : Fin n, (w.toFun i₁ j₁ : ℝ) ≠ (w.toFun i₂ j₂ : ℝ)) ∧
      ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        weightedRootDensity (by omega) w F₁ = p ∧ weightedRootDensity (by omega) w F₂ = p := by
  classical
  have hm₁ : 0 < F₁.edgeSet.ncard :=
    pos_edgeSet_ncard_of_weightedRootDensity_lt_one
      (hlt.trans_le (weightedRootDensity_le_one (by omega) w₁ F₂))
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let coord : SymmWeightMatrix n → ℝ × ℝ := fun w ↦
    ((w.toFun i₀ i₀ : ℝ) - (w.toFun i₀ i₁ : ℝ), (w.toFun i₀ i₀ : ℝ) - (w.toFun i₁ i₁ : ℝ))
  have hex_u : ∃ u : SymmWeightMatrix n,
      (∀ i j : Fin n, (u.toFun i j : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
      coord u ≠ (0, 0) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - s) * (coord w₁).1 + s * (coord u).1,
          (1 - s) * (coord w₁).2 + s * (coord u).2) ≠ (0, 0)) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - s) * (coord w₂).1 + s * (coord u).1,
          (1 - s) * (coord w₂).2 + s * (coord u).2) ≠ (0, 0)) := by
    have hc0 : coord (basisMatrix0 n) = (1 / 2, 1 / 2) := by
      simp [coord, basisMatrix0, i₀, i₁]; norm_num
    have hc1 : coord (basisMatrix1 n) = (-1 / 2, 0) := by
      simp [coord, basisMatrix1, i₀, i₁]; norm_num
    have hc2 : coord (basisMatrix2 n) = (0, -1 / 2) := by
      simp [coord, basisMatrix2, i₀, i₁]; norm_num
    have hu0_mem : ∀ i j : Fin n,
        ((basisMatrix0 n).toFun i j : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) :=
      fun i j ↦ by dsimp only [basisMatrix0]; split_ifs <;> norm_num
    have hu1_mem : ∀ i j : Fin n,
        ((basisMatrix1 n).toFun i j : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) :=
      fun i j ↦ by dsimp only [basisMatrix1]; split_ifs <;> norm_num
    have hu2_mem : ∀ i j : Fin n,
        ((basisMatrix2 n).toFun i j : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) :=
      fun i j ↦ by dsimp only [basisMatrix2]; split_ifs <;> norm_num
    have hbad0 : ∀ w : SymmWeightMatrix n,
        (∃ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s) * (coord w).1 + s * (coord (basisMatrix0 n)).1,
            (1 - s) * (coord w).2 + s * (coord (basisMatrix0 n)).2) = (0, 0)) →
        (coord w).1 < 0 ∧ (coord w).2 < 0 := by
      rintro w ⟨s, hs, heq⟩; rw [hc0] at heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hbad1 : ∀ w : SymmWeightMatrix n,
        (∃ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s) * (coord w).1 + s * (coord (basisMatrix1 n)).1,
            (1 - s) * (coord w).2 + s * (coord (basisMatrix1 n)).2) = (0, 0)) →
        0 < (coord w).1 ∧ (coord w).2 = 0 := by
      rintro w ⟨s, hs, heq⟩; rw [hc1] at heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      have h2' : (1 - s) * (coord w).2 = 0 := by linarith
      exact ⟨by nlinarith [hs.1, hs.2], (mul_eq_zero.mp h2').resolve_left (by linarith [hs.2])⟩
    have hbad2 : ∀ w : SymmWeightMatrix n,
        (∃ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s) * (coord w).1 + s * (coord (basisMatrix2 n)).1,
            (1 - s) * (coord w).2 + s * (coord (basisMatrix2 n)).2) = (0, 0)) →
        (coord w).1 = 0 ∧ 0 < (coord w).2 := by
      rintro w ⟨s, hs, heq⟩; rw [hc2] at heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      have h1' : (1 - s) * (coord w).1 = 0 := by linarith
      exact ⟨(mul_eq_zero.mp h1').resolve_left (by linarith [hs.2]), by nlinarith [hs.1, hs.2]⟩
    by_cases h0 : (∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s) * (coord w₁).1 + s * (coord (basisMatrix0 n)).1,
            (1 - s) * (coord w₁).2 + s * (coord (basisMatrix0 n)).2) ≠ (0, 0)) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((1 - s) * (coord w₂).1 + s * (coord (basisMatrix0 n)).1,
            (1 - s) * (coord w₂).2 + s * (coord (basisMatrix0 n)).2) ≠ (0, 0))
    · exact ⟨basisMatrix0 n, hu0_mem, by rw [hc0]; norm_num, h0.1, h0.2⟩
    · by_cases h1 : (∀ s ∈ Set.Ioo (0 : ℝ) 1,
            ((1 - s) * (coord w₁).1 + s * (coord (basisMatrix1 n)).1,
              (1 - s) * (coord w₁).2 + s * (coord (basisMatrix1 n)).2) ≠ (0, 0)) ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) 1,
            ((1 - s) * (coord w₂).1 + s * (coord (basisMatrix1 n)).1,
              (1 - s) * (coord w₂).2 + s * (coord (basisMatrix1 n)).2) ≠ (0, 0))
      · exact ⟨basisMatrix1 n, hu1_mem, by rw [hc1]; norm_num, h1.1, h1.2⟩
      · rw [not_and_or] at h0 h1
        push Not at h0 h1
        refine ⟨basisMatrix2 n, hu2_mem, by rw [hc2]; norm_num, ?_, ?_⟩
        · intro s hs heq
          rcases h0 with ⟨s₀, hs₀, heq₀⟩ | ⟨s₀, hs₀, heq₀⟩ <;>
            rcases h1 with ⟨s₁, hs₁, heq₁⟩ | ⟨s₁, hs₁, heq₁⟩
          · linarith [hbad0 w₁ ⟨s₀, hs₀, heq₀⟩, hbad1 w₁ ⟨s₁, hs₁, heq₁⟩]
          · linarith [hbad0 w₁ ⟨s₀, hs₀, heq₀⟩, hbad2 w₁ ⟨s, hs, heq⟩]
          · linarith [hbad1 w₁ ⟨s₁, hs₁, heq₁⟩, hbad2 w₁ ⟨s, hs, heq⟩]
          · linarith [hbad0 w₂ ⟨s₀, hs₀, heq₀⟩, hbad1 w₂ ⟨s₁, hs₁, heq₁⟩]
        · intro s hs heq
          rcases h0 with ⟨s₀, hs₀, heq₀⟩ | ⟨s₀, hs₀, heq₀⟩ <;>
            rcases h1 with ⟨s₁, hs₁, heq₁⟩ | ⟨s₁, hs₁, heq₁⟩
          · linarith [hbad0 w₁ ⟨s₀, hs₀, heq₀⟩, hbad1 w₁ ⟨s₁, hs₁, heq₁⟩]
          · linarith [hbad1 w₂ ⟨s₁, hs₁, heq₁⟩, hbad2 w₂ ⟨s, hs, heq⟩]
          · linarith [hbad0 w₂ ⟨s₀, hs₀, heq₀⟩, hbad2 w₂ ⟨s, hs, heq⟩]
          · linarith [hbad0 w₂ ⟨s₀, hs₀, heq₀⟩, hbad1 w₂ ⟨s₁, hs₁, heq₁⟩]
  obtain ⟨u, hu_mem, hcu, hu1, hu2⟩ := hex_u
  let γ := twoSegPathMatrix w₁ u w₂
  have hγ_cont : ∀ i j : Fin n, ContinuousOn (fun t ↦ ((γ t).toFun i j : ℝ)) (Set.Icc 0 1) :=
    fun i j ↦ (continuous_twoSegPathMatrix w₁ u w₂ i j).continuousOn
  obtain ⟨t, ht, hfeq⟩ := prop_path_mem_Ioo (by omega) w₁ w₂ γ
    (twoSegPathMatrix_zero w₁ u w₂) (twoSegPathMatrix_one w₁ u w₂) hγ_cont F₁ F₂ hlt hgt
  let w := γ t
  have hw_nc : ∃ a b c d : Fin n, (w.toFun a b : ℝ) ≠ (w.toFun c d : ℝ) := by
    have hcoord_ne : coord w ≠ (0, 0) := by
      have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
      rcases le_or_gt t (1 / 2 : ℝ) with ht_le | ht_gt
      · have hL : pathCoeffLeft t = 1 - 2 * t := by
          dsimp only [pathCoeffLeft]
          rw [min_eq_right ht1.le, max_eq_right ht0.le, max_eq_right (by linarith)]
        have hR : pathCoeffRight t = 0 := by
          dsimp only [pathCoeffRight]
          rw [min_eq_right ht1.le, max_eq_right ht0.le, max_eq_left (by linarith)]
        have hM : pathCoeffMid t = 2 * t := by dsimp only [pathCoeffMid]; linarith
        have hcw : coord w = ((1 - 2 * t) * (coord w₁).1 + (2 * t) * (coord u).1,
            (1 - 2 * t) * (coord w₁).2 + (2 * t) * (coord u).2) := by
          dsimp only [coord, w, γ, twoSegPathMatrix]
          rw [hL, hR, hM]
          ext <;> ring
        rw [hcw]
        rcases lt_or_eq_of_le ht_le with ht_lt | rfl
        · exact hu1 (2 * t) ⟨by linarith, by linarith⟩
        · simpa using hcu
      · have hL : pathCoeffLeft t = 0 := by
          dsimp only [pathCoeffLeft]
          rw [min_eq_right ht1.le, max_eq_right ht0.le, max_eq_left (by linarith)]
        have hR : pathCoeffRight t = 2 * t - 1 := by
          dsimp only [pathCoeffRight]
          rw [min_eq_right ht1.le, max_eq_right ht0.le, max_eq_right (by linarith)]
        have hM : pathCoeffMid t = 2 - 2 * t := by dsimp only [pathCoeffMid]; linarith
        have hcw : coord w = ((1 - (2 - 2 * t)) * (coord w₂).1 + (2 - 2 * t) * (coord u).1,
            (1 - (2 - 2 * t)) * (coord w₂).2 + (2 - 2 * t) * (coord u).2) := by
          dsimp only [coord, w, γ, twoSegPathMatrix]
          rw [hL, hR, hM]
          ext <;> ring
        rw [hcw]
        exact hu2 (2 - 2 * t) ⟨by linarith, by linarith⟩
    by_contra! hconst
    apply hcoord_ne
    have h1 := hconst i₀ i₀ i₀ i₁
    have h2 := hconst i₀ i₀ i₁ i₁
    ext <;> dsimp only [coord] <;> linarith
  have hw_Ioo : ∀ i j : Fin n, (w.toFun i j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i j
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    have hM_pos : 0 < pathCoeffMid t := by
      dsimp only [pathCoeffMid, pathCoeffLeft, pathCoeffRight]
      set u0 := max 0 (min 1 t)
      have hu0 : u0 = t := by
        dsimp only [u0]; rw [min_eq_right ht1.le, max_eq_right ht0.le]
      rw [hu0]
      rcases le_or_gt t (1 / 2 : ℝ) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
    have hL := pathCoeffLeft_nonneg t
    have hR := pathCoeffRight_nonneg t
    have hsum := pathCoeff_sum_eq_one t
    have hu := hu_mem i j
    dsimp only [w, γ, twoSegPathMatrix]
    exact ⟨by nlinarith [(w₁.toFun i j).2.1, (w₂.toFun i j).2.1, hu.1],
      by nlinarith [(w₁.toFun i j).2.2, (w₂.toFun i j).2.2, hu.2]⟩
  have hp_Ioo : weightedRootDensity (by omega) w F₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [weightedRootDensity_eq_weightedHomDensity_rpow (by omega) w F₁]
    have hhom := weightedHomDensity_pos_lt_one_of_entries_mem_Ioo (by omega) w hw_Ioo F₁ hm₁
    have hexp : (0 : ℝ) < (F₁.edgeSet.ncard : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm₁)
    exact ⟨Real.rpow_pos_of_pos hhom.1 _, Real.rpow_lt_one hhom.1.le hhom.2 hexp⟩
  exact ⟨w, hw_nc, weightedRootDensity (by omega) w F₁, hp_Ioo, rfl, hfeq.symm⟩

/-- **Proposition 5.3 (`prop:path`)**: if `2 ≤ n` and `w₁, w₂ : SymmWeightMatrix n` satisfy
`f_{w₁}(F₁) < f_{w₁}(F₂)` and `f_{w₂}(F₁) > f_{w₂}(F₂)` for finite graphs `F₁, F₂`, then
`{F₁, F₂}` is not forcing. -/
theorem prop_path {n : ℕ} (hn2 : 2 ≤ n)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (w₁ w₂ : SymmWeightMatrix n)
    (hlt : weightedRootDensity (by omega) w₁ F₁ < weightedRootDensity (by omega) w₁ F₂)
    (hgt : weightedRootDensity (by omega) w₂ F₂ < weightedRootDensity (by omega) w₂ F₁)
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂) :
    ¬ IsForcingSet {S₁, S₂} := by
  obtain ⟨w, hnc, p, hp, hf₁, hf₂⟩ := prop_path_exists_weight hn2 F₁ F₂ w₁ w₂ hlt hgt
  exact prop_non_forcing_of_weight (by omega) w hnc hp hf₁ hf₂ e₁ e₂

/-- Isomorphism-class version of `prop_path`. -/
theorem prop_path_iso {n : ℕ} (hn2 : 2 ≤ n)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (w₁ w₂ : SymmWeightMatrix n)
    (hlt : weightedRootDensity (by omega) w₁ F₁ < weightedRootDensity (by omega) w₁ F₂)
    (hgt : weightedRootDensity (by omega) w₂ F₂ < weightedRootDensity (by omega) w₂ F₁) :
    ¬ IsForcingIsoSet {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂} :=
  (not_isForcingIsoSet_pair_iff F₁ F₂).mpr fun ⟨e₁⟩ ⟨e₂⟩ ↦
    prop_path hn2 w₁ w₂ hlt hgt e₁ e₂

end NonForcingCriteria

end Papers.arxiv_2312_05969

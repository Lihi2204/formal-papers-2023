module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, "On a Subset Metric",
arXiv:2302.13433 (2023-02-26), https://arxiv.org/abs/2302.13433. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Topology.SubsetMetric.Basic
public import PaperLib.Topology.SubsetMetric.Defs
public import PaperLib.Topology.SubsetMetric.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming

/-!
# Section 1: Subset Metric Setup, Sequence-Subset Distance, and Examples

This module formalizes Section 1 (`\label{sec1}`) of Castro, Chang, Ha, Hall, and Maharaj,
*On a Subset Metric* (`arXiv:2302.13433`) inside `namespace Papers.«arxiv-2302.13433»`:
- 1-to-1 recalls of the subset-weight condition, subset distance, constant-diameter weight, and
  pointwise-supremum weight (`IsSubsetWeight`, `subsetDist`, `supDistWeight`),
- Song--Cai--Immink's sequence-subset distance (`sequenceSubsetInjDist`, `sequenceSubsetDist`) on
  `Finset (Hamming (fun _ : Fin L ↦ A))`, Hamming diameter `diam_hamming_eq`, and recovery via
  constant weight `M ≡ L` (`subsetDist_hamming_const_eq_sequenceSubsetDist`),
- the finite connected graph shortest-path realization on `SimpleGraph.WithGraphDist` and its
  subset and power-set metric spaces (`graphSubsetMetricSpace`, `graphPowerSetMetricSpace`),
- the image-recognition unit square `UnitSquare` inside `EuclideanSpace ℝ (Fin 2)`, diameter `√2`,
  exact corner-maximum formula for `supDistWeight`, and constant weight `√2`.

## Main declarations

- `Papers.«arxiv-2302.13433».IsSubsetWeight`, `Papers.«arxiv-2302.13433».supDistWeight`,
  `Papers.«arxiv-2302.13433».injSubsetDist`, `Papers.«arxiv-2302.13433».subsetDist`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_const`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_const_diam`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_supDistWeight`,
  `Papers.«arxiv-2302.13433».supDistWeight_le_of_isSubsetWeight`:
  general subset-weight and subset-distance recalls.
- `Papers.«arxiv-2302.13433».sequenceSubsetInjDist`,
  `Papers.«arxiv-2302.13433».sequenceSubsetDist`,
  `Papers.«arxiv-2302.13433».diam_hamming_eq`,
  `Papers.«arxiv-2302.13433».subsetDist_hamming_const_eq_sequenceSubsetDist`,
  `Papers.«arxiv-2302.13433».sequenceSubsetMetricSpace`,
  `Papers.«arxiv-2302.13433».dna_sequenceSubsetDist_witness`:
  sequence-subset distance on `Hamming` words and DNA alphabet witness.
- `Papers.«arxiv-2302.13433».boundedSpace_withGraphDist`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_supDistWeight_withGraphDist`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_const_diam_withGraphDist`,
  `Papers.«arxiv-2302.13433».graphSubsetPseudoMetricSpace`,
  `Papers.«arxiv-2302.13433».graphSubsetMetricSpaceOfPos`,
  `Papers.«arxiv-2302.13433».graphSubsetMetricSpace`,
  `Papers.«arxiv-2302.13433».graphPowerSetMetricSpace`,
  `Papers.«arxiv-2302.13433».graphPowerSetMetricSpace_dist_eq`,
  `Papers.«arxiv-2302.13433».completeThree_graphSubset_witness`:
  shortest-path metric on `SimpleGraph.WithGraphDist` and subset/power-set metric spaces.
- `Papers.«arxiv-2302.13433».UnitSquare`, `Papers.«arxiv-2302.13433».corner00`,
  `Papers.«arxiv-2302.13433».corner01`, `Papers.«arxiv-2302.13433».corner10`,
  `Papers.«arxiv-2302.13433».corner11`, `Papers.«arxiv-2302.13433».dist_le_sqrt_two_unitSquare`,
  `Papers.«arxiv-2302.13433».diam_unitSquare_eq_sqrt_two`,
  `Papers.«arxiv-2302.13433».isSubsetWeight_sqrtTwo_unitSquare`,
  `Papers.«arxiv-2302.13433».supDistWeight_unitSquare`,
  `Papers.«arxiv-2302.13433».unitSquareCornerMaxMetricSpace`,
  `Papers.«arxiv-2302.13433».unitSquareSqrtTwoMetricSpace`,
  `Papers.«arxiv-2302.13433».unitSquare_subsetDist_witness`:
  unit square Euclidean example with corner-max and `√2` weights.

## Source correspondence

- `main.tex` (`\section{Introduction}\label{sec1}`):
  - Eq. `caiequation`: `sequenceSubsetInjDist`, `sequenceSubsetDist`.
  - Eqs. `condition`, `mainmetric`: `IsSubsetWeight`, `injSubsetDist`, `subsetDist`.
  - Eq. `lowM` and lines 217--224: `supDistWeight`, `isSubsetWeight_const`,
    `isSubsetWeight_const_diam`, `isSubsetWeight_supDistWeight`,
    `supDistWeight_le_of_isSubsetWeight`.
  - Finite connected graph example (lines 228--229): `SimpleGraph.WithGraphDist`,
    `boundedSpace_withGraphDist`, `graphSubsetPseudoMetricSpace`, `graphSubsetMetricSpaceOfPos`,
    `graphSubsetMetricSpace`, `graphPowerSetMetricSpace`, `completeThree_graphSubset_witness`.
  - Unit square image-recognition example (lines 230--232): `UnitSquare`,
    `diam_unitSquare_eq_sqrt_two`, `supDistWeight_unitSquare`, `unitSquareCornerMaxMetricSpace`,
    `unitSquareSqrtTwoMetricSpace`, `unitSquare_subsetDist_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13433

open Metric SimpleGraph

/-! ### General Subset-Weight Condition and Subset Distance Recalls -/

section GeneralRecalls

/-- Admissibility condition `d(x, y) ≤ M(x) ≤ d(x, z) + M(z)` for a subset weight `M`. -/
public abbrev IsSubsetWeight := @Metric.IsSubsetWeight

/-- Pointwise supremum weight `supDistWeight x = sSup (Set.range (dist x))`. -/
public noncomputable abbrev supDistWeight := @Metric.supDistWeight

/-- Injection matching cost `∑ x : A, d(x, χ x) + ∑ y ∈ B \ range χ, M y`. -/
public noncomputable abbrev injSubsetDist := @Metric.injSubsetDist

/-- Subset distance `d_S(A, B)` minimizing `injSubsetDist M χ` from the smaller set to the
larger set. -/
public noncomputable abbrev subsetDist := @Metric.subsetDist

/-- Any constant upper bound `C` on pairwise distances defines an admissible subset weight. -/
theorem isSubsetWeight_const {X : Type*} [PseudoMetricSpace X] {C : ℝ}
    (hC : ∀ x y : X, dist x y ≤ C) : IsSubsetWeight (fun _ : X ↦ C) :=
  Metric.isSubsetWeight_const hC

/-- On any bounded space `X`, the constant diameter weight `diam Set.univ` is admissible. -/
theorem isSubsetWeight_const_diam {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsSubsetWeight (fun _ : X ↦ diam (Set.univ : Set X)) :=
  Metric.isSubsetWeight_const_diam

/-- On any bounded space `X`, the pointwise supremum weight `supDistWeight` is admissible. -/
theorem isSubsetWeight_supDistWeight {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsSubsetWeight (supDistWeight (X := X)) :=
  Metric.isSubsetWeight_supDistWeight

/-- Pointwise minimality of `supDistWeight` among all admissible subset weights on `X`. -/
theorem supDistWeight_le_of_isSubsetWeight {X : Type*} [PseudoMetricSpace X] {M : X → ℝ}
    (hM : IsSubsetWeight M) (x : X) : supDistWeight x ≤ M x :=
  Metric.supDistWeight_le_of_isSubsetWeight hM x

end GeneralRecalls

/-! ### Sequence-Subset Distance (Song--Cai--Immink) -/

section SequenceSubset

/-- The `χ`-distance `∑ x ∈ X₁, d_H(x, χ(x)) + L * (|X₂| - |X₁|)` of Song--Cai--Immink for
an injection `χ : X₁ ↪ X₂` between finite subsets of length-`L` words over `A`. -/
def sequenceSubsetInjDist {A : Type*} [DecidableEq A] (L : ℕ)
    {X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))} (χ : X₁ ↪ X₂) : ℕ :=
  ∑ x : X₁, hammingDist (Hamming.ofHamming x.1) (Hamming.ofHamming (χ x).1) +
    L * (X₂.card - X₁.card)

/-- Definitional unfolding of `sequenceSubsetInjDist`. -/
theorem sequenceSubsetInjDist_def {A : Type*} [DecidableEq A] (L : ℕ)
    {X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))} (χ : X₁ ↪ X₂) :
    sequenceSubsetInjDist L χ =
      ∑ x : X₁, hammingDist (Hamming.ofHamming x.1) (Hamming.ofHamming (χ x).1) +
        L * (X₂.card - X₁.card) := rfl

/-- The sequence-subset distance `d_S(X₁, X₂)` of Song--Cai--Immink between finite subsets of
length-`L` words over `A`. -/
noncomputable def sequenceSubsetDist {A : Type*} [DecidableEq A] (L : ℕ)
    (X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))) : ℕ :=
  if X₁.card ≤ X₂.card then sInf (Set.range (sequenceSubsetInjDist L (X₁ := X₁) (X₂ := X₂)))
  else sInf (Set.range (sequenceSubsetInjDist L (X₁ := X₂) (X₂ := X₁)))

/-- Definitional unfolding of `sequenceSubsetDist`. -/
theorem sequenceSubsetDist_def {A : Type*} [DecidableEq A] (L : ℕ)
    (X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))) :
    sequenceSubsetDist L X₁ X₂ =
      if X₁.card ≤ X₂.card then sInf (Set.range (sequenceSubsetInjDist L (X₁ := X₁) (X₂ := X₂)))
      else sInf (Set.range (sequenceSubsetInjDist L (X₁ := X₂) (X₂ := X₁))) := rfl

/-- Constant weight `M ≡ L` is an admissible subset weight on `Hamming (fun _ : Fin L ↦ A)`. -/
theorem isSubsetWeight_hamming_const {A : Type*} [DecidableEq A] (L : ℕ) :
    IsSubsetWeight (fun _ : Hamming (fun _ : Fin L ↦ A) ↦ (L : ℝ)) :=
  isSubsetWeight_const fun x y ↦ by
    rw [Hamming.dist_eq_hammingDist]
    exact_mod_cast (hammingDist_le_card_fintype (x := Hamming.ofHamming x)
      (y := Hamming.ofHamming y)).trans_eq (Fintype.card_fin L)

/-- Matching cost `injSubsetDist` with constant weight `L` coincides with
`sequenceSubsetInjDist L` cast to `ℝ`. -/
theorem injSubsetDist_hamming_const {A : Type*} [DecidableEq A] (L : ℕ)
    {X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))} (χ : X₁ ↪ X₂) :
    injSubsetDist (fun _ ↦ (L : ℝ)) χ = (sequenceSubsetInjDist L χ : ℝ) := by
  rw [injSubsetDist, Metric.injSubsetDist_const, sequenceSubsetInjDist_def]
  push_cast
  rfl

/-- The general subset distance with constant weight `M ≡ L` recovers Song--Cai--Immink's
sequence-subset distance `sequenceSubsetDist L`. -/
theorem subsetDist_hamming_const_eq_sequenceSubsetDist {A : Type*} [DecidableEq A] (L : ℕ)
    (X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))) :
    subsetDist (fun _ ↦ (L : ℝ)) X₁ X₂ = (sequenceSubsetDist L X₁ X₂ : ℝ) := by
  have hof_le : ∀ {P Q : Finset (Hamming (fun _ : Fin L ↦ A))}, P.card ≤ Q.card →
      subsetDist (fun _ ↦ (L : ℝ)) P Q = (sequenceSubsetDist L P Q : ℝ) := by
    intro P Q hPQ
    obtain ⟨χ₁, hχ₁⟩ := exists_inj_subsetDist_eq (fun _ : Hamming (fun _ : Fin L ↦ A) ↦ (L : ℝ)) hPQ
    let sNat : ℕ := sInf (Set.range (sequenceSubsetInjDist L (X₁ := P) (X₂ := Q)))
    obtain ⟨χ₀, hχ₀⟩ := Nat.sInf_mem (⟨_, χ₁, rfl⟩ :
      (Set.range (sequenceSubsetInjDist L (X₁ := P) (X₂ := Q))).Nonempty)
    have hsNat_eq : sequenceSubsetDist L P Q = sNat := by
      rw [sequenceSubsetDist_def]
      split_ifs
      rfl
    rw [hsNat_eq]
    refine le_antisymm ?_ ?_
    · calc subsetDist (fun _ ↦ (L : ℝ)) P Q
          ≤ injSubsetDist (fun _ ↦ (L : ℝ)) χ₀ := subsetDist_le_injSubsetDist _ χ₀
        _ = (sequenceSubsetInjDist L χ₀ : ℝ) := injSubsetDist_hamming_const L χ₀
        _ = (sNat : ℝ) := by rw [hχ₀]
    · have hle_nat : sNat ≤ sequenceSubsetInjDist L χ₁ := Nat.sInf_le ⟨χ₁, rfl⟩
      calc (sNat : ℝ)
          ≤ (sequenceSubsetInjDist L χ₁ : ℝ) := by exact_mod_cast hle_nat
        _ = injSubsetDist (fun _ ↦ (L : ℝ)) χ₁ := (injSubsetDist_hamming_const L χ₁).symm
        _ = subsetDist (fun _ ↦ (L : ℝ)) P Q := hχ₁.symm
  by_cases h : X₁.card ≤ X₂.card
  · exact hof_le h
  · have hlt : X₂.card ≤ X₁.card := Nat.le_of_not_ge h
    rw [subsetDist, Metric.subsetDist_comm]
    change subsetDist (fun _ ↦ (L : ℝ)) X₂ X₁ = (sequenceSubsetDist L X₁ X₂ : ℝ)
    rw [hof_le hlt]
    congr 1
    rw [sequenceSubsetDist_def, sequenceSubsetDist_def]
    split_ifs
    rfl

/-- Symmetry of Song--Cai--Immink's sequence-subset distance `sequenceSubsetDist L`. -/
theorem sequenceSubsetDist_comm {A : Type*} [DecidableEq A] (L : ℕ)
    (X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))) :
    sequenceSubsetDist L X₁ X₂ = sequenceSubsetDist L X₂ X₁ := by
  exact_mod_cast (by
    rw [← subsetDist_hamming_const_eq_sequenceSubsetDist,
      ← subsetDist_hamming_const_eq_sequenceSubsetDist, subsetDist, Metric.subsetDist_comm] :
      (sequenceSubsetDist L X₁ X₂ : ℝ) = (sequenceSubsetDist L X₂ X₁ : ℝ))

/-- On a nontrivial alphabet `A`, the diameter of `Hamming (fun _ : Fin L ↦ A)` equals `L`. -/
theorem diam_hamming_eq {A : Type*} [Nontrivial A] (L : ℕ) :
    let _ := Classical.decEq A
    diam (Set.univ : Set (Hamming (fun _ : Fin L ↦ A))) = (L : ℝ) := by
  intro _
  have hle : ∀ x y : Hamming (fun _ : Fin L ↦ A), dist x y ≤ (L : ℝ) := fun x y ↦ by
    rw [Hamming.dist_eq_hammingDist]
    exact_mod_cast (hammingDist_le_card_fintype (x := Hamming.ofHamming x)
      (y := Hamming.ofHamming y)).trans_eq (Fintype.card_fin L)
  have hbounded : BoundedSpace (Hamming (fun _ : Fin L ↦ A)) :=
    boundedSpace_iff.mpr ⟨(L : ℝ), hle⟩
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg L) fun x _ y _ ↦ hle x y) ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let x : Hamming (fun _ : Fin L ↦ A) := Hamming.toHamming (fun _ ↦ a)
  let y : Hamming (fun _ : Fin L ↦ A) := Hamming.toHamming (fun _ ↦ b)
  have hdist : dist x y = (L : ℝ) := by
    rw [Hamming.dist_eq_hammingDist]
    simp only [x, y, Hamming.ofHamming_toHamming, hammingDist, hab, ne_eq, not_false_eq_true,
      Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr hbounded)
    (Set.mem_univ x) (Set.mem_univ y)

/-- For `1 ≤ L`, `sequenceSubsetDist L` induces a `MetricSpace` on finite subsets of length-`L`
words over `A`. -/
@[instance_reducible]
noncomputable def sequenceSubsetMetricSpace {A : Type*} [DecidableEq A] {L : ℕ} (hL : 1 ≤ L) :
    MetricSpace (Finset (Hamming (fun _ : Fin L ↦ A))) :=
  subsetMetricSpace (isSubsetWeight_hamming_const L) fun _ ↦ by exact_mod_cast hL

/-- Distance in `sequenceSubsetMetricSpace` equals `sequenceSubsetDist L` cast to `ℝ`. -/
theorem sequenceSubsetMetricSpace_dist_eq {A : Type*} [DecidableEq A] {L : ℕ} (hL : 1 ≤ L)
    (X₁ X₂ : Finset (Hamming (fun _ : Fin L ↦ A))) :
    @dist (Finset (Hamming (fun _ : Fin L ↦ A)))
      (sequenceSubsetMetricSpace hL).toDist X₁ X₂ = (sequenceSubsetDist L X₁ X₂ : ℝ) :=
  subsetDist_hamming_const_eq_sequenceSubsetDist L X₁ X₂

/-- Concrete DNA-alphabet witness (`A = Fin 4`, `L = 3`): two distinct length-`3` DNA codewords at
Hamming distance `1` have sequence-subset distance `1`, and distance `3` from `∅`. -/
theorem dna_sequenceSubsetDist_witness :
    let u : Hamming (fun _ : Fin 3 ↦ Fin 4) := Hamming.toHamming ![0, 0, 0]
    let v : Hamming (fun _ : Fin 3 ↦ Fin 4) := Hamming.toHamming ![1, 0, 0]
    u ≠ v ∧ sequenceSubsetDist 3 {u} {v} = 1 ∧ sequenceSubsetDist 3 ∅ {u} = 3 := by
  intro u v
  have huv : u ≠ v := by
    intro h
    have h0 := congrFun (congrArg Hamming.ofHamming h) 0
    simp [u, v] at h0
  have hham : hammingDist (Hamming.ofHamming u) (Hamming.ofHamming v) = 1 := by
    simp only [u, v, Hamming.ofHamming_toHamming, hammingDist]
    decide
  have h1 : sequenceSubsetDist 3 {u} {v} = 1 := by
    exact_mod_cast (by
      rw [← subsetDist_hamming_const_eq_sequenceSubsetDist, subsetDist,
        Metric.subsetDist_singleton, Hamming.dist_eq_hammingDist, hham]
      norm_num : (sequenceSubsetDist 3 {u} {v} : ℝ) = (1 : ℝ))
  have h2 : sequenceSubsetDist 3 ∅ {u} = 3 := by
    exact_mod_cast (by
      rw [← subsetDist_hamming_const_eq_sequenceSubsetDist, subsetDist,
        Metric.subsetDist_empty_left]
      simp : (sequenceSubsetDist 3 ∅ {u} : ℝ) = (3 : ℝ))
  exact ⟨huv, h1, h2⟩

end SequenceSubset

/-! ### Finite Connected Graph Example -/

section ConnectedGraph

variable {V : Type*}

/-- On a finite connected simple graph `G`, `G.WithGraphDist` is a bounded metric space. -/
theorem boundedSpace_withGraphDist [Finite V] (G : SimpleGraph V) [Fact G.Connected] :
    BoundedSpace G.WithGraphDist := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · exact Metric.boundedSpace_iff.mpr ⟨0, fun u ↦ hE.elim u.toVert⟩
  · let B : ℕ := (Finset.univ : Finset (V × V)).sup'
      ⟨(v₀, v₀), Finset.mem_univ _⟩ (fun p ↦ G.dist p.1 p.2)
    refine Metric.boundedSpace_iff.mpr ⟨(B : ℝ), fun u v ↦ ?_⟩
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    exact Nat.cast_le.mpr (Finset.le_sup' (fun p : V × V ↦ G.dist p.1 p.2)
      (Finset.mem_univ (u.toVert, v.toVert)))

/-- Scoped `BoundedSpace` instance on `G.WithGraphDist` for finite connected graphs. -/
scoped instance instBoundedSpaceWithGraphDist [Finite V]
    (G : SimpleGraph V) [Fact G.Connected] : BoundedSpace G.WithGraphDist :=
  boundedSpace_withGraphDist G

/-- Scoped `Fintype` instance on `G.WithGraphDist` for finite vertex types. -/
scoped instance instFintypeWithGraphDist [Fintype V]
    (G : SimpleGraph V) : Fintype G.WithGraphDist :=
  Fintype.ofEquiv V ⟨WithGraphDist.ofVert, WithGraphDist.toVert,
    WithGraphDist.toVert_ofVert, WithGraphDist.ofVert_toVert⟩

/-- Pointwise supremum weight `supDistWeight` is admissible on `G.WithGraphDist` for any finite
connected graph `G`. -/
theorem isSubsetWeight_supDistWeight_withGraphDist [Finite V] (G : SimpleGraph V)
    [Fact G.Connected] : IsSubsetWeight (supDistWeight (X := G.WithGraphDist)) :=
  Metric.isSubsetWeight_supDistWeight

/-- Constant diameter weight `diam Set.univ` is admissible on `G.WithGraphDist` for any finite
connected graph `G`. -/
theorem isSubsetWeight_const_diam_withGraphDist [Finite V] (G : SimpleGraph V)
    [Fact G.Connected] :
    IsSubsetWeight (fun _ : G.WithGraphDist ↦ diam (Set.univ : Set G.WithGraphDist)) :=
  Metric.isSubsetWeight_const_diam

/-- Unconditional subset pseudometric on `Finset G.WithGraphDist` for any connected simple graph `G`
and any admissible weight `M`. -/
@[instance_reducible]
noncomputable def graphSubsetPseudoMetricSpace (G : SimpleGraph V) [Fact G.Connected]
    {M : G.WithGraphDist → ℝ} (hM : IsSubsetWeight M) :
    PseudoMetricSpace (Finset G.WithGraphDist) :=
  @Metric.subsetPseudoMetricSpace G.WithGraphDist _ M hM

/-- Subset metric on `Finset G.WithGraphDist` for any connected simple graph `G` and any
strictly positive admissible weight `M`. -/
@[instance_reducible]
noncomputable def graphSubsetMetricSpaceOfPos (G : SimpleGraph V) [Fact G.Connected]
    {M : G.WithGraphDist → ℝ} (hM : IsSubsetWeight M)
    (hpos : ∀ v : G.WithGraphDist, 0 < M v) :
    MetricSpace (Finset G.WithGraphDist) :=
  @Metric.subsetMetricSpace G.WithGraphDist _ M hM hpos

/-- Subset metric on `Finset G.WithGraphDist` for any connected simple graph `G` with at least two
vertices and any admissible weight `M`. -/
@[instance_reducible]
noncomputable def graphSubsetMetricSpace [Nontrivial V] (G : SimpleGraph V) [Fact G.Connected]
    {M : G.WithGraphDist → ℝ} (hM : IsSubsetWeight M) :
    MetricSpace (Finset G.WithGraphDist) :=
  @Metric.subsetMetricSpaceOfNontrivial G.WithGraphDist _ _ M hM

/-- Subset metric on the power set `Set G.WithGraphDist` for any finite connected simple graph `G`
with at least two vertices and any admissible weight `M`. -/
@[instance_reducible]
noncomputable def graphPowerSetMetricSpace [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [Fact G.Connected] {M : G.WithGraphDist → ℝ} (hM : IsSubsetWeight M) :
    MetricSpace (Set G.WithGraphDist) :=
  let _ := Classical.propDecidable
  MetricSpace.induced (fun s : Set G.WithGraphDist ↦ s.toFinset)
    (fun _ _ h ↦ Set.toFinset_inj.mp h) (graphSubsetMetricSpace G hM)

/-- Distance in `graphPowerSetMetricSpace` equals `subsetDist M A.toFinset B.toFinset`. -/
theorem graphPowerSetMetricSpace_dist_eq [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [Fact G.Connected] {M : G.WithGraphDist → ℝ} (hM : IsSubsetWeight M)
    (A B : Set G.WithGraphDist) :
    let _ := Classical.propDecidable
    @dist (Set G.WithGraphDist) (graphPowerSetMetricSpace G hM).toDist A B =
      subsetDist M A.toFinset B.toFinset :=
  rfl

/-- Concrete graph witness: on `(⊤ : SimpleGraph (Fin 3)).WithGraphDist`, `supDistWeight` equals
`1`, induces a `MetricSpace` on `Finset G.WithGraphDist`, and gives
`subsetDist supDistWeight {ofVert 0} {ofVert 1, ofVert 2} = 2`. -/
theorem completeThree_graphSubset_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let _ : Fact G.Connected := ⟨connected_top⟩
    let _ : DecidableEq G.WithGraphDist := Classical.decEq G.WithGraphDist
    let _ : MetricSpace (Finset G.WithGraphDist) :=
      graphSubsetMetricSpace G Metric.isSubsetWeight_supDistWeight
    (∀ v : G.WithGraphDist, supDistWeight v = 1) ∧
      Dist.dist ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist)
        {WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} = 2 := by
  classical
  intro G _ _ _
  have hdist : ∀ u v : G.WithGraphDist,
      Dist.dist u v = if u = v then (0 : ℝ) else 1 := fun u v ↦ by
    rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    by_cases huv : u = v
    · subst huv; simp
    · have huv' : u.toVert ≠ v.toVert := fun h ↦
        huv ((WithGraphDist.ofVert_toVert u).symm.trans ((congrArg _ h).trans
          (WithGraphDist.ofVert_toVert v)))
      dsimp only [G]
      rw [SimpleGraph.dist_top, ite_eq_right_iff.mpr fun h ↦ absurd h huv',
        ite_eq_right_iff.mpr fun h ↦ absurd h huv]
      norm_num
  have hsup : ∀ v : G.WithGraphDist, supDistWeight v = 1 := fun v ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, v, _root_.dist_self v⟩ fun _ ⟨w, hw⟩ ↦ ?_
      rw [← hw, hdist]
      split_ifs <;> norm_num
    · obtain ⟨w, hw⟩ := exists_ne v
      have hle := Metric.dist_le_supDistWeight v w
      rw [hdist] at hle
      split_ifs at hle with hvw
      · exact False.elim (hw hvw.symm)
      · exact hle
  refine ⟨hsup, ?_⟩
  change Metric.subsetDist Metric.supDistWeight
      ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist)
      {WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} = 2
  have h12 : WithGraphDist.ofVert (Γ := G) 1 ≠ WithGraphDist.ofVert (Γ := G) 2 := fun h ↦ by
    have h' : (1 : Fin 3) = 2 := congrArg WithGraphDist.toVert h
    omega
  have hcard : ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist).card ≤
      ({WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} :
        Finset G.WithGraphDist).card := by
    rw [Finset.card_singleton, Finset.card_pair h12]
    omega
  obtain ⟨χ, hχ⟩ := Metric.exists_inj_subsetDist_eq Metric.supDistWeight hcard
  rw [hχ, Metric.injSubsetDist_eq_sdiff]
  have h1 : (∑ x : ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist),
      Dist.dist x.1 (χ x).1) = 1 := by
    have hmem : WithGraphDist.ofVert (Γ := G) 0 ∈
        ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist) :=
      Finset.mem_singleton_self _
    have h0ne : WithGraphDist.ofVert (Γ := G) 0 ≠
        (χ ⟨WithGraphDist.ofVert (Γ := G) 0, hmem⟩).1 := by
      have hm := (χ ⟨WithGraphDist.ofVert (Γ := G) 0, hmem⟩).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · intro heq
        have h01 : (0 : Fin 3) = 1 := congrArg WithGraphDist.toVert (heq.trans h)
        omega
      · intro heq
        have h02 : (0 : Fin 3) = 2 := congrArg WithGraphDist.toVert (heq.trans h)
        omega
    rw [Finset.sum_eq_single ⟨WithGraphDist.ofVert (Γ := G) 0, hmem⟩]
    · rw [hdist]
      split_ifs with h0
      · exact False.elim (h0ne h0)
      · rfl
    · intro x _ hx
      exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have h2 : (∑ y ∈ ({WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} :
      Finset G.WithGraphDist) \ (Finset.univ.image fun x :
        ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist) ↦ (χ x).1),
      Metric.supDistWeight y) = 1 := by
    have hcard_sdiff : (({WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} :
        Finset G.WithGraphDist) \ (Finset.univ.image fun x :
          ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist) ↦ (χ x).1)).card = 1 := by
      have hsub : (Finset.univ.image fun x :
          ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist) ↦ (χ x).1) ⊆
          {WithGraphDist.ofVert (Γ := G) 1, WithGraphDist.ofVert (Γ := G) 2} := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact (χ x).2
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair h12]
      have himg : (Finset.univ.image fun x :
          ({WithGraphDist.ofVert (Γ := G) 0} : Finset G.WithGraphDist) ↦ (χ x).1).card = 1 := by
        rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ χ.injective (Subtype.ext h),
          Finset.card_univ, Fintype.card_coe, Finset.card_singleton]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_sdiff
    rw [hw, Finset.sum_singleton]
    exact hsup w
  linarith

end ConnectedGraph

/-! ### Unit Square Image-Recognition Example -/

section UnitSquareExample

/-- The unit square `[0, 1] × [0, 1]` inside the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
public abbrev UnitSquare : Type :=
  {p : EuclideanSpace ℝ (Fin 2) // p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Bottom-left corner `(0, 0)` of `UnitSquare`. -/
noncomputable def corner00 : UnitSquare :=
  ⟨WithLp.toLp 2 ![0, 0], ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- Top-left corner `(0, 1)` of `UnitSquare`. -/
noncomputable def corner01 : UnitSquare :=
  ⟨WithLp.toLp 2 ![0, 1], ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- Bottom-right corner `(1, 0)` of `UnitSquare`. -/
noncomputable def corner10 : UnitSquare :=
  ⟨WithLp.toLp 2 ![1, 0], ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- Top-right corner `(1, 1)` of `UnitSquare`. -/
noncomputable def corner11 : UnitSquare :=
  ⟨WithLp.toLp 2 ![1, 1], ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- Every pair of points in `UnitSquare` lies at Euclidean distance at most `√2`. -/
theorem dist_le_sqrt_two_unitSquare (p q : UnitSquare) : dist p q ≤ √2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  have h0 : dist (p.1 0) (q.1 0) ^ 2 ≤ 1 := by
    rw [Real.dist_eq, sq_abs]
    have habs : |p.1 0 - q.1 0| ≤ 1 := abs_le.mpr
      ⟨by linarith [p.2.1.1, q.2.1.2], by linarith [p.2.1.2, q.2.1.1]⟩
    nlinarith [sq_abs (p.1 0 - q.1 0), abs_nonneg (p.1 0 - q.1 0)]
  have h1 : dist (p.1 1) (q.1 1) ^ 2 ≤ 1 := by
    rw [Real.dist_eq, sq_abs]
    have habs : |p.1 1 - q.1 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [p.2.2.1, q.2.2.2], by linarith [p.2.2.2, q.2.2.1]⟩
    nlinarith [sq_abs (p.1 1 - q.1 1), abs_nonneg (p.1 1 - q.1 1)]
  linarith

private theorem corner00_ne_corner11 : corner00 ≠ corner11 := fun h ↦ by
  have h0 := congrArg (fun p : UnitSquare ↦ p.1 0) h
  simp [corner00, corner11] at h0

private theorem dist_corner00_corner11 : dist corner00 corner11 = √2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [corner00, corner11, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq, zero_sub, abs_neg,
    abs_one, one_pow]
  norm_num

/-- Scoped `BoundedSpace` instance on `UnitSquare`. -/
scoped instance instBoundedSpaceUnitSquare : BoundedSpace UnitSquare :=
  boundedSpace_iff.mpr ⟨√2, dist_le_sqrt_two_unitSquare⟩

/-- Scoped `Nontrivial` instance on `UnitSquare` (`corner00 ≠ corner11`). -/
scoped instance instNontrivialUnitSquare : Nontrivial UnitSquare :=
  ⟨⟨corner00, corner11, corner00_ne_corner11⟩⟩

/-- The diameter of `UnitSquare` equals `√2`. -/
theorem diam_unitSquare_eq_sqrt_two : diam (Set.univ : Set UnitSquare) = √2 :=
  le_antisymm
    (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
      fun p _ q _ ↦ dist_le_sqrt_two_unitSquare p q)
    (dist_corner00_corner11 ▸
      Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
        (Set.mem_univ corner00) (Set.mem_univ corner11))

/-- Constant weight `√2` is admissible on `UnitSquare`. -/
theorem isSubsetWeight_sqrtTwo_unitSquare :
    IsSubsetWeight (fun _ : UnitSquare ↦ √2) :=
  isSubsetWeight_const dist_le_sqrt_two_unitSquare

/-- Exact corner-maximum formula for `supDistWeight` on `UnitSquare`:
`supDistWeight p = max (max (dist p c₀₀) (dist p c₀₁)) (max (dist p c₁₀) (dist p c₁₁))`. -/
theorem supDistWeight_unitSquare (p : UnitSquare) :
    supDistWeight p =
      max (max (dist p corner00) (dist p corner01)) (max (dist p corner10) (dist p corner11)) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, p, dist_self p⟩ fun _ ⟨q, hq⟩ ↦ ?_
    rw [← hq]
    have hcoord : ∀ a b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
        (a - b) ^ 2 ≤ max ((a - 0) ^ 2) ((a - 1) ^ 2) := fun a b hb ↦ by
      rcases le_total a b with hab | hba
      · exact le_max_of_le_right (by nlinarith [hb.1, hb.2])
      · exact le_max_of_le_left (by nlinarith [hb.1, hb.2])
    have h0 := hcoord (p.1 0) (q.1 0) q.2.1
    have h1 := hcoord (p.1 1) (q.1 1) q.2.2
    have hpick : ∀ c0 c1 : ℝ, (c0 = 0 ∨ c0 = 1) → (c1 = 0 ∨ c1 = 1) →
        ∃ c : UnitSquare, (c = corner00 ∨ c = corner01 ∨ c = corner10 ∨ c = corner11) ∧
          c.1 0 = c0 ∧ c.1 1 = c1 := by
      rintro c0 c1 (rfl | rfl) (rfl | rfl)
      · exact ⟨corner00, Or.inl rfl, by simp [corner00], by simp [corner00]⟩
      · exact ⟨corner01, Or.inr (Or.inl rfl), by simp [corner01], by simp [corner01]⟩
      · exact ⟨corner10, Or.inr (Or.inr (Or.inl rfl)), by simp [corner10], by simp [corner10]⟩
      · exact ⟨corner11, Or.inr (Or.inr (Or.inr rfl)), by simp [corner11], by simp [corner11]⟩
    have hle_corner : ∀ c : UnitSquare,
        (p.1 0 - q.1 0) ^ 2 ≤ (p.1 0 - c.1 0) ^ 2 →
        (p.1 1 - q.1 1) ^ 2 ≤ (p.1 1 - c.1 1) ^ 2 →
        dist p q ≤ dist p c := fun c hle0 hle1 ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      linarith
    rcases le_total ((p.1 0 - 0) ^ 2) ((p.1 0 - 1) ^ 2) with hx | hx <;>
      rcases le_total ((p.1 1 - 0) ^ 2) ((p.1 1 - 1) ^ 2) with hy | hy
    · obtain ⟨c, hc, hc0, hc1⟩ := hpick 1 1 (Or.inr rfl) (Or.inr rfl)
      rw [max_eq_right hx] at h0; rw [max_eq_right hy] at h1
      have hdc := hle_corner c (by rw [hc0]; exact h0) (by rw [hc1]; exact h1)
      rcases hc with rfl | rfl | rfl | rfl <;> grind [le_max_left, le_max_right]
    · obtain ⟨c, hc, hc0, hc1⟩ := hpick 1 0 (Or.inr rfl) (Or.inl rfl)
      rw [max_eq_right hx] at h0; rw [max_eq_left hy] at h1
      have hdc := hle_corner c (by rw [hc0]; exact h0) (by rw [hc1]; exact h1)
      rcases hc with rfl | rfl | rfl | rfl <;> grind [le_max_left, le_max_right]
    · obtain ⟨c, hc, hc0, hc1⟩ := hpick 0 1 (Or.inl rfl) (Or.inr rfl)
      rw [max_eq_left hx] at h0; rw [max_eq_right hy] at h1
      have hdc := hle_corner c (by rw [hc0]; exact h0) (by rw [hc1]; exact h1)
      rcases hc with rfl | rfl | rfl | rfl <;> grind [le_max_left, le_max_right]
    · obtain ⟨c, hc, hc0, hc1⟩ := hpick 0 0 (Or.inl rfl) (Or.inl rfl)
      rw [max_eq_left hx] at h0; rw [max_eq_left hy] at h1
      have hdc := hle_corner c (by rw [hc0]; exact h0) (by rw [hc1]; exact h1)
      rcases hc with rfl | rfl | rfl | rfl <;> grind [le_max_left, le_max_right]
  · refine max_le (max_le (dist_le_supDistWeight p corner00) (dist_le_supDistWeight p corner01))
      (max_le (dist_le_supDistWeight p corner10) (dist_le_supDistWeight p corner11))

/-- Subset metric on `Finset UnitSquare` using the corner-maximum weight (`supDistWeight`). -/
@[instance_reducible]
noncomputable def unitSquareCornerMaxMetricSpace : MetricSpace (Finset UnitSquare) :=
  subsetMetricSpaceOfNontrivial isSubsetWeight_supDistWeight

/-- Subset metric on `Finset UnitSquare` using the constant diameter weight `√2`. -/
@[instance_reducible]
noncomputable def unitSquareSqrtTwoMetricSpace : MetricSpace (Finset UnitSquare) :=
  subsetMetricSpaceOfNontrivial isSubsetWeight_sqrtTwo_unitSquare

/-- Concrete witness on `UnitSquare`: `corner00 ≠ corner11`, both have `supDistWeight = √2`,
and under both `unitSquareCornerMaxMetricSpace` and `unitSquareSqrtTwoMetricSpace` we have
`dist {corner00} {corner11} = √2` and `dist ∅ {corner00, corner11} = 2 * √2`. -/
theorem unitSquare_subsetDist_witness :
    corner00 ≠ corner11 ∧
      supDistWeight corner00 = √2 ∧
      supDistWeight corner11 = √2 ∧
      @dist (Finset UnitSquare) unitSquareCornerMaxMetricSpace.toDist {corner00} {corner11} = √2 ∧
      @dist (Finset UnitSquare) unitSquareSqrtTwoMetricSpace.toDist
        ∅ {corner00, corner11} = 2 * √2 := by
  have hsup00 : supDistWeight corner00 = √2 :=
    le_antisymm (supDistWeight_le_of_isSubsetWeight isSubsetWeight_sqrtTwo_unitSquare corner00)
      (dist_corner00_corner11 ▸ dist_le_supDistWeight corner00 corner11)
  have hsup11 : supDistWeight corner11 = √2 :=
    le_antisymm (supDistWeight_le_of_isSubsetWeight isSubsetWeight_sqrtTwo_unitSquare corner11)
      (dist_corner00_corner11 ▸ dist_comm corner00 corner11 ▸
        dist_le_supDistWeight corner11 corner00)
  have hcm : @dist (Finset UnitSquare) unitSquareCornerMaxMetricSpace.toDist
      {corner00} {corner11} = √2 := by
    change Metric.subsetDist Metric.supDistWeight {corner00} {corner11} = √2
    rw [Metric.subsetDist_singleton, dist_corner00_corner11]
  have hsq : @dist (Finset UnitSquare) unitSquareSqrtTwoMetricSpace.toDist
      ∅ {corner00, corner11} = 2 * √2 := by
    change Metric.subsetDist (fun _ : UnitSquare ↦ √2) ∅ {corner00, corner11} = 2 * √2
    rw [Metric.subsetDist_empty_left, Finset.sum_pair corner00_ne_corner11]
    ring
  exact ⟨corner00_ne_corner11, hsup00, hsup11, hcm, hsq⟩

end UnitSquareExample

end Papers.arxiv_2302_13433

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import Papers.arxiv_2304_13317.ElectricalNetworks
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphBicombing
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Topology.Compactness.Compact

/-!
# Ends, Finite Cuts, Existence of Lipschitz Harmonic Functions, and Cut Flows

Formalization under standard Lean axioms of the coarse end preliminaries (Section 2), existence of
non-constant Lipschitz harmonic functions on connected locally finite multi-ended graphs via
Tychonoff compactness of unit electrical currents (Section 3.2), one-ended sharpness on the
one-way infinite ray `SimpleGraph.hasse ℕ` (Section 3.4), and invariance of sourceless cut flows on
two-ended graphs up to sign (Section 3.3, first lemma) from Agelos Georgakopoulos and Alex
Wendland, *"A study of 2-ended graphs via harmonic functions"* (`arXiv:2304.13317v1`,
<https://arxiv.org/abs/2304.13317v1>).

## Main declarations

* **Strict vs. non-strict Lipschitz edge condition**: `SimpleGraph.isLipschitzFunc_iff_exists_lt`.
* **Ends living in vertex sets, finite cuts, and quasi-isometry invariance**:
  `SimpleGraph.GraphEnd.LivesIn`, `SimpleGraph.GraphEnd.livesIn_endComponent`,
  `SimpleGraph.IsFiniteCut`, `SimpleGraph.IsFiniteCut.symm`,
  `SimpleGraph.IsFiniteCut.mem_right_iff_notMem_left`,
  `SimpleGraph.IsFiniteCut.finite_crossingDarts`, `SimpleGraph.IsFiniteCut.livesIn_or_livesIn`,
  `SimpleGraph.IsFiniteCut.not_livesIn_and_livesIn`, `SimpleGraph.exists_isFiniteCut_livesIn`,
  `SimpleGraph.nonempty_graphEnd_equiv_of_isQuasiIsometric`,
  `SimpleGraph.endCount_eq_of_isQuasiIsometric_graph`,
  `SimpleGraph.exists_two_graphEnd_of_endCount_eq_two`,
  `SimpleGraph.endCount_eq_two_of_isQuasiIsometric_real`,
  `SimpleGraph.exists_two_graphEnd_of_isQuasiIsometric_real`.
* **Existence of Lipschitz harmonic functions and one-ended sharpness**:
  `SimpleGraph.exists_nonconst_lipschitzHarmonic_of_one_lt_endCount`,
  `SimpleGraph.exists_nonconst_lipschitzHarmonic_of_nontrivial_graphEnd`,
  `SimpleGraph.hasse_nat_adj_iff`, `SimpleGraph.instLocallyFiniteHasseNat`,
  `SimpleGraph.connected_hasse_nat`, `SimpleGraph.endCount_hasse_nat`,
  `SimpleGraph.isOneEnded_hasse_nat`, `SimpleGraph.eq_const_of_isHarmonic_hasse_nat`,
  `SimpleGraph.eq_const_of_mem_lipschitzHarmonic_hasse_nat`.
* **Cut flows and sign-invariance on two-ended graphs**:
  `SimpleGraph.cutFlow`, `SimpleGraph.cutFlow_eq_sum`, `SimpleGraph.cutFlow_zero`,
  `SimpleGraph.cutFlow_add`, `SimpleGraph.cutFlow_neg`, `SimpleGraph.cutFlow_sub`,
  `SimpleGraph.cutFlow_smul`, `SimpleGraph.cutFlow_swap`,
  `SimpleGraph.IsFiniteCut.insert_sdiff_singleton`, `SimpleGraph.cutFlow_insert_sdiff_singleton`,
  `SimpleGraph.finite_symmDiff_of_isFiniteCut_of_livesIn`,
  `SimpleGraph.cutFlow_eq_of_isSourcelessFlow_of_finite_symmDiff`,
  `SimpleGraph.cutFlow_eq_of_isSourcelessFlow_of_livesIn`,
  `SimpleGraph.cutFlow_eq_neg_of_isSourcelessFlow_of_livesIn`,
  `SimpleGraph.cutFlow_eq_mul_sign_of_isSourcelessFlow`,
  `SimpleGraph.abs_cutFlow_eq_of_isSourcelessFlow`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`):
* Strict `< C` edge-Lipschitz definition (`2-ended.tex:70`): `isLipschitzFunc_iff_exists_lt`.
* Ends living in sets and finite cuts separating distinct ends (`2-ended.tex:131-134`):
  `GraphEnd.LivesIn`, `IsFiniteCut`, `IsFiniteCut.livesIn_or_livesIn`,
  `IsFiniteCut.not_livesIn_and_livesIn`, `exists_isFiniteCut_livesIn`.
* `\label{prop QI}` (`2-ended.tex:142-144`, used on graphs quasi-isometric to `ℝ` at
  `2-ended.tex:284, 314`): `nonempty_graphEnd_equiv_of_isQuasiIsometric`,
  `endCount_eq_of_isQuasiIsometric_graph`, `endCount_eq_two_of_isQuasiIsometric_real`,
  `exists_two_graphEnd_of_isQuasiIsometric_real`.
* `\label{prop exist}` (`2-ended.tex:152-154, 236-256`):
  `exists_nonconst_lipschitzHarmonic_of_one_lt_endCount`,
  `exists_nonconst_lipschitzHarmonic_of_nontrivial_graphEnd`.
* One-ended sharpness on the one-way infinite path (`2-ended.tex:326`):
  `endCount_hasse_nat`, `eq_const_of_isHarmonic_hasse_nat`,
  `eq_const_of_mem_lipschitzHarmonic_hasse_nat`.
* Cut flow `f(X, Y)` and `\label{lem cuts}` (`2-ended.tex:260-275`): `cutFlow`,
  `cutFlow_insert_sdiff_singleton`, `finite_symmDiff_of_isFiniteCut_of_livesIn`,
  `cutFlow_eq_of_isSourcelessFlow_of_livesIn`, `cutFlow_eq_neg_of_isSourcelessFlow_of_livesIn`,
  `cutFlow_eq_mul_sign_of_isSourcelessFlow`, `abs_cutFlow_eq_of_isSourcelessFlow`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset BigOperators

namespace Papers.arxiv_2304_13317
open SimpleGraph

/-! ### 1. Strict vs. Non-Strict Edge-Lipschitz Characterization -/

section LipschitzCharacterization

variable {V : Type*}

/-- Equivalence between `SimpleGraph.IsLipschitzFunc` (`|f u - f v| ≤ L` across edges) and existence
of a strict upper bound `< C` across all edges. -/
theorem isLipschitzFunc_iff_exists_lt {G : SimpleGraph V} {f : V → ℝ} :
    G.IsLipschitzFunc f ↔ ∃ C : ℝ, ∀ u v : V, G.Adj u v → |f u - f v| < C :=
  ⟨fun ⟨L, _, hf⟩ ↦ ⟨L + 1, fun u v hadj ↦ lt_of_le_of_lt (hf u v hadj) (lt_add_one L)⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right C 0,
      fun u v hadj ↦ (hC u v hadj).le.trans (le_max_left C 0)⟩⟩

end LipschitzCharacterization

/-! ### 2. Ends Living in Sets, Finite Cuts, and Quasi-Isometry Invariance -/

section EndsAndFiniteCuts

variable {V : Type*}

/-- A graph end `ε : G.GraphEnd` lives in a vertex subset `X ⊆ V` if for every ray `r` representing
`ε`, all sufficiently far vertices of `r` lie in `X`. -/
def GraphEnd.LivesIn {G : SimpleGraph V} (ε : G.GraphEnd) (X : Set V) : Prop :=
  ∀ r : G.Ray, r.toEnd = ε → ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ X

theorem GraphEnd.livesIn_def {G : SimpleGraph V} (ε : G.GraphEnd) (X : Set V) :
    (GraphEnd.LivesIn ε) X = ∀ r : G.Ray, r.toEnd = ε → ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ X := rfl

@[simp, grind =]
theorem GraphEnd.livesIn_iff {G : SimpleGraph V} {ε : G.GraphEnd} {X : Set V} :
    (GraphEnd.LivesIn ε) X ↔ ∀ r : G.Ray, r.toEnd = ε → ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ X := Iff.rfl

/-- Monotonicity of `SimpleGraph.GraphEnd.LivesIn` with respect to set inclusion. -/
theorem GraphEnd.LivesIn.mono {G : SimpleGraph V} {ε : G.GraphEnd} {X Y : Set V}
    (h : (GraphEnd.LivesIn ε) X) (hXY : X ⊆ Y) : (GraphEnd.LivesIn ε) Y :=
  fun r hr ↦ let ⟨N, hN⟩ := h r hr; ⟨N, fun n hn ↦ hXY (hN n hn)⟩

/-- Every graph end `ε` lives in its end component `ε.endComponent hK` outside any finite vertex
set `K`. -/
theorem GraphEnd.livesIn_endComponent {G : SimpleGraph V} (ε : G.GraphEnd) {K : Set V}
    (hK : K.Finite) : (GraphEnd.LivesIn ε) (ε.endComponent hK : Set V) := by
  rintro r rfl
  rw [GraphEnd.endComponent_toEnd]
  exact r.eventually_mem_endComponent hK

/-- If a graph end `ε` lives in both `X` and `Y`, then `X ∩ Y` is nonempty. -/
theorem GraphEnd.LivesIn.inter_nonempty {G : SimpleGraph V} {ε : G.GraphEnd} {X Y : Set V}
    (hX : (GraphEnd.LivesIn ε) X) (hY : (GraphEnd.LivesIn ε) Y) : (X ∩ Y).Nonempty := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep ε
  obtain ⟨N₁, hN₁⟩ := hX r rfl
  obtain ⟨N₂, hN₂⟩ := hY r rfl
  exact ⟨r.1 (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

/-- A bipartition `(X, Y)` of `V` is a finite cut of `G` if `(X, Y)` is a cut of `G` whose set of
crossing edges `G.cutEdgeSet X Y` is finite. -/
def IsFiniteCut (G : SimpleGraph V) (X Y : Set V) : Prop :=
  G.IsCut (G.cutEdgeSet X Y) X Y ∧ (G.cutEdgeSet X Y).Finite

theorem isFiniteCut_def (G : SimpleGraph V) (X Y : Set V) :
    (IsFiniteCut G) X Y = (G.IsCut (G.cutEdgeSet X Y) X Y ∧ (G.cutEdgeSet X Y).Finite) := rfl

@[simp, grind =]
theorem isFiniteCut_iff {G : SimpleGraph V} {X Y : Set V} :
    (IsFiniteCut G) X Y ↔ G.IsCut (G.cutEdgeSet X Y) X Y ∧ (G.cutEdgeSet X Y).Finite := Iff.rfl

/-- Swapping the two sides of a finite cut yields a finite cut. -/
theorem IsFiniteCut.symm {G : SimpleGraph V} {X Y : Set V} (h : (IsFiniteCut G) X Y) :
    (IsFiniteCut G) Y X :=
  ⟨by simpa only [G.cutEdgeSet_comm X Y] using h.1.symm, G.cutEdgeSet_comm X Y ▸ h.2⟩

/-- Membership in the right side of a finite cut is equivalent to non-membership in the left
side. -/
theorem IsFiniteCut.mem_right_iff_notMem_left {G : SimpleGraph V} {X Y : Set V}
    (h : (IsFiniteCut G) X Y) (v : V) : v ∈ Y ↔ v ∉ X :=
  h.1.mem_right_iff_notMem_left v

/-- For any finite cut `(X, Y)` of `G`, the set of darts crossing from `X` to `Y` is finite. -/
theorem IsFiniteCut.finite_crossingDarts {G : SimpleGraph V} {X Y : Set V}
    (h : (IsFiniteCut G) X Y) : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}.Finite := by
  have : Finite (G.cutEdgeSet X Y) := h.2.to_subtype
  let toCutEdge : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} → G.cutEdgeSet X Y :=
    fun d ↦ ⟨⟨d.1.edge, d.1.edge_mem⟩, d.1.fst, d.2.1, d.1.snd, d.2.2, rfl⟩
  have hinj : Function.Injective toCutEdge := by
    rintro ⟨d₁, h₁X, h₁Y⟩ ⟨d₂, h₂X, _⟩ heq
    rcases (dart_edge_eq_iff d₁ d₂).mp (congrArg (fun x : G.cutEdgeSet X Y ↦ x.1.1) heq) with
      rfl | rfl
    · rfl
    · exact (h.1.notMem_right_of_mem_left h₂X h₁Y).elim
  exact Set.finite_coe_iff.mp (Finite.of_injective toCutEdge hinj)

private lemma componentCompl_subset_or_subset_of_crossing_subset {G : SimpleGraph V}
    {X Y K : Set V} (hcut : G.IsCut (G.cutEdgeSet X Y) X Y)
    (hK : ∀ d : G.Dart, d.fst ∈ X → d.snd ∈ Y → d.fst ∈ K)
    (C : G.ComponentCompl K) :
    (C : Set V) ⊆ X ∨ (C : Set V) ⊆ Y := by
  have hwalk_same : ∀ {u v : V}, u ∈ C → v ∈ C → u ∈ X → v ∈ X := fun hu hv huX ↦ by
    by_contra hvX
    obtain ⟨p, hp⟩ := C.exists_walk_mem hu hv
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := p.exists_boundary_dart X huX hvX
    exact C.notMem_of_mem (hp d.fst (p.dart_fst_mem_support_of_mem_darts hd_mem))
      (hK d hd_fst ((hcut.mem_right_iff_notMem_left d.snd).mpr hd_snd))
  obtain ⟨u₀, hu₀⟩ := C.nonempty
  rcases hcut.mem_or_mem u₀ with hu₀X | hu₀Y
  · exact Or.inl fun v hv ↦ hwalk_same hu₀ hv hu₀X
  · exact Or.inr fun v hv ↦ (hcut.mem_right_iff_notMem_left v).mpr fun hvX ↦
      hcut.notMem_right_of_mem_left (hwalk_same hv hu₀ hvX) hu₀Y

/-- For any finite cut `(X, Y)` of `G` and any end `ε : G.GraphEnd`, `ε` lives either in `X` or in
`Y`. -/
theorem IsFiniteCut.livesIn_or_livesIn {G : SimpleGraph V} {X Y : Set V}
    (h : (IsFiniteCut G) X Y) (ε : G.GraphEnd) : (GraphEnd.LivesIn ε) X
    ∨ (GraphEnd.LivesIn ε) Y := by
  let D : Set G.Dart := {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}
  have hK : ((fun d : G.Dart ↦ d.fst) '' D).Finite :=
    (IsFiniteCut.finite_crossingDarts h).image (fun d : G.Dart ↦ d.fst)
  rcases componentCompl_subset_or_subset_of_crossing_subset h.1
      (fun d hdX hdY ↦ Set.mem_image_of_mem (fun e : G.Dart ↦ e.fst)
        (show d ∈ D from ⟨hdX, hdY⟩)) (ε.endComponent hK) with hsubX | hsubY
  · exact Or.inl (((GraphEnd.livesIn_endComponent ε) hK).mono hsubX)
  · exact Or.inr (((GraphEnd.livesIn_endComponent ε) hK).mono hsubY)

/-- No graph end can simultaneously live on both sides of a finite cut. -/
theorem IsFiniteCut.not_livesIn_and_livesIn {G : SimpleGraph V} {X Y : Set V}
    (h : (IsFiniteCut G) X Y) (ε : G.GraphEnd) : ¬ ((GraphEnd.LivesIn ε) X
    ∧ (GraphEnd.LivesIn ε) Y) := by
  rintro ⟨hX, hY⟩
  obtain ⟨v, hvX, hvY⟩ := (GraphEnd.LivesIn.inter_nonempty hX) hY
  exact h.1.notMem_right_of_mem_left hvX hvY

/-- On a locally finite graph `G`, any two distinct ends `ε ≠ ζ` are separated by a finite cut
`(X, Y)` such that `ε` lives in `X` and `ζ` lives in `Y`. -/
theorem exists_isFiniteCut_livesIn {G : SimpleGraph V} [G.LocallyFinite]
    {ε ζ : G.GraphEnd} (hne : ε ≠ ζ) :
    ∃ X Y : Set V, (IsFiniteCut G) X Y ∧ (GraphEnd.LivesIn ε) X ∧ (GraphEnd.LivesIn ζ) Y := by
  have hnot_all : ¬ ∀ ⦃K : Set V⦄ (hK : K.Finite), ε.endComponent hK = ζ.endComponent hK :=
    fun hall ↦ hne (GraphEnd.eq_iff_endComponent_eq.mpr hall)
  push Not at hnot_all
  obtain ⟨K, hK, hcomp_ne⟩ := hnot_all
  let C : G.ComponentCompl K := ε.endComponent hK
  let X : Set V := (C : Set V)
  let Y : Set V := Xᶜ
  have hcut : G.IsCut (G.cutEdgeSet X Y) X Y :=
    ⟨Set.union_compl_self X, disjoint_compl_right, rfl⟩
  have hfin_cut : (G.cutEdgeSet X Y).Finite := by
    let S : Set (Sym2 V) := ⋃ v ∈ K, (fun u ↦ s(u, v)) '' G.neighborSet v
    have hS_fin : S.Finite :=
      hK.biUnion fun v _ ↦ (G.neighborSet v).toFinite.image fun u ↦ s(u, v)
    refine (hS_fin.preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨e, he⟩ ⟨u, huX, v, hvY, rfl⟩
    have hadj : G.Adj u v := by simpa using he
    have hvK : v ∈ K := by
      by_contra hv_notK
      exact hvY (ComponentCompl.mem_of_adj u v huX hv_notK hadj)
    exact Set.mem_biUnion hvK ⟨u, hadj.symm, rfl⟩
  have hdisj : Disjoint (C : Set V) (ζ.endComponent hK : Set V) :=
    ComponentCompl.pairwise_disjoint hcomp_ne
  exact ⟨X, Y, ⟨hcut, hfin_cut⟩, (GraphEnd.livesIn_endComponent ε) hK,
    ((GraphEnd.livesIn_endComponent ζ) hK).mono fun _ hz hzX ↦ Set.disjoint_left.mp hdisj hzX hz⟩

end EndsAndFiniteCuts

section QuasiIsometryEnds

variable {V W : Type*}

/-- Quasi-isometric connected locally finite graphs have bijective Halin--Diestel end spaces. -/
theorem nonempty_graphEnd_equiv_of_isQuasiIsometric {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [Fact G.Connected] [Fact H.Connected]
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist H.WithGraphDist) :
    Nonempty (G.GraphEnd ≃ H.GraphEnd) := by
  obtain ⟨_, _, _, hf⟩ := hqi
  exact ⟨G.graphEndEquivEnd.trans ((endEquivOfQuasiIsometry hf).trans H.graphEndEquivEnd.symm)⟩

/-- Quasi-isometric connected locally finite graphs have the same number of ends. -/
theorem endCount_eq_of_isQuasiIsometric_graph {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [Fact G.Connected] [Fact H.Connected]
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist H.WithGraphDist) :
    G.endCount = H.endCount := by
  have : Fact G.Preconnected := ⟨(Fact.out : G.Connected).preconnected⟩
  have : Fact H.Preconnected := ⟨(Fact.out : H.Connected).preconnected⟩
  obtain ⟨e⟩ := nonempty_graphEnd_equiv_of_isQuasiIsometric hqi
  rw [G.endCount_eq_enatCard_graphEnd, H.endCount_eq_enatCard_graphEnd]
  exact ENat.card_congr e

/-- Every connected locally finite graph with `G.endCount = 2` has exactly two distinct ends
`ε ≠ ζ` exhausting `G.GraphEnd`. -/
theorem exists_two_graphEnd_of_endCount_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) :
    ∃ ε ζ : G.GraphEnd, ε ≠ ζ ∧ ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ := by
  classical
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have hcard_enat : ENat.card G.GraphEnd = 2 := by
    rw [← G.endCount_eq_enatCard_graphEnd, hends]
  have hfin : Finite G.GraphEnd := ENat.card_lt_top.mp (by rw [hcard_enat]; decide)
  let _ : Fintype G.GraphEnd := Fintype.ofFinite G.GraphEnd
  have hcard : (Finset.univ : Finset G.GraphEnd).card = 2 := by
    rw [Finset.card_univ]
    have hcoe : ((Fintype.card G.GraphEnd : ℕ) : ℕ∞) = 2 := by
      rw [← ENat.card_eq_coe_fintype_card, hcard_enat]
    exact Nat.cast_injective hcoe
  obtain ⟨ε, ζ, hne, huniv⟩ := Finset.card_eq_two.mp hcard
  exact ⟨ε, ζ, hne, fun ω ↦ by simpa using (huniv ▸ Finset.mem_univ ω : ω ∈ ({ε, ζ} : Finset _))⟩

/-- Every connected locally finite graph quasi-isometric to `ℝ` has combinatorial end count `2`. -/
theorem endCount_eq_two_of_isQuasiIsometric_real {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    G.endCount = 2 := by
  have : Fact (hasse ℤ).Connected := ⟨isTree_hasse_int.connected⟩
  let e : (hasse ℤ).WithGraphDist ≃ᵢ ℤ :=
    { toFun := WithGraphDist.toVert
      invFun := WithGraphDist.ofVert
      left_inv := WithGraphDist.ofVert_toVert
      right_inv := WithGraphDist.toVert_ofVert
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_withGraphDist, realDist_def, dist_hasse_int, Int.dist_eq]
        rcases le_total y.toVert x.toVert with h | h
        · have hz : (((x.toVert - y.toVert).natAbs : ℕ) : ℤ) = x.toVert - y.toVert := by omega
          have hr : ((x.toVert - y.toVert).natAbs : ℝ) = (x.toVert : ℝ) - (y.toVert : ℝ) := by
            simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (Int.cast : ℤ → ℝ) hz
          rw [hr, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
        · have hz : (((x.toVert - y.toVert).natAbs : ℕ) : ℤ) = y.toVert - x.toVert := by omega
          have hr : ((x.toVert - y.toVert).natAbs : ℝ) = (y.toVert : ℝ) - (x.toVert : ℝ) := by
            simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (Int.cast : ℤ → ℝ) hz
          rw [_root_.abs_sub_comm, hr, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))] }
  have hqi_int : Metric.IsQuasiIsometric G.WithGraphDist (hasse ℤ).WithGraphDist :=
    hqi.trans (e.isQuasiIsometric.trans Metric.isQuasiIsometric_int_real).symm
  exact (endCount_eq_of_isQuasiIsometric_graph hqi_int).trans endCount_hasse_int

/-- Every connected locally finite graph quasi-isometric to `ℝ` has exactly two distinct ends
`ε ≠ ζ` exhausting `G.GraphEnd`. -/
theorem exists_two_graphEnd_of_isQuasiIsometric_real {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    ∃ ε ζ : G.GraphEnd, ε ≠ ζ ∧ ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ :=
  exists_two_graphEnd_of_endCount_eq_two (Fact.out : G.Connected)
    (endCount_eq_two_of_isQuasiIsometric_real hqi)

end QuasiIsometryEnds

/-! ### 3. Existence of Lipschitz Harmonic Functions and One-Ended Sharpness -/

section ExistenceMultiEnded

variable {V : Type*}

private lemma connected_induce_dist_le {G : SimpleGraph V} (hconn : G.Connected) (o : V) (n : ℕ) :
    (G.induce {v : V | G.dist o v ≤ n}).Connected := by
  let S : Set V := {v : V | G.dist o v ≤ n}
  have ho : o ∈ S := by simp [S]
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ S), G.dist o a + p.length ≤ n →
      ∃ hb : b ∈ S, (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => exact fun ha _ ↦ ⟨ha, Reachable.rfl⟩
    | @cons a c b hac p' ih =>
      intro ha hlen
      have htri : G.dist o c ≤ G.dist o a + 1 := by
        have ht := hconn.dist_triangle (u := o) (v := a) (w := c)
        rwa [dist_eq_one_iff_adj.mpr hac] at ht
      have hc : c ∈ S := by change G.dist o c ≤ n; rw [Walk.length_cons] at hlen; omega
      obtain ⟨hb, hcb⟩ := ih hc (by rw [Walk.length_cons] at hlen; omega)
      exact ⟨hb, (Adj.reachable (G := G.induce S) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac).trans hcb⟩
  have hreach_o : ∀ u : S, (G.induce S).Reachable ⟨o, ho⟩ u := fun ⟨u, hu⟩ ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o u
    exact (hwalk p ho (by rw [G.dist_self, zero_add, hp]; exact hu)).2
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach_o u).symm.trans (hreach_o v), ⟨⟨o, ho⟩⟩⟩

private lemma exists_mem_support_dist_eq {G : SimpleGraph V} (hconn : G.Connected) (o : V) (n : ℕ) :
    ∀ {a z : V} (w : G.Walk a z), G.dist o a ≤ n → n ≤ G.dist o z →
      ∃ x ∈ w.support, G.dist o x = n
  | a, _, .nil, ha, hz => ⟨a, by simp, le_antisymm ha hz⟩
  | a, _, .cons (v := c) hac w', ha, hz => by
    have htri : G.dist o c ≤ G.dist o a + 1 := by
      have ht := hconn.dist_triangle (u := o) (v := a) (w := c)
      rwa [dist_eq_one_iff_adj.mpr hac] at ht
    by_cases hc : G.dist o c ≤ n
    · obtain ⟨x, hx, hdist⟩ := exists_mem_support_dist_eq hconn o n w' hc hz
      exact ⟨x, List.mem_cons_of_mem a hx, hdist⟩
    · exact ⟨a, by simp, by omega⟩

private lemma exists_mem_componentCompl_dist_eq {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {K : Set V} {C : G.ComponentCompl K} (hC : (C : Set V).Infinite)
    (o : V) {a : V} (ha : a ∈ C) {n : ℕ} (han : G.dist o a ≤ n) :
    ∃ p ∈ C, G.dist o p = n := by
  obtain ⟨z, hzC, hz_gt⟩ := (hC.sdiff (hconn.finite_dist_le o n)).nonempty
  have hnz : n ≤ G.dist o z := by have hlt : ¬ G.dist o z ≤ n := hz_gt; omega
  obtain ⟨w, hw⟩ := C.exists_walk_mem ha hzC
  obtain ⟨p, hp_sup, hp_dist⟩ := exists_mem_support_dist_eq hconn o n w han hnz
  exact ⟨p, hw p hp_sup, hp_dist⟩

private def liftWalkInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (∀ z ∈ w.support, z ∈ S) → (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => .nil
  | u, _, .cons (v := y) hadj w', hu, hv, hsup =>
    .cons (show (G.induce S).Adj ⟨u, hu⟩ ⟨y, hsup y (by simp)⟩ from hadj)
      (liftWalkInduce w' (hsup y (by simp)) hv (fun z hz ↦ hsup z (by simp [hz])))

private lemma walkFlowSum_liftWalkInduce {G : SimpleGraph V} {S : Set V}
    (f : (G.induce S).Dart → ℝ) (F : G.Dart → ℝ)
    (hF : ∀ (d : G.Dart) (h₁ : d.fst ∈ S) (h₂ : d.snd ∈ S),
      F d = f ⟨(⟨d.fst, h₁⟩, ⟨d.snd, h₂⟩), d.adj⟩) :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S)
      (hsup : ∀ z ∈ w.support, z ∈ S),
      (walkFlowSum G) F w = (walkFlowSum (G.induce S)) f (liftWalkInduce w hu hv hsup)
  | _, _, .nil, _, _, _ => rfl
  | u, _, .cons (v := y) hadj w', hu, hv, hsup => by
    have hy : y ∈ S := hsup y (by simp)
    simp only [liftWalkInduce, walkFlowSum_cons, hF ⟨(u, y), hadj⟩ hu hy,
      walkFlowSum_liftWalkInduce f F hF w' hy hv (fun z hz ↦ hsup z (by simp [hz]))]

private lemma sum_cut_ball_eq_one {G : SimpleGraph V} {S X : Set V} [Finite S]
    [(G.induce S).LocallyFinite] {p q : S} {f_n : (G.induce S).Dart → ℝ}
    (hcurr : (IsElectricalCurrent (G.induce S)) p q 1 f_n)
    (hpX : p.1 ∈ X) (hqY : q.1 ∈ Xᶜ)
    {D₀ : Finset G.Dart} (hD₀ : ∀ d : G.Dart, d ∈ D₀ ↔ d.fst ∈ X ∧ d.snd ∈ Xᶜ)
    (hD_in : ∀ d ∈ D₀, d.fst ∈ S ∧ d.snd ∈ S)
    {F_n : G.Dart → ℝ}
    (hFn : ∀ d (hd : d ∈ D₀), F_n d =
      f_n ⟨(⟨d.fst, (hD_in d hd).1⟩, ⟨d.snd, (hD_in d hd).2⟩), d.adj⟩) :
    ∑ d ∈ D₀, F_n d = 1 := by
  classical
  cases nonempty_fintype S
  rcases isElectricalCurrent_iff (G.induce S) p q 1 f_n |>.mp hcurr with
    ⟨⟨_, hanti, hknl⟩, _, hfp, _⟩
  let A : Finset S := Finset.univ.filter fun u : S ↦ u.1 ∈ X
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpX⟩
  have hq_notA : q ∉ A := fun hqA ↦ hqY (Finset.mem_filter.mp hqA).2
  have hnet_sum : ∑ u ∈ A, (netFlow (G.induce S)) f_n u = 1 := by
    rw [Finset.sum_eq_single p (fun u hu hup ↦ ?_) (fun hnot ↦ (hnot hpA).elim), hfp]
    exact (isKirchhoffNodeAt_iff (G.induce S) f_n u).mp (hknl u hup fun heq ↦ hq_notA (heq ▸ hu))
  have hbd := sum_netFlow_finset_eq_sum_boundary hanti A
  rw [hnet_sum, ← Finset.sum_product'] at hbd
  rw [hbd]
  let prodFilt := (A ×ˢ Aᶜ).filter fun uz : S × S ↦ (G.induce S).Adj uz.1 uz.2
  have hfilt : (∑ uz ∈ A ×ˢ Aᶜ,
      if h : (G.induce S).Adj uz.1 uz.2 then f_n ⟨(uz.1, uz.2), h⟩ else 0) =
      ∑ uz ∈ prodFilt,
        if h : (G.induce S).Adj uz.1 uz.2 then f_n ⟨(uz.1, uz.2), h⟩ else 0 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun uz _ huz ↦
      dite_eq_right fun hadj ↦ huz (Finset.mem_filter.mpr ⟨‹_›, hadj⟩)).symm
  rw [hfilt]
  refine Finset.sum_bij
    (fun d hd ↦ (⟨d.fst, (hD_in d hd).1⟩, ⟨d.snd, (hD_in d hd).2⟩))
    (fun d hd ↦ ?_)
    (fun d₁ _ d₂ _ heq ↦ Dart.ext d₁ d₂ (Prod.ext (congrArg (fun x ↦ x.1.1) heq)
      (congrArg (fun x ↦ x.2.1) heq)))
    (fun uz huz ↦ ?_)
    (fun d hd ↦ ?_)
  · obtain ⟨hdX, hdY⟩ := (hD₀ d).mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, d.adj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdX⟩
    · rw [Finset.mem_compl, Finset.mem_filter]
      exact fun ⟨_, hdX'⟩ ↦ hdY hdX'
  · obtain ⟨hmem_prod, hadj⟩ := Finset.mem_filter.mp huz
    obtain ⟨huA, hzAc⟩ := Finset.mem_product.mp hmem_prod
    have huX : uz.1.1 ∈ X := (Finset.mem_filter.mp huA).2
    have hzY : uz.2.1 ∈ Xᶜ := fun hzX ↦
      Finset.mem_compl.mp hzAc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩)
    exact ⟨⟨(uz.1.1, uz.2.1), hadj⟩, (hD₀ _).mpr ⟨huX, hzY⟩,
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · have hadjB : (G.induce S).Adj ⟨d.fst, (hD_in d hd).1⟩ ⟨d.snd, (hD_in d hd).2⟩ := d.adj
    rw [hFn d hd, dite_eq_left hadjB]

private lemma tendsto_sum_finset {α β : Type*} (l : Filter α) (s : Finset β)
    {g : β → α → ℝ} {b : β → ℝ}
    (hg : ∀ x ∈ s, Filter.Tendsto (g x) l (nhds (b x))) :
    Filter.Tendsto (fun a ↦ ∑ x ∈ s, g x a) l (nhds (∑ x ∈ s, b x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert x s hxs ih =>
    simp only [Finset.sum_insert hxs]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private lemma exists_two_infinite_componentCompl {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : 1 < G.endCount) (o : V) :
    ∃ (K₀ : Finset V) (C₁ C₂ : G.ComponentCompl (K₀ : Set V)) (a₁ a₂ : V)
      (n₀ : ℕ) (D₀ : Finset G.Dart),
      (C₁ : Set V).Infinite ∧ (C₂ : Set V).Infinite ∧ (C₂ : Set V) ⊆ (C₁ : Set V)ᶜ ∧
      a₁ ∈ C₁ ∧ a₂ ∈ C₂ ∧ G.dist o a₁ ≤ n₀ ∧ G.dist o a₂ ≤ n₀ ∧
      (∀ d : G.Dart, d ∈ D₀ ↔ d.fst ∈ (C₁ : Set V) ∧ d.snd ∈ (C₁ : Set V)ᶜ) ∧
      (∀ d ∈ D₀, G.dist o d.fst ≤ n₀ + 1 ∧ G.dist o d.snd ≤ n₀) := by
  classical
  have hexK₀ : ∃ K₀ : Finset V,
      1 < ENat.card {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} := by
    by_contra hall; push Not at hall; exact hends.not_ge (endCount_le_iff.mpr hall)
  obtain ⟨K₀, hK₀⟩ := hexK₀
  have hnt : Nontrivial {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hK₀.not_ge ENat.card_le_one
  obtain ⟨⟨C₁, hC₁_inf⟩, ⟨C₂, hC₂_inf⟩, hC_ne⟩ :=
    @exists_pair_ne {C : G.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} hnt
  obtain ⟨a₁, ha₁⟩ := C₁.nonempty
  obtain ⟨a₂, ha₂⟩ := C₂.nonempty
  let n₀ : ℕ := max (K₀.sup (G.dist o)) (max (G.dist o a₁) (G.dist o a₂))
  have hK₀_le : ∀ v ∈ K₀, G.dist o v ≤ n₀ := fun v hv ↦
    (Finset.le_sup (f := G.dist o) hv).trans (le_max_left _ _)
  have hC₂_sub_Y : (C₂ : Set V) ⊆ (C₁ : Set V)ᶜ := fun v hv hvX ↦
    Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint fun h ↦ hC_ne (Subtype.ext h)) hvX hv
  let D_cut : Set G.Dart := {d : G.Dart | d.fst ∈ (C₁ : Set V) ∧ d.snd ∈ (C₁ : Set V)ᶜ}
  have hD_cut_dist : ∀ d ∈ D_cut, G.dist o d.fst ≤ n₀ + 1 ∧ G.dist o d.snd ≤ n₀ := by
    rintro d ⟨hdX, hdY⟩
    have hsnd_K₀ : d.snd ∈ K₀ := by
      by_contra hnot
      exact hdY (ComponentCompl.mem_of_adj d.fst d.snd hdX (Finset.mem_coe.not.mpr hnot) d.adj)
    have htri : G.dist o d.fst ≤ G.dist o d.snd + 1 := by
      have ht := hconn.dist_triangle (u := o) (v := d.snd) (w := d.fst)
      rwa [dist_eq_one_iff_adj.mpr d.adj.symm] at ht
    exact ⟨htri.trans (Nat.add_le_add_right (hK₀_le d.snd hsnd_K₀) 1), hK₀_le d.snd hsnd_K₀⟩
  have hD_cut_fin : D_cut.Finite :=
    (((hconn.finite_dist_le o (n₀ + 1)).prod (hconn.finite_dist_le o (n₀ + 1))).preimage
      (fun d₁ _ d₂ _ h ↦ Dart.ext d₁ d₂ h)).subset
      fun d hd ↦ ⟨(hD_cut_dist d hd).1, (hD_cut_dist d hd).2.trans (Nat.le_succ _)⟩
  exact ⟨K₀, C₁, C₂, a₁, a₂, n₀, hD_cut_fin.toFinset, hC₁_inf, hC₂_inf, hC₂_sub_Y, ha₁, ha₂,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    fun _ ↦ hD_cut_fin.mem_toFinset, fun d hd ↦ hD_cut_dist d (hD_cut_fin.mem_toFinset.mp hd)⟩

private lemma exists_nonzero_bounded_flow_of_one_lt_endCount {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hends : 1 < G.endCount) :
    ∃ f : G.Dart → ℝ, (IsSourcelessFlow G) f ∧ (IsKirchhoffCycle G) f ∧
      (∀ d : G.Dart, |f d| ≤ 1) ∧ ∃ d₀ : G.Dart, f d₀ ≠ 0 := by
  classical
  let o : V := hconn.nonempty.some
  obtain ⟨K₀, C₁, C₂, a₁, a₂, n₀, D₀, hC₁_inf, hC₂_inf, hC₂_sub_Y, ha₁, ha₂, ha₁_le, ha₂_le,
    hD₀_mem, hD₀_dist⟩ := exists_two_infinite_componentCompl hconn hends o
  let X : Set V := (C₁ : Set V)
  let ballSet : ℕ → Set V := fun n ↦ {v : V | G.dist o v ≤ n}
  let B : ∀ n : ℕ, SimpleGraph (ballSet n) := fun n ↦ G.induce (ballSet n)
  let _ : ∀ n : ℕ, Finite (ballSet n) := fun n ↦ (hconn.finite_dist_le o n).to_subtype
  let _ : ∀ n : ℕ, (B n).LocallyFinite := fun _ _ ↦ Fintype.ofFinite _
  have hex_curr : ∀ n : ℕ, n₀ + 2 ≤ n →
      ∃ (p q : ballSet n) (f_n : (B n).Dart → ℝ),
        p.1 ∈ X ∧ q.1 ∈ Xᶜ ∧ G.dist o p.1 = n ∧ G.dist o q.1 = n ∧
        (IsElectricalCurrent (B n)) p q 1 f_n := fun n hn ↦ by
    have hn₀n : n₀ ≤ n := by omega
    obtain ⟨p₁, hp₁C, hp₁d⟩ :=
      exists_mem_componentCompl_dist_eq hconn hC₁_inf o ha₁ (ha₁_le.trans hn₀n)
    obtain ⟨q₁, hq₁C, hq₁d⟩ :=
      exists_mem_componentCompl_dist_eq hconn hC₂_inf o ha₂ (ha₂_le.trans hn₀n)
    have hqY : q₁ ∈ Xᶜ := hC₂_sub_Y hq₁C
    have hpq : (⟨p₁, hp₁d.le⟩ : ballSet n) ≠ ⟨q₁, hq₁d.le⟩ := fun heq ↦ by
      have hpq₁ : p₁ = q₁ := congrArg Subtype.val heq
      exact hqY (hpq₁ ▸ hp₁C)
    obtain ⟨f_n, hf_n⟩ :=
      exists_isElectricalCurrent_one_of_connected (connected_induce_dist_le hconn o n) hpq
    exact ⟨⟨p₁, hp₁d.le⟩, ⟨q₁, hq₁d.le⟩, f_n, hp₁C, hqY, hp₁d, hq₁d, hf_n⟩
  let F : ℕ → G.Dart → Set.Icc (-1 : ℝ) 1 := fun n d ↦
    if hn : n₀ + 2 ≤ n then
      if hd : d.fst ∈ ballSet n ∧ d.snd ∈ ballSet n then
        ⟨(hex_curr n hn).choose_spec.choose_spec.choose ⟨(⟨d.fst, hd.1⟩, ⟨d.snd, hd.2⟩), d.adj⟩,
          abs_le.mp (abs_le_one_of_isElectricalCurrent_one
            (hex_curr n hn).choose_spec.choose_spec.choose_spec.2.2.2.2 _)⟩
      else ⟨0, by norm_num⟩
    else ⟨0, by norm_num⟩
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  obtain ⟨F_lim, -, hF_lim⟩ := isCompact_univ.ultrafilter_le_nhds (U.map F) (by simp)
  let f : G.Dart → ℝ := fun d ↦ (F_lim d).1
  have htendsto_coord : ∀ d : G.Dart, Filter.Tendsto (fun n ↦ (F n d : ℝ)) (U : Filter ℕ)
      (nhds (f d)) := fun d ↦ by
    have hcont : Continuous (fun g : G.Dart → Set.Icc (-1 : ℝ) 1 ↦ (g d : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply d)
    exact hcont.continuousAt.tendsto.comp hF_lim
  have heq_of_ev : ∀ {g : ℕ → ℝ} {a b : ℝ},
      Filter.Tendsto g (U : Filter ℕ) (nhds a) → (∀ᶠ n in Filter.atTop, g n = b) → a = b :=
    fun htg hev ↦ tendsto_nhds_unique htg (tendsto_const_nhds.congr'
      ((hev.filter_mono (Ultrafilter.of_le Filter.atTop)).mono fun _ h ↦ h.symm))
  have hf_anti : IsAntisymmFlow G f := (isAntisymmFlow_iff G f).mpr fun d ↦ by
    have hsum0 : f d.symm + f d = 0 := by
      refine heq_of_ev ((htendsto_coord d.symm).add (htendsto_coord d))
        (Filter.eventually_atTop.mpr ⟨max (n₀ + 2) (max (G.dist o d.fst) (G.dist o d.snd)),
          fun n hn ↦ ?_⟩)
      have hn0 : n₀ + 2 ≤ n := (le_max_left _ _).trans hn
      have hd1 : d.fst ∈ ballSet n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hd2 : d.snd ∈ ballSet n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hd_in : d.fst ∈ ballSet n ∧ d.snd ∈ ballSet n := ⟨hd1, hd2⟩
      have hd_symm_in : d.symm.fst ∈ ballSet n ∧ d.symm.snd ∈ ballSet n := ⟨hd2, hd1⟩
      have hcurr := (hex_curr n hn0).choose_spec.choose_spec.choose_spec.2.2.2.2
      have hsymm := (isElectricalCurrent_iff (B n) _ _ 1 _ |>.mp hcurr).1.2.1
        ⟨(⟨d.fst, hd1⟩, ⟨d.snd, hd2⟩), d.adj⟩
      simp only [F, hn0, hd_in, hd_symm_in, ↓reduceDIte]
      change (hex_curr n hn0).choose_spec.choose_spec.choose
          (⟨(⟨d.fst, hd1⟩, ⟨d.snd, hd2⟩), d.adj⟩ : (B n).Dart).symm +
        (hex_curr n hn0).choose_spec.choose_spec.choose
          ⟨(⟨d.fst, hd1⟩, ⟨d.snd, hd2⟩), d.adj⟩ = 0
      linarith
    linarith
  have hf_knl : ∀ v : V, (IsKirchhoffNodeAt G) f v := fun v ↦ by
    rw [isKirchhoffNodeAt_iff, netFlow_def]
    refine heq_of_ev (tendsto_sum_finset (U : Filter ℕ) _ fun y _ ↦ htendsto_coord _)
      (Filter.eventually_atTop.mpr ⟨max (n₀ + 2) (G.dist o v + 2), fun n hn ↦ ?_⟩)
    have hn0 : n₀ + 2 ≤ n := (le_max_left _ _).trans hn
    have hvn : G.dist o v + 2 ≤ n := (le_max_right _ _).trans hn
    have hv_in : v ∈ ballSet n := by change G.dist o v ≤ n; omega
    let f_n := (hex_curr n hn0).choose_spec.choose_spec.choose
    obtain ⟨_, _, hpd, hqd, hcurr⟩ := (hex_curr n hn0).choose_spec.choose_spec.choose_spec
    rcases isElectricalCurrent_iff (B n) _ _ 1 f_n |>.mp hcurr with ⟨⟨_, _, hknl⟩, _, _, _⟩
    have hvp : (⟨v, hv_in⟩ : ballSet n) ≠ _ := fun heq ↦ by
      have hv_eq : G.dist o v = n := (congrArg (fun u : ballSet n ↦ G.dist o u.1) heq).trans hpd
      omega
    have hvq : (⟨v, hv_in⟩ : ballSet n) ≠ _ := fun heq ↦ by
      have hv_eq : G.dist o v = n := (congrArg (fun u : ballSet n ↦ G.dist o u.1) heq).trans hqd
      omega
    rw [← (isKirchhoffNodeAt_iff (B n) f_n ⟨v, hv_in⟩).mp (hknl ⟨v, hv_in⟩ hvp hvq), netFlow_def]
    have hnb_in : ∀ y ∈ G.neighborFinset v, y ∈ ballSet n := fun y hy ↦ by
      have ht := hconn.dist_triangle (u := o) (v := v) (w := y)
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v y).mp hy)] at ht
      change G.dist o y ≤ n; omega
    refine Finset.sum_bij
      (fun y _ ↦ ⟨⟨y.1, hnb_in y.1 y.2⟩,
        ((B n).mem_neighborFinset ⟨v, hv_in⟩ _).mpr ((G.mem_neighborFinset v y.1).mp y.2)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) heq))
      (fun z _ ↦ ⟨⟨z.1.1, (G.mem_neighborFinset v z.1.1).mpr
        (((B n).mem_neighborFinset ⟨v, hv_in⟩ z.1).mp z.2)⟩, Finset.mem_attach _ _,
        Subtype.ext (Subtype.ext rfl)⟩)
      (fun y _ ↦ by dsimp only [F]; rw [dite_eq_left hn0, dite_eq_left ⟨hv_in, hnb_in y.1 y.2⟩])
  have hf_kcl : IsKirchhoffCycle G f := (isKirchhoffCycle_iff G f).mpr fun x w ↦ by
    have hwalk_tendsto : ∀ {a b : V} (r : G.Walk a b),
        Filter.Tendsto (fun n ↦ (walkFlowSum G) (fun d ↦ (F n d : ℝ)) r) (U : Filter ℕ)
          (nhds ((walkFlowSum G) f r)) := by
      intro a b r; induction r with
      | nil => exact tendsto_const_nhds
      | cons _ _ ih => simp only [walkFlowSum_cons]; exact (htendsto_coord _).add ih
    refine heq_of_ev (hwalk_tendsto w) (Filter.eventually_atTop.mpr
      ⟨max (n₀ + 2) (w.support.toFinset.sup (G.dist o)), fun n hn ↦ ?_⟩)
    have hn0 : n₀ + 2 ≤ n := (le_max_left _ _).trans hn
    have hsup : ∀ z ∈ w.support, z ∈ ballSet n := fun z hz ↦
      (Finset.le_sup (f := G.dist o) (List.mem_toFinset.mpr hz)).trans ((le_max_right _ _).trans hn)
    let f_n := (hex_curr n hn0).choose_spec.choose_spec.choose
    have hcurr := (hex_curr n hn0).choose_spec.choose_spec.choose_spec.2.2.2.2
    rw [walkFlowSum_liftWalkInduce (S := ballSet n) f_n (fun d ↦ (F n d : ℝ))
      (fun (d : G.Dart) h₁ h₂ ↦ by dsimp only [F]; rw [dite_eq_left hn0, dite_eq_left ⟨h₁, h₂⟩])
      w (hsup x w.start_mem_support) (hsup x w.start_mem_support) hsup]
    exact (isKirchhoffCycle_iff (B n) f_n).mp
      ((isElectricalCurrent_iff (B n) _ _ 1 f_n |>.mp hcurr).2.1) _ _
  have hf_cut_one : ∑ d ∈ D₀, f d = 1 :=
    heq_of_ev (tendsto_sum_finset (U : Filter ℕ) D₀ fun d _ ↦ htendsto_coord d)
      (Filter.eventually_atTop.mpr ⟨n₀ + 2, fun n hn ↦ by
        obtain ⟨hpX, hqY, _, _, hcurr⟩ := (hex_curr n hn).choose_spec.choose_spec.choose_spec
        have hD_in : ∀ d ∈ D₀, d.fst ∈ ballSet n ∧ d.snd ∈ ballSet n := fun d hd ↦ by
          obtain ⟨h1, h2⟩ := hD₀_dist d hd
          exact ⟨by change G.dist o d.fst ≤ n; omega, by change G.dist o d.snd ≤ n; omega⟩
        exact sum_cut_ball_eq_one hcurr hpX hqY hD₀_mem hD_in
          (fun d hd ↦ by dsimp only [F]; rw [dite_eq_left hn, dite_eq_left (hD_in d hd)])⟩)
  have hex_ne : ∃ d₀ ∈ D₀, f d₀ ≠ 0 := by
    by_contra hall0; push Not at hall0; rw [Finset.sum_eq_zero hall0] at hf_cut_one
    norm_num at hf_cut_one
  obtain ⟨d₀, _, hd₀_ne⟩ := hex_ne
  exact ⟨f, (isSourcelessFlow_iff G f).mpr ⟨hf_anti, hf_knl⟩, hf_kcl,
    fun d ↦ abs_le.mpr (F_lim d).2, d₀, hd₀_ne⟩

/-- Every connected locally finite graph `G` with `1 < G.endCount` admits a non-constant Lipschitz
harmonic function `h : V → ℝ` whose differences across edges have magnitude at most `1`. -/
theorem exists_nonconst_lipschitzHarmonic_of_one_lt_endCount {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hends : 1 < G.endCount) :
    ∃ h : V → ℝ, h ∈ LipschitzHarmonic G ∧
      (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1) ∧
      ∃ x y : V, h x ≠ h y := by
  obtain ⟨f, hsf, hkcl, hf_bound, d₀, hd₀_ne⟩ :=
    exists_nonzero_bounded_flow_of_one_lt_endCount hconn hends
  obtain ⟨h, hh, -⟩ := exists_isOhmPair_grounded hconn ((isSourcelessFlow_iff G f).mp hsf).1
    hkcl hconn.nonempty.some
  have hfeq : f = ohmDual G h := funext ((isOhmPair_iff G f h).mp hh)
  have hharm : G.IsHarmonic h :=
    (isHarmonic_iff_isSourcelessFlow_ohmDual G h).mpr (hfeq ▸ hsf)
  have hlip_one : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1 := fun u v hadj ↦ by
    have hd : f ⟨(u, v), hadj⟩ = h u - h v := by rw [hfeq, ohmDual_apply]
    exact hd ▸ hf_bound ⟨(u, v), hadj⟩
  refine ⟨h, G.mem_lipschitzHarmonic.mpr ⟨hharm, ⟨1, zero_le_one, hlip_one⟩⟩, hlip_one,
    d₀.fst, d₀.snd, fun heq ↦ hd₀_ne ?_⟩
  rw [hfeq, ohmDual_apply, heq, sub_self]

/-- Corollary of `exists_nonconst_lipschitzHarmonic_of_one_lt_endCount` phrased in terms of
`[Nontrivial G.GraphEnd]`. -/
theorem exists_nonconst_lipschitzHarmonic_of_nontrivial_graphEnd {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) [Nontrivial G.GraphEnd] :
    ∃ h : V → ℝ, h ∈ LipschitzHarmonic G ∧
      (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1) ∧
      ∃ x y : V, h x ≠ h y := by
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne G.GraphEnd
  have hinj : Function.Injective (fun x : Bool ↦ if x then a else b) := by
    rintro (_ | _) (_ | _) h <;> simp_all
  have hle : (2 : ℕ∞) ≤ G.endCount := by
    rw [G.endCount_eq_enatCard_graphEnd]
    simpa using ENat.card_le_card_of_injective hinj
  exact exists_nonconst_lipschitzHarmonic_of_one_lt_endCount hconn
    (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hle)

end ExistenceMultiEnded

section OneEndedSharpness

/-- Adjacency in the one-way infinite path `SimpleGraph.hasse ℕ`: two natural numbers are adjacent
if and only if they differ by `1`. -/
theorem hasse_nat_adj_iff {m n : ℕ} : (hasse ℕ).Adj m n ↔ m + 1 = n ∨ n + 1 = m := by
  simp [hasse_adj, Nat.covBy_iff_add_one_eq]

/-- Local finiteness of the one-way infinite path `SimpleGraph.hasse ℕ`. -/
noncomputable scoped instance instLocallyFiniteHasseNat :
    (hasse ℕ).LocallyFinite := fun m ↦ by
  refine (((Set.finite_singleton (m + 1)).insert (m - 1)).subset fun n hn ↦ ?_).fintype
  rcases hasse_nat_adj_iff.mp hn with h | h <;> simp <;> omega

/-- The one-way infinite path `SimpleGraph.hasse ℕ` is connected. -/
theorem connected_hasse_nat : (hasse ℕ).Connected := by
  have hreach : ∀ n : ℕ, (hasse ℕ).Reachable 0 n :=
    Nat.rec .rfl fun n ih ↦ ih.trans (hasse_nat_adj_iff.mpr (.inl rfl)).reachable
  exact ⟨fun m n ↦ (hreach m).symm.trans (hreach n)⟩

/-- The one-way infinite path `SimpleGraph.hasse ℕ` has combinatorial end count `1`. -/
theorem endCount_hasse_nat : (hasse ℕ).endCount = 1 := by
  have : Fact (hasse ℕ).Preconnected := ⟨connected_hasse_nat.preconnected⟩
  let r : Unit → (hasse ℕ).Ray :=
    fun _ ↦ ⟨id, Function.injective_id, fun n ↦ hasse_nat_adj_iff.mpr (.inl rfl)⟩
  simpa using endCount_eq_of_ray_decomposition (hasse ℕ) ∅ r
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (by ext n; simp [r])
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)

/-- The one-way infinite path `SimpleGraph.hasse ℕ` is one-ended. -/
theorem isOneEnded_hasse_nat : (hasse ℕ).IsOneEnded := by
  have : Fact (hasse ℕ).Preconnected := ⟨connected_hasse_nat.preconnected⟩
  exact (endCount_eq_one_iff_isOneEnded (hasse ℕ)).mp endCount_hasse_nat

/-- Sharpness of `1 < G.endCount`: every harmonic function on the connected, locally finite,
`1`-ended graph `SimpleGraph.hasse ℕ` is constant. -/
theorem eq_const_of_isHarmonic_hasse_nat {h : ℕ → ℝ} (hh : (hasse ℕ).IsHarmonic h) (x y : ℕ) :
    h x = h y := by
  have hnb0 : (hasse ℕ).neighborFinset 0 = {1} := by
    ext k; simp only [mem_neighborFinset, hasse_nat_adj_iff, Finset.mem_singleton]; omega
  have hnb_succ : ∀ n : ℕ, (hasse ℕ).neighborFinset (n + 1) = {n, n + 2} := fun n ↦ by
    ext k
    simp only [mem_neighborFinset, hasse_nat_adj_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h01 : h 1 = h 0 := by
    have hv0 := (isHarmonicAtVertex_iff (hasse ℕ) h 0).mp
      ((isHarmonic_iff_forall_isHarmonicAtVertex (hasse ℕ) h).mp hh 0)
    rw [← card_neighborFinset_eq_degree, hnb0, Finset.card_singleton, Nat.cast_one, one_mul,
      Finset.sum_singleton] at hv0
    exact hv0.symm
  have hpair : ∀ n : ℕ, h n = h 0 ∧ h (n + 1) = h 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, h01⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hvn := (isHarmonicAtVertex_iff (hasse ℕ) h (n + 1)).mp
        ((isHarmonic_iff_forall_isHarmonicAtVertex (hasse ℕ) h).mp hh (n + 1))
      have hne : n ≠ n + 2 := by omega
      rw [← card_neighborFinset_eq_degree, hnb_succ n, Finset.card_pair hne,
        Finset.sum_pair hne] at hvn
      push_cast at hvn
      linarith [ih.1, ih.2]
  exact (hpair x).1.trans (hpair y).1.symm

/-- Every Lipschitz harmonic function on `SimpleGraph.hasse ℕ` is constant. -/
theorem eq_const_of_mem_lipschitzHarmonic_hasse_nat {h : ℕ → ℝ}
    (hh : h ∈ LipschitzHarmonic (hasse ℕ)) (x y : ℕ) :
    h x = h y :=
  eq_const_of_isHarmonic_hasse_nat ((hasse ℕ).mem_lipschitzHarmonic.mp hh).1 x y

end OneEndedSharpness

/-! ### 4. Cut Flows and Sign-Invariance on Two-Ended Graphs -/

section CutFlowAlgebra

variable {V : Type*}

/-- Total flow `f(X, Y) = ∑_{x ∈ X, y ∈ Y, x ~ y} f(x, y)` of an oriented edge function
`f : G.Dart → ℝ` across darts from `X` to `Y`. -/
noncomputable def cutFlow (G : SimpleGraph V) (f : G.Dart → ℝ) (X Y : Set V) : ℝ := by
  classical
  exact ∑ᶠ d : G.Dart, if d.fst ∈ X ∧ d.snd ∈ Y then f d else 0

theorem cutFlow_def (G : SimpleGraph V) (f : G.Dart → ℝ) (X Y : Set V)
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] :
    (cutFlow G) f X Y = ∑ᶠ d : G.Dart, if d.fst ∈ X ∧ d.snd ∈ Y then f d else 0 := by
  unfold cutFlow
  exact finsum_congr fun _ ↦ by split_ifs <;> rfl

/-- Evaluation of `SimpleGraph.cutFlow` as a finite sum over any `Finset G.Dart` containing all
crossing darts from `X` to `Y`. -/
theorem cutFlow_eq_sum {G : SimpleGraph V} (f : G.Dart → ℝ) {X Y : Set V}
    [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (s : Finset G.Dart) (hs : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} ⊆ (s : Set G.Dart)) :
    (cutFlow G) f X Y = ∑ d ∈ s, if d.fst ∈ X ∧ d.snd ∈ Y then f d else 0 := by
  rw [cutFlow_def]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ hs ?_
  by_contra hnot
  exact Function.mem_support.mp hd (ite_eq_right hnot)

@[simp, grind =]
theorem cutFlow_zero (G : SimpleGraph V) (X Y : Set V) :
    (cutFlow G) 0 X Y = 0 := by
  classical
  simp [cutFlow_def]

/-- Additivity of `SimpleGraph.cutFlow` on any finite cut `(X, Y)`. -/
theorem cutFlow_add {G : SimpleGraph V} {X Y : Set V} (hXY : (IsFiniteCut G) X Y)
    (f g : G.Dart → ℝ) :
    (cutFlow G) (f + g) X Y = (cutFlow G) f X Y + (cutFlow G) g X Y := by
  classical
  let s := (IsFiniteCut.finite_crossingDarts hXY).toFinset
  have hs : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} ⊆ (s : Set G.Dart) :=
    fun _ hd ↦ (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr hd
  rw [cutFlow_eq_sum (f + g) s hs, cutFlow_eq_sum f s hs, cutFlow_eq_sum g s hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

@[simp, grind =]
theorem cutFlow_neg (G : SimpleGraph V) (f : G.Dart → ℝ) (X Y : Set V) :
    (cutFlow G) (-f) X Y = -(cutFlow G) f X Y := by
  classical
  rw [cutFlow_def, cutFlow_def, ← finsum_neg_distrib]
  refine finsum_congr fun d ↦ ?_
  split_ifs <;> simp

/-- Subtraction linearity of `SimpleGraph.cutFlow` on any finite cut `(X, Y)`. -/
theorem cutFlow_sub {G : SimpleGraph V} {X Y : Set V} (hXY : (IsFiniteCut G) X Y)
    (f g : G.Dart → ℝ) :
    (cutFlow G) (f - g) X Y = (cutFlow G) f X Y - (cutFlow G) g X Y := by
  rw [sub_eq_add_neg, cutFlow_add hXY, cutFlow_neg, sub_eq_add_neg]

/-- Scalar-multiplication linearity of `SimpleGraph.cutFlow`. -/
theorem cutFlow_smul (G : SimpleGraph V) (c : ℝ) (f : G.Dart → ℝ) (X Y : Set V) :
    (cutFlow G) (c • f) X Y = c * (cutFlow G) f X Y := by
  classical
  rw [cutFlow_def, cutFlow_def, mul_finsum]
  refine finsum_congr fun d ↦ ?_
  split_ifs <;> simp

/-- Reversing the sides of a finite cut negates `SimpleGraph.cutFlow` for any antisymmetric flow. -/
theorem cutFlow_swap {G : SimpleGraph V} {f : G.Dart → ℝ} {X Y : Set V}
    (hXY : (IsFiniteCut G) X Y) (hf : (IsAntisymmFlow G) f) :
    (cutFlow G) f Y X = -(cutFlow G) f X Y := by
  classical
  let sX := (IsFiniteCut.finite_crossingDarts hXY).toFinset
  let sY := hXY.symm.finite_crossingDarts.toFinset
  rw [cutFlow_eq_sum f sY (fun _ hd ↦ hXY.symm.finite_crossingDarts.mem_toFinset.mpr hd),
    cutFlow_eq_sum f sX (fun _ hd ↦ (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr hd),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun d _ ↦ d.symm)
    (fun d hd ↦ ?_)
    (fun _ _ _ _ heq ↦ Function.Involutive.injective Dart.symm_symm heq)
    (fun d hd ↦ ⟨d.symm, ?_, d.symm_symm⟩)
    (fun d hd ↦ ?_)
  · obtain ⟨hY, hX⟩ := hXY.symm.finite_crossingDarts.mem_toFinset.mp hd
    exact (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr ⟨hX, hY⟩
  · obtain ⟨hX, hY⟩ := (IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mp hd
    exact hXY.symm.finite_crossingDarts.mem_toFinset.mpr ⟨hY, hX⟩
  · obtain ⟨hY, hX⟩ := hXY.symm.finite_crossingDarts.mem_toFinset.mp hd
    have hanti := (isAntisymmFlow_iff G f).mp hf d
    have hsymm : d.symm.fst ∈ X ∧ d.symm.snd ∈ Y := ⟨hX, hY⟩
    have horig : d.fst ∈ Y ∧ d.snd ∈ X := ⟨hY, hX⟩
    simp only [horig, hsymm, and_self, ↓reduceIte, hanti, neg_neg]

/-- Moving a single vertex `v ∈ Y` across a finite cut `(X, Y)` of a locally finite graph preserves
`SimpleGraph.IsFiniteCut`. -/
theorem IsFiniteCut.insert_sdiff_singleton {G : SimpleGraph V} [G.LocallyFinite]
    {X Y : Set V} (hXY : (IsFiniteCut G) X Y) {v : V} (hv : v ∈ Y) :
    (IsFiniteCut G) (insert v X) (Y \ {v}) := by
  have hunion : insert v X ∪ (Y \ {v}) = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hzv : z = v
    · exact Or.inl (Or.inl hzv)
    · exact (hXY.1.mem_or_mem z).imp Or.inr fun hzY ↦ ⟨hzY, hzv⟩
  have hdisj : Disjoint (insert v X) (Y \ {v}) := by
    rw [Set.disjoint_left]
    rintro z (rfl | hzX) ⟨hzY, hzv⟩
    · exact hzv rfl
    · exact hXY.1.notMem_right_of_mem_left hzX hzY
  have hfin : (G.cutEdgeSet (insert v X) (Y \ {v})).Finite := by
    let Ev : Set (Sym2 V) := (fun u ↦ s(v, u)) '' G.neighborSet v
    have hEv : (Subtype.val ⁻¹' Ev : Set G.edgeSet).Finite :=
      ((G.neighborSet v).toFinite.image fun u ↦ s(v, u)).preimage Subtype.val_injective.injOn
    refine (hXY.2.union hEv).subset ?_
    rintro ⟨e, he⟩ ⟨a, rfl | haX, b, ⟨hbY, _⟩, rfl⟩
    · exact Or.inr ⟨b, by simpa using he, rfl⟩
    · exact Or.inl ⟨a, haX, b, hbY, rfl⟩
  exact ⟨⟨hunion, hdisj, rfl⟩, hfin⟩

/-- Moving a single vertex `v ∈ Y` from `Y` to `X` adds `G.netFlow f v` to `G.cutFlow f X Y` for
any antisymmetric flow `f` on a locally finite graph `G`. -/
theorem cutFlow_insert_sdiff_singleton {G : SimpleGraph V} [G.LocallyFinite]
    {f : G.Dart → ℝ} {X Y : Set V} (hXY : (IsFiniteCut G) X Y) (hf : (IsAntisymmFlow G) f)
    {v : V} (hv : v ∈ Y) :
    (cutFlow G) f (insert v X) (Y \ {v}) = (cutFlow G) f X Y + (netFlow G) f v := by
  classical
  have hXY' : (IsFiniteCut G) (insert v X) (Y \ {v}) := (IsFiniteCut.insert_sdiff_singleton hXY) hv
  have hv_notX : v ∉ X := ((IsFiniteCut.mem_right_iff_notMem_left hXY) v).mp hv
  let outDarts : Finset G.Dart :=
    (G.neighborFinset v).attach.map
      ⟨fun y ↦ ⟨(v, y.1), (G.mem_neighborFinset v y.1).mp y.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h)⟩
  have hmem_outDarts : ∀ d : G.Dart, d ∈ outDarts ↔ d.fst = v := by
    intro d
    simp only [outDarts, Finset.mem_map, Finset.mem_attach, true_and]
    refine ⟨?_, fun hfst ↦ ?_⟩
    · rintro ⟨y, rfl⟩; rfl
    · refine ⟨⟨d.snd, (G.mem_neighborFinset v d.snd).mpr (hfst ▸ d.adj)⟩, ?_⟩
      exact Dart.ext _ d (Prod.ext hfst.symm rfl)
  let symmEmb : G.Dart ↪ G.Dart := ⟨Dart.symm, Function.Involutive.injective Dart.symm_symm⟩
  let S₀ : Finset G.Dart :=
    (IsFiniteCut.finite_crossingDarts hXY).toFinset ∪ hXY'.finite_crossingDarts.toFinset ∪ outDarts
  let S : Finset G.Dart := S₀ ∪ S₀.map symmEmb
  have hS_symm : ∀ d : G.Dart, d ∈ S → d.symm ∈ S := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd₀ | hd_map
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨d, hd₀, rfl⟩)
    · obtain ⟨e, he₀, rfl⟩ := Finset.mem_map.mp hd_map
      change e.symm.symm ∈ S
      rw [Dart.symm_symm]
      exact Finset.mem_union_left _ he₀
  have hsub1 : {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y} ⊆ (S : Set G.Dart) := fun d hd ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ((IsFiniteCut.finite_crossingDarts hXY).mem_toFinset.mpr hd)))
  have hsub2 : {d : G.Dart | d.fst ∈ insert v X ∧ d.snd ∈ Y \ {v}} ⊆ (S : Set G.Dart) :=
    fun d hd ↦ Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hXY'.finite_crossingDarts.mem_toFinset.mpr hd)))
  have hout_sub : outDarts ⊆ S := fun d hd ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hd)
  rw [cutFlow_eq_sum f S hsub2, cutFlow_eq_sum f S hsub1]
  have hnet_eq : (netFlow G) f v = ∑ d ∈ S, if d.fst = v then f d else 0 := by
    have hmap : (netFlow G) f v = ∑ d ∈ outDarts, f d := by rw [netFlow_def, Finset.sum_map]; rfl
    rw [hmap]
    refine (Finset.sum_congr rfl fun d hd ↦ (ite_eq_left ((hmem_outDarts d).mp hd)).symm).trans
      (Finset.sum_subset hout_sub fun d _ hd_not ↦ ite_eq_right fun hfst ↦
        hd_not ((hmem_outDarts d).mpr hfst))
  rw [hnet_eq]
  have hnet_split : (∑ d ∈ S, if d.fst = v then f d else 0) =
      (∑ d ∈ S, if d.fst = v ∧ d.snd ∈ X then f d else 0) +
      (∑ d ∈ S, if d.fst = v ∧ d.snd ∈ Y then f d else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hfst : d.fst = v
    · rcases hXY.1.mem_or_mem d.snd with hsndX | hsndY
      · have hsnd_notY : d.snd ∉ Y := hXY.1.notMem_right_of_mem_left hsndX
        simp [hfst, hsndX, hsnd_notY]
      · have hsnd_notX : d.snd ∉ X := ((IsFiniteCut.mem_right_iff_notMem_left hXY) d.snd).mp hsndY
        simp [hfst, hsndY, hsnd_notX]
    · simp [hfst]
  have hrev : (∑ d ∈ S, if d.fst = v ∧ d.snd ∈ X then f d else 0) =
      -(∑ d ∈ S, if d.fst ∈ X ∧ d.snd = v then f d else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun d _ ↦ d.symm)
      (fun d hd ↦ hS_symm d hd)
      (fun _ _ _ _ h ↦ Function.Involutive.injective Dart.symm_symm h)
      (fun d hd ↦ ⟨d.symm, hS_symm d hd, d.symm_symm⟩)
      (fun d _ ↦ ?_)
    have hanti := (isAntisymmFlow_iff G f).mp hf d
    change (if d.fst = v ∧ d.snd ∈ X then f d else 0) =
      -(if d.snd ∈ X ∧ d.fst = v then f d.symm else 0)
    by_cases h1 : d.fst = v <;> by_cases h2 : d.snd ∈ X <;> simp [h1, h2, hanti]
  have hpt : ∀ d : G.Dart,
      (if d.fst ∈ insert v X ∧ d.snd ∈ Y \ {v} then f d else 0) =
      (if d.fst ∈ X ∧ d.snd ∈ Y then f d else 0) -
      (if d.fst ∈ X ∧ d.snd = v then f d else 0) +
      (if d.fst = v ∧ d.snd ∈ Y then f d else 0) := by
    intro d
    have hne : d.fst ≠ d.snd := d.adj.ne
    by_cases hfst_v : d.fst = v
    · have hsnd_ne : d.snd ≠ v := fun hs ↦ hne (hfst_v.trans hs.symm)
      by_cases hsndY : d.snd ∈ Y <;> simp [hfst_v, hv_notX, hsnd_ne, hsndY]
    · by_cases hsnd_v : d.snd = v
      · by_cases hfstX : d.fst ∈ X <;> simp [hfst_v, hsnd_v, hv, hfstX]
      · by_cases hfstX : d.fst ∈ X <;> by_cases hsndY : d.snd ∈ Y <;>
          simp [hfst_v, hsnd_v, hfstX, hsndY]
  have hsum_pt : (∑ d ∈ S, if d.fst ∈ insert v X ∧ d.snd ∈ Y \ {v} then f d else 0) =
      (∑ d ∈ S, if d.fst ∈ X ∧ d.snd ∈ Y then f d else 0) -
      (∑ d ∈ S, if d.fst ∈ X ∧ d.snd = v then f d else 0) +
      (∑ d ∈ S, if d.fst = v ∧ d.snd ∈ Y then f d else 0) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_pt, hnet_split, hrev]
  ring

end CutFlowAlgebra

section CutFlowInvariance

variable {V : Type*}

/-- On a connected locally finite `2`-ended graph `G` with distinct ends `ε ≠ ζ`, if `(X, Y)` and
`(X', Y')` are two finite cuts such that `ε` lives in both `X` and `X'` and `ζ` lives in both `Y`
and `Y'`, then the symmetric difference `symmDiff X X'` is finite. -/
theorem finite_symmDiff_of_isFiniteCut_of_livesIn {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {X Y X' Y' : Set V} (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y) (hεX' :
    (GraphEnd.LivesIn ε) X') (hζY' : (GraphEnd.LivesIn ζ) Y') :
    (symmDiff X X').Finite := by
  classical
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  obtain ⟨ε₀, ζ₀, hne₀, hall₀⟩ := exists_two_graphEnd_of_endCount_eq_two hconn hends
  have hall_ends : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ := by
    let S_pair : Finset G.GraphEnd := {ε, ζ}
    let S_all : Finset G.GraphEnd := {ε₀, ζ₀}
    have hsub : S_pair ⊆ S_all := fun x _ ↦ by rcases hall₀ x with rfl | rfl <;> simp [S_all]
    have hcard_eq : S_all.card ≤ S_pair.card := by
      rw [Finset.card_pair hne₀, Finset.card_pair hne]
    have heq_set : S_pair = S_all := Finset.eq_of_subset_of_card_le hsub hcard_eq
    intro ω
    have hmem : ω ∈ S_pair := heq_set ▸ (by rcases hall₀ ω with rfl | rfl <;> simp [S_all])
    simpa [S_pair] using hmem
  let D : Set G.Dart := {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}
  let D' : Set G.Dart := {d : G.Dart | d.fst ∈ X' ∧ d.snd ∈ Y'}
  have hK_fin : ((fun d : G.Dart ↦ d.fst) '' D ∪ (fun d : G.Dart ↦ d.fst) '' D').Finite :=
    ((IsFiniteCut.finite_crossingDarts hXY).image (fun d : G.Dart ↦ d.fst)).union
      (hXY'.finite_crossingDarts.image (fun d : G.Dart ↦ d.fst))
  let K : Finset V := hK_fin.toFinset
  have hC_X : ∀ C : G.ComponentCompl (K : Set V), (C : Set V) ⊆ X ∨ (C : Set V) ⊆ Y :=
    componentCompl_subset_or_subset_of_crossing_subset hXY.1 fun d hdX hdY ↦
      Finset.mem_coe.mpr (hK_fin.mem_toFinset.mpr
        (Or.inl (Set.mem_image_of_mem _ ⟨hdX, hdY⟩)))
  have hC_X' : ∀ C : G.ComponentCompl (K : Set V), (C : Set V) ⊆ X' ∨ (C : Set V) ⊆ Y' :=
    componentCompl_subset_or_subset_of_crossing_subset hXY'.1 fun d hdX' hdY' ↦
      Finset.mem_coe.mpr (hK_fin.mem_toFinset.mpr
        (Or.inr (Set.mem_image_of_mem _ ⟨hdX', hdY'⟩)))
  have hinf_disj : ∀ C : G.ComponentCompl (K : Set V), (C : Set V).Infinite →
      Disjoint (C : Set V) (symmDiff X X') := by
    intro C hC_inf
    obtain ⟨e, he⟩ := eval_end_surjective_infinite_componentCompl G K ⟨C, hC_inf⟩
    let ω : G.GraphEnd := G.graphEndEquivEnd.symm e
    have hωC : ω.endComponent K.finite_toSet = C :=
      (G.endComponent_graphEndEquivEnd_symm e K).trans (congrArg Subtype.val he)
    have hω_lives : (GraphEnd.LivesIn ω) (C : Set V)
    := hωC ▸ (GraphEnd.livesIn_endComponent ω) K.finite_toSet
    rcases hall_ends ω with rfl | rfl
    · have hsubX : (C : Set V) ⊆ X := (hC_X C).resolve_right fun hsubY ↦
        (IsFiniteCut.not_livesIn_and_livesIn hXY) ω ⟨hεX, hω_lives.mono hsubY⟩
      have hsubX' : (C : Set V) ⊆ X' := (hC_X' C).resolve_right fun hsubY' ↦
        hXY'.not_livesIn_and_livesIn ω ⟨hεX', hω_lives.mono hsubY'⟩
      rw [Set.disjoint_left]
      intro v hvC hvsym
      rcases Set.mem_symmDiff.mp hvsym with ⟨_, hv_notX'⟩ | ⟨_, hv_notX⟩
      · exact hv_notX' (hsubX' hvC)
      · exact hv_notX (hsubX hvC)
    · have hsubY : (C : Set V) ⊆ Y := (hC_X C).resolve_left fun hsubX ↦
        (IsFiniteCut.not_livesIn_and_livesIn hXY) ω ⟨hω_lives.mono hsubX, hζY⟩
      have hsubY' : (C : Set V) ⊆ Y' := (hC_X' C).resolve_left fun hsubX' ↦
        hXY'.not_livesIn_and_livesIn ω ⟨hω_lives.mono hsubX', hζY'⟩
      rw [Set.disjoint_left]
      intro v hvC hvsym
      rcases Set.mem_symmDiff.mp hvsym with ⟨hvX, _⟩ | ⟨hvX', _⟩
      · exact hXY.1.notMem_right_of_mem_left hvX (hsubY hvC)
      · exact hXY'.1.notMem_right_of_mem_left hvX' (hsubY' hvC)
  have hcomp_fin : Finite (G.ComponentCompl (K : Set V)) := G.componentCompl_finite K
  have hunion_fin : ((K : Set V) ∪
      ⋃ (C : G.ComponentCompl (K : Set V)) (_ : (C : Set V).Finite), (C : Set V)).Finite :=
    K.finite_toSet.union (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun hfin ↦ hfin)
  refine hunion_fin.subset fun v hv ↦ ?_
  by_cases hvK : v ∈ (K : Set V)
  · exact Or.inl hvK
  · right
    let C : G.ComponentCompl (K : Set V) := G.componentComplMk hvK
    have hvC : v ∈ C := G.componentComplMk_mem hvK
    have hC_fin : (C : Set V).Finite := by
      by_contra hC_inf
      exact Set.disjoint_left.mp (hinf_disj C hC_inf) hvC hv
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC_fin, hvC⟩⟩

/-- For any sourceless flow `f` on a locally finite graph `G`, two finite cuts `(X, Y)` and
`(X', Y')` whose left sides have finite symmetric difference carry identical cut flows. -/
theorem cutFlow_eq_of_isSourcelessFlow_of_finite_symmDiff {G : SimpleGraph V} [G.LocallyFinite]
    {f : G.Dart → ℝ} (hf : (IsSourcelessFlow G) f) {X Y X' Y' : Set V}
    (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hfin : (symmDiff X X').Finite) :
    (cutFlow G) f X Y = (cutFlow G) f X' Y' := by
  classical
  obtain ⟨hanti, hknl⟩ := (isSourcelessFlow_iff G f).mp hf
  suffices ∀ (F : Finset V) {A B A' B' : Set V},
      (IsFiniteCut G) A B → (IsFiniteCut G) A' B' → symmDiff A A' ⊆ (F : Set V) →
      (cutFlow G) f A B = (cutFlow G) f A' B' from
    this hfin.toFinset hXY hXY' fun v hv ↦ hfin.mem_toFinset.mpr hv
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro A B A' B' hAB hAB' hsub
    rw [Finset.coe_empty] at hsub
    have hAA' : A = A' := symmDiff_eq_bot.mp (Set.subset_empty_iff.mp hsub)
    have hBB' : B = B' := by
      ext z; rw [(IsFiniteCut.mem_right_iff_notMem_left hAB), hAB'.mem_right_iff_notMem_left, hAA']
    rw [hAA', hBB']
  | insert v F _ ih =>
    intro A B A' B' hAB hAB' hsub
    by_cases hvsym : v ∈ symmDiff A A'
    · rcases Set.mem_symmDiff.mp hvsym with ⟨hvA, hv_notA'⟩ | ⟨hvA', hv_notA⟩
      · have hvB' : v ∈ B' := (hAB'.mem_right_iff_notMem_left v).mpr hv_notA'
        have hmove := cutFlow_insert_sdiff_singleton hAB' hanti hvB'
        rw [(((isKirchhoffNodeAt_iff (G := G)) f v).mp (hknl v)), add_zero] at hmove
        rw [← hmove]
        refine ih hAB (hAB'.insert_sdiff_singleton hvB') fun z hz ↦ ?_
        have hzv : z ≠ v := by
          intro hzv; rw [hzv] at hz
          rcases Set.mem_symmDiff.mp hz with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact hnot (Set.mem_insert v A')
          · exact hnot hvA
        have hz_old : z ∈ symmDiff A A' := by simpa [Set.mem_symmDiff, hzv] using hz
        rcases Finset.mem_insert.mp (hsub hz_old) with rfl | hzF
        · exact (hzv rfl).elim
        · exact hzF
      · have hvB : v ∈ B := ((IsFiniteCut.mem_right_iff_notMem_left hAB) v).mpr hv_notA
        have hmove := cutFlow_insert_sdiff_singleton hAB hanti hvB
        rw [(((isKirchhoffNodeAt_iff (G := G)) f v).mp (hknl v)), add_zero] at hmove
        rw [← hmove]
        refine ih ((IsFiniteCut.insert_sdiff_singleton hAB) hvB) hAB' fun z hz ↦ ?_
        have hzv : z ≠ v := by
          intro hzv; rw [hzv] at hz
          rcases Set.mem_symmDiff.mp hz with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact hnot hvA'
          · exact hnot (Set.mem_insert v A)
        have hz_old : z ∈ symmDiff A A' := by simpa [Set.mem_symmDiff, hzv] using hz
        rcases Finset.mem_insert.mp (hsub hz_old) with rfl | hzF
        · exact (hzv rfl).elim
        · exact hzF
    · refine ih hAB hAB' fun z hz ↦ ?_
      rcases Finset.mem_insert.mp (hsub hz) with rfl | hzF
      · exact (hvsym hz).elim
      · exact hzF

/-- On a connected locally finite `2`-ended graph `G`, any sourceless flow `f` has the same flow
across any two finite cuts `(X, Y)` and `(X', Y')` separating the ends `ε ≠ ζ` with the same
orientation (`ε` living in `X` and `X'`, `ζ` living in `Y` and `Y'`). -/
theorem cutFlow_eq_of_isSourcelessFlow_of_livesIn {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {f : G.Dart → ℝ} (hf : (IsSourcelessFlow G) f) {X Y X' Y' : Set V}
    (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y) (hεX' :
    (GraphEnd.LivesIn ε) X') (hζY' : (GraphEnd.LivesIn ζ) Y') :
    (cutFlow G) f X Y = (cutFlow G) f X' Y' :=
  cutFlow_eq_of_isSourcelessFlow_of_finite_symmDiff hf hXY hXY'
    (finite_symmDiff_of_isFiniteCut_of_livesIn hconn hends hne hXY hXY' hεX hζY hεX' hζY')

/-- On a connected locally finite `2`-ended graph `G`, any sourceless flow `f` has negated flow
across two finite cuts `(X, Y)` and `(X', Y')` separating the ends `ε ≠ ζ` with opposite
orientations (`ε` in `X` and `Y'`, `ζ` in `Y` and `X'`). -/
theorem cutFlow_eq_neg_of_isSourcelessFlow_of_livesIn {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {f : G.Dart → ℝ} (hf : (IsSourcelessFlow G) f) {X Y X' Y' : Set V}
    (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y) (hεY' :
    (GraphEnd.LivesIn ε) Y') (hζX' : (GraphEnd.LivesIn ζ) X') :
    (cutFlow G) f X Y = -(cutFlow G) f X' Y' := by
  rw [cutFlow_eq_of_isSourcelessFlow_of_livesIn hconn hends hne hf hXY hXY'.symm
    hεX hζY hεY' hζX']
  exact cutFlow_swap hXY' ((isSourcelessFlow_iff G f).mp hf).1

/-- Sign-invariance of sourceless cut flows on connected locally finite `2`-ended graphs: for any
two finite cuts `(X, Y)` and `(X', Y')` separating the ends `ε ≠ ζ` (with `ε` in `X` and `ζ` in
`Y`), `f(X, Y) = σ * f(X', Y')` where `σ = 1` if `ε` lives in `X'` and `σ = -1` otherwise. -/
theorem cutFlow_eq_mul_sign_of_isSourcelessFlow {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {f : G.Dart → ℝ} (hf : (IsSourcelessFlow G) f) {X Y X' Y' : Set V}
    [Decidable ((GraphEnd.LivesIn ε) X')]
    (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y)
    (hsep' : ((GraphEnd.LivesIn ε) X' ∧ (GraphEnd.LivesIn ζ) Y')
    ∨ ((GraphEnd.LivesIn ε) Y' ∧ (GraphEnd.LivesIn ζ) X')) :
    (cutFlow G) f X Y = (if (GraphEnd.LivesIn ε) X' then 1 else -1) * (cutFlow G) f X' Y' := by
  rcases hsep' with ⟨hεX', hζY'⟩ | ⟨hεY', hζX'⟩
  · rw [ite_eq_left hεX', one_mul]
    exact cutFlow_eq_of_isSourcelessFlow_of_livesIn hconn hends hne hf hXY hXY' hεX hζY hεX' hζY'
  · have hnot : ¬ (GraphEnd.LivesIn ε) X' := fun h ↦ hXY'.not_livesIn_and_livesIn ε ⟨h, hεY'⟩
    rw [ite_eq_right hnot, neg_one_mul]
    exact cutFlow_eq_neg_of_isSourcelessFlow_of_livesIn hconn hends hne hf hXY hXY'
      hεX hζY hεY' hζX'

/-- Absolute-value invariance of sourceless cut flows across finite cuts separating the two ends of
a connected locally finite `2`-ended graph. -/
theorem abs_cutFlow_eq_of_isSourcelessFlow {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hends : G.endCount = 2) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    {f : G.Dart → ℝ} (hf : (IsSourcelessFlow G) f) {X Y X' Y' : Set V}
    (hXY : (IsFiniteCut G) X Y) (hXY' : (IsFiniteCut G) X' Y')
    (hεX : (GraphEnd.LivesIn ε) X) (hζY : (GraphEnd.LivesIn ζ) Y)
    (hsep' : ((GraphEnd.LivesIn ε) X' ∧ (GraphEnd.LivesIn ζ) Y')
    ∨ ((GraphEnd.LivesIn ε) Y' ∧ (GraphEnd.LivesIn ζ) X')) :
    |(cutFlow G) f X Y| = |(cutFlow G) f X' Y'| := by
  classical
  rw [cutFlow_eq_mul_sign_of_isSourcelessFlow hconn hends hne hf hXY hXY' hεX hζY hsep', abs_mul]
  split_ifs <;> simp

end CutFlowInvariance

end Papers.arxiv_2304_13317

end

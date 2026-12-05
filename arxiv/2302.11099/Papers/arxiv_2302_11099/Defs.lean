module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
import Mathlib.Tactic.Positivity

/-!
# Harmonic-Arithmetic Index, Bond-Incident-Degree Relations, and Monotonicity Lemma

Core definitions and foundational lemmas for `arXiv:2302.11099` ("Harmonic-Arithmetic Index of
(Molecular) Trees" by A. M. Albalahi, A. Ali, A. M. Alanazi, A. A. Bhatti, and A. E. Hamza),
formalized under standard Lean axioms on canonical `SimpleGraph`, `IsTree`, `edgeDegreeSum`,
`degreeTopologicalIndex`, `symmetricDivisionIndex`, `degreeCount`, and `edgeDegreeCount`
carriers.

## Main declarations

- **Means & bond-incident-degree (BID) indices**: `arithmeticMean`, `geometricMean`,
  `harmonicMean`, `quadraticMean`, `cubicMean`, `bidIndex`, `cubicSomborIndex`,
  `modifiedSddWeight`, `modifiedSddIndex`, and mean-ratio / classical-index identities
  (`bid_arithmeticMean_eq_half_firstZagreb`, `bid_geometricMean_eq_generalRandic`,
  `bid_harmonicMean_eq_two_mul_isi`, `bid_quadraticMean_eq_sombor_div_sqrt_two`,
  `bid_cubicMean_eq_cubicSombor_div_cbrt_two`, `bid_am_div_gm_eq_ag`, `bid_gm_div_hm_eq_ag`,
  `bid_gm_div_am_eq_ga`, `bid_hm_div_gm_eq_ga`, `bid_sdd_eq_symmetricDivisionIndex`,
  `symmetricDivisionIndex_eq_four_mul_am_div_hm_sub`, `modifiedSddIndex_eq_qm_div_gm`).
- **Harmonic-arithmetic (HA) weight and index**: `harmonicArithmeticWeight`,
  `harmonicArithmeticIndex`, `harmonicArithmeticIndex_eq_bid_hm_div_am`,
  `Iso.harmonicArithmeticIndex_eq`, `harmonicArithmeticIndex_le_card_edgeFinset`,
  `IsRegularOfDegree.harmonicArithmeticIndex_eq`.
- **Molecular trees and $\Gamma_{HA}$**: `IsMolecularTree`, `isMolecularTree_pathGraph`,
  `isMolecularTree_starGraph_iff`, `gammaHA`, `gammaHA_nonneg`, `Iso.gammaHA_eq`.
- **Monotonicity of $\Phi(x) = 4x / (x + 1)^2$**: `phi`, `strictAntiOn_phi`,
  `harmonicArithmeticWeight_eq_phi_div`, `harmonicArithmeticWeight_le_eight_ninths_of_one`.

## Source correspondence

Corresponds to `CM-Template.tex` (`arXiv:2302.11099`):
- Section 1 (, lines 223--263): `bidIndex`, `cubicSomborIndex`,
  `harmonicArithmeticWeight`, `harmonicArithmeticIndex`, `IsMolecularTree`, and
  mean-ratio / classical-index identities (reusing `SimpleGraph.symmetricDivisionIndex`).
- Section 2 (, lines 268--274): `phi` and `strictAntiOn_phi`.
- Section 2 (, lines 375--380): `gammaHA`.
- Section 3 (lines 532--534): `modifiedSddWeight`, `modifiedSddIndex`, and
  `modifiedSddIndex_eq_qm_div_gm`.

## Formalization Notes

- Section 1, line 247 writes $SO_3(G) / \sqrt{2}$ for the BID index with cubic-mean edge weight;
  for $SO_3(G) = \sum_{vw \in E(G)} (d_v^3 + d_w^3)^{1/3}$, the exact identity is
  $SO_3(G) / 2^{1/3}$ (`bid_cubicMean_eq_cubicSombor_div_cbrt_two`; refuted for $\sqrt{2}$ on
  $K_2$ in `ErrataCounterexamples.lean`).
-/

public section

namespace SimpleGraph

/-- Ordered pair `(min d_u d_v, max d_u d_v)` of end-vertex degrees of an unordered pair
`e = s(u, v)`. -/
@[expose] def edgeOrderedDegrees {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ × ℕ :=
  Sym2.lift ⟨fun u v ↦ (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)),
    fun u v ↦ by simp [min_comm, max_comm]⟩ e

@[simp]
theorem edgeOrderedDegrees_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    G.edgeOrderedDegrees s(u, v) =
      (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)) := rfl

/-- Number `m_{i,j}(G)` of edges of `G` whose end-vertex degree multiset is `s(i, j)`. -/
@[expose] def edgeDegreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : ℕ) : ℕ :=
  (G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(i, j))).card

theorem edgeDegreeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : ℕ) :
    G.edgeDegreeCount i j =
      (G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(i, j))).card := rfl

theorem edgeDegreeCount_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : ℕ) : G.edgeDegreeCount i j = G.edgeDegreeCount j i := by
  simp only [edgeDegreeCount_def, Sym2.eq_swap]

theorem Iso.edgeDegreeCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (i j : ℕ) : G.edgeDegreeCount i j = H.edgeDegreeCount i j := by
  simp only [edgeDegreeCount_def]
  refine Finset.card_bij (fun a _ ↦ a.map e) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_mem, ha_deg⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · induction a using Sym2.ind with
      | _ u v =>
        exact H.mem_edgeFinset.mpr ((e.map_adj_iff).mpr (G.mem_edgeFinset.mp ha_mem))
    · induction a using Sym2.ind with
      | _ u v =>
        change s(H.degree (e u), H.degree (e v)) = s(i, j)
        change s(G.degree u, G.degree v) = s(i, j) at ha_deg
        simpa [e.degree_eq] using ha_deg
  · intro a₁ _ a₂ _ h
    exact (Sym2.map.injective e.injective) h
  · intro b hb
    obtain ⟨hb_mem, hb_deg⟩ := Finset.mem_filter.mp hb
    refine ⟨b.map e.symm, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · induction b using Sym2.ind with
      | _ u v =>
        exact G.mem_edgeFinset.mpr ((e.symm.map_adj_iff).mpr (H.mem_edgeFinset.mp hb_mem))
    · induction b using Sym2.ind with
      | _ u v =>
        change s(G.degree (e.symm u), G.degree (e.symm v)) = s(i, j)
        change s(H.degree u, H.degree v) = s(i, j) at hb_deg
        simpa [e.symm.degree_eq] using hb_deg
    · induction b using Sym2.ind with
      | _ u v =>
        change s(e (e.symm u), e (e.symm v)) = s(u, v)
        simp

private lemma edgeOrderedDegrees_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) {i j : ℕ} (hij : i ≤ j) :
    G.edgeOrderedDegrees e = (i, j) ↔ e.map (fun x ↦ G.degree x) = s(i, j) := by
  induction e using Sym2.ind with
  | _ u v =>
    change (min (G.degree u) (G.degree v), max (G.degree u) (G.degree v)) = (i, j) ↔
      s(G.degree u, G.degree v) = s(i, j)
    rw [Prod.mk.injEq, Sym2.eq_iff]
    constructor
    · rintro ⟨hmin, hmax⟩
      rcases le_total (G.degree u) (G.degree v) with h | h
      · rw [min_eq_left h] at hmin; rw [max_eq_right h] at hmax
        exact Or.inl ⟨hmin, hmax⟩
      · rw [min_eq_right h] at hmin; rw [max_eq_left h] at hmax
        exact Or.inr ⟨hmax, hmin⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · rw [hu, hv, min_eq_left hij, max_eq_right hij]; exact ⟨rfl, rfl⟩
      · rw [hu, hv, min_eq_right hij, max_eq_left hij]; exact ⟨rfl, rfl⟩

theorem sum_edgeFinset_min_max_degree_eq_sum_Icc {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (hB : G.maxDegree ≤ B) (w : ℕ → ℕ → M) :
    (∑ e ∈ G.edgeFinset, w (G.edgeOrderedDegrees e).1 (G.edgeOrderedDegrees e).2) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreeCount i j • w i j := by
  classical
  let idx : Finset (Sigma fun _ : ℕ ↦ ℕ) := (Finset.Icc 1 B).sigma fun i ↦ Finset.Icc i B
  let f : Sym2 V → Sigma fun _ : ℕ ↦ ℕ :=
    fun e ↦ ⟨(G.edgeOrderedDegrees e).1, (G.edgeOrderedDegrees e).2⟩
  have hmaps : ∀ e ∈ G.edgeFinset, f e ∈ idx := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hu1 : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have hv1 : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
      have huB : G.degree u ≤ B := (G.degree_le_maxDegree u).trans hB
      have hvB : G.degree v ≤ B := (G.degree_le_maxDegree v).trans hB
      simp only [idx, f, edgeOrderedDegrees_mk, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨le_min hu1 hv1, (min_le_left _ _).trans huB⟩,
        ⟨min_le_max, max_le huB hvB⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := idx) hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
  have hfilt : G.edgeFinset.filter (fun e ↦ f e = ⟨i, j⟩) =
      G.edgeFinset.filter (fun e ↦ e.map (fun x ↦ G.degree x) = s(i, j)) := by
    ext e
    simp only [Finset.mem_filter, f, Sigma.mk.inj_iff, heq_eq_eq, and_congr_right_iff]
    intro _
    rw [← G.edgeOrderedDegrees_eq_iff e hij, Prod.ext_iff]
  have hconst : (∑ e ∈ G.edgeFinset.filter (fun e ↦ f e = ⟨i, j⟩),
      w (G.edgeOrderedDegrees e).1 (G.edgeOrderedDegrees e).2) =
      ∑ _e ∈ G.edgeFinset.filter (fun e ↦ f e = ⟨i, j⟩), w i j := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hfe := (Finset.mem_filter.mp he).2
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq] at hfe
    rw [hfe.1, hfe.2]
  rw [hconst, hfilt, Finset.sum_const, ← G.edgeDegreeCount_def i j]

theorem edgeDegreeSum_eq_sum_Icc_edgeDegreeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (hB : G.maxDegree ≤ B)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (G.edgeDegreeCount i j : ℝ) * w i j := by
  have hrew : G.edgeDegreeSum w hw =
      ∑ e ∈ G.edgeFinset, w (G.edgeOrderedDegrees e).1 (G.edgeOrderedDegrees e).2 := by
    rw [edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, edgeOrderedDegrees_mk]
      rcases le_total (G.degree u) (G.degree v) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, hw]
  rw [hrew, G.sum_edgeFinset_min_max_degree_eq_sum_Icc hB w]
  simp only [nsmul_eq_mul]

/-- The symmetric division deg index `SDD(G) = ∑_{uv ∈ E(G)} (d_u^2 + d_v^2) / (d_u d_v)`. -/
@[expose] noncomputable def symmetricDivisionIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.degreeTopologicalIndex (fun x y ↦ (x ^ 2 + y ^ 2) / (x * y))

theorem symmetricDivisionIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.symmetricDivisionIndex =
      G.degreeTopologicalIndex (fun x y ↦ (x ^ 2 + y ^ 2) / (x * y)) := rfl

end SimpleGraph

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### 1. Classical Means and Bond-Incident-Degree (BID) Relations -/

section MeansAndBID

/-- The arithmetic mean `(x + y) / 2` of two real numbers. -/
noncomputable def arithmeticMean (x y : ℝ) : ℝ := (x + y) / 2

theorem arithmeticMean_def (x y : ℝ) : arithmeticMean x y = (x + y) / 2 := by
  rfl

lemma arithmeticMean_comm (x y : ℝ) : arithmeticMean x y = arithmeticMean y x := by
  rw [arithmeticMean_def, arithmeticMean_def, add_comm]

/-- The geometric mean `Real.sqrt (x * y)` of two real numbers. -/
noncomputable def geometricMean (x y : ℝ) : ℝ := Real.sqrt (x * y)

theorem geometricMean_def (x y : ℝ) : geometricMean x y = Real.sqrt (x * y) := by
  rfl

lemma geometricMean_comm (x y : ℝ) : geometricMean x y = geometricMean y x := by
  rw [geometricMean_def, geometricMean_def, mul_comm]

/-- The harmonic mean `2 * x * y / (x + y)` of two real numbers. -/
noncomputable def harmonicMean (x y : ℝ) : ℝ := 2 * x * y / (x + y)

theorem harmonicMean_def (x y : ℝ) : harmonicMean x y = 2 * x * y / (x + y) := by
  rfl

lemma harmonicMean_comm (x y : ℝ) : harmonicMean x y = harmonicMean y x := by
  rw [harmonicMean_def, harmonicMean_def, mul_right_comm 2 x y, add_comm]

/-- The quadratic mean `Real.sqrt ((x ^ 2 + y ^ 2) / 2)` of two real numbers. -/
noncomputable def quadraticMean (x y : ℝ) : ℝ := Real.sqrt ((x ^ 2 + y ^ 2) / 2)

theorem quadraticMean_def (x y : ℝ) :
    quadraticMean x y = Real.sqrt ((x ^ 2 + y ^ 2) / 2) := by
  rfl

lemma quadraticMean_comm (x y : ℝ) : quadraticMean x y = quadraticMean y x := by
  rw [quadraticMean_def, quadraticMean_def, add_comm (x ^ 2)]

/-- The cubic mean `((x ^ 3 + y ^ 3) / 2) ^ ((1 : ℝ) / 3)` of two real numbers. -/
noncomputable def cubicMean (x y : ℝ) : ℝ := ((x ^ 3 + y ^ 3) / 2) ^ ((1 : ℝ) / 3)

theorem cubicMean_def (x y : ℝ) :
    cubicMean x y = ((x ^ 3 + y ^ 3) / 2) ^ ((1 : ℝ) / 3) := by
  rfl

lemma cubicMean_comm (x y : ℝ) : cubicMean x y = cubicMean y x := by
  rw [cubicMean_def, cubicMean_def, add_comm (x ^ 3)]

/-- A bond-incident-degree (BID) topological index `∑_{vw ∈ E(G)} φ(d_v, d_w)` defined on
canonical `SimpleGraph.edgeDegreeSum`. -/
def bidIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) : ℝ :=
  G.edgeDegreeSum w hw

theorem bidIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    bidIndex G w hw = G.edgeDegreeSum w hw := by
  rfl

/-- Any BID index is a graph invariant. -/
theorem Iso.bidIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    bidIndex G w hw = bidIndex H w hw :=
  e.edgeDegreeSum_eq w hw

/-- The arithmetic mean BID weight recovers half the first Zagreb index `M_1(G) / 2`. -/
theorem bid_arithmeticMean_eq_half_firstZagreb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ arithmeticMean x y) (fun _ _ ↦ arithmeticMean_comm _ _) =
      G.firstZagrebIndex / 2 := by
  rw [bidIndex_def, firstZagrebIndex_def, div_eq_mul_inv, mul_comm,
    ← G.edgeDegreeSum_mul_left (2⁻¹ : ℝ)]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [arithmeticMean_def]
  ring

/-- The geometric mean BID weight recovers the reciprocal Randić index `R_{1/2}(G)`. -/
theorem bid_geometricMean_eq_generalRandic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ geometricMean x y) (fun _ _ ↦ geometricMean_comm _ _) =
      G.generalRandicIndex (1 / 2) := by
  rw [bidIndex_def, generalRandicIndex_def]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [geometricMean_def, Real.sqrt_eq_rpow, Nat.cast_mul]

/-- The harmonic mean BID weight recovers twice the inverse sum indeg index `2 * ISI(G)`. -/
theorem bid_harmonicMean_eq_two_mul_isi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ harmonicMean x y) (fun _ _ ↦ harmonicMean_comm _ _) =
      2 * G.degreeTopologicalIndex SimpleGraph.isiWeight := by
  rw [bidIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.isiWeight
    SimpleGraph.isiWeight_comm, ← G.edgeDegreeSum_mul_left 2]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [harmonicMean_def, SimpleGraph.isiWeight_def]
  ring

/-- The quadratic mean BID weight recovers `SO(G) / √2`. -/
theorem bid_quadraticMean_eq_sombor_div_sqrt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ quadraticMean x y) (fun _ _ ↦ quadraticMean_comm _ _) =
      G.somborIndex / Real.sqrt 2 := by
  rw [bidIndex_def, somborIndex_def, div_eq_mul_inv, mul_comm,
    ← G.edgeDegreeSum_mul_left ((Real.sqrt 2)⁻¹ : ℝ)]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [quadraticMean_def, Real.sqrt_div (by positivity), div_eq_mul_inv,
    mul_comm _ ((Real.sqrt 2)⁻¹)]

/-- The `3`-Sombor index `SO_3(G) = ∑_{vw ∈ E(G)} (d_v^3 + d_w^3)^{1/3}`. -/
noncomputable def cubicSomborIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 3 + (y : ℝ) ^ 3) ^ ((1 : ℝ) / 3))
    (fun x y ↦ by rw [add_comm ((x : ℝ) ^ 3)])

theorem cubicSomborIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cubicSomborIndex G =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 3 + (y : ℝ) ^ 3) ^ ((1 : ℝ) / 3))
        (fun x y ↦ by rw [add_comm ((x : ℝ) ^ 3)]) := by
  rfl

/-- The cubic mean BID weight recovers `SO_3(G) / 2^{1/3}`. -/
theorem bid_cubicMean_eq_cubicSombor_div_cbrt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ cubicMean x y) (fun _ _ ↦ cubicMean_comm _ _) =
      cubicSomborIndex G / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [bidIndex_def, cubicSomborIndex_def, div_eq_mul_inv, mul_comm,
    ← G.edgeDegreeSum_mul_left (((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ : ℝ)]
  refine G.edgeDegreeSum_congr _ _ fun u v _ ↦ ?_
  rw [cubicMean_def, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
    mul_comm _ (((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹)]

/-- Ratio of arithmetic to geometric mean equals `SimpleGraph.agWeight`. -/
theorem arithmeticMean_div_geometricMean (x y : ℝ) :
    arithmeticMean x y / geometricMean x y = SimpleGraph.agWeight x y := by
  rw [arithmeticMean_def, geometricMean_def, SimpleGraph.agWeight_def, div_div]

/-- For positive inputs, the ratio of geometric to harmonic mean also equals
`SimpleGraph.agWeight`. -/
theorem geometricMean_div_harmonicMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    geometricMean x y / harmonicMean x y = SimpleGraph.agWeight x y := by
  rw [geometricMean_def, harmonicMean_def, SimpleGraph.agWeight_def]
  have hxy : 0 < x * y := mul_pos hx hy
  have hsq : Real.sqrt (x * y) * Real.sqrt (x * y) = x * y := Real.mul_self_sqrt hxy.le
  have hne1 : 2 * x * y ≠ 0 := by positivity
  have hne2 : 2 * Real.sqrt (x * y) ≠ 0 := by positivity
  have hne3 : x + y ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  nlinarith [hsq]

/-- Ratio of geometric to arithmetic mean equals `SimpleGraph.gaWeight`. -/
theorem geometricMean_div_arithmeticMean (x y : ℝ) :
    geometricMean x y / arithmeticMean x y = SimpleGraph.gaWeight x y := by
  rw [geometricMean_def, arithmeticMean_def, SimpleGraph.gaWeight_def, div_div_eq_mul_div,
    mul_comm (Real.sqrt (x * y)) 2]

/-- For positive inputs, the ratio of harmonic to geometric mean also equals
`SimpleGraph.gaWeight`. -/
theorem harmonicMean_div_geometricMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmonicMean x y / geometricMean x y = SimpleGraph.gaWeight x y := by
  rw [harmonicMean_def, geometricMean_def, SimpleGraph.gaWeight_def]
  have hxy : 0 < x * y := mul_pos hx hy
  have hsq : Real.sqrt (x * y) * Real.sqrt (x * y) = x * y := Real.mul_self_sqrt hxy.le
  have hne1 : Real.sqrt (x * y) ≠ 0 := by positivity
  have hne2 : x + y ≠ 0 := by positivity
  field_simp [hne1, hne2]
  nlinarith [hsq]

/-- Symmetry of the ratio `arithmeticMean x y / geometricMean x y`. -/
lemma am_div_gm_comm (x y : ℝ) :
    arithmeticMean x y / geometricMean x y = arithmeticMean y x / geometricMean y x := by
  rw [arithmeticMean_comm, geometricMean_comm]

/-- The BID index with weight `arithmeticMean / geometricMean` recovers the arithmetic-geometric
index `AG(G)`. -/
theorem bid_am_div_gm_eq_ag {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ arithmeticMean x y / geometricMean x y)
        (fun _ _ ↦ am_div_gm_comm _ _) =
      G.degreeTopologicalIndex SimpleGraph.agWeight := by
  rw [bidIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.agWeight
    SimpleGraph.agWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ arithmeticMean_div_geometricMean _ _

private lemma edgeDegreeSum_congr_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w₁ w₂ : ℕ → ℕ → ℝ}
    (hw₁ : ∀ x y, w₁ x y = w₁ y x) (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (h : ∀ {x y : ℕ}, 0 < x → 0 < y → w₁ x y = w₂ x y) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ := by
  refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
  exact h ((G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩)
    ((G.degree_pos_iff_exists_adj v).mpr ⟨u, huv.symm⟩)

/-- Symmetry of the ratio `geometricMean x y / harmonicMean x y`. -/
lemma gm_div_hm_comm (x y : ℝ) :
    geometricMean x y / harmonicMean x y = geometricMean y x / harmonicMean y x := by
  rw [geometricMean_comm, harmonicMean_comm]

/-- The BID index with weight `geometricMean / harmonicMean` also recovers the
arithmetic-geometric index `AG(G)`. -/
theorem bid_gm_div_hm_eq_ag {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ geometricMean x y / harmonicMean x y)
        (fun _ _ ↦ gm_div_hm_comm _ _) =
      G.degreeTopologicalIndex SimpleGraph.agWeight := by
  rw [bidIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.agWeight
    SimpleGraph.agWeight_comm]
  exact edgeDegreeSum_congr_of_pos G _ _ fun hx hy ↦
    geometricMean_div_harmonicMean (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)

/-- Symmetry of the ratio `geometricMean x y / arithmeticMean x y`. -/
lemma gm_div_am_comm (x y : ℝ) :
    geometricMean x y / arithmeticMean x y = geometricMean y x / arithmeticMean y x := by
  rw [geometricMean_comm, arithmeticMean_comm]

/-- The BID index with weight `geometricMean / arithmeticMean` recovers the geometric-arithmetic
index `GA(G)`. -/
theorem bid_gm_div_am_eq_ga {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ geometricMean x y / arithmeticMean x y)
        (fun _ _ ↦ gm_div_am_comm _ _) =
      G.degreeTopologicalIndex SimpleGraph.gaWeight := by
  rw [bidIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.gaWeight
    SimpleGraph.gaWeight_comm]
  exact G.edgeDegreeSum_congr _ _ fun u v _ ↦ geometricMean_div_arithmeticMean _ _

/-- Symmetry of the ratio `harmonicMean x y / geometricMean x y`. -/
lemma hm_div_gm_comm (x y : ℝ) :
    harmonicMean x y / geometricMean x y = harmonicMean y x / geometricMean y x := by
  rw [harmonicMean_comm, geometricMean_comm]

/-- The BID index with weight `harmonicMean / geometricMean` also recovers the
geometric-arithmetic index `GA(G)`. -/
theorem bid_hm_div_gm_eq_ga {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ harmonicMean x y / geometricMean x y)
        (fun _ _ ↦ hm_div_gm_comm _ _) =
      G.degreeTopologicalIndex SimpleGraph.gaWeight := by
  rw [bidIndex_def, G.degreeTopologicalIndex_eq_edgeDegreeSum SimpleGraph.gaWeight
    SimpleGraph.gaWeight_comm]
  exact edgeDegreeSum_congr_of_pos G _ _ fun hx hy ↦
    harmonicMean_div_geometricMean (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)

/-- Symmetry of `x / y + y / x`. -/
lemma div_add_div_comm (x y : ℝ) : x / y + y / x = y / x + x / y :=
  add_comm _ _

/-- The BID index with weight `x / y + y / x` recovers the symmetric division deg index
`SimpleGraph.symmetricDivisionIndex`. -/
theorem bid_sdd_eq_symmetricDivisionIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    bidIndex G (fun x y ↦ (x : ℝ) / y + y / x) (fun _ _ ↦ div_add_div_comm _ _) =
      G.symmetricDivisionIndex := by
  rw [bidIndex_def, symmetricDivisionIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x ^ 2 + y ^ 2) / (x * y))
      (fun x y ↦ by rw [add_comm, mul_comm])]
  refine edgeDegreeSum_congr_of_pos G _ _ fun {x y} hx hy ↦ ?_
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp [hx0, hy0]

private lemma sdd_eq_four_am_div_hm_sub_two {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x / y + y / x = 4 * (arithmeticMean x y / harmonicMean x y) - 2 := by
  rw [arithmeticMean_def, harmonicMean_def]
  by_cases hxy : x + y = 0
  · have h : y = -x := by linarith
    subst h
    have h1 : x / -x + -x / x = -2 := by field_simp [hx]; ring
    simp [h1]
  · field_simp [hx, hy, hxy]
    ring

/-- Symmetry of the ratio `arithmeticMean x y / harmonicMean x y`. -/
lemma am_div_hm_comm (x y : ℝ) :
    arithmeticMean x y / harmonicMean x y = arithmeticMean y x / harmonicMean y x := by
  rw [arithmeticMean_comm, harmonicMean_comm]

/-- Identity expressing `SDD(G)` via ratios of arithmetic and harmonic means:
`SDD(G) = 4 * ∑_{vw ∈ E(G)} ((d_v + d_w)/2) / (2 d_v d_w / (d_v + d_w)) - 2 |E(G)|`. -/
theorem symmetricDivisionIndex_eq_four_mul_am_div_hm_sub {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.symmetricDivisionIndex =
      4 * bidIndex G (fun x y ↦ arithmeticMean x y / harmonicMean x y)
        (fun _ _ ↦ am_div_hm_comm _ _) - 2 * (#G.edgeFinset : ℝ) := by
  rw [← bid_sdd_eq_symmetricDivisionIndex G, bidIndex_def, bidIndex_def]
  have hcongr :
      G.edgeDegreeSum (fun x y ↦ (x : ℝ) / y + y / x) (fun _ _ ↦ div_add_div_comm _ _) =
        G.edgeDegreeSum (fun x y ↦ 4 * (arithmeticMean x y / harmonicMean x y) + (-2 : ℝ))
          (fun x y ↦ by rw [am_div_hm_comm]) := by
    refine edgeDegreeSum_congr_of_pos G _ _ fun hx hy ↦ ?_
    rw [sdd_eq_four_am_div_hm_sub_two (Nat.cast_ne_zero.mpr hx.ne')
      (Nat.cast_ne_zero.mpr hy.ne')]
    ring
  rw [hcongr, G.edgeDegreeSum_add (fun x y ↦ by rw [am_div_hm_comm]) (fun _ _ ↦ rfl),
    G.edgeDegreeSum_mul_left 4 (fun x y ↦ by rw [am_div_hm_comm]), G.edgeDegreeSum_const]
  ring

/-- The modified symmetric division deg weight `√((x / y + y / x) / 2)`. -/
noncomputable def modifiedSddWeight (x y : ℝ) : ℝ := Real.sqrt ((x / y + y / x) / 2)

theorem modifiedSddWeight_def (x y : ℝ) :
    modifiedSddWeight x y = Real.sqrt ((x / y + y / x) / 2) := by
  rfl

lemma modifiedSddWeight_comm (x y : ℝ) :
    modifiedSddWeight x y = modifiedSddWeight y x := by
  rw [modifiedSddWeight_def, modifiedSddWeight_def, add_comm (x / y)]

/-- For positive inputs, `modifiedSddWeight x y` equals the ratio of the quadratic mean to the
geometric mean. -/
theorem modifiedSddWeight_eq_qm_div_gm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    modifiedSddWeight x y = quadraticMean x y / geometricMean x y := by
  rw [modifiedSddWeight_def, quadraticMean_def, geometricMean_def,
    ← Real.sqrt_div (by positivity)]
  congr 1
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  field_simp [hx0, hy0]

/-- The modified symmetric division deg index `∑_{vw ∈ E(G)} √((d_v / d_w + d_w / d_v) / 2)`. -/
noncomputable def modifiedSddIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ modifiedSddWeight x y) (fun _ _ ↦ modifiedSddWeight_comm _ _)

theorem modifiedSddIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    modifiedSddIndex G =
      G.edgeDegreeSum (fun x y ↦ modifiedSddWeight x y)
        (fun _ _ ↦ modifiedSddWeight_comm _ _) := by
  rfl

/-- Symmetry of the ratio `quadraticMean x y / geometricMean x y`. -/
lemma qm_div_gm_comm (x y : ℝ) :
    quadraticMean x y / geometricMean x y = quadraticMean y x / geometricMean y x := by
  rw [quadraticMean_comm, geometricMean_comm]

/-- The BID index with edge weight `quadraticMean / geometricMean` equals `modifiedSddIndex G`. -/
theorem modifiedSddIndex_eq_qm_div_gm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    modifiedSddIndex G =
      bidIndex G (fun x y ↦ quadraticMean x y / geometricMean x y)
        (fun _ _ ↦ qm_div_gm_comm _ _) := by
  rw [modifiedSddIndex_def, bidIndex_def]
  exact edgeDegreeSum_congr_of_pos G _ _ fun hx hy ↦
    modifiedSddWeight_eq_qm_div_gm (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)

end MeansAndBID

/-! ### 2. The Harmonic-Arithmetic Weight and Index -/

section HarmonicArithmetic

/-- The harmonic-arithmetic (HA) edge weight `4 * x * y / (x + y) ^ 2`. -/
noncomputable def harmonicArithmeticWeight (x y : ℝ) : ℝ := 4 * x * y / (x + y) ^ 2

theorem harmonicArithmeticWeight_def (x y : ℝ) :
    harmonicArithmeticWeight x y = 4 * x * y / (x + y) ^ 2 := by
  rfl

lemma harmonicArithmeticWeight_comm (x y : ℝ) :
    harmonicArithmeticWeight x y = harmonicArithmeticWeight y x := by
  rw [harmonicArithmeticWeight_def, harmonicArithmeticWeight_def, mul_right_comm 4 x y,
    add_comm x y]

/-- Whenever `x + y ≠ 0`, `harmonicArithmeticWeight x y` is the ratio of the harmonic mean to the
arithmetic mean. -/
theorem harmonicArithmeticWeight_eq_harmonicMean_div_arithmeticMean {x y : ℝ} (hxy : x + y ≠ 0) :
    harmonicArithmeticWeight x y = harmonicMean x y / arithmeticMean x y := by
  rw [harmonicArithmeticWeight_def, harmonicMean_def, arithmeticMean_def]
  field_simp [hxy]
  ring

/-- Nonnegativity of `harmonicArithmeticWeight` on nonnegative arguments. -/
theorem harmonicArithmeticWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ harmonicArithmeticWeight x y := by
  rw [harmonicArithmeticWeight_def]
  positivity

/-- Positivity of `harmonicArithmeticWeight` on positive arguments. -/
theorem harmonicArithmeticWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < harmonicArithmeticWeight x y := by
  rw [harmonicArithmeticWeight_def]
  positivity

/-- Diagonal evaluation `harmonicArithmeticWeight d d = 1` for `d ≠ 0`. -/
@[simp, grind =]
theorem harmonicArithmeticWeight_self {d : ℝ} (hd : d ≠ 0) :
    harmonicArithmeticWeight d d = 1 := by
  rw [harmonicArithmeticWeight_def]
  have h2d : d + d ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hd
  field_simp [h2d]
  ring

/-- Upper bound `harmonicArithmeticWeight x y ≤ 1` for all real `x, y`. -/
theorem harmonicArithmeticWeight_le_one (x y : ℝ) :
    harmonicArithmeticWeight x y ≤ 1 := by
  rw [harmonicArithmeticWeight_def]
  by_cases hxy : x + y = 0
  · simp [hxy]
  · have hpos : 0 < (x + y) ^ 2 := sq_pos_of_ne_zero hxy
    rw [div_le_one hpos]
    nlinarith [sq_nonneg (x - y)]

/-- Equality `harmonicArithmeticWeight x y = 1` holds for nonzero `x + y` iff `x = y`. -/
theorem harmonicArithmeticWeight_eq_one_iff {x y : ℝ} (hxy : x + y ≠ 0) :
    harmonicArithmeticWeight x y = 1 ↔ x = y := by
  rw [harmonicArithmeticWeight_def, div_eq_one_iff_eq (pow_ne_zero 2 hxy)]
  constructor
  · intro h
    have hsq : (x - y) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h; subst h; ring

/-- The **harmonic-arithmetic (HA) index**
`HA(G) = ∑_{vw ∈ E(G)} 4 * d_v * d_w / (d_v + d_w)^2` of a finite simple graph `G`. -/
noncomputable def harmonicArithmeticIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ harmonicArithmeticWeight x y)
    (fun _ _ ↦ harmonicArithmeticWeight_comm _ _)

theorem harmonicArithmeticIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    harmonicArithmeticIndex G =
      G.edgeDegreeSum (fun x y ↦ harmonicArithmeticWeight x y)
        (fun _ _ ↦ harmonicArithmeticWeight_comm _ _) := by
  rfl

/-- Edge-finset sum formula for `harmonicArithmeticIndex`. -/
theorem harmonicArithmeticIndex_eq_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    harmonicArithmeticIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ harmonicArithmeticWeight (G.degree u) (G.degree v),
          fun _ _ ↦ harmonicArithmeticWeight_comm _ _⟩ e := by
  rfl

/-- Bridge to `SimpleGraph.degreeTopologicalIndex`. -/
theorem harmonicArithmeticIndex_eq_degreeTopologicalIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G = G.degreeTopologicalIndex harmonicArithmeticWeight :=
  (G.degreeTopologicalIndex_eq_edgeDegreeSum harmonicArithmeticWeight
    harmonicArithmeticWeight_comm).symm

/-- Symmetry of the ratio `harmonicMean x y / arithmeticMean x y`. -/
lemma hm_div_am_comm (x y : ℝ) :
    harmonicMean x y / arithmeticMean x y = harmonicMean y x / arithmeticMean y x := by
  rw [harmonicMean_comm, arithmeticMean_comm]

/-- The harmonic-arithmetic index equals the BID index whose edge weight is the ratio of the
harmonic mean to the arithmetic mean of end-vertex degrees. -/
theorem harmonicArithmeticIndex_eq_bid_hm_div_am {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicArithmeticIndex G =
      bidIndex G (fun x y ↦ harmonicMean x y / arithmeticMean x y)
        (fun _ _ ↦ hm_div_am_comm _ _) := by
  rw [harmonicArithmeticIndex_def, bidIndex_def]
  exact edgeDegreeSum_congr_of_pos G _ _ fun hx hy ↦
    harmonicArithmeticWeight_eq_harmonicMean_div_arithmeticMean (by positivity)

/-- Grouped edge-degree-count formula `HA(G) = ∑_{1 ≤ i ≤ j ≤ B} m_{ij}(G) HA_w(i, j)` whenever
`G.maxDegree ≤ B`. -/
theorem harmonicArithmeticIndex_eq_sum_Icc_edgeDegreeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (hB : G.maxDegree ≤ B) :
    harmonicArithmeticIndex G =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (G.edgeDegreeCount i j : ℝ) * harmonicArithmeticWeight i j :=
  G.edgeDegreeSum_eq_sum_Icc_edgeDegreeCount hB _ _

/-- Graph isomorphisms preserve `harmonicArithmeticIndex`. -/
theorem Iso.harmonicArithmeticIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    harmonicArithmeticIndex G = harmonicArithmeticIndex H :=
  e.edgeDegreeSum_eq _ _

/-- On the edgeless graph `⊥`, `harmonicArithmeticIndex` vanishes. -/
@[simp, grind =]
theorem harmonicArithmeticIndex_bot {V : Type*} [Fintype V] :
    harmonicArithmeticIndex (⊥ : SimpleGraph V) = 0 := by
  rw [harmonicArithmeticIndex_def]
  exact edgeDegreeSum_bot _ _

/-- Nonnegativity of `harmonicArithmeticIndex`. -/
theorem harmonicArithmeticIndex_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ harmonicArithmeticIndex G := by
  rw [harmonicArithmeticIndex_def]
  exact G.edgeDegreeSum_nonneg _ fun _ _ _ ↦
    harmonicArithmeticWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `HA(G) ≤ |E(G)|` for every finite simple graph `G`. -/
theorem harmonicArithmeticIndex_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    harmonicArithmeticIndex G ≤ (#G.edgeFinset : ℝ) := by
  rw [harmonicArithmeticIndex_def]
  simpa using G.edgeDegreeSum_le_card_mul (w := fun x y ↦ harmonicArithmeticWeight x y)
    (c := 1) _ fun u v _ ↦ harmonicArithmeticWeight_le_one (G.degree u : ℝ) (G.degree v : ℝ)

/-- For a `d`-regular graph with `d ≠ 0`, `HA(G) = |E(G)|`. -/
theorem IsRegularOfDegree.harmonicArithmeticIndex_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : d ≠ 0)
    (hreg : G.IsRegularOfDegree d) :
    harmonicArithmeticIndex G = (#G.edgeFinset : ℝ) := by
  rw [harmonicArithmeticIndex_def, hreg.edgeDegreeSum_eq,
    harmonicArithmeticWeight_self (Nat.cast_ne_zero.mpr hd), mul_one]

/-- On the complete graph `K_n = ⊤` on `n` vertices, `HA(K_n) = n.choose 2`. -/
theorem harmonicArithmeticIndex_top {V : Type*} [Fintype V] [DecidableEq V] :
    harmonicArithmeticIndex (⊤ : SimpleGraph V) = ((Fintype.card V).choose 2 : ℝ) := by
  by_cases h : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
    have hc : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [harmonicArithmeticIndex_def, edgeDegreeSum_eq_zero_of_subsingleton, hc, Nat.cast_zero]
  · have hne : Fintype.card V - 1 ≠ 0 := by omega
    rw [IsRegularOfDegree.harmonicArithmeticIndex_eq hne IsRegularOfDegree.top,
      card_edgeFinset_top_eq_card_choose_two]

end HarmonicArithmetic

/-! ### 3. Molecular Trees and $\Gamma_{HA}$ -/

section MolecularTree

/-- A **molecular tree** is a finite tree whose maximum degree does not exceed `4`. -/
def IsMolecularTree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ G.maxDegree ≤ 4

theorem isMolecularTree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMolecularTree G = (G.IsTree ∧ G.maxDegree ≤ 4) := by
  rfl

@[simp, grind =]
theorem isMolecularTree_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMolecularTree G ↔ G.IsTree ∧ G.maxDegree ≤ 4 := by
  rfl

theorem isMolecularTree_iff_forall_degree_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMolecularTree G ↔ G.IsTree ∧ ∀ v : V, G.degree v ≤ 4 := by
  rw [isMolecularTree_iff, G.maxDegree_le_iff_forall_degree_le 4]

lemma IsMolecularTree.isTree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsMolecularTree G) : G.IsTree := h.1

lemma IsMolecularTree.maxDegree_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsMolecularTree G) : G.maxDegree ≤ 4 := h.2

lemma IsMolecularTree.degree_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsMolecularTree G) (v : V) : G.degree v ≤ 4 :=
  (G.degree_le_maxDegree v).trans h.2

/-- Graph isomorphisms preserve `IsMolecularTree`. -/
theorem Iso.isMolecularTree_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsMolecularTree G ↔ IsMolecularTree H := by
  rw [isMolecularTree_iff_forall_degree_le_four, isMolecularTree_iff_forall_degree_le_four,
    e.isTree_iff]
  refine and_congr Iff.rfl ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hd := e.degree_eq (e.symm w)
    rw [e.apply_symm_apply] at hd
    rw [hd]
    exact h (e.symm w)
  · rw [← e.degree_eq v]
    exact h (e v)

/-- Every path graph `pathGraph n` with `n ≥ 1` is a molecular tree. -/
theorem isMolecularTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : IsMolecularTree (pathGraph n) := by
  refine (isMolecularTree_iff_forall_degree_le_four _).mpr
    ⟨isTree_pathGraph.mpr (by omega), fun v ↦ ?_⟩
  by_cases hn1 : n ≤ 1
  · rw [degree_pathGraph_of_le_one hn1 v]; omega
  · have hn2 : 2 ≤ n := by omega
    rcases eq_or_ne v.1 0 with h0 | h0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext h0
      rw [hv, degree_pathGraph_zero hn2]; omega
    · rcases eq_or_ne v.1 (n - 1) with hl | hl
      · have hv : v = ⟨n - 1, by omega⟩ := Fin.ext hl
        rw [hv, degree_pathGraph_last hn2]; omega
      · have hgt : 0 < v.1 := Nat.pos_of_ne_zero h0
        have hlt : v.1 + 1 < n := by have := v.isLt; omega
        rw [degree_pathGraph_of_interior hgt hlt]; omega

/-- A star graph `starGraph r` is a molecular tree iff `Fintype.card V ≤ 5`. -/
theorem isMolecularTree_starGraph_iff {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    IsMolecularTree (starGraph r) ↔ Fintype.card V ≤ 5 := by
  rw [isMolecularTree_iff_forall_degree_le_four]
  refine ⟨fun ⟨_, hdeg⟩ ↦ ?_, fun hcard ↦ ⟨isTree_starGraph r, fun v ↦ ?_⟩⟩
  · have hr := hdeg r
    rw [degree_starGraph_center] at hr
    omega
  · by_cases hvr : v = r
    · subst hvr; rw [degree_starGraph_center]; omega
    · rw [degree_starGraph_of_ne_center hvr]; omega

/-- The nonnegative edge-degree excess `Γ_{HA}(G)`:
`(83/225) m_{1,2} + (3/20) m_{1,3} + (6/25) m_{2,2} + (3/25) m_{2,3}
  + (2/225) m_{2,4} + (2/25) m_{3,3} + (24/1225) m_{3,4}`. -/
noncomputable def gammaHA {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (83 / 225 : ℝ) * (G.edgeDegreeCount 1 2 : ℝ) +
    (3 / 20 : ℝ) * (G.edgeDegreeCount 1 3 : ℝ) +
    (6 / 25 : ℝ) * (G.edgeDegreeCount 2 2 : ℝ) +
    (3 / 25 : ℝ) * (G.edgeDegreeCount 2 3 : ℝ) +
    (2 / 225 : ℝ) * (G.edgeDegreeCount 2 4 : ℝ) +
    (2 / 25 : ℝ) * (G.edgeDegreeCount 3 3 : ℝ) +
    (24 / 1225 : ℝ) * (G.edgeDegreeCount 3 4 : ℝ)

theorem gammaHA_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaHA G =
      (83 / 225 : ℝ) * (G.edgeDegreeCount 1 2 : ℝ) +
        (3 / 20 : ℝ) * (G.edgeDegreeCount 1 3 : ℝ) +
        (6 / 25 : ℝ) * (G.edgeDegreeCount 2 2 : ℝ) +
        (3 / 25 : ℝ) * (G.edgeDegreeCount 2 3 : ℝ) +
        (2 / 225 : ℝ) * (G.edgeDegreeCount 2 4 : ℝ) +
        (2 / 25 : ℝ) * (G.edgeDegreeCount 3 3 : ℝ) +
        (24 / 1225 : ℝ) * (G.edgeDegreeCount 3 4 : ℝ) := by
  rfl

/-- Nonnegativity of `gammaHA`. -/
theorem gammaHA_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ gammaHA G := by
  rw [gammaHA_def]
  positivity

/-- Graph isomorphisms preserve `gammaHA`. -/
theorem Iso.gammaHA_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    gammaHA G = gammaHA H := by
  simp only [gammaHA_def, e.edgeDegreeCount_eq]

end MolecularTree

/-! ### 4. Monotonicity of $\Phi(x) = 4x / (x + 1)^2$ -/

section PhiMonotone

/-- The auxiliary rational function `Φ(x) = 4x / (x + 1)^2`. -/
noncomputable def phi (x : ℝ) : ℝ := 4 * x / (x + 1) ^ 2

theorem phi_def (x : ℝ) : phi x = 4 * x / (x + 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem phi_one : phi 1 = 1 := by
  rw [phi_def]; norm_num

@[simp, grind =]
theorem phi_two : phi 2 = 8 / 9 := by
  rw [phi_def]; norm_num

theorem phi_pos {x : ℝ} (hx : 0 < x) : 0 < phi x := by
  rw [phi_def]; positivity

theorem phi_sub_phi_eq {x y : ℝ} (hx : x + 1 ≠ 0) (hy : y + 1 ≠ 0) :
    phi x - phi y = 4 * (y - x) * (x * y - 1) / ((x + 1) ^ 2 * (y + 1) ^ 2) := by
  rw [phi_def, phi_def]
  field_simp [hx, hy]
  ring

/-- The rational function `Φ(x) = 4x / (x + 1)^2` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_phi : StrictAntiOn phi (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) < y := lt_of_le_of_lt hx1 hxy
  have hx0 : x + 1 ≠ 0 := by linarith
  have hy0 : y + 1 ≠ 0 := by linarith
  have hxy_prod : 1 < x * y := by nlinarith
  have hdiff : 0 < phi x - phi y := by
    rw [phi_sub_phi_eq hx0 hy0]
    have h1 : 0 < y - x := sub_pos.mpr hxy
    have h2 : 0 < x * y - 1 := sub_pos.mpr hxy_prod
    positivity
  linarith

/-- For `y ≠ 0`, `harmonicArithmeticWeight x y = phi (x / y)`. -/
theorem harmonicArithmeticWeight_eq_phi_div {x y : ℝ} (hy : y ≠ 0) :
    harmonicArithmeticWeight x y = phi (x / y) := by
  rw [harmonicArithmeticWeight_def, phi_def]
  field_simp [hy]

/-- Lower bound for `harmonicArithmeticWeight x y` when `0 < x ≤ y` and `y ≤ C * x`, with
exact equality characterization `y = C * x`. -/
theorem harmonicArithmeticWeight_ge_phi_of_le {x y C : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hC : y ≤ C * x) :
    phi C ≤ harmonicArithmeticWeight x y := by
  rw [harmonicArithmeticWeight_comm, harmonicArithmeticWeight_eq_phi_div hx.ne']
  have h1 : (1 : ℝ) ≤ y / x := (one_le_div hx).mpr hxy
  have h2 : y / x ≤ C := (div_le_iff₀ hx).mpr hC
  exact strictAntiOn_phi.antitoneOn h1 (h1.trans h2) h2

/-- Equality characterization for `harmonicArithmeticWeight_ge_phi_of_le`. -/
theorem harmonicArithmeticWeight_eq_phi_iff {x y C : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hC : y ≤ C * x) :
    harmonicArithmeticWeight x y = phi C ↔ y = C * x := by
  rw [harmonicArithmeticWeight_comm, harmonicArithmeticWeight_eq_phi_div hx.ne']
  have h1 : (1 : ℝ) ≤ y / x := (one_le_div hx).mpr hxy
  have h2 : y / x ≤ C := (div_le_iff₀ hx).mpr hC
  constructor
  · intro heq
    have hrat : y / x = C := by
      by_contra hne
      have hlt : y / x < C := lt_of_le_of_ne h2 hne
      exact (strictAntiOn_phi h1 (h1.trans h2) hlt).ne' heq
    exact (div_eq_iff hx.ne').mp hrat
  · intro heq
    rw [heq, mul_div_cancel_right₀ C hx.ne']

/-- For `2 ≤ d` (`d : ℕ`), `harmonicArithmeticWeight 1 d ≤ 8 / 9`, with equality iff `d = 2`. -/
theorem harmonicArithmeticWeight_le_eight_ninths_of_one {d : ℕ} (hd : 2 ≤ d) :
    harmonicArithmeticWeight 1 d ≤ 8 / 9 := by
  rw [harmonicArithmeticWeight_comm, harmonicArithmeticWeight_eq_phi_div one_ne_zero, div_one,
    ← phi_two]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h1d : (1 : ℝ) ≤ (d : ℝ) := h12.trans hd2
  exact strictAntiOn_phi.antitoneOn h12 h1d hd2

/-- Equality `harmonicArithmeticWeight 1 d = 8 / 9` for `2 ≤ d` holds iff `d = 2`. -/
theorem harmonicArithmeticWeight_eq_eight_ninths_iff_of_one {d : ℕ} (hd : 2 ≤ d) :
    harmonicArithmeticWeight 1 d = 8 / 9 ↔ d = 2 := by
  rw [harmonicArithmeticWeight_comm, harmonicArithmeticWeight_eq_phi_div one_ne_zero, div_one,
    ← phi_two]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h1d : (1 : ℝ) ≤ (d : ℝ) := h12.trans hd2
  constructor
  · intro heq
    by_contra hne
    have hlt : (2 : ℝ) < (d : ℝ) := lt_of_le_of_ne hd2 (by exact_mod_cast Ne.symm hne)
    exact (strictAntiOn_phi h12 h1d hlt).ne heq
  · intro h; subst h; rfl

end PhiMonotone

end Papers.arxiv_2302_11099

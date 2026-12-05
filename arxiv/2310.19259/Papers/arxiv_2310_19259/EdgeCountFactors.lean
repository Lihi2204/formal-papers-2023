module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyan Ma, Ligong Wang, "Distance spectral
   conditions for $ID$-factor-critical and fractional $[a, b]$-factor of graphs",
   arXiv:2310.19259, https://arxiv.org/abs/2310.19259. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SpectralRadius
public import PaperLib.Combinatorics.GraphFactor.FractionalFactor
public import PaperLib.Combinatorics.GraphFactor.KFactor
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# Edge-Count Factor Criteria and Distance Signless Laplacian Bound

This module formalizes four combinatorial and distance-spectral background results used in
Ma and Wang (`arXiv:2310.19259`), proved under standard Lean axioms from canonical `PaperLib`
and `Mathlib` graph theory interfaces.

## Main declarations

- **Fractional `[a, b]`-factor edge-count criterion** (`fractionalABFactor_of_card_edgeFinset_ge`
  and the parity-free strict variant `fractionalABFactor_of_card_edgeFinset_gt`, Fan–Liu–Ao 2023).
- **Fractional `[a, b]`-deleted edge-count criterion**
  (`fractionalABDeleted_of_card_edgeFinset_ge`, Zhou–Zhang 2023).
- **`k`-factor edge-count criterion** (`hasKFactor_of_card_edgeFinset_gt`, Wei–Zhang 2023).
- **Distance signless Laplacian spectral lower bound**
  (`four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius`, Xing–Zhou–Li 2014):
  $\mu_1(D^Q(G)) \ge 4\sigma(G)/n$ and its transmission-regularity equality characterization.
- **Non-complete non-vacuity witnesses**: `witness_noncomplete_fractionalABFactor_ge`,
  `witness_noncomplete_fractionalABFactor_gt`, `witness_noncomplete_fractionalABDeleted`,
  `witness_noncomplete_hasKFactor` (`K₇ - e`), and `witness_cycle4_distSignlessLap` (`C₄`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.19259`):
- : `fractionalABFactor_of_card_edgeFinset_ge`,
  `fractionalABFactor_of_card_edgeFinset_gt`.
- : `fractionalABDeleted_of_card_edgeFinset_ge`.
- : `hasKFactor_of_card_edgeFinset_gt`.
- : `four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius`.

## Formalization notes

Documents and repairs the omitted `\max` notation in  (`b ≥ {a, 3}` and
`n ≥ {a + 2, 7}` in `main.tex:202`) as `max a 3 ≤ b` and `max (a + 2) 7 ≤ Fintype.card V` in
`fractionalABDeleted_of_card_edgeFinset_ge`; see `Papers/arxiv_2310_19259/README.md`
(`## Formalization Notes`, §5).
-/

public section

namespace Papers.arxiv_2310_19259

open SimpleGraph

section EdgePartitionHelpers

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma two_mul_choose_two_add_le_of_real_le {n a k e : ℕ}
    (h : ((n - 1).choose 2 : ℝ) + ((a : ℝ) + (k : ℝ)) / 2 ≤ (e : ℝ)) :
    (n - 1) * (n - 2) + a + k ≤ 2 * e := by
  have hnat : 2 * (n - 1).choose 2 + a + k ≤ 2 * e :=
    Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have hc := two_mul_choose_two (n - 1)
  rw [show n - 1 - 1 = n - 2 by omega] at hc; omega

private lemma two_mul_choose_two_add_lt_of_real_lt {n a k e : ℕ}
    (h : ((n - 1).choose 2 : ℝ) + ((a : ℝ) + (k : ℝ)) / 2 < (e : ℝ)) :
    (n - 1) * (n - 2) + a + k + 1 ≤ 2 * e := by
  have hnat : 2 * (n - 1).choose 2 + a + k < 2 * e :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have hc := two_mul_choose_two (n - 1)
  rw [show n - 1 - 1 = n - 2 by omega] at hc; omega

private lemma two_mul_card_edgeFinset_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Sym2 V → Prop) [DecidablePred P] :
    2 * (G.edgeFinset.filter P).card =
      (Finset.univ.filter fun d : G.Dart ↦ P d.edge).card := by
  classical
  let D := Finset.univ.filter fun d : G.Dart ↦ P d.edge
  let E := G.edgeFinset.filter P
  have hmap : ∀ d ∈ D, d.edge ∈ E := fun d hd ↦
    Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr d.edge_mem, (Finset.mem_filter.mp hd).2⟩
  have hfib : ∀ e ∈ E,
      (D.filter fun d : G.Dart ↦ d.edge = e).card = 2 := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have he' := Finset.mem_filter.mp he
    let d₀ : G.Dart := ⟨(u, v), G.mem_edgeFinset.mp he'.1⟩
    have hset : D.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
      ext d
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hde⟩
        have hmem : d ∈ Finset.univ.filter fun d' : G.Dart ↦ d'.edge = d₀.edge :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hde⟩
        rwa [Dart.edge_fiber d₀, Finset.mem_insert, Finset.mem_singleton] at hmem
      · rintro (rfl | rfl)
        · exact ⟨he'.2, rfl⟩
        · have hsymm : d₀.symm.edge = s(u, v) := Sym2.eq_swap
          exact ⟨hsymm ▸ he'.2, hsymm⟩
    rw [hset, Finset.card_pair d₀.symm_ne.symm]
  have hsum : D.card = ∑ e ∈ E, (D.filter fun d : G.Dart ↦ d.edge = e).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap (fun _ ↦ 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_eq_sum_ones _).symm
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_dart_filter_fst_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A ∧ d.snd ∈ B).card =
      ∑ v ∈ A, (G.neighborFinset v ∩ B).card := by
  classical
  let D := Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A ∧ d.snd ∈ B
  have hmap : ∀ d ∈ D, d.fst ∈ A := fun d hd ↦ (Finset.mem_filter.mp hd).2.1
  have hsum : D.card = ∑ v ∈ A, (D.filter fun d : G.Dart ↦ d.fst = v).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap (fun _ ↦ 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_eq_sum_ones _).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun v hvA ↦ Finset.card_bij (fun d _ ↦ d.snd) (fun d hd ↦ ?_)
    (fun d₁ hd₁ d₂ hd₂ heq ↦ Dart.ext _ _
      (Prod.ext ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq))
    (fun w hw ↦ by
      obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
      exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hwN⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA, hwB⟩, rfl⟩, rfl⟩)
  obtain ⟨hdD, hfst⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v d.snd).mpr (hfst ▸ d.adj),
    (Finset.mem_filter.mp hdD).2.2⟩

private lemma two_mul_card_edgeFinset_within {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A).card =
      ∑ v ∈ A, (G.neighborFinset v ∩ A).card := by
  classical
  rw [two_mul_card_edgeFinset_filter, ← card_dart_filter_fst_snd]
  congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ⟨h d.fst (Sym2.mem_mk_left _ _), h d.snd (Sym2.mem_mk_right _ _)⟩, ?_⟩
  rintro ⟨h1, h2⟩ v hv
  rw [Dart.edge, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> assumption

private lemma two_mul_card_edgeFinset_within_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    2 * (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A).card ≤ A.card * (A.card - 1) := by
  classical
  rw [two_mul_card_edgeFinset_within]
  calc ∑ v ∈ A, (G.neighborFinset v ∩ A).card
      ≤ ∑ v ∈ A, (A.erase v).card := by
        refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card fun w hw ↦ ?_
        obtain ⟨hwN, hwA⟩ := Finset.mem_inter.mp hw
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwN).ne.symm, hwA⟩
    _ = ∑ _v ∈ A, (A.card - 1) :=
        Finset.sum_congr rfl fun v hv ↦ Finset.card_erase_of_mem hv
    _ = A.card * (A.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_edgeFinset_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    (G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ w ∈ B, e = s(u, w)).card =
      ∑ v ∈ A, (G.neighborFinset v ∩ B).card := by
  classical
  have h2 : 2 * (G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ w ∈ B, e = s(u, w)).card =
      (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A ∧ d.snd ∈ B).card +
        (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ A).card := by
    rw [two_mul_card_edgeFinset_filter]
    have hdisj : Disjoint
        (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A ∧ d.snd ∈ B)
        (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ A) :=
      Finset.disjoint_left.mpr fun d h1 h2 ↦ Finset.disjoint_left.mp hAB
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Dart.edge,
      Sym2.eq_iff]
    constructor
    · rintro ⟨u, hu, w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hu, hw⟩
      · exact Or.inr ⟨hw, hu⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨d.fst, h1, d.snd, h2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨d.snd, h2, d.fst, h1, Or.inr ⟨rfl, rfl⟩⟩
  have hsym : (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ A).card =
      (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A ∧ d.snd ∈ B).card := by
    refine Finset.card_bij (fun d _ ↦ d.symm)
      (fun d hd ↦ by obtain ⟨hB, hA⟩ := (Finset.mem_filter.mp hd).2
                     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩)
      (fun _ _ _ _ heq ↦ by simpa using congrArg Dart.symm heq)
      (fun d hd ↦ by
        obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hd).2
        exact ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hA⟩, d.symm_symm⟩)
  rw [hsym, card_dart_filter_fst_snd] at h2
  omega

private lemma card_edgeFinset_between_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    (G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ w ∈ B, e = s(u, w)).card ≤ A.card * B.card := by
  classical
  rw [card_edgeFinset_between G hAB]
  calc ∑ v ∈ A, (G.neighborFinset v ∩ B).card
      ≤ ∑ _v ∈ A, B.card :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]

private lemma edge_partition_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hST : Disjoint S T) :
    let R := Finset.univ \ (S ∪ T)
    let eSR := (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S ∪ R).card
    let eT := (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T).card
    let eTR := (G.edgeFinset.filter fun e ↦ ∃ u ∈ T, ∃ w ∈ R, e = s(u, w)).card
    let q := ∑ v ∈ T, (G.neighborFinset v \ S).card
    S.card + T.card + R.card = Fintype.card V ∧
      2 * eT + eTR = q ∧
      eTR ≤ T.card * R.card ∧
      2 * G.edgeFinset.card ≤ 2 * eSR + 2 * S.card * T.card + q + eTR := by
  classical
  intro R eSR eT eTR q
  have hTR : Disjoint T R := Finset.disjoint_right.mpr fun v hvR hvT ↦
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvT)
  have hSR : Disjoint S R := Finset.disjoint_right.mpr fun v hvR hvS ↦
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ hvS)
  have hT_SR : Disjoint T (S ∪ R) := Finset.disjoint_union_right.mpr ⟨hST.symm, hTR⟩
  have hpart_v : ∀ v : V, v ∈ S ∨ v ∈ T ∨ v ∈ R := fun v ↦ by
    by_cases hv : v ∈ S ∪ T
    · exact (Finset.mem_union.mp hv).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩))
  let ESR := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S ∪ R
  let EST := G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ w ∈ T, e = s(u, w)
  let ET := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ T
  let ETR := G.edgeFinset.filter fun e ↦ ∃ u ∈ T, ∃ w ∈ R, e = s(u, w)
  have hd_SR_ST : Disjoint ESR EST := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, _, w, hwT, rfl⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.disjoint_left.mp hT_SR hwT
      ((Finset.mem_filter.mp h1).2 w (Sym2.mem_mk_right _ _))
  have hd_SR_T : Disjoint ESR ET := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with | _ u w =>
    exact Finset.disjoint_left.mp hT_SR ((Finset.mem_filter.mp h2).2 w (Sym2.mem_mk_right _ _))
      ((Finset.mem_filter.mp h1).2 w (Sym2.mem_mk_right _ _))
  have hd_SR_TR : Disjoint ESR ETR := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, huT, w, _, rfl⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.disjoint_left.mp hT_SR huT ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left _ _))
  have hd_ST_T : Disjoint EST ET := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, huS, w, _, rfl⟩ := (Finset.mem_filter.mp h1).2
    exact Finset.disjoint_left.mp hST huS ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left _ _))
  have hd_ST_TR : Disjoint EST ETR := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, huS, w, hwT, rfl⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨u', hu'T, w', hw'R, heq⟩ := (Finset.mem_filter.mp h2).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hST huS hu'T
    · exact Finset.disjoint_left.mp hSR huS hw'R
  have hd_T_TR : Disjoint ET ETR := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, _, w, hwR, rfl⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.disjoint_right.mp hTR hwR ((Finset.mem_filter.mp h1).2 w (Sym2.mem_mk_right _ _))
  have hunion : G.edgeFinset = ESR ∪ EST ∪ ET ∪ ETR := by
    ext e; constructor
    · intro he
      induction e using Sym2.ind with | _ u w =>
      have mem_sr : u ∈ S ∪ R → w ∈ S ∪ R → s(u, w) ∈ ESR ∪ EST ∪ ET ∪ ETR := fun hu hw ↦
        Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_filter.mpr ⟨he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hu) (· ▸ hw)⟩
      rcases hpart_v u with huS | huT | huR <;> rcases hpart_v w with hwS | hwT | hwR
      · exact mem_sr (Finset.mem_union_left _ huS) (Finset.mem_union_left _ hwS)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, u, huS, w, hwT, rfl⟩)))
      · exact mem_sr (Finset.mem_union_left _ huS) (Finset.mem_union_right _ hwR)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, w, hwS, u, huT, Sym2.eq_swap⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ huT) (· ▸ hwT)⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, u, huT, w, hwR, rfl⟩)
      · exact mem_sr (Finset.mem_union_right _ huR) (Finset.mem_union_left _ hwS)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨he, w, hwT, u, huR, Sym2.eq_swap⟩)
      · exact mem_sr (Finset.mem_union_right _ huR) (Finset.mem_union_right _ hwR)
    · intro he
      simp only [Finset.mem_union] at he
      rcases he with ((h | h) | h) | h <;> exact (Finset.mem_filter.mp h).1
  have hcard_eq : G.edgeFinset.card = eSR + EST.card + eT + eTR := by
    have hd1 : Disjoint (ESR ∪ EST) ET := Finset.disjoint_union_left.mpr ⟨hd_SR_T, hd_ST_T⟩
    have hd2 : Disjoint (ESR ∪ EST ∪ ET) ETR :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_SR_TR, hd_ST_TR⟩, hd_T_TR⟩
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd_SR_ST]
  have hq : 2 * eT + eTR = q := by
    dsimp only [eT, eTR, q]
    rw [two_mul_card_edgeFinset_within G T, card_edgeFinset_between G hTR,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdisj_nt : Disjoint (G.neighborFinset v ∩ T) (G.neighborFinset v ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hTR
    rw [← Finset.card_union_of_disjoint hdisj_nt]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hN, hT⟩ ↦ ⟨hN, Finset.disjoint_right.mp hST hT⟩)
        (fun ⟨hN, hR⟩ ↦ ⟨hN, Finset.disjoint_right.mp hSR hR⟩),
      fun ⟨hN, hS⟩ ↦ (hpart_v w).elim (fun h ↦ absurd h hS)
        (fun h ↦ h.elim (fun hT ↦ Or.inl ⟨hN, hT⟩) (fun hR ↦ Or.inr ⟨hN, hR⟩))⟩
  have hcard_R : S.card + T.card + R.card = Fintype.card V := by
    have h1 : R.card + (S ∪ T).card = Fintype.card V := by
      dsimp only [R]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    rw [Finset.card_union_of_disjoint hST] at h1; omega
  have heST2 : 2 * EST.card ≤ 2 * S.card * T.card := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (card_edgeFinset_between_le G hST)
  exact ⟨hcard_R, hq, card_edgeFinset_between_le G hTR, by omega⟩

private lemma sum_sdiff_ge_of_forall_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (k : ℕ)
    (hdeg : ∀ v : V, k ≤ G.degree v) :
    k * T.card ≤ (∑ v ∈ T, (G.neighborFinset v \ S).card) + S.card * T.card := by
  classical
  have h1 : ∀ v ∈ T, k ≤ (G.neighborFinset v \ S).card + S.card := fun v _ ↦ by
    have hsub : G.neighborFinset v ⊆ G.neighborFinset v \ S ∪ S := by
      rw [Finset.sdiff_union_self_eq_union]; exact Finset.subset_union_left
    exact (hdeg v).trans <| G.card_neighborFinset_eq_degree v ▸
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc k * T.card = ∑ _v ∈ T, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ T, ((G.neighborFinset v \ S).card + S.card) := Finset.sum_le_sum h1
    _ = (∑ v ∈ T, (G.neighborFinset v \ S).card) + S.card * T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]

end EdgePartitionHelpers

section FractionalABFactor

private lemma st_bounds_of_viol {a b s t q : ℕ}
    (hab : a ≤ b) (hviol : b * s + q + 1 ≤ a * t) (hdeg_T : a * t ≤ q + s * t) :
    s + 1 ≤ t ∧ a + 1 ≤ t := by
  have has_bs : a * s ≤ b * s := Nat.mul_le_mul_right s hab
  have h1 : a * s + 1 ≤ a * t := by omega
  have hst : s + 1 ≤ t := by
    by_contra hle; have := Nat.mul_le_mul_left a (by omega : t ≤ s); omega
  refine ⟨hst, ?_⟩
  by_cases hsa : a ≤ s
  · omega
  · by_contra hle
    have := Nat.mul_le_mul_left s (by omega : t ≤ a)
    rw [mul_comm s a] at this; omega

private lemma s_card_pos_of_viol {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} {a b : ℕ}
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (hviol : b * S.card + (∑ v ∈ T, (G.neighborFinset v \ S).card) + 1 ≤ a * T.card) :
    1 ≤ S.card := by
  by_contra hs0
  have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hq_ge : a * T.card ≤ ∑ v ∈ T, (G.neighborFinset v \ S).card := by
    calc a * T.card = ∑ _v ∈ T, a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ T, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = ∑ v ∈ T, (G.neighborFinset v \ S).card := Finset.sum_congr rfl fun v _ ↦ by
          rw [hSe, Finset.sdiff_empty, G.card_neighborFinset_eq_degree]
  omega

private lemma lemma7_arith {n a b s t r q eT eTR e : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn_a : a + 1 ≤ n) (hn_eq : s + t + r = n)
    (hq_eq : 2 * eT + eTR = q) (heTR : eTR ≤ t * r)
    (hviol : b * s + q + 1 ≤ a * t) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hdeg_T : a * t ≤ q + s * t)
    (he_le : 2 * e ≤ (s + r) * (s + r - 1) + 2 * s * t + q + eTR) :
    2 * e ≤ (n - 1) * (n - 2) + a + 1 ∧
      (2 * e = (n - 1) * (n - 2) + a + 1 → a = b ∧ Odd (n * a)) := by
  obtain ⟨hst_lt, ha_lt_t⟩ := st_bounds_of_viol hab hviol hdeg_T
  have hn_ge : 2 ≤ n := Nat.le_trans (Nat.succ_le_succ ha) hn_a
  have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.le_trans (by decide : 1 ≤ 2) hn_ge)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub hn_ge]; norm_num
  have hcast_sr : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hle_z : (2 * e : ℤ) ≤ ((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR := by
    rw [← hcast_sr]; exact_mod_cast he_le
  have hn_z : (n : ℤ) = s + t + r := by exact_mod_cast hn_eq.symm
  have hrem_eTR : 0 ≤ (t : ℤ) * r - eTR := by
    linarith only [(by exact_mod_cast heTR : (eTR : ℤ) ≤ t * r)]
  have hrem_q : 0 ≤ (a : ℤ) * t - b * s - 1 - q := by
    linarith only [(by exact_mod_cast hviol : (b : ℤ) * s + q + 1 ≤ a * t)]
  have hrem_ba : 0 ≤ ((b : ℤ) - a) * s :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (Nat.cast_nonneg s)
  have hid : ((n : ℤ) - 1) * ((n : ℤ) - 2) + a + 1 -
      (((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR) =
      (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - a) + (a - 2) * s + 2 +
        ((b : ℤ) - a) * s + ((a : ℤ) * t - b * s - 1 - q) + ((t : ℤ) * r - eTR) := by
    rw [hn_z]; ring
  have hdiff_z : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - a) + (a - 2) * s + 2 +
      ((b : ℤ) - a) * s + ((a : ℤ) * t - b * s - 1 - q) + ((t : ℤ) * r - eTR) ≤
      ((n : ℤ) - 1) * ((n : ℤ) - 2) + a + 1 - (2 * e : ℤ) := by
    linarith [hle_z, hid]
  have finish_lt : (2 * e : ℤ) < ((n : ℤ) - 1) * ((n : ℤ) - 2) + a + 1 →
      2 * e ≤ (n - 1) * (n - 2) + a + 1 ∧
        (2 * e = (n - 1) * (n - 2) + a + 1 → a = b ∧ Odd (n * a)) := fun hlt_z ↦ by
    have hlt_n : 2 * e < (n - 1) * (n - 2) + a + 1 := by
      rw [← hcast1, ← hcast2] at hlt_z; exact_mod_cast hlt_z
    exact ⟨hlt_n.le, fun heq ↦ absurd heq hlt_n.ne⟩
  by_cases ht_ge : a + 2 ≤ t
  · by_cases ha2 : 2 ≤ a
    · refine finish_lt ?_
      have ht2_z : (2 : ℤ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
      have hta_z : (a : ℤ) + 2 ≤ t := by exact_mod_cast ht_ge
      have ha2_z : (2 : ℤ) ≤ a := by exact_mod_cast ha2
      linarith only [hdiff_z, hrem_ba, hrem_q, hrem_eTR,
        mul_nonneg (Nat.cast_nonneg r) (by linarith only [ht2_z] : 0 ≤ (t : ℤ) - 2),
        mul_nonneg (by linarith only [ht2_z] : 0 ≤ (t : ℤ) - 1)
          (by linarith only [hta_z] : 0 ≤ (t : ℤ) - 2 - a),
        mul_nonneg (by linarith only [ha2_z] : 0 ≤ (a : ℤ) - 2) (Nat.cast_nonneg s)]
    · have ha1 : a = 1 := by omega
      subst ha1; simp only [Nat.cast_one] at *
      by_cases ht4 : 4 ≤ t
      · refine finish_lt ?_
        have hs_le : (s : ℤ) + 1 ≤ t := by exact_mod_cast hst_lt
        have ht4' : (4 : ℤ) ≤ t := by exact_mod_cast ht4
        have hpoly : ((t : ℤ) - 1) * (t - 2 - 1) + (1 - 2) * s + 2 =
            (t - 1) * (t - 4) + (t - 1 - s) + 2 := by ring
        linarith only [hdiff_z, hpoly, hs_le, hrem_ba, hrem_q, hrem_eTR,
          mul_nonneg (Nat.cast_nonneg r) (by linarith only [ht4'] : 0 ≤ (t : ℤ) - 2),
          mul_nonneg (by linarith only [ht4'] : 0 ≤ (t : ℤ) - 1) (sub_nonneg.mpr ht4')]
      · have ht_z : (t : ℤ) = 3 := by exact_mod_cast (by omega : t = 3)
        by_cases hs1' : s = 1
        · have hs_z : (s : ℤ) = 1 := by exact_mod_cast hs1'
          rw [hs_z] at hrem_ba; rw [hs_z, ht_z] at hdiff_z hrem_q; rw [ht_z] at hrem_eTR
          exact finish_lt (by
            linarith only [hdiff_z, hrem_ba, hrem_q, hrem_eTR, (Nat.cast_nonneg r : (0 : ℤ) ≤ r)])
        · have hs2 : s = 2 := by omega
          have hs_z : (s : ℤ) = 2 := by exact_mod_cast hs2
          rw [hs_z] at hrem_ba; rw [hs_z, ht_z] at hdiff_z hrem_q; rw [ht_z] at hrem_eTR
          have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
          have hle_z' : (2 * e : ℤ) ≤ ((n : ℤ) - 1) * ((n : ℤ) - 2) + 1 + 1 := by
            linarith only [hdiff_z, hrem_ba, hrem_q, hrem_eTR, hr0]
          have hle_n : 2 * e ≤ (n - 1) * (n - 2) + 1 + 1 := by
            rw [← hcast1, ← hcast2] at hle_z'; exact_mod_cast hle_z'
          refine ⟨hle_n, fun heq ↦ ?_⟩
          have heq_z : (2 * e : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) + 1 + 1 := by
            rw [← hcast1, ← hcast2]; exact_mod_cast heq
          have hr0' : r = 0 := by
            by_contra hr_pos
            have : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
            linarith only [hdiff_z, hrem_ba, hrem_q, hrem_eTR, heq_z, this]
          have hb1 : b = 1 := by
            by_contra hb_ne
            have : (2 : ℤ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
            linarith only [hdiff_z, hrem_q, hrem_eTR, heq_z, hr0, this]
          exact ⟨hb1.symm, by rw [show n = 5 by omega, mul_one]; exact ⟨2, by ring⟩⟩
  · have ht_eq : t = a + 1 := by omega
    have hb_eq : b = a := by
      by_contra hne
      have hba1 : a + 1 ≤ b := by omega
      by_cases hsa : s = a
      · have hmul : (a + 1) * a ≤ b * a := Nat.mul_le_mul_right a hba1
        rw [hsa, ht_eq] at hviol; rw [mul_comm (a + 1) a] at hmul; omega
      · have hq_ge : (a + 1) * (a - s) ≤ q := by
          have : a * (a + 1) ≤ q + s * (a + 1) := by rwa [ht_eq] at hdeg_T
          have hmul : (a + 1) * (a - s) + s * (a + 1) = a * (a + 1) := by
            zify [show s ≤ a by omega]; ring
          omega
        have hmul1 : (a + 1) * s ≤ b * s := Nat.mul_le_mul_right s hba1
        have hmul2 : (a + 1) * s + (a + 1) * (a - s) = a * (a + 1) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega), mul_comm]
        rw [ht_eq] at hviol; omega
    subst b
    have ht_z : (t : ℤ) = a + 1 := by exact_mod_cast ht_eq
    have hq_diff : (a - 2 : ℤ) * (s - 1) + r * (a - 1) ≤
        ((n : ℤ) - 1) * ((n : ℤ) - 2) + a + 1 - (2 * e : ℤ) := by
      have hpoly : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - a) + (a - 2) * s + 2 +
          ((a : ℤ) - a) * s = (a - 2) * (s - 1) + r * (a - 1) := by rw [ht_z]; ring
      linarith only [hdiff_z, hpoly, hrem_q, hrem_eTR]
    by_cases hr_pos : 1 ≤ r
    · refine finish_lt ?_
      by_cases ha1 : a = 1
      · subst ha1; simp only [Nat.cast_one] at *
        have hs1' : s = 1 := by omega
        have ht2 : t = 2 := by omega
        have hq0 : q = 0 := by rw [hs1', ht2] at hviol; omega
        have heTR0 : eTR = 0 := by omega
        have hid1 : ((n : ℤ) - 1) * ((n : ℤ) - 2) + 1 + 1 -
            (((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR) = 2 * r := by
          rw [hn_z, (by exact_mod_cast hs1' : (s : ℤ) = 1),
            (by exact_mod_cast ht2 : (t : ℤ) = 2),
            (by exact_mod_cast hq0 : (q : ℤ) = 0),
            (by exact_mod_cast heTR0 : (eTR : ℤ) = 0)]; ring
        linarith only [hle_z, hid1, (by exact_mod_cast hr_pos : (1 : ℤ) ≤ r)]
      · have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
        have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr_pos
        have hs1' : (1 : ℤ) ≤ s := by exact_mod_cast hs1
        linarith only [hq_diff, mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hs1'),
          mul_le_mul hr1 (by linarith only [ha2] : (1 : ℤ) ≤ a - 1)
            zero_le_one (by linarith only [ha2])]
    · have hr0 : r = 0 := by omega
      have heTR0 : eTR = 0 := by rw [hr0, mul_zero] at heTR; omega
      have hq_even : q = 2 * eT := by omega
      have he_r0 : 2 * e ≤ s * (s - 1) + 2 * s * t + q := by
        rw [hr0, add_zero] at he_le; omega
      by_cases ha3 : 3 ≤ a ∧ 2 ≤ s
      · refine finish_lt ?_
        have ha3' : (3 : ℤ) ≤ a := by exact_mod_cast ha3.1
        have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast ha3.2
        rw [(by exact_mod_cast hr0 : (r : ℤ) = 0), zero_mul, add_zero] at hq_diff
        have hmul := mul_le_mul (by linarith only [ha3'] : (1 : ℤ) ≤ a - 2)
          (by linarith only [hs2'] : (1 : ℤ) ≤ s - 1) zero_le_one (by linarith only [ha3'])
        linarith only [hq_diff, hmul]
      · rcases Nat.lt_trichotomy a 2 with ha1 | ha2 | ha3'
        · have ha1' : a = 1 := by omega
          have hs1' : s = 1 := by omega
          have ht2 : t = 2 := by omega
          have hq0 : q = 0 := by rw [ha1', hs1', ht2] at hviol; omega
          rw [hs1', ht2, hq0] at he_r0
          rw [show n = 3 by omega, ha1']
          exact ⟨by omega, fun _ ↦ ⟨rfl, ⟨1, by ring⟩⟩⟩
        · have : q ≤ 2 * 3 - 2 * s - 1 := by rw [ha2, ht_eq] at hviol; omega
          have : 2 * eT ≤ 2 * (3 - s) - 2 := by omega
          have hlt : 2 * e < (n - 1) * (n - 2) + a + 1 := by
            rw [← hn_eq, hr0, ht_eq, ha2]; rw [ht_eq, ha2] at he_r0
            rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl <;> omega
          exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
        · have hs1' : s = 1 := by omega
          have hn_eq' : n = a + 2 := by omega
          have hq_le : 2 * eT ≤ a * a - 1 := by
            rw [hs1', ht_eq] at hviol
            have : a * (a + 1) = a * a + a := by ring
            omega
          have haa : 1 ≤ a * a := Nat.mul_pos ha ha
          have hlhs_eq : (n - 1) * (n - 2) + a + 1 = a * a + 2 * a + 1 := by
            rw [hn_eq', show a + 2 - 1 = a + 1 by omega, show a + 2 - 2 = a by omega]; ring
          have he_ub : 2 * e ≤ 2 * a + 2 + 2 * eT := by
            rw [hs1', ht_eq, hq_even, Nat.sub_self] at he_r0; omega
          rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ha_odd
          · have h1k : 1 ≤ 2 * k * k := Nat.mul_pos (by omega) (by omega : 1 ≤ k)
            have hsq : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
            rw [hsq] at hq_le hlhs_eq
            have hlt : 2 * e < (n - 1) * (n - 2) + (k + k) + 1 := by omega
            exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
          · refine ⟨by rw [hlhs_eq]; omega, fun _ ↦ ⟨rfl, ?_⟩⟩
            rw [hn_eq']; obtain ⟨k, rfl⟩ := ha_odd; exact ⟨2 * k ^ 2 + 4 * k + 1, by ring⟩

private lemma card_edgeFinset_le_of_not_hasFractionalABFactor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V) (hdeg : ∀ v : V, a ≤ G.degree v)
    (hno : ¬ G.HasFractionalABFactor a b) :
    2 * G.edgeFinset.card ≤ (Fintype.card V - 1) * (Fintype.card V - 2) + a + 1 ∧
      (2 * G.edgeFinset.card = (Fintype.card V - 1) * (Fintype.card V - 2) + a + 1 →
        a = b ∧ Odd (Fintype.card V * a)) := by
  classical
  rw [G.hasFractionalABFactor_iff_forall_disjoint_finset hab] at hno
  push Not at hno
  obtain ⟨S, T, hST, hviol⟩ := hno
  obtain ⟨hcard_n, hq_eq, heTR_le, he_parts⟩ := edge_partition_bounds G hST
  have heSR_le := two_mul_card_edgeFinset_within_le G (S ∪ (Finset.univ \ (S ∪ T)))
  have hSR_disj : Disjoint S (Finset.univ \ (S ∪ T)) := Finset.disjoint_right.mpr
    fun _ hvS hS ↦ (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ hS)
  rw [Finset.card_union_of_disjoint hSR_disj] at heSR_le
  have ht1 : 1 ≤ T.card := by
    by_contra ht0; rw [show T.card = 0 by omega, mul_zero] at hviol; omega
  have hs1 : 1 ≤ S.card := s_card_pos_of_viol G hdeg hviol
  have hdeg_T := sum_sdiff_ge_of_forall_le_degree G S T a hdeg
  exact lemma7_arith ha hab hn hcard_n hq_eq heTR_le (by omega) hs1 ht1 hdeg_T (by omega)

/-- **Fan–Liu–Ao (2023) edge-count criterion (literal form)**: if `1 ≤ a ≤ b`, `a + 1 ≤ |V|`,
every vertex of `G` has degree at least `a`, `|E(G)| ≥ (|V| - 1).choose 2 + (a + 1) / 2`, and
`|V| * a` is even when `a = b`, then `G` has a fractional `[a, b]`-factor. -/
theorem fractionalABFactor_of_card_edgeFinset_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (heven : a = b → Even (Fintype.card V * a))
    (hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 ≤
      (G.edgeFinset.card : ℝ)) :
    G.HasFractionalABFactor a b := by
  by_contra hno
  obtain ⟨hle, heq_imp⟩ := card_edgeFinset_le_of_not_hasFractionalABFactor ha hab hn hdeg hno
  have hedge_nat := two_mul_choose_two_add_le_of_real_le (k := 1) (by simpa using hedge)
  have heq : 2 * G.edgeFinset.card = (Fintype.card V - 1) * (Fintype.card V - 2) + a + 1 :=
    Nat.le_antisymm hle hedge_nat
  obtain ⟨hab_eq, hodd⟩ := heq_imp heq
  exact Nat.not_even_iff_odd.mpr hodd (heven hab_eq)

/-- **Fan–Liu–Ao (2023) edge-count criterion (strict, parity-free form)**: if `1 ≤ a ≤ b`,
`a + 1 ≤ |V|`, every vertex of `G` has degree at least `a`, and
`|E(G)| > (|V| - 1).choose 2 + (a + 1) / 2`, then `G` has a fractional `[a, b]`-factor without
requiring `|V| * a` to be even when `a = b`. -/
theorem fractionalABFactor_of_card_edgeFinset_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : a + 1 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a ≤ G.degree v)
    (hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 <
      (G.edgeFinset.card : ℝ)) :
    G.HasFractionalABFactor a b := by
  by_contra hno
  obtain ⟨hle, _⟩ := card_edgeFinset_le_of_not_hasFractionalABFactor ha hab hn hdeg hno
  have hedge_nat := two_mul_choose_two_add_lt_of_real_lt (k := 1) (by simpa using hedge)
  omega

end FractionalABFactor

section FractionalABDeleted

private lemma degree_le_degree_deleteEdge_add_one {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e₀ : Sym2 V) (hG' : G' = G.deleteEdges {e₀}) (v : V) :
    G.degree v ≤ G'.degree v + 1 := by
  classical
  induction e₀ using Sym2.ind with | _ u₀ w₀ =>
  rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
  have sub_end (a b : V) (hva : v = a) (hs : s(u₀, w₀) = s(a, b)) :
      G.neighborFinset v ⊆ insert b (G'.neighborFinset v) := fun x hx ↦ by
    rw [Finset.mem_insert, G'.mem_neighborFinset, hG', deleteEdges_adj, Set.mem_singleton_iff]
    by_cases heq : s(v, x) = s(u₀, w₀)
    · left; rw [hs] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hxa⟩
      · rfl
      · exfalso; exact ((G.mem_neighborFinset v x).mp hx).ne (hva.trans hxa.symm)
    · right; exact ⟨(G.mem_neighborFinset v x).mp hx, heq⟩
  by_cases hvu : v = u₀
  · exact (Finset.card_le_card (sub_end u₀ w₀ hvu rfl)).trans (Finset.card_insert_le _ _)
  · by_cases hvw : v = w₀
    · exact (Finset.card_le_card (sub_end w₀ u₀ hvw Sym2.eq_swap)).trans
        (Finset.card_insert_le _ _)
    · refine Nat.le_succ_of_le (Finset.card_le_card fun x hx ↦ ?_)
      rw [G'.mem_neighborFinset, hG', deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(G.mem_neighborFinset v x).mp hx, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction

private lemma sum_degree_le_sum_degree_deleteEdge_add_two {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e₀ : Sym2 V) (hG' : G' = G.deleteEdges {e₀}) (T : Finset V) :
    ∑ v ∈ T, G.degree v ≤ (∑ v ∈ T, G'.degree v) + 2 := by
  classical
  induction e₀ using Sym2.ind with | _ u₀ w₀ =>
  have hv_bound : ∀ v : V,
      G.degree v ≤ G'.degree v + if v = u₀ ∨ v = w₀ then 1 else 0 := fun v ↦ by
    by_cases hv : v = u₀ ∨ v = w₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
      exact degree_le_degree_deleteEdge_add_one G G' s(u₀, w₀) hG' v
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), add_zero]
      rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [G'.mem_neighborFinset, hG', deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(G.mem_neighborFinset v x).mp hx, fun heq ↦ hv ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsum := Finset.sum_le_sum (s := T) fun v _ ↦ hv_bound v
  rw [Finset.sum_add_distrib] at hsum
  have hind : ∑ v ∈ T, (if v = u₀ ∨ v = w₀ then 1 else 0) ≤ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : (T.filter fun v ↦ v = u₀ ∨ v = w₀) ⊆ {u₀, w₀} := fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      exact hv.2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private lemma card_edgeFinset_deleteEdge_add_one {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeSet) (hG' : G' = G.deleteEdges {e₀}) :
    G'.edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  have heq : G'.edgeFinset = G.edgeFinset.erase e₀ := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_erase, ne_eq]
    rw [hG', deleteEdges_adj, Set.mem_singleton_iff]; tauto
  rw [heq]
  exact Finset.card_erase_add_one (G.mem_edgeFinset.mpr he₀)

private lemma lemma8_arith {n a b s t r q eTR e' : ℕ}
    (ha : 1 ≤ a) (hb : max a 3 ≤ b) (hn_eq : s + t + r = n) (hn7 : 7 ≤ n)
    (heTR : eTR ≤ t * r) (hviol : b * s + q + 1 ≤ a * t) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hdeg_T : a * t ≤ q + s * t) (hdeg_T2 : t * (a + 1) ≤ q + s * t + 2)
    (he_le : 2 * e' ≤ (s + r) * (s + r - 1) + 2 * s * t + q + eTR)
    (hedge : (n - 1) * (n - 2) + a ≤ 2 * e') : False := by
  have hab : a ≤ b := le_trans (le_max_left _ _) hb
  have hb3 : 3 ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨hst_lt, ha_lt_t⟩ := st_bounds_of_viol hab hviol hdeg_T
  have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.le_trans (by decide : 1 ≤ 7) hn7)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
    rw [Nat.cast_sub (Nat.le_trans (by decide : 2 ≤ 7) hn7)]; norm_num
  have hcast_sr : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlhs_z : ((n : ℤ) - 1) * ((n : ℤ) - 2) + a ≤ 2 * e' := by
    rw [← hcast1, ← hcast2]; exact_mod_cast hedge
  have he_z : (2 * e' : ℤ) ≤ ((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR := by
    rw [← hcast_sr]; exact_mod_cast he_le
  have hn_z : (n : ℤ) = s + t + r := by exact_mod_cast hn_eq.symm
  have hrem_eTR : 0 ≤ (t : ℤ) * r - eTR := by
    linarith only [(by exact_mod_cast heTR : (eTR : ℤ) ≤ t * r)]
  have hrem_q : 0 ≤ (a : ℤ) * t - b * s - 1 - q := by
    linarith only [(by exact_mod_cast hviol : (b : ℤ) * s + q + 1 ≤ a * t)]
  have hid : ((n : ℤ) - 1) * ((n : ℤ) - 2) + a -
      (((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR) =
      (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - a) + (b - 2) * s + 1 +
        ((a : ℤ) * t - b * s - 1 - q) + ((t : ℤ) * r - eTR) := by rw [hn_z]; ring
  have hdiff_z : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - a) + (b - 2) * s + 1 +
      ((a : ℤ) * t - b * s - 1 - q) + ((t : ℤ) * r - eTR) ≤
      ((n : ℤ) - 1) * ((n : ℤ) - 2) + a - (2 * e' : ℤ) := by
    linarith only [hlhs_z, he_z, hid]
  by_cases ht_ge : a + 2 ≤ t
  · have ht2_z : (2 : ℤ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    have hta_z : (a : ℤ) + 2 ≤ t := by exact_mod_cast ht_ge
    have hb2_z : (2 : ℤ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    linarith only [hdiff_z, hlhs_z, hrem_q, hrem_eTR,
      mul_nonneg (Nat.cast_nonneg r) (by linarith only [ht2_z] : 0 ≤ (t : ℤ) - 2),
      mul_nonneg (by linarith only [ht2_z] : 0 ≤ (t : ℤ) - 1)
        (by linarith only [hta_z] : 0 ≤ (t : ℤ) - 2 - a),
      mul_nonneg (by linarith only [hb2_z] : 0 ≤ (b : ℤ) - 2) (Nat.cast_nonneg s)]
  · have ht_eq : t = a + 1 := by omega
    have h_as : a ≤ s := by
      rw [ht_eq] at hviol hdeg_T2
      have has_bs : a * s ≤ b * s := Nat.mul_le_mul_right s hab
      have hmul1 : (a + 1) * (a + 1) = a * (a + 1) + (a + 1) := by ring
      have hmul2 : s * (a + 1) = a * s + s := by ring
      omega
    have hsa : s = a := by omega
    have hba_lt : b * a + 1 ≤ a * (a + 1) := by rw [hsa, ht_eq] at hviol; omega
    have ha3 : 3 ≤ a := by
      by_contra ha_lt
      have h3a : 3 * a ≤ b * a := Nat.mul_le_mul_right a hb3
      rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl <;> omega
    have ha_z : (3 : ℤ) ≤ a := by exact_mod_cast ha3
    have hb3_z : (3 : ℤ) ≤ b := by exact_mod_cast hb3
    have hs_z : (s : ℤ) = a := by exact_mod_cast hsa
    have ht_z : (t : ℤ) = a + 1 := by exact_mod_cast ht_eq
    rw [hs_z, ht_z] at hdiff_z hrem_q; rw [ht_z] at hrem_eTR
    have hid2 : (r : ℤ) * ((a : ℤ) + 1 - 2) + ((a : ℤ) + 1 - 1) * ((a : ℤ) + 1 - 2 - a) +
        ((b : ℤ) - 2) * a + 1 = (r : ℤ) * (a - 1) + (b - 3) * a + 1 := by ring
    linarith only [hdiff_z, hlhs_z, hrem_q, hrem_eTR, hid2,
      mul_nonneg (Nat.cast_nonneg r) (by linarith only [ha_z] : 0 ≤ (a : ℤ) - 1),
      mul_nonneg (by linarith only [hb3_z] : 0 ≤ (b : ℤ) - 3)
        (by linarith only [ha_z] : (0 : ℤ) ≤ a)]

/-- **Zhou–Zhang (2023) edge-count criterion for fractional deleted graphs**: if `1 ≤ a`,
`max a 3 ≤ b`, `max (a + 2) 7 ≤ |V|`, every vertex of `G` has degree at least `a + 1`, and
`|E(G)| ≥ (|V| - 1).choose 2 + (a + 2) / 2`, then `G` is a fractional `[a, b]`-deleted graph. -/
theorem fractionalABDeleted_of_card_edgeFinset_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (ha : 1 ≤ a) (hb : max a 3 ≤ b) (hn : max (a + 2) 7 ≤ Fintype.card V)
    (hdeg : ∀ v : V, a + 1 ≤ G.degree v)
    (hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 2) / 2 ≤
      (G.edgeFinset.card : ℝ)) :
    G.IsFractionalABDeleted a b := by
  classical
  have hab : a ≤ b := le_trans (le_max_left a 3) hb
  have hedge_nat := two_mul_choose_two_add_le_of_real_le (k := 2) (by simpa using hedge)
  rw [isFractionalABDeleted_iff]
  intro e₀ he₀
  let G' := G.deleteEdges {e₀}
  have he'_card : G'.edgeFinset.card + 1 = G.edgeFinset.card :=
    card_edgeFinset_deleteEdge_add_one G G' he₀ rfl
  have hdeg' : ∀ v : V, a ≤ G'.degree v := fun v ↦ by
    have := degree_le_degree_deleteEdge_add_one G G' e₀ rfl v; have := hdeg v; omega
  by_contra hno
  rw [G'.hasFractionalABFactor_iff_forall_disjoint_finset hab] at hno
  push Not at hno
  obtain ⟨S, T, hST, hviol⟩ := hno
  obtain ⟨hcard_n, _, heTR_le, he_parts⟩ := edge_partition_bounds G' hST
  have heSR_le := two_mul_card_edgeFinset_within_le G' (S ∪ (Finset.univ \ (S ∪ T)))
  have hSR_disj : Disjoint S (Finset.univ \ (S ∪ T)) := Finset.disjoint_right.mpr
    fun _ hvS hS ↦ (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_left _ hS)
  rw [Finset.card_union_of_disjoint hSR_disj] at heSR_le
  have ht1 : 1 ≤ T.card := by
    by_contra ht0; rw [show T.card = 0 by omega, mul_zero] at hviol; omega
  have hs1 : 1 ≤ S.card := s_card_pos_of_viol G' hdeg' hviol
  have hdeg_T := sum_sdiff_ge_of_forall_le_degree G' S T a hdeg'
  have hdeg_T2 : T.card * (a + 1) ≤
      (∑ v ∈ T, (G'.neighborFinset v \ S).card) + S.card * T.card + 2 := by
    have h1 : T.card * (a + 1) ≤ ∑ v ∈ T, G.degree v := by
      calc T.card * (a + 1) = ∑ _v ∈ T, (a + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ T, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
    have h2 := sum_degree_le_sum_degree_deleteEdge_add_two G G' e₀ rfl T
    have h3 : ∑ v ∈ T, G'.degree v ≤
        (∑ v ∈ T, (G'.neighborFinset v \ S).card) + S.card * T.card := by
      calc ∑ v ∈ T, G'.degree v
          ≤ ∑ v ∈ T, ((G'.neighborFinset v \ S).card + S.card) := Finset.sum_le_sum fun v _ ↦ by
            rw [← G'.card_neighborFinset_eq_degree]
            refine (Finset.card_le_card fun w hw ↦ ?_).trans (Finset.card_union_le _ _)
            exact if hwS : w ∈ S then Finset.mem_union_right _ hwS
              else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwS⟩)
        _ = (∑ v ∈ T, (G'.neighborFinset v \ S).card) + S.card * T.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact lemma8_arith (e' := G'.edgeFinset.card) ha hb hcard_n
    (le_trans (le_max_right (a + 2) 7) hn) heTR_le (by omega) hs1 ht1
    hdeg_T hdeg_T2 (by omega) (by omega)

end FractionalABDeleted

section KFactor

private lemma card_edgeFinset_sdiff_oddComps_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hST : Disjoint S T)
    (k : ℕ) (hdeg : ∀ v : V, k ≤ G.degree v)
    (Cset : Finset ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent)
    (Cverts : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent → Finset V)
    (hCverts : ∀
      (C : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent) (v : V),
      v ∈ Cverts C ↔
      ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts,
        (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts) ∈ C.supp) :
    let R := Finset.univ \ (S ∪ T)
    let eSR := (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S ∪ R).card
    (∀ C ∈ Cset, 1 ≤ (Cverts C).card ∧ k + 1 ≤ S.card + T.card + (Cverts C).card) ∧
      Cset.card * max 1 (k + 1 - (S.card + T.card)) ≤ R.card ∧
      (∀ C ∈ Cset, Cverts C ⊆ R) ∧
      Set.PairwiseDisjoint
        (Cset : Set ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe.ConnectedComponent)
        Cverts ∧
      2 * eSR + ∑ C ∈ Cset, (Cverts C).card * (R.card - (Cverts C).card) ≤
        (S.card + R.card) * (S.card + R.card - 1) := by
  classical
  intro R eSR
  let H := ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe
  have hTR : Disjoint T R := Finset.disjoint_right.mpr fun _ hvR hvT ↦
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvT)
  have hSR : Disjoint S R := Finset.disjoint_right.mpr fun _ hvR hvS ↦
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ hvS)
  have hC_sub_R : ∀ C : H.ConnectedComponent, Cverts C ⊆ R := fun C v hv ↦ by
    obtain ⟨hvH, _⟩ := (hCverts C v).mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hvH.2 (by simpa using hmem)⟩
  have hC_disj : Set.PairwiseDisjoint (Cset : Set H.ConnectedComponent) Cverts :=
    fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      obtain ⟨_, hsupp1⟩ := (hCverts C₁ v).mp hv1
      obtain ⟨_, hsupp2⟩ := (hCverts C₂ v).mp hv2
      exact hne (((ConnectedComponent.mem_supp_iff _ _).mp hsupp1).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hsupp2))
  have hC_pos : ∀ C : H.ConnectedComponent, 1 ≤ (Cverts C).card := fun C ↦ by
    obtain ⟨⟨v, hvH⟩, hvC⟩ := C.nonempty_supp
    exact Finset.card_pos.mpr ⟨v, (hCverts C v).mpr ⟨hvH, hvC⟩⟩
  have hC_nbrs : ∀ (C : H.ConnectedComponent) (v : V), v ∈ Cverts C →
      G.neighborFinset v ⊆ S ∪ T ∪ (Cverts C).erase v := fun C v hv w hw ↦ by
    obtain ⟨hvH, hvC⟩ := (hCverts C v).mp hv
    by_cases hwST : w ∈ S ∪ T
    · exact Finset.mem_union_left _ hwST
    · have hwH : w ∈ ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts :=
        ⟨Set.mem_univ _, fun hmem ↦ hwST (by simpa using hmem)⟩
      have hadj : H.Adj ⟨v, hvH⟩ ⟨w, hwH⟩ := Subgraph.deleteVerts_adj.mpr
        ⟨Set.mem_univ _, hvH.2, Set.mem_univ _, hwH.2, (G.mem_neighborFinset v w).mp hw⟩
      have hwC : (⟨w, hwH⟩ : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts) ∈ C.supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr <|
          (ConnectedComponent.sound hadj.reachable.symm).trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hvC)
      exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm,
          (hCverts C w).mpr ⟨hwH, hwC⟩⟩)
  have hC_bounds : ∀ C ∈ Cset,
      1 ≤ (Cverts C).card ∧ k + 1 ≤ S.card + T.card + (Cverts C).card := fun C _ ↦ by
    refine ⟨hC_pos C, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hC_pos C)
    have hdeg_le : G.degree v ≤ (S ∪ T).card + ((Cverts C).erase v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card (hC_nbrs C v hv)).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hST, Finset.card_erase_of_mem hv] at hdeg_le
    have := hdeg v; have := hC_pos C; omega
  let U : Finset V := Cset.biUnion Cverts
  have hU_sub_R : U ⊆ R := Finset.biUnion_subset.mpr fun C _ ↦ hC_sub_R C
  have hU_card : U.card = ∑ C ∈ Cset, (Cverts C).card := Finset.card_biUnion hC_disj
  have hCR_le : Cset.card * max 1 (k + 1 - (S.card + T.card)) ≤ R.card := by
    calc Cset.card * max 1 (k + 1 - (S.card + T.card))
        = ∑ _C ∈ Cset, max 1 (k + 1 - (S.card + T.card)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ Cset, (Cverts C).card := Finset.sum_le_sum fun C hC ↦ by
          obtain ⟨_, h2⟩ := hC_bounds C hC; omega
      _ ≤ R.card := hU_card ▸ Finset.card_le_card hU_sub_R
  have heSR_bound :
      2 * eSR + ∑ C ∈ Cset, (Cverts C).card * (R.card - (Cverts C).card) ≤
        (S.card + R.card) * (S.card + R.card - 1) := by
    rw [two_mul_card_edgeFinset_within G (S ∪ R)]
    have hU_sub_SR : U ⊆ S ∪ R := hU_sub_R.trans Finset.subset_union_right
    let R₀ := (S ∪ R) \ U
    have hsplit : ∑ v ∈ S ∪ R, (G.neighborFinset v ∩ (S ∪ R)).card =
        ∑ v ∈ R₀, (G.neighborFinset v ∩ (S ∪ R)).card +
          ∑ v ∈ U, (G.neighborFinset v ∩ (S ∪ R)).card := by
      rw [← Finset.sum_sdiff hU_sub_SR, add_comm]
    have hR₀_le : ∑ v ∈ R₀, (G.neighborFinset v ∩ (S ∪ R)).card ≤
        R₀.card * (S.card + R.card - 1) := by
      calc ∑ v ∈ R₀, (G.neighborFinset v ∩ (S ∪ R)).card
          ≤ ∑ v ∈ R₀, ((S ∪ R).erase v).card := Finset.sum_le_sum fun v _ ↦
              Finset.card_le_card fun w hw ↦ by
                obtain ⟨hwN, hwSR⟩ := Finset.mem_inter.mp hw
                exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hwN).ne.symm, hwSR⟩
        _ = ∑ _v ∈ R₀, ((S ∪ R).card - 1) :=
            Finset.sum_congr rfl fun v hv ↦ Finset.card_erase_of_mem (Finset.mem_sdiff.mp hv).1
        _ = R₀.card * (S.card + R.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_union_of_disjoint hSR]
    have hU_le : ∑ v ∈ U, (G.neighborFinset v ∩ (S ∪ R)).card ≤
        ∑ C ∈ Cset, (Cverts C).card * (S.card + (Cverts C).card - 1) := by
      rw [Finset.sum_biUnion hC_disj]
      refine Finset.sum_le_sum fun C _ ↦ ?_
      calc ∑ v ∈ Cverts C, (G.neighborFinset v ∩ (S ∪ R)).card
          ≤ ∑ v ∈ Cverts C, (S ∪ (Cverts C).erase v).card := Finset.sum_le_sum fun v hv ↦
              Finset.card_le_card fun w hw ↦ by
                obtain ⟨hwN, hwSR⟩ := Finset.mem_inter.mp hw
                rcases Finset.mem_union.mp (hC_nbrs C v hv hwN) with hwST | hwC
                · exact Finset.mem_union_left _ <| (Finset.mem_union.mp hwST).elim id fun hwT ↦
                    absurd hwSR (Finset.disjoint_left.mp
                      (Finset.disjoint_union_right.mpr ⟨hST.symm, hTR⟩) hwT)
                · exact Finset.mem_union_right _ hwC
        _ ≤ ∑ _v ∈ Cverts C, (S.card + ((Cverts C).card - 1)) :=
            Finset.sum_le_sum fun v hv ↦
              (Finset.card_union_le _ _).trans_eq (by rw [Finset.card_erase_of_mem hv])
        _ = (Cverts C).card * (S.card + (Cverts C).card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]; have := hC_pos C; congr 1; omega
    have hR_sum_card : R₀.card + ∑ C ∈ Cset, (Cverts C).card = S.card + R.card := by
      rw [← hU_card, Finset.card_sdiff_add_card_eq_card hU_sub_SR,
        Finset.card_union_of_disjoint hSR]
    have hterm_eq : ∀ C ∈ Cset,
        (Cverts C).card * (S.card + (Cverts C).card - 1) +
          (Cverts C).card * (R.card - (Cverts C).card) =
        (Cverts C).card * (S.card + R.card - 1) := fun C _ ↦ by
      have hpos := hC_pos C; have hle := Finset.card_le_card (hC_sub_R C)
      rw [← mul_add]; congr 1; omega
    calc ∑ v ∈ S ∪ R, (G.neighborFinset v ∩ (S ∪ R)).card +
          ∑ C ∈ Cset, (Cverts C).card * (R.card - (Cverts C).card)
        ≤ R₀.card * (S.card + R.card - 1) +
            ∑ C ∈ Cset, ((Cverts C).card * (S.card + (Cverts C).card - 1) +
              (Cverts C).card * (R.card - (Cverts C).card)) := by
            rw [Finset.sum_add_distrib]; omega
      _ = (S.card + R.card) * (S.card + R.card - 1) := by
            rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← add_mul, hR_sum_card]
  exact ⟨hC_bounds, hCR_le, fun C _ ↦ hC_sub_R C, hC_disj, heSR_bound⟩

private lemma sum_mul_compl_ge_of_card_ge_two {ι : Type*} (Cset : Finset ι) (f : ι → ℕ)
    {m₀ r : ℕ} (hc : 2 ≤ Cset.card) (hf_ge : ∀ x ∈ Cset, m₀ ≤ f x)
    (hf_sum : ∑ x ∈ Cset, f x ≤ r) :
    Cset.card * (m₀ * (r - m₀)) ≤ ∑ x ∈ Cset, f x * (r - f x) := by
  classical
  calc Cset.card * (m₀ * (r - m₀))
      = ∑ _x ∈ Cset, m₀ * (r - m₀) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ Cset, f x * (r - f x) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hpos_erase : 0 < (Cset.erase x).card := by
          rw [Finset.card_erase_of_mem hx]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos_erase
        obtain ⟨hyx, hy_mem⟩ := Finset.mem_erase.mp hy
        have hxy_sum : f x + f y ≤ ∑ z ∈ Cset, f z := by
          rw [← Finset.add_sum_erase Cset f hx,
            ← Finset.add_sum_erase (Cset.erase x) f (Finset.mem_erase.mpr ⟨hyx, hy_mem⟩)]
          omega
        have hfx_le : f x + m₀ ≤ r := by have := hf_ge y hy_mem; omega
        have hfx_ge : m₀ ≤ f x := hf_ge x hx
        have hr_ge : m₀ ≤ r := by omega
        have hz : ((m₀ * (r - m₀) : ℕ) : ℤ) ≤ ((f x * (r - f x) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr_ge, Nat.cast_sub (by omega : f x ≤ r)]
          have h1 : (m₀ : ℤ) ≤ f x := by exact_mod_cast hfx_ge
          have h2 : (f x : ℤ) + m₀ ≤ r := by exact_mod_cast hfx_le
          have hid : (f x : ℤ) * ((r : ℤ) - f x) - (m₀ : ℤ) * ((r : ℤ) - m₀) =
              ((f x : ℤ) - m₀) * ((r : ℤ) - f x - m₀) := by ring
          linarith [hid, mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ (r : ℤ) - f x - m₀)]
        exact_mod_cast hz

private lemma lemma9_poly_t_eq_one {c r m₀ : ℤ} (hc : 2 ≤ c) (hm : 1 ≤ m₀) (hcr : c * m₀ ≤ r) :
    2 ≤ c * m₀ * (r - m₀) - r - c + 4 := by
  have hid : c * m₀ * (r - m₀) - r - c + 4 =
      (c * m₀ - 1) * (r - c * m₀) + (c - 2) * (c - 2) * m₀ * m₀ +
        (c - 2) * (3 * (m₀ - 1) * (m₀ - 1) + 5 * (m₀ - 1) + 1) +
        2 * (m₀ - 1) * (m₀ - 1) + 2 * (m₀ - 1) + 2 := by ring
  have hc2 : 0 ≤ c - 2 := sub_nonneg.mpr hc
  have hm1 : 0 ≤ m₀ - 1 := sub_nonneg.mpr hm
  have hmsq := mul_nonneg hm1 hm1
  have hm0 : 0 ≤ m₀ := by linarith only [hm]
  have hcm1 : 0 ≤ c * m₀ - 1 := by
    have := mul_le_mul hc hm zero_le_one (by linarith only [hc]); linarith only [this]
  linarith only [hid, hm1, hmsq, mul_nonneg hcm1 (sub_nonneg.mpr hcr),
    mul_nonneg (mul_nonneg (mul_nonneg hc2 hc2) hm0) hm0,
    mul_nonneg hc2 (by linarith only [hm1, hmsq] :
      0 ≤ 3 * (m₀ - 1) * (m₀ - 1) + 5 * (m₀ - 1) + 1)]

private lemma lemma9_poly_t_ge_two {c r m₀ t : ℤ}
    (hc : 2 ≤ c) (ht : 2 ≤ t) (hm : 1 ≤ m₀) (hcr : c * m₀ ≤ r) :
    2 ≤ r * (t - 2) + c * m₀ * (r - m₀) - (t - 1) * (m₀ + 1) - c + 4 := by
  have hid : r * (t - 2) + c * m₀ * (r - m₀) - (t - 1) * (m₀ + 1) - c + 4 =
      ((t - 2) + c * m₀) * (r - c * m₀) + (c - 2) * m₀ * (t - 2) + (m₀ - 1) * (t - 2) +
        (c - 2) * (c - 2) * m₀ * m₀ +
        (c - 2) * (3 * (m₀ - 1) * (m₀ - 1) + 6 * (m₀ - 1) + 2) +
        2 * (m₀ - 1) * (m₀ - 1) + 3 * (m₀ - 1) + 2 := by ring
  have hc2 : 0 ≤ c - 2 := sub_nonneg.mpr hc
  have ht2 : 0 ≤ t - 2 := sub_nonneg.mpr ht
  have hm1 : 0 ≤ m₀ - 1 := sub_nonneg.mpr hm
  have hm1_sq := mul_nonneg hm1 hm1
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hm0 : 0 ≤ m₀ := by linarith only [hm]
  linarith only [hid, hm1, hm1_sq,
    mul_nonneg (by linarith only [ht2, mul_nonneg hc0 hm0] : 0 ≤ (t - 2) + c * m₀)
      (sub_nonneg.mpr hcr),
    mul_nonneg (mul_nonneg hc2 hm0) ht2, mul_nonneg hm1 ht2,
    mul_nonneg (mul_nonneg (mul_nonneg hc2 hc2) hm0) hm0,
    mul_nonneg hc2 (by linarith only [hm1, hm1_sq] :
      0 ≤ 3 * (m₀ - 1) * (m₀ - 1) + 6 * (m₀ - 1) + 2)]

private lemma lemma9_poly_t_eq_k_add_one {c r k : ℤ}
    (hc : 2 ≤ c) (hk : 1 ≤ k) (hcr : c ≤ r) :
    3 ≤ r * (k - 1) - k - c + 4 + c * (r - 1) := by
  have hid : r * (k - 1) - k - c + 4 + c * (r - 1) =
      (k - 1 + c) * (r - c) + (c - 2) * (k - 1) + (k - 1) +
        (c - 2) * (c - 2) + 2 * (c - 2) + 3 := by ring
  have hc2 : 0 ≤ c - 2 := sub_nonneg.mpr hc
  have hk1 : 0 ≤ k - 1 := sub_nonneg.mpr hk
  linarith only [hid, hc2, hk1,
    mul_nonneg (by linarith only [hk1, hc] : 0 ≤ k - 1 + c) (sub_nonneg.mpr hcr),
    mul_nonneg hc2 hk1, mul_nonneg hc2 hc2]

private lemma lemma9_arith {n k s t r q eTR c m₀ sig e : ℕ}
    (hk : 1 ≤ k) (hn_eq : s + t + r = n) (hn_k : k + 1 ≤ n)
    (heTR : eTR ≤ t * r) (hviol : k * s + q + 2 ≤ c + k * t)
    (ht0_q : t = 0 → q = 0) (hdeg_T : k * t ≤ q + s * t)
    (hm₀_def : m₀ = max 1 (k + 1 - (s + t))) (hcr : c * m₀ ≤ r)
    (hsig0 : c = 0 → sig = 0) (hsig2 : 2 ≤ c → c * (m₀ * (r - m₀)) ≤ sig)
    (he_le : 2 * e + sig ≤ (s + r) * (s + r - 1) + 2 * s * t + q + eTR)
    (hedge : (n - 1) * (n - 2) + k + 2 ≤ 2 * e) : False := by
  have hm₀_pos : 1 ≤ m₀ := by rw [hm₀_def]; exact le_max_left _ _
  have hm₀_sum : k + 1 ≤ m₀ + s + t := by omega
  have hcr_simple : c ≤ r := (Nat.le_mul_of_pos_right c hm₀_pos).trans hcr
  have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hlhs_z : ((n : ℤ) - 1) * ((n : ℤ) - 2) + k + 2 ≤ 2 * e := by
    rw [← hcast1, ← hcast2]; exact_mod_cast hedge
  have hn_z : (n : ℤ) = s + t + r := by exact_mod_cast hn_eq.symm
  have hrem_q : 0 ≤ (c : ℤ) + k * t - k * s - 2 - q := by
    have hviol_z : (k : ℤ) * s + q + 2 ≤ (c : ℤ) + k * t := by exact_mod_cast hviol
    linarith only [hviol_z]
  have hrem_eTR : 0 ≤ (t : ℤ) * r - eTR := by
    linarith only [(by exact_mod_cast heTR : (eTR : ℤ) ≤ t * r)]
  have hdiff_z : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - k) + (k - 2) * s - c + 4 + sig ≤ 0 := by
    by_cases hsr0 : s + r = 0
    · have hs0 : s = 0 := by omega
      have hr0 : r = 0 := by omega
      have hc0 : c = 0 := by omega
      have hsig0' := hsig0 hc0
      have heTR0 : eTR = 0 := by rw [hr0, mul_zero] at heTR; omega
      have he_z : (2 * e : ℤ) ≤ q := by
        exact_mod_cast (by rw [hs0, hr0, hsig0', heTR0] at he_le; simpa using he_le : 2 * e ≤ q)
      have hq_z : (q : ℤ) + 2 ≤ k * t := by
        exact_mod_cast (by rw [hs0, hc0, mul_zero, zero_add] at hviol; simpa using hviol :
          q + 2 ≤ k * t)
      have hs_z : (s : ℤ) = 0 := by exact_mod_cast hs0
      have hr_z : (r : ℤ) = 0 := by exact_mod_cast hr0
      have h1 : (n : ℤ) = t := by rw [hn_z, hs_z, hr_z]; ring
      have hid0 : (0 : ℤ) * (t - 2) + (t - 1) * (t - 2 - k) + (k - 2) * 0 - 0 + 4 + 0 =
          ((t : ℤ) - 1) * (t - 2) + k + 2 - (k * t - 2) := by ring
      rw [hs_z, hr_z, (by exact_mod_cast hc0 : (c : ℤ) = 0),
        (by exact_mod_cast hsig0' : (sig : ℤ) = 0)]
      rw [h1] at hlhs_z; linarith only [hlhs_z, he_z, hq_z, hid0]
    · have hsrl : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have he_z : (2 * e : ℤ) + sig ≤
          ((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR := by
        rw [← hsrl]; exact_mod_cast he_le
      have hid : ((n : ℤ) - 1) * ((n : ℤ) - 2) + k + 2 -
          (((s : ℤ) + r) * ((s : ℤ) + r - 1) + 2 * s * t + q + eTR) + sig =
          (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - k) + (k - 2) * s - c + 4 + sig +
            ((c : ℤ) + k * t - k * s - 2 - q) + ((t : ℤ) * r - eTR) := by rw [hn_z]; ring
      linarith only [hlhs_z, he_z, hrem_q, hrem_eTR, hid]
  have hk_z : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hm₀_z : (1 : ℤ) ≤ m₀ := by exact_mod_cast hm₀_pos
  have hr_ge_cm : (c : ℤ) * m₀ ≤ r := by exact_mod_cast hcr
  have hr_ge_c : (c : ℤ) ≤ r := by exact_mod_cast hcr_simple
  have hs0_nn : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hr0_nn : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hc0_nn : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hsig_nn : (0 : ℤ) ≤ sig := Nat.cast_nonneg sig
  have hsig_two_z : 2 ≤ c → (c : ℤ) * m₀ * (r - m₀) ≤ sig := fun hc2 ↦ by
    have hm_le_r : m₀ ≤ r := (Nat.le_mul_of_pos_left m₀ (by omega : 0 < c)).trans hcr
    have h1z : ((c * (m₀ * (r - m₀)) : ℕ) : ℤ) ≤ (sig : ℤ) := by exact_mod_cast hsig2 hc2
    push_cast at h1z; rw [Nat.cast_sub hm_le_r] at h1z; linarith only [h1z]
  by_cases hs0 : s = 0
  · have hs_z : (s : ℤ) = 0 := by exact_mod_cast hs0
    by_cases ht0 : t = 0
    · have hq0 := ht0_q ht0
      have hc2 : 2 ≤ c := by rw [hs0, ht0, hq0] at hviol; omega
      have hsig' := hsig_two_z hc2
      have hc2_z : (2 : ℤ) ≤ c := by exact_mod_cast hc2
      have hm_z : (m₀ : ℤ) = k + 1 := by
        exact_mod_cast (by rw [hm₀_def, hs0, ht0]; omega : m₀ = k + 1)
      rw [hs_z, (by exact_mod_cast ht0 : (t : ℤ) = 0)] at hdiff_z
      rw [hm_z] at hsig' hr_ge_cm
      have hid : (r : ℤ) * (0 - 2) + (0 - 1) * (0 - 2 - k) + (k - 2) * 0 - c + 4 +
          c * (k + 1) * (r - (k + 1)) =
          ((c - 2) * (k - 1) + 2 * (c - 2) + 2 * (k - 1) + 2) * (r - c * (k + 1)) +
            (c - 2) * (c - 2) * (k + 1) * (k + 1) + (c - 2) * (3 * (k - 1) + 7) * k +
            2 * (k - 1) * (k - 1) + 5 * (k - 1) + 5 := by ring
      have hc2' : 0 ≤ (c : ℤ) - 2 := sub_nonneg.mpr hc2_z
      have hk1' : 0 ≤ (k : ℤ) - 1 := sub_nonneg.mpr hk_z
      have h1 := mul_nonneg (by linarith only [mul_nonneg hc2' hk1', hc2', hk1'] :
          0 ≤ ((c : ℤ) - 2) * (k - 1) + 2 * (c - 2) + 2 * (k - 1) + 2)
        (sub_nonneg.mpr hr_ge_cm)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hc2' hc2')
        (by linarith only [hk_z] : 0 ≤ (k : ℤ) + 1)) (by linarith only [hk_z] : 0 ≤ (k : ℤ) + 1)
      have h3 := mul_nonneg
        (mul_nonneg hc2' (by linarith only [hk1'] : 0 ≤ 3 * ((k : ℤ) - 1) + 7))
        (by linarith only [hk_z] : (0 : ℤ) ≤ k)
      linarith only [hdiff_z, hsig', hid, hk1', h1, h2, h3, mul_nonneg hk1' hk1']
    · have hc2 : 2 ≤ c := by
        have : k * t ≤ q := by rw [hs0, zero_mul, add_zero] at hdeg_T; exact hdeg_T
        omega
      have hsig' := hsig_two_z hc2
      have hc2_z : (2 : ℤ) ≤ c := by exact_mod_cast hc2
      rcases Nat.lt_trichotomy t (k + 1) with ht_lt | ht_eq | ht_gt
      · by_cases ht1 : t = 1
        · have hm_z : (m₀ : ℤ) = k := by
            exact_mod_cast (by rw [hm₀_def, hs0, ht1]; omega : m₀ = k)
          rw [hs_z, (by exact_mod_cast ht1 : (t : ℤ) = 1)] at hdiff_z
          rw [hm_z] at hsig' hr_ge_cm
          have hpoly := lemma9_poly_t_eq_one hc2_z hk_z hr_ge_cm
          have heq : (r : ℤ) * (1 - 2) + (1 - 1) * (1 - 2 - k) + (k - 2) * 0 - c + 4 +
              c * k * (r - k) = c * k * (r - k) - r - c + 4 := by ring
          linarith only [hdiff_z, hsig', hpoly, heq]
        · have ht2_z : (2 : ℤ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
          have hm_z : (m₀ : ℤ) + t = k + 1 := by
            exact_mod_cast (by rw [hm₀_def, hs0]; omega : m₀ + t = k + 1)
          rw [hs_z] at hdiff_z
          have hpoly := lemma9_poly_t_ge_two hc2_z ht2_z hm₀_z hr_ge_cm
          rw [(by linarith only [hm_z] : (k : ℤ) = m₀ + t - 1)] at hdiff_z
          have heq : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - (m₀ + t - 1)) +
              (k - 2) * 0 - c + 4 = r * (t - 2) - (t - 1) * (m₀ + 1) - c + 4 := by ring
          linarith only [hdiff_z, hsig', hpoly, heq]
      · rw [hs_z, (by exact_mod_cast ht_eq : (t : ℤ) = k + 1)] at hdiff_z
        rw [(by exact_mod_cast (by rw [hm₀_def, hs0, ht_eq]; omega : m₀ = 1) : (m₀ : ℤ) = 1),
          mul_one] at hsig'
        linarith only [hdiff_z, hsig', lemma9_poly_t_eq_k_add_one hc2_z hk_z hr_ge_c]
      · have ht_ge2 : (k : ℤ) + 2 ≤ t := by exact_mod_cast ht_gt
        rw [hs_z] at hdiff_z
        have hid : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - k) + (k - 2) * 0 - c + 4 + sig =
            (r - c) * (t - 2) + c * (t - 3) + (t - 1) * (t - 2 - k) + 4 + sig := by ring
        have ht3 : 0 ≤ (t : ℤ) - 3 := by linarith only [ht_ge2, hk_z]
        linarith only [hdiff_z, hid, hsig_nn,
          mul_nonneg (sub_nonneg.mpr hr_ge_c) (by linarith only [ht3] : 0 ≤ (t : ℤ) - 2),
          mul_nonneg hc0_nn ht3,
          mul_nonneg (by linarith only [ht3] : 0 ≤ (t : ℤ) - 1)
            (by linarith only [ht_ge2] : 0 ≤ (t : ℤ) - 2 - k)]
  · have hs1_z : (1 : ℤ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    by_cases ht0 : t = 0
    · have hq0 := ht0_q ht0
      have hc_ge : k * s + 2 ≤ c := by rw [ht0, hq0] at hviol; omega
      have hks1_n : 1 ≤ k * s := Nat.mul_pos hk (by omega)
      have hc2 : 2 ≤ c := by omega
      have hsig' := hsig_two_z hc2
      have hc3_z : (3 : ℤ) ≤ c := by exact_mod_cast (by omega : 3 ≤ c)
      rw [(by exact_mod_cast ht0 : (t : ℤ) = 0)] at hdiff_z
      by_cases hm1 : m₀ = 1
      · have hsc_z : (s : ℤ) + 2 ≤ c := by
          have := Nat.le_mul_of_pos_left s hk; exact_mod_cast (by omega : s + 2 ≤ c)
        rw [(by exact_mod_cast hm1 : (m₀ : ℤ) = 1), mul_one] at hsig' hr_ge_cm
        have hks1 : (1 : ℤ) ≤ k * s := mul_le_mul hk_z hs1_z zero_le_one (by linarith only [hk_z])
        have hid : (c : ℤ) * (r - 1) - 2 * r + (k + 2) + (k - 2) * s - c + 4 =
            (c - 2) * (r - c) + (c - 3) * (c - 3) + 2 * (c - 2 - s) + k * s + k + 1 := by ring
        linarith only [hdiff_z, hsig', hid, hsc_z, hks1, hk_z,
          mul_nonneg (by linarith only [hc3_z] : 0 ≤ (c : ℤ) - 2) (sub_nonneg.mpr hr_ge_cm),
          mul_nonneg (sub_nonneg.mpr hc3_z) (sub_nonneg.mpr hc3_z)]
      · have hm2_z : (2 : ℤ) ≤ m₀ := by exact_mod_cast (by omega : 2 ≤ m₀)
        have hk2_z : (2 : ℤ) ≤ k := by exact_mod_cast (by rw [hm₀_def, ht0] at hm1; omega : 2 ≤ k)
        have hcm_2 : 0 ≤ (c : ℤ) * m₀ - 2 := by
          have := mul_le_mul hc3_z hm2_z (by norm_num) (by linarith only [hc3_z])
          linarith only [this]
        have hid : (c : ℤ) * m₀ * (r - m₀) - 2 * r - c + (k + 2) + (k - 2) * s + 4 =
            (c * m₀ - 2) * (r - c * m₀) +
              c * ((c - 3) * m₀ * m₀ + 2 * (m₀ - 2) * (m₀ - 2) + 6 * (m₀ - 2) + 3) +
              (k - 2) * s + k + 6 := by ring
        have hm2' : 0 ≤ (m₀ : ℤ) - 2 := sub_nonneg.mpr hm2_z
        have hm2_sq := mul_nonneg hm2' hm2'
        have hm0' : (0 : ℤ) ≤ m₀ := by linarith only [hm2_z]
        have hcm_sq := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc3_z) hm0') hm0'
        linarith only [hdiff_z, hsig', hid, hk_z, mul_nonneg hcm_2 (sub_nonneg.mpr hr_ge_cm),
          mul_nonneg hc0_nn (by linarith only [hcm_sq, hm2_sq, hm2'] :
            0 ≤ ((c : ℤ) - 3) * m₀ * m₀ + 2 * (m₀ - 2) * (m₀ - 2) + 6 * (m₀ - 2) + 3),
          mul_nonneg (sub_nonneg.mpr hk2_z) hs0_nn]
    · by_cases ht1 : t = 1
      · have hc2 : 2 ≤ c := by
          have := Nat.le_mul_of_pos_right k (by omega : 0 < s); rw [ht1, mul_one] at hviol; omega
        have hsig' := hsig_two_z hc2
        have hc2_z : (2 : ℤ) ≤ c := by exact_mod_cast hc2
        rw [(by exact_mod_cast ht1 : (t : ℤ) = 1)] at hdiff_z
        by_cases hk1 : k = 1
        · have hsc : (s : ℤ) + 1 ≤ c := by
            exact_mod_cast (by rw [hk1, ht1, one_mul, mul_one] at hviol; omega : s + 1 ≤ c)
          rw [(by exact_mod_cast (by rw [hm₀_def, hk1, ht1]; omega : m₀ = 1) : (m₀ : ℤ) = 1),
            mul_one] at hsig' hr_ge_cm
          rw [(by exact_mod_cast hk1 : (k : ℤ) = 1)] at hdiff_z
          have hid : (c : ℤ) * (r - 1) - r + (1 - 2) * s - c + 4 =
              (c - 1) * (r - c) + (c - 2) * (c - 2) + (c - 1 - s) + 1 := by ring
          have hc2' : 0 ≤ (c : ℤ) - 2 := sub_nonneg.mpr hc2_z
          linarith only [hdiff_z, hsig', hid, hsc,
            mul_nonneg (by linarith only [hc2_z] : 0 ≤ (c : ℤ) - 1) (sub_nonneg.mpr hr_ge_cm),
            mul_nonneg hc2' hc2']
        · have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          have hpoly := lemma9_poly_t_eq_one hc2_z hm₀_z hr_ge_cm
          have heq : (r : ℤ) * (1 - 2) + (1 - 1) * (1 - 2 - k) + (k - 2) * s - c + 4 +
              c * m₀ * (r - m₀) = (k - 2) * s + (c * m₀ * (r - m₀) - r - c + 4) := by ring
          linarith only [hdiff_z, hsig', hpoly, heq, mul_nonneg (sub_nonneg.mpr hk2) hs0_nn]
      · have ht2_z : (2 : ℤ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
        by_cases htk2 : k + 2 ≤ t
        · have htk2_z : (k : ℤ) + 2 ≤ t := by exact_mod_cast htk2
          by_cases hk1 : k = 1
          · rw [(by exact_mod_cast hk1 : (k : ℤ) = 1)] at hdiff_z htk2_z
            by_cases hc1 : c ≤ 1
            · have hc1_z : (c : ℤ) ≤ 1 := by exact_mod_cast hc1
              have hst_z : (s : ℤ) + 1 ≤ t := by
                exact_mod_cast (by rw [hk1, one_mul, one_mul] at hviol; omega : s + 1 ≤ t)
              by_cases ht4 : 4 ≤ t
              · have ht4_z : (4 : ℤ) ≤ t := by exact_mod_cast ht4
                have hpoly : ((t : ℤ) - 1) * (t - 2 - 1) - s - c + 4 =
                    (t - 1) * (t - 4) + (t - 1 - s) + (1 - c) + 3 := by ring
                linarith only [hdiff_z, hpoly, hst_z, hc1_z, hsig_nn,
                  mul_nonneg hr0_nn (sub_nonneg.mpr ht2_z),
                  mul_nonneg (by linarith only [ht4_z] : 0 ≤ (t : ℤ) - 1) (sub_nonneg.mpr ht4_z)]
              · have ht3 : t = 3 := by omega
                have hsc : (s : ℤ) ≤ c + 1 := by
                  exact_mod_cast (by rw [hk1, ht3] at hviol; omega : s ≤ c + 1)
                rw [(by exact_mod_cast ht3 : (t : ℤ) = 3)] at hdiff_z
                linarith only [hdiff_z, hr_ge_c, hsc, hc1_z, hsig_nn]
            · have hc2 : 2 ≤ c := by omega
              have hsig' := hsig_two_z hc2
              have hc2_z : (2 : ℤ) ≤ c := by exact_mod_cast hc2
              have hsc : (s : ℤ) + 2 ≤ c + t := by
                exact_mod_cast (by rw [hk1, one_mul, one_mul] at hviol; omega : s + 2 ≤ c + t)
              have hid : (r : ℤ) * (t - 2) + c * m₀ * (r - m₀) + (t - 1) * (t - 2 - 1) -
                  s - c + 4 =
                  r * (t - 3) + ((t - 3) * (t - 3) + (t - 3) + 3) + (c + t - 2 - s) +
                    (c * m₀ + 1) * (r - c * m₀) +
                    c * ((c - 2) * m₀ * m₀ + (m₀ - 1) * (m₀ + 2)) := by ring
              have ht3 : 0 ≤ (t : ℤ) - 3 := by linarith only [htk2_z]
              have hm₀0 : (0 : ℤ) ≤ m₀ := by linarith only [hm₀_z]
              have hcm1 : 0 ≤ (c : ℤ) * m₀ + 1 := by linarith only [mul_nonneg hc0_nn hm₀0]
              have h4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc2_z) hm₀0) hm₀0
              have h5 := mul_nonneg (sub_nonneg.mpr hm₀_z)
                (by linarith only [hm₀_z] : 0 ≤ (m₀ : ℤ) + 2)
              linarith only [hdiff_z, hsig', hid, hsc, ht3, mul_nonneg hr0_nn ht3,
                mul_nonneg ht3 ht3, mul_nonneg hcm1 (sub_nonneg.mpr hr_ge_cm),
                mul_nonneg hc0_nn (by linarith only [h4, h5] :
                  0 ≤ ((c : ℤ) - 2) * m₀ * m₀ + (m₀ - 1) * (m₀ + 2))]
          · have hk2_z : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
            have hid : (r : ℤ) * (t - 2) - c = (r - c) * (t - 2) + c * (t - 3) := by ring
            have ht3 : 0 ≤ (t : ℤ) - 3 := by linarith only [htk2_z, hk2_z]
            linarith only [hdiff_z, hid, hsig_nn,
              mul_nonneg (sub_nonneg.mpr hr_ge_c) (sub_nonneg.mpr ht2_z),
              mul_nonneg hc0_nn ht3,
              mul_nonneg (by linarith only [ht2_z] : 0 ≤ (t : ℤ) - 1) (sub_nonneg.mpr htk2_z),
              mul_nonneg (sub_nonneg.mpr hk2_z) hs0_nn]
        · have htk_le : t ≤ k + 1 := by omega
          by_cases hc1 : c ≤ 1
          · have hc1_z : (c : ℤ) ≤ 1 := by exact_mod_cast hc1
            have hst1 : s + 1 ≤ t := by
              have : k * s + 1 ≤ k * t := by omega
              by_contra hlt; have := Nat.mul_le_mul_left k (by omega : t ≤ s); omega
            by_cases hsk : s < k
            · have htk1 : t = k + 1 := by
                have hmul : (k - s) * t + s * t = k * t := by zify [hsk.le]; ring
                have hlt : s * k < s * t := by rw [mul_comm s k]; omega
                have hkt : k < t := Nat.lt_of_mul_lt_mul_left hlt; omega
              have hk2_z : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
              have h1 := mul_nonneg hr0_nn (by linarith only [hk2_z] : 0 ≤ (k : ℤ) - 1)
              have h2 := mul_nonneg (sub_nonneg.mpr hk2_z) (sub_nonneg.mpr hs1_z)
              rw [(by exact_mod_cast htk1 : (t : ℤ) = k + 1)] at hdiff_z
              by_cases hc0 : c = 0
              · rw [(by exact_mod_cast hc0 : (c : ℤ) = 0)] at hdiff_z
                have hid : (r : ℤ) * (k + 1 - 2) + (k + 1 - 1) * (k + 1 - 2 - k) +
                    (k - 2) * s - 0 + 4 = r * (k - 1) + (k - 2) * (s - 1) + 2 := by ring
                linarith only [hdiff_z, hid, h1, h2, hsig_nn]
              · have hr1_z : (1 : ℤ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
                rw [(by exact_mod_cast (by omega : c = 1) : (c : ℤ) = 1)] at hdiff_z
                have hid : (r : ℤ) * (k + 1 - 2) + (k + 1 - 1) * (k + 1 - 2 - k) +
                    (k - 2) * s - 1 + 4 =
                    (r - 1) * (k - 1) + (k - 2) * (s - 1) + (k - 2) + 2 := by ring
                linarith only [hdiff_z, hid, h2, hsig_nn, sub_nonneg.mpr hk2_z,
                  mul_nonneg (sub_nonneg.mpr hr1_z) (by linarith only [hk2_z] : 0 ≤ (k : ℤ) - 1)]
            · rw [(by exact_mod_cast (by omega : s = k) : (s : ℤ) = k),
                (by exact_mod_cast (by omega : t = k + 1) : (t : ℤ) = k + 1)] at hdiff_z
              have hid : (r : ℤ) * (k + 1 - 2) + (k + 1 - 1) * (k + 1 - 2 - k) +
                  (k - 2) * k - c + 4 = r * (k - 1) + (k - 1) * (k - 2) + (1 - c) + 1 := by ring
              have h2 : 0 ≤ ((k : ℤ) - 1) * (k - 2) := by
                by_cases hk1 : k = 1
                · rw [(by exact_mod_cast hk1 : (k : ℤ) = 1)]; ring_nf; norm_num
                · have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
                  exact mul_nonneg (by linarith only [hk2]) (sub_nonneg.mpr hk2)
              linarith only [hdiff_z, hid, h2, hc1_z, hsig_nn,
                mul_nonneg hr0_nn (sub_nonneg.mpr hk_z)]
          · have hc2 : 2 ≤ c := by omega
            have hsig' := hsig_two_z hc2
            have hc2_z : (2 : ℤ) ≤ c := by exact_mod_cast hc2
            by_cases hm1 : k ≤ s + t
            · rw [(by exact_mod_cast (by rw [hm₀_def]; omega : m₀ = 1) : (m₀ : ℤ) = 1),
                mul_one] at hsig' hr_ge_cm
              by_cases htk_eq : t = k + 1
              · have ht_z : (t : ℤ) = k + 1 := by exact_mod_cast htk_eq
                by_cases hk1 : k = 1
                · have hk_eq : (k : ℤ) = 1 := by exact_mod_cast hk1
                  have hsc : (s : ℤ) + 2 ≤ c + t := by
                    exact_mod_cast (by simp only [hk1, one_mul] at hviol; omega : s + 2 ≤ c + t)
                  rw [ht_z, hk_eq] at hdiff_z hsc
                  have hid : (c : ℤ) * (r - 1) - s - c + 3 =
                      c * (r - c) + (c - 2) * (c - 2) + (c - s) + (c - 1) := by ring
                  have hc2' : 0 ≤ (c : ℤ) - 2 := sub_nonneg.mpr hc2_z
                  linarith only [hdiff_z, hsig', hid, hsc, hc2',
                    mul_nonneg hc0_nn (sub_nonneg.mpr hr_ge_cm), mul_nonneg hc2' hc2']
                · have hk2_z : (2 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
                  rw [ht_z] at hdiff_z
                  linarith only [hdiff_z, hsig', lemma9_poly_t_eq_k_add_one hc2_z hk_z hr_ge_c,
                    mul_nonneg (sub_nonneg.mpr hk2_z) hs0_nn]
              · have htk_le2 : t ≤ k := by omega
                have hst_ge : (k : ℤ) ≤ s + t := by exact_mod_cast hm1
                by_cases hk2 : k = 2
                · rw [(by exact_mod_cast hk2 : (k : ℤ) = 2),
                    (by exact_mod_cast (by omega : t = 2) : (t : ℤ) = 2)] at hdiff_z
                  have hid : (c : ℤ) * (r - 1) - c + 2 = c * (r - c) + c * (c - 2) + 2 := by ring
                  linarith only [hdiff_z, hsig', hid,
                    mul_nonneg hc0_nn (sub_nonneg.mpr hr_ge_cm),
                    mul_nonneg hc0_nn (sub_nonneg.mpr hc2_z)]
                · have hk3_z : (3 : ℤ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
                  have hd_sq : (0 : ℤ) ≤ ((k : ℤ) - t) * ((k : ℤ) - t - 1) := by
                    have hnat : (0 : ℤ) ≤ ((k - t : ℕ) : ℤ) * ((k - t - 1 : ℕ) : ℤ) :=
                      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                    rcases eq_or_lt_of_le htk_le2 with rfl | hlt
                    · simp
                    · rw [Nat.cast_sub htk_le2, Nat.cast_sub (by omega : 1 ≤ k - t),
                        Nat.cast_sub htk_le2] at hnat; push_cast at hnat; linarith only [hnat]
                  have hid : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - k) + (k - 2) * s - c + 4 +
                      c * (r - 1) =
                      (t - 2 + c) * (r - c) + (c - 2) * (t - 2) + (c - 1) * (c - 1) + 1 +
                        (k - 2) * (s + t - k) + (k - t) * (k - t - 1) := by ring
                  have hc1' : 0 ≤ (c : ℤ) - 1 := by linarith only [hc2_z]
                  linarith only [hdiff_z, hsig', hid, hd_sq,
                    mul_nonneg (by linarith only [ht2_z, hc0_nn] : 0 ≤ (t : ℤ) - 2 + c)
                      (sub_nonneg.mpr hr_ge_cm),
                    mul_nonneg (sub_nonneg.mpr hc2_z) (sub_nonneg.mpr ht2_z),
                    mul_nonneg hc1' hc1',
                    mul_nonneg (by linarith only [hk3_z] : 0 ≤ (k : ℤ) - 2)
                      (sub_nonneg.mpr hst_ge)]
            · have hm2_z : (2 : ℤ) ≤ m₀ := by
                exact_mod_cast (by rw [hm₀_def]; omega : 2 ≤ m₀)
              have hsum_z : (m₀ : ℤ) + s + t = k + 1 := by
                exact_mod_cast (by rw [hm₀_def]; omega : m₀ + s + t = k + 1)
              have hpoly := lemma9_poly_t_ge_two hc2_z ht2_z hm₀_z hr_ge_cm
              rw [(by linarith only [hsum_z] : (k : ℤ) = m₀ + s + t - 1)] at hdiff_z
              have heq : (r : ℤ) * (t - 2) + (t - 1) * (t - 2 - (m₀ + s + t - 1)) +
                  (m₀ + s + t - 1 - 2) * s - c + 4 =
                  s * (m₀ + s - 2) + (r * (t - 2) - (t - 1) * (m₀ + 1) - c + 4) := by ring
              linarith only [hdiff_z, hsig', hpoly, heq,
                mul_nonneg hs0_nn (by linarith only [hm2_z, hs0_nn] : 0 ≤ (m₀ : ℤ) + s - 2)]

/-- **Wei–Zhang (2023) edge-count criterion for `k`-factors**: if `1 ≤ k`, `k + 1 ≤ |V|`,
`k * |V|` is even, every vertex of `G` has degree at least `k`, and
`|E(G)| > (|V| - 1).choose 2 + (k + 1) / 2`, then `G` has a `k`-factor. -/
theorem hasKFactor_of_card_edgeFinset_gt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hn : k + 1 ≤ Fintype.card V) (heven : Even (k * Fintype.card V))
    (hdeg : ∀ v : V, k ≤ G.degree v)
    (hedge : ((Fintype.card V - 1).choose 2 : ℝ) + ((k : ℝ) + 1) / 2 <
      (G.edgeFinset.card : ℝ)) :
    G.HasKFactor k := by
  classical
  have hedge_nat := two_mul_choose_two_add_lt_of_real_lt (k := 1) (by simpa using hedge)
  by_contra hno
  obtain ⟨S, T, hST, hviol⟩ := exists_disjoint_finset_of_not_hasKFactor hk hdeg heven hno
  obtain ⟨hcard_n, hq_eq, heTR_le, he_parts⟩ := edge_partition_bounds G hST
  let H := ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).coe
  let oddSet : Set H.ConnectedComponent := {C : H.ConnectedComponent |
    Odd (k * C.supp.ncard + ∑ v ∈ C.supp.toFinset, (G.neighborFinset v.1 ∩ T).card)}
  let Cset : Finset H.ConnectedComponent := oddSet.toFinset
  have hc_eq : G.oddKTutteCount k S T = Cset.card := by
    rw [G.oddKTutteCount_def, Set.ncard_eq_toFinset_card oddSet (Set.toFinite oddSet)]
    congr 1; ext C; simp [Cset, oddSet]
  let R := Finset.univ \ (S ∪ T)
  let Cverts : H.ConnectedComponent → Finset V := fun C ↦
    Finset.univ.filter fun v ↦
      ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts,
        (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts) ∈ C.supp
  have hCverts : ∀ (C : H.ConnectedComponent) (v : V), v ∈ Cverts C ↔
      ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts,
        (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S ∪ T : Set V)).verts) ∈ C.supp := fun C v ↦ by
    simp [Cverts]
  obtain ⟨hC_bounds, hCR_le, hC_sub_R, hC_disj, heSR_bound⟩ :=
    card_edgeFinset_sdiff_oddComps_bound G hST k hdeg Cset Cverts hCverts
  let m₀ := max 1 (k + 1 - (S.card + T.card))
  let sig := ∑ C ∈ Cset, (Cverts C).card * (R.card - (Cverts C).card)
  have hsig0 : Cset.card = 0 → sig = 0 := fun hc0 ↦ by
    dsimp only [sig]; rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
  have hsig2 : 2 ≤ Cset.card → Cset.card * (m₀ * (R.card - m₀)) ≤ sig := fun hc2 ↦ by
    refine sum_mul_compl_ge_of_card_ge_two Cset (fun C ↦ (Cverts C).card) hc2 (fun C hC ↦ ?_) ?_
    · obtain ⟨_, h2⟩ := hC_bounds C hC; dsimp only [m₀]; omega
    · rw [← Finset.card_biUnion hC_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hC_sub_R)
  have ht0_q : T.card = 0 → ∑ v ∈ T, (G.neighborFinset v \ S).card = 0 := fun ht0 ↦ by
    rw [Finset.card_eq_zero.mp ht0, Finset.sum_empty]
  have hdeg_T := sum_sdiff_ge_of_forall_le_degree G S T k hdeg
  let eSR := (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S ∪ R).card
  let q := ∑ v ∈ T, (G.neighborFinset v \ S).card
  let eTR := (G.edgeFinset.filter fun e ↦ ∃ u ∈ T, ∃ w ∈ R, e = s(u, w)).card
  have h2 : 2 * eSR + sig ≤ (S.card + R.card) * (S.card + R.card - 1) := by
    dsimp only [eSR, sig, R] at heSR_bound ⊢; exact heSR_bound
  have he_parts' : 2 * G.edgeFinset.card ≤ 2 * eSR + 2 * S.card * T.card + q + eTR := by
    dsimp only [eSR, q, eTR, R]; exact he_parts
  have he_bound : 2 * G.edgeFinset.card + sig ≤
      (S.card + R.card) * (S.card + R.card - 1) + 2 * S.card * T.card + q + eTR := by omega
  rw [hc_eq] at hviol
  exact lemma9_arith hk hcard_n hn heTR_le hviol ht0_q hdeg_T rfl hCR_le hsig0 hsig2
    he_bound (by omega)

end KFactor

section DistSignlessLap

/-- **Xing–Zhou–Li (2014) distance signless Laplacian lower bound**: for any connected finite
graph `G` on `V`, `4 * W(G) / |V| ≤ μ₁(D^Q(G))`, with equality if and only if `G` is
transmission-regular (`∀ u v : V, G.transmission u = G.transmission v`). -/
theorem four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) ≤
      G.distSignlessLapSpectralRadius ∧
    (4 * (G.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) =
      G.distSignlessLapSpectralRadius ↔ ∀ u v : V, G.transmission u = G.transmission v) :=
  ⟨hG.four_mul_distanceWienerIndex_div_le_distSignlessLapSpectralRadius,
    hG.four_mul_distanceWienerIndex_div_eq_distSignlessLapSpectralRadius_iff⟩

end DistSignlessLap

section Witnesses

private def k7Minus1 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬(u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel k7Minus1.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬(u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0)))

private lemma k7Minus1_ne_top : k7Minus1 ≠ ⊤ := fun h ↦
  absurd (by rw [h]; decide : k7Minus1.Adj 0 1) (by decide)
private lemma k7Minus1_card : k7Minus1.edgeFinset.card = 20 := by decide
private lemma k7Minus1_deg (v : Fin 7) : 5 ≤ k7Minus1.degree v := by revert v; decide

/-- Non-complete non-vacuity check for `fractionalABFactor_of_card_edgeFinset_ge`: `K₇ - e`
satisfies all hypotheses with `a = 2, b = 2`. -/
theorem witness_noncomplete_fractionalABFactor_ge :
    ∃ G : SimpleGraph (Fin 7), G ≠ ⊤ ∧ G.HasFractionalABFactor 2 2 :=
  ⟨k7Minus1, k7Minus1_ne_top, fractionalABFactor_of_card_edgeFinset_ge (a := 2) (b := 2)
    (by decide) (by decide) (by simp) (fun v ↦ (by omega : 2 ≤ 5).trans (k7Minus1_deg v))
    (fun _ ↦ by simp only [Fintype.card_fin, Nat.reduceMul]; decide)
    (by rw [k7Minus1_card, Fintype.card_fin]; norm_num [Nat.choose])⟩

/-- Non-complete non-vacuity check for `fractionalABFactor_of_card_edgeFinset_gt`: `K₇ - e`
satisfies all hypotheses with `a = 1, b = 2`. -/
theorem witness_noncomplete_fractionalABFactor_gt :
    ∃ G : SimpleGraph (Fin 7), G ≠ ⊤ ∧ G.HasFractionalABFactor 1 2 :=
  ⟨k7Minus1, k7Minus1_ne_top, fractionalABFactor_of_card_edgeFinset_gt (a := 1) (b := 2)
    (by decide) (by decide) (by simp) (fun v ↦ (by omega : 1 ≤ 5).trans (k7Minus1_deg v))
    (by rw [k7Minus1_card, Fintype.card_fin]; norm_num [Nat.choose])⟩

/-- Non-complete non-vacuity check for `fractionalABDeleted_of_card_edgeFinset_ge`: `K₇ - e`
satisfies all hypotheses with `a = 1, b = 3`. -/
theorem witness_noncomplete_fractionalABDeleted :
    ∃ G : SimpleGraph (Fin 7), G ≠ ⊤ ∧ G.IsFractionalABDeleted 1 3 :=
  ⟨k7Minus1, k7Minus1_ne_top, fractionalABDeleted_of_card_edgeFinset_ge (a := 1) (b := 3)
    (by decide) (by decide) (by simp) (fun v ↦ (by omega : 1 + 1 ≤ 5).trans (k7Minus1_deg v))
    (by rw [k7Minus1_card, Fintype.card_fin]; norm_num [Nat.choose])⟩

/-- Non-complete non-vacuity check for `hasKFactor_of_card_edgeFinset_gt`: `K₇ - e` satisfies
all hypotheses with `k = 2`. -/
theorem witness_noncomplete_hasKFactor :
    ∃ G : SimpleGraph (Fin 7), G ≠ ⊤ ∧ G.HasKFactor 2 :=
  ⟨k7Minus1, k7Minus1_ne_top, hasKFactor_of_card_edgeFinset_gt (k := 2) (by decide)
    (by simp) (by simp only [Fintype.card_fin, Nat.reduceMul]; decide)
    (fun v ↦ (by omega : 2 ≤ 5).trans (k7Minus1_deg v))
    (by rw [k7Minus1_card, Fintype.card_fin]; norm_num [Nat.choose])⟩

/-- Non-complete check for `four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius` on `C₄`. -/
theorem witness_cycle4_distSignlessLap :
    (cycleGraph 4) ≠ ⊤ ∧ (cycleGraph 4).Connected ∧
      4 * ((cycleGraph 4).distanceWienerIndex : ℝ) / (Fintype.card (Fin 4) : ℝ) =
        (cycleGraph 4).distSignlessLapSpectralRadius := by
  have hc : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have htr : ∀ u : Fin 4, (cycleGraph 4).transmission u = 4 := fun u ↦ by
    have hd : ∀ v : Fin 4, (cycleGraph 4).dist u v =
        if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := fun v ↦ by
      by_cases huv : u = v; · subst huv; simp
      by_cases ha : (cycleGraph 4).Adj u v; · simp [huv, ha, dist_eq_one_iff_adj.mpr ha]
      have hm : (cycleGraph 4).Adj u (u + 1) ∧ (cycleGraph 4).Adj (u + 1) v := by
        revert u v huv ha; decide
      simp [huv, ha, le_antisymm (dist_le (Walk.cons hm.1 (Walk.cons hm.2 Walk.nil)))
        (hc.one_lt_dist_of_ne_of_not_adj huv ha)]
    rw [transmission_def]; simp_rw [hd]; fin_cases u <;> decide
  exact ⟨fun h ↦ absurd (by rw [h]; decide : (cycleGraph 4).Adj 0 2) (by decide), hc,
    (four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hc).2.mpr fun u v ↦ by simp [htr]⟩

end Witnesses

end Papers.arxiv_2310_19259

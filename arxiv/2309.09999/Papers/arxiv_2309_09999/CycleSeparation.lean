module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Data.ZMod.Defs

import Papers.arxiv_2309_09999.MapBasic
import Papers.arxiv_2309_09999.Exactness
import Mathlib.Data.ZMod.Basic

/-!
# Combinatorial Jordan Separation and Alternating-Chain Non-Crossing on Planar Maps

Applies dual `ZMod 2` exactness (`Papers.«arxiv-2309.09999».dualExact_of_vertexSum_eq_zero`) to
derive the combinatorial Jordan curve face bipartition, non-crossing of alternating paths across a
face cycle, and Kempe's degree-`5` chain-tangling criterion (`Lemma 10.4` / `thm:deg5tangling` in
`arXiv:2309.09999v1`).

## Main declarations

* `Papers.«arxiv-2309.09999».cycle_face_bipartition`: combinatorial Jordan curve separation for
  Eulerian edge sets (in particular, simple cycles) on a finite `2`-connected planar map.
* `Papers.«arxiv-2309.09999».not_disjoint_alternating_face_quad`: two vertex-disjoint paths cannot
  join alternating pairs of vertices around a face of a `2`-connected planar map.
* `Papers.«arxiv-2309.09999».inter_nonempty_of_degree_five_chains`: Kempe-chain tangling criterion
  showing that `K_r` (`1`-`3` from `v₁` to `v₃`) and `K_g` (`1`-`4` from `v₂` to `v₄`) around a
  degree-`5` vertex `v₀` must share a vertex in `G - {v₀}`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section TopologicalApplications

variable {V : Type*}

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- **Combinatorial Jordan Curve Theorem (Eulerian Cycle Face Bipartition)**: if `c` is an
even-degree edge set on a finite `2`-connected planar map containing at least one edge, then the
faces split into two nonempty sides (`R = 0` vs `R = 1`) separated precisely along `c`. -/
theorem cycle_face_bipartition [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (c : Sym2 V → ZMod 2)
    (hvertex : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), c s(d.fst, d.snd)) = 0)
    (hne : ∃ d₀ : G.Dart, c s(d₀.fst, d₀.snd) = 1) :
    ∃ R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2,
      (∀ d : G.Dart, c s(d.fst, d.snd) = 1 ↔
        R (Quotient.mk _ d.symm) ≠ R (Quotient.mk _ d)) ∧
      (∃ q₀, R q₀ = 0) ∧ (∃ q₁, R q₁ = 1) := by
  obtain ⟨R, hR⟩ := dualExact_of_vertexSum_eq_zero h2 M c hvertex
  obtain ⟨d₀, hd₀⟩ := hne
  have hdiff : ∀ d : G.Dart, c s(d.fst, d.snd) = 1 ↔
      R (Quotient.mk _ d.symm) ≠ R (Quotient.mk _ d) := by
    intro d
    rw [hR d]
    rcases zmod2_cases (R (Quotient.mk _ d.symm)) with h1 | h1 <;>
      rcases zmod2_cases (R (Quotient.mk _ d)) with h2' | h2' <;>
      simp [h1, h2']
  have hd₀_ne := (hdiff d₀).mp hd₀
  refine ⟨R, hdiff, ?_, ?_⟩
  · rcases zmod2_cases (R (Quotient.mk _ d₀)) with h0 | h1
    · exact ⟨Quotient.mk _ d₀, h0⟩
    · refine ⟨Quotient.mk _ d₀.symm, (zmod2_cases _).resolve_right fun h ↦ ?_⟩
      exact hd₀_ne (h.trans h1.symm)
  · rcases zmod2_cases (R (Quotient.mk _ d₀)) with h0 | h1
    · refine ⟨Quotient.mk _ d₀.symm, (zmod2_cases _).resolve_left fun h ↦ ?_⟩
      exact hd₀_ne (h.trans h0.symm)
    · exact ⟨Quotient.mk _ d₀, h1⟩

private lemma count_path_edges_incident_zmod2 [DecidableEq V] {G : SimpleGraph V}
    {u w : V} (p : G.Walk u w) (hp : p.IsPath) (v : V) :
    ((p.edges.filter (fun e ↦ v ∈ e)).length : ZMod 2) =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.filter_nil, List.length_nil, Nat.cast_zero]
    exact (CharTwo.add_self_eq_zero _).symm
  | @cons a b c hab q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have ha_notin_q : a ∉ q.support := (Walk.cons_isPath_iff hab q).mp hp |>.2
    have hq_ih := ih hq_path
    rw [Walk.edges_cons, List.filter_cons]
    by_cases hv : v ∈ s(a, b)
    · have hv_dec : decide (v ∈ s(a, b)) = true := decide_eq_true hv
      rw [hv_dec]
      simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hq_ih]
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · have hne_ab : v ≠ b := hab.ne
        have hne_ac : v ≠ c := fun h ↦ ha_notin_q (h ▸ q.end_mem_support)
        simp [hne_ab, hne_ac]
      · have hne_ab : v ≠ a := hab.ne'
        simp only [hne_ab, ↓reduceIte, zero_add]
        rw [add_comm 1 (if v = c then 1 else 0), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have hv_dec : decide (v ∈ s(a, b)) = false := decide_eq_false hv
      rw [hv_dec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hq_ih]
      have hne_a : v ≠ a := fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)
      have hne_b : v ≠ b := fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)
      simp [hne_a, hne_b]

private lemma finset_sum_filter_congr {G : SimpleGraph V} (f₁ f₂ : Fintype G.Dart)
    (d₁ d₂ : DecidableEq V) (v : V) (g : G.Dart → ZMod 2) :
    (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₁ x.fst v)
      (@Finset.univ G.Dart f₁), g d) =
    (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₂ x.fst v)
      (@Finset.univ G.Dart f₂), g d) := by
  have heq : @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₁ x.fst v)
      (@Finset.univ G.Dart f₁) =
      @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₂ x.fst v)
      (@Finset.univ G.Dart f₂) := by
    ext d
    simp only [@Finset.mem_filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₁ x.fst v),
      @Finset.mem_filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @d₂ x.fst v),
      @Finset.mem_univ G.Dart f₁, @Finset.mem_univ G.Dart f₂, true_and]
  rw [heq]

private lemma walk_vertexSum_zmod2 [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] {u w : V} (p : G.Walk u w) (hp : p.IsPath) (v : V) :
    (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (if s(d.fst, d.snd) ∈ p.edges then (1 : ZMod 2) else 0)) =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  have hedge : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he ↦ p.edges_subset_edgeSet he
  have hcard : ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
      (fun d ↦ s(d.fst, d.snd) ∈ p.edges)).card =
      (p.edges.filter (fun e ↦ decide (v ∈ e))).length := by
    have hnodup_f : (p.edges.filter (fun e ↦ decide (v ∈ e))).Nodup := hp.edges_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup_f]
    refine Finset.card_bij (fun d _ ↦ s(d.fst, d.snd)) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨hd.2, decide_eq_true (by rw [← hd.1.2]; exact Sym2.mem_mk_left _ _)⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter, Finset.mem_filter] at hd₁ hd₂
      have hfst : d₁.fst = d₂.fst := hd₁.1.2.trans hd₂.1.2.symm
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Dart.ext _ _ (Prod.ext h1 h2)
      · exact (d₂.fst_ne_snd (hfst.symm.trans h1)).elim
    · intro e he
      rw [List.mem_toFinset, List.mem_filter] at he
      obtain ⟨he_mem, hv_mem⟩ := he
      have hv' : v ∈ e := of_decide_eq_true hv_mem
      have hadj := hedge e he_mem
      induction e using Sym2.ind with | _ x_a x_b =>
      simp only [Sym2.mem_iff] at hv'
      rcases hv' with rfl | rfl
      · refine ⟨⟨(v, x_b), hadj⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he_mem⟩, rfl⟩
      · refine ⟨⟨(v, x_a), hadj.symm⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simpa [Sym2.eq_swap] using he_mem⟩,
          Sym2.eq_swap⟩
  have hcast : (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (if s(d.fst, d.snd) ∈ p.edges then (1 : ZMod 2) else 0)) =
      (((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d ↦ s(d.fst, d.snd) ∈ p.edges)).card : ZMod 2) := by
    rw [Finset.sum_boole]
  rw [hcast, hcard]
  exact count_path_edges_incident_zmod2 p hp v

private lemma single_edge_vertexSum_zmod2 [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] {u w : V} (huw : G.Adj u w) (v : V) :
    (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (if s(d.fst, d.snd) = s(u, w) then (1 : ZMod 2) else 0)) =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  have hcast : (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (if s(d.fst, d.snd) = s(u, w) then (1 : ZMod 2) else 0)) =
      (((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d ↦ s(d.fst, d.snd) = s(u, w))).card : ZMod 2) := by
    rw [Finset.sum_boole]
  rw [hcast]
  by_cases hvu : v = u
  · have hvw_f : v ≠ w := hvu ▸ huw.ne
    have huniq : ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d ↦ s(d.fst, d.snd) = s(u, w))) = {⟨(v, w), hvu ▸ huw⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨h1, _⟩
        · exact Dart.ext _ _ (Prod.ext hd h2')
        · exact (hvw_f (hd.symm.trans h1)).elim
      · rintro rfl; exact ⟨rfl, congrArg (fun z ↦ s(z, w)) hvu⟩
    have ht1 : (if v = u then (1 : ZMod 2) else 0) = 1 := by simp only [hvu, ↓reduceIte]
    have ht2 : (if v = w then (1 : ZMod 2) else 0) = 0 := by simp only [hvw_f, ↓reduceIte]
    rw [huniq, Finset.card_singleton, Nat.cast_one, ht1, ht2, add_zero]
  · by_cases hvw : v = w
    · have huniq : ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d ↦ s(d.fst, d.snd) = s(u, w))) = {⟨(v, u), hvw ▸ huw.symm⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2'⟩
          · exact (hvu (hd.symm.trans h1)).elim
          · exact Dart.ext _ _ (Prod.ext hd h2')
        · rintro rfl; exact ⟨rfl, (congrArg (fun z ↦ s(z, u)) hvw).trans Sym2.eq_swap⟩
      have ht1 : (if v = u then (1 : ZMod 2) else 0) = 0 := by simp only [hvu, ↓reduceIte]
      have ht2 : (if v = w then (1 : ZMod 2) else 0) = 1 := by simp only [hvw, ↓reduceIte]
      rw [huniq, Finset.card_singleton, Nat.cast_one, ht1, ht2, zero_add]
    · have hempty : ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
          (fun d ↦ s(d.fst, d.snd) = s(u, w))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro d hd
        rw [Finset.mem_filter, Finset.mem_filter] at hd
        rcases Sym2.eq_iff.mp hd.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvu (hd.1.2.symm.trans h1)
        · exact hvw (hd.1.2.symm.trans h1)
      have ht1 : (if v = u then (1 : ZMod 2) else 0) = 0 := by simp only [hvu, ↓reduceIte]
      have ht2 : (if v = w then (1 : ZMod 2) else 0) = 0 := by simp only [hvw, ↓reduceIte]
      rw [hempty, Finset.card_empty, Nat.cast_zero, ht1, ht2, add_zero]

private lemma face_arc_vertexSum_zmod2 [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.Dart] (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Function.minimalPeriod M.facePerm d₀) (v : V) :
    (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      (if ∃ i ∈ Finset.Ico a b, s(d.fst, d.snd) =
          s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd) then (1 : ZMod 2) else 0)) =
      (if v = ((M.facePerm ^ a) d₀).fst then 1 else 0) +
        (if v = ((M.facePerm ^ b) d₀).fst then 1 else 0) := by
  classical
  have hne_symm : ∀ i ∈ Finset.Ico a b, ∀ j ∈ Finset.Ico a b,
      ((M.facePerm ^ i) d₀).fst = ((M.facePerm ^ j) d₀).snd ∧
        ((M.facePerm ^ i) d₀).snd = ((M.facePerm ^ j) d₀).fst → False := by
    intro i _ j _ ⟨h1, h2'⟩
    have hsf_j : M.SameFace ((M.facePerm ^ i) d₀) ((M.facePerm ^ j) d₀) :=
      (Perm.SameCycle.symm ⟨i, by rw [zpow_natCast]⟩).trans ⟨j, by rw [zpow_natCast]⟩
    have hdeq : ((M.facePerm ^ i) d₀) = ((M.facePerm ^ j) d₀).symm :=
      Dart.ext _ _ (Prod.ext h1 h2')
    have hsf_symm : M.SameFace ((M.facePerm ^ j) d₀).symm ((M.facePerm ^ j) d₀) :=
      hdeq ▸ hsf_j
    exact not_sameFace_symm h2 M _ hsf_symm.symm
  have hinj_arc : ∀ i ∈ Finset.Ico a b, ∀ j ∈ Finset.Ico a b,
      s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd) =
        s(((M.facePerm ^ j) d₀).fst, ((M.facePerm ^ j) d₀).snd) → i = j := by
    intro i hi j hj heq
    rw [Finset.mem_Ico] at hi hj
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2'⟩
    · have hsf : M.SameFace ((M.facePerm ^ i) d₀) ((M.facePerm ^ j) d₀) :=
        (Perm.SameCycle.symm ⟨i, by rw [zpow_natCast]⟩).trans ⟨j, by rw [zpow_natCast]⟩
      have hdeq := M.eq_of_sameFace_of_fst_eq h2 hsf h1
      exact Function.iterate_injOn_Iio_minimalPeriod
        (lt_of_lt_of_le hi.2 hb) (lt_of_lt_of_le hj.2 hb)
        (by simpa only [Perm.coe_pow] using hdeq)
    · exact (hne_symm i (Finset.mem_Ico.mpr hi) j (Finset.mem_Ico.mpr hj) ⟨h1, h2'⟩).elim
  let S : Finset G.Dart := @Finset.filter G.Dart (fun x ↦ x.fst = v)
    (fun x ↦ decEq x.fst v) Finset.univ
  let ind_arc (k : ℕ) (d : G.Dart) : ZMod 2 :=
    if ∃ i ∈ Finset.Ico a k, s(d.fst, d.snd) =
      s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd) then 1 else 0
  have hmain : ∀ k : ℕ, a ≤ k → k ≤ b →
      (∑ d ∈ S, ind_arc k d) =
      (if v = ((M.facePerm ^ a) d₀).fst then 1 else 0) +
        (if v = ((M.facePerm ^ k) d₀).fst then 1 else 0) := by
    intro k hka hkb
    induction k, hka using Nat.le_induction with
    | base =>
      simp only [ind_arc, Finset.Ico_self, Finset.notMem_empty, false_and, exists_false,
        ↓reduceIte, Finset.sum_const_zero]
      exact (CharTwo.add_self_eq_zero _).symm
    | succ k hka ih =>
      have hk_lt_b : k < b := hkb
      have ih_k := ih (le_of_lt hk_lt_b)
      have hsum_eq : (∑ d ∈ S, ind_arc (k + 1) d) =
          (∑ d ∈ S, ind_arc k d) +
          (∑ d ∈ S, (if s(d.fst, d.snd) = s(((M.facePerm ^ k) d₀).fst, ((M.facePerm ^ k) d₀).snd)
            then (1 : ZMod 2) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp only [ind_arc]
        have hdisj_i : ¬ ((∃ i ∈ Finset.Ico a k, s(d.fst, d.snd) =
            s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd)) ∧
            s(d.fst, d.snd) = s(((M.facePerm ^ k) d₀).fst, ((M.facePerm ^ k) d₀).snd)) := by
          rintro ⟨⟨i, hi, heq1⟩, heq2⟩
          have hik := hinj_arc i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
            lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (le_of_lt hk_lt_b)⟩)
            k (Finset.mem_Ico.mpr ⟨hka, hk_lt_b⟩) (heq1.symm.trans heq2)
          exact (lt_irrefl k) (hik ▸ (Finset.mem_Ico.mp hi).2)
        have hor_i : (∃ i ∈ Finset.Ico a (k + 1), s(d.fst, d.snd) =
            s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd)) ↔
            (∃ i ∈ Finset.Ico a k, s(d.fst, d.snd) =
              s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd)) ∨
            s(d.fst, d.snd) = s(((M.facePerm ^ k) d₀).fst, ((M.facePerm ^ k) d₀).snd) := by
          constructor
          · rintro ⟨i, hi, heq⟩
            rw [Finset.mem_Ico] at hi
            by_cases hik : i = k
            · exact Or.inr (hik ▸ heq)
            · refine Or.inl ⟨i, Finset.mem_Ico.mpr ⟨hi.1, ?_⟩, heq⟩
              exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi.2) hik
          · rintro (⟨i, hi, heq⟩ | heq)
            · rw [Finset.mem_Ico] at hi
              exact ⟨i, Finset.mem_Ico.mpr ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩, heq⟩
            · exact ⟨k, Finset.mem_Ico.mpr ⟨hka, Nat.lt_succ_self k⟩, heq⟩
        split_ifs
        · exact False.elim (hdisj_i ⟨‹_›, ‹_›⟩)
        · exact (add_zero _).symm
        · exact (zero_add _).symm
        · exact False.elim ((hor_i.mp ‹_›).elim ‹_› ‹_›)
        · exact False.elim (‹¬ _› (hor_i.mpr (Or.inl ‹_›)))
        · exact False.elim (‹¬ _› (hor_i.mpr (Or.inl ‹_›)))
        · exact False.elim (‹¬ _› (hor_i.mpr (Or.inr ‹_›)))
        · exact (add_zero _).symm
      have hedge_k : (∑ d ∈ S,
          (if s(d.fst, d.snd) = s(((M.facePerm ^ k) d₀).fst, ((M.facePerm ^ k) d₀).snd)
            then (1 : ZMod 2) else 0)) =
          (if v = ((M.facePerm ^ k) d₀).fst then 1 else 0) +
            (if v = ((M.facePerm ^ (k + 1)) d₀).fst then 1 else 0) := by
        have hsnd : ((M.facePerm ^ k) d₀).snd = ((M.facePerm ^ (k + 1)) d₀).fst := by
          rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
        rw [← hsnd]
        refine (Finset.sum_congr rfl fun d _ ↦ if_congr Iff.rfl rfl rfl).trans ?_
        exact (@single_edge_vertexSum_zmod2 V ‹DecidableEq V› G _ _ _
          ((M.facePerm ^ k) d₀).adj v).trans
          (congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl))
      rw [hsum_eq, ih_k, hedge_k]
      abel_nf
      rw [CharTwo.two_zsmul, zero_add]
  refine (Finset.sum_congr rfl fun d _ ↦ if_congr Iff.rfl rfl rfl).trans ?_
  exact (hmain b hab le_rfl).trans
    (congrArg₂ (· + ·) (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl))

private lemma rot_orbit_const_of_edges_zero [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (c : Sym2 V → ZMod 2)
    (R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2)
    (hR : ∀ d : G.Dart, c s(d.fst, d.snd) = R (Quotient.mk _ d.symm) + R (Quotient.mk _ d))
    {u : V} (hc_u : ∀ d : G.Dart, d.fst = u → c s(d.fst, d.snd) = 0)
    (d₁ d₂ : G.Dart) (hd₁ : d₁.fst = u) (hd₂ : d₂.fst = u) :
    R (Quotient.mk _ d₁) = R (Quotient.mk _ d₂) := by
  let _ : Finite G.Dart := M.finite_dart
  have hsc := M.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    set d := (M.rot ^ k) d₁
    have hdf : d.fst = u := by rw [rot_pow_fst, hd₁]
    have hrot_face : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot d) =
        Quotient.mk (SameCycle.setoid M.facePerm) d.symm := by
      symm
      apply Quotient.sound
      exact ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩
    have hRd := hR d
    rw [hc_u d hdf] at hRd
    rw [ih, hrot_face]
    exact (CharTwo.add_eq_zero.mp hRd.symm).symm

private lemma walk_R_const_of_edges_zero [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (c : Sym2 V → ZMod 2)
    (R : Quotient (SameCycle.setoid M.facePerm) → ZMod 2)
    (hR : ∀ d : G.Dart, c s(d.fst, d.snd) = R (Quotient.mk _ d.symm) + R (Quotient.mk _ d))
    {u w : V} (p : G.Walk u w)
    (hc_vert : ∀ x ∈ p.support, ∀ d : G.Dart, d.fst = x → c s(d.fst, d.snd) = 0)
    (d_start d_end : G.Dart) (hs : d_start.fst = u) (he : d_end.fst = w) :
    R (Quotient.mk _ d_start) = R (Quotient.mk _ d_end) := by
  induction p generalizing d_start with
  | nil =>
    exact rot_orbit_const_of_edges_zero M c R hR
      (hc_vert _ (Walk.start_mem_support _)) d_start d_end hs he
  | @cons a b c' hab q ih =>
    have hc_a := hc_vert a (Walk.start_mem_support _)
    have hda : R (Quotient.mk _ d_start) = R (Quotient.mk _ (⟨(a, b), hab⟩ : G.Dart)) :=
      rot_orbit_const_of_edges_zero M c R hR hc_a d_start ⟨(a, b), hab⟩ hs rfl
    have hab_eq : R (Quotient.mk _ (⟨(a, b), hab⟩ : G.Dart)) =
        R (Quotient.mk _ (⟨(a, b), hab⟩ : G.Dart).symm) := by
      have hRd := hR ⟨(a, b), hab⟩
      rw [hc_a ⟨(a, b), hab⟩ rfl] at hRd
      exact (CharTwo.add_eq_zero.mp hRd.symm).symm
    have hq := ih (fun x hx ↦ hc_vert x (Walk.support_subset_support_cons q hab hx))
      (⟨(a, b), hab⟩ : G.Dart).symm rfl he
    exact hda.trans (hab_eq.trans hq)

private lemma exists_minimal_bridge_walk {V : Type*} {G : SimpleGraph V}
    (A B : Set V) {u w : V} (q : G.Walk u w) (hu : u ∈ A) (hw : w ∈ B)
    (hdisj : Disjoint A B) :
    ∃ (a b : V) (x : V) (_ : G.Adj a x) (r : G.Walk x b),
      a ∈ A ∧ b ∈ B ∧
      a ∈ q.support ∧ x ∈ q.support ∧ (∀ y ∈ r.support, y ∈ q.support) ∧
      (∀ y ∈ r.support.dropLast, y ∉ A ∧ y ∉ B) := by
  classical
  have hprefix : ∀ {u₀ w₀ : V} (q₀ : G.Walk u₀ w₀), w₀ ∈ B →
      ∃ (b : V) (p : G.Walk u₀ b), b ∈ B ∧
        (∀ y ∈ p.support, y ∈ q₀.support) ∧
        (∀ y ∈ p.support.dropLast, y ∉ B) := by
    intro u₀ w₀ q₀ hw₀
    induction q₀ with
    | nil => exact ⟨_, .nil, hw₀, fun _ h ↦ h, fun _ h ↦ by simp at h⟩
    | @cons u₁ v₁ w₁ h1 r₁ ih =>
      by_cases hu₁ : u₁ ∈ B
      · refine ⟨u₁, .nil, hu₁, fun y hy ↦ ?_, fun _ h ↦ by simp at h⟩
        simp only [Walk.support_nil, List.mem_singleton] at hy
        subst hy
        exact Walk.start_mem_support _
      · obtain ⟨b, p, hb, hsub, hdrop⟩ := ih hw₀
        refine ⟨b, .cons h1 p, hb, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact Walk.start_mem_support _
          · exact Walk.support_subset_support_cons r₁ h1 (hsub y hy')
        · rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil,
            List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hu₁
          · exact hdrop y hy'
  have hsuff : ∀ {a₀ b₀ : V} (p : G.Walk a₀ b₀), a₀ ∈ A → b₀ ∈ B →
      (∀ y ∈ p.support.dropLast, y ∉ B) →
      ∃ (a : V) (x : V) (hax : G.Adj a x) (r : G.Walk x b₀),
        a ∈ A ∧ a ∈ p.support ∧ x ∈ p.support ∧ (∀ y ∈ r.support, y ∈ p.support) ∧
        (∀ y ∈ r.support.dropLast, y ∉ A ∧ y ∉ B) := by
    intro a₀ b₀ p ha₀ hb₀ hnoB
    induction p with
    | nil => exact absurd hb₀ (Set.disjoint_left.mp hdisj ha₀)
    | @cons a₁ x₁ b₁ h1 r₁ ih =>
      have hsub_r : ∀ y ∈ r₁.support, y ∈ (Walk.cons h1 r₁).support :=
        fun y hy ↦ Walk.support_subset_support_cons r₁ h1 hy
      have hnoB_r : ∀ y ∈ r₁.support.dropLast, y ∉ B := fun y hy ↦ by
        apply hnoB y
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil r₁.support_ne_nil]
        exact List.mem_cons_of_mem _ hy
      by_cases hxA : ∃ y ∈ r₁.support, y ∈ A
      · have hsplit : ∀ {u₁ w₁ : V} (s : G.Walk u₁ w₁), (∃ y ∈ s.support, y ∈ A) →
            w₁ ∈ B → (∀ y ∈ s.support.dropLast, y ∉ B) →
            ∃ (a : V) (x : V) (hax : G.Adj a x) (r : G.Walk x w₁),
              a ∈ A ∧ a ∈ s.support ∧ x ∈ s.support ∧ (∀ y ∈ r.support, y ∈ s.support) ∧
              (∀ y ∈ r.support.dropLast, y ∉ A ∧ y ∉ B) := by
          intro u₁ w₁ s hs hw₁ hs_noB
          induction s with
          | nil =>
            obtain ⟨y, hy, hyA⟩ := hs
            simp only [Walk.support_nil, List.mem_singleton] at hy
            subst hy
            exact absurd hw₁ (Set.disjoint_left.mp hdisj hyA)
          | @cons u₂ v₂ w₂ h2 r₂ ih₂ =>
            have hs_noB₂ : ∀ y ∈ r₂.support.dropLast, y ∉ B := fun y hy ↦ by
              apply hs_noB y
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil r₂.support_ne_nil]
              exact List.mem_cons_of_mem _ hy
            by_cases hr2A : ∃ y ∈ r₂.support, y ∈ A
            · obtain ⟨a, x, hax, r, ha, ha_s, hx_s, hr_sub, hr_drop⟩ := ih₂ hr2A hw₁ hs_noB₂
              exact ⟨a, x, hax, r, ha,
                Walk.support_subset_support_cons r₂ h2 ha_s,
                Walk.support_subset_support_cons r₂ h2 hx_s,
                fun y hy ↦ Walk.support_subset_support_cons r₂ h2 (hr_sub y hy), hr_drop⟩
            · obtain ⟨y, hy, hyA⟩ := hs
              rw [Walk.support_cons, List.mem_cons] at hy
              rcases hy with rfl | hy'
              · refine ⟨y, v₂, h2, r₂, hyA, Walk.start_mem_support _,
                  Walk.support_subset_support_cons r₂ h2 (Walk.start_mem_support _),
                  fun z hz ↦ Walk.support_subset_support_cons r₂ h2 hz, fun z hz ↦ ?_⟩
                exact ⟨fun hzA ↦ hr2A ⟨z, List.mem_of_mem_dropLast hz, hzA⟩, hs_noB₂ z hz⟩
              · exact (hr2A ⟨y, hy', hyA⟩).elim
        obtain ⟨a, x, hax, r, ha, ha_s, hx_s, hr_sub, hr_drop⟩ := hsplit r₁ hxA hb₀ hnoB_r
        exact ⟨a, x, hax, r, ha, hsub_r _ ha_s, hsub_r _ hx_s, fun y hy ↦ hsub_r _ (hr_sub y hy),
          hr_drop⟩
      · refine ⟨a₁, x₁, h1, r₁, ha₀, Walk.start_mem_support _,
          hsub_r _ (Walk.start_mem_support _), hsub_r, fun y hy ↦ ?_⟩
        exact ⟨fun hyA ↦ hxA ⟨y, List.mem_of_mem_dropLast hy, hyA⟩, hnoB_r y hy⟩
  obtain ⟨b, p, hb, hp_sub, hp_noB⟩ := hprefix q hw
  obtain ⟨a, x, hax, r, ha, ha_p, hx_p, hr_sub, hr_drop⟩ := hsuff p hu hb hp_noB
  exact ⟨a, b, x, hax, r, ha, hb, hp_sub _ ha_p, hp_sub _ hx_p,
    fun y hy ↦ hp_sub _ (hr_sub y hy), hr_drop⟩

/-- **Non-Crossing of Alternating Paths Across a Face**: in a finite `2`-connected planar map,
if `v₀, v₁, v₂, v₃` appear in cyclic order along a face `f₀` (`f₀ = M.facePerm`-cycle of `d₀`,
`vᵢ = ((M.facePerm ^ kᵢ) d₀).fst`), then there cannot exist two vertex-disjoint paths joining `v₀`
to `v₂` and `v₁` to `v₃` in `G`. -/
theorem not_disjoint_alternating_face_quad [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart)
    {k₀ k₁ k₂ k₃ : ℕ} (hk₀ : k₀ < k₁) (hk₁ : k₁ < k₂) (hk₂ : k₂ < k₃)
    (hk₃ : k₃ < Function.minimalPeriod M.facePerm d₀)
    (p : G.Walk ((M.facePerm ^ k₀) d₀).fst ((M.facePerm ^ k₂) d₀).fst)
    (q : G.Walk ((M.facePerm ^ k₁) d₀).fst ((M.facePerm ^ k₃) d₀).fst) :
    ¬ Disjoint (Set.range fun x : {v // v ∈ p.support} ↦ x.1)
        (Set.range fun y : {v // v ∈ q.support} ↦ y.1) := by
  classical
  intro hdisj
  let P := p.toPath
  let Q := q.toPath
  have hP_sub : ∀ x ∈ P.val.support, x ∈ p.support :=
    fun x hx ↦ Walk.support_toPath_subset_support p hx
  have hQ_sub : ∀ x ∈ Q.val.support, x ∈ q.support :=
    fun x hx ↦ Walk.support_toPath_subset_support q hx
  have hQ_not_in_P : ∀ x ∈ Q.val.support, x ∉ P.val.support := fun x hxQ hxP ↦
    Set.disjoint_left.mp hdisj ⟨⟨x, hP_sub x hxP⟩, rfl⟩ ⟨⟨x, hQ_sub x hxQ⟩, rfl⟩
  set m := Function.minimalPeriod M.facePerm d₀
  have hv_inj : ∀ i j, i < m → j < m →
      ((M.facePerm ^ i) d₀).fst = ((M.facePerm ^ j) d₀).fst → i = j := by
    intro i j hi hj heq
    have hsf : M.SameFace ((M.facePerm ^ i) d₀) ((M.facePerm ^ j) d₀) :=
      (Perm.SameCycle.symm ⟨i, by rw [zpow_natCast]⟩).trans ⟨j, by rw [zpow_natCast]⟩
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj
      (by simpa only [Perm.coe_pow] using M.eq_of_sameFace_of_fst_eq h2 hsf heq)
  let cP : Sym2 V → ZMod 2 := fun e ↦
    (if e ∈ P.val.edges then 1 else 0) +
      (if ∃ i ∈ Finset.Ico k₀ k₂,
        e = s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd) then 1 else 0)
  have hcP_vert : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), cP s(d.fst, d.snd)) = 0 := by
    intro v _ _ fd decV
    let dec0 := Classical.decEq V
    rw [finset_sum_filter_congr fd fd decV dec0 v (fun d ↦ cP s(d.fst, d.snd))]
    have hsplit : (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
        (@Finset.univ G.Dart fd), cP s(d.fst, d.snd)) =
        (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
          (@Finset.univ G.Dart fd),
          (if s(d.fst, d.snd) ∈ P.val.edges then (1 : ZMod 2) else 0)) +
        (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
          (@Finset.univ G.Dart fd),
          (if ∃ i ∈ Finset.Ico k₀ k₂,
            s(d.fst, d.snd) = s(((M.facePerm ^ i) d₀).fst, ((M.facePerm ^ i) d₀).snd)
            then (1 : ZMod 2) else 0)) := by
      rw [← Finset.sum_add_distrib]
    rw [hsplit]
    have hw := @walk_vertexSum_zmod2 V dec0 G fd _ _ P.val P.isPath v
    have hf := @face_arc_vertexSum_zmod2 V _ dec0 G fd h2 M d₀ k₀ k₂ (by omega) (by omega) v
    rw [hw, hf]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨R, hR⟩ := dualExact_of_vertexSum_eq_zero h2 M cP hcP_vert
  let f₀ := Quotient.mk (SameCycle.setoid M.facePerm) d₀
  let A : Set V := {v | ∃ i ∈ Finset.Ioo k₀ k₂, ((M.facePerm ^ i) d₀).fst = v}
  let B : Set V := {v | ∃ j ∈ (Finset.Ico 0 k₀ ∪ Finset.Ioo k₂ m), ((M.facePerm ^ j) d₀).fst = v}
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro v ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
    rw [Finset.mem_Ioo] at hi
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo] at hj
    have hij := hv_inj i j (by omega) (by rcases hj with hj | hj <;> omega) heq.symm
    omega
  have hk1_A : ((M.facePerm ^ k₁) d₀).fst ∈ A :=
    ⟨k₁, Finset.mem_Ioo.mpr ⟨hk₀, hk₁⟩, rfl⟩
  have hk3_B : ((M.facePerm ^ k₃) d₀).fst ∈ B :=
    ⟨k₃, Finset.mem_union_right _ (Finset.mem_Ioo.mpr ⟨hk₂, hk₃⟩), rfl⟩
  obtain ⟨a, b, x, hax, r, ha, hb, ha_Q, hx_Q, hr_Q, hr_drop⟩ :=
    exists_minimal_bridge_walk A B Q.val hk1_A hk3_B hdisjAB
  have hr_noA_noP' : ∀ y ∈ r.support, y ∉ A ∧ y ∉ P.val.support := by
    intro y hy
    refine ⟨?_, hQ_not_in_P y (hr_Q y hy)⟩
    by_cases hyb : y = b
    · subst hyb
      exact fun hyA ↦ Set.disjoint_left.mp hdisjAB hyA hb
    · have hy_drop : y ∈ r.support.dropLast := by
        have hdrop := List.dropLast_append_getLast r.support_ne_nil
        have hy_app : y ∈ r.support.dropLast ++ [r.support.getLast r.support_ne_nil] := by
          rwa [hdrop]
        rw [List.mem_append, List.mem_singleton] at hy_app
        rcases hy_app with h | h
        · exact h
        · rw [r.getLast_support] at h
          exact (hyb h).elim
      exact (hr_drop y hy_drop).1
  have hcP_arc_zero : ∀ u : G.Dart, u.fst ∉ A → u.fst ∉ P.val.support →
      cP s(u.fst, u.snd) = 0 := by
    intro u huA huP
    have hnotP : s(u.fst, u.snd) ∉ P.val.edges := fun hm ↦
      huP (P.val.fst_mem_support_of_mem_edges hm)
    have hnot_arc : ¬ ∃ j ∈ Finset.Ico k₀ k₂,
        s(u.fst, u.snd) = s(((M.facePerm ^ j) d₀).fst, ((M.facePerm ^ j) d₀).snd) := by
      rintro ⟨j, hj, heq⟩
      rw [Finset.mem_Ico] at hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · by_cases hjk : j = k₀
        · subst hjk
          exact huP (by rw [h1]; exact P.val.start_mem_support)
        · exact huA ⟨j, Finset.mem_Ioo.mpr ⟨by omega, hj.2⟩, h1.symm⟩
      · have hsnd : ((M.facePerm ^ j) d₀).snd = ((M.facePerm ^ (j + 1)) d₀).fst := by
          rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
        rw [hsnd] at h1
        by_cases hjk : j + 1 = k₂
        · rw [hjk] at h1
          exact huP (by rw [h1]; exact P.val.end_mem_support)
        · exact huA ⟨j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, h1.symm⟩
    simp only [cP, hnotP, hnot_arc, ↓reduceIte, add_zero]
  obtain ⟨j_b, hj_b, rfl⟩ := hb
  have hd_b_face : Quotient.mk (SameCycle.setoid M.facePerm) ((M.facePerm ^ j_b) d₀) = f₀ :=
    Quotient.sound (Perm.SameCycle.symm ⟨j_b, by rw [zpow_natCast]⟩)
  let dax : G.Dart := ⟨(a, x), hax⟩
  have hR_dax_symm : R (Quotient.mk _ dax.symm) = R f₀ := by
    rw [← hd_b_face]
    exact walk_R_const_of_edges_zero M cP R hR r
      (fun y hy d hd ↦ hcP_arc_zero d (by rw [hd]; exact (hr_noA_noP' y hy).1)
        (by rw [hd]; exact (hr_noA_noP' y hy).2))
      dax.symm ((M.facePerm ^ j_b) d₀) rfl rfl
  obtain ⟨i_a, hi_a, rfl⟩ := ha
  rw [Finset.mem_Ioo] at hi_a
  let d_out : G.Dart := (M.facePerm ^ i_a) d₀
  let d_in : G.Dart := (M.facePerm ^ (i_a - 1)) d₀
  have hrot_in : M.rot d_in.symm = d_out := by
    change M.facePerm ((M.facePerm ^ (i_a - 1)) d₀) = (M.facePerm ^ i_a) d₀
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd_out_face : Quotient.mk (SameCycle.setoid M.facePerm) d_out = f₀ :=
    Quotient.sound (Perm.SameCycle.symm ⟨i_a, by rw [zpow_natCast]⟩)
  have ha_noP : d_out.fst ∉ P.val.support := hQ_not_in_P _ ha_Q
  have hx_noA : x ∉ A := (hr_noA_noP' x (Walk.start_mem_support _)).1
  have hx_noP : x ∉ P.val.support := (hr_noA_noP' x (Walk.start_mem_support _)).2
  have hdax_ne_out : dax ≠ d_out := by
    intro h
    have hsnd : x = ((M.facePerm ^ (i_a + 1)) d₀).fst := by
      have h1 : x = ((M.facePerm ^ i_a) d₀).snd := congrArg (fun z : G.Dart ↦ z.snd) h
      rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
      exact h1
    by_cases hik : i_a + 1 = k₂
    · rw [hik] at hsnd
      exact hx_noP (by rw [hsnd]; exact P.val.end_mem_support)
    · exact hx_noA ⟨i_a + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hsnd.symm⟩
  have hdax_ne_in : dax ≠ d_in.symm := by
    intro h
    have hsnd : x = ((M.facePerm ^ (i_a - 1)) d₀).fst := congrArg (fun z : G.Dart ↦ z.snd) h
    by_cases hik : i_a - 1 = k₀
    · rw [hik] at hsnd
      exact hx_noP (by rw [hsnd]; exact P.val.start_mem_support)
    · exact hx_noA ⟨i_a - 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hsnd.symm⟩
  have hcP_d_out : cP s(d_out.fst, d_out.snd) = 1 := by
    have hnotP : s(d_out.fst, d_out.snd) ∉ P.val.edges := fun hm ↦
      ha_noP (P.val.fst_mem_support_of_mem_edges hm)
    have harc : ∃ j ∈ Finset.Ico k₀ k₂,
        s(d_out.fst, d_out.snd) = s(((M.facePerm ^ j) d₀).fst, ((M.facePerm ^ j) d₀).snd) :=
      ⟨i_a, Finset.mem_Ico.mpr ⟨by omega, hi_a.2⟩, rfl⟩
    simp only [cP, hnotP, harc, ↓reduceIte, zero_add]
  have hcP_zero_of_ne : ∀ u : G.Dart, u.fst = d_out.fst → u ≠ d_out → u ≠ d_in.symm →
      cP s(u.fst, u.snd) = 0 := by
    intro u hfst hne1 hne2
    have hnotP : s(u.fst, u.snd) ∉ P.val.edges := fun hm ↦
      ha_noP (by rw [← hfst]; exact P.val.fst_mem_support_of_mem_edges hm)
    have hnot_arc : ¬ ∃ j ∈ Finset.Ico k₀ k₂,
        s(u.fst, u.snd) = s(((M.facePerm ^ j) d₀).fst, ((M.facePerm ^ j) d₀).snd) := by
      rintro ⟨j, hj, heq⟩
      rw [Finset.mem_Ico] at hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have hij := hv_inj j i_a (by omega) (by omega) (h1.symm.trans hfst)
        subst hij
        exact hne1 (Dart.ext _ _ (Prod.ext h1 h2'))
      · have hsnd : ((M.facePerm ^ j) d₀).snd = ((M.facePerm ^ (j + 1)) d₀).fst := by
          rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
        have h1' : u.fst = ((M.facePerm ^ (j + 1)) d₀).fst := h1.trans hsnd
        have hij := hv_inj (j + 1) i_a (by omega) (by omega) (h1'.symm.trans hfst)
        have hj_eq : j = i_a - 1 := by omega
        subst hj_eq
        exact hne2 (Dart.ext _ _ (Prod.ext h1 h2'))
    simp only [cP, hnotP, hnot_arc, ↓reduceIte, add_zero]
  let _ : Finite G.Dart := M.finite_dart
  have hsc_dax : M.rot.SameCycle d_out dax := M.sameCycle_of_fst_eq d_out dax rfl
  set k := Function.minimalPeriod M.rot d_out
  have ht_ex : ∃ t < k, (M.rot ^ t) d_out = dax := by
    have hk_pos : 0 < k :=
      Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d_out)
    obtain ⟨n, hn⟩ := hsc_dax.exists_nat_pow_eq
    refine ⟨n % k, Nat.mod_lt n hk_pos, ?_⟩
    simpa only [Perm.coe_pow] using
      (Function.iterate_mod_minimalPeriod_eq (f := M.rot) (x := d_out) (n := n)).trans hn
  obtain ⟨t, ht_lt, ht_eq⟩ := ht_ex
  have hne_out_in : d_out ≠ d_in.symm := fun heq ↦
    not_sameFace_symm h2 M d_in ⟨(1 : ℤ), by
      rw [zpow_one, M.facePerm_apply, hrot_in, heq]⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_pos : 0 < k :=
      Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d_out)
    have hk1 : Function.minimalPeriod M.rot d_out = 1 := by omega
    have hfix : M.rot d_out = d_out := by
      have hiter := Function.iterate_minimalPeriod (f := M.rot) (x := d_out)
      rwa [hk1, Function.iterate_one] at hiter
    have hd_in_eq : d_in.symm = d_out := by
      apply M.rot.injective
      rw [hrot_in, hfix]
    exact hne_out_in hd_in_eq.symm
  have hd_in_pow : (M.rot ^ (k - 1)) d_out = d_in.symm := by
    apply M.rot.injective
    rw [hrot_in, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.rot) (x := d_out)
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, Perm.coe_one, id_eq] at ht_eq
    exact hdax_ne_out ht_eq.symm
  have ht_lt_km1 : t < k - 1 := by
    by_contra hge
    have htk : t = k - 1 := by omega
    rw [htk, hd_in_pow] at ht_eq
    exact hdax_ne_in ht_eq.symm
  have hrot_step : ∀ u : G.Dart, R (Quotient.mk _ (M.rot u)) =
      R (Quotient.mk _ u) + cP s(u.fst, u.snd) := by
    intro u
    have hface : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot u) =
        Quotient.mk (SameCycle.setoid M.facePerm) u.symm := by
      symm
      apply Quotient.sound
      exact ⟨1, by rw [zpow_one, M.facePerm_apply, Dart.symm_symm]⟩
    have hRu := hR u
    rw [hface]
    calc R (Quotient.mk _ u.symm)
        = (R (Quotient.mk _ u.symm) + R (Quotient.mk _ u)) + R (Quotient.mk _ u) := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = R (Quotient.mk _ u) + cP s(u.fst, u.snd) := by rw [← hRu, add_comm]
  have hpow_R : ∀ s : ℕ, 1 ≤ s → s ≤ t →
      R (Quotient.mk _ ((M.rot ^ s) d_out)) = R f₀ + 1 := by
    intro s hs1 hst
    induction s, hs1 using Nat.le_induction with
    | base =>
      rw [pow_one, hrot_step d_out, hcP_d_out, hd_out_face]
    | succ s _ ih =>
      have hs_le_t : s ≤ t := by omega
      rw [pow_succ', Perm.mul_apply, hrot_step ((M.rot ^ s) d_out), ih hs_le_t]
      have hfst_s : ((M.rot ^ s) d_out).fst = d_out.fst := rot_pow_fst M d_out s
      have hne1 : (M.rot ^ s) d_out ≠ d_out := fun h ↦ by
        have h' : (M.rot ^ s) d_out = (M.rot ^ 0) d_out := by simpa using h
        have h0 := Function.iterate_injOn_Iio_minimalPeriod (by omega : s < k) (by omega : 0 < k)
          (by simpa only [Perm.coe_pow] using h')
        omega
      have hne2 : (M.rot ^ s) d_out ≠ d_in.symm := fun h ↦ by
        rw [← hd_in_pow] at h
        have h' := Function.iterate_injOn_Iio_minimalPeriod
          (by omega : s < k) (by omega : k - 1 < k) (by simpa only [Perm.coe_pow] using h)
        omega
      rw [hcP_zero_of_ne ((M.rot ^ s) d_out) hfst_s hne1 hne2, add_zero]
  have hR_dax : R (Quotient.mk _ dax) = R f₀ + 1 := by
    rw [← ht_eq]
    exact hpow_R t ht_pos le_rfl
  have hR_dax_eq : R (Quotient.mk _ dax.symm) = R (Quotient.mk _ dax) := by
    have hRd := hR dax
    rw [hcP_zero_of_ne dax rfl hdax_ne_out hdax_ne_in] at hRd
    exact CharTwo.add_eq_zero.mp hRd.symm
  rw [hR_dax_eq, hR_dax] at hR_dax_symm
  have h10 : (0 : ZMod 2) = 1 := by
    have h : R f₀ + (R f₀ + 1) = R f₀ + R f₀ := congrArg (fun z ↦ R f₀ + z) hR_dax_symm
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h.symm
  exact absurd h10 (by decide)

/-- Helper showing that the head vertex of `(M.rot ^ i) d₁` lies in `{d₁.fst}ᶜ`. -/
lemma rot_pow_snd_mem_compl {G : SimpleGraph V} (M : PlanarMap G) (d₁ : G.Dart) (i : ℕ) :
    ((M.rot ^ i) d₁).snd ∈ ({d₁.fst}ᶜ : Set V) := by
  rw [Set.mem_compl_iff, Set.mem_singleton_iff, ← rot_pow_fst M d₁ i]
  exact ((M.rot ^ i) d₁).fst_ne_snd.symm

/-- **Degree-`5` Kempe-Chain Tangling Criterion (Lemma `thm:deg5tangling`)**: let `v₀` have degree
`5` in a planar map `M` with neighbors `v₁, v₂, v₃, v₄, v₅` in rotation order around `v₀`
(`(M.rot ^ i) d₁` pointing from `v₀` to `v_{i+1}`). If `P` is a walk in `G - {v₀}` from `v₁` to
`v₃` and `Q` is a walk in `G - {v₀}` from `v₂` to `v₄`, `P` and `Q` must share a vertex. -/
theorem inter_nonempty_of_degree_five_chains [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₁ : G.Dart)
    (hdeg5 : Function.minimalPeriod M.rot d₁ = 5)
    (P : (G.induce ({d₁.fst}ᶜ : Set V)).Walk
      ⟨d₁.snd, d₁.fst_ne_snd.symm⟩
      ⟨((M.rot ^ 2) d₁).snd, rot_pow_snd_mem_compl M d₁ 2⟩)
    (Q : (G.induce ({d₁.fst}ᶜ : Set V)).Walk
      ⟨(M.rot d₁).snd, by simpa using rot_pow_snd_mem_compl M d₁ 1⟩
      ⟨((M.rot ^ 3) d₁).snd, rot_pow_snd_mem_compl M d₁ 3⟩) :
    ∃ x ∈ P.support, x ∈ Q.support := by
  classical
  by_contra hdisj
  push Not at hdisj
  let v₀ := d₁.fst
  let d' : ℕ → G.Dart := fun i ↦ (M.rot ^ i) d₁
  have hd'_fst : ∀ i : ℕ, (d' i).fst = v₀ := fun i ↦ rot_pow_fst M d₁ i
  have hd'_inj : ∀ i j : ℕ, i < 5 → j < 5 → (d' i).snd = (d' j).snd → i = j := by
    intro i j hi hj hsnd
    have heq : (M.rot ^ i) d₁ = (M.rot ^ j) d₁ :=
      Dart.ext _ _ (Prod.ext ((hd'_fst i).trans (hd'_fst j).symm) hsnd)
    have heq' : ((M.rot : G.Dart → G.Dart)^[i]) d₁ = ((M.rot : G.Dart → G.Dart)^[j]) d₁ := by
      simpa only [Perm.coe_pow] using heq
    exact Function.iterate_injOn_Iio_minimalPeriod (f := M.rot) (x := d₁)
      (hdeg5 ▸ hi) (hdeg5 ▸ hj) heq'
  let subHom : (G.induce ({d₁.fst}ᶜ : Set V)) →g G := ⟨Subtype.val, fun h ↦ h⟩
  let P_raw : G.Walk d₁.snd ((M.rot ^ 2) d₁).snd := P.map subHom
  let P0 := P_raw.toPath
  have hP0_sub : ∀ x ∈ P0.val.support, x ∈ P_raw.support :=
    fun x hx ↦ Walk.support_toPath_subset_support P_raw hx
  have hv₀_notin_P_raw : v₀ ∉ P_raw.support := by
    intro hm
    have hm' : v₀ ∈ P.support.map subHom := by rwa [← Walk.support_map]
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hm'
    exact y.2 hy
  have hv₀_notin_P0 : v₀ ∉ P0.val.support := fun hm ↦ hv₀_notin_P_raw (hP0_sub _ hm)
  let cP : Sym2 V → ZMod 2 := fun e ↦
    (if e ∈ P0.val.edges then 1 else 0) +
      (if e = s(v₀, (d' 0).snd) then 1 else 0) +
        (if e = s(v₀, (d' 2).snd) then 1 else 0)
  have hadj0 : G.Adj v₀ (d' 0).snd := by rw [← hd'_fst 0]; exact (d' 0).adj
  have hadj2 : G.Adj v₀ (d' 2).snd := by rw [← hd'_fst 2]; exact (d' 2).adj
  have hcP_vert : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Finite G.Dart := M.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v), cP s(d.fst, d.snd)) = 0 := by
    intro v _ _ fd decV
    let dec0 := Classical.decEq V
    rw [finset_sum_filter_congr fd fd decV dec0 v (fun d ↦ cP s(d.fst, d.snd))]
    have hsplit_cP : (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
        (@Finset.univ G.Dart fd), cP s(d.fst, d.snd)) =
        (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
          (@Finset.univ G.Dart fd),
          (if s(d.fst, d.snd) ∈ P0.val.edges then (1 : ZMod 2) else 0)) +
        ((∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
          (@Finset.univ G.Dart fd),
          (if s(d.fst, d.snd) = s(v₀, (d' 0).snd) then (1 : ZMod 2) else 0)) +
        (∑ d ∈ @Finset.filter G.Dart (fun x ↦ x.fst = v) (fun x ↦ @dec0 x.fst v)
          (@Finset.univ G.Dart fd),
          (if s(d.fst, d.snd) = s(v₀, (d' 2).snd) then (1 : ZMod 2) else 0))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦
        add_assoc (if s(d.fst, d.snd) ∈ P0.val.edges then (1 : ZMod 2) else 0) _ _
    rw [hsplit_cP]
    have hw := @walk_vertexSum_zmod2 V dec0 G fd _ _ P0.val P0.isPath v
    have he0 := @single_edge_vertexSum_zmod2 V dec0 G fd _ _ hadj0 v
    have he2 := @single_edge_vertexSum_zmod2 V dec0 G fd _ _ hadj2 v
    rw [hw, he0, he2]
    have hpair : ((if v = v₀ then (1 : ZMod 2) else 0) + (if v = (d' 0).snd then 1 else 0)) +
        ((if v = v₀ then 1 else 0) + (if v = (d' 2).snd then 1 else 0)) =
        (if v = (d' 0).snd then 1 else 0) + (if v = (d' 2).snd then 1 else 0) := by
      rw [add_assoc, ← add_assoc (if v = (d' 0).snd then (1 : ZMod 2) else 0),
        add_comm (if v = (d' 0).snd then (1 : ZMod 2) else 0),
        add_assoc, ← add_assoc (if v = v₀ then (1 : ZMod 2) else 0),
        CharTwo.add_self_eq_zero, zero_add]
    rw [hpair]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨R, hR⟩ := dualExact_of_vertexSum_eq_zero h2 M cP hcP_vert
  let qQ_raw : G.Walk (M.rot d₁).snd ((M.rot ^ 3) d₁).snd := Q.map subHom
  have hcP_zero_on_Q : ∀ x ∈ qQ_raw.support, ∀ d : G.Dart, d.fst = x → cP s(d.fst, d.snd) = 0 := by
    intro x hx d hd
    have hx' : x ∈ Q.support.map subHom := by rwa [← Walk.support_map]
    obtain ⟨y, hyQ, rfl⟩ := List.mem_map.mp hx'
    have hd' : d.fst = y.1 := hd
    have hy_ne_v0 : y.1 ≠ v₀ := y.2
    have hy_notin_P_raw : y.1 ∉ P_raw.support := by
      intro hm
      have hm' : y.1 ∈ P.support.map subHom := by rwa [← Walk.support_map]
      obtain ⟨z, hzP, hzx⟩ := List.mem_map.mp hm'
      have hzy : z = y := Subtype.ext hzx
      exact hdisj y (hzy ▸ hzP) hyQ
    have hy_notin_P0 : y.1 ∉ P0.val.support := fun hm ↦ hy_notin_P_raw (hP0_sub _ hm)
    have hnot_P0 : s(d.fst, d.snd) ∉ P0.val.edges := fun hm ↦
      hy_notin_P0 (by rw [← hd']; exact P0.val.fst_mem_support_of_mem_edges hm)
    have hnot_e1 : s(d.fst, d.snd) ≠ s(v₀, (d' 0).snd) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy_ne_v0 (hd'.symm.trans h1)
      · exact hy_notin_P0 (by rw [← hd', h1]; exact P0.val.start_mem_support)
    have hnot_e2 : s(d.fst, d.snd) ≠ s(v₀, (d' 2).snd) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hy_ne_v0 (hd'.symm.trans h1)
      · exact hy_notin_P0 (by rw [← hd', h1]; exact P0.val.end_mem_support)
    dsimp only [cP]
    simp only [hnot_P0, hnot_e1, hnot_e2, ↓reduceIte, add_zero]
  have hQ_const := walk_R_const_of_edges_zero M cP R hR qQ_raw hcP_zero_on_Q
    (M.rot d₁).symm (d' 3).symm rfl rfl
  have hcP_d : ∀ i : ℕ, i < 5 → cP s((d' i).fst, (d' i).snd) =
      (if i = 0 ∨ i = 2 then 1 else 0) := by
    intro i hi
    have hnot_P0 : s((d' i).fst, (d' i).snd) ∉ P0.val.edges := fun hm ↦
      hv₀_notin_P0 (by rw [← hd'_fst i]; exact P0.val.fst_mem_support_of_mem_edges hm)
    have heq_edge : ∀ j : ℕ, j < 5 →
        (s((d' i).fst, (d' i).snd) = s(v₀, (d' j).snd) ↔ i = j) := by
      intro j hj
      rw [hd'_fst i]
      constructor
      · intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨_, h2'⟩ | ⟨_, h2'⟩
        · exact hd'_inj i j hi hj h2'
        · exact ((d' i).fst_ne_snd ((hd'_fst i).trans h2'.symm)).elim
      · rintro rfl; rfl
    dsimp only [cP]
    simp only [hnot_P0, ↓reduceIte, zero_add]
    rw [if_congr (heq_edge 0 (by decide)) rfl rfl,
      if_congr (heq_edge 2 (by decide)) rfl rfl]
    rcases i with _ | _ | _ | _ | _ | i
    · decide
    · decide
    · decide
    · decide
    · decide
    · omega
  have hstep_rot : ∀ i : ℕ, i < 5 →
      R (Quotient.mk _ (d' (i + 1))) = R (Quotient.mk _ (d' i)) +
        (if i = 0 ∨ i = 2 then 1 else 0) := by
    intro i hi
    have hrot_face : Quotient.mk (SameCycle.setoid M.facePerm) (d' (i + 1)) =
        Quotient.mk (SameCycle.setoid M.facePerm) (d' i).symm := by
      symm
      apply Quotient.sound
      exact ⟨1, by
        rw [zpow_one, M.facePerm_apply, Dart.symm_symm]
        change M.rot ((M.rot ^ i) d₁) = (M.rot ^ (i + 1)) d₁
        rw [pow_succ', Perm.mul_apply]⟩
    have hRi := hR (d' i)
    rw [hcP_d i hi] at hRi
    rw [hrot_face]
    calc R (Quotient.mk _ (d' i).symm)
        = (R (Quotient.mk _ (d' i).symm) + R (Quotient.mk _ (d' i))) +
            R (Quotient.mk _ (d' i)) := by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = R (Quotient.mk _ (d' i)) + (if i = 0 ∨ i = 2 then 1 else 0) := by
            rw [← hRi, add_comm]
  have hR1 : R (Quotient.mk _ (d' 1)) = R (Quotient.mk _ (d' 0)) + 1 := by
    simpa using hstep_rot 0 (by decide)
  have hR2 : R (Quotient.mk _ (d' 2)) = R (Quotient.mk _ (d' 0)) + 1 := by
    have h := hstep_rot 1 (by decide)
    simpa [hR1] using h
  have hR3 : R (Quotient.mk _ (d' 3)) = R (Quotient.mk _ (d' 0)) := by
    have h := hstep_rot 2 (by decide)
    rw [hR2] at h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h
  have hR4 : R (Quotient.mk _ (d' 4)) = R (Quotient.mk _ (d' 0)) := by
    have h := hstep_rot 3 (by decide)
    rw [hR3] at h
    simpa using h
  have hsymm1 : Quotient.mk (SameCycle.setoid M.facePerm) (M.rot d₁).symm =
      Quotient.mk (SameCycle.setoid M.facePerm) (d' 2) :=
    Quotient.sound ⟨1, by
      rw [zpow_one, M.facePerm_apply, Dart.symm_symm]
      change M.rot (M.rot d₁) = (M.rot ^ 2) d₁
      rw [pow_succ', pow_one, Perm.mul_apply]⟩
  have hsymm3 : Quotient.mk (SameCycle.setoid M.facePerm) (d' 3).symm =
      Quotient.mk (SameCycle.setoid M.facePerm) (d' 4) :=
    Quotient.sound ⟨1, by
      rw [zpow_one, M.facePerm_apply, Dart.symm_symm]
      change M.rot ((M.rot ^ 3) d₁) = (M.rot ^ 4) d₁
      rw [← Perm.mul_apply, ← pow_succ']⟩
  rw [hsymm1, hsymm3, hR2, hR4] at hQ_const
  have h10 : (0 : ZMod 2) = 1 := by
    have h : R (Quotient.mk _ (d' 0)) + (R (Quotient.mk _ (d' 0)) + 1) =
        R (Quotient.mk _ (d' 0)) + R (Quotient.mk _ (d' 0)) :=
      congrArg (fun x ↦ R (Quotient.mk _ (d' 0)) + x) hQ_const
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h.symm
  exact absurd h10 (by decide)

end TopologicalApplications

end Papers.arxiv_2309_09999

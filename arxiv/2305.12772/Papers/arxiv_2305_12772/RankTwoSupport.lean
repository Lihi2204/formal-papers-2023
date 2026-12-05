module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12772.RankTwoCycle

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartiteness of `G₃[X]` and All-Vertex `12`-Bichromatic Support for `r = 2`

Bipartite reduction of $G_3[X]$ and proof that $X = V$ in Section 2.3 (`r = 2`) of
`arXiv:2305.12772`, proved under standard Lean axioms:

1. **Bipartiteness of $G_3[X]$ (`isBipartite_induce_two_support_two`)**: combining the
   shortest-odd-cycle neighbourhood bounds from `RankTwoCycle.lean` according to whether
   $\delta(G_3) \ge |V|/4$ or $\delta(G_3) < |V|/4$ rules out odd cycles of length $\ge 7$ and
   length $5$ in $G_3[X]$, where $X = (G_1 \cap G_2).\mathrm{support}$.
2. **All-vertex $12$-bichromatic support (`support_inf_zero_one_eq_univ_two`)**: applying
   Andrásfai–Erdős–Sós when $X = \emptyset$
   (`isBipartite_one_of_support_inf_zero_one_eq_empty_two`) to obtain $X \ne \emptyset$
   (`support_inf_zero_one_nonempty_two`), and ruling out vertices adjacent in `G 0` or `G 1`
   to all three of $A$, $B$, $Xᶜ$ for a bipartition $X = A \sqcup B$ of $G_3[X]$
   (`not_adj_all_three_bipartition_compl_two`), shows $X = V$, so $G_3$ is bipartite
   (`isBipartite_two_two`).

## Main declarations

* `Papers.arxiv_2305_12772.isBipartite_induce_two_support_two`
* `Papers.arxiv_2305_12772.isCompl_bipartition_cards`
* `Papers.arxiv_2305_12772.exists_isCompl_isBipartiteWith`
* `Papers.arxiv_2305_12772.isBipartite_one_of_support_inf_zero_one_eq_empty_two`
* `Papers.arxiv_2305_12772.support_inf_zero_one_nonempty_two`
* `Papers.arxiv_2305_12772.not_adj_all_three_bipartition_compl_two`
* `Papers.arxiv_2305_12772.support_inf_zero_one_eq_univ_two`
* `Papers.arxiv_2305_12772.isBipartite_two_two`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.3, lines 965–1119):
  - Lemma : `isBipartite_induce_two_support_two`.
  - Lemma :
    `isBipartite_one_of_support_inf_zero_one_eq_empty_two`.
  - Lemma :
    `support_inf_zero_one_eq_univ_two`, with subclaims
    (`support_inf_zero_one_nonempty_two`) and

    (`not_adj_all_three_bipartition_compl_two`), yielding `isBipartite_two_two`.

## Formalization Notes

* Minor typographical slip in `main.tex` (line 985, not affecting any theorem or claim
  statement): writes $|N_{G_2}(x_i) \cup N_{G_2}(x_{i+2})|$ on the subtracted term of
  $|N_{G_2}(x_{i-2}) \cap N_{G_2}(x_i)|$, where $|N_{G_2}(x_{i-2}) \cup N_{G_2}(x_i)|$ (the
  other good pair containing $i$) is used.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Bipartiteness of `G₃[X]` -/

/-- Under the $r = 2$ counterexample hypotheses, `(G 2).induce X` (`G₃[X]` where
`X = (G 0 ⊓ G 1).support`) is bipartite. -/
theorem isBipartite_induce_two_support_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    ((G 2).induce (G 0 ⊓ G 1).support).IsBipartite := by
  classical
  by_contra hnbip
  let H := (G 2).induce (G 0 ⊓ G 1).support
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hN_pos : (0 : ℝ) < Fintype.card V := by
    have := two_le_card_of_minDegree_pos (G 2) h3_pos; positivity
  obtain ⟨a₀, w, hcyc, _, hm_eq⟩ := H.exists_oddGirth_eq_length hnbip
  set m := H.oddGirth with hm_def
  have htri : H.CliqueFree 3 := cliqueFree_three_induce_two_support_two G hG h1 h3_pos h32 h23
  have h5 : 5 ≤ m := ENat.natCast_le_natCast.mp
    (H.natCast_oddGirth_eq_eoddGirth hnbip ▸ H.cliqueFree_three_iff_five_le_eoddGirth.mp htri)
  have hodd : Odd m := H.odd_oddGirth hnbip
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hlen : w.length = m := hm_eq.symm
  let c : ZMod m → (G 0 ⊓ G 1).support := fun i ↦ w.getVert i.val
  have hc_inj : Function.Injective c := fun i j hij ↦ ZMod.val_injective m <|
    hcyc.getVert_injOn' (Nat.le_sub_one_of_lt (lt_of_lt_of_eq i.val_lt hlen.symm))
      (Nat.le_sub_one_of_lt (lt_of_lt_of_eq j.val_lt hlen.symm)) hij
  have hc_adj : ∀ i : ZMod m, (G 2).Adj (c i).1 (c (i + 1)).1 := fun i ↦ by
    have hi_lt : i.val < w.length := by rw [hlen]; exact i.val_lt
    by_cases hlast : i.val + 1 < m
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlast]
      exact (by simpa [c, hval] using w.adj_getVert_succ hi_lt : H.Adj (c i) (c (i + 1)))
    · have hval_eq : i.val + 1 = m := by have := i.val_lt; omega
      have hi1_zero : i + 1 = 0 := ZMod.val_injective m
        (by rw [ZMod.val_add, ZMod.val_one, hval_eq, Nat.mod_self, ZMod.val_zero])
      have hwm : w.getVert m = w.getVert 0 := by rw [← hlen, w.getVert_length, Walk.getVert_zero]
      have hadj_end : H.Adj (w.getVert i.val) (w.getVert 0) := by
        have hstep := w.adj_getVert_succ hi_lt; rwa [hval_eq, hwm] at hstep
      exact (by simpa [c, hi1_zero] using hadj_end : H.Adj (c i) (c (i + 1)))
  obtain ⟨_, _, hdist⟩ :=
    oddGirth_cycle_props_two G hG h1 h3_pos h32 h23 hnbip hm_def c hc_adj
  let C : Finset V := Finset.univ.image (fun i : ZMod m ↦ (c i).1)
  have hC_card : #C = m := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ hc_inj (Subtype.ext h)), card_univ,
      ZMod.card]
  by_cases hdeg3 : (Fintype.card V : ℝ) / 4 ≤ (G 2).minDegree
  · have hclaim1 := fun v ↦
      card_cycle_neighbors_one_le_two_of_minDegree_ge_quarter_two G hG h1 h3_pos h32 h23 hnbip
        hm_def c hc_inj hc_adj hdeg3 v
    have hm_deg_le : m * (G 1).minDegree ≤ 2 * Fintype.card V := by
      calc m * (G 1).minDegree ≤ ∑ x ∈ C, (G 1).degree x :=
            hC_card ▸ sum_degree_ge_card_mul (G 1) C
        _ = ∑ v : V, #((G 1).neighborFinset v ∩ C) := (sum_card_inter_eq_sum_degree (G 1) C).symm
        _ ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ (hclaim1 v).1
        _ = 2 * Fintype.card V := by simp [mul_comm]
    have hm_lt6 : m < 6 := by
      by_contra hm_ge6
      have hmul_le : ((m * (G 1).minDegree : ℕ) : ℝ) ≤ (2 * Fintype.card V : ℕ) := by
        exact_mod_cast hm_deg_le
      have : (6 : ℝ) ≤ m := by exact_mod_cast not_lt.mp hm_ge6
      push_cast at hmul_le; nlinarith
    have hm5 : m = 5 := by omega
    let e : ZMod 5 → ZMod m := zmodFiveCast
    obtain ⟨he_inj, he_add, he_one, he_two⟩ := zmodFiveCast_props hm5
    let x : ZMod 5 → V := fun i ↦ (c (e i)).1
    let good : ZMod 5 → Prop := fun i ↦
      (#((G 1).neighborFinset (x i) ∪ (G 1).neighborFinset (x (i + 2))) : ℝ) <
        (Fintype.card V : ℝ) / 2
    have hnot_both_good : ∀ i : ZMod 5, ¬ (good (i - 2) ∧ good i) := by
      rintro i ⟨hgm, hgp⟩
      dsimp [good] at hgm hgp; rw [show (i - 2) + 2 = i by ring] at hgm
      have hie_m := Finset.card_union_add_card_inter
        ((G 1).neighborFinset (x (i - 2))) ((G 1).neighborFinset (x i))
      have hie_p := Finset.card_union_add_card_inter
        ((G 1).neighborFinset (x i)) ((G 1).neighborFinset (x (i + 2)))
      simp only [SimpleGraph.card_neighborFinset_eq_degree] at hie_m hie_p
      have hnot_disj : ¬ Disjoint ((G 1).neighborFinset (x (i - 2)) ∩ (G 1).neighborFinset (x i))
          ((G 1).neighborFinset (x i) ∩ (G 1).neighborFinset (x (i + 2))) := fun hdisj ↦ by
        have hle_c := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_right : (G 1).neighborFinset (x (i - 2)) ∩
            (G 1).neighborFinset (x i) ⊆ (G 1).neighborFinset (x i))
          (Finset.inter_subset_left : (G 1).neighborFinset (x i) ∩
            (G 1).neighborFinset (x (i + 2)) ⊆ (G 1).neighborFinset (x i)))
        rw [Finset.card_union_of_disjoint hdisj,
          SimpleGraph.card_neighborFinset_eq_degree] at hle_c
        have : ((G 1).minDegree : ℝ) ≤ (G 1).degree (x (i - 2)) := by
          exact_mod_cast (G 1).minDegree_le_degree _
        have : ((G 1).minDegree : ℝ) ≤ (G 1).degree (x i) := by
          exact_mod_cast (G 1).minDegree_le_degree _
        have : ((G 1).minDegree : ℝ) ≤ (G 1).degree (x (i + 2)) := by
          exact_mod_cast (G 1).minDegree_le_degree _
        have hc1 : ((#((G 1).neighborFinset (x (i - 2)) ∪ (G 1).neighborFinset (x i)) +
            #((G 1).neighborFinset (x (i - 2)) ∩ (G 1).neighborFinset (x i)) : ℕ) : ℝ) =
            ((G 1).degree (x (i - 2)) + (G 1).degree (x i) : ℕ) := by exact_mod_cast hie_m
        have hc2 : ((#((G 1).neighborFinset (x i) ∪ (G 1).neighborFinset (x (i + 2))) +
            #((G 1).neighborFinset (x i) ∩ (G 1).neighborFinset (x (i + 2))) : ℕ) : ℝ) =
            ((G 1).degree (x i) + (G 1).degree (x (i + 2)) : ℕ) := by exact_mod_cast hie_p
        have hlr : ((#((G 1).neighborFinset (x (i - 2)) ∩ (G 1).neighborFinset (x i)) +
            #((G 1).neighborFinset (x i) ∩ (G 1).neighborFinset (x (i + 2))) : ℕ) : ℝ) ≤
            (G 1).degree (x i) := by exact_mod_cast hle_c
        push_cast at hc1 hc2 hlr; linarith
      obtain ⟨z, hz⟩ := Finset.not_disjoint_iff.mp hnot_disj
      have hzm : (G 1).Adj z (x (i - 2)) :=
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz.1).1).symm
      have hz0 : (G 1).Adj z (x i) := ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz.1).2).symm
      have hzp : (G 1).Adj z (x (i + 2)) :=
        ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz.2).2).symm
      have h3_sub : ({e (i - 2), e i, e (i + 2)} : Finset (ZMod m)) ⊆
          Finset.univ.filter (fun k : ZMod m ↦ (G 1).Adj z (c k).1) := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact mem_filter.mpr ⟨mem_univ _, hzm⟩
        · rcases Finset.mem_insert.mp hk' with rfl | hk''
          · exact mem_filter.mpr ⟨mem_univ _, hz0⟩
          · rw [mem_singleton.mp hk'']; exact mem_filter.mpr ⟨mem_univ _, hzp⟩
      have hne1 : e (i - 2) ≠ e i := he_inj.ne fun h ↦ by
        have h0 := (by ring : (-2 : ZMod 5) = (i - 2) - i).trans (sub_eq_zero.mpr h)
        revert h0; decide
      have hne2 : e (i - 2) ≠ e (i + 2) := he_inj.ne fun h ↦ by
        have h0 := (by ring : (-4 : ZMod 5) = (i - 2) - (i + 2)).trans (sub_eq_zero.mpr h)
        revert h0; decide
      have hne3 : e i ≠ e (i + 2) := he_inj.ne fun h ↦ by
        have h0 := (by ring : (-2 : ZMod 5) = i - (i + 2)).trans (sub_eq_zero.mpr h)
        revert h0; decide
      have hc3 : #({e (i - 2), e i, e (i + 2)} : Finset (ZMod m)) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      have hle2 := (hclaim1 z).1
      rw [card_inter_image_cycle_eq_filter (G 1) c hc_inj z] at hle2
      have hge3 := hc3 ▸ Finset.card_le_card h3_sub
      omega
    have hex_bad : ∃ i₀ : ZMod 5, ¬ good (i₀ - 2) ∧ ¬ good i₀ := by
      by_contra hall_or; push Not at hall_or
      have hb0 := hnot_both_good 0; have hb1 := hnot_both_good 1; have hb2 := hnot_both_good 2
      have hb3 := hnot_both_good 3; have hb4 := hnot_both_good 4
      have ha0 := hall_or 0; have ha1 := hall_or 1; have ha2 := hall_or 2
      have ha3 := hall_or 3; have ha4 := hall_or 4
      rw [show (0 - 2 : ZMod 5) = 3 by decide] at ha0 hb0
      rw [show (1 - 2 : ZMod 5) = 4 by decide] at ha1 hb1
      rw [show (2 - 2 : ZMod 5) = 0 by decide] at ha2 hb2
      rw [show (3 - 2 : ZMod 5) = 1 by decide] at ha3 hb3
      rw [show (4 - 2 : ZMod 5) = 2 by decide] at ha4 hb4
      by_cases g0 : good 0
      · exact hb0 ⟨ha3 (fun g1 ↦ hb1 ⟨ha4 (fun g2 ↦ hb2 ⟨g0, g2⟩), g1⟩), g0⟩
      · exact g0 (ha0 (fun g3 ↦ hb3 ⟨ha1 (fun g4 ↦ hb4 ⟨ha2 g0, g4⟩), g3⟩))
    obtain ⟨i₀, hng_m, hng_p⟩ := hex_bad
    have hdisj_2 : ∀ j : ZMod 5, j ≠ i₀ →
        Disjoint ((G 2).neighborFinset (x i₀)) ((G 2).neighborFinset (x j)) := fun j hj ↦
      Finset.disjoint_left.mpr fun z hzi hzj ↦ by
        rw [mem_neighborFinset] at hzi hzj
        have hge_union : (Fintype.card V : ℝ) / 2 ≤
            #((G 1).neighborFinset (x i₀) ∪ (G 1).neighborFinset (x j)) := by
          rcases hdist z (he_inj.ne hj.symm) hzi.symm hzj.symm with heq1 | heq2
          · have hj0 : j = i₀ + 2 := he_inj (by rw [he_add, he_two]; exact heq1)
            rw [hj0]; exact not_lt.mp hng_p
          · have hj2 : j + 2 = i₀ := he_inj (by rw [he_add, he_two]; exact heq2.symm)
            rw [show j = i₀ - 2 by rw [← hj2]; ring, Finset.union_comm]
            have hng : (Fintype.card V : ℝ) / 2 ≤ #((G 1).neighborFinset (x (i₀ - 2)) ∪
                (G 1).neighborFinset (x ((i₀ - 2) + 2))) := not_lt.mp hng_m
            rwa [show (i₀ - 2) + 2 = i₀ by ring] at hng
        have hd_z : Disjoint ((G 0).neighborFinset z)
            ((G 1).neighborFinset (x i₀) ∪ (G 1).neighborFinset (x j)) :=
          Finset.disjoint_union_right.mpr
            ⟨hG.disjoint_neighborFinset₀₁ hzi.symm, hG.disjoint_neighborFinset₀₁ hzj.symm⟩
        have hle_u := Finset.card_le_univ
          ((G 0).neighborFinset z ∪ ((G 1).neighborFinset (x i₀) ∪ (G 1).neighborFinset (x j)))
        rw [Finset.card_union_of_disjoint hd_z,
          SimpleGraph.card_neighborFinset_eq_degree] at hle_u
        have : ((G 0).minDegree : ℝ) ≤ (G 0).degree z := by
          exact_mod_cast (G 0).minDegree_le_degree z
        have hle_r : (((G 0).degree z +
            #((G 1).neighborFinset (x i₀) ∪ (G 1).neighborFinset (x j)) : ℕ) : ℝ) ≤
            Fintype.card V := by exact_mod_cast hle_u
        push_cast at hle_r; linarith
    have hdisj_1 : ∀ j : ZMod 5, j ≠ i₀ →
        Disjoint ((G 1).neighborFinset (x i₀)) ((G 1).neighborFinset (x j)) := fun j hj ↦
      Finset.disjoint_left.mpr fun z hzi hzj ↦ by
        rw [mem_neighborFinset] at hzi hzj
        have := sum_three_deg_le_card_r (hG.disjoint_neighborFinset₀₂ hzi.symm)
          (hG.disjoint_neighborFinset₀₂ hzj.symm) (hdisj_2 j hj)
        linarith
    have hd12_adj : Disjoint ((G 1).neighborFinset (x (i₀ + 1)))
        ((G 1).neighborFinset (x (i₀ + 2))) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rw [mem_neighborFinset] at hz1 hz2
        have he_succ : e (i₀ + 2) = e (i₀ + 1) + 1 := by
          dsimp [e]; rw [show i₀ + 2 = (i₀ + 1) + 1 by ring, he_add, he_one]
        exact (hclaim1 z).2 (e (i₀ + 1)) ⟨hz1.symm, he_succ ▸ hz2.symm⟩
    have hne_01 : i₀ + 1 ≠ i₀ := fun h ↦ by
      have h0 := (by ring : (1 : ZMod 5) = (i₀ + 1) - i₀).trans (sub_eq_zero.mpr h)
      revert h0; decide
    have hne_02 : i₀ + 2 ≠ i₀ := fun h ↦ by
      have h0 := (by ring : (2 : ZMod 5) = (i₀ + 2) - i₀).trans (sub_eq_zero.mpr h)
      revert h0; decide
    have := sum_three_deg_le_card_r (hdisj_1 (i₀ + 1) hne_01) (hdisj_1 (i₀ + 2) hne_02) hd12_adj
    linarith
  · push Not at hdeg3
    have hd2_512 : 5 * (Fintype.card V : ℝ) / 12 < (G 1).minDegree := by linarith
    have hm_lt7 : m < 7 := by
      by_contra hm_ge7; push Not at hm_ge7
      let A : Finset V := Finset.univ.filter fun v : V ↦ 0 < #((G 1).neighborFinset v ∩ C)
      have hA_ge : m * (G 1).minDegree ≤ 4 * #A := by
        have hpt : ∀ v : V, #((G 1).neighborFinset v ∩ C) ≤
            4 * (if 0 < #((G 1).neighborFinset v ∩ C) then 1 else 0) := fun v ↦ by
          by_cases hv : 0 < #((G 1).neighborFinset v ∩ C)
          · simp only [hv, ite_true, mul_one]
            exact card_cycle_neighbors_one_le_four_of_seven_le_two G hG h1 h3_pos h32 h23 hnbip
              hm_def hm_ge7 c hc_inj hc_adj v
          · simp only [hv, ite_false, mul_zero]; omega
        calc m * (G 1).minDegree ≤ ∑ x ∈ C, (G 1).degree x :=
              hC_card ▸ sum_degree_ge_card_mul (G 1) C
          _ = ∑ v : V, #((G 1).neighborFinset v ∩ C) :=
              (sum_card_inter_eq_sum_degree (G 1) C).symm
          _ ≤ ∑ v : V, 4 * (if 0 < #((G 1).neighborFinset v ∩ C) then 1 else 0) :=
              Finset.sum_le_sum fun v _ ↦ hpt v
          _ = 4 * #A := by rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.card_eq_sum_ones]
      have hsum01_le : m * ((G 0).minDegree + (G 1).minDegree) + #A ≤ m * Fintype.card V := by
        have hpt : ∀ v : V, #((G 0).neighborFinset v ∩ C) + #((G 1).neighborFinset v ∩ C) +
            (if 0 < #((G 1).neighborFinset v ∩ C) then 1 else 0) ≤ m := fun v ↦ by
          obtain ⟨hle_v, hlt_v⟩ := card_cycle_neighbors_zero_add_one_le_two G hG h1 h3_pos h32 h23
            hnbip hm_def hm_ge7 c hc_inj hc_adj v
          by_cases hv : 0 < #((G 1).neighborFinset v ∩ C)
          · have hlt' : #((G 0).neighborFinset v ∩ C) + #((G 1).neighborFinset v ∩ C) < m :=
              hlt_v hv
            simp only [hv, ite_true]; omega
          · simp only [hv, ite_false, add_zero]; exact hle_v
        have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_inter_eq_sum_degree,
          sum_card_inter_eq_sum_degree, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ m] at hsum_all
        have := hC_card ▸ sum_degree_ge_card_mul (G 0) C
        have := hC_card ▸ sum_degree_ge_card_mul (G 1) C
        change _ + _ + #A ≤ _ at hsum_all; nlinarith
      have hcomb_r : (m : ℝ) * (4 * ((G 0).minDegree : ℝ) + 5 * ((G 1).minDegree : ℝ)) ≤
          4 * (m : ℝ) * Fintype.card V := by
        exact_mod_cast (by nlinarith : m * (4 * (G 0).minDegree + 5 * (G 1).minDegree) ≤
          4 * m * Fintype.card V)
      have : (0 : ℝ) < m := by positivity
      nlinarith
    have hm5 : m = 5 := by obtain ⟨k, hk⟩ := hodd; omega
    let B : Finset V := Finset.univ.filter fun v : V ↦
      ∃ i : ZMod m, (G 0).Adj v (c i).1 ∧ (G 1).Adj v (c i).1
    have hmemB : ∀ v : V,
        v ∈ B ↔ ∃ i : ZMod m, (G 0).Adj v (c i).1 ∧ (G 1).Adj v (c i).1 := by
      intro v; simp [B]
    have hB_sum : (∑ v : V, if v ∈ B then 1 else 0) = #B := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.card_eq_sum_ones]
    let _ : DecidableRel (G 0 ⊓ G 1).Adj := Classical.decRel _
    have hsum_deg_le : ∑ x ∈ C, (G 0 ⊓ G 1).degree x ≤ 2 * #B := by
      have hpt : ∀ v : V, #((G 0 ⊓ G 1).neighborFinset v ∩ C) ≤ 2 * (if v ∈ B then 1 else 0) :=
        fun v ↦ by
        rw [card_inter_image_cycle_eq_filter (G 0 ⊓ G 1) c hc_inj v]
        by_cases hv : v ∈ B
        · simp only [hv, ite_true, mul_one]
          let S : Finset (ZMod m) :=
            Finset.univ.filter fun i : ZMod m ↦ (G 0 ⊓ G 1).Adj v (c i).1
          change #S ≤ 2
          have hpair_le1 : ∀ i : ZMod m,
              (if i ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0) ≤ 1 := fun i ↦ by
            by_cases hi : i ∈ S <;> by_cases hi1 : i + 1 ∈ S
            · exact (hG.not_adj₂ (mem_filter.mp hi).2.1.symm
                (mem_filter.mp hi1).2.2 (hc_adj i)).elim
            all_goals simp [hi, hi1]
          have hsum_le5 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpair_le1 i
          rw [Finset.sum_add_distrib] at hsum_le5
          have hs1 : (∑ i : ZMod m, if i ∈ S then 1 else 0) = #S := by
            rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.card_eq_sum_ones]
          have hs2 : (∑ i : ZMod m, if i + 1 ∈ S then 1 else 0) = #S :=
            (Fintype.sum_equiv (Equiv.addRight (1 : ZMod m))
              (fun i ↦ if i + 1 ∈ S then 1 else 0)
              (fun i ↦ if i ∈ S then 1 else 0) fun _ ↦ rfl).trans hs1
          rw [hs1, hs2, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
            at hsum_le5
          omega
        · simp only [hv, ite_false, mul_zero, nonpos_iff_eq_zero, Finset.card_eq_zero]
          ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact fun h ↦ hv ((hmemB v).mpr ⟨i, h⟩)
      calc ∑ x ∈ C, (G 0 ⊓ G 1).degree x
          = ∑ v : V, #((G 0 ⊓ G 1).neighborFinset v ∩ C) :=
            (sum_card_inter_eq_sum_degree (G 0 ⊓ G 1) C).symm
        _ ≤ ∑ v : V, 2 * (if v ∈ B then 1 else 0) := Finset.sum_le_sum fun v _ ↦ hpt v
        _ = 2 * #B := by rw [← Finset.mul_sum, hB_sum]
    have hB_gt : 5 * (Fintype.card V : ℝ) / 12 < #B := by
      have hi_gt : ∀ i : ZMod m, (Fintype.card V : ℝ) / 6 < ((G 0 ⊓ G 1).degree (c i).1 : ℝ) :=
        fun i ↦ degree_inf_zero_one_gt_div_six_two G hG h1 h23 (c i).2
      have hsum_eq : ∑ x ∈ C, ((G 0 ⊓ G 1).degree x : ℝ) =
          ∑ i : ZMod m, ((G 0 ⊓ G 1).degree (c i).1 : ℝ) :=
        Finset.sum_image (fun i _ j _ h ↦ hc_inj (Subtype.ext h))
      have hlt :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod m)) fun i _ ↦ hi_gt i
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        show (m : ℝ) = 5 by exact_mod_cast hm5, ← hsum_eq] at hlt
      have h2B_r : (∑ x ∈ C, ((G 0 ⊓ G 1).degree x : ℝ)) ≤ 2 * #B := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_deg_le
      linarith
    have hsum01_B : 5 * ((G 0).minDegree + (G 1).minDegree) + #B ≤ 5 * Fintype.card V := by
      have hpt : ∀ v : V, #((G 0).neighborFinset v ∩ C) + #((G 1).neighborFinset v ∩ C) +
          (if v ∈ B then 1 else 0) ≤ 5 := fun v ↦ by
        obtain ⟨hbich, hle_m, _⟩ :=
          gallai_cycle_zero_add_one_bounds G hG h5 hodd (fun i ↦ (c i).1) hc_adj v
        rw [card_inter_image_cycle_eq_filter (G 0) c hc_inj v,
          card_inter_image_cycle_eq_filter (G 1) c hc_inj v]
        by_cases hv : v ∈ B
        · have := hbich ((hmemB v).mp hv); simp only [hv, ite_true]; omega
        · simp only [hv, ite_false, add_zero]; omega
      have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_inter_eq_sum_degree,
        sum_card_inter_eq_sum_degree, hB_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm _ 5] at hsum_all
      have h0_le : 5 * (G 0).minDegree ≤ ∑ x ∈ C, (G 0).degree x :=
        (hm5 ▸ hC_card) ▸ sum_degree_ge_card_mul (G 0) C
      have h1_le : 5 * (G 1).minDegree ≤ ∑ x ∈ C, (G 1).degree x :=
        (hm5 ▸ hC_card) ▸ sum_degree_ge_card_mul (G 1) C
      omega
    have hsum01_r : ((5 * ((G 0).minDegree + (G 1).minDegree) + #B : ℕ) : ℝ) ≤
        5 * Fintype.card V := by exact_mod_cast hsum01_B
    push_cast at hsum01_r; linarith

/-! ### 2. All-Vertex `12`-Bichromatic Support -/

/-- A complementary pair of sets `A` and `B` in a finite type `W` covers every element and has
total cardinality `Fintype.card W`. -/
lemma isCompl_bipartition_cards {W : Type*} [Fintype W] {A B : Set W}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hcompl : IsCompl A B) :
    (∀ x : W, x ∈ A ∨ x ∈ B) ∧ #A.toFinset + #B.toFinset = Fintype.card W := by
  classical
  have huniv : A ∪ B = Set.univ := codisjoint_iff.mp hcompl.codisjoint
  have hmem : ∀ x : W, x ∈ A ∨ x ∈ B := fun x ↦ Set.eq_univ_iff_forall.mp huniv x
  have hd : Disjoint A.toFinset B.toFinset := Set.disjoint_toFinset.mpr hcompl.disjoint
  have hu : A.toFinset ∪ B.toFinset = Finset.univ := by
    ext x; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]; exact hmem x
  exact ⟨hmem, by rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]⟩

/-- Any bipartite finite simple graph admits a complementary bipartition `A, B` with
`#B.toFinset ≤ #A.toFinset`. -/
lemma exists_isCompl_isBipartiteWith {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) :
    ∃ A B : Set W, IsCompl A B ∧ H.IsBipartiteWith A B ∧
      ∀ [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)], #B.toFinset ≤ #A.toFinset := by
  classical
  obtain ⟨s, t, hst⟩ := H.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let A₀ : Set W := s ∪ (s ∪ t)ᶜ
  have hdisj : Disjoint A₀ t := Set.disjoint_union_left.mpr
    ⟨hst.disjoint, Set.disjoint_left.mpr fun x hxc hxt ↦ hxc (Or.inr hxt)⟩
  have hcompl : IsCompl A₀ t := ⟨hdisj, codisjoint_iff.mpr (by
    ext x; simp only [A₀, Set.mem_union, Set.mem_compl_iff]; tauto)⟩
  have hbip' : H.IsBipartiteWith A₀ t := ⟨hdisj, fun v w hadj ↦
    (hst.mem_of_adj hadj).imp (fun ⟨hv, hw⟩ ↦ ⟨Or.inl hv, hw⟩) (fun ⟨hv, hw⟩ ↦ ⟨hv, Or.inl hw⟩)⟩
  by_cases hle : #t.toFinset ≤ #A₀.toFinset
  · refine ⟨A₀, t, hcompl, hbip', ?_⟩; intro _ _; convert hle
  · refine ⟨t, A₀, hcompl.symm, hbip'.symm, ?_⟩
    intro _ _; convert (le_of_lt (not_le.mp hle))

/-- If `(G 0 ⊓ G 1).support = ∅` in an $r = 2$ counterexample, then `G 1` (`G₂`) is bipartite. -/
theorem isBipartite_one_of_support_inf_zero_one_eq_empty_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hX_empty : (G 0 ⊓ G 1).support = ∅) :
    (G 1).IsBipartite := by
  classical
  by_contra hnbip
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have htri1 : (G 1).CliqueFree 3 := by
    rintro t ht; rw [SimpleGraph.isNClique_iff, Finset.card_eq_three] at ht
    obtain ⟨hcl, a, b, c, hab, hac, hbc, rfl⟩ := ht
    exact not_adj_one_triangle_two_compl_two G hG h1 h3_pos h32 h23 (by simp [hX_empty])
      (by simp [hX_empty]) (hcl (by simp) (by simp) hab) (hcl (by simp) (by simp) hac)
      (hcl (by simp) (by simp) hbc)
  have hd2_le : ((G 1).minDegree : ℝ) ≤ 2 * Fintype.card V / 5 := by
    by_contra hgt
    exact hnbip (SimpleGraph.isBipartite_of_cliqueFree_three_of_minDegree_gt (G 1) htri1
      (not_le.mp hgt))
  have hd3_gt : 4 * (Fintype.card V : ℝ) / 15 < (G 2).minDegree := by linarith
  obtain ⟨m, _, y, h5, _, _, hy_inj, hy_adj, _, hy_le2⟩ :=
    exists_min_odd_cycle_zmod (G 1) hnbip htri1
  let C : Finset V := Finset.univ.image y
  have hC_card : #C = m := by rw [Finset.card_image_of_injective _ hy_inj, card_univ, ZMod.card]
  have hm_deg_le : m * (G 1).minDegree ≤ 2 * Fintype.card V := by
    have hbij : ∀ v : V, #((G 1).neighborFinset v ∩ C) =
        #(Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (y i)) := fun v ↦ by
      refine (Finset.card_bij (fun i _ ↦ y i) (fun i hi ↦ Finset.mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hi).2, mem_image_of_mem _ (mem_univ i)⟩)
        (fun _ _ _ _ h ↦ hy_inj h) fun x hx ↦ ?_).symm
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, (mem_neighborFinset _ _ _).mp hx1⟩, rfl⟩
    calc m * (G 1).minDegree ≤ ∑ x ∈ C, (G 1).degree x := hC_card ▸ sum_degree_ge_card_mul (G 1) C
      _ = ∑ v : V, #((G 1).neighborFinset v ∩ C) := (sum_card_inter_eq_sum_degree (G 1) C).symm
      _ ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ (hbij v).trans_le (hy_le2 v)
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hm5 : m = 5 := by
    have hlt6 : m < 6 := by
      by_contra hge6
      have hle_r : ((m * (G 1).minDegree : ℕ) : ℝ) ≤ (2 * Fintype.card V : ℕ) := by
        exact_mod_cast hm_deg_le
      have : (6 : ℝ) ≤ m := by exact_mod_cast not_lt.mp hge6
      push_cast at hle_r; nlinarith
    omega
  let e : ZMod 5 → ZMod m := zmodFiveCast
  obtain ⟨_, he_add, he_one, _⟩ := zmodFiveCast_props hm5
  let y' : ZMod 5 → V := fun i ↦ y (e i)
  have hy'_adj : ∀ i : ZMod 5, (G 1).Adj (y' i) (y' (i + 1)) := fun i ↦ by
    dsimp [y', e]; rw [he_add, he_one]; exact hy_adj (e i)
  have hex_common2 : ∀ i : ZMod 5, ∃ v : V,
      (G 2).Adj v (y' (i - 1)) ∧ (G 2).Adj v (y' (i + 1)) := fun i ↦ by
    have hnot_disj : ¬ Disjoint ((G 2).neighborFinset (y' (i - 1)))
        ((G 2).neighborFinset (y' (i + 1))) := fun hd ↦ by
      have hadj_m : (G 1).Adj (y' i) (y' (i - 1)) := by
        have h := (hy'_adj (i - 1)).symm; rwa [show (i - 1) + 1 = i by ring] at h
      have := sum_three_deg_le_card_r (hG.disjoint_neighborFinset₀₂ hadj_m)
        (hG.disjoint_neighborFinset₀₂ (hy'_adj i)) hd
      linarith
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnot_disj
    exact ⟨v, ((mem_neighborFinset _ _ _).mp hv1).symm, ((mem_neighborFinset _ _ _).mp hv2).symm⟩
  have hhalf_gt : ∀ a : ZMod 5, (∃ v : V, (G 2).Adj v (y' a) ∧ (G 2).Adj v (y' 2)) →
      ((G 1).degree (y' 2) : ℝ) / 2 <
        #((G 1).neighborFinset (y' a) ∩ (G 1).neighborFinset (y' 2)) := by
    rintro a ⟨v, hva, hv2⟩
    have hd_v : Disjoint ((G 0).neighborFinset v)
        ((G 1).neighborFinset (y' a) ∪ (G 1).neighborFinset (y' 2)) :=
      Finset.disjoint_union_right.mpr
        ⟨hG.disjoint_neighborFinset₀₁ hva, hG.disjoint_neighborFinset₀₁ hv2⟩
    have hle_u := Finset.card_le_univ
      ((G 0).neighborFinset v ∪ ((G 1).neighborFinset (y' a) ∪ (G 1).neighborFinset (y' 2)))
    rw [Finset.card_union_of_disjoint hd_v, SimpleGraph.card_neighborFinset_eq_degree] at hle_u
    have hie := Finset.card_union_add_card_inter
      ((G 1).neighborFinset (y' a)) ((G 1).neighborFinset (y' 2))
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hie
    have : ((G 0).minDegree : ℝ) ≤ (G 0).degree v := by exact_mod_cast (G 0).minDegree_le_degree v
    have : ((G 1).minDegree : ℝ) ≤ (G 1).degree (y' a) := by
      exact_mod_cast (G 1).minDegree_le_degree _
    have : ((G 1).minDegree : ℝ) ≤ (G 1).degree (y' 2) := by
      exact_mod_cast (G 1).minDegree_le_degree _
    obtain ⟨_, hmax1, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
    have : ((G 1).degree (y' 2) : ℝ) ≤ (G 1).maxDegree := by
      exact_mod_cast (G 1).degree_le_maxDegree (y' 2)
    have hle_ur : (((G 0).degree v +
        #((G 1).neighborFinset (y' a) ∪ (G 1).neighborFinset (y' 2)) : ℕ) : ℝ) ≤
        Fintype.card V := by exact_mod_cast hle_u
    have hie_r : ((#((G 1).neighborFinset (y' a) ∪ (G 1).neighborFinset (y' 2)) +
        #((G 1).neighborFinset (y' a) ∩ (G 1).neighborFinset (y' 2)) : ℕ) : ℝ) =
        ((G 1).degree (y' a) + (G 1).degree (y' 2) : ℕ) := by exact_mod_cast hie
    push_cast at hle_ur hie_r; linarith
  have hgt_02 : ((G 1).degree (y' 2) : ℝ) / 2 <
      #((G 1).neighborFinset (y' 0) ∩ (G 1).neighborFinset (y' 2)) := by
    obtain ⟨v, hv0, hv2⟩ := hex_common2 1
    rw [show (1 - 1 : ZMod 5) = 0 by decide] at hv0
    rw [show (1 + 1 : ZMod 5) = 2 by decide] at hv2
    exact hhalf_gt 0 ⟨v, hv0, hv2⟩
  have hgt_42 : ((G 1).degree (y' 2) : ℝ) / 2 <
      #((G 1).neighborFinset (y' 4) ∩ (G 1).neighborFinset (y' 2)) := by
    obtain ⟨v, hv2, hv4⟩ := hex_common2 3
    rw [show (3 - 1 : ZMod 5) = 2 by decide] at hv2
    rw [show (3 + 1 : ZMod 5) = 4 by decide] at hv4
    exact hhalf_gt 4 ⟨v, hv4, hv2⟩
  have hnot_disj : ¬ Disjoint
      ((G 1).neighborFinset (y' 0) ∩ (G 1).neighborFinset (y' 2))
      ((G 1).neighborFinset (y' 4) ∩ (G 1).neighborFinset (y' 2)) := fun hdisj ↦ by
    have hle_c := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_right : (G 1).neighborFinset (y' 0) ∩
        (G 1).neighborFinset (y' 2) ⊆ (G 1).neighborFinset (y' 2))
      (Finset.inter_subset_right : (G 1).neighborFinset (y' 4) ∩
        (G 1).neighborFinset (y' 2) ⊆ (G 1).neighborFinset (y' 2)))
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle_c
    have hle_r : ((#((G 1).neighborFinset (y' 0) ∩ (G 1).neighborFinset (y' 2)) +
        #((G 1).neighborFinset (y' 4) ∩ (G 1).neighborFinset (y' 2)) : ℕ) : ℝ) ≤
        (G 1).degree (y' 2) := by exact_mod_cast hle_c
    push_cast at hle_r; linarith
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have h40 : (G 1).Adj (y' 4) (y' 0) := by
    have h := hy'_adj 4; rwa [show (4 + 1 : ZMod 5) = 0 by decide] at h
  exact not_adj_one_triangle_two_compl_two G hG h1 h3_pos h32 h23 (by simp [hX_empty])
    (by simp [hX_empty]) h40 ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz2).1)
    ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz1).1)

/-- In an $r = 2$ counterexample, `(G 0 ⊓ G 1).support` is nonempty. -/
theorem support_inf_zero_one_nonempty_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (G 0 ⊓ G 1).support.Nonempty := by
  classical
  by_contra hnot
  have hX_empty : (G 0 ⊓ G 1).support = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
  obtain ⟨hd2, _, _, _⟩ := degree_bounds_of_counterexample_two G hG h1 h3_pos h32 h23
  have hbip1 :=
    isBipartite_one_of_support_inf_zero_one_eq_empty_two G hG h1 h3_pos h32 h23 hX_empty
  obtain ⟨V₁, V₂, hcompl, hbip, hcard_le⟩ := exists_isCompl_isBipartiteWith hbip1
  have hcard_le' : #V₂.toFinset ≤ #V₁.toFinset := hcard_le
  obtain ⟨hmem_V, hpart_card⟩ := isCompl_bipartition_cards hcompl
  have hone_side : ∀ u v w : V, v ∈ V₁ → w ∈ V₂ → ¬ ((G 2).Adj u v ∧ (G 2).Adj u w) := by
    rintro u v w hv hw ⟨huv, huw⟩
    have hd_vw : Disjoint ((G 1).neighborFinset v) ((G 1).neighborFinset w) :=
      Finset.disjoint_left.mpr fun z hzv hzw ↦ Set.disjoint_left.mp hcompl.disjoint
        (hbip.mem_of_mem_adj' hw ((mem_neighborFinset _ _ _).mp hzw).symm)
        (hbip.mem_of_mem_adj hv ((mem_neighborFinset _ _ _).mp hzv))
    have := sum_three_deg_le_card_r (hG.disjoint_neighborFinset₀₁ huv)
      (hG.disjoint_neighborFinset₀₁ huw) hd_vw
    linarith
  have hnot_sub_V₂ : ∀ u : V, ¬ ((G 2).neighborFinset u ⊆ V₂.toFinset) := fun u hsub ↦ by
    have hnot_sub0 : ¬ ((G 0).neighborFinset u ⊆ V₂.toFinset) := fun hsub0 ↦ by
      have hc0 := Finset.card_le_card hsub0
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc0
      have := (G 0).minDegree_le_degree u
      have h2_r : ((2 * (G 0).minDegree : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (by omega : 2 * (G 0).minDegree ≤ Fintype.card V)
      push_cast at h2_r; linarith
    obtain ⟨v, hvu0, hv_not2⟩ := Finset.not_subset.mp hnot_sub0
    have hv1 : v ∈ V₁ := (hmem_V v).resolve_right (fun hv2 ↦ hv_not2 (Set.mem_toFinset.mpr hv2))
    have hv_sub2 : (G 1).neighborFinset v ⊆ V₂.toFinset := fun z hz ↦
      Set.mem_toFinset.mpr (hbip.mem_of_mem_adj hv1 ((mem_neighborFinset _ _ _).mp hz))
    have hd_uv : Disjoint ((G 2).neighborFinset u) ((G 1).neighborFinset v) :=
      (hG.disjoint_neighborFinset₁₂ ((mem_neighborFinset _ _ _).mp hvu0).symm).symm
    have hle_V₂ := Finset.card_le_card (Finset.union_subset hsub hv_sub2)
    rw [Finset.card_union_of_disjoint hd_uv, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hle_V₂
    have := (G 2).minDegree_le_degree u; have := (G 1).minDegree_le_degree v
    have hsum_r : ((2 * ((G 1).minDegree + (G 2).minDegree) : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (by omega : 2 * ((G 1).minDegree + (G 2).minDegree) ≤ Fintype.card V)
    push_cast at hsum_r; linarith
  have hno_cross : ∀ v ∈ V₁, ∀ w ∈ V₂, ¬ (G 2).Adj v w := fun v hv w hw hvw ↦
    hnot_sub_V₂ v fun z hzv ↦ Set.mem_toFinset.mpr <|
      (hmem_V z).resolve_left fun hz1 ↦
        hone_side v z w hz1 hw ⟨(mem_neighborFinset _ _ _).mp hzv, hvw⟩
  obtain ⟨x₁, hx₁⟩ : V₁.Nonempty := by
    have := two_le_card_of_minDegree_pos (G 2) h3_pos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #V₁.toFinset)
    exact ⟨x, Set.mem_toFinset.mp hx⟩
  obtain ⟨u, hx₁u⟩ := ((G 1).degree_pos_iff_exists_adj x₁).mp
    (lt_of_lt_of_le (lt_of_lt_of_le h3_pos h32) ((G 1).minDegree_le_degree x₁))
  exact hnot_sub_V₂ u fun z hzu ↦ Set.mem_toFinset.mpr <|
    (hmem_V z).resolve_left fun hz1 ↦
      hno_cross z hz1 u (hbip.mem_of_mem_adj hx₁ hx₁u) ((mem_neighborFinset _ _ _).mp hzu).symm

/-- Given a bipartition `X = A ⊔ B` of `G₃[X]` (`X = (G 0 ⊓ G 1).support`) in an $r = 2$
counterexample, no vertex `v` sends edges of colour `1` (`G 0`) to all three of `A`, `B`, `Xᶜ`,
nor edges of colour `2` (`G 1`) to all three of `A`, `B`, `Xᶜ`. -/
theorem not_adj_all_three_bipartition_compl_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    {A B : Set V} (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = (G 0 ⊓ G 1).support)
    (hAB_adj : ∀ ⦃u w : V⦄, u ∈ (G 0 ⊓ G 1).support → w ∈ (G 0 ⊓ G 1).support →
      (G 2).Adj u w → (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A))
    (v : V) {a b y : V} (ha : a ∈ A) (hb : b ∈ B) (hy : y ∉ (G 0 ⊓ G 1).support) :
    ¬ ((G 0).Adj v a ∧ (G 0).Adj v b ∧ (G 0).Adj v y) ∧
      ¬ ((G 1).Adj v a ∧ (G 1).Adj v b ∧ (G 1).Adj v y) := by
  classical
  obtain ⟨_, hsum233, hsum133⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  have haX : a ∈ (G 0 ⊓ G 1).support := hAB_union ▸ Or.inl ha
  have hbX : b ∈ (G 0 ⊓ G 1).support := hAB_union ▸ Or.inr hb
  have hnb2 : ∀ {x z : V}, x ∈ (G 0 ⊓ G 1).support → (G 2).Adj x z → z ∈ (G 0 ⊓ G 1).support :=
    fun hx hadj ↦ by
      by_contra hzY
      exact not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hx hzY hadj
  have hsub_a : ∀ z ∈ (G 2).neighborFinset a, z ∈ B := fun z hz ↦ by
    have hadj := (mem_neighborFinset _ _ _).mp hz
    exact (hAB_adj haX (hnb2 haX hadj) hadj).elim And.right
      (fun ⟨haB, _⟩ ↦ (Set.disjoint_left.mp hAB_disj ha haB).elim)
  have hsub_b : ∀ z ∈ (G 2).neighborFinset b, z ∈ A := fun z hz ↦ by
    have hadj := (mem_neighborFinset _ _ _).mp hz
    exact (hAB_adj hbX (hnb2 hbX hadj) hadj).elim
      (fun ⟨hbA, _⟩ ↦ (Set.disjoint_right.mp hAB_disj hb hbA).elim) And.right
  have hsub_y : ∀ z ∈ (G 2).neighborFinset y, z ∉ (G 0 ⊓ G 1).support := fun z hz hzX ↦
    not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hzX hy
      ((mem_neighborFinset _ _ _).mp hz).symm
  have hd_ab : Disjoint ((G 2).neighborFinset a) ((G 2).neighborFinset b) :=
    Finset.disjoint_left.mpr fun z hza hzb ↦
      Set.disjoint_right.mp hAB_disj (hsub_a z hza) (hsub_b z hzb)
  have hd_ay : Disjoint ((G 2).neighborFinset a) ((G 2).neighborFinset y) :=
    Finset.disjoint_left.mpr fun z hza hzy ↦ hsub_y z hzy (hAB_union ▸ Or.inr (hsub_a z hza))
  have hd_by : Disjoint ((G 2).neighborFinset b) ((G 2).neighborFinset y) :=
    Finset.disjoint_left.mpr fun z hzb hzy ↦ hsub_y z hzy (hAB_union ▸ Or.inl (hsub_b z hzb))
  refine ⟨fun ⟨hva, hvb, hvy⟩ ↦ ?_, fun ⟨hva, hvb, hvy⟩ ↦ ?_⟩
  · have hle := sum_four_disjoint_le (hG.disjoint_neighborFinset₁₂ hva)
      (hG.disjoint_neighborFinset₁₂ hvb) (hG.disjoint_neighborFinset₁₂ hvy) hd_ab hd_ay hd_by
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := (G 1).minDegree_le_degree v; have := (G 2).minDegree_le_degree a
    have := (G 2).minDegree_le_degree b; have := (G 2).minDegree_le_degree y; omega
  · have hle := sum_four_disjoint_le (hG.disjoint_neighborFinset₀₂ hva)
      (hG.disjoint_neighborFinset₀₂ hvb) (hG.disjoint_neighborFinset₀₂ hvy) hd_ab hd_ay hd_by
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := (G 0).minDegree_le_degree v; have := (G 2).minDegree_le_degree a
    have := (G 2).minDegree_le_degree b; have := (G 2).minDegree_le_degree y; omega

/-- In an $r = 2$ counterexample, `(G 0 ⊓ G 1).support = Set.univ` (`X = V`). -/
theorem support_inf_zero_one_eq_univ_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (G 0 ⊓ G 1).support = Set.univ := by
  classical
  set X : Set V := (G 0 ⊓ G 1).support
  by_contra hne_univ
  obtain ⟨y₀, hy₀⟩ : Xᶜ.Nonempty := Set.nonempty_compl.mpr hne_univ
  obtain ⟨x₀, hx₀⟩ := support_inf_zero_one_nonempty_two G hG h1 h3_pos h32 h23
  obtain ⟨hsum123, _, _⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  obtain ⟨A', B', hcompl', hbip', _⟩ :=
    exists_isCompl_isBipartiteWith (isBipartite_induce_two_support_two G hG h1 h3_pos h32 h23)
  obtain ⟨hmem_X, _⟩ := isCompl_bipartition_cards hcompl'
  let A : Set V := Subtype.val '' A'
  let B : Set V := Subtype.val '' B'
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun z ⟨u, hu, hzu⟩ ⟨w, hw, hzw⟩ ↦
    Set.disjoint_left.mp hcompl'.disjoint hu (Subtype.ext (hzu.trans hzw.symm) ▸ hw)
  have hAB_union : A ∪ B = X := by
    ext z; constructor
    · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact u.2
    · intro hz
      exact (hmem_X ⟨z, hz⟩).imp (fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩) (fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩)
  have hAB_adj : ∀ {A₁ B₁ : Set V}, A₁ = A ∧ B₁ = B ∨ A₁ = B ∧ B₁ = A →
      Disjoint A₁ B₁ ∧ A₁ ∪ B₁ = X ∧
      ∀ ⦃u w : V⦄, u ∈ X → w ∈ X → (G 2).Adj u w → (u ∈ A₁ ∧ w ∈ B₁) ∨ (u ∈ B₁ ∧ w ∈ A₁) := by
    have hbase : ∀ ⦃u w : V⦄, u ∈ X → w ∈ X → (G 2).Adj u w →
        (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A) := fun u w hu hw hadj ↦
      (hbip'.mem_of_adj (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) hadj).imp
        (fun ⟨h1', h2'⟩ ↦ ⟨⟨⟨u, hu⟩, h1', rfl⟩, ⟨⟨w, hw⟩, h2', rfl⟩⟩)
        (fun ⟨h1', h2'⟩ ↦ ⟨⟨⟨u, hu⟩, h1', rfl⟩, ⟨⟨w, hw⟩, h2', rfl⟩⟩)
    rintro A₁ B₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hAB_disj, hAB_union, hbase⟩
    · exact ⟨hAB_disj.symm, Set.union_comm A B ▸ hAB_union,
        fun u w hu hw h ↦ (hbase hu hw h).symm⟩
  have hex_cross0 : ∃ x ∈ X, ∃ y ∈ Xᶜ, (G 0).Adj x y := by
    by_contra hno; push Not at hno
    have hd : Disjoint ((G 0).neighborFinset x₀) ((G 0).neighborFinset y₀) :=
      Finset.disjoint_left.mpr fun z hzx hzy ↦ by
        by_cases hz : z ∈ X
        · exact hno z hz y₀ hy₀ ((mem_neighborFinset _ _ _).mp hzy).symm
        · exact hno x₀ hx₀ z hz ((mem_neighborFinset _ _ _).mp hzx)
    have hle := Finset.card_le_univ ((G 0).neighborFinset x₀ ∪ (G 0).neighborFinset y₀)
    rw [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := (G 0).minDegree_le_degree x₀; have := (G 0).minDegree_le_degree y₀
    have h2_r : ((2 * (G 0).minDegree : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega)
    push_cast at h2_r; linarith
  obtain ⟨x, hxX, y, hyY, hxy0⟩ := hex_cross0
  have hex_AB : ∃ A₁ B₁ : Set V, (A₁ = A ∧ B₁ = B ∨ A₁ = B ∧ B₁ = A) ∧ x ∈ A₁ := by
    rcases hAB_union ▸ hxX with hxA | hxB
    · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, hxA⟩
    · exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, hxB⟩
  obtain ⟨A₁, B₁, hchoice, hxA₁⟩ := hex_AB
  obtain ⟨hdisj₁, hunion₁, hadj₁⟩ := hAB_adj hchoice
  obtain ⟨y', hyy'0, hyy'2⟩ := (G 0 ⊓ G 2).mem_support.mp
    (mem_support_inf_zero_two_of_notMem_two G hG h1 h3_pos h32 h23 hyY)
  have hy'Y : y' ∉ X := fun hy'X ↦
    not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hy'X hyY hyy'2.symm
  have hno_B₁ : ∀ b ∈ B₁, ¬ (G 0).Adj y b := fun b hb hyb0 ↦
    (not_adj_all_three_bipartition_compl_two G hG h1 h3_pos h32 h23 hdisj₁ hunion₁ hadj₁ y
      hxA₁ hb hy'Y).1 ⟨hxy0.symm, hyb0, hyy'0⟩
  have hsub_x2 : ∀ z ∈ (G 2).neighborFinset x, z ∈ B₁ := fun z hz ↦ by
    have hadj := (mem_neighborFinset _ _ _).mp hz
    have hzX : z ∈ X := by
      by_contra hzY
      exact not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23 hxX hzY hadj
    exact (hadj₁ hxX hzX hadj).elim And.right
      (fun ⟨hxB₁, _⟩ ↦ (Set.disjoint_left.mp hdisj₁ hxA₁ hxB₁).elim)
  have hd_y0_y1 : Disjoint ((G 0).neighborFinset y) ((G 1).neighborFinset y) :=
    Finset.disjoint_left.mpr fun z hz0 hz1 ↦ hyY <| (G 0 ⊓ G 1).mem_support.mpr
      ⟨z, (mem_neighborFinset _ _ _).mp hz0, (mem_neighborFinset _ _ _).mp hz1⟩
  have hle := sum_three_disjoint_le hd_y0_y1
    (Finset.disjoint_left.mpr fun z hz0 hzx2 ↦
      hno_B₁ z (hsub_x2 z hzx2) ((mem_neighborFinset _ _ _).mp hz0))
    (hG.disjoint_neighborFinset₁₂ hxy0.symm)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have := (G 0).minDegree_le_degree y; have := (G 1).minDegree_le_degree y
  have := (G 2).minDegree_le_degree x; omega

/-- In an $r = 2$ counterexample, `G 2` (`G₃`) is bipartite. -/
theorem isBipartite_two_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree) :
    (G 2).IsBipartite := by
  have hbipX := isBipartite_induce_two_support_two G hG h1 h3_pos h32 h23
  have huniv := support_inf_zero_one_eq_univ_two G hG h1 h3_pos h32 h23
  obtain ⟨c⟩ := hbipX
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ c ⟨v, huniv.symm ▸ Set.mem_univ v⟩)
    fun {u w} hadj ↦ c.valid (show ((G 2).induce (G 0 ⊓ G 1).support).Adj _ _ from hadj)⟩

end Papers.arxiv_2305_12772

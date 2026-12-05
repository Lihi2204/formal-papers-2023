module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Eguchi, Fukuhito Ooshita, Michiko
   Inoue, Sébastien Tixeuil, "Meeting Times of Non-atomic Random Walks", arXiv:2305.11590 (v1),
   https://arxiv.org/abs/2305.11590. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11590.ExtendedHitting
public import Papers.arxiv_2305_11590.StrategyOptimality
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Potential Function and Polynomial Upper Bound (`arXiv:2305.11590v1`, Section 4.3 & Theorem 3)

This file formalizes Subsection 4.3 (`\ref{subsec:main}`) and Theorem 3 (`\ref{thrm:upperbound}`) of
Eguchi, Ooshita, Inoue, and Tixeuil (2023):

* `potentialPhi`: the potential function
  `Φ̃(x, y) = H̃(x, ȳ) + H̃(y, s̄_{tu}) - H̃(s_{tu}, ȳ)` relative to a hidden state `s_{tu}`;
* `potentialPhi_symm`: symmetry `Φ̃(x, y) = Φ̃(y, x)` from the extended cyclic triangle property;
* `proposition_phigezero` (`fact:phigezero`): nonnegativity `0 ≤ Φ̃(x, y)` for all states `x, y`;
* `lemma_averagephi` (`lma:averagephi`): one-step neighbor-averaging equations for `Φ̃(s₁, s₂)`
  whenever `s₁ ≠ s̄₂`;
* `theorem_potential` (`thrm:potential`): potential upper bound `M̃_G(x, y) ≤ Φ̃(x, y)` for all
  pairs of states `(x, y)`;
* `theorem_upperbound_of_hidden` and `theorem_upperbound` (`thrm:upperbound`): explicit
  vertex-level bound
  `M̃_G(x, y) ≤ 2 (H(x, y) + H(y, u) - H(u, y) + d_u - 1 + ∑_{z ∈ N_G(u) \ {t}} H(z, u))`
  for an edge `{t, u}` whose intermediate state `s_{tu}` is hidden;
* `upperbound_maxDegree` (Section 5 Discussion, bullet 1): non-asymptotic maximum-degree bound
  `M̃_G(x, y) ≤ 2 ((Δ + 1) H_G + (Δ - 1))`.
-/

namespace Papers.arxiv_2305_11590

public section

section PotentialFunction

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Potential function** (`arxiv.tex:275, 384`): relative to a reference state `s_tu`,
`Φ̃(x, y) = H̃(x, ȳ) + H̃(y, s̄_{tu}) - H̃(s_{tu}, ȳ)`. -/
@[expose] noncomputable def potentialPhi (G : SimpleGraph V) (s_tu x y : WalkState G) : ℝ :=
  extendedHittingTime G x (bar G y) + extendedHittingTime G y (bar G s_tu) -
    extendedHittingTime G s_tu (bar G y)

theorem potentialPhi_def (G : SimpleGraph V) (s_tu x y : WalkState G) :
    potentialPhi G s_tu x y =
      extendedHittingTime G x (bar G y) + extendedHittingTime G y (bar G s_tu) -
        extendedHittingTime G s_tu (bar G y) :=
  rfl

@[simp]
theorem potentialPhi_diag (G : SimpleGraph V) (s_tu : WalkState G) :
    potentialPhi G s_tu s_tu (bar G s_tu) = 0 := by
  unfold potentialPhi
  rw [bar_bar, extendedHittingTime_self, extendedHittingTime_self, add_zero, sub_self]

/-- **Symmetry of the potential function** (`arxiv.tex:276–281`):
`Φ̃(x, y) = Φ̃(y, x)` for all states `x, y ∈ V ∪ S_intm`. -/
theorem potentialPhi_symm [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (s_tu x y : WalkState G) :
    potentialPhi G s_tu x y = potentialPhi G s_tu y x := by
  have htri := lemma_extendedtriangle hG x y s_tu
  unfold potentialPhi
  linarith

/-- **Proposition (`fact:phigezero`)**: when `s_tu` is a hidden state (`IsHiddenState G s_tu`),
`Φ̃(x, y) ≥ 0` for every pair of states `x, y ∈ V ∪ S_intm`. -/
theorem proposition_phigezero {G : SimpleGraph V}
    {s_tu : WalkState G} (hs : IsHiddenState G s_tu) (x y : WalkState G) :
    0 ≤ potentialPhi G s_tu x y := by
  have hle : extendedHittingTime G s_tu (bar G y) ≤ extendedHittingTime G y (bar G s_tu) := hs y
  have hnn : 0 ≤ extendedHittingTime G x (bar G y) :=
    extendedHittingTime_nonneg G x (bar G y)
  unfold potentialPhi
  linarith

/-- **Lemma (`lma:averagephi`)**: for any pair of states `s₁, s₂` with `s₁ ≠ s̄₂`
(equivalently `s₂ ≠ s̄₁`), `Φ̃(s₁, s₂)` satisfies the one-step neighbor-averaging equations in both
coordinates. -/
theorem lemma_averagephi [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (s_tu : WalkState G) {s₁ s₂ : WalkState G} (hne : s₁ ≠ bar G s₂) :
    potentialPhi G s_tu s₁ s₂ =
        1 + (1 / (stateDegree G s₁ : ℝ)) *
          ∑ z ∈ adjacentStates G s₁, potentialPhi G s_tu z s₂ ∧
      potentialPhi G s_tu s₁ s₂ =
        1 + (1 / (stateDegree G s₂ : ℝ)) *
          ∑ z ∈ adjacentStates G s₂, potentialPhi G s_tu z s₁ := by
  have h1 :
      ∀ a b : WalkState G, a ≠ bar G b →
        potentialPhi G s_tu a b =
          1 + (1 / (stateDegree G a : ℝ)) *
            ∑ z ∈ adjacentStates G a, potentialPhi G s_tu z b := by
    intro a b hab
    have hda_pos : (0 : ℝ) < stateDegree G a :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG a))
    have havg := proposition_averagehit hG hab
    unfold potentialPhi
    rw [havg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, ← stateDegree_def, mul_sub, mul_add, ← mul_assoc,
      one_div_mul_cancel hda_pos.ne', one_mul, ← mul_assoc, one_div,
      inv_mul_cancel₀ hda_pos.ne', one_mul]
    ring
  have hne' : s₂ ≠ bar G s₁ := fun h ↦ hne (by rw [h, bar_bar])
  refine ⟨h1 s₁ s₂ hne, ?_⟩
  rw [potentialPhi_symm hG s_tu s₁ s₂]
  exact h1 s₂ s₁ hne'

end PotentialFunction

section MainUpperBounds

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Theorem 2 (`thrm:potential`)**: for any connected finite nontrivial graph `G` and any
hidden state `s_tu`, the worst-case expected non-atomic meeting time satisfies
`M̃_G(x, y) ≤ Φ̃(x, y)` for every pair of states `x, y ∈ V ∪ S_intm`. -/
theorem theorem_potential [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {s_tu : WalkState G} (hs : IsHiddenState G s_tu) (x y : WalkState G) :
    worstMeetingTime G x y ≤ potentialPhi G s_tu x y := by
  classical
  by_contra hnot
  push Not at hnot
  let β : Config G → ℝ := fun c ↦ worstMeetingTime G c.1 c.2 - potentialPhi G s_tu c.1 c.2
  let S_pos : Finset (Config G) := Finset.univ.filter (fun c ↦ 0 < β c)
  have hxy_mem : (x, y) ∈ S_pos :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr hnot⟩
  have hS_pos_ne : S_pos.Nonempty := ⟨(x, y), hxy_mem⟩
  let β_max : ℝ := S_pos.sup' hS_pos_ne β
  have hβ_max_pos : 0 < β_max :=
    lt_of_lt_of_le (sub_pos.mpr hnot) (Finset.le_sup' β hxy_mem)
  have hβ_le_max : ∀ a b : WalkState G, β (a, b) ≤ β_max := by
    intro a b
    by_cases hpos : 0 < β (a, b)
    · exact Finset.le_sup' β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    · push Not at hpos
      exact le_trans hpos hβ_max_pos.le
  let S_max : Finset (Config G) := S_pos.filter (fun c ↦ β c = β_max)
  have hS_max_ne : S_max.Nonempty := by
    obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_sup' hS_pos_ne β
    exact ⟨c, Finset.mem_filter.mpr ⟨hc_mem, hc_eq.symm⟩⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image S_max (fun c ↦ destValue G c.1 c.2) hS_max_ne
  rcases c₀ with ⟨a, b⟩
  have hab_eq : β (a, b) = β_max := (Finset.mem_filter.mp hc₀_mem).2
  have hstrict_of_lt :
      ∀ u v : WalkState G, destValue G u v < destValue G a b → β (u, v) < β_max := by
    intro u v hlt
    refine lt_of_le_of_ne (hβ_le_max u v) fun heq ↦ ?_
    have huv_pos : 0 < β (u, v) := by rw [heq]; exact hβ_max_pos
    have huv_max : (u, v) ∈ S_max :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_pos⟩, heq⟩
    exact absurd (hc₀_min (u, v) huv_max) (not_le.mpr hlt)
  have hβ_le_zero_of_meet :
      ∀ u v : WalkState G, IsMeeting G (u, v) → β (u, v) ≤ 0 := by
    intro u v hm
    dsimp only [β]
    rw [worstMeetingTime_of_isMeeting hG hm]
    linarith [proposition_phigezero hs u v]
  have hmeet : ¬ IsMeeting G (a, b) := fun hm ↦
    not_lt_of_ge (hβ_le_zero_of_meet a b hm) (hab_eq ▸ hβ_max_pos)
  have hne_bar : a ≠ bar G b := fun h ↦ hmeet (Or.inr h)
  have hopt_all :
      ∀ u v : WalkState G, strategyMeetingTimeReal G optimalStrategy u v = worstMeetingTime G u v :=
    fun u v ↦ (worstMeetingTime_eq_optimalStrategy hG u v).symm
  have hdet := (lemma_optimal hG).1 (a, b)
  have havg_phi := lemma_averagephi hG s_tu hne_bar
  have havg_meet := proposition_averagemeet hG hmeet hopt_all
  rcases hdet with h0 | h1
  · have hm_eq := havg_meet.2 h0
    have hp_eq := havg_phi.2
    have hdb_pos : (0 : ℝ) < stateDegree G b :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG b))
    obtain ⟨w', hw', hprog⟩ := exists_adj_snd_progress hG hmeet
    have hw'_lt : β (w', a) < β_max := by
      rcases hprog with hm' | hlt'
      · exact lt_of_le_of_lt (hβ_le_zero_of_meet w' a (isMeeting_symm G hm')) hβ_max_pos
      · have hcomm1 : destValue G w' a = destValue G a w' := destValue_comm G w' a
        have hcomm2 : destValue G b a = destValue G a b := destValue_comm G b a
        exact hstrict_of_lt w' a (by omega)
    have hsum_lt :
        ∑ w ∈ adjacentStates G b, β (w, a) < ∑ _w ∈ adjacentStates G b, β_max :=
      Finset.sum_lt_sum (fun w _ ↦ hβ_le_max w a) ⟨w', hw', hw'_lt⟩
    have hsum_const : ∑ _w ∈ adjacentStates G b, β_max = (stateDegree G b : ℝ) * β_max := by
      rw [Finset.sum_const, nsmul_eq_mul, ← stateDegree_def]
    have hsum_decomp :
        ∑ w ∈ adjacentStates G b, worstMeetingTime G w a =
          (∑ w ∈ adjacentStates G b, potentialPhi G s_tu w a) +
            ∑ w ∈ adjacentStates G b, β (w, a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [β]
      ring
    have hcontra : worstMeetingTime G a b < potentialPhi G s_tu a b + β_max := by
      rw [hm_eq, hp_eq, hsum_decomp, mul_add]
      have hmul_lt :
          (1 / (stateDegree G b : ℝ)) * ∑ w ∈ adjacentStates G b, β (w, a) < β_max := by
        calc (1 / (stateDegree G b : ℝ)) * ∑ w ∈ adjacentStates G b, β (w, a)
            < (1 / (stateDegree G b : ℝ)) * ((stateDegree G b : ℝ) * β_max) :=
              mul_lt_mul_of_pos_left (hsum_const ▸ hsum_lt) (one_div_pos.mpr hdb_pos)
          _ = β_max := by
              rw [← mul_assoc, one_div_mul_cancel hdb_pos.ne', one_mul]
      linarith
    have hab_id : worstMeetingTime G a b = potentialPhi G s_tu a b + β_max := by
      dsimp only [β] at hab_eq
      linarith
    linarith
  · have hm_eq := havg_meet.1 h1
    have hp_eq := havg_phi.1
    have hda_pos : (0 : ℝ) < stateDegree G a :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG a))
    obtain ⟨z', hz', hprog⟩ := exists_adj_fst_progress hG hmeet
    have hz'_lt : β (z', b) < β_max := by
      rcases hprog with hm' | hlt'
      · exact lt_of_le_of_lt (hβ_le_zero_of_meet z' b hm') hβ_max_pos
      · exact hstrict_of_lt z' b hlt'
    have hsum_lt :
        ∑ z ∈ adjacentStates G a, β (z, b) < ∑ _z ∈ adjacentStates G a, β_max :=
      Finset.sum_lt_sum (fun z _ ↦ hβ_le_max z b) ⟨z', hz', hz'_lt⟩
    have hsum_const : ∑ _z ∈ adjacentStates G a, β_max = (stateDegree G a : ℝ) * β_max := by
      rw [Finset.sum_const, nsmul_eq_mul, ← stateDegree_def]
    have hsum_decomp :
        ∑ z ∈ adjacentStates G a, worstMeetingTime G z b =
          (∑ z ∈ adjacentStates G a, potentialPhi G s_tu z b) +
            ∑ z ∈ adjacentStates G a, β (z, b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [β]
      ring
    have hcontra : worstMeetingTime G a b < potentialPhi G s_tu a b + β_max := by
      rw [hm_eq, hp_eq, hsum_decomp, mul_add]
      have hmul_lt :
          (1 / (stateDegree G a : ℝ)) * ∑ z ∈ adjacentStates G a, β (z, b) < β_max := by
        calc (1 / (stateDegree G a : ℝ)) * ∑ z ∈ adjacentStates G a, β (z, b)
            < (1 / (stateDegree G a : ℝ)) * ((stateDegree G a : ℝ) * β_max) :=
              mul_lt_mul_of_pos_left (hsum_const ▸ hsum_lt) (one_div_pos.mpr hda_pos)
          _ = β_max := by
              rw [← mul_assoc, one_div_mul_cancel hda_pos.ne', one_mul]
      linarith
    have hab_id : worstMeetingTime G a b = potentialPhi G s_tu a b + β_max := by
      dsimp only [β] at hab_eq
      linarith
    linarith

/-- **Vertex-level upper bound for a given hidden intermediate state** (`thrm:upperbound`):
for any connected finite nontrivial undirected graph `G` and any dart `d : G.Dart` whose
intermediate state `Sum.inr d` is hidden, the worst-case expected non-atomic meeting time from
`(x, y)` satisfies
`M̃_G(x, y) ≤ 2 (H(x, y) + H(y, u) - H(u, y) + d_u - 1 + ∑_{z ∈ N_G(u) \ {t}} H(z, u))`,
where `(t, u) = d.toProd`. -/
theorem theorem_upperbound_of_hidden [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableEq V] [DecidableRel G.Adj] {d : G.Dart} (hd : IsHiddenState G (Sum.inr d))
    (x y : V) :
    worstMeetingTime G (Sum.inl x) (Sum.inl y) ≤
      2 * (origHittingTime G x y + origHittingTime G y d.toProd.2 -
        origHittingTime G d.toProd.2 y + (G.degree d.toProd.2 : ℝ) - 1 +
        ∑ z ∈ (G.neighborFinset d.toProd.2).erase d.toProd.1,
          origHittingTime G z d.toProd.2) := by
  have hpot := theorem_potential hG hd (Sum.inl x) (Sum.inl y)
  have hsymm1 : d.symm.toProd.1 = d.toProd.2 := rfl
  have hsymm2 : d.symm.toProd.2 = d.toProd.1 := rfl
  have hphi_eq :
      potentialPhi G (Sum.inr d) (Sum.inl x) (Sum.inl y) =
        2 * (origHittingTime G x y + origHittingTime G y d.toProd.2 -
          origHittingTime G d.toProd.2 y + (G.degree d.toProd.2 : ℝ) - 1 +
          ∑ z ∈ (G.neighborFinset d.toProd.2).erase d.toProd.1,
            origHittingTime G z d.toProd.2) := by
    unfold potentialPhi
    rw [bar_inl, bar_inr, extendedHittingTime_inl_inl hG x y,
      extendedHittingTime_to_inr hG (by simp), hsymm1,
      extendedHittingTime_inl_inl hG y d.toProd.2,
      ← hsymm1, lemma_neighborhit_neighborFinset hG d.symm, hsymm1, hsymm2,
      extendedHittingTime_inr_of_ne hG d (by simp),
      extendedHittingTime_inl_inl hG d.toProd.2 y]
    simp_rw [extendedHittingTime_inl_inl hG _ d.toProd.2]
    rw [← Finset.mul_sum]
    ring
  exact hphi_eq ▸ hpot

/-- **Theorem 3 (`thrm:upperbound`)**: for any connected finite nontrivial undirected graph `G`
and any initial original vertices `x, y ∈ V`, there exists an edge `{t, u}` (`G.Adj t u`, with
`s_{tu}` hidden) such that
`M̃_G(x, y) ≤ 2 (H(x, y) + H(y, u) - H(u, y) + d_u - 1 + ∑_{z ∈ N_G(u) \ {t}} H(z, u))`. -/
theorem theorem_upperbound [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableEq V] [DecidableRel G.Adj] (x y : V) :
    ∃ t u : V, G.Adj t u ∧
      worstMeetingTime G (Sum.inl x) (Sum.inl y) ≤
        2 * (origHittingTime G x y + origHittingTime G y u - origHittingTime G u y +
          (G.degree u : ℝ) - 1 +
          ∑ z ∈ (G.neighborFinset u).erase t, origHittingTime G z u) := by
  obtain ⟨d, hd⟩ := proposition_hidden_intermediate hG
  exact ⟨d.toProd.1, d.toProd.2, d.adj, theorem_upperbound_of_hidden hG hd x y⟩

/-- **Maximum-degree upper bound** (Section 5 Discussion, bullet 1): if every vertex of `G` has
degree at most `Δ` and every pairwise original hitting time is at most `H_G`, then for all
`x, y ∈ V`, `M̃_G(x, y) ≤ 2 ((Δ + 1) H_G + (Δ - 1))`. -/
theorem upperbound_maxDegree [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v : V, G.degree v ≤ Δ)
    {H_G : ℝ} (hH : ∀ a b : V, origHittingTime G a b ≤ H_G) (x y : V) :
    worstMeetingTime G (Sum.inl x) (Sum.inl y) ≤
      2 * ((Δ + 1 : ℝ) * H_G + (Δ - 1 : ℝ)) := by
  classical
  obtain ⟨t, u, hadj, hbound⟩ := theorem_upperbound hG x y
  have hHG_nonneg : 0 ≤ H_G := le_trans (origHittingTime_nonneg G x y) (hH x y)
  have ht_mem : t ∈ G.neighborFinset u := (G.mem_neighborFinset u t).mpr hadj.symm
  have hcard_nat : ((G.neighborFinset u).erase t).card + 1 ≤ Δ := by
    rw [Finset.card_erase_add_one ht_mem, G.card_neighborFinset_eq_degree]
    exact hΔ u
  have hcard_real : (((G.neighborFinset u).erase t).card : ℝ) ≤ (Δ : ℝ) - 1 := by
    have hcast : (((G.neighborFinset u).erase t).card : ℝ) + 1 ≤ (Δ : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  have hsum_le :
      ∑ z ∈ (G.neighborFinset u).erase t, origHittingTime G z u ≤
        ((Δ : ℝ) - 1) * H_G := by
    calc ∑ z ∈ (G.neighborFinset u).erase t, origHittingTime G z u
        ≤ ∑ _z ∈ (G.neighborFinset u).erase t, H_G :=
          Finset.sum_le_sum fun z _ ↦ hH z u
      _ = (((G.neighborFinset u).erase t).card : ℝ) * H_G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Δ : ℝ) - 1) * H_G :=
          mul_le_mul_of_nonneg_right hcard_real hHG_nonneg
  have hdeg_le : (G.degree u : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hΔ u)
  have hxy_le : origHittingTime G x y ≤ H_G := hH x y
  have hyu_le : origHittingTime G y u ≤ H_G := hH y u
  have huy_nonneg : 0 ≤ origHittingTime G u y := origHittingTime_nonneg G u y
  linarith

end MainUpperBounds

section SanityAndErrataWitness

/-- **Non-vacuity sanity check**: the complete graph `K₃` (`(⊤ : SimpleGraph (Fin 3))`) is finite,
nontrivial, and connected, so `theorem_upperbound` applies with all hypotheses jointly satisfied. -/
theorem nonvacuity_completeGraph_three :
    ∃ t u : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj t u ∧
      worstMeetingTime (⊤ : SimpleGraph (Fin 3)) (Sum.inl 0) (Sum.inl 2) ≤
        2 * (origHittingTime (⊤ : SimpleGraph (Fin 3)) 0 2 +
          origHittingTime (⊤ : SimpleGraph (Fin 3)) 2 u -
          origHittingTime (⊤ : SimpleGraph (Fin 3)) u 2 +
          ((⊤ : SimpleGraph (Fin 3)).degree u : ℝ) - 1 +
          ∑ z ∈ ((⊤ : SimpleGraph (Fin 3)).neighborFinset u).erase t,
            origHittingTime (⊤ : SimpleGraph (Fin 3)) z u) :=
  theorem_upperbound SimpleGraph.connected_top 0 2

/-- **Errata counterexample witness (`lma:averagephi`, `arXiv:2305.11590v1`, line 351)**:
for any graph `G`, reference state `s_tu`, and dart `d : G.Dart`, the conjugate intermediate
states `s₁ = Sum.inr d` and `s₂ = Sum.inr d.symm` satisfy `s₁ ≠ s₂`, yet
`Φ̃(s₁, s₂) ≠ 1 + (1 / d_{s₁}) ∑_{z ∈ N_as(s₁)} Φ̃(z, s₂)` because `s₁ = s̄₂` violates the
implicit hypothesis `s₁ ≠ s̄₂` needed when applying `proposition_averagehit` to `H̃(s₁, s̄₂)`. -/
theorem errata_counterexample_lemma_averagephi {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (s_tu : WalkState G) (d : G.Dart) :
    (Sum.inr d : WalkState G) ≠ Sum.inr d.symm ∧
      potentialPhi G s_tu (Sum.inr d) (Sum.inr d.symm) ≠
        1 + (1 / (stateDegree G (Sum.inr d) : ℝ)) *
          ∑ z ∈ adjacentStates G (Sum.inr d),
            potentialPhi G s_tu z (Sum.inr d.symm) := by
  refine ⟨inr_ne_bar_inr G d, ?_⟩
  have hadj : adjacentStates G (Sum.inr d) = {Sum.inl d.toProd.2} :=
    Finset.ext fun s ↦ (mem_adjacentStates_inr_iff G d s).trans Finset.mem_singleton.symm
  rw [hadj, Finset.sum_singleton, stateDegree_inr, Nat.cast_one, div_one, one_mul]
  unfold potentialPhi
  have hbar : bar G (Sum.inr d.symm : WalkState G) = Sum.inr d := rfl
  rw [hbar, extendedHittingTime_self]
  linarith [extendedHittingTime_nonneg G (Sum.inl d.toProd.2) (Sum.inr d)]

end SanityAndErrataWitness

end

end Papers.arxiv_2305_11590

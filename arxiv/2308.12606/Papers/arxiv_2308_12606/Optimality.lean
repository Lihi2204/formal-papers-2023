module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kanti Bhunre, Tanmay Sen, Arijit
   Sarkar, "A Greedy Approach for Offering to Telecom Subscribers", arXiv:2308.12606 (v1),
   https://arxiv.org/abs/2308.12606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12606.Algorithm

/-!
# Monotonicity & Conditional Global Optimality (`arXiv:2308.12606v1`, Section 3.3)

This module formalizes the monotonicity and global optimality analysis of `GreedyOffer` from
Section 3.4 (Observation 1, Theorem 1, and Theorem 2) of
Bhunre, Sen, and Sarkar (`arXiv:2308.12606v1`).

## Main declarations

- `greedyTrace_revenue_antitone`: non-increasing monotonicity of selected subscriber revenues
  along the sequence of $\min(n, K)$ offer-receiving steps produced by `GreedyOffer`.
- `greedy_optimal_uniform_offers`: exact global optimality of `GreedyOffer` when all offer types
  carry the same denomination $\delta_0$, all subscribers share equal baseline revenue
  $(1 - \alpha_i)p_i = c_0$, and $\Delta_i(\delta_0) \ge 0$.

## Source correspondence

- `main.tex` lines 388–406 (Section 3.4, Observation 1).
- `main.tex` lines 408–454 (Theorem 1 and Theorem 2).
-/

public section

namespace Papers.arxiv_2308_12606

open scoped BigOperators

section Monotonicity

variable {ι κ : Type*}

private lemma greedyTraceAux_mem_availPairs [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) {q : ι × κ},
      q ∈ greedyTraceAux α γ p δ fuel S rem → q ∈ availPairs S rem
  | 0, _, _, _, hq => by simp at hq
  | fuel + 1, S, rem, q, hq => by
    rw [greedyTraceAux_succ] at hq
    split_ifs at hq with h
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact greedyChoice_mem α γ p δ S rem h
      · have ih :=
          greedyTraceAux_mem_availPairs α γ p δ fuel
            (S.erase (greedyChoice α γ p δ S rem h).1)
            (Function.update rem (greedyChoice α γ p δ S rem h).2
              (rem (greedyChoice α γ p δ S rem h).2 - 1)) hq
        obtain ⟨hq1, hq2⟩ := mem_availPairs.mp ih
        refine mem_availPairs.mpr ⟨Finset.mem_of_mem_erase hq1, ?_⟩
        by_cases hqj : q.2 = (greedyChoice α γ p δ S rem h).2
        · rw [hqj, Function.update_self] at hq2
          rw [hqj]
          omega
        · rw [Function.update_of_ne hqj] at hq2
          exact hq2
    · simp at hq

private lemma greedyTraceAux_head_ge_mem [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) {a b : ℕ}
      (ha : a < (greedyTraceAux α γ p δ fuel S rem).length)
      (hb : b < (greedyTraceAux α γ p δ fuel S rem).length),
      a ≤ b →
        subscriberRevenue
          (α (greedyTraceAux α γ p δ fuel S rem)[b].1)
          (γ (greedyTraceAux α γ p δ fuel S rem)[b].1)
          (p (greedyTraceAux α γ p δ fuel S rem)[b].1)
          (δ (greedyTraceAux α γ p δ fuel S rem)[b].2) ≤
        subscriberRevenue
          (α (greedyTraceAux α γ p δ fuel S rem)[a].1)
          (γ (greedyTraceAux α γ p δ fuel S rem)[a].1)
          (p (greedyTraceAux α γ p δ fuel S rem)[a].1)
          (δ (greedyTraceAux α γ p δ fuel S rem)[a].2)
  | 0, _, _, _, _, ha, _, _ => by simp at ha
  | fuel + 1, S, rem, a, b, ha, hb, hab => by
    simp only [greedyTraceAux_succ] at ha hb ⊢
    split_ifs with h
    · cases a with
      | zero =>
        cases b with
        | zero => exact le_rfl
        | succ b' =>
          simp only [dite_eq_left h, List.length_cons, List.getElem_cons_zero,
            List.getElem_cons_succ] at ha hb ⊢
          have hmem :
              (greedyTraceAux α γ p δ fuel (S.erase (greedyChoice α γ p δ S rem h).1)
                (Function.update rem (greedyChoice α γ p δ S rem h).2
                  (rem (greedyChoice α γ p δ S rem h).2 - 1)))[b'] ∈
              greedyTraceAux α γ p δ fuel (S.erase (greedyChoice α γ p δ S rem h).1)
                (Function.update rem (greedyChoice α γ p δ S rem h).2
                  (rem (greedyChoice α γ p δ S rem h).2 - 1)) :=
            List.getElem_mem _
          have hmem_avail :
              (greedyTraceAux α γ p δ fuel (S.erase (greedyChoice α γ p δ S rem h).1)
                (Function.update rem (greedyChoice α γ p δ S rem h).2
                  (rem (greedyChoice α γ p δ S rem h).2 - 1)))[b'] ∈ availPairs S rem := by
            obtain ⟨h1, h2⟩ := mem_availPairs.mp
              (greedyTraceAux_mem_availPairs α γ p δ fuel
                (S.erase (greedyChoice α γ p δ S rem h).1)
                (Function.update rem (greedyChoice α γ p δ S rem h).2
                  (rem (greedyChoice α γ p δ S rem h).2 - 1)) hmem)
            refine mem_availPairs.mpr ⟨Finset.mem_of_mem_erase h1, ?_⟩
            by_cases hqj :
                (greedyTraceAux α γ p δ fuel (S.erase (greedyChoice α γ p δ S rem h).1)
                  (Function.update rem (greedyChoice α γ p δ S rem h).2
                    (rem (greedyChoice α γ p δ S rem h).2 - 1)))[b'].2 =
                  (greedyChoice α γ p δ S rem h).2
            · rw [hqj, Function.update_self] at h2
              rw [hqj]
              omega
            · rw [Function.update_of_ne hqj] at h2
              exact h2
          exact greedyChoice_max α γ p δ S rem h hmem_avail
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          simp only [dite_eq_left h, List.length_cons, List.getElem_cons_succ] at ha hb ⊢
          exact greedyTraceAux_head_ge_mem α γ p δ fuel
            (S.erase (greedyChoice α γ p δ S rem h).1)
            (Function.update rem (greedyChoice α γ p δ S rem h).2
              (rem (greedyChoice α γ p δ S rem h).2 - 1))
            (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
            (Nat.le_of_succ_le_succ hab)
    · simp only [dite_eq_right h, List.length_nil] at ha
      omega

/-- Assigned-sequence monotonicity theorem (repaired Observation 1):
along the sequence of $\min(n, K)$ offer-receiving steps produced by `GreedyOffer`,
selected subscriber revenues are non-increasing. -/
theorem greedyTrace_revenue_antitone [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ)
    {a b : ℕ} (ha : a < (greedyTrace α γ p δ cap).length)
    (hb : b < (greedyTrace α γ p δ cap).length) (hab : a ≤ b) :
    subscriberRevenue
      (α (greedyTrace α γ p δ cap)[b].1)
      (γ (greedyTrace α γ p δ cap)[b].1)
      (p (greedyTrace α γ p δ cap)[b].1)
      (δ (greedyTrace α γ p δ cap)[b].2) ≤
    subscriberRevenue
      (α (greedyTrace α γ p δ cap)[a].1)
      (γ (greedyTrace α γ p δ cap)[a].1)
      (p (greedyTrace α γ p δ cap)[a].1)
      (δ (greedyTrace α γ p δ cap)[a].2) := by
  simp only [greedyTrace_def] at ha hb ⊢
  exact greedyTraceAux_head_ge_mem α γ p δ (Fintype.card ι) Finset.univ cap ha hb hab

end Monotonicity

section UniformOptimality

variable {ι κ : Type*}

private lemma greedyTraceAux_chosen_ge_unchosen
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (δ₀ : ℝ) (hδ : ∀ j, δ j = δ₀) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ),
      S.card ≤ fuel →
      ∀ q ∈ greedyTraceAux α γ p δ fuel S rem,
      ∀ i' ∈ S,
      (∀ r ∈ greedyTraceAux α γ p δ fuel S rem, r.1 ≠ i') →
      ∀ j : κ, 0 < rem j →
        subscriberRevenue (α i') (γ i') (p i') (δ j) ≤
          subscriberRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)
  | 0, _, _, _, _, hq, _, _, _, _, _ => by
    simp at hq
  | fuel + 1, S, rem, hcard, q, hq, i', hi'S, hnotchosen, j, hjpos => by
    rw [greedyTraceAux_succ] at hq
    split_ifs at hq with h
    · set c := greedyChoice α γ p δ S rem h
      have hc_ne_i' : c.1 ≠ i' :=
        hnotchosen c (by rw [greedyTraceAux_succ, dite_eq_left h]; exact List.mem_cons_self ..)
      have hi'_erase : i' ∈ S.erase c.1 :=
        Finset.mem_erase.mpr ⟨hc_ne_i'.symm, hi'S⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_tail
      · exact greedyChoice_max α γ p δ S rem h
          ((mem_availPairs (q := (i', j))).mpr ⟨hi'S, hjpos⟩)
      · have hcard' : (S.erase c.1).card ≤ fuel := by
          rw [Finset.card_erase_of_mem (greedyChoice_fst_mem α γ p δ S rem h)]
          omega
        have hnot_tail :
            ∀ r ∈ greedyTraceAux α γ p δ fuel (S.erase c.1)
              (Function.update rem c.2 (rem c.2 - 1)), r.1 ≠ i' := by
          intro r hr
          exact hnotchosen r
            (by rw [greedyTraceAux_succ, dite_eq_left h]; exact List.mem_cons_of_mem _ hr)
        have hq_avail :=
          greedyTraceAux_mem_availPairs α γ p δ fuel (S.erase c.1)
            (Function.update rem c.2 (rem c.2 - 1)) hq_tail
        have hq2_pos : 0 < Function.update rem c.2 (rem c.2 - 1) q.2 :=
          (mem_availPairs.mp hq_avail).2
        have ih :=
          greedyTraceAux_chosen_ge_unchosen α γ p δ δ₀ hδ fuel (S.erase c.1)
            (Function.update rem c.2 (rem c.2 - 1)) hcard' q hq_tail i' hi'_erase
            hnot_tail q.2 hq2_pos
        rw [hδ j, ← hδ q.2]
        exact ih
    · simp at hq

private lemma finset_sum_inter_add_sdiff [DecidableEq ι] (A B : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ A ∩ B, w i) + ∑ i ∈ A \ B, w i = ∑ i ∈ A, w i := by
  have hdisj : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [add_comm, ← Finset.sum_union hdisj, Finset.sdiff_union_inter]

private lemma sum_le_sum_of_card_le_and_threshold [DecidableEq ι]
    (A B : Finset ι) (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hcard : A.card ≤ B.card)
    (hA : ∀ i ∈ A \ B, w i ≤ M)
    (hB : ∀ i ∈ B \ A, M ≤ w i) :
    ∑ i ∈ A, w i ≤ ∑ i ∈ B, w i := by
  have hsplitA : ∑ i ∈ A, w i = (∑ i ∈ A ∩ B, w i) + ∑ i ∈ A \ B, w i :=
    (finset_sum_inter_add_sdiff A B w).symm
  have hsplitB : ∑ i ∈ B, w i = (∑ i ∈ B ∩ A, w i) + ∑ i ∈ B \ A, w i :=
    (finset_sum_inter_add_sdiff B A w).symm
  have hcard_diff : (A \ B).card ≤ (B \ A).card := by
    have h1 := Finset.card_inter_add_card_sdiff A B
    have h2 := Finset.card_inter_add_card_sdiff B A
    rw [Finset.inter_comm] at h2
    omega
  have hsumA_diff : ∑ i ∈ A \ B, w i ≤ ((A \ B).card : ℝ) * M := by
    calc
      ∑ i ∈ A \ B, w i ≤ ∑ _i ∈ A \ B, M := Finset.sum_le_sum hA
      _ = ((A \ B).card : ℝ) * M := by simp
  have hsumB_diff : ((B \ A).card : ℝ) * M ≤ ∑ i ∈ B \ A, w i := by
    calc
      ((B \ A).card : ℝ) * M = ∑ _i ∈ B \ A, M := by simp
      _ ≤ ∑ i ∈ B \ A, w i := Finset.sum_le_sum hB
  have hmid : ((A \ B).card : ℝ) * M ≤ ((B \ A).card : ℝ) * M :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hM
  rw [hsplitA, hsplitB, Finset.inter_comm B A]
  linarith

/-- Global optimality of `GreedyOffer` in the uniform-denomination, equal-baseline regime
(repairing Theorem 1 & Theorem 2): if all offer types have identical monetary value $\delta_0$,
all subscribers share the same no-offer baseline revenue $(1 - \alpha_i)p_i = c_0$, and
$\Delta_i(\delta_0) \ge 0$ for every subscriber, then `GreedyOffer` achieves the exact global
maximum expected revenue over all feasible assignments. -/
theorem greedy_optimal_uniform_offers [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ)
    (δ₀ c₀ : ℝ) (hδ : ∀ j, δ j = δ₀)
    (hbase : ∀ i, (1 - α i) * p i = c₀)
    (hmarg_nonneg : ∀ i, 0 ≤ marginalRevenue (α i) (γ i) (p i) δ₀) :
    IsOptimalAssignment α γ p δ cap (greedyAssignment α γ p δ cap) := by
  classical
  rw [isOptimalAssignment_iff]
  refine ⟨greedyAssignment_isFeasible α γ p δ cap, ?_⟩
  intro Y hY
  obtain ⟨hY_row, hY_col, hY_bin⟩ := (isFeasibleAssignment_iff cap Y).mp hY
  set tr := greedyTrace α γ p δ cap
  set AG : Finset ι := (tr.map Prod.fst).toFinset
  have hnodup : (tr.map Prod.fst).Nodup := by
    rw [show tr = greedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap from
      greedyTrace_def α γ p δ cap]
    exact (greedyTraceAux_fst_mem_and_nodup α γ p δ (Fintype.card ι) Finset.univ cap).2
  have hAG_card : AG.card = min (Fintype.card ι) (totalOffers cap) := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, greedyTrace_length]
  have hFG_lin :=
    totalExpectedRevenue_eq_linear α γ p δ (greedyAssignment_isFeasible α γ p δ cap)
  have hFY_lin := totalExpectedRevenue_eq_linear α γ p δ hY
  have hFG_sum :
      totalExpectedRevenue α γ p δ (greedyAssignment α γ p δ cap) =
        (∑ i, (1 - α i) * p i) + ∑ i ∈ AG, marginalRevenue (α i) (γ i) (p i) δ₀ := by
    rw [hFG_lin]
    congr 1
    have hrow : ∀ i,
        ∑ j, marginalRevenue (α i) (γ i) (p i) (δ j) * (greedyAssignment α γ p δ cap i j : ℝ) =
          if i ∈ AG then marginalRevenue (α i) (γ i) (p i) δ₀ else 0 := by
      intro i
      by_cases hi : i ∈ AG
      · have hi_map : i ∈ tr.map Prod.fst := List.mem_toFinset.mp hi
        obtain ⟨q, hq_tr, rfl⟩ := List.mem_map.mp hi_map
        have hunique : ∀ j, j ≠ q.2 → (q.1, j) ∉ tr := by
          intro j hj hmem
          obtain ⟨l1, l2, hl⟩ := List.mem_iff_append.mp hq_tr
          have hnodup' := hnodup
          rw [hl] at hmem hnodup'
          simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
            List.mem_map] at hnodup'
          simp only [List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | h2 | h3
          · exact hnodup'.2.2 q.1 ⟨(q.1, j), h1, rfl⟩ q.1 (List.mem_cons_self ..) rfl
          · exact hj (Prod.mk.inj h2).2
          · exact hnodup'.2.1.1 ⟨(q.1, j), h3, rfl⟩
        rw [Finset.sum_eq_single q.2]
        · rw [greedyAssignment_def, traceToMatrix_apply, ite_eq_left hq_tr, hδ q.2,
            ite_eq_left hi]
          simp
        · intro j _ hj
          rw [greedyAssignment_def, traceToMatrix_apply, ite_eq_right (hunique j hj)]
          simp
        · intro hmem; exact False.elim (hmem (Finset.mem_univ q.2))
      · have hnot : ∀ j, (i, j) ∉ tr := by
          intro j hm
          apply hi
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, j), hm, rfl⟩)
        rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [greedyAssignment_def, traceToMatrix_apply, ite_eq_right (hnot j)]
        simp
    simp only [hrow, Finset.sum_ite_mem, Finset.univ_inter]
  set AY : Finset ι := Finset.univ.filter fun i => ∃ j, Y i j = 1
  have hFY_sum :
      totalExpectedRevenue α γ p δ Y =
        (∑ i, (1 - α i) * p i) + ∑ i ∈ AY, marginalRevenue (α i) (γ i) (p i) δ₀ := by
    rw [hFY_lin]
    congr 1
    have hrow : ∀ i,
        ∑ j, marginalRevenue (α i) (γ i) (p i) (δ j) * (Y i j : ℝ) =
          if i ∈ AY then marginalRevenue (α i) (γ i) (p i) δ₀ else 0 := by
      intro i
      by_cases hi : i ∈ AY
      · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi).2
        have hunique : ∀ j, j ≠ j₀ → Y i j = 0 := by
          intro j hj
          by_contra hne
          have hj1 : Y i j = 1 := (hY_bin i j).resolve_left hne
          have hle := Finset.sum_le_sum_of_subset (f := fun l => Y i l)
            (Finset.subset_univ ({j₀, j} : Finset κ))
          rw [Finset.sum_pair hj.symm] at hle
          have hrow1 := hY_row i
          omega
        rw [Finset.sum_eq_single j₀]
        · rw [hj₀, hδ j₀, ite_eq_left hi]
          simp
        · intro j _ hj
          rw [hunique j hj]
          simp
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      · have hzero : ∀ j, Y i j = 0 := by
          intro j
          rcases hY_bin i j with h0 | h1
          · exact h0
          · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, h1⟩)
        rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hzero j]
        simp
    simp only [hrow, Finset.sum_ite_mem, Finset.univ_inter]
  have hAY_card : AY.card ≤ AG.card := by
    rw [hAG_card]
    refine le_min (Finset.card_le_univ AY) ?_
    have hcard_eq_sum : AY.card = ∑ i, ∑ j, Y i j := by
      have hrow_eq : ∀ i, (if i ∈ AY then 1 else 0) = ∑ j, Y i j := by
        intro i
        by_cases hi : i ∈ AY
        · obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi).2
          have hunique : ∀ j, j ≠ j₀ → Y i j = 0 := by
            intro j hj
            by_contra hne
            have hj1 : Y i j = 1 := (hY_bin i j).resolve_left hne
            have hle := Finset.sum_le_sum_of_subset (f := fun l => Y i l)
              (Finset.subset_univ ({j₀, j} : Finset κ))
            rw [Finset.sum_pair hj.symm] at hle
            have hrow1 := hY_row i
            omega
          rw [ite_eq_left hi, Finset.sum_eq_single j₀]
          · exact hj₀.symm
          · intro j _ hj; exact hunique j hj
          · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
        · have hzero : ∀ j, Y i j = 0 := by
            intro j
            rcases hY_bin i j with h0 | h1
            · exact h0
            · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, h1⟩)
          rw [ite_eq_right hi]
          exact (Finset.sum_eq_zero fun j _ => hzero j).symm
      calc
        AY.card = ∑ i : ι, if i ∈ AY then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i, ∑ j, Y i j := Finset.sum_congr rfl fun i _ => hrow_eq i
    have hcomm : (∑ i : ι, ∑ j : κ, Y i j) = ∑ j : κ, ∑ i : ι, Y i j :=
      Finset.sum_comm
    rw [hcard_eq_sum, hcomm, totalOffers_def]
    exact Finset.sum_le_sum fun j _ => hY_col j
  have hsum_le :
      ∑ i ∈ AY, marginalRevenue (α i) (γ i) (p i) δ₀ ≤
        ∑ i ∈ AG, marginalRevenue (α i) (γ i) (p i) δ₀ := by
    by_cases hAG_empty : AG = ∅
    · rw [hAG_empty] at hAY_card ⊢
      have hAY_empty : AY = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hAY_card)
      simp [hAY_empty]
    · have hAG_ne : AG.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAG_empty
      obtain ⟨imin, himin_mem, himin_le⟩ :=
        Finset.exists_min_image AG (fun i => marginalRevenue (α i) (γ i) (p i) δ₀) hAG_ne
      refine sum_le_sum_of_card_le_and_threshold AY AG
        (fun i => marginalRevenue (α i) (γ i) (p i) δ₀)
        (marginalRevenue (α imin) (γ imin) (p imin) δ₀) (hmarg_nonneg imin) hAY_card ?_ ?_
      · intro i' hi'
        obtain ⟨_, hi'notAG⟩ := Finset.mem_sdiff.mp hi'
        have himin_map : imin ∈ tr.map Prod.fst := List.mem_toFinset.mp himin_mem
        obtain ⟨q, hq_tr, rfl⟩ := List.mem_map.mp himin_map
        have hnot_tr : ∀ r ∈ tr, r.1 ≠ i' := by
          intro r hr heq
          apply hi'notAG
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, heq⟩)
        have htot_pos : 0 < totalOffers cap := by
          have hlen := greedyTrace_length α γ p δ cap
          have hpos_card : 0 < AG.card := Finset.card_pos.mpr hAG_ne
          omega
        obtain ⟨j₀, hj₀_pos⟩ : ∃ j, 0 < cap j := by
          by_contra hall
          push Not at hall
          have : totalOffers cap = 0 := by
            rw [totalOffers_def]
            exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
          omega
        have htr_aux : q ∈ greedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap := by
          dsimp only [tr] at hq_tr
          rw [← greedyTrace_def]
          exact hq_tr
        have hnot_aux :
            ∀ r ∈ greedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap, r.1 ≠ i' := by
          intro r hr
          apply hnot_tr r
          dsimp only [tr]
          rw [greedyTrace_def]
          exact hr
        have hrev :=
          greedyTraceAux_chosen_ge_unchosen α γ p δ δ₀ hδ (Fintype.card ι) Finset.univ cap (by simp)
            q htr_aux i' (Finset.mem_univ i') hnot_aux j₀ hj₀_pos
        rw [subscriberRevenue_eq_baseline_add_marginal, subscriberRevenue_eq_baseline_add_marginal,
          hbase i', hbase q.1, hδ j₀, hδ q.2] at hrev
        linarith
      · intro i hi
        exact himin_le i (Finset.mem_sdiff.mp hi).1
  linarith

end UniformOptimality

end Papers.arxiv_2308_12606

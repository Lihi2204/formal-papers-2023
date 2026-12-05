module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiongzhi Zheng, Mingming Jin, Kun He, "Two
   New Upper Bounds for the Maximum k-plex Problem", arXiv:2301.07300,
   https://arxiv.org/abs/2301.07300. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07300.RelaxGCB

import Mathlib.Algebra.Order.Field.Rat

/-!
# The RelaxPUB Bound (Section 4)

This module formalizes Section 4 of Jiongzhi Zheng, Mingming Jin, and Kun He,
*Two New Upper Bounds for the Maximum $k$-plex Problem* (`arXiv:2301.07300`), covering
DisePUB, `SelectPartition` (Algorithm 3), and `SelectUB` / RelaxPUB (Algorithm 4).

## Main definitions

* `Papers.arxiv_2301_07300.diseMetric`: the extraction quality metric
  $\mathrm{dise}(I) = |I| / ub$ (`main.tex:508`).
* `Papers.arxiv_2301_07300.betterExtraction`: exact division-free comparison implementing
  $|I_1| / ub_1 > |I_2| / ub_2 \lor (|I_1| / ub_1 = |I_2| / ub_2 \land |I_1| > |I_2|)$
  (`main.tex:527, 564`).
* `Papers.arxiv_2301_07300.selectPartition`: Algorithm 3 (`alg-SelectPartition`,
  `main.tex:516-532`).
* `Papers.arxiv_2301_07300.disePUB`: the DisePUB upper bound (`main.tex:511-514`).
* `Papers.arxiv_2301_07300.selectUB`: Algorithm 4 (`alg-Seesawing`, `main.tex:553-572`),
  computing the RelaxPUB upper bound.
* `Papers.arxiv_2301_07300.selectPartitionOps` and `selectUBOps`: exact operation counts
  matching the $O(|C| \cdot |S|)$ and $O(|C|^2 \cdot (|S| + T))$ complexity bounds
  (`main.tex:585`).

## Main results

* `Papers.arxiv_2301_07300.isUpperBoundFor_nonNeighbors_of_mem`: partition upper bound
  $\min\{|I|, \delta_k^-(S, v)\}$ for $I \subseteq C$ non-adjacent to $v \in S$
  (`main.tex:507`).
* `Papers.arxiv_2301_07300.betterExtraction_iff_diseMetric`: equivalence between
  `betterExtraction` and rational `diseMetric` comparison whenever $ub_1, ub_2 > 0$.
* `Papers.arxiv_2301_07300.selectPartition_sound`, `selectPartition_optimal`, and
  `selectPartition_eq_empty_iff`: soundness, optimality, and $\pi_0$-stopping characterization
  of Algorithm 3.
* `Papers.arxiv_2301_07300.disePUB_sound` and `omegaK_le_disePUB`: soundness of DisePUB.
* `Papers.arxiv_2301_07300.selectUB_sound`, `omegaK_le_selectUB`, and
  `selectUB_eq_relaxColoring_of_all_adj`: termination, soundness, and specialization of
  Algorithm 4 (RelaxPUB).
* `Papers.arxiv_2301_07300.selectPartitionOps_le` and `selectUBOps_le`: complexity bounds
  (`main.tex:585`).
-/

public section

namespace Papers.arxiv_2301_07300

variable {V : Type*}

/-! ### Section 4.1: Partition Bound, `dise` Metric, `SelectPartition`, and `DisePUB` -/

/-- Partition upper bound (`main.tex:507`): if `v ∈ S`, `I` is disjoint from `S`, and no
vertex of `I` is adjacent to `v`, then `I` can provide at most
`min I.card (deltaMinus G k S v)` vertices for `S`. -/
theorem isUpperBoundFor_nonNeighbors_of_mem {G : SimpleGraph V} {k : ℕ} {S I : Finset V}
    {v : V} (hvS : v ∈ S) (hdisj : Disjoint S I) (hno : ∀ u ∈ I, ¬ G.Adj v u) :
    IsUpperBoundFor G k S I (min I.card (deltaMinus G k S v)) := by
  classical
  rw [isUpperBoundFor_iff_union hdisj]
  intro A hA hP
  refine le_min (Finset.card_le_card hA) ?_
  have hnoA : ∀ u ∈ A, ¬ G.Adj v u := fun u hu ↦ hno u (hA hu)
  have hdelta : delta G A v = A.card := delta_eq_card_of_forall_not_adj hnoA
  have hle := isKPlex_union_delta_le_deltaMinus (hdisj.mono_right hA) hP
    (Finset.mem_union_left A hvS)
  rwa [hdelta] at hle

/-- The extraction quality metric $\mathrm{dise}(I) = |I| / ub$ (`main.tex:508`). -/
def diseMetric (I : Finset V) (ub : ℕ) : ℚ :=
  (I.card : ℚ) / (ub : ℚ)

/-- Division-free comparison of two candidate extractions `(I₁, ub₁)` and `(I₂, ub₂)`:
`(I₁, ub₁)` is strictly better than `(I₂, ub₂)` when $|I_1|/ub_1 > |I_2|/ub_2$, breaking ties
in favor of larger $|I_1|$ (`main.tex:527, 564`). -/
@[expose] def betterExtraction (I₁ : Finset V) (ub₁ : ℕ) (I₂ : Finset V) (ub₂ : ℕ) : Prop :=
  I₂.card * ub₁ < I₁.card * ub₂ ∨ (I₂.card * ub₁ = I₁.card * ub₂ ∧ I₂.card < I₁.card)

/-- `betterExtraction` is decidable. -/
instance instDecidableBetterExtraction (I₁ : Finset V) (ub₁ : ℕ) (I₂ : Finset V)
    (ub₂ : ℕ) : Decidable (betterExtraction I₁ ub₁ I₂ ub₂) := by
  unfold betterExtraction
  infer_instance

/-- Whenever `0 < ub₁` and `0 < ub₂`, `betterExtraction` coincides exactly with comparing
rational `diseMetric` values and breaking ties by larger set size (`main.tex:527, 564`). -/
theorem betterExtraction_iff_diseMetric {I₁ I₂ : Finset V} {ub₁ ub₂ : ℕ}
    (h1 : 0 < ub₁) (h2 : 0 < ub₂) :
    betterExtraction I₁ ub₁ I₂ ub₂ ↔
      diseMetric I₂ ub₂ < diseMetric I₁ ub₁ ∨
        (diseMetric I₂ ub₂ = diseMetric I₁ ub₁ ∧ I₂.card < I₁.card) := by
  have h1q : (0 : ℚ) < (ub₁ : ℚ) := Nat.cast_pos.mpr h1
  have h2q : (0 : ℚ) < (ub₂ : ℚ) := Nat.cast_pos.mpr h2
  have hlt : I₂.card * ub₁ < I₁.card * ub₂ ↔ diseMetric I₂ ub₂ < diseMetric I₁ ub₁ := by
    unfold diseMetric
    rw [div_lt_div_iff₀ h2q h1q]
    exact_mod_cast Iff.rfl
  have heq : I₂.card * ub₁ = I₁.card * ub₂ ↔ diseMetric I₂ ub₂ = diseMetric I₁ ub₁ := by
    unfold diseMetric
    rw [div_eq_div_iff (ne_of_gt h2q) (ne_of_gt h1q)]
    exact_mod_cast Iff.rfl
  unfold betterExtraction
  rw [hlt, heq]

/-- Any nonempty extraction is strictly better than the empty extraction `(∅, 0)`. -/
theorem betterExtraction_empty_right {I₁ : Finset V} {ub₁ : ℕ} (hne : I₁.Nonempty) :
    betterExtraction I₁ ub₁ ∅ 0 := by
  unfold betterExtraction
  right
  exact ⟨by simp, Finset.card_pos.mpr hne⟩

/-- The empty extraction `(∅, 0)` is never strictly better than any extraction. -/
theorem not_betterExtraction_empty_left (I₂ : Finset V) (ub₂ : ℕ) :
    ¬ betterExtraction ∅ 0 I₂ ub₂ := by
  unfold betterExtraction
  simp

/-- `betterExtraction` is irreflexive. -/
theorem betterExtraction_irrefl (I : Finset V) (ub : ℕ) :
    ¬ betterExtraction I ub I ub := by
  unfold betterExtraction
  simp

/-- `betterExtraction` is transitive on extractions with positive `ub` (or when comparing
against `(∅, 0)`). -/
theorem betterExtraction_trans {I₁ I₂ I₃ : Finset V} {ub₁ ub₂ ub₃ : ℕ}
    (h12 : betterExtraction I₁ ub₁ I₂ ub₂) (h23 : betterExtraction I₂ ub₂ I₃ ub₃)
    (hpos₂ : 0 < ub₂) (hne₂ : I₂.Nonempty) :
    betterExtraction I₁ ub₁ I₃ ub₃ := by
  have hcard₂ : 0 < I₂.card := Finset.card_pos.mpr hne₂
  by_cases h3 : ub₃ = 0
  · subst h3
    by_cases hI3 : I₃.card = 0
    · have hI1 : 0 < I₁.card := by
        unfold betterExtraction at h12
        rcases h12 with hlt | ⟨heq, hlt⟩
        · by_contra h0
          have h0' : I₁.card = 0 := by omega
          rw [h0'] at hlt
          simp at hlt
        · omega
      unfold betterExtraction
      right
      exact ⟨by simp [hI3], by omega⟩
    · unfold betterExtraction at h23
      rcases h23 with hlt | ⟨heq, _⟩
      · have hpos : 0 < I₃.card * ub₂ := Nat.mul_pos (by omega) hpos₂
        simp at hlt
      · have hpos : 0 < I₃.card * ub₂ := Nat.mul_pos (by omega) hpos₂
        have hzero : I₃.card * ub₂ = 0 := by simpa using heq
        omega
  · by_cases h1 : ub₁ = 0
    · subst h1
      have hI1 : 0 < I₁.card := by
        unfold betterExtraction at h12
        rcases h12 with hlt | ⟨_, hlt⟩
        · by_contra h0
          have h0' : I₁.card = 0 := by omega
          rw [h0'] at hlt
          simp at hlt
        · omega
      unfold betterExtraction
      left
      simp only [Nat.mul_zero]
      exact Nat.mul_pos hI1 (by omega)
    · rw [betterExtraction_iff_diseMetric (by omega) hpos₂] at h12
      rw [betterExtraction_iff_diseMetric hpos₂ (by omega)] at h23
      rw [betterExtraction_iff_diseMetric (by omega) (by omega)]
      rcases h12 with h12lt | ⟨h12eq, h12c⟩
      · rcases h23 with h23lt | ⟨h23eq, _⟩
        · exact Or.inl (lt_trans h23lt h12lt)
        · exact Or.inl (h23eq.symm ▸ h12lt)
      · rcases h23 with h23lt | ⟨h23eq, h23c⟩
        · exact Or.inl (h12eq ▸ h23lt)
        · exact Or.inr ⟨h23eq.trans h12eq, lt_trans h23c h12c⟩

section Algorithms

variable [DecidableEq V]

/-- Single-vertex step of Algorithm 3 (`SelectPartition`, Lines 2–6, `main.tex:524-530`). -/
@[expose] def selectPartitionStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V)
    (C : Finset V) (best : Finset V × ℕ) (v : V) : Finset V × ℕ :=
  let dm := deltaMinusComp G k S v
  if 0 < dm then
    let I := C.filter (fun u ↦ ¬ G.Adj v u)
    let ub := min I.card dm
    if betterExtraction I ub best.1 best.2 then
      (I, ub)
    else
      best
  else
    best

/-- **Algorithm 3: `SelectPartition(G, k, S, C)`** (`alg-SelectPartition`,
`main.tex:516-532`): scans vertices `v ∈ S_ord` with $\delta_k^-(S, v) > 0$ and returns the
non-neighborhood subset $I^* = C \setminus N(v)$ and bound $ub^* = \min\{|I^*|, \delta_k^-(S, v)\}$
maximizing $(\mathrm{dise}(I), |I|)$, or `(∅, 0)` if no such nonempty subset exists. -/
@[expose] def selectPartition (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : Finset V) : Finset V × ℕ :=
  S_ord.foldl (selectPartitionStep G k S_ord.toFinset C) (∅, 0)

private theorem selectPartition_foldl_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset V) (C : Finset V) (L : List V) (hLS : L.toFinset ⊆ S)
    (best₀ : Finset V × ℕ)
    (hsub₀ : best₀.1 ⊆ C)
    (hpos₀ : 0 < best₀.2 ↔ best₀.1.Nonempty)
    (hzero₀ : best₀.1 = ∅ → best₀.2 = 0)
    (hbound₀ : Disjoint S C → IsUpperBoundFor G k S best₀.1 best₀.2) :
    let res := L.foldl (selectPartitionStep G k S C) best₀
    res.1 ⊆ C ∧ (0 < res.2 ↔ res.1.Nonempty) ∧ (res.1 = ∅ → res.2 = 0) ∧
      (Disjoint S C → IsUpperBoundFor G k S res.1 res.2) ∧
      (¬ betterExtraction best₀.1 best₀.2 res.1 res.2) ∧
      (∀ v ∈ L, 0 < deltaMinus G k S v →
        let I := C.filter (fun u ↦ ¬ G.Adj v u)
        let ub := min I.card (deltaMinus G k S v)
        ¬ betterExtraction I ub res.1 res.2) := by
  induction L generalizing best₀ with
  | nil =>
    refine ⟨hsub₀, hpos₀, hzero₀, hbound₀, betterExtraction_irrefl _ _, ?_⟩
    intro v hv
    simp at hv
  | cons x xs ih =>
    have hxS : x ∈ S := hLS (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hxsS : xs.toFinset ⊆ S :=
      Finset.Subset.trans (fun v hv ↦ by simp [List.mem_toFinset.mp hv]) hLS
    dsimp only [List.foldl_cons, selectPartitionStep]
    let dm := deltaMinusComp G k S x
    let Ix := C.filter (fun u ↦ ¬ G.Adj x u)
    let ubx := min Ix.card dm
    have hdm_eq : dm = deltaMinus G k S x := deltaMinusComp_eq_deltaMinus G k S x
    split_ifs with hdm hbet
    · have hIx_ne : Ix.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hub0 : ubx = 0 := by simp [ubx, hempty]
        change betterExtraction Ix ubx best₀.1 best₀.2 at hbet
        rw [hempty, hub0] at hbet
        exact not_betterExtraction_empty_left best₀.1 best₀.2 hbet
      have hubx_pos : 0 < ubx := lt_min (Finset.card_pos.mpr hIx_ne) hdm
      have hsub1 : Ix ⊆ C := Finset.filter_subset _ C
      have hpos1 : 0 < ubx ↔ Ix.Nonempty := ⟨fun _ ↦ hIx_ne, fun _ ↦ hubx_pos⟩
      have hzero1 : Ix = ∅ → ubx = 0 := fun h ↦ by simp [ubx, h]
      have hbound1 : Disjoint S C → IsUpperBoundFor G k S Ix ubx := by
        intro hdisj
        have hno : ∀ u ∈ Ix, ¬ G.Adj x u := fun u hu ↦ (Finset.mem_filter.mp hu).2
        simpa only [ubx, hdm_eq] using
          isUpperBoundFor_nonNeighbors_of_mem hxS (hdisj.mono_right hsub1) hno
      obtain ⟨hsub2, hpos2, hzero2, hbound2, hnot1, hall⟩ :=
        ih hxsS (Ix, ubx) hsub1 hpos1 hzero1 hbound1
      have hnot0 : ¬ betterExtraction best₀.1 best₀.2
          (xs.foldl (selectPartitionStep G k S C) (Ix, ubx)).1
          (xs.foldl (selectPartitionStep G k S C) (Ix, ubx)).2 := by
        intro hcontra
        exact hnot1 (betterExtraction_trans hbet hcontra
          (by
            by_cases hb : best₀.1.Nonempty
            · exact hpos₀.mpr hb
            · rw [Finset.not_nonempty_iff_eq_empty] at hb
              rw [hb, hzero₀ hb] at hcontra
              exact absurd hcontra (not_betterExtraction_empty_left _ _))
          (by
            by_contra hb
            rw [Finset.not_nonempty_iff_eq_empty] at hb
            rw [hb, hzero₀ hb] at hcontra
            exact not_betterExtraction_empty_left _ _ hcontra))
      refine ⟨hsub2, hpos2, hzero2, hbound2, hnot0, ?_⟩
      intro v hv hvpos
      rcases List.mem_cons.mp hv with rfl | hvxs
      · change ¬ betterExtraction Ix (min Ix.card (deltaMinus G k S v)) _ _
        rw [← hdm_eq]
        exact hnot1
      · exact hall v hvxs hvpos
    · obtain ⟨hsub2, hpos2, hzero2, hbound2, hnot0, hall⟩ :=
        ih hxsS best₀ hsub₀ hpos₀ hzero₀ hbound₀
      refine ⟨hsub2, hpos2, hzero2, hbound2, hnot0, ?_⟩
      intro v hv hvpos
      rcases List.mem_cons.mp hv with rfl | hvxs
      · intro hcontra
        by_cases hIx_ne : Ix.Nonempty
        · have hubx_pos : 0 < ubx := lt_min (Finset.card_pos.mpr hIx_ne) hdm
          by_cases hb_ne : best₀.1.Nonempty
          · have hb_pos : 0 < best₀.2 := hpos₀.mpr hb_ne
            by_cases hres_ne : (xs.foldl (selectPartitionStep G k S C) best₀).1.Nonempty
            · have hres_pos : 0 < (xs.foldl (selectPartitionStep G k S C) best₀).2 :=
                hpos2.mpr hres_ne
              rw [betterExtraction_iff_diseMetric hubx_pos hb_pos] at hbet
              rw [betterExtraction_iff_diseMetric hb_pos hres_pos] at hnot0
              have hcontra' : betterExtraction Ix ubx
                  (xs.foldl (selectPartitionStep G k S C) best₀).1
                  (xs.foldl (selectPartitionStep G k S C) best₀).2 := by
                simpa only [Ix, ubx, hdm_eq] using hcontra
              rw [betterExtraction_iff_diseMetric hubx_pos hres_pos] at hcontra'
              push Not at hbet hnot0
              rcases hcontra' with hlt | ⟨heq, hc⟩
              · have h1 : diseMetric Ix ubx ≤ diseMetric best₀.1 best₀.2 := hbet.1
                have h2 : diseMetric best₀.1 best₀.2 ≤
                    diseMetric (xs.foldl (selectPartitionStep G k S C) best₀).1
                      (xs.foldl (selectPartitionStep G k S C) best₀).2 := hnot0.1
                exact absurd (lt_of_lt_of_le hlt (le_trans h1 h2)) (lt_irrefl _)
              · have h1 : diseMetric Ix ubx ≤ diseMetric best₀.1 best₀.2 := hbet.1
                have h2 : diseMetric best₀.1 best₀.2 ≤
                    diseMetric (xs.foldl (selectPartitionStep G k S C) best₀).1
                      (xs.foldl (selectPartitionStep G k S C) best₀).2 := hnot0.1
                have heq1 : diseMetric best₀.1 best₀.2 = diseMetric Ix ubx :=
                  le_antisymm (heq ▸ h2) h1
                have heq2 : diseMetric (xs.foldl (selectPartitionStep G k S C) best₀).1
                    (xs.foldl (selectPartitionStep G k S C) best₀).2 =
                    diseMetric best₀.1 best₀.2 := heq.trans heq1.symm
                have hc1 : Ix.card ≤ best₀.1.card := hbet.2 heq1
                have hc2 : best₀.1.card ≤
                    (xs.foldl (selectPartitionStep G k S C) best₀).1.card := hnot0.2 heq2
                omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hres_ne
              have hres0 := hzero2 hres_ne
              rw [hres_ne, hres0] at hnot0
              exact hnot0 (betterExtraction_empty_right hb_ne)
          · rw [Finset.not_nonempty_iff_eq_empty] at hb_ne
            rw [hb_ne, hzero₀ hb_ne] at hbet
            exact hbet (betterExtraction_empty_right hIx_ne)
        · rw [Finset.not_nonempty_iff_eq_empty] at hIx_ne
          have hcontra' : betterExtraction Ix ubx
              (xs.foldl (selectPartitionStep G k S C) best₀).1
              (xs.foldl (selectPartitionStep G k S C) best₀).2 := by
            simpa only [Ix, ubx, hdm_eq] using hcontra
          have hub0 : ubx = 0 := by simp [ubx, hIx_ne]
          rw [hIx_ne, hub0] at hcontra'
          exact not_betterExtraction_empty_left _ _ hcontra'
      · exact hall v hvxs hvpos
    · obtain ⟨hsub2, hpos2, hzero2, hbound2, hnot0, hall⟩ :=
        ih hxsS best₀ hsub₀ hpos₀ hzero₀ hbound₀
      refine ⟨hsub2, hpos2, hzero2, hbound2, hnot0, ?_⟩
      intro v hv hvpos
      rcases List.mem_cons.mp hv with rfl | hvxs
      · rw [← hdm_eq] at hvpos
        exact absurd hvpos hdm
      · exact hall v hvxs hvpos

/-- The vertex set returned by `selectPartition` is a subset of `C`. -/
theorem selectPartition_subset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    (selectPartition G k S_ord C).1 ⊆ C :=
  (selectPartition_foldl_inv G k S_ord.toFinset C S_ord (Finset.Subset.refl _) (∅, 0)
    (Finset.empty_subset C) (by simp) (by simp) (fun _ ↦ by simp)).1

/-- The upper bound returned by `selectPartition` is positive iff the returned set is
nonempty. -/
theorem selectPartition_ub_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    0 < (selectPartition G k S_ord C).2 ↔ (selectPartition G k S_ord C).1.Nonempty :=
  (selectPartition_foldl_inv G k S_ord.toFinset C S_ord (Finset.Subset.refl _) (∅, 0)
    (Finset.empty_subset C) (by simp) (by simp) (fun _ ↦ by simp)).2.1

/-- If `selectPartition` returns the empty set, its bound is `0`. -/
theorem selectPartition_ub_eq_zero_of_empty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) (hempty : (selectPartition G k S_ord C).1 = ∅) :
    (selectPartition G k S_ord C).2 = 0 :=
  (selectPartition_foldl_inv G k S_ord.toFinset C S_ord (Finset.Subset.refl _) (∅, 0)
    (Finset.empty_subset C) (by simp) (by simp) (fun _ ↦ by simp)).2.2.1 hempty

/-- **Soundness of Algorithm 3 (`SelectPartition`)** (`alg-SelectPartition`,
`main.tex:516-532`): whenever `S_ord.toFinset` and `C` are disjoint, `ub*` is a valid upper
bound on the number of vertices `I*` can provide for `S_ord.toFinset`. -/
theorem selectPartition_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S_ord : List V} {C : Finset V} (hdisj : Disjoint S_ord.toFinset C) :
    IsUpperBoundFor G k S_ord.toFinset (selectPartition G k S_ord C).1
      (selectPartition G k S_ord C).2 :=
  (selectPartition_foldl_inv G k S_ord.toFinset C S_ord (Finset.Subset.refl _) (∅, 0)
    (Finset.empty_subset C) (by simp) (by simp) (fun _ ↦ by simp)).2.2.2.1 hdisj

/-- **Optimality of Algorithm 3 (`SelectPartition`)** (`main.tex:511, 527`): no vertex
`v ∈ S_ord` with `deltaMinus > 0` yields a strictly better extraction than
`selectPartition G k S_ord C`. -/
theorem selectPartition_optimal (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) {v : V} (hv : v ∈ S_ord.toFinset)
    (hvpos : 0 < deltaMinus G k S_ord.toFinset v) :
    let I := C.filter (fun u ↦ ¬ G.Adj v u)
    let ub := min I.card (deltaMinus G k S_ord.toFinset v)
    ¬ betterExtraction I ub (selectPartition G k S_ord C).1 (selectPartition G k S_ord C).2 :=
  (selectPartition_foldl_inv G k S_ord.toFinset C S_ord (Finset.Subset.refl _) (∅, 0)
    (Finset.empty_subset C) (by simp) (by simp) (fun _ ↦ by simp)).2.2.2.2.2
    v (List.mem_toFinset.mp hv) hvpos

/-- Characterization of the remaining set $\pi_0$ (`main.tex:514`): `selectPartition` returns
`∅` if and only if every `v ∈ S_ord` with `0 < deltaMinus` is adjacent to all vertices in
`C`. -/
theorem selectPartition_eq_empty_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    (selectPartition G k S_ord C).1 = ∅ ↔
      ∀ v ∈ S_ord.toFinset, 0 < deltaMinus G k S_ord.toFinset v → ∀ u ∈ C, G.Adj v u := by
  constructor
  · intro hempty v hv hvpos u hu
    by_contra hnadj
    have hopt := selectPartition_optimal G k S_ord C hv hvpos
    dsimp only at hopt
    have hub0 := selectPartition_ub_eq_zero_of_empty G k S_ord C hempty
    rw [hempty, hub0] at hopt
    have hne : (C.filter (fun w ↦ ¬ G.Adj v w)).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu, hnadj⟩⟩
    exact hopt (betterExtraction_empty_right hne)
  · intro hall
    -- Every step sees I = ∅ and leaves (∅, 0) unchanged
    suffices h : ∀ L : List V, L.toFinset ⊆ S_ord.toFinset →
        (L.foldl (selectPartitionStep G k S_ord.toFinset C) (∅, 0)) = (∅, 0) by
      exact congrArg Prod.fst (h S_ord (Finset.Subset.refl _))
    intro L hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.foldl_cons, selectPartitionStep]
      have hxS : x ∈ S_ord.toFinset := hL (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hxsS : xs.toFinset ⊆ S_ord.toFinset :=
        Finset.Subset.trans (fun v hv ↦ by simp [List.mem_toFinset.mp hv]) hL
      split_ifs with hdm hbet
      · have hIempty : C.filter (fun u ↦ ¬ G.Adj x u) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
          intro hu
          exact hall x hxS (by rwa [← deltaMinusComp_eq_deltaMinus]) u hu
        simp only [hIempty, Finset.card_empty, Nat.zero_min] at hbet
        exact absurd hbet (not_betterExtraction_empty_left ∅ 0)
      · exact ih hxsS
      · exact ih hxsS

/-- Strictly decreasing cardinality helper for removing a nonempty subset `I ⊆ C`. -/
private theorem sdiff_card_lt {C I : Finset V} (hsub : I ⊆ C) (hne : I.Nonempty) :
    (C \ I).card < C.card := by
  have hss : C \ I ⊂ C := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    obtain ⟨x, hxI⟩ := hne
    have hxC : x ∈ C := hsub hxI
    rw [← heq] at hxC
    exact (Finset.mem_sdiff.mp hxC).2 hxI
  exact Finset.card_lt_card hss

/-- Candidate-side upper bound accumulator for `DisePUB` (`main.tex:511-514`). -/
def disePUBAux (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : Finset V) : ℕ :=
  let res := selectPartition G k S_ord C
  if res.1.Nonempty then
    res.2 + disePUBAux G k S_ord (C \ res.1)
  else
    C.card
termination_by C.card
decreasing_by
  exact sdiff_card_lt (selectPartition_subset G k S_ord C) (by assumption)

/-- The **DisePUB** upper bound (`main.tex:506-515`): iteratively extracts partitions via
`SelectPartition` and adds `|π₀|` for the remaining vertices. -/
def disePUB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : Finset V) : ℕ :=
  S_ord.toFinset.card + disePUBAux G k S_ord C

/-- Equation lemma for `disePUB`. -/
theorem disePUB_eq_card_add (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    disePUB G k S_ord C = S_ord.toFinset.card + disePUBAux G k S_ord C := by
  rfl

/-- Unrolling equation for `disePUBAux`. -/
theorem disePUBAux_unfold (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    disePUBAux G k S_ord C =
      let res := selectPartition G k S_ord C
      if res.1.Nonempty then
        res.2 + disePUBAux G k S_ord (C \ res.1)
      else
        C.card := by
  conv_lhs => unfold disePUBAux

/-- `disePUBAux` yields a valid upper bound on the number of vertices `C` can provide for
`S_ord.toFinset`. -/
theorem disePUBAux_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : Finset V) (hdisj : Disjoint S_ord.toFinset C) :
    IsUpperBoundFor G k S_ord.toFinset C (disePUBAux G k S_ord C) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    unfold disePUBAux
    dsimp only
    let res := selectPartition G k S_ord C
    split_ifs with hne
    · have hsub : res.1 ⊆ C := selectPartition_subset G k S_ord C
      have hlt : (C \ res.1).card < n := by
        rw [← hn]
        exact sdiff_card_lt hsub hne
      have hUB1 : IsUpperBoundFor G k S_ord.toFinset res.1 res.2 :=
        selectPartition_sound G k hdisj
      have hUB2 : IsUpperBoundFor G k S_ord.toFinset (C \ res.1)
          (disePUBAux G k S_ord (C \ res.1)) :=
        ih (C \ res.1).card hlt (C \ res.1) (hdisj.mono_right Finset.sdiff_subset) rfl
      have hcov : C ⊆ res.1 ∪ (C \ res.1) := by
        intro v hv
        by_cases hvI : v ∈ res.1
        · exact Finset.mem_union_left _ hvI
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
      exact isUpperBoundFor_subset (isUpperBoundFor_union hUB1 hUB2) hcov
    · exact isUpperBoundFor_card G k S_ord.toFinset C

/-- **Soundness of `DisePUB`** (`main.tex:506-515`): every $k$-plex `P` extending
`S_ord.toFinset` inside `S_ord.toFinset ∪ C` has size at most `disePUB G k S_ord C`. -/
theorem disePUB_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S_ord : List V} {C : Finset V} (hdisj : Disjoint S_ord.toFinset C)
    {P : Finset V} (hSP : S_ord.toFinset ⊆ P)
    (hcov : ∀ v ∈ P, v ∈ S_ord.toFinset ∨ v ∈ C) (hP : IsKPlex G k P) :
    P.card ≤ disePUB G k S_ord C :=
  (disePUBAux_sound G k S_ord C hdisj).card_le hSP hcov hP

/-- For any valid candidate set `C`, `omegaK G k S_ord.toFinset ≤ disePUB G k S_ord C`. -/
theorem omegaK_le_disePUB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S_ord : List V} {C : Finset V} (hC : IsValidCandidateSet G k S_ord.toFinset C) :
    omegaK G k S_ord.toFinset ≤ disePUB G k S_ord C :=
  omegaK_le_of_isUpperBoundFor hC (disePUBAux_sound G k S_ord C hC.disjoint)

/-! ### Section 4.3: Combining RelaxGCB and DisePUB (`SelectUB` / RelaxPUB, Algorithm 4) -/

/-- When `TryColor` does not beat `SelectPartition` on a nonempty `C`, the partition set `I_P`
must be nonempty (preventing an infinite loop in Algorithm 4). -/
private theorem selectPartition_nonempty_of_not_better (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (S_ord : List V) {C : List V} (hC : C ≠ [])
    (hnot : ¬ betterExtraction (tryColor G k S_ord.toFinset C).1
        (tryColor G k S_ord.toFinset C).2
        (selectPartition G k S_ord C.toFinset).1
        (selectPartition G k S_ord C.toFinset).2) :
    (selectPartition G k S_ord C.toFinset).1.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hub0 := selectPartition_ub_eq_zero_of_empty G k S_ord C.toFinset hempty
  rw [hempty, hub0] at hnot
  exact hnot (betterExtraction_empty_right (tryColor_nonempty G k S_ord.toFinset hC))

/-- Candidate-side upper bound accumulator for Algorithm 4 (`SelectUB` / RelaxPUB). -/
def selectUBAux (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : List V) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let L := x :: xs
    let resC := tryColor G k S_ord.toFinset L
    let resP := selectPartition G k S_ord L.toFinset
    if betterExtraction resC.1 resC.2 resP.1 resP.2 then
      let C' := L.filter (fun v ↦ decide (v ∉ resC.1))
      resC.2 + selectUBAux G k S_ord C'
    else
      let C' := L.filter (fun v ↦ decide (v ∉ resP.1))
      resP.2 + selectUBAux G k S_ord C'
termination_by C.length
decreasing_by
  · exact filter_notMem_length_lt (tryColor_subset G k S_ord.toFinset (x :: xs))
      (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs))
  · exact filter_notMem_length_lt (selectPartition_subset G k S_ord (x :: xs).toFinset)
      (selectPartition_nonempty_of_not_better G k S_ord (List.cons_ne_nil x xs) (by assumption))

/-- **Algorithm 4: `SelectUB(G, k, S, C)` (RelaxPUB)** (`alg-Seesawing`,
`main.tex:553-572`): iteratively runs both `TryColor` and `SelectPartition`, chooses the
better extraction under `betterExtraction` (rational `dise` metric with larger-set tie-break),
removes it from `C`, and accumulates the bound. -/
def selectUB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : List V) : ℕ :=
  S_ord.toFinset.card + selectUBAux G k S_ord C

/-- Equation lemma for `selectUB`. -/
theorem selectUB_eq_card_add (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord C : List V) :
    selectUB G k S_ord C = S_ord.toFinset.card + selectUBAux G k S_ord C := by
  rfl

/-- `selectUBAux` on the empty candidate list is `0`. -/
@[simp]
theorem selectUBAux_nil (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V) :
    selectUBAux G k S_ord [] = 0 := by
  unfold selectUBAux
  rfl

/-- Unrolling equation for `selectUBAux` on a nonempty candidate list. -/
theorem selectUBAux_cons (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (x : V) (xs : List V) :
    selectUBAux G k S_ord (x :: xs) =
      let L := x :: xs
      let resC := tryColor G k S_ord.toFinset L
      let resP := selectPartition G k S_ord L.toFinset
      if betterExtraction resC.1 resC.2 resP.1 resP.2 then
        resC.2 + selectUBAux G k S_ord (L.filter (fun v ↦ decide (v ∉ resC.1)))
      else
        resP.2 + selectUBAux G k S_ord (L.filter (fun v ↦ decide (v ∉ resP.1))) := by
  conv_lhs => unfold selectUBAux

/-- `selectUBAux` yields a valid upper bound on the number of vertices `C` can provide for
`S_ord.toFinset`. -/
theorem selectUBAux_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord : List V)
    (C : List V) (hdisj : Disjoint S_ord.toFinset C.toFinset) :
    IsUpperBoundFor G k S_ord.toFinset C.toFinset (selectUBAux G k S_ord C) := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp
    | cons x xs =>
      unfold selectUBAux
      dsimp only
      let L := x :: xs
      let resC := tryColor G k S_ord.toFinset L
      let resP := selectPartition G k S_ord L.toFinset
      split_ifs with hbet
      · let C' := L.filter (fun v ↦ decide (v ∉ resC.1))
        have hlt : C'.length < n := by
          rw [← hn]
          exact filter_notMem_length_lt (tryColor_subset G k S_ord.toFinset L)
            (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs))
        have hC'_sub : C'.toFinset ⊆ L.toFinset := by
          intro v hv
          simp only [C', List.mem_toFinset, List.mem_filter] at hv ⊢
          exact hv.1
        have hUB1 : IsUpperBoundFor G k S_ord.toFinset resC.1 resC.2 :=
          tryColor_sound G k hdisj
        have hUB2 : IsUpperBoundFor G k S_ord.toFinset C'.toFinset (selectUBAux G k S_ord C') :=
          ih C'.length hlt C' (hdisj.mono_right hC'_sub) rfl
        have hcov : L.toFinset ⊆ resC.1 ∪ C'.toFinset := by
          intro v hv
          by_cases hvI : v ∈ resC.1
          · exact Finset.mem_union_left _ hvI
          · refine Finset.mem_union_right _ ?_
            simp only [C', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_toFinset.mp hv, hvI⟩
        exact isUpperBoundFor_subset (isUpperBoundFor_union hUB1 hUB2) hcov
      · let C' := L.filter (fun v ↦ decide (v ∉ resP.1))
        have hPne : resP.1.Nonempty :=
          selectPartition_nonempty_of_not_better G k S_ord (List.cons_ne_nil x xs) hbet
        have hlt : C'.length < n := by
          rw [← hn]
          exact filter_notMem_length_lt (selectPartition_subset G k S_ord L.toFinset) hPne
        have hC'_sub : C'.toFinset ⊆ L.toFinset := by
          intro v hv
          simp only [C', List.mem_toFinset, List.mem_filter] at hv ⊢
          exact hv.1
        have hUB1 : IsUpperBoundFor G k S_ord.toFinset resP.1 resP.2 :=
          selectPartition_sound G k hdisj
        have hUB2 : IsUpperBoundFor G k S_ord.toFinset C'.toFinset (selectUBAux G k S_ord C') :=
          ih C'.length hlt C' (hdisj.mono_right hC'_sub) rfl
        have hcov : L.toFinset ⊆ resP.1 ∪ C'.toFinset := by
          intro v hv
          by_cases hvI : v ∈ resP.1
          · exact Finset.mem_union_left _ hvI
          · refine Finset.mem_union_right _ ?_
            simp only [C', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_toFinset.mp hv, hvI⟩
        exact isUpperBoundFor_subset (isUpperBoundFor_union hUB1 hUB2) hcov

/-- **Soundness of Algorithm 4 (`SelectUB` / RelaxPUB)** (`alg-Seesawing`,
`main.tex:553-572`): every $k$-plex `P` extending `S_ord.toFinset` inside
`S_ord.toFinset ∪ C` has size at most `selectUB G k S_ord C`. -/
theorem selectUB_sound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S_ord C : List V} (hdisj : Disjoint S_ord.toFinset C.toFinset)
    {P : Finset V} (hSP : S_ord.toFinset ⊆ P)
    (hcov : ∀ v ∈ P, v ∈ S_ord.toFinset ∨ v ∈ C) (hP : IsKPlex G k P) :
    P.card ≤ selectUB G k S_ord C := by
  have hcov' : ∀ v ∈ P, v ∈ S_ord.toFinset ∨ v ∈ C.toFinset :=
    fun v hv ↦ (hcov v hv).imp_right List.mem_toFinset.mpr
  exact (selectUBAux_sound G k S_ord C hdisj).card_le hSP hcov' hP

/-- For any valid candidate set `C`, `omegaK G k S_ord.toFinset ≤ selectUB G k S_ord C`. -/
theorem omegaK_le_selectUB (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {S_ord C : List V} (hC : IsValidCandidateSet G k S_ord.toFinset C.toFinset) :
    omegaK G k S_ord.toFinset ≤ selectUB G k S_ord C :=
  omegaK_le_of_isUpperBoundFor hC (selectUBAux_sound G k S_ord C hC.disjoint)

/-- When every `v ∈ S_ord` with positive `deltaMinus` is adjacent to all vertices of `C`
(the $\pi_0$ regime where PUB cannot extract any subset), `selectUB` coincides identically
with `relaxColoring` (`main.tex:514, 550`). -/
theorem selectUB_eq_relaxColoring_of_all_adj (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord C : List V)
    (hall : ∀ v ∈ S_ord.toFinset, 0 < deltaMinus G k S_ord.toFinset v →
      ∀ u ∈ C.toFinset, G.Adj v u) :
    selectUB G k S_ord C = relaxColoring G k S_ord.toFinset C := by
  unfold selectUB
  rw [relaxColoring_eq_card_add]
  congr 1
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp
    | cons x xs =>
      unfold selectUBAux
      rw [relaxColoringAux_cons]
      dsimp only
      let L := x :: xs
      have hPempty : (selectPartition G k S_ord L.toFinset).1 = ∅ :=
        (selectPartition_eq_empty_iff G k S_ord L.toFinset).mpr hall
      have hPub0 : (selectPartition G k S_ord L.toFinset).2 = 0 :=
        selectPartition_ub_eq_zero_of_empty G k S_ord L.toFinset hPempty
      have hbet : betterExtraction (tryColor G k S_ord.toFinset L).1
          (tryColor G k S_ord.toFinset L).2
          (selectPartition G k S_ord L.toFinset).1
          (selectPartition G k S_ord L.toFinset).2 := by
        rw [hPempty, hPub0]
        exact betterExtraction_empty_right
          (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs))
      split_ifs with hcond
      · congr 1
        let C' := L.filter (fun v ↦ decide (v ∉ (tryColor G k S_ord.toFinset L).1))
        have hlt : C'.length < n := by
          rw [← hn]
          exact filter_notMem_length_lt (tryColor_subset G k S_ord.toFinset L)
            (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs))
        refine ih C'.length hlt C' ?_ rfl
        intro v hv hvpos u hu
        have huL : u ∈ L.toFinset := by
          simp only [C', List.mem_toFinset, List.mem_filter] at hu
          exact List.mem_toFinset.mpr hu.1
        exact hall v hv hvpos u huL
      · exact absurd hbet hcond

/-! ### Exact Operation-Count Complexity Bounds (`main.tex:585`) -/

/-- Exact count of candidate-vertex adjacency checks executed by `SelectPartition(G, k, S, C)`
(`main.tex:585`). -/
def selectPartitionOps (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) : ℕ :=
  S_ord.foldl (fun ops v ↦
    if 0 < deltaMinusComp G k S_ord.toFinset v then ops + C.card else ops) 0

omit [DecidableEq V] in
private theorem foldl_selectPartitionOps_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S : Finset V) (C : Finset V) (L : List V) (acc : ℕ) :
    L.foldl (fun ops v ↦ if 0 < deltaMinusComp G k S v then ops + C.card else ops) acc ≤
      acc + L.length * C.card := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons, List.length_cons]
    split_ifs
    · have h := ih (acc + C.card)
      have hmul : (xs.length + 1) * C.card = xs.length * C.card + C.card := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have h := ih acc
      have hmul : (xs.length + 1) * C.card = xs.length * C.card + C.card := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Time-complexity operation bound for `SelectPartition`** (`main.tex:585`):
`SelectPartition` performs at most `|S| * |C|` adjacency checks ($O(|C| \cdot |S|)$). -/
theorem selectPartitionOps_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord : List V) (C : Finset V) :
    selectPartitionOps G k S_ord C ≤ S_ord.length * C.card := by
  unfold selectPartitionOps
  have h := foldl_selectPartitionOps_le G k S_ord.toFinset C S_ord 0
  omega

/-- Exact total work count of `SelectUB(G, k, S, C)` when each neighborhood intersection in
`TryColor` costs `T` and each candidate adjacency check in `SelectPartition` costs `1`
(`main.tex:585`). -/
def selectUBOps (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S_ord C : List V)
    (T : ℕ) : ℕ :=
  match C with
  | [] => 0
  | x :: xs =>
    let L := x :: xs
    let resC := tryColor G k S_ord.toFinset L
    let resP := selectPartition G k S_ord L.toFinset
    let stepOps := selectPartitionOps G k S_ord L.toFinset +
      tryColorIntersectOps G k S_ord.toFinset L * T
    if betterExtraction resC.1 resC.2 resP.1 resP.2 then
      let C' := L.filter (fun v ↦ decide (v ∉ resC.1))
      stepOps + selectUBOps G k S_ord C' T
    else
      let C' := L.filter (fun v ↦ decide (v ∉ resP.1))
      stepOps + selectUBOps G k S_ord C' T
termination_by C.length
decreasing_by
  · exact filter_notMem_length_lt (tryColor_subset G k S_ord.toFinset (x :: xs))
      (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs))
  · exact filter_notMem_length_lt (selectPartition_subset G k S_ord (x :: xs).toFinset)
      (selectPartition_nonempty_of_not_better G k S_ord (List.cons_ne_nil x xs) (by assumption))

/-- **Time-complexity operation bound for `SelectUB`** (`main.tex:585`):
`SelectUB` performs at most `|C|^2 * (|S| + 3 * T)` work, proving the
$O(|C|^2 \cdot (|S| + T))$ time complexity bound. -/
theorem selectUBOps_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (S_ord C : List V) (T : ℕ) :
    selectUBOps G k S_ord C T ≤ C.length * C.length * (S_ord.length + 3 * T) := by
  induction hn : C.length using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    cases C with
    | nil =>
      simp [selectUBOps]
    | cons x xs =>
      unfold selectUBOps
      dsimp only
      let L := x :: xs
      let B := S_ord.length + 3 * T
      have hcard_le : L.toFinset.card ≤ n := by
        rw [← hn]
        exact List.toFinset_card_le L
      have hstep : selectPartitionOps G k S_ord L.toFinset +
          tryColorIntersectOps G k S_ord.toFinset L * T ≤ n * B := by
        have h1 : selectPartitionOps G k S_ord L.toFinset ≤ S_ord.length * n :=
          le_trans (selectPartitionOps_le G k S_ord L.toFinset)
            (Nat.mul_le_mul_left S_ord.length hcard_le)
        have h2 : tryColorIntersectOps G k S_ord.toFinset L * T ≤ 3 * n * T := by
          have hc := tryColorIntersectOps_le G k S_ord.toFinset L
          rw [hn] at hc
          exact Nat.mul_le_mul_right T hc
        have hcalc : S_ord.length * n + 3 * n * T = n * B := by
          dsimp only [B]
          rw [Nat.mul_add, Nat.mul_comm S_ord.length n]
          have h3 : 3 * n * T = n * (3 * T) := by
            rw [Nat.mul_comm 3 n, Nat.mul_assoc]
          rw [h3]
        omega
      have hstep_comb : ∀ C' : List V, C'.length < n →
          selectPartitionOps G k S_ord L.toFinset +
            tryColorIntersectOps G k S_ord.toFinset L * T +
            selectUBOps G k S_ord C' T ≤ n * n * B := by
        intro C' hlt
        have hrec : selectUBOps G k S_ord C' T ≤ C'.length * C'.length * B :=
          ih C'.length hlt C' rfl
        have hquad : C'.length * C'.length * B ≤ (n - 1) * n * B := by
          have hle1 : C'.length ≤ n - 1 := by omega
          have hle2 : C'.length ≤ n := by omega
          exact Nat.mul_le_mul_right B (Nat.mul_le_mul hle1 hle2)
        have hpos : 1 ≤ n := by omega
        have hsum : n * B + (n - 1) * n * B = n * n * B := by
          calc
            n * B + (n - 1) * n * B = 1 * n * B + (n - 1) * n * B := by simp
            _ = (1 + (n - 1)) * n * B := by
              rw [Nat.add_mul 1 (n - 1) n, Nat.add_mul]
            _ = n * n * B := by rw [Nat.add_sub_of_le hpos]
        omega
      split_ifs with hbet
      · exact hstep_comb _ (by
          rw [← hn]
          exact filter_notMem_length_lt (tryColor_subset G k S_ord.toFinset L)
            (tryColor_nonempty G k S_ord.toFinset (List.cons_ne_nil x xs)))
      · exact hstep_comb _ (by
          rw [← hn]
          exact filter_notMem_length_lt (selectPartition_subset G k S_ord L.toFinset)
            (selectPartition_nonempty_of_not_better G k S_ord (List.cons_ne_nil x xs) hbet))

end Algorithms

end Papers.arxiv_2301_07300

end

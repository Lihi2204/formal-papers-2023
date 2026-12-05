module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ClusterCountingAux

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cluster Counting Process Convergence (Sections 4 and 6, Theorem 2)

Formalizes countable rational box-union sandwiching and Theorem 2 (`\label{thm:clusterconvergence}`,
Eqs. `\eqref{eq:clusterconv1}` and `\eqref{eq:clusterconv2}`) of Mads Stehr and Anders
Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields* (`arXiv:2301.10113v1`),
under standard Lean axioms.

## Main declarations
* **Theorem 2 (`thm:clusterconvergence`)**: `thm_clusterConvergence_box`,
  `thm_clusterConvergence_prox`, `thm_clusterConvergence_box_ergodic`,
  `thm_clusterConvergence_prox_ergodic`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 3. Countable Rational Box-Union Sandwiching Helpers -/

section RationalSandwiching

variable {d : ℕ}

private abbrev RatBox (d : ℕ) := (Fin d → ℚ) × (Fin d → ℚ)

private def ratHalfOpenBox (b : RatBox d) : Set (Fin d → ℝ) :=
  halfOpenIocBox (fun i ↦ (b.1 i : ℝ)) (fun i ↦ (b.2 i : ℝ))

private def ratUnionInter (C : Set (Fin d → ℝ)) (F : Finset (RatBox d)) : Set (Fin d → ℝ) :=
  (⋃ b ∈ F, ratHalfOpenBox b) ∩ C

private lemma volume_frontier_halfOpenIocBox (a b : Fin d → ℝ) :
    volume (frontier (halfOpenIocBox a b)) = 0 := by
  by_cases hlt : ∀ i, a i < b i
  · have hcl : closure (halfOpenIocBox a b) ⊆ Set.univ.pi fun i ↦ Set.Icc (a i) (b i) :=
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc).closure_subset_iff.mpr fun _ hx i _ ↦
        Ioc_subset_Icc_self (mem_halfOpenIocBox.mp hx i)
    have hint : (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) ⊆ interior (halfOpenIocBox a b) :=
      interior_maximal (fun _ hx ↦ mem_halfOpenIocBox.mpr fun i ↦
        Ioo_subset_Ioc_self (hx i (mem_univ i))) (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    have hfr : frontier (halfOpenIocBox a b) ⊆
        (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) \ (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) :=
      fun x ⟨hxcl, hxint⟩ ↦ ⟨hcl hxcl, fun hxoo ↦ hxint (hint hxoo)⟩
    have hfin : volume (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) ≠ ∞ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun _ _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hvol_eq : volume (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) =
        volume (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
      rw [volume_pi_pi, volume_pi_pi]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [Real.volume_Icc, Real.volume_Ioo]
    refine measure_mono_null hfr ?_
    rw [measure_sdiff (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet hfin, hvol_eq, tsub_self]
  · have hemp : halfOpenIocBox a b = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      hlt fun i ↦ (mem_halfOpenIocBox.mp hx i).1.trans_le (mem_halfOpenIocBox.mp hx i).2
    rw [hemp, frontier_empty, measure_empty]

private lemma volume_frontier_ratUnionInter {C : Set (Fin d → ℝ)}
    (hCfr : volume (frontier C) = 0) (F : Finset (RatBox d)) :
    volume (frontier (ratUnionInter C F)) = 0 := by
  have hfrU : frontier (⋃ b ∈ F, ratHalfOpenBox b) ⊆ ⋃ b ∈ F, frontier (ratHalfOpenBox b) := by
    intro x ⟨hxcl, hxint⟩
    rw [Finset.closure_biUnion] at hxcl
    rcases Set.mem_iUnion₂.mp hxcl with ⟨b, hbF, hxb⟩
    exact Set.mem_iUnion₂.mpr ⟨b, hbF, hxb,
      fun h ↦ hxint (interior_mono (Set.subset_biUnion_of_mem hbF) h)⟩
  have hU0 : volume (frontier (⋃ b ∈ F, ratHalfOpenBox b)) = 0 :=
    measure_mono_null hfrU (measure_biUnion_null_iff F.countable_toSet |>.mpr fun b _ ↦
      volume_frontier_halfOpenIocBox _ _)
  exact measure_mono_null ((frontier_inter_subset _ _).trans
    (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
    (measure_union_null hU0 hCfr)

private lemma volume_real_halfOpenIocBox {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    volume.real (halfOpenIocBox a b) = ∏ i : Fin d, (b i - a i) := by
  rw [Measure.real, halfOpenIocBox_def, Real.volume_pi_Ioc,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i).le)

private lemma exists_ratBox_sandwich [NeZero d] {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {η : ℝ} (hη : 0 < η) :
    ∃ (b_in b_out : RatBox d),
      (∀ i, b_in.1 i < b_in.2 i) ∧ (∀ i, b_out.1 i < b_out.2 i) ∧
      ratHalfOpenBox b_in ⊆ halfOpenIocBox a b ∧ halfOpenIocBox a b ⊆ ratHalfOpenBox b_out ∧
      volume.real (halfOpenIocBox a b \ ratHalfOpenBox b_in) < η ∧
      volume.real (ratHalfOpenBox b_out \ halfOpenIocBox a b) < η := by
  let volProd : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun p ↦ ∏ i : Fin d, (p.2 i - p.1 i)
  have hcont : Continuous volProd := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦ (b i - a i) / 3
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by linarith [hab i]
  let δ' : ℝ := min δ m
  have hδ' : 0 < δ' := lt_min hδ hm
  have hin (i : Fin d) : ∃ p q : ℚ, a i < (p : ℝ) ∧ (p : ℝ) < a i + δ' ∧
      b i - δ' < (q : ℝ) ∧ (q : ℝ) < b i := by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_add_of_pos_right (a i) hδ')
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (b i) hδ')
    exact ⟨p, q, hp1, hp2, hq1, hq2⟩
  have hout (i : Fin d) : ∃ p q : ℚ, a i - δ' < (p : ℝ) ∧ (p : ℝ) < a i ∧
      b i < (q : ℝ) ∧ (q : ℝ) < b i + δ' := by
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self (a i) hδ')
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (b i) hδ')
    exact ⟨p, q, hp1, hp2, hq1, hq2⟩
  choose p_in q_in hp_in1 hp_in2 hq_in1 hq_in2 using hin
  choose p_out q_out hp_out1 hp_out2 hq_out1 hq_out2 using hout
  have hlt_in (i : Fin d) : (p_in i : ℝ) < (q_in i : ℝ) := by
    have hle : δ' ≤ (b i - a i) / 3 :=
      (min_le_right δ m).trans (Finset.inf'_le (f := fun j : Fin d ↦ (b j - a j) / 3)
        (Finset.mem_univ i))
    linarith [hp_in2 i, hq_in1 i]
  have hlt_out (i : Fin d) : (p_out i : ℝ) < (q_out i : ℝ) :=
    (hp_out2 i).trans ((hab i).trans (hq_out1 i))
  have hsub_in : ratHalfOpenBox (p_in, q_in) ⊆ halfOpenIocBox a b := fun x hx ↦
    mem_halfOpenIocBox.mpr fun i ↦
      let hxi := mem_halfOpenIocBox.mp hx i
      ⟨(hp_in1 i).trans hxi.1, hxi.2.trans (hq_in2 i).le⟩
  have hsub_out : halfOpenIocBox a b ⊆ ratHalfOpenBox (p_out, q_out) := fun x hx ↦
    mem_halfOpenIocBox.mpr fun i ↦
      let hxi := mem_halfOpenIocBox.mp hx i
      ⟨(hp_out2 i).trans hxi.1, hxi.2.trans (hq_out1 i).le⟩
  have hdist_in : dist ((fun i ↦ (p_in i : ℝ)), (fun i ↦ (q_in i : ℝ))) (a, b) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [Real.dist_eq, abs_lt]
    · exact ⟨by linarith [hp_in1 i], by linarith [hp_in2 i, min_le_left δ m]⟩
    · exact ⟨by linarith [hq_in1 i, min_le_left δ m], by linarith [hq_in2 i]⟩
  have hdist_out : dist ((fun i ↦ (p_out i : ℝ)), (fun i ↦ (q_out i : ℝ))) (a, b) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [Real.dist_eq, abs_lt]
    · exact ⟨by linarith [hp_out1 i, min_le_left δ m], by linarith [hp_out2 i]⟩
    · exact ⟨by linarith [hq_out1 i], by linarith [hq_out2 i, min_le_left δ m]⟩
  have hvol_in : volume.real (halfOpenIocBox a b \ ratHalfOpenBox (p_in, q_in)) < η := by
    rw [measureReal_sdiff (μ := (volume : Measure (Fin d → ℝ))) hsub_in
      (measurableSet_halfOpenIocBox _ _)
      ((measure_mono subset_closure).trans_lt
        (isCompact_closure_halfOpenIocBox a b).measure_lt_top).ne,
      volume_real_halfOpenIocBox hab, ratHalfOpenBox, volume_real_halfOpenIocBox hlt_in]
    have hb := hball hdist_in; rw [Real.dist_eq, abs_lt] at hb; dsimp [volProd] at hb; linarith
  have hvol_out : volume.real (ratHalfOpenBox (p_out, q_out) \ halfOpenIocBox a b) < η := by
    rw [measureReal_sdiff (μ := (volume : Measure (Fin d → ℝ))) hsub_out
      (measurableSet_halfOpenIocBox _ _)
      ((measure_mono subset_closure).trans_lt
        (isCompact_closure_halfOpenIocBox _ _).measure_lt_top).ne,
      volume_real_halfOpenIocBox hab, ratHalfOpenBox, volume_real_halfOpenIocBox hlt_out]
    have hb := hball hdist_out; rw [Real.dist_eq, abs_lt] at hb; dsimp [volProd] at hb; linarith
  exact ⟨(p_in, q_in), (p_out, q_out), fun i ↦ Rat.cast_lt.mp (hlt_in i),
    fun i ↦ Rat.cast_lt.mp (hlt_out i), hsub_in, hsub_out, hvol_in, hvol_out⟩

private lemma exists_ratUnion_sandwich [NeZero d] {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) {r : ℕ} (hr : 0 < r) {a b : Fin r → Fin d → ℝ}
    (hab : ∀ j i, a j i < b j i) (hsubC : ∀ j, halfOpenIocBox (a j) (b j) ⊆ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F_in F_out : Finset (RatBox d)),
      (interior (ratUnionInter C F_in)).Nonempty ∧
      (interior (ratUnionInter C F_out)).Nonempty ∧
      ratUnionInter C F_in ⊆ (⋃ j, halfOpenIocBox (a j) (b j)) ∧
      (⋃ j, halfOpenIocBox (a j) (b j)) ⊆ ratUnionInter C F_out ∧
      volume.real (⋃ j, halfOpenIocBox (a j) (b j)) - ε < volume.real (ratUnionInter C F_in) ∧
      volume.real (ratUnionInter C F_out) < volume.real (⋃ j, halfOpenIocBox (a j) (b j)) + ε := by
  classical
  have hη : 0 < ε / (r : ℝ) := div_pos hε (Nat.cast_pos.mpr hr)
  choose b_in b_out hlt_in _ hsub_in hsub_out hvol_in hvol_out using
    fun j : Fin r ↦ exists_ratBox_sandwich (hab j) hη
  let F_in : Finset (RatBox d) := Finset.univ.image b_in
  let F_out : Finset (RatBox d) := Finset.univ.image b_out
  let U : Set (Fin d → ℝ) := ⋃ j, halfOpenIocBox (a j) (b j)
  have hUC : U ⊆ C := Set.iUnion_subset hsubC
  have hSin_sub : ratUnionInter C F_in ⊆ U := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx.1 with ⟨b, hb, hxb⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨j, hsub_in j hxb⟩
  have hSout_sup : U ⊆ ratUnionInter C F_out := fun x hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨b_out j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      hsub_out j hxj⟩, hsubC j hxj⟩
  have hint_in : (interior (ratUnionInter C F_in)).Nonempty := by
    let j₀ : Fin r := ⟨0, hr⟩
    have hB_sub : ratHalfOpenBox (b_in j₀) ⊆ ratUnionInter C F_in := fun x hx ↦
      ⟨Set.mem_iUnion₂.mpr ⟨b_in j₀, Finset.mem_image_of_mem _ (Finset.mem_univ j₀), hx⟩,
        hsubC j₀ (hsub_in j₀ hx)⟩
    have hoo_sub : (Set.univ.pi fun i ↦ Set.Ioo ((b_in j₀).1 i : ℝ) ((b_in j₀).2 i : ℝ)) ⊆
        interior (ratUnionInter C F_in) :=
      interior_maximal (fun _ hx ↦ hB_sub (mem_halfOpenIocBox.mpr fun i ↦
        Ioo_subset_Ioc_self (hx i (mem_univ i)))) (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    exact ⟨fun i ↦ (((b_in j₀).1 i : ℝ) + ((b_in j₀).2 i : ℝ)) / 2, hoo_sub fun i _ ↦ by
      have hi : ((b_in j₀).1 i : ℝ) < ((b_in j₀).2 i : ℝ) := Rat.cast_lt.mpr (hlt_in j₀ i)
      exact ⟨by linarith, by linarith⟩⟩
  have hint_out : (interior (ratUnionInter C F_out)).Nonempty :=
    hint_in.mono (interior_mono (hSin_sub.trans hSout_sup))
  have hCfin : volume C ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hCb.closure.measure_lt_top).ne
  have hvol_diff_in : volume.real U - volume.real (ratUnionInter C F_in) < ε := by
    have hcov : U ⊆ ratUnionInter C F_in ∪ ⋃ j : Fin r,
        (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j)) := by
      intro x hx; by_cases hxin : x ∈ ratUnionInter C F_in
      · exact Or.inl hxin
      · right; rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
        refine Set.mem_iUnion.mpr ⟨j, hxj, fun hxj_in ↦ hxin ⟨?_, hsubC j hxj⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨b_in j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hxj_in⟩
    have hUfin : volume (ratUnionInter C F_in ∪ ⋃ j : Fin r,
        (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j))) ≠ ∞ :=
      (measure_union_le _ _ |>.trans_lt (ENNReal.add_lt_top.mpr
        ⟨(measure_mono Set.inter_subset_right).trans_lt hCfin.lt_top,
         (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ ↦
           (measure_mono (Set.sdiff_subset.trans (hsubC j))).trans_lt hCfin.lt_top)⟩)).ne
    have hsum_lt : volume.real (⋃ j : Fin r,
        (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j))) < ε := by
      have h1 : volume.real (⋃ j : Fin r,
          (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j))) ≤
          ∑ j : Fin r, volume.real (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j)) := by
        refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦
          (measure_mono (Set.sdiff_subset.trans (hsubC j))).trans_lt hCfin.lt_top).ne
          (measure_iUnion_fintype_le _ _)).trans_eq
          (ENNReal.toReal_sum fun j _ ↦
            ((measure_mono (Set.sdiff_subset.trans (hsubC j))).trans_lt hCfin.lt_top).ne)
      have h2 : ∑ j : Fin r, volume.real (halfOpenIocBox (a j) (b j) \ ratHalfOpenBox (b_in j)) <
          ∑ _j : Fin r, (ε / (r : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
          fun j _ ↦ hvol_in j
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')] at h2
      exact h1.trans_lt h2
    have hmon := (measureReal_mono hcov hUfin).trans (measureReal_union_le _ _)
    linarith
  have hvol_diff_out : volume.real (ratUnionInter C F_out) - volume.real U < ε := by
    have hcov : ratUnionInter C F_out ⊆ U ∪ ⋃ j : Fin r,
        (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j)) := by
      intro x hx; by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · right; rcases Set.mem_iUnion₂.mp hx.1 with ⟨b, hb, hxb⟩
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        exact Set.mem_iUnion.mpr ⟨j, hxb, fun hxj ↦ hxU (Set.mem_iUnion.mpr ⟨j, hxj⟩)⟩
    have hBfin (j : Fin r) : volume (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j)) < ∞ :=
      (measure_mono (Set.sdiff_subset.trans subset_closure)).trans_lt
        (isCompact_closure_halfOpenIocBox _ _).measure_lt_top
    have hUfin : volume (U ∪ ⋃ j : Fin r,
        (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j))) ≠ ∞ :=
      (measure_union_le _ _ |>.trans_lt (ENNReal.add_lt_top.mpr
        ⟨(measure_mono hUC).trans_lt hCfin.lt_top,
         (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ ↦ hBfin j)⟩)).ne
    have hsum_lt : volume.real (⋃ j : Fin r,
        (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j))) < ε := by
      have h1 : volume.real (⋃ j : Fin r,
          (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j))) ≤
          ∑ j : Fin r, volume.real (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j)) := by
        refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun j _ ↦ hBfin j).ne
          (measure_iUnion_fintype_le _ _)).trans_eq
          (ENNReal.toReal_sum fun j _ ↦ (hBfin j).ne)
      have h2 : ∑ j : Fin r, volume.real (ratHalfOpenBox (b_out j) \ halfOpenIocBox (a j) (b j)) <
          ∑ _j : Fin r, (ε / (r : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
          fun j _ ↦ hvol_out j
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')] at h2
      exact h1.trans_lt h2
    have hmon := (measureReal_mono hcov hUfin).trans (measureReal_union_le _ _)
    linarith
  exact ⟨F_in, F_out, hint_in, hint_out, hSin_sub, hSout_sup, by linarith, by linarith⟩

end RationalSandwiching

/-! ### 4. Theorem 2: Conditional and Ergodic Convergence -/

section Theorem2

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω}
  [IsProbabilityMeasure P] {C : Set (Fin d → ℝ)} {c k x_seq : ℕ → Fin d → ℝ}
  {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
  {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus a : ℕ → ℝ}

omit [NeZero d] in
private lemma probabilityMeasure_map_fieldMap_eq {α' : Type*} [MeasurableSpace α']
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R)
    {g : ((Fin d → ℤ) → ℝ) → α'} (hg : Measurable g) :
    let _ := hR.isProbabilityMeasure_fieldLaw
    ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (fun ω ↦ g (fieldMap R ω)) =
      ProbabilityMeasure.map (⟨fieldLaw P R, hR.isProbabilityMeasure_fieldLaw⟩ :
        ProbabilityMeasure ((Fin d → ℤ) → ℝ)) g := by
  have := hR.isProbabilityMeasure_fieldLaw
  apply ProbabilityMeasure.toMeasure_injective
  change P.map (fun ω ↦ g (fieldMap R ω)) = (fieldLaw P R).map g
  rw [fieldLaw_def, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hR.aemeasurable_fieldMap]
  rfl

omit [NeZero d] in
private lemma intensityMeasure_eval {r : ℝ} (hCb : Bornology.IsBounded C)
    (hCm : MeasurableSet C) {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) :
    (Real.toNNReal r • (volume : Measure (Fin d → ℝ)).restrict C) S =
      ENNReal.ofReal (volume.real S * r) := by
  have hSfin : volume S ≠ ∞ :=
    ((measure_mono (hSC.trans subset_closure)).trans_lt hCb.closure.measure_lt_top).ne
  rw [Measure.coe_nnreal_smul_apply, Measure.restrict_apply' hCm, Set.inter_eq_left.mpr hSC,
    show (r.toNNReal : ℝ≥0∞) = ENNReal.ofReal r from rfl, mul_comm,
    ← ofReal_measureReal hSfin, ENNReal.ofReal_mul measureReal_nonneg]

omit [NeZero d] in
private lemma intensityMeasure_real_eval {r : ℝ} (hr : 0 ≤ r) (hCb : Bornology.IsBounded C)
    (hCm : MeasurableSet C) {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) :
    (Real.toNNReal r • (volume : Measure (Fin d → ℝ)).restrict C).real S = volume.real S * r := by
  rw [Measure.real, intensityMeasure_eval hCb hCm hSC,
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg hr)]

private lemma nullSingletonClass_intensity (r : ℝ≥0) :
    NullSingletonClass (r • (volume : Measure (Fin d → ℝ)).restrict C) :=
  ⟨fun x ↦ by
    rw [Measure.coe_nnreal_smul_apply, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

omit [NeZero d] in
/-- Unconditional convergence in distribution from `fieldLaw P Y`-a.e. conditional convergence to a
deterministic limit law `μ` when `Y` and `Z` are independent. -/
theorem tendsto_law_ergodic_of_ae_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {hY : IsStationaryField P Y} {hZ : IsStationaryField P Z}
    (hYZ : IndepFun (fieldMap Y) (fieldMap Z) P)
    {G : ℕ → ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ) → E} (hG : ∀ n, Measurable (G n))
    (μ : ProbabilityMeasure E)
    (hae : ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ (ProbabilityMeasure.map
      (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (fun ω ↦ G n (y, fieldMap Z ω)) :
        ProbabilityMeasure E)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω ↦ G n (fieldMap Y ω, fieldMap Z ω)) : ProbabilityMeasure E)) atTop (𝓝 μ) := by
  have := hY.isProbabilityMeasure_fieldLaw; have := hZ.isProbabilityMeasure_fieldLaw
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hF_int (n : ℕ) : Integrable (fun q ↦ f (G n q)) ((fieldLaw P Y).prod (fieldLaw P Z)) :=
    Integrable.of_bound (f.continuous.measurable.comp (hG n)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun q ↦ f.norm_coe_le_norm (G n q))
  have hLHS (n : ℕ) : ∫ ν, f ν ∂((ProbabilityMeasure.map
        (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω ↦ G n (fieldMap Y ω, fieldMap Z ω))).toMeasure) =
      ∫ y, (∫ z, f (G n (y, z)) ∂(fieldLaw P Z)) ∂(fieldLaw P Y) := by
    have hYZ_aem := hY.aemeasurable_fieldMap.prodMk hZ.aemeasurable_fieldMap
    change ∫ ν, f ν ∂(P.map (G n ∘ fun ω ↦ (fieldMap Y ω, fieldMap Z ω))) = _
    rw [integral_map ((hG n).comp_aemeasurable hYZ_aem) f.continuous.aestronglyMeasurable]
    have h1 := integral_map hYZ_aem (f.continuous.measurable.comp (hG n)).aestronglyMeasurable
    rw [hYZ.map_prod_eq_prod_map_map hY.aemeasurable_fieldMap hZ.aemeasurable_fieldMap,
      ← fieldLaw_def, ← fieldLaw_def] at h1
    simpa only [Function.comp_apply, integral_prod _ (hF_int n)] using h1.symm
  have hsec (n : ℕ) (y : (Fin d → ℤ) → ℝ) : ∫ z, f (G n (y, z)) ∂(fieldLaw P Z) =
      ∫ ν, f ν ∂((ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω ↦ G n (y, fieldMap Z ω))).toMeasure) := by
    have hGy : Measurable fun z ↦ G n (y, z) := (hG n).comp measurable_prodMk_left
    change ∫ z, (⇑f ∘ fun z ↦ G n (y, z)) z ∂(fieldLaw P Z) =
      ∫ ν, f ν ∂(P.map ((fun z ↦ G n (y, z)) ∘ fieldMap Z))
    rw [fieldLaw_def, integral_map hZ.aemeasurable_fieldMap
        (f.continuous.measurable.comp hGy).aestronglyMeasurable,
      integral_map (hGy.comp_aemeasurable hZ.aemeasurable_fieldMap)
        f.continuous.aestronglyMeasurable]; rfl
  simp_rw [show ∀ n, ∫ ν, f ν ∂((ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
      (fun ω ↦ G n (fieldMap Y ω, fieldMap Z ω)) : ProbabilityMeasure E) : Measure E) =
      ∫ y, (∫ z, f (G n (y, z)) ∂(fieldLaw P Z)) ∂(fieldLaw P Y) from hLHS]
  rw [← show ∫ _y, (∫ ν, f ν ∂(μ : Measure E)) ∂(fieldLaw P Y) =
      ∫ ν, f ν ∂(μ : Measure E) by rw [integral_const, probReal_univ, one_smul]]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp
      (hG n)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const ‖f‖) (fun n ↦ ae_of_all _ fun y ↦ (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
        (ae_of_all _ fun z ↦ f.norm_coe_le_norm (G n (y, z)))).trans_eq (by simp))
    (hae.mono fun y hy ↦ by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hy
      simpa only [hsec] using hy f)

/-- **Section 4, Theorem 2 (`\label{thm:clusterconvergence}`, Eq. `\eqref{eq:clusterconv1}`, first
part)**: for `fieldLaw P Y`-a.e. realization `y` and every `x > 0`, the conditional box-cluster
counting process `N_n(·; y)` converges vaguely in distribution to a homogeneous Poisson random
measure on `C` with intensity `x^(-α) · η(y)`. -/
theorem thm_clusterConvergence_box (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
          (fun ω ↦ boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
            (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
            (c n)) : ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ)))) atTop
        (𝓝 ((Real.toNNReal (x ^ (-α) * etaLimit P Y lo α Θt y) •
          (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)) := by
  have := h.stationary_Z.isProbabilityMeasure_fieldLaw
  obtain ⟨N, hcN, hgeomC⟩ := exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have hη_nn := etaLimit_nonneg_ae (h.shift N) hgeomC hlo (ha.comp (tendsto_add_atTop_nat N))
  have hC_mean := tendsto_lintegral_boxClusterMeasure_jordan hCb hCint hCfr hCvol hc_mono hc_top
    hk_top hk_o hx_seq hlo h ha Subset.rfl hCint hCfr
  let idx := {F : Finset (RatBox d) // (interior (ratUnionInter C F)).Nonempty}
  have hrat_mean : ∀ᵐ y ∂(fieldLaw P Y), ∀ F : idx, ∀ x > 0,
      Tendsto (fun n ↦ ∫⁻ ω, (boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
        (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
        (c n) : Measure (Fin d → ℝ)) (ratUnionInter C F.1) ∂P) atTop
        (𝓝 (ENNReal.ofReal (volume.real (ratUnionInter C F.1) * x ^ (-α) *
          etaLimit P Y lo α Θt y))) :=
    ae_all_iff.mpr fun F ↦ tendsto_lintegral_boxClusterMeasure_jordan hCb hCint hCfr hCvol hc_mono
      hc_top hk_top hk_o hx_seq hlo h ha Set.inter_subset_right F.2
      (volume_frontier_ratUnionInter hCfr F.1)
  have hrat_void : ∀ᵐ y ∂(fieldLaw P Y), ∀ F : idx, ∀ x > 0,
      Tendsto (fun n ↦ P.real {ω | (boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l))
        (x_seq n) (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
        (c n) : Measure (Fin d → ℝ)) (ratUnionInter C F.1) = 0}) atTop
        (𝓝 (Real.exp (-(volume.real (ratUnionInter C F.1) * x ^ (-α) *
          etaLimit P Y lo α Θt y)))) :=
    ae_all_iff.mpr fun F ↦ tendsto_void_boxClusterMeasure_jordan hCb hCint hCfr hCvol hc_mono
      hc_top hk_top hk_o hx_seq hlo h ha Set.inter_subset_right F.2
      (volume_frontier_ratUnionInter hCfr F.1)
  filter_upwards [hη_nn, hC_mean, hrat_mean, hrat_void]
    with y hηy hCy hmean_rat hvoid_rat x hx
  let rate : ℝ := x ^ (-α) * etaLimit P Y lo α Θt y
  have hrate_nn : 0 ≤ rate := mul_nonneg (Real.rpow_nonneg hx.le _) hηy
  let Λ : Measure (Fin d → ℝ) := Real.toNNReal rate • (volume : Measure (Fin d → ℝ)).restrict C
  have : NullSingletonClass Λ := nullSingletonClass_intensity (Real.toNNReal rate)
  have hΛsupp : Λ Cᶜ = 0 := by simp [Λ, Measure.restrict_apply hCm.compl]
  have hΛfr : Λ (frontier C) = 0 := by
    rw [Measure.coe_nnreal_smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet,
      measure_mono_null Set.inter_subset_left hCfr, mul_zero]
  let ξ (n : ℕ) (z : (Fin d → ℤ) → ℝ) : LocallyFiniteMeasure (Fin d → ℝ) :=
    boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
      (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))
      (c (n + N))
  have hξ_meas (n : ℕ) : Measurable (ξ n) := measurable_boxClusterMeasure _ _
    (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) _ _
  have hlint_eq (n : ℕ) {S : Set (Fin d → ℝ)} (hSm : MeasurableSet S) :
      ∫⁻ z, (ξ n z : Measure (Fin d → ℝ)) S ∂(fieldLaw P Z) =
      ∫⁻ ω, (boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω) (a (n + N) * x))
        (c (n + N)) : Measure (Fin d → ℝ)) S ∂P := by
    have hgm : Measurable fun z ↦ (ξ n z : Measure (Fin d → ℝ)) S :=
      (Measure.measurable_coe hSm).comp (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ_meas n))
    rw [fieldLaw_def, lintegral_map' hgm.aemeasurable h.stationary_Z.aemeasurable_fieldMap]
    exact lintegral_congr fun ω ↦ by simp only [ξ, fieldMap_apply]
  have hvoid_eq (n : ℕ) {S : Set (Fin d → ℝ)} (hSm : MeasurableSet S) :
      (fieldLaw P Z).real {z | (ξ n z : Measure (Fin d → ℝ)) S = 0} =
      P.real {ω | (boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
        (x_seq (n + N)) (exceedanceSet (scaledLatticeFinset (c (n + N)) C)
          (fun v ↦ y v * Z v ω) (a (n + N) * x)) (c (n + N)) : Measure (Fin d → ℝ)) S = 0} := by
    have hE : MeasurableSet {z | (ξ n z : Measure (Fin d → ℝ)) S = 0} :=
      (measurableSet_singleton 0).preimage ((Measure.measurable_coe hSm).comp
        (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ_meas n)))
    rw [Measure.real, Measure.real, fieldLaw_def,
      Measure.map_apply_of_aemeasurable h.stationary_Z.aemeasurable_fieldMap hE]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ξ, fieldMap_apply]
  have hmain := tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void_on
    (P := fun _ ↦ fieldLaw P Z) (Λ := Λ) hCb hCm hΛsupp hΛfr hξ_meas
    (fun n ↦ ae_of_all _ fun z ↦ boxClusterMeasure_compl_eq_zero (fun l ↦ (hcN n l).ne') hCb
      (exceedanceSet_subset _ _ _))
    (fun n ↦ ae_of_all _ fun z ↦ isIntValuedOnBoxes_boxClusterMeasure _ _ _ _)
    (by
      simp_rw [hlint_eq _ hCm]; rw [intensityMeasure_eval hCb hCm Subset.rfl]
      dsimp only [rate]; rw [← mul_assoc]
      exact (hCy x hx).comp (tendsto_add_atTop_nat N))
    (fun a₀ b₀ hab hsubC ↦ by
      simp_rw [hlint_eq _ (measurableSet_halfOpenIocBox a₀ b₀)]
      rw [intensityMeasure_eval hCb hCm hsubC, tendsto_order]
      refine ⟨fun L hL ↦ ?_, fun U hU ↦ ?_⟩
      · have hpos : 0 < volume.real (halfOpenIocBox a₀ b₀) * rate := by
          by_contra hle; push Not at hle
          rw [ENNReal.ofReal_of_nonpos hle] at hL; exact not_lt_bot hL
        have hrate_pos : 0 < rate := pos_of_mul_pos_right hpos measureReal_nonneg
        have hL_lt_top : L ≠ ⊤ := ne_top_of_lt hL
        have hL_toReal : L.toReal < volume.real (halfOpenIocBox a₀ b₀) * rate := by
          rw [← ENNReal.ofReal_toReal hL_lt_top] at hL
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hL
        let ε : ℝ := (volume.real (halfOpenIocBox a₀ b₀) * rate - L.toReal) / (2 * rate)
        have hε : 0 < ε := by positivity
        obtain ⟨F_in, _, hint_in, _, hSin_sub, _, hvol_in, _⟩ :=
          exists_ratUnion_sandwich hCb zero_lt_one (a := fun _ : Fin 1 ↦ a₀)
            (b := fun _ : Fin 1 ↦ b₀) (fun _ ↦ hab) (fun _ ↦ hsubC) hε
        have hunion_eq : (⋃ _ : Fin 1, halfOpenIocBox a₀ b₀) = halfOpenIocBox a₀ b₀ := by ext; simp
        rw [hunion_eq] at hSin_sub hvol_in
        have hlim_gt : L < ENNReal.ofReal (volume.real (ratUnionInter C F_in) * rate) := by
          rw [← ENNReal.ofReal_toReal hL_lt_top]
          have h2 := mul_lt_mul_of_pos_right hvol_in hrate_pos
          dsimp [ε] at h2; field_simp [hrate_pos.ne'] at h2
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt (by linarith))).mpr
            (by linarith)
        have hlim_in := (hmean_rat ⟨F_in, hint_in⟩ x hx).comp (tendsto_add_atTop_nat N)
        simp only [mul_assoc] at hlim_in
        filter_upwards [hlim_in.eventually (Ioi_mem_nhds hlim_gt)] with n hn
        exact hn.trans_le (lintegral_mono fun ω ↦ measure_mono hSin_sub)
      · have hcont :=
          ENNReal.continuous_ofReal.continuousAt (x := volume.real (halfOpenIocBox a₀ b₀) * rate)
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
          (hcont.tendsto.eventually (Iio_mem_nhds hU))
        let ε : ℝ := δ₀ / (rate + 1)
        have hε : 0 < ε := by positivity
        obtain ⟨_, F_out, _, hint_out, _, hSout_sup, _, hvol_out⟩ :=
          exists_ratUnion_sandwich hCb zero_lt_one (a := fun _ : Fin 1 ↦ a₀)
            (b := fun _ : Fin 1 ↦ b₀) (fun _ ↦ hab) (fun _ ↦ hsubC) hε
        have hunion_eq : (⋃ _ : Fin 1, halfOpenIocBox a₀ b₀) = halfOpenIocBox a₀ b₀ := by ext; simp
        rw [hunion_eq] at hSout_sup hvol_out
        have hlim_lt : ENNReal.ofReal (volume.real (ratUnionInter C F_out) * rate) < U := by
          refine hball ?_
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
            (measureReal_mono hSout_sup
              ((measure_mono (Set.inter_subset_right.trans subset_closure)).trans_lt
                hCb.closure.measure_lt_top).ne) hrate_nn))]
          have h1 : (volume.real (ratUnionInter C F_out) - volume.real (halfOpenIocBox a₀ b₀)) *
              rate ≤ ε * rate := mul_le_mul_of_nonneg_right (by linarith) hrate_nn
          have h2 : ε * rate < δ₀ := by
            dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
          linarith
        have hlim_out := (hmean_rat ⟨F_out, hint_out⟩ x hx).comp (tendsto_add_atTop_nat N)
        simp only [mul_assoc] at hlim_out
        filter_upwards [hlim_out.eventually (Iio_mem_nhds hlim_lt)] with n hn
        exact (lintegral_mono fun ω ↦ measure_mono hSout_sup).trans_lt hn)
    (fun r a₀ b₀ hab hsubC ↦ by
      by_cases hr : r = 0
      · subst hr
        have hemp : (⋃ j : Fin 0, halfOpenIocBox (a₀ j) (b₀ j)) = ∅ := by simp
        simp only [hemp, measure_empty, Set.ofPred_true, probReal_univ, measureReal_empty,
          neg_zero, Real.exp_zero]; exact tendsto_const_nhds
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
        let U : Set (Fin d → ℝ) := ⋃ j, halfOpenIocBox (a₀ j) (b₀ j)
        have hUm : MeasurableSet U := MeasurableSet.iUnion fun j ↦ measurableSet_halfOpenIocBox _ _
        have hUC : U ⊆ C := Set.iUnion_subset hsubC
        change Tendsto (fun n ↦ (fieldLaw P Z).real {z | (ξ n z : Measure (Fin d → ℝ)) U = 0})
          atTop (𝓝 (Real.exp (-Λ.real U)))
        simp_rw [hvoid_eq _ hUm]
        rw [intensityMeasure_real_eval hrate_nn hCb hCm hUC, Metric.tendsto_nhds]; intro ε hε
        let δ : ℝ := ε / (2 * (rate + 1)); have hδ : 0 < δ := by positivity
        obtain ⟨F_in, F_out, hint_in, hint_out, hSin_sub, hSout_sup, hvol_in, hvol_out⟩ :=
          exists_ratUnion_sandwich hCb hr_pos hab hsubC hδ
        have hCfin : volume C ≠ ∞ :=
          ((measure_mono subset_closure).trans_lt hCb.closure.measure_lt_top).ne
        have hvol_in_le : volume.real (ratUnionInter C F_in) ≤ volume.real U :=
          measureReal_mono hSin_sub ((measure_mono hUC).trans_lt hCfin.lt_top).ne
        have hvol_U_le : volume.real U ≤ volume.real (ratUnionInter C F_out) :=
          measureReal_mono hSout_sup
            ((measure_mono Set.inter_subset_right).trans_lt hCfin.lt_top).ne
        have hexp_lip {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
            Real.exp (-u) - Real.exp (-v) ≤ v - u := by
          have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
          have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
            linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv))]
          rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
            rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
          nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
        have hδr : δ * rate < ε / 2 := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
        have hgap_in : Real.exp (-(volume.real (ratUnionInter C F_in) * rate)) -
            Real.exp (-(volume.real U * rate)) < ε / 2 := by
          have h1 := hexp_lip (mul_nonneg measureReal_nonneg hrate_nn)
            (mul_le_mul_of_nonneg_right hvol_in_le hrate_nn); nlinarith
        have hgap_out : Real.exp (-(volume.real U * rate)) -
            Real.exp (-(volume.real (ratUnionInter C F_out) * rate)) < ε / 2 := by
          have h1 := hexp_lip (mul_nonneg measureReal_nonneg hrate_nn)
            (mul_le_mul_of_nonneg_right hvol_U_le hrate_nn); nlinarith
        have hlim_in := (hvoid_rat ⟨F_in, hint_in⟩ x hx).comp (tendsto_add_atTop_nat N)
        have hlim_out := (hvoid_rat ⟨F_out, hint_out⟩ x hx).comp (tendsto_add_atTop_nat N)
        simp only [mul_assoc] at hlim_in hlim_out
        filter_upwards [hlim_in.eventually (Metric.ball_mem_nhds _ (half_pos hε)),
          hlim_out.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn_in hn_out
        rw [Real.dist_eq, abs_lt] at hn_in hn_out ⊢
        let M (ω : Ω) : Measure (Fin d → ℝ) := (boxClusterMeasure
          (fun l ↦ ⌊c (n + N) l / k (n + N) l⌋₊) (x_seq (n + N))
          (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω)
            (a (n + N) * x)) (c (n + N)) : Measure (Fin d → ℝ))
        have hlo_n : P.real {ω | M ω (ratUnionInter C F_out) = 0} ≤ P.real {ω | M ω U = 0} :=
          measureReal_mono (fun ω hω ↦ measure_mono_null hSout_sup hω) (measure_ne_top P _)
        have hhi_n : P.real {ω | M ω U = 0} ≤ P.real {ω | M ω (ratUnionInter C F_in) = 0} :=
          measureReal_mono (fun ω hω ↦ measure_mono_null hSin_sub hω) (measure_ne_top P _)
        dsimp only [Function.comp_apply, M, rate] at hn_in hn_out hlo_n hhi_n hgap_in hgap_out ⊢
        exact ⟨by linarith, by linarith⟩)
  refine (tendsto_add_atTop_iff_nat N).mp (hmain.congr fun n ↦ ?_)
  have hfun : (fun ω ↦ ξ n (fieldMap Z ω)) =
      fun ω ↦ boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω) (a (n + N) * x))
        (c (n + N)) := by funext ω; simp only [ξ, fieldMap_apply]
  rw [← hfun]; exact (probabilityMeasure_map_fieldMap_eq h.stationary_Z (hξ_meas n)).symm

/-- **Section 4, Theorem 2 (`\label{thm:clusterconvergence}`, Eq. `\eqref{eq:clusterconv1}`, second
part)**: for `fieldLaw P Y`-a.e. realization `y` and every `x > 0`, the conditional
proximity-cluster counting process `\tilde N_n(·; y)` converges vaguely in distribution to a
homogeneous Poisson random measure on `C` with intensity `x^(-α) · η(y)`. -/
theorem thm_clusterConvergence_prox (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
          (fun ω ↦ proxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l))
            (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
            (c n)) : ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ)))) atTop
        (𝓝 ((Real.toNNReal (x ^ (-α) * etaLimit P Y lo α Θt y) •
          (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)) := by
  have := h.stationary_Z.isProbabilityMeasure_fieldLaw
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  filter_upwards [thm_clusterConvergence_box hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top hk_o
      hx_seq hlo h ha,
    tendsto_prob_not_noAdjacentBoxExceedance hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq h ha]
    with y hy_box hy_adj x hx
  let ξ (n : ℕ) (z : (Fin d → ℤ) → ℝ) : LocallyFiniteMeasure (Fin d → ℝ) :=
    boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
      (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))
      (c (n + N))
  let ξ' (n : ℕ) (z : (Fin d → ℤ) → ℝ) : LocallyFiniteMeasure (Fin d → ℝ) :=
    proxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
      (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))
      (c (n + N))
  have hξ_meas (n : ℕ) : Measurable (ξ n) := measurable_boxClusterMeasure _ _
    (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) _ _
  have hξ'_meas (n : ℕ) : Measurable (ξ' n) := measurable_proxClusterMeasure _
    (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) _ _
  have hbox_shift : Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨fieldLaw P Z,
        h.stationary_Z.isProbabilityMeasure_fieldLaw⟩ : ProbabilityMeasure ((Fin d → ℤ) → ℝ))
        (ξ n) : ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ)))) atTop
      (𝓝 ((Real.toNNReal (x ^ (-α) * etaLimit P Y lo α Θt y) •
        (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)) :=
    ((hy_box x hx).comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      have hfun : (fun ω ↦ ξ n (fieldMap Z ω)) =
          fun ω ↦ boxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
            (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω)
              (a (n + N) * x)) (c (n + N)) := by funext ω; simp only [ξ, fieldMap_apply]
      dsimp only [Function.comp_apply]; rw [← hfun]
      exact probabilityMeasure_map_fieldMap_eq h.stationary_Z (hξ_meas n)
  have hne : Tendsto (fun n ↦ (fieldLaw P Z).real {z | ξ n z ≠ ξ' n z}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hy_adj x hx).comp (tendsto_add_atTop_nat N))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hE_sub : {z | ξ n z ≠ ξ' n z} ⊆ {z : (Fin d → ℤ) → ℝ | ¬ NoAdjacentBoxExceedance
        (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))} :=
      fun z hz hno ↦ hz (proxClusterMeasure_eq_boxClusterMeasure_of_noAdjacentBoxExceedance
        ((isBoxApproxGeometry_iff.mp hgeomC).2.1 n) hno (c (n + N))).symm
    have hE_meas : MeasurableSet {z : (Fin d → ℤ) → ℝ | ¬ NoAdjacentBoxExceedance
        (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * z v) (a (n + N) * x))} :=
      measurableSet_pred_exceedanceSet (X := fun v (z : (Fin d → ℤ) → ℝ) ↦ y v * z v)
        (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) (a (n + N) * x)
        (fun Φ ↦ ¬ NoAdjacentBoxExceedance (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
          (x_seq (n + N)) Φ)
    dsimp only [Function.comp_apply]
    refine (measureReal_mono hE_sub (measure_ne_top _ _)).trans_eq ?_
    rw [Measure.real, Measure.real, fieldLaw_def,
      Measure.map_apply_of_aemeasurable h.stationary_Z.aemeasurable_fieldMap hE_meas]
    congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, fieldMap_apply]
  have hprox_shift := tendsto_law_of_ae_ne_tendsto_zero hξ_meas hξ'_meas hbox_shift hne
  refine (tendsto_add_atTop_iff_nat N).mp (hprox_shift.congr fun n ↦ ?_)
  have hfun : (fun ω ↦ ξ' n (fieldMap Z ω)) =
      fun ω ↦ proxClusterMeasure (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
        (exceedanceSet (scaledLatticeFinset (c (n + N)) C) (fun v ↦ y v * Z v ω) (a (n + N) * x))
        (c (n + N)) := by funext ω; simp only [ξ', fieldMap_apply]
  rw [← hfun]; exact (probabilityMeasure_map_fieldMap_eq h.stationary_Z (hξ'_meas n)).symm

/-- **Section 4, Theorem 2 (`\label{thm:clusterconvergence}`, Eq. `\eqref{eq:clusterconv2}`, first
part)**: when `Y` is ergodic, the unconditional box-cluster counting process `N_n` converges
vaguely in distribution to a homogeneous Poisson random measure on `C` with intensity
`x^(-α) · η`. -/
theorem thm_clusterConvergence_box_ergodic (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    (herg : IsErgodicField P Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω ↦ boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ Y v ω * Z v ω) (a n * x))
          (c n)) : ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ)))) atTop
      (𝓝 ((Real.toNNReal (x ^ (-α) * etaErgodicConst P Y lo α Θt) •
        (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)) := by
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have heta_ae := (cor_maxTailErgodic (h.shift N) hgeomC hlo
    (ha.comp (tendsto_add_atTop_nat N)) herg).2.2.2.2.1
  let G (n : ℕ) (q : ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ)) : LocallyFiniteMeasure (Fin d → ℝ) :=
    boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
      (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ q.1 v * q.2 v) (a n * x)) (c n)
  have hG_meas (n : ℕ) : Measurable (G n) := measurable_boxClusterMeasure _ _ (fun v _ ↦
    ((measurable_pi_apply v).comp measurable_fst).mul
      ((measurable_pi_apply v).comp measurable_snd)) _ _
  have hlim := tendsto_law_ergodic_of_ae_tendsto (hY := h.stationary_Y) (hZ := h.stationary_Z)
    h.indepFun_Y_Z hG_meas
    ((Real.toNNReal (x ^ (-α) * etaErgodicConst P Y lo α Θt) •
      (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)
    (by
      filter_upwards [thm_clusterConvergence_box hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top
        hk_o hx_seq hlo h ha, heta_ae] with y hy heq
      have hy' := hy x hx; rw [heq] at hy'
      refine hy'.congr fun n ↦
        congrArg (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) ?_
      funext ω; simp only [G, fieldMap_apply])
  refine hlim.congr fun n ↦
    congrArg (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) ?_
  funext ω; simp only [G, fieldMap_apply]

/-- **Section 4, Theorem 2 (`\label{thm:clusterconvergence}`, Eq. `\eqref{eq:clusterconv2}`, second
part)**: when `Y` is ergodic, the unconditional proximity-cluster counting process `\tilde N_n`
converges vaguely in distribution to a homogeneous Poisson random measure on `C` with intensity
`x^(-α) · η`. -/
theorem thm_clusterConvergence_prox_ergodic (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    (herg : IsErgodicField P Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω ↦ proxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l))
          (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ Y v ω * Z v ω) (a n * x))
          (c n)) : ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ)))) atTop
      (𝓝 ((Real.toNNReal (x ^ (-α) * etaErgodicConst P Y lo α Θt) •
        (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)) := by
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have heta_ae := (cor_maxTailErgodic (h.shift N) hgeomC hlo
    (ha.comp (tendsto_add_atTop_nat N)) herg).2.2.2.2.1
  let G (n : ℕ) (q : ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ)) : LocallyFiniteMeasure (Fin d → ℝ) :=
    proxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l))
      (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ q.1 v * q.2 v) (a n * x)) (c n)
  have hG_meas (n : ℕ) : Measurable (G n) := measurable_proxClusterMeasure _ (fun v _ ↦
    ((measurable_pi_apply v).comp measurable_fst).mul
      ((measurable_pi_apply v).comp measurable_snd)) _ _
  have hlim := tendsto_law_ergodic_of_ae_tendsto (hY := h.stationary_Y) (hZ := h.stationary_Z)
    h.indepFun_Y_Z hG_meas
    ((Real.toNNReal (x ^ (-α) * etaErgodicConst P Y lo α Θt) •
      (volume : Measure (Fin d → ℝ)).restrict C).poissonLocallyFiniteLaw)
    (by
      filter_upwards [thm_clusterConvergence_prox hCb hCm hCint hCfr hCvol hc_mono hc_top hk_top
        hk_o hx_seq hlo h ha, heta_ae] with y hy heq
      have hy' := hy x hx; rw [heq] at hy'
      refine hy'.congr fun n ↦
        congrArg (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) ?_
      funext ω; simp only [G, fieldMap_apply])
  refine hlim.congr fun n ↦
    congrArg (ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) ?_
  funext ω; simp only [G, fieldMap_apply]

end Theorem2

end Papers.arxiv_2301_10113

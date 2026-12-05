module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.ForcingJensen

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.4: Second Forcing Triple

This module formalizes Lemma 4.4 of Nikola Spasić, "A note on
forcing triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Lemma 4.4 ($\mathcal{H}_2(T) = \{e, T', \mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')\}$ is
  forcing)**:
  `isForcingSet_tripleSecond_of_iso`, `isForcingSet_tripleSecond`, `isForcingIsoSet_tripleSecond`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 4: Lemma 4.4 (`isForcingSet_tripleSecond`).

## Formalization Notes

None in the section formalized by this module.
-/

public section
noncomputable section

open Asymptotics Filter
open scoped Finset Topology

namespace Papers.arxiv_2312_05969

/-! ### Lemma 4.4: Second Forcing Triple $\mathcal{H}_2(T)$ -/

section TripleSecond

private lemma homDensityFin_graphDb0TPrime_sq_le {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (graphDb0TPrime T v₀) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0SqT2Prime T v₀) G := by
  classical
  have hN_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have hv1 : Fintype.card (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀) ⊕ Fin 1) =
      2 * Fintype.card V := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert h0, Fintype.card_fin]; omega
  have hv2 :
      Fintype.card (DoubleOverVert ({0} : Finset ℕ)
          (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)) ⊕ Fin 2) =
        4 * Fintype.card V - 1 := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert h1, card_doubleOver_zero_vert h0,
      Fintype.card_fin]
    omega
  refine homDensityFin_sq_le_of_card_hom (k := 1) (by rw [hv1]; omega) (by rw [hv2]; omega) _ _ G
    (by rw [hv1, hv2]; omega) ?_
  rw [card_graphDb0TPrime_hom, card_graphDb0SqT2Prime_hom]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset W))
    (f := fun x : W ↦ (G.degree x : ℝ) * (rootedHomCount T v₀ G x : ℝ) ^ 2)
  have hsq : ∀ x : W,
      ((G.degree x : ℝ) * (rootedHomCount T v₀ G x : ℝ) ^ 2) ^ 2 =
        (G.degree x : ℝ) ^ 2 * (rootedHomCount T v₀ G x : ℝ) ^ 4 := fun x ↦ by ring
  simp_rw [hsq] at hcs
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.card_univ, nsmul_eq_mul,
    pow_one] using hcs

private lemma homDensityFin_graphDb0SqT2Prime_sq_le {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (graphDb0SqT2Prime T v₀) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) G := by
  classical
  have hN_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  let F₂ := doubleOver ({0} : Finset ℕ) (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))
  have hv1 : Fintype.card (DoubleOverVert ({0} : Finset ℕ)
      (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)) ⊕ Fin 2) = 4 * Fintype.card V - 1 := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert h1, card_doubleOver_zero_vert h0,
      Fintype.card_fin]
    omega
  have hv2 : Fintype.card (DoubleOverVert ({1, 2} : Finset ℕ) (attachTwo F₂)) =
      8 * Fintype.card V - 4 := by
    have hp := (params_graphTripleTwoThird T v₀).1
    rwa [vertexCount_eq_card, vertexCount_eq_card] at hp
  refine homDensityFin_sq_le_of_card_hom (k := 2) (by rw [hv1]; omega) (by rw [hv2]; omega) _ _ G
    (by rw [hv1, hv2]; omega) ?_
  have hs1 : Nat.card (graphDb0SqT2Prime T v₀ →g G) =
      ∑ ψ : disconnectedPair.graph →g G, condHomCount (attachTwo F₂) disconnectedPair G ψ := by
    rw [graphDb0SqT2Prime_def]
    exact card_hom_eq_sum_condHomCount (labelSubgraph_disconnectedPair_attachTwo F₂) G
  have hs2 : Nat.card (graphTripleTwoThird T v₀ →g G) =
      ∑ ψ : disconnectedPair.graph →g G,
        condHomCount (attachTwo F₂) disconnectedPair G ψ ^ 2 := by
    rw [graphTripleTwoThird_def]
    exact card_doubleOver_hom_eq_sum_condHomCount_sq (labelSubgraph_disconnectedPair_attachTwo F₂)
      mem_one_two_iff_disconnectedPair_label_isSome G
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (disconnectedPair.graph →g G)))
    (f := fun ψ : disconnectedPair.graph →g G ↦
      (condHomCount (attachTwo F₂) disconnectedPair G ψ : ℝ))
  have hcard_dp := card_disconnectedPair_hom_univ_real G
  rw [hs1, hs2]
  simpa only [Nat.cast_sum, Nat.cast_pow, hcard_dp] using hcs

private lemma tripleSecond_cycleFour_upper {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (he : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      Filter.atTop (nhds p))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (8 * edgeCount T + 4)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n) ≤ p ^ 4 + ε := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv_tp : Fintype.card (V ⊕ Fin 1) = N + 1 := by simp [N]
  have hv_db : Fintype.card (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀) ⊕ Fin 1) =
      2 * N := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert (ofRooted_label_zero T v₀), Fintype.card_fin]
    omega
  have hv_3 :
      Fintype.card (DoubleOverVert ({1, 2} : Finset ℕ) (attachTwo (doubleOver ({0} : Finset ℕ)
        (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))))) = 8 * N - 4 := by
    have h := (params_graphTripleTwoThird T v₀).1
    rwa [vertexCount_eq_card, vertexCount_eq_card] at h
  have hdb_sq_le : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0SqT2Prime T v₀) (G n) ≤
        p ^ (4 * M + 2) + η := by
    refine eventually_le_sqrt_add (pow_nonneg hp.1.le _)
      (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _)
      (fun n ↦ homDensityFin_graphDb0SqT2Prime_sq_le T v₀ (G n)) ?_
    intro η hη
    have hexp : (p ^ (4 * M + 2)) ^ 2 = p ^ (8 * M + 4) := by rw [← pow_mul]; ring_nf
    rw [hexp]
    exact (ht3.eventually (gt_mem_nhds (by linarith : p ^ (8 * M + 4) < p ^ (8 * M + 4) + η))).mono
      fun _ h ↦ h.le
  have hdb_le : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TPrime T v₀) (G n) ≤
        p ^ (2 * M + 1) + η := by
    refine eventually_le_sqrt_add (pow_nonneg hp.1.le _)
      (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _)
      (fun n ↦ homDensityFin_graphDb0TPrime_sq_le T v₀ (G n)) ?_
    have hexp : (p ^ (2 * M + 1)) ^ 2 = p ^ (4 * M + 2) := by rw [← pow_mul]; ring_nf
    simpa only [hexp] using hdb_sq_le
  have hdiv1 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) /
        TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      Filter.atTop (nhds (p ^ M)) := by
    have h := htp.div he hp.1.ne'
    have hval : p ^ (M + 1) / p = p ^ M := by rw [pow_succ, mul_div_cancel_right₀ _ hp.1.ne']
    rwa [hval] at h
  have hdiv2 : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TPrime T v₀) (G n) /
        TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ≤
        p ^ (2 * M) + η := by
    have h := eventually_div_le_of_le_and_tendsto (pow_nonneg hp.1.le _) hp.1 hdb_le he
    have hval : p ^ (2 * M + 1) / p = p ^ (2 * M) := by
      rw [pow_succ, mul_div_cancel_right₀ _ hp.1.ne']
    simpa only [hval] using h
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ p ^ 4 / (1 - t) ^ 8 + 2 * t) 0 := by
    refine ContinuousAt.add (ContinuousAt.div continuousAt_const
      ((continuousAt_const.sub continuousAt_id).pow 8) (by norm_num))
      (continuousAt_const.mul continuousAt_id)
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hlim_lt : p ^ 4 / (1 - δ) ^ 8 + 2 * δ < p ^ 4 + ε := by
    have hd := hr_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq, sub_zero, one_pow 8, div_one, mul_zero, add_zero, abs_lt] at hd
    linarith
  let c_den : ℝ := (1 - δ) ^ 8 * p ^ (8 * M)
  have hc_den_pos : 0 < c_den := mul_pos (pow_pos (sub_pos.mpr hδ_lt_1) 8) (pow_pos hp.1 _)
  let η : ℝ := (p ^ 4 + ε - (p ^ 4 / (1 - δ) ^ 8 + 2 * δ)) * c_den
  have hη_pos : 0 < η := mul_pos (sub_pos.mpr hlim_lt) hc_den_pos
  let ε_J : ℝ := δ ^ 3 / 3
  have hεJ_pos : 0 < ε_J := by positivity
  have he_pos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) :=
    he.eventually (lt_mem_nhds hp.1)
  have hdiv1_low : ∀ᶠ n : ℕ in Filter.atTop,
      p ^ M * (1 - ε_J) ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) /
          TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) := by
    have hlt : p ^ M * (1 - ε_J) < p ^ M := by
      have hpM : 0 < p ^ M := pow_pos hp.1 M; nlinarith
    exact (hdiv1.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hdiv2_high : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TPrime T v₀) (G n) /
          TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ≤
        p ^ (2 * M) * (1 + ε_J) := by
    have h := hdiv2 (p ^ (2 * M) * ε_J) (mul_pos (pow_pos hp.1 _) hεJ_pos)
    refine h.mono fun n hn ↦ hn.trans_eq (by ring)
  have ht3_high : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n) ≤
        p ^ (8 * M + 4) + η :=
    (ht3.eventually (gt_mem_nhds (by linarith : p ^ (8 * M + 4) < p ^ (8 * M + 4) + η))).mono
      fun _ h ↦ h.le
  filter_upwards [eventually_gt_atTop 0, he_pos, hdiv1_low, hdiv2_high, ht3_high] with
      n hn_pos he_n h1_n h2_n h3_n
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let e_cnt : ℕ := Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n)
  have he_cnt_eq : (e_cnt : ℝ) =
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) * (n : ℝ) ^ 2 := by
    rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
      div_mul_cancel₀ _ (by positivity)]
  have he_cnt_pos : (0 : ℝ) < e_cnt := by rw [he_cnt_eq]; positivity
  have he_cnt_le : (e_cnt : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [he_cnt_eq]
    exact mul_le_of_le_one_left (sq_nonneg _) (TauCeti.DenseGraphLimits.homDensityFin_le_one _ _)
  let q : Fin n → ℝ := fun x ↦ ((G n).degree x : ℝ) / (e_cnt : ℝ)
  let a : Fin n → ℝ := fun x ↦ (rootedHomCount T v₀ (G n) x : ℝ)
  let A : ℝ := p ^ M * (n : ℝ) ^ (N - 1)
  have hA_pos : 0 < A := mul_pos (pow_pos hp.1 M) (pow_pos hn_real _)
  have hq_sum : ∑ x : Fin n, q x = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← card_top_fin_two_hom_eq_sum_degree]
    exact div_self he_cnt_pos.ne'
  have hqa_sum : A * (1 - ε_J) ≤ ∑ x : Fin n, q x * a x := by
    have hsum_eq : ∑ x : Fin n, q x * a x =
        (Nat.card (graphTPrime T v₀ →g G n) : ℝ) / (e_cnt : ℝ) := by
      dsimp only [q, a]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum,
        ← card_graphTPrime_hom]
    have hcard_eq : (Nat.card (graphTPrime T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) * (n : ℝ) ^ (N + 1) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_tp, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ (N + 1) / (n : ℝ) ^ 2 = (n : ℝ) ^ (N - 1) := by
      rw [show N + 1 = (N - 1) + 2 by omega, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    rw [hsum_eq, hcard_eq, he_cnt_eq, mul_div_mul_comm, hexp]
    have hmul := mul_le_mul_of_nonneg_right h1_n (pow_nonneg hn_real.le (N - 1))
    exact hmul.trans_eq' (by dsimp only [A]; ring)
  have hqa2_sum : ∑ x : Fin n, q x * a x ^ 2 ≤ A ^ 2 * (1 + ε_J) := by
    have hsum_eq : ∑ x : Fin n, q x * a x ^ 2 =
        (Nat.card (graphDb0TPrime T v₀ →g G n) : ℝ) / (e_cnt : ℝ) := by
      dsimp only [q, a]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Nat.cast_pow, ← Nat.cast_mul,
        ← Nat.cast_sum, ← card_graphDb0TPrime_hom]
    have hcard_eq : (Nat.card (graphDb0TPrime T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphDb0TPrime T v₀) (G n) * (n : ℝ) ^ (2 * N) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_db, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ (2 * N) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (N - 1)) ^ 2 := by
      conv_rhs => rw [← pow_mul, show (N - 1) * 2 = 2 * N - 2 by omega]
      conv_lhs =>
        rw [show 2 * N = (2 * N - 2) + 2 by omega, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    rw [hsum_eq, hcard_eq, he_cnt_eq, mul_div_mul_comm, hexp]
    have hmul := mul_le_mul_of_nonneg_right h2_n (sq_nonneg ((n : ℝ) ^ (N - 1)))
    refine hmul.trans_eq ?_
    dsimp only [A]
    rw [mul_pow, show (p ^ M) ^ 2 = p ^ (2 * M) by rw [← pow_mul, mul_comm]]
    ring
  have hj := lemma_jensen_explicit hδ_pos (le_refl 2) a q (fun _ ↦ Nat.cast_nonneg _)
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) he_cnt_pos.le) hq_sum hA_pos hqa_sum hqa2_sum
  let B_v : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ δ * A ≤ |a x - A|)
  have hdeg_sum_le : (∑ x ∈ B_v, ((G n).degree x : ℝ)) ≤ δ * (n : ℝ) ^ 2 := by
    have h1 : (∑ x ∈ B_v, ((G n).degree x : ℝ)) / (e_cnt : ℝ) ≤ δ := by
      simpa only [q, B_v, ← Finset.sum_div] using hj
    have h2 : (∑ x ∈ B_v, ((G n).degree x : ℝ)) ≤ δ * (e_cnt : ℝ) := (div_le_iff₀ he_cnt_pos).mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left he_cnt_le hδ_pos.le)
  let Good : Finset (SimpleGraph.cycleGraph 4 →g G n) :=
    Finset.univ.filter (fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 0 ∉ B_v ∧ ψ 2 ∉ B_v)
  let Bad : Finset (SimpleGraph.cycleGraph 4 →g G n) := Finset.univ \ Good
  have hbad_sub : Bad ⊆
      (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 0 ∈ B_v) ∪
      (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 2 ∈ B_v) := by
    intro ψ hψ
    simp only [Bad, Good, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_and, not_not] at hψ
    by_cases h0 : ψ 0 ∈ B_v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ h0⟩)
  have hbad_card : (Bad.card : ℝ) ≤ 2 * δ * (n : ℝ) ^ 4 := by
    have h0 := card_filter_cycleFour_mem_le_degree_sum (G n) B_v (by decide) cycleFour_cov_0123
    have h2 := card_filter_cycleFour_mem_le_degree_sum (G n) B_v (by decide) cycleFour_cov_2103
    have hle := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    have hle' : (Bad.card : ℝ) ≤
        2 * (∑ x ∈ B_v, ((G n).degree x : ℝ)) * (n : ℝ) ^ 2 := by
      have hcast : (Bad.card : ℝ) ≤
          ((∑ x ∈ B_v, (G n).degree x) * Fintype.card (Fin n) ^ 2 +
            (∑ x ∈ B_v, (G n).degree x) * Fintype.card (Fin n) ^ 2 : ℕ) :=
        by exact_mod_cast hle.trans (Nat.add_le_add h0 h2)
      push_cast at hcast
      simp only [Fintype.card_fin] at hcast
      linarith
    calc (Bad.card : ℝ) ≤ 2 * (∑ x ∈ B_v, ((G n).degree x : ℝ)) * (n : ℝ) ^ 2 := hle'
      _ ≤ 2 * (δ * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by gcongr
      _ = 2 * δ * (n : ℝ) ^ 4 := by ring
  have hgood_bound : (Good.card : ℝ) / (n : ℝ) ^ 4 ≤ p ^ 4 / (1 - δ) ^ 8 + η / c_den := by
    have hbase_pos : 0 ≤ (1 - δ) * A := mul_nonneg (sub_nonneg.mpr hδ_lt_1.le) hA_pos.le
    have hterm_ge : ∀ ψ ∈ Good, ((1 - δ) * A) ^ 8 ≤ a (ψ 0) ^ 4 * a (ψ 2) ^ 4 := by
      intro ψ hψ
      have hψ' := (Finset.mem_filter.mp hψ).2
      have h0_not : ¬ δ * A ≤ |a (ψ 0) - A| := fun h ↦
        hψ'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2_not : ¬ δ * A ≤ |a (ψ 2) - A| := fun h ↦
        hψ'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h0_ge : (1 - δ) * A ≤ a (ψ 0) := by
        have := (abs_lt.mp (lt_of_not_ge h0_not)).1; linarith
      have h2_ge : (1 - δ) * A ≤ a (ψ 2) := by
        have := (abs_lt.mp (lt_of_not_ge h2_not)).1; linarith
      have hp0 : ((1 - δ) * A) ^ 4 ≤ a (ψ 0) ^ 4 := pow_le_pow_left₀ hbase_pos h0_ge 4
      have hp2 : ((1 - δ) * A) ^ 4 ≤ a (ψ 2) ^ 4 := pow_le_pow_left₀ hbase_pos h2_ge 4
      calc ((1 - δ) * A) ^ 8 = ((1 - δ) * A) ^ 4 * ((1 - δ) * A) ^ 4 := by ring
        _ ≤ a (ψ 0) ^ 4 * a (ψ 2) ^ 4 := mul_le_mul hp0 hp2 (by positivity) (by positivity)
    have hsum_good : (Good.card : ℝ) * ((1 - δ) * A) ^ 8 ≤
        (Nat.card (graphTripleTwoThird T v₀ →g G n) : ℝ) := by
      have h1 : (Good.card : ℝ) * ((1 - δ) * A) ^ 8 ≤
          ∑ ψ ∈ Good, a (ψ 0) ^ 4 * a (ψ 2) ^ 4 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm_ge
      have h2 : ∑ ψ ∈ Good, a (ψ 0) ^ 4 * a (ψ 2) ^ 4 ≤
          ∑ ψ : SimpleGraph.cycleGraph 4 →g G n, a (ψ 0) ^ 4 * a (ψ 2) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
          fun _ _ _ ↦ by positivity
      have h3 : ∑ ψ : SimpleGraph.cycleGraph 4 →g G n, a (ψ 0) ^ 4 * a (ψ 2) ^ 4 =
          (Nat.card (graphTripleTwoThird T v₀ →g G n) : ℝ) := by
        rw [card_graphTripleTwoThird_hom_eq_sum_cycleFour]
        push_cast; rfl
      exact h1.trans (h2.trans_eq h3)
    have hpow_eq : ((1 - δ) * A) ^ 8 = c_den * (n : ℝ) ^ (8 * N - 8) := by
      dsimp only [A, c_den]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (N - 1) * 8 = 8 * N - 8 by omega]
      ring
    have hcard3_eq : (Nat.card (graphTripleTwoThird T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n) *
          (n : ℝ) ^ (8 * N - 4) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_3, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp_n : (n : ℝ) ^ (8 * N - 4) = (n : ℝ) ^ 4 * (n : ℝ) ^ (8 * N - 8) := by
      rw [← pow_add, show 4 + (8 * N - 8) = 8 * N - 4 by omega]
    rw [hpow_eq, hcard3_eq, hexp_n] at hsum_good
    have hdiv_n : (Good.card : ℝ) * c_den ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n) * (n : ℝ) ^ 4 :=
      le_of_mul_le_mul_right (by convert hsum_good using 1 <;> ring) (pow_pos hn_real (8 * N - 8))
    have hdiv_final : (Good.card : ℝ) / (n : ℝ) ^ 4 ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n) / c_den := by
      rw [div_le_div_iff₀ (pow_pos hn_real 4) hc_den_pos]; exact hdiv_n
    calc (Good.card : ℝ) / (n : ℝ) ^ 4
        ≤ TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n) / c_den :=
          hdiv_final
      _ ≤ (p ^ (8 * M + 4) + η) / c_den := div_le_div_of_nonneg_right h3_n hc_den_pos.le
      _ = p ^ (8 * M + 4) / c_den + η / c_den := add_div _ _ _
      _ = p ^ 4 / (1 - δ) ^ 8 + η / c_den := by
          congr 1; dsimp only [c_den]
          rw [show 8 * M + 4 = 4 + 8 * M by omega, pow_add, mul_comm (p ^ 4) (p ^ (8 * M)),
            mul_comm ((1 - δ) ^ 8) (p ^ (8 * M)), mul_div_mul_left _ _ (pow_pos hp.1 _).ne']
  have htotal : (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) =
      (Good.card : ℝ) + (Bad.card : ℝ) :=
    card_cycleFour_hom_eq_add_sdiff (G n) Good
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin, htotal,
    add_div]
  have hbad_div : (Bad.card : ℝ) / (n : ℝ) ^ 4 ≤ 2 * δ := by
    rw [div_le_iff₀ (pow_pos hn_real 4)]; exact hbad_card
  have hη_eq : η / c_den = p ^ 4 + ε - (p ^ 4 / (1 - δ) ^ 8 + 2 * δ) := by
    dsimp only [η]; exact mul_div_cancel_right₀ _ hc_den_pos.ne'
  linarith

/-- Isomorphism-invariant form of **Lemma 4.4** (`lemma:triple_second`): any three skeletal
graphs isomorphic respectively to $e$, $T'$, and $\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$
form a forcing set. -/
theorem isForcingSet_tripleSecond_of_iso {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V)
    {H₁ H₂ H₃ : SkeletalGraph}
    (e₁ : H₁.2 ≃g (⊤ : SimpleGraph (Fin 2))) (e₂ : H₂.2 ≃g graphTPrime T v₀)
    (e₃ : H₃.2 ≃g graphTripleTwoThird T v₀) :
    IsForcingSet {H₁, H₂, H₃} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith]
  intro G p hp ht
  let M : ℕ := edgeCount T
  have he1_card : H₁.2.edgeSet.ncard = 1 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₁]; exact params_top_fin_two.2.1
  have he2_card : H₂.2.edgeSet.ncard = M + 1 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₂]; exact (params_graphTPrime T v₀).2.1
  have he3_card : H₃.2.edgeSet.ncard = 8 * M + 4 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₃]; exact (params_graphTripleTwoThird T v₀).2.1
  have ht1 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      Filter.atTop (nhds p) := by
    have h := ht H₁ (Set.mem_insert _ _)
    rw [he1_card, pow_one] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₁ (G n)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (M + 1))) := by
    have h := ht H₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [he2_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₂ (G n)
  have ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleTwoThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (8 * M + 4))) := by
    have h := ht H₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [he3_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₃ (G n)
  have hc4_tendsto := tendsto_cycleFour_of_tendsto_top_two_and_le ht1
    (tripleSecond_cycleFour_upper T v₀ hp ht1 ht2 ht3)
  refine (isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith _).mp
    isForcingSet_edge_cycleFour G p hp ?_
  intro H hH
  rcases hH with rfl | rfl
  · have hm : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← edgeCount_def]; exact params_top_fin_two.2.1
    rwa [hm, pow_one]
  · have hm : (SimpleGraph.cycleGraph 4).edgeSet.ncard = 4 := by
      rw [← edgeCount_def]; exact (params_cycleGraph_even (a := 2) le_rfl).2.1
    rwa [hm]

/-- **Lemma 4.4** (`lemma:triple_second`): for any finite graph `T` with root `v₀`, the triple
$\mathcal{H}_2(T) = \{e, T', \mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')\}$ is forcing. -/
theorem isForcingSet_tripleSecond {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) :
    IsForcingSet {⟨2, ⊤⟩,
      toSkeletalGraph (graphTPrime T v₀),
      toSkeletalGraph (graphTripleTwoThird T v₀)} :=
  isForcingSet_tripleSecond_of_iso T v₀ SimpleGraph.Iso.refl (toSkeletalGraphIso _)
    (toSkeletalGraphIso _)

/-- Isomorphism-quotient form of **Lemma 4.4**: $\mathcal{H}_2(T)$ is forcing in
`FinGraphIso` for any `[Finite V]`. -/
theorem isForcingIsoSet_tripleSecond {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V) :
    IsForcingIsoSet {SimpleGraph.toFinGraphIso (⊤ : SimpleGraph (Fin 2)),
      SimpleGraph.toFinGraphIso (graphTPrime T v₀),
      SimpleGraph.toFinGraphIso (graphTripleTwoThird T v₀)} := by
  have : Fintype V := Fintype.ofFinite V
  have hfor := isForcingSet_tripleSecond T v₀
  rw [← isForcingIsoSet_image_mk_iff] at hfor
  simpa only [Set.image_insert_eq, Set.image_singleton, mk_toSkeletalGraph_eq_toFinGraphIso,
    mk_finGraphIso_skeletal] using hfor

end TripleSecond

end Papers.arxiv_2312_05969

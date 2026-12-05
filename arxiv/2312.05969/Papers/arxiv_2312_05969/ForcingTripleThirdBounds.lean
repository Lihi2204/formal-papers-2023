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
# Bounds and Jensen Stability for the Third Forcing Triple

This module proves the Cauchy–Schwarz upper bounds and two-stage Jensen stability estimates
needed for Lemma 4.4 (third forcing triple) of Nikola Spasić, "A note on forcing triples
with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Cauchy–Schwarz homomorphism-density inequalities**:
  `homDensityFin_graphTK_succ_sq_le`, `homDensityFin_graphDb0TNT2Prime_sq_le`.
- **Asymptotic upper bounds and Jensen stability**:
  `tripleThird_hdtn_le`, `tripleThird_htk_le`, `tripleThird_first_jensen`,
  `tripleThird_db0_upper`, `tripleThird_bad_card_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 4 (Forcing triples): Cauchy–Schwarz bounds and degree / rooted-count stability
  estimates in the proof of Lemma 4.4.
-/

public section
noncomputable section

open Asymptotics Filter
open scoped Finset Topology

namespace Papers.arxiv_2312_05969

/-! ### Bounds and Two-Stage Jensen Stability for $\mathcal{H}_3(T)$ -/

section TripleThirdBounds

lemma homDensityFin_graphTK_succ_sq_le {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (graphTK (Fintype.card V + 1) T v₀) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) G := by
  classical
  let N : ℕ := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves N (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hv1 : Fintype.card (V ⊕ Fin (N + 1)) = 2 * N + 1 := by simp [N]; omega
  have hv2 :
      Fintype.card (DoubleOverVert ({0} : Finset ℕ)
          (attachLeaves N (ofRooted T v₀)) ⊕ Fin 2) = 4 * N + 1 := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert hN, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    change 2 * (N + N) - 1 + 2 = 4 * N + 1
    omega
  refine homDensityFin_sq_le_of_card_hom (k := 1) (by rw [hv1]; omega) (by rw [hv2]; omega) _ _ G
    (by rw [hv1, hv2]; omega) ?_
  rw [card_graphTK_hom, card_graphDb0TNT2Prime_hom]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset W))
    (f := fun x : W ↦ (rootedHomCount T v₀ G x : ℝ) * (G.degree x : ℝ) ^ (N + 1))
  have hsq : ∀ x : W,
      ((rootedHomCount T v₀ G x : ℝ) * (G.degree x : ℝ) ^ (N + 1)) ^ 2 =
        (G.degree x : ℝ) ^ (2 * N + 2) * (rootedHomCount T v₀ G x : ℝ) ^ 2 := fun x ↦ by
    rw [mul_pow, ← pow_mul, show (N + 1) * 2 = 2 * N + 2 by omega, mul_comm]
  simp_rw [hsq] at hcs
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.card_univ, nsmul_eq_mul,
    pow_one] using hcs

lemma homDensityFin_graphDb0TNT2Prime_sq_le {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) G := by
  classical
  let N : ℕ := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves N (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  let DFN := doubleOver ({0} : Finset ℕ) (attachLeaves N (ofRooted T v₀))
  have hv1 :
      Fintype.card (DoubleOverVert ({0} : Finset ℕ)
          (attachLeaves N (ofRooted T v₀)) ⊕ Fin 2) = 4 * N + 1 := by
    rw [Fintype.card_sum, card_doubleOver_zero_vert hN, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    change 2 * (N + N) - 1 + 2 = 4 * N + 1
    omega
  have hv2 : Fintype.card (DoubleOverVert ({1, 2} : Finset ℕ) (attachTwo DFN)) = 8 * N := by
    have hp := (params_graphTripleThreeThird T v₀).1
    rwa [vertexCount_eq_card, vertexCount_eq_card] at hp
  refine homDensityFin_sq_le_of_card_hom (k := 2) (by rw [hv1]; omega) (by rw [hv2]; omega) _ _ G
    (by rw [hv1, hv2]; omega) ?_
  have hs1 : Nat.card (graphDb0TNT2Prime T v₀ →g G) =
      ∑ ψ : disconnectedPair.graph →g G, condHomCount (attachTwo DFN) disconnectedPair G ψ := by
    rw [graphDb0TNT2Prime_def]
    exact card_hom_eq_sum_condHomCount (labelSubgraph_disconnectedPair_attachTwo DFN) G
  have hs2 : Nat.card (graphTripleThreeThird T v₀ →g G) =
      ∑ ψ : disconnectedPair.graph →g G,
        condHomCount (attachTwo DFN) disconnectedPair G ψ ^ 2 := by
    rw [graphTripleThreeThird_def]
    exact card_doubleOver_hom_eq_sum_condHomCount_sq (labelSubgraph_disconnectedPair_attachTwo DFN)
      mem_one_two_iff_disconnectedPair_label_isSome G
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (disconnectedPair.graph →g G)))
    (f := fun ψ : disconnectedPair.graph →g G ↦
      (condHomCount (attachTwo DFN) disconnectedPair G ψ : ℝ))
  have hcard_dp := card_disconnectedPair_hom_univ_real G
  rw [hs1, hs2]
  simpa only [Nat.cast_sum, Nat.cast_pow, hcard_dp] using hcs

lemma tripleThird_hdtn_le {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    {G : GraphSeq} {p : ℝ} (hp : 0 ≤ p)
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V)))) :
    ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) ≤
        p ^ (2 * edgeCount T + 2 + 2 * Fintype.card V) + η := by
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  refine eventually_le_sqrt_add (pow_nonneg hp _)
    (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _)
    (fun n ↦ homDensityFin_graphDb0TNT2Prime_sq_le T v₀ (G n)) ?_
  intro η hη
  have hexp : (p ^ (2 * M + 2 + 2 * N)) ^ 2 = p ^ (4 * M + 4 + 4 * N) := by
    rw [← pow_mul]; ring_nf
  have hexp' : (p ^ (2 * edgeCount T + 2 + 2 * Fintype.card V)) ^ 2 =
      p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V) := hexp
  rw [hexp']
  exact (ht3.eventually (gt_mem_nhds
    (by linarith : p ^ (4 * M + 4 + 4 * N) < p ^ (4 * M + 4 + 4 * N) + η))).mono
    fun _ h ↦ h.le

lemma tripleThird_htk_le {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    {G : GraphSeq} {p : ℝ} (hp : 0 ≤ p)
    (hdtn_le : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) ≤
        p ^ (2 * edgeCount T + 2 + 2 * Fintype.card V) + η) :
    ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTK (Fintype.card V + 1) T v₀) (G n) ≤
        p ^ (edgeCount T + 1 + Fintype.card V) + η := by
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  refine eventually_le_sqrt_add (pow_nonneg hp _)
    (fun n ↦ TauCeti.DenseGraphLimits.homDensityFin_nonneg _ _)
    (fun n ↦ homDensityFin_graphTK_succ_sq_le T v₀ (G n)) ?_
  have hexp : (p ^ (M + 1 + N)) ^ 2 = p ^ (2 * M + 2 + 2 * N) := by
    rw [← pow_mul]; ring_nf
  simpa only [M, N, hexp] using hdtn_le

private lemma tripleThird_first_jensen {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ edgeCount T)))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (htk_le : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTK (Fintype.card V + 1) T v₀) (G n) ≤
        p ^ (edgeCount T + 1 + Fintype.card V) + η)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < n ∧
      ∀ B_e : Finset (Fin n),
        (∀ x ∈ B_e, δ₁ * (p * (n : ℝ)) ≤
            |(Nat.card ((G n).neighborSet x) : ℝ) - p * (n : ℝ)|) →
          ∑ x ∈ B_e, (rootedHomCount T v₀ (G n) x : ℝ) ≤ δ₁ * (n : ℝ) ^ Fintype.card V := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv_tp : Fintype.card (V ⊕ Fin 1) = N + 1 := by simp [N]
  have hv_tk : Fintype.card (V ⊕ Fin (N + 1)) = 2 * N + 1 := by simp [N]; omega
  let ε₁ : ℝ := δ₁ ^ 3 / 3
  have hε₁_pos : 0 < ε₁ := by positivity
  have hdiv1 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) /
        TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds p) := by
    have h := htp.div ht (pow_pos hp.1 M).ne'
    have hval : p ^ (M + 1) / p ^ M = p := by
      rw [pow_succ, mul_div_cancel_left₀ _ (pow_pos hp.1 M).ne']
    rwa [hval] at h
  have hdiv2 : ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTK (N + 1) T v₀) (G n) /
        TauCeti.DenseGraphLimits.homDensityFin T (G n) ≤ p ^ (N + 1) + η := by
    have h := eventually_div_le_of_le_and_tendsto (pow_nonneg hp.1.le _) (pow_pos hp.1 M) htk_le ht
    have hval : p ^ (M + 1 + N) / p ^ M = p ^ (N + 1) := by
      rw [show M + 1 + N = M + (N + 1) by omega, pow_add,
        mul_div_cancel_left₀ _ (pow_pos hp.1 M).ne']
    simpa only [M, N, hval] using h
  have ht_pos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < TauCeti.DenseGraphLimits.homDensityFin T (G n) :=
    ht.eventually (lt_mem_nhds (pow_pos hp.1 M))
  have hdiv1_low : ∀ᶠ n : ℕ in Filter.atTop,
      p * (1 - ε₁) ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) /
          TauCeti.DenseGraphLimits.homDensityFin T (G n) :=
    (hdiv1.eventually (lt_mem_nhds (by nlinarith [hp.1, hε₁_pos] : p * (1 - ε₁) < p))).mono
      fun _ h ↦ h.le
  have hdiv2_high : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTK (N + 1) T v₀) (G n) /
          TauCeti.DenseGraphLimits.homDensityFin T (G n) ≤ p ^ (N + 1) * (1 + ε₁) :=
    (hdiv2 (p ^ (N + 1) * ε₁) (mul_pos (pow_pos hp.1 _) hε₁_pos)).mono
      fun _ h ↦ h.trans_eq (by ring)
  filter_upwards [eventually_gt_atTop 0, ht_pos, hdiv1_low, hdiv2_high] with
      n hn_pos ht_n h1_n h2_n
  refine ⟨hn_pos, fun B_e hBe ↦ ?_⟩
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let t_cnt : ℕ := Nat.card (T →g G n)
  have ht_cnt_eq : (t_cnt : ℝ) =
      TauCeti.DenseGraphLimits.homDensityFin T (G n) * (n : ℝ) ^ N := by
    rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin,
      div_mul_cancel₀ _ (by positivity)]
  have ht_cnt_pos : (0 : ℝ) < t_cnt := by rw [ht_cnt_eq]; positivity
  have ht_cnt_le : (t_cnt : ℝ) ≤ (n : ℝ) ^ N := by
    rw [ht_cnt_eq]
    exact mul_le_of_le_one_left (by positivity) (TauCeti.DenseGraphLimits.homDensityFin_le_one _ _)
  let q : Fin n → ℝ := fun x ↦ (rootedHomCount T v₀ (G n) x : ℝ) / (t_cnt : ℝ)
  let a : Fin n → ℝ := fun x ↦ ((G n).degree x : ℝ)
  let A : ℝ := p * (n : ℝ)
  have hA_pos : 0 < A := mul_pos hp.1 hn_real
  have hq_sum : ∑ x : Fin n, q x = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_rootedHomCount_eq_card_hom]
    exact div_self ht_cnt_pos.ne'
  have hqa_sum : A * (1 - ε₁) ≤ ∑ x : Fin n, q x * a x := by
    have hsum_eq : ∑ x : Fin n, q x * a x =
        (Nat.card (graphTPrime T v₀ →g G n) : ℝ) / (t_cnt : ℝ) := by
      dsimp only [q, a]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Nat.cast_mul, ← Nat.cast_sum,
        card_graphTPrime_hom, mul_comm ((G n).degree _) (rootedHomCount T v₀ (G n) _)]
    have hcard_eq : (Nat.card (graphTPrime T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) * (n : ℝ) ^ (N + 1) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_tp, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ (N + 1) / (n : ℝ) ^ N = (n : ℝ) := by
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    rw [hsum_eq, hcard_eq, ht_cnt_eq, mul_div_mul_comm, hexp]
    have hmul := mul_le_mul_of_nonneg_right h1_n hn_real.le
    exact hmul.trans_eq' (by dsimp only [A]; ring)
  have hqa_pow_sum : ∑ x : Fin n, q x * a x ^ (N + 1) ≤ A ^ (N + 1) * (1 + ε₁) := by
    have hsum_eq : ∑ x : Fin n, q x * a x ^ (N + 1) =
        (Nat.card (graphTK (N + 1) T v₀ →g G n) : ℝ) / (t_cnt : ℝ) := by
      dsimp only [q, a]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Nat.cast_pow, ← Nat.cast_mul,
        ← Nat.cast_sum, ← card_graphTK_hom]
    have hcard_eq : (Nat.card (graphTK (N + 1) T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphTK (N + 1) T v₀) (G n) *
          (n : ℝ) ^ (2 * N + 1) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_tk, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ (2 * N + 1) / (n : ℝ) ^ N = (n : ℝ) ^ (N + 1) := by
      rw [show 2 * N + 1 = (N + 1) + N by omega, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    rw [hsum_eq, hcard_eq, ht_cnt_eq, mul_div_mul_comm, hexp]
    have hmul := mul_le_mul_of_nonneg_right h2_n (pow_nonneg hn_real.le (N + 1))
    refine hmul.trans_eq ?_
    dsimp only [A]; rw [mul_pow]; ring
  have hj := lemma_jensen_explicit hδ₁ (by omega : 2 ≤ N + 1) a q (fun _ ↦ Nat.cast_nonneg _)
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) ht_cnt_pos.le) hq_sum hA_pos hqa_sum hqa_pow_sum
  have hdiv_le : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ δ₁ * A ≤ |a x - A|),
      (rootedHomCount T v₀ (G n) x : ℝ)) / (t_cnt : ℝ) ≤ δ₁ := by
    simpa only [q, ← Finset.sum_div] using hj
  have hfilt_le : (∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ δ₁ * A ≤ |a x - A|),
      (rootedHomCount T v₀ (G n) x : ℝ)) ≤ δ₁ * (n : ℝ) ^ N :=
    ((div_le_iff₀ ht_cnt_pos).mp hdiv_le).trans (mul_le_mul_of_nonneg_left ht_cnt_le hδ₁.le)
  have hsub : B_e ⊆ Finset.univ.filter (fun x : Fin n ↦ δ₁ * A ≤ |a x - A|) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
      Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
    simpa only [a, A, hdeg] using hBe x hx
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
    hfilt_le

lemma tripleThird_db0_upper {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ edgeCount T)))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V)))) :
    ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0 T v₀) (G n) ≤ p ^ (2 * edgeCount T) + η := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv_db0 : Fintype.card (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀)) = 2 * N - 1 :=
    card_doubleOver_zero_vert (ofRooted_label_zero T v₀)
  have hv_dtn :
      Fintype.card (DoubleOverVert ({0} : Finset ℕ) (attachLeaves N (ofRooted T v₀)) ⊕ Fin 2) =
        4 * N + 1 := by
    have hN : (attachLeaves N (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
      rw [attachLeaves_label_zero, ofRooted_label_zero]; rfl
    rw [Fintype.card_sum, card_doubleOver_zero_vert hN, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    change 2 * (N + N) - 1 + 2 = 4 * N + 1
    omega
  have hdtn_le := tripleThird_hdtn_le T v₀ hp.1.le ht3
  have htk_le := tripleThird_htk_le T v₀ hp.1.le hdtn_le
  intro η hη
  have hcont : ContinuousAt (fun t : ℝ ↦ p ^ (2 * M) / (1 - t) ^ (2 * N + 2) + t) 0 := by
    refine ContinuousAt.add (ContinuousAt.div continuousAt_const
      ((continuousAt_const.sub continuousAt_id).pow (2 * N + 2)) (by norm_num))
      continuousAt_id
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont η hη
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hlim_lt : p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + δ < p ^ (2 * M) + η := by
    have hd := hr_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq, sub_zero, one_pow _, div_one, add_zero, abs_lt] at hd
    linarith
  let c_den : ℝ := ((1 - δ) * p) ^ (2 * N + 2)
  have hc_den_pos : 0 < c_den := pow_pos (mul_pos (sub_pos.mpr hδ_lt_1) hp.1) (2 * N + 2)
  let η' : ℝ := (p ^ (2 * M) + η - (p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + δ)) * c_den
  have hη'_pos : 0 < η' := mul_pos (sub_pos.mpr hlim_lt) hc_den_pos
  filter_upwards [tripleThird_first_jensen T v₀ hp ht htp htk_le hδ_pos, hdtn_le η' hη'_pos] with
      n ⟨hn_pos, hBe_sum⟩ hdtn_n
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let B_e : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)|)
  let a : Fin n → ℝ := fun x ↦ (rootedHomCount T v₀ (G n) x : ℝ)
  have hbad_sq : ∑ x ∈ B_e, a x ^ 2 ≤ δ * (n : ℝ) ^ (2 * N - 1) := by
    have hle : ∀ x ∈ B_e, a x ^ 2 ≤ (n : ℝ) ^ (N - 1) * a x := fun x _ ↦ by
      have hroot : a x ≤ (n : ℝ) ^ (N - 1) := by
        dsimp only [a]
        exact_mod_cast (rootedHomCount_le_pow T v₀ (G n) x).trans_eq (by simp [N])
      calc a x ^ 2 = a x * a x := sq (a x)
        _ ≤ (n : ℝ) ^ (N - 1) * a x := mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg _)
    calc ∑ x ∈ B_e, a x ^ 2 ≤ ∑ x ∈ B_e, (n : ℝ) ^ (N - 1) * a x := Finset.sum_le_sum hle
      _ = (n : ℝ) ^ (N - 1) * ∑ x ∈ B_e, a x := (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ) ^ (N - 1) * (δ * (n : ℝ) ^ N) := by
          refine mul_le_mul_of_nonneg_left (hBe_sum B_e fun x hx ↦ ?_) (by positivity)
          have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
            Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
          simpa only [hdeg] using (Finset.mem_filter.mp hx).2
      _ = δ * (n : ℝ) ^ (2 * N - 1) := by
          rw [mul_left_comm, ← pow_add, show (N - 1) + N = 2 * N - 1 by omega]
  have hgood_sq : ∑ x ∈ Finset.univ \ B_e, a x ^ 2 ≤
      (p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + η' / c_den) * (n : ℝ) ^ (2 * N - 1) := by
    have hbase_pos : 0 ≤ (1 - δ) * p * (n : ℝ) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ_lt_1.le) hp.1.le) hn_real.le
    have hterm : ∀ x ∈ Finset.univ \ B_e,
        ((1 - δ) * p * (n : ℝ)) ^ (2 * N + 2) * a x ^ 2 ≤
          ((G n).degree x : ℝ) ^ (2 * N + 2) * a x ^ 2 := fun x hx ↦ by
      have hnot : ¬ δ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)| := fun h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hdeg_ge : (1 - δ) * p * (n : ℝ) ≤ ((G n).degree x : ℝ) := by
        have := (abs_lt.mp (lt_of_not_ge hnot)).1; linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_pos hdeg_ge _) (sq_nonneg _)
    have hsum1 : ((1 - δ) * p * (n : ℝ)) ^ (2 * N + 2) * ∑ x ∈ Finset.univ \ B_e, a x ^ 2 ≤
        (Nat.card (graphDb0TNT2Prime T v₀ →g G n) : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hterm).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
        fun _ _ _ ↦ by positivity).trans_eq ?_
      rw [card_graphDb0TNT2Prime_hom]
      push_cast; rfl
    have hpow_split : ((1 - δ) * p * (n : ℝ)) ^ (2 * N + 2) = c_den * (n : ℝ) ^ (2 * N + 2) := by
      dsimp only [c_den]; rw [mul_pow]
    have hcard_eq : (Nat.card (graphDb0TNT2Prime T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) *
          (n : ℝ) ^ (4 * N + 1) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_dtn, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp_n : (n : ℝ) ^ (4 * N + 1) = (n : ℝ) ^ (2 * N + 2) * (n : ℝ) ^ (2 * N - 1) := by
      rw [← pow_add, show (2 * N + 2) + (2 * N - 1) = 4 * N + 1 by omega]
    rw [hpow_split, hcard_eq, hexp_n] at hsum1
    have hdiv1 : c_den * ∑ x ∈ Finset.univ \ B_e, a x ^ 2 ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) *
          (n : ℝ) ^ (2 * N - 1) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hn_real (2 * N + 2))
      linarith [hsum1]
    have hdiv2 : ∑ x ∈ Finset.univ \ B_e, a x ^ 2 ≤
        (TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) / c_den) *
          (n : ℝ) ^ (2 * N - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_den_pos]
      linarith [hdiv1]
    have hratio : TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) / c_den ≤
        p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + η' / c_den := by
      calc TauCeti.DenseGraphLimits.homDensityFin (graphDb0TNT2Prime T v₀) (G n) / c_den
          ≤ (p ^ (2 * M + 2 + 2 * N) + η') / c_den :=
            div_le_div_of_nonneg_right hdtn_n hc_den_pos.le
        _ = p ^ (2 * M + 2 + 2 * N) / c_den + η' / c_den := add_div _ _ _
        _ = p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + η' / c_den := by
            congr 1; dsimp only [c_den]
            rw [mul_pow, show 2 * M + 2 + 2 * N = 2 * M + (2 * N + 2) by omega, pow_add,
              mul_div_mul_right _ _ (pow_pos hp.1 _).ne']
    exact hdiv2.trans (mul_le_mul_of_nonneg_right hratio (by positivity))
  have hsum_split : (Nat.card (graphDb0 T v₀ →g G n) : ℝ) =
      (∑ x ∈ B_e, a x ^ 2) + ∑ x ∈ Finset.univ \ B_e, a x ^ 2 := by
    rw [card_graphDb0_hom]
    push_cast
    exact (Finset.sum_sdiff (Finset.subset_univ B_e)).symm.trans (add_comm _ _)
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_db0, Fintype.card_fin, hsum_split, add_div]
  have hbad_div : (∑ x ∈ B_e, a x ^ 2) / (n : ℝ) ^ (2 * N - 1) ≤ δ := by
    rw [div_le_iff₀ (pow_pos hn_real _)]; exact hbad_sq
  have hgood_div : (∑ x ∈ Finset.univ \ B_e, a x ^ 2) / (n : ℝ) ^ (2 * N - 1) ≤
      p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + η' / c_den := by
    rw [div_le_iff₀ (pow_pos hn_real _)]; exact hgood_sq
  have hη'_eq : η' / c_den = p ^ (2 * M) + η - (p ^ (2 * M) / (1 - δ) ^ (2 * N + 2) + δ) := by
    dsimp only [η']; exact mul_div_cancel_right₀ _ hc_den_pos.ne'
  linarith

lemma tripleThird_bad_card_bound {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ edgeCount T)))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V))))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₂_lt : δ₂ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧
        (({x : Fin n | δ₁ * (p * (n : ℝ)) ≤
              |(Nat.card ((G n).neighborSet x) : ℝ) - p * (n : ℝ)|} ∪
            {x : Fin n | δ₂ * (p ^ edgeCount T * (n : ℝ) ^ (Fintype.card V - 1)) ≤
              |(rootedHomCount T v₀ (G n) x : ℝ) -
                p ^ edgeCount T * (n : ℝ) ^ (Fintype.card V - 1)|}).ncard : ℝ) ≤
          (δ₁ / ((1 - δ₂) * p ^ edgeCount T) + δ₂) * (n : ℝ) := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv_db0 : Fintype.card (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀)) = 2 * N - 1 :=
    card_doubleOver_zero_vert (ofRooted_label_zero T v₀)
  have hdtn_le := tripleThird_hdtn_le T v₀ hp.1.le ht3
  have htk_le := tripleThird_htk_le T v₀ hp.1.le hdtn_le
  let ε₂ : ℝ := δ₂ ^ 3 / 3
  have hε₂_pos : 0 < ε₂ := by positivity
  have ht_low : ∀ᶠ n : ℕ in Filter.atTop,
      p ^ M * (1 - ε₂) ≤ TauCeti.DenseGraphLimits.homDensityFin T (G n) :=
    (ht.eventually (lt_mem_nhds (by
      have hpM : 0 < p ^ M := pow_pos hp.1 M; nlinarith : p ^ M * (1 - ε₂) < p ^ M))).mono
      fun _ h ↦ h.le
  have hdb0_high : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphDb0 T v₀) (G n) ≤
        p ^ (2 * M) * (1 + ε₂) := by
    have h := tripleThird_db0_upper T v₀ hp ht htp ht3 (p ^ (2 * M) * ε₂)
      (mul_pos (pow_pos hp.1 _) hε₂_pos)
    exact h.mono fun _ hn ↦ hn.trans_eq (by ring)
  filter_upwards [tripleThird_first_jensen T v₀ hp ht htp htk_le hδ₁, ht_low, hdb0_high] with
      n ⟨hn_pos, hBe_sum⟩ ht_n hdb0_n
  refine ⟨hn_pos, ?_⟩
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let q : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  let b : Fin n → ℝ := fun x ↦ (rootedHomCount T v₀ (G n) x : ℝ)
  let A₂ : ℝ := p ^ M * (n : ℝ) ^ (N - 1)
  have hA₂_pos : 0 < A₂ := mul_pos (pow_pos hp.1 M) (pow_pos hn_real _)
  have hq_sum : ∑ x : Fin n, q x = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hn_real.ne'
  have hqb_sum : A₂ * (1 - ε₂) ≤ ∑ x : Fin n, q x * b x := by
    have hsum_eq : ∑ x : Fin n, q x * b x = (Nat.card (T →g G n) : ℝ) / (n : ℝ) := by
      simp only [q, b, one_div, inv_mul_eq_div, ← Finset.sum_div, ← Nat.cast_sum,
        sum_rootedHomCount_eq_card_hom]
    have hcard_eq : (Nat.card (T →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin T (G n) * (n : ℝ) ^ N := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ N / (n : ℝ) = (n : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_add, pow_one]
      exact mul_div_cancel_right₀ _ hn_real.ne'
    rw [hsum_eq, hcard_eq, mul_div_assoc, hexp]
    exact (mul_le_mul_of_nonneg_right ht_n (by positivity)).trans_eq' (by dsimp only [A₂]; ring)
  have hqb2_sum : ∑ x : Fin n, q x * b x ^ 2 ≤ A₂ ^ 2 * (1 + ε₂) := by
    have hsum_eq : ∑ x : Fin n, q x * b x ^ 2 =
        (Nat.card (graphDb0 T v₀ →g G n) : ℝ) / (n : ℝ) := by
      simp only [q, b, one_div, inv_mul_eq_div, ← Finset.sum_div, ← Nat.cast_pow, ← Nat.cast_sum,
        ← card_graphDb0_hom]
    have hcard_eq : (Nat.card (graphDb0 T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphDb0 T v₀) (G n) * (n : ℝ) ^ (2 * N - 1) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_db0, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp : (n : ℝ) ^ (2 * N - 1) / (n : ℝ) = ((n : ℝ) ^ (N - 1)) ^ 2 := by
      conv_rhs => rw [← pow_mul, show (N - 1) * 2 = 2 * N - 2 by omega]
      conv_lhs =>
        rw [show 2 * N - 1 = (2 * N - 2) + 1 by omega, pow_add, pow_one,
          mul_div_cancel_right₀ _ hn_real.ne']
    rw [hsum_eq, hcard_eq, mul_div_assoc, hexp]
    refine (mul_le_mul_of_nonneg_right hdb0_n (sq_nonneg ((n : ℝ) ^ (N - 1)))).trans_eq ?_
    dsimp only [A₂]
    rw [mul_pow, show (p ^ M) ^ 2 = p ^ (2 * M) by rw [← pow_mul, mul_comm]]
    ring
  have hj := lemma_jensen_explicit hδ₂ (le_refl 2) b q (fun _ ↦ Nat.cast_nonneg _)
    (fun _ ↦ div_nonneg zero_le_one hn_real.le) hq_sum hA₂_pos hqb_sum hqb2_sum
  let B_e : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ₁ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)|)
  let B_T : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ δ₂ * A₂ ≤ |b x - A₂|)
  have hBT_card : (B_T.card : ℝ) ≤ δ₂ * (n : ℝ) := by
    have hsum_card : ∑ _ ∈ B_T, (1 : ℝ) / (n : ℝ) = (B_T.card : ℝ) / (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_card, div_le_iff₀ hn_real] at hj
    exact hj
  have hdiff_card : ((B_e \ B_T).card : ℝ) ≤ (δ₁ / ((1 - δ₂) * p ^ M)) * (n : ℝ) := by
    have hc_pos : 0 < (1 - δ₂) * p ^ M := mul_pos (sub_pos.mpr hδ₂_lt) (pow_pos hp.1 M)
    have hterm : ∀ x ∈ B_e \ B_T, (1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1) ≤ b x := fun x hx ↦ by
      have hnot : ¬ δ₂ * A₂ ≤ |b x - A₂| := fun h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have := (abs_lt.mp (lt_of_not_ge hnot)).1
      dsimp only [A₂] at this
      linarith
    have hsum_le : ((B_e \ B_T).card : ℝ) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ≤
        δ₁ * (n : ℝ) ^ N := by
      calc ((B_e \ B_T).card : ℝ) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1))
          = ∑ _ ∈ B_e \ B_T, (1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ B_e \ B_T, b x := Finset.sum_le_sum hterm
        _ ≤ ∑ x ∈ B_e, b x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
            fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ δ₁ * (n : ℝ) ^ N := by
            refine hBe_sum B_e fun x hx ↦ ?_
            have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
              Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
            simpa only [hdeg] using (Finset.mem_filter.mp hx).2
    have hexp_n : (n : ℝ) ^ N = (n : ℝ) * (n : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
    rw [hexp_n] at hsum_le
    have hmul_pos : 0 < (n : ℝ) ^ (N - 1) := pow_pos hn_real _
    have h1 : ((B_e \ B_T).card : ℝ) * ((1 - δ₂) * p ^ M) ≤ δ₁ * (n : ℝ) :=
      le_of_mul_le_mul_right (by convert hsum_le using 1 <;> ring) hmul_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have hunion : ((B_e ∪ B_T).card : ℝ) ≤ ((B_e \ B_T).card : ℝ) + (B_T.card : ℝ) := by
    have hsub : B_e ∪ B_T ⊆ (B_e \ B_T) ∪ B_T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · by_cases hxT : x ∈ B_T
        · exact Finset.mem_union_right _ hxT
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
      · exact Finset.mem_union_right _ hx
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hset_eq :
      ({x : Fin n | δ₁ * (p * (n : ℝ)) ≤
          |(Nat.card ((G n).neighborSet x) : ℝ) - p * (n : ℝ)|} ∪
        {x : Fin n | δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤
          |b x - p ^ M * (n : ℝ) ^ (N - 1)|}) = ↑(B_e ∪ B_T) := by
    ext x
    have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
      Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdeg]
    simp [B_e, B_T, b, A₂]
  rw [hset_eq, Set.ncard_coe_finset]
  change ((B_e ∪ B_T).card : ℝ) ≤ (δ₁ / ((1 - δ₂) * p ^ M) + δ₂) * (n : ℝ)
  linarith

end TripleThirdBounds

end Papers.arxiv_2312_05969

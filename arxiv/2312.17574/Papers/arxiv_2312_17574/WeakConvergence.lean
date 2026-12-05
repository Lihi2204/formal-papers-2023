module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2312_17574.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Weak Convergence of Remote Projections (Section 3)

This module formalizes the weak convergence theorems from Section 3 of Borodin and Kopecká
(*Convergence of remote projections onto convex sets*, `arXiv:2312.17574`, `main.tex:579-686`,
`851-867`):

* `Papers.«arxiv-2312.17574».theorem3_unique_partialWeakLimit_in_inter`: uniqueness of partial weak
  limits lying in the intersection `⋂ β, C β` (`main.tex:599-604, 644`).
* `Papers.«arxiv-2312.17574».theorem2`: Bregman-type weak convergence under uniformly bounded gaps
  between indices with `t_k > δ` (`\label{theorem2}`, `main.tex:583-604`).
* `Papers.«arxiv-2312.17574».corollary_walmostperiodic`: Dye–Reich weak convergence for
  quasi-periodic projections onto finitely many closed convex sets (`\label{walmostperiodic}`,
  `main.tex:608-621`).
* `Papers.«arxiv-2312.17574».theorem3_i_to_ii`, `Papers.«arxiv-2312.17574».theorem3_ii_to_iii`,
  `Papers.«arxiv-2312.17574».theorem3_iii_to_i`, `Papers.«arxiv-2312.17574».theorem3`, and
  `Papers.«arxiv-2312.17574».theorem3_univ`: characterization of `∑ t_n^2 = ∞` via existence of a
  partial weak limit in the intersection and via Weak Greedy Algorithm residuals having `0` as a
  partial weak limit (`\label{theorem3}`, `main.tex:631-686`).
* `Papers.«arxiv-2312.17574».remark_spanning_set`: weak convergence for arbitrary weakness
  parameters when the affine hull of `⋂ β, C β` is dense in `H` (`\label{spanning set}`,
  `main.tex:851-867`).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Uniqueness of Partial Weak Limits in the Intersection and Theorem 2 -/

section Theorem2Section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any two partial weak limits of a remote projection sequence that both belong to `⋂ β, C β`
must coincide (`main.tex:599-604, 644`). -/
theorem theorem3_unique_partialWeakLimit_in_inter {Ω : Type*} {C : Ω → Set H}
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    {v w : H} (hv_mem : v ∈ ⋂ β, C β) (hw_mem : w ∈ ⋂ β, C β)
    (hv_lim : HasPartialWeakLimit x v) (hw_lim : HasPartialWeakLimit x w) :
    v = w := by
  have hv_anti : Antitone (fun n ↦ ‖x n - v‖) := hrem.antitone_norm_sub hclosed hconv hv_mem
  have hw_anti : Antitone (fun n ↦ ‖x n - w‖) := hrem.antitone_norm_sub hclosed hconv hw_mem
  have hv_conv : ∃ Lv : ℝ, Tendsto (fun n ↦ ‖x n - v‖) atTop (𝓝 Lv) :=
    ⟨⨅ n, ‖x n - v‖, tendsto_atTop_ciInf hv_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩⟩
  have hw_conv : ∃ Lw : ℝ, Tendsto (fun n ↦ ‖x n - w‖) atTop (𝓝 Lw) :=
    ⟨⨅ n, ‖x n - w‖, tendsto_atTop_ciInf hw_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩⟩
  obtain ⟨Lv, hLv⟩ := hv_conv
  obtain ⟨Lw, hLw⟩ := hw_conv
  let d : ℕ → ℝ := fun n ↦ ‖x n - v‖ ^ 2 - ‖x n - w‖ ^ 2
  have hd_tend : Tendsto d atTop (𝓝 (Lv ^ 2 - Lw ^ 2)) := (hLv.pow 2).sub (hLw.pow 2)
  have hd_eq1 : ∀ n, d n = 2 * ⟪v - x n, v - w⟫_ℝ - ‖v - w‖ ^ 2 := fun n ↦ by
    dsimp only [d]
    have hsplit : x n - w = (x n - v) + (v - w) := by abel
    rw [hsplit, norm_add_sq_real]
    have hneg : ⟪x n - v, v - w⟫_ℝ = -⟪v - x n, v - w⟫_ℝ := by
      rw [show x n - v = -(v - x n) by abel, inner_neg_left]
    linarith
  have hd_eq2 : ∀ n, d n = 2 * ⟪x n - w, w - v⟫_ℝ + ‖w - v‖ ^ 2 := fun n ↦ by
    dsimp only [d]
    have hsplit : x n - v = (x n - w) + (w - v) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hasPartialWeakLimit_iff.mp hv_lim
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hasPartialWeakLimit_iff.mp hw_lim
  have h1 : Tendsto (d ∘ φ) atTop (𝓝 (-‖v - w‖ ^ 2)) := by
    have hin : Tendsto (fun i ↦ ⟪v - w, x (φ i)⟫_ℝ) atTop (𝓝 ⟪v - w, v⟫_ℝ) :=
      tendstoWeakly_iff_forall_inner.mp hφ_lim (v - w)
    have hsub : Tendsto (fun i ↦ 2 * (⟪v - w, v⟫_ℝ - ⟪v - w, x (φ i)⟫_ℝ) - ‖v - w‖ ^ 2)
        atTop (𝓝 (2 * (⟪v - w, v⟫_ℝ - ⟪v - w, v⟫_ℝ) - ‖v - w‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hin).const_mul 2).sub_const _
    have hsim : 2 * (⟪v - w, v⟫_ℝ - ⟪v - w, v⟫_ℝ) - ‖v - w‖ ^ 2 = -‖v - w‖ ^ 2 := by ring
    rw [hsim] at hsub
    refine hsub.congr fun i ↦ ?_
    change 2 * (⟪v - w, v⟫_ℝ - ⟪v - w, x (φ i)⟫_ℝ) - ‖v - w‖ ^ 2 = d (φ i)
    rw [hd_eq1 (φ i), ← inner_sub_right, real_inner_comm]
  have h2 : Tendsto (d ∘ ψ) atTop (𝓝 (‖v - w‖ ^ 2)) := by
    have hin : Tendsto (fun j ↦ ⟪w - v, x (ψ j)⟫_ℝ) atTop (𝓝 ⟪w - v, w⟫_ℝ) :=
      tendstoWeakly_iff_forall_inner.mp hψ_lim (w - v)
    have hsub : Tendsto (fun j ↦ 2 * (⟪w - v, x (ψ j)⟫_ℝ - ⟪w - v, w⟫_ℝ) + ‖w - v‖ ^ 2)
        atTop (𝓝 (2 * (⟪w - v, w⟫_ℝ - ⟪w - v, w⟫_ℝ) + ‖w - v‖ ^ 2)) :=
      ((hin.sub tendsto_const_nhds).const_mul 2).add_const _
    have hsim : 2 * (⟪w - v, w⟫_ℝ - ⟪w - v, w⟫_ℝ) + ‖w - v‖ ^ 2 = ‖v - w‖ ^ 2 := by
      rw [norm_sub_rev]; ring
    rw [hsim] at hsub
    refine hsub.congr fun j ↦ ?_
    change 2 * (⟪w - v, x (ψ j)⟫_ℝ - ⟪w - v, w⟫_ℝ) + ‖w - v‖ ^ 2 = d (ψ j)
    rw [hd_eq2 (ψ j), ← inner_sub_right, real_inner_comm]
  have heq1 : Lv ^ 2 - Lw ^ 2 = -‖v - w‖ ^ 2 :=
    tendsto_nhds_unique (hd_tend.comp hφ_mono.tendsto_atTop) h1
  have heq2 : Lv ^ 2 - Lw ^ 2 = ‖v - w‖ ^ 2 :=
    tendsto_nhds_unique (hd_tend.comp hψ_mono.tendsto_atTop) h2
  have hnorm0 : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Triangle inequality for consecutive steps along a sequence in a normed group. -/
private lemma norm_sub_le_sum_Ico {x : ℕ → H} {n k : ℕ} (hnk : n ≤ k) :
    ‖x n - x k‖ ≤ ∑ i ∈ Finset.Ico n k, ‖x i - x (i + 1)‖ := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hle ih =>
    rw [Finset.sum_Ico_succ_top hle]
    exact (norm_sub_le_norm_sub_add_norm_sub (x n) (x k) (x (k + 1))).trans (by linarith)

/-- A finite sum of shifted zero-tending real sequences tends to `0`. -/
private lemma tendsto_sum_range_shift_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range M, f (n + j)) atTop (𝓝 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hadd := ih.add (hf.comp (tendsto_add_atTop_nat M))
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ (Finset.sum_range_succ _ M).symm

/-- **Theorem 2 (`\label{theorem2}`, `main.tex:583-604`)**: If `{C_α}` is a family of closed convex
sets in a real Hilbert space `H` with nonempty intersection `C = ⋂_α C_α`, and `t : ℕ → [0, 1]`
satisfies `∃ δ > 0, ∃ K : ℕ, ∀ n, ∃ k ∈ [n, n + K], δ < t k`, then every remote projection sequence
`(x, α)` with parameters `t` converges weakly to some point of `C`. -/
theorem theorem2 {Ω : Type*} {C : Ω → Set H}
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hinter : (⋂ β, C β).Nonempty)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hwin : ∃ δ > 0, ∃ K : ℕ, ∀ n : ℕ, ∃ k ∈ Finset.Icc n (n + K), δ < t k)
    {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α) :
    ∃ w ∈ ⋂ β, C β, TendstoWeakly x w := by
  obtain ⟨hx0, hrem_step⟩ := isRemoteProjectionSeq_iff.mp hrem
  obtain ⟨a, ha⟩ := hinter
  have hne : ∀ β, (C β).Nonempty := fun β ↦ ⟨a, Set.mem_iInter.mp ha β⟩
  obtain ⟨δ, hδ, K, hK⟩ := hwin
  have hsum_sq : Summable (fun n ↦ ‖x n - x (n + 1)‖ ^ 2) :=
    hrem.summable_step_norm_sq hclosed hconv ha
  have hstep_zero : Tendsto (fun n ↦ ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n ↦ ‖x n - x (n + 1)‖ ^ 2) atTop (𝓝 0) := hsum_sq.tendsto_atTop_zero
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖x n - x (n + 1)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hinfDist_zero : ∀ β : Ω, Tendsto (fun n ↦ Metric.infDist (x n) (C β)) atTop (𝓝 0) := by
    intro β
    let bound : ℕ → ℝ := fun n ↦
      (1 + 1 / δ) * ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖
    have hbound_zero : Tendsto bound atTop (𝓝 0) := by
      have hsum := tendsto_sum_range_shift_zero hstep_zero (K + 1)
      simpa [bound] using hsum.const_mul (1 + 1 / δ)
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_) hbound_zero
    obtain ⟨k, hk_mem, hk_gt⟩ := hK n
    have hnk : n ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hknK : k ≤ n + K := (Finset.mem_Icc.mp hk_mem).2
    have htri : Metric.infDist (x n) (C β) ≤ ‖x n - x k‖ + Metric.infDist (x k) (C β) := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := x n) (y := x k) (s := C β)
      rw [dist_eq_norm] at h1; linarith
    have hpart1 : ‖x n - x k‖ ≤ ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖ := by
      calc ‖x n - x k‖ ≤ ∑ i ∈ Finset.Ico n k, ‖x i - x (i + 1)‖ := norm_sub_le_sum_Ico hnk
        _ ≤ ∑ i ∈ Finset.Ico n (n + (K + 1)), ‖x i - x (i + 1)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              (fun _ _ _ ↦ norm_nonneg _)
        _ = ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖ := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hdist_k : Metric.infDist (x k) (C β) ≤ ‖x k - x (k + 1)‖ / δ := by
      have hle_sup : Metric.infDist (x k) (C β) ≤ ⨆ γ : Ω, Metric.infDist (x k) (C γ) :=
        le_ciSup (bddAbove_range_infDist_of_mem_iInter ha (x k)) β
      have hrem_k := (hrem_step k).2
      have hstep_k : ‖x k - x (k + 1)‖ = Metric.infDist (x k) (C (α k)) :=
        hrem.norm_step_eq_infDist hclosed hconv hne k
      have h1 : t k * Metric.infDist (x k) (C β) ≤ ‖x k - x (k + 1)‖ := by
        rw [hstep_k]
        exact (mul_le_mul_of_nonneg_left hle_sup (ht k).1).trans hrem_k
      have h2 : δ * Metric.infDist (x k) (C β) ≤ ‖x k - x (k + 1)‖ :=
        (mul_le_mul_of_nonneg_right hk_gt.le Metric.infDist_nonneg).trans h1
      exact (le_div_iff₀ hδ).mpr (by linarith)
    have hk_le_sum : ‖x k - x (k + 1)‖ ≤
        ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖ := by
      have hmem : k - n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j ↦ ‖x (n + j) - x (n + j + 1)‖)
        (fun _ _ ↦ norm_nonneg _) hmem
      have hkn : n + (k - n) = k := by omega
      simpa [hkn] using hle
    have hpart2 : Metric.infDist (x k) (C β) ≤
        (1 / δ) * ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖ := by
      calc Metric.infDist (x k) (C β) ≤ ‖x k - x (k + 1)‖ / δ := hdist_k
        _ ≤ (∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖) / δ :=
            div_le_div_of_nonneg_right hk_le_sum hδ.le
        _ = (1 / δ) * ∑ j ∈ Finset.range (K + 1), ‖x (n + j) - x (n + j + 1)‖ := by ring
    dsimp only [bound]
    linarith
  have hbdd : ∀ n, ‖x n‖ ≤ ‖x₀ - a‖ + ‖a‖ := fun n ↦ by
    have hle : ‖x n - a‖ ≤ ‖x₀ - a‖ := by
      rw [← hx0]; exact hrem.antitone_norm_sub hclosed hconv ha (Nat.zero_le n)
    have htri : ‖x n‖ ≤ ‖x n - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (x n - a) a
    linarith
  have hmem_of_pwl : ∀ v : H, HasPartialWeakLimit x v → v ∈ ⋂ β, C β := by
    intro v hv_pwl
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hasPartialWeakLimit_iff.mp hv_pwl
    rw [Set.mem_iInter]
    intro β
    exact mem_of_tendstoWeakly_of_tendsto_infDist_zero (hne β) (hclosed β) (hconv β) hφ_lim
      ((hinfDist_zero β).comp hφ_mono.tendsto_atTop)
  obtain ⟨w, hw_pwl⟩ := exists_subseq_tendstoWeakly_of_bdd hbdd
  have hw_mem : w ∈ ⋂ β, C β := hmem_of_pwl w hw_pwl
  refine ⟨w, hw_mem, tendstoWeakly_of_unique_partialWeakLimit hbdd fun v hv_pwl ↦ ?_⟩
  exact theorem3_unique_partialWeakLimit_in_inter hclosed hconv hrem
    (hmem_of_pwl v hv_pwl) hw_mem hv_pwl hw_pwl

/-- **Corollary 2.1 (`\label{walmostperiodic}`, `main.tex:608-621`)**: For finitely many closed
convex sets `C_0, ..., C_{K-1}` with nonempty intersection and a quasi-periodic index sequence `α`,
consecutive nearest-point projections converge weakly to a point in `⋂ j, C j`. -/
theorem corollary_walmostperiodic {K : ℕ} (hK : 0 < K) {C : Fin K → Set H}
    (hclosed : ∀ j, IsClosed (C j)) (hconv : ∀ j, Convex ℝ (C j))
    (hinter : (⋂ j, C j).Nonempty)
    {α : ℕ → Fin K} (hqp : IsQuasiPeriodic α)
    (x₀ : H) (x : ℕ → H) (hx0 : x 0 = x₀)
    (hxrec : ∀ n, x (n + 1) = convexProjection (C (α n)) (x n)) :
    ∃ w ∈ ⋂ j, C j, TendstoWeakly x w := by
  obtain ⟨t, M, hM, ht, hrem, hwin⟩ :=
    exists_remoteProjection_params_of_quasiPeriodic hK hclosed hconv hinter hqp x₀ x hx0 hxrec
  refine theorem2 hclosed hconv hinter ht ⟨1 / (7 * (M : ℝ)), by positivity, M, fun n ↦ ?_⟩ hrem
  obtain ⟨k, hk_mem, hk_ge⟩ := hwin n
  refine ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk_mem).1, (Finset.mem_Ico.mp hk_mem).2.le⟩, ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlt : (1 : ℝ) / (7 * (M : ℝ)) < 1 / (6 * (M : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact lt_of_lt_of_le hlt hk_ge

end Theorem2Section

/-! ### 2. Theorem 3 (`\label{theorem3}`, `main.tex:631-686`) -/

section Theorem3Section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3, `(i) ⇒ (ii)`**: If `∑ t_n^2 = ∞`, then every remote projection sequence onto a
family of closed convex sets with nonempty intersection has a partial weak limit in the
intersection. -/
theorem theorem3_i_to_ii {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun n ↦ t n ^ 2))
    {Ω : Type*} {C : Ω → Set H}
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hinter : (⋂ β, C β).Nonempty)
    {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α) :
    ∃ w ∈ ⋂ β, C β, HasPartialWeakLimit x w := by
  obtain ⟨hx0, hrem_step⟩ := isRemoteProjectionSeq_iff.mp hrem
  obtain ⟨a, ha⟩ := hinter
  have hne : ∀ β, (C β).Nonempty := fun β ↦ ⟨a, Set.mem_iInter.mp ha β⟩
  have hsum_sq : Summable (fun n ↦ ‖x n - x (n + 1)‖ ^ 2) :=
    hrem.summable_step_norm_sq hclosed hconv ha
  have hsmall : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, 0 < t n ∧ ‖x n - x (n + 1)‖ / t n < ε := by
    intro ε hε N
    by_contra hnone
    push Not at hnone
    have hbound : ∀ n ≥ N, ε ^ 2 * t n ^ 2 ≤ ‖x n - x (n + 1)‖ ^ 2 := fun n hn ↦ by
      by_cases htn : 0 < t n
      · have hle := hnone n hn htn
        have hmul : ε * t n ≤ ‖x n - x (n + 1)‖ := (le_div_iff₀ htn).mp hle
        nlinarith [mul_nonneg hε.le htn.le, norm_nonneg (x n - x (n + 1))]
      · have ht0 : t n = 0 := le_antisymm (not_lt.mp htn) (ht n).1
        rw [ht0, zero_pow two_ne_zero, mul_zero]
        exact sq_nonneg _
    have htail : Summable (fun k ↦ t (k + N) ^ 2) := by
      have h1 : Summable (fun k ↦ ε ^ 2 * t (k + N) ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (fun k ↦ hbound (k + N) (Nat.le_add_left N k))
          ((summable_nat_add_iff N).mpr hsum_sq)
      exact (h1.mul_left (ε ^ 2)⁻¹).congr fun k ↦ by field_simp [hε.ne']
    exact hdiv ((summable_nat_add_iff N).mp htail)
  have hstep : ∀ k N : ℕ, ∃ n ≥ N, 0 < t n ∧ ‖x n - x (n + 1)‖ / t n < 1 / (k + 1 : ℝ) :=
    fun k N ↦ hsmall (1 / (k + 1 : ℝ)) (by positivity) N
  choose f hf_ge hf_pos hf_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (f 0 0) (fun k prev ↦ f (k + 1) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hf_ge (k + 1) (φ k + 1))
  have hφ_pos : ∀ k, 0 < t (φ k) := fun k ↦ by
    cases k with
    | zero => exact hf_pos 0 0
    | succ k => exact hf_pos (k + 1) (φ k + 1)
  have hφ_lt : ∀ k, ‖x (φ k) - x (φ k + 1)‖ / t (φ k) < 1 / (k + 1 : ℝ) := fun k ↦ by
    cases k with
    | zero => exact hf_lt 0 0
    | succ k => exact hf_lt (k + 1) (φ k + 1)
  have hratio_zero : Tendsto (fun k ↦ ‖x (φ k) - x (φ k + 1)‖ / t (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ div_nonneg (norm_nonneg _) (hφ_pos k).le)
      (fun k ↦ (hφ_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hbdd_sub : ∀ k, ‖x (φ k)‖ ≤ ‖x₀ - a‖ + ‖a‖ := fun k ↦ by
    have hle : ‖x (φ k) - a‖ ≤ ‖x₀ - a‖ := by
      rw [← hx0]; exact hrem.antitone_norm_sub hclosed hconv ha (Nat.zero_le _)
    have htri : ‖x (φ k)‖ ≤ ‖x (φ k) - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (x (φ k) - a) a
    linarith
  obtain ⟨w, hw_pwl⟩ := exists_subseq_tendstoWeakly_of_bdd hbdd_sub
  obtain ⟨ψ, hψ_strict, hw_lim⟩ := hasPartialWeakLimit_iff.mp hw_pwl
  refine ⟨w, Set.mem_iInter.mpr fun β ↦ ?_,
    hasPartialWeakLimit_iff.mpr ⟨φ ∘ ψ, hφ_strict.comp hψ_strict, hw_lim⟩⟩
  have hdist_sub : Tendsto (fun k ↦ Metric.infDist (x (φ k)) (C β)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hratio_zero
    have hle_sup : Metric.infDist (x (φ k)) (C β) ≤ ⨆ γ : Ω, Metric.infDist (x (φ k)) (C γ) :=
      le_ciSup (bddAbove_range_infDist_of_mem_iInter ha (x (φ k))) β
    have hrem_k := (hrem_step (φ k)).2
    have hstep_k : ‖x (φ k) - x (φ k + 1)‖ = Metric.infDist (x (φ k)) (C (α (φ k))) :=
      hrem.norm_step_eq_infDist hclosed hconv hne (φ k)
    rw [le_div_iff₀ (hφ_pos k), mul_comm, hstep_k]
    exact (mul_le_mul_of_nonneg_left hle_sup (hφ_pos k).le).trans hrem_k
  exact mem_of_tendstoWeakly_of_tendsto_infDist_zero (hne β) (hclosed β) (hconv β) hw_lim
    (hdist_sub.comp hψ_strict.tendsto_atTop)

/-- Projection onto the hyperplane `(ℝ ∙ g)ᗮ` for a unit vector `g` equals the greedy residual. -/
private lemma convexProjection_orth_span_eq_residual {g : H} (hg : ‖g‖ = 1) (z : H) :
    convexProjection (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) z =
      InnerProductSpace.weakGreedyResidual ℝ z g := by
  have hcl : IsClosed (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) := Submodule.isClosed_orthogonal _
  have hne : (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
  rw [convexProjection_eq_iff_inner_le_zero hne hcl (Submodule.convex _)]
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact InnerProductSpace.inner_weakGreedyResidual_eq_zero (𝕜 := ℝ) hg
  · intro w hw
    have hgw : ⟪g, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw
    have hres : z - InnerProductSpace.weakGreedyResidual ℝ z g = ⟪g, z⟫_ℝ • g := by
      rw [InnerProductSpace.weakGreedyResidual_apply]; abel
    have hgres : ⟪g, InnerProductSpace.weakGreedyResidual ℝ z g⟫_ℝ = 0 :=
      InnerProductSpace.inner_weakGreedyResidual_eq_zero (𝕜 := ℝ) hg
    rw [hres, inner_smul_left, inner_sub_right, hgw, hgres, sub_self, mul_zero]

/-- Distance to the hyperplane `(ℝ ∙ g)ᗮ` for a unit vector `g` equals `‖⟪g, z⟫_ℝ‖`. -/
private lemma infDist_orth_span_eq_norm_inner {g : H} (hg : ‖g‖ = 1) (z : H) :
    Metric.infDist z (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) = ‖⟪g, z⟫_ℝ‖ := by
  have hcl : IsClosed (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) := Submodule.isClosed_orthogonal _
  have hne : (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
  rw [infDist_eq_norm_sub_convexProjection hne hcl (Submodule.convex _),
    convexProjection_orth_span_eq_residual hg z, InnerProductSpace.weakGreedyResidual_apply]
  have hsub : z - (z - ⟪g, z⟫_ℝ • g) = ⟪g, z⟫_ℝ • g := by abel
  rw [hsub, norm_smul, hg, mul_one]

/-- **Theorem 3, `(ii) ⇒ (iii)`**: If every remote projection sequence on `H` with parameters `t`
(satisfying max-distance attainment whenever `∃ n, t n = 1`) has a partial weak limit in the
intersection of the sets, then every Weak Greedy Algorithm realization on `H` with parameters `t`
(satisfying max-inner-product attainment whenever `∃ n, t n = 1`) has `0` as a partial weak
limit. -/
theorem theorem3_ii_to_iii {t : ℕ → ℝ}
    (hii : ∀ {Ω : Type u} {C : Ω → Set H},
      (∀ β, IsClosed (C β)) → (∀ β, Convex ℝ (C β)) → (⋂ β, C β).Nonempty →
      ((∃ n, t n = 1) → HasAttainedMaxDist C) →
      ∀ {x₀ : H} {x : ℕ → H} {α : ℕ → Ω},
        IsRemoteProjectionSeq C t x₀ x α → ∃ w ∈ ⋂ β, C β, HasPartialWeakLimit x w)
    {D : Set H} (hD : InnerProductSpace.IsHilbertDictionary ℝ D)
    (hatt : (∃ n, t n = 1) →
      ∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D))
    {x₀ : H} {x g : ℕ → H} (hr : InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g) :
    HasPartialWeakLimit x 0 := by
  obtain ⟨hr0, hr_step⟩ := (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mp hr
  let C : D → Set H := fun d ↦ (((ℝ ∙ (d : H))ᗮ : Submodule ℝ H) : Set H)
  have hclosed : ∀ d : D, IsClosed (C d) := fun d ↦ Submodule.isClosed_orthogonal _
  have hconv : ∀ d : D, Convex ℝ (C d) := fun d ↦ Submodule.convex _
  have hinter_eq : (⋂ d : D, C d) = {0} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_singleton_iff, C, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    constructor
    · intro hz
      exact (InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero.mp hD).2 z fun d hd ↦
        hz ⟨d, hd⟩
    · rintro rfl d; exact inner_zero_right _
  have hinter_ne : (⋂ d : D, C d).Nonempty := by rw [hinter_eq]; exact ⟨0, rfl⟩
  have hgn_mem : ∀ n, g n ∈ D := fun n ↦
    ((InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mp (hr_step n).1).1
  let α : ℕ → D := fun n ↦ ⟨g n, hgn_mem n⟩
  have hsup_eq : ∀ z : H,
      ⨆ d : D, Metric.infDist z (C d) = sSup ((fun d ↦ ‖⟪d, z⟫_ℝ‖) '' D) := fun z ↦ by
    have hrew : (fun d : D ↦ Metric.infDist z (C d)) = fun d : D ↦ ‖⟪(d : H), z⟫_ℝ‖ := by
      ext d; exact infDist_orth_span_eq_norm_inner (hD.norm_eq_one d.2) z
    rw [hrew, iSup]
    congr 1
    ext r
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, exists_prop]
  have hattC : (∃ n, t n = 1) → HasAttainedMaxDist C := fun h1 ↦
    hasAttainedMaxDist_iff.mpr fun y ↦ by
      obtain ⟨d, hd, hmax⟩ := hatt h1 y
      refine ⟨⟨d, hd⟩, ?_⟩
      rw [hsup_eq y, infDist_orth_span_eq_norm_inner (hD.norm_eq_one hd) y, hmax]
  have hrem : IsRemoteProjectionSeq C t x₀ x α := by
    rw [isRemoteProjectionSeq_iff]
    refine ⟨hr0, fun n ↦ ⟨?_, ?_⟩⟩
    · rw [(hr_step n).2]
      exact (convexProjection_orth_span_eq_residual (hD.norm_eq_one (hgn_mem n)) (x n)).symm
    · rw [hsup_eq (x n), infDist_orth_span_eq_norm_inner (hD.norm_eq_one (hgn_mem n)) (x n)]
      exact ((InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mp (hr_step n).1).2
  obtain ⟨w, hw_mem, hw_lim⟩ := hii hclosed hconv hinter_ne hattC hrem
  rw [hinter_eq, Set.mem_singleton_iff] at hw_mem
  rwa [hw_mem] at hw_lim

/-- If a family of closed proper subspaces `L : Ω → Submodule ℝ H` with trivial
intersection satisfies `HasAttainedMaxDist`, then the induced Hilbert dictionary
`D = (⋃ β, (L β)ᗮ) ∩ S(H)` attains `max_{d ∈ D} ‖⟪d, y⟫_ℝ‖` for every `y : H`. -/
private lemma remark_WGA_attainedMax_of_attainedMaxDist {Ω : Type*}
    (L : Ω → Submodule ℝ H) (hclosed : ∀ β, IsClosed (L β : Set H))
    (hproper : ∀ β, L β ≠ ⊤) (hinter : (⋂ β, (L β : Set H)) = {0})
    (hatt : HasAttainedMaxDist (fun β ↦ (L β : Set H))) :
    let D : Set H := (⋃ β, ((L β)ᗮ : Set H)) ∩ {s : H | ‖s‖ = 1}
    ∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D) := by
  intro D y
  have hD : InnerProductSpace.IsHilbertDictionary ℝ D :=
    remark_WGA_isHilbertDictionary L hclosed hinter
  have hproj : ∀ β, (L β).HasOrthogonalProjection := fun β ↦ by
    have : CompleteSpace (L β) := (hclosed β).completeSpace_coe
    infer_instance
  obtain ⟨β₀, hβ₀⟩ := hasAttainedMaxDist_iff.mp hatt y
  have hbddΩ : BddAbove (Set.range fun β : Ω ↦ Metric.infDist y (L β : Set H)) :=
    bddAbove_range_infDist_of_mem_iInter (a := 0)
      (Set.mem_iInter.mpr fun β ↦ (L β).zero_mem) y
  have hle_β₀ : ∀ d ∈ D, ‖⟪d, y⟫_ℝ‖ ≤ Metric.infDist y (L β₀ : Set H) := by
    rintro d ⟨hdU, hdn⟩
    have hdn' : ‖d‖ = 1 := hdn
    obtain ⟨β, hdβ⟩ := Set.mem_iUnion.mp hdU
    have := hproj β
    have hinf_le : ‖⟪d, y⟫_ℝ‖ ≤ Metric.infDist y (L β : Set H) := by
      rw [infDist_eq_norm_sub_convexProjection ⟨0, (L β).zero_mem⟩ (hclosed β) (Submodule.convex _),
        convexProjection_submodule_eq_starProjection]
      have hdecomp : ⟪d, y - (L β).starProjection y⟫_ℝ = ⟪d, y⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm ((L β).starProjection y) d,
          (Submodule.mem_orthogonal (L β) d).mp hdβ _ (Submodule.starProjection_apply_mem (L β) y),
          sub_zero]
      rw [← hdecomp, Real.norm_eq_abs]
      simpa [hdn'] using abs_real_inner_le_norm d (y - (L β).starProjection y)
    exact hinf_le.trans (hβ₀ ▸ le_ciSup hbddΩ β)
  have := hproj β₀
  have hdist_eq : Metric.infDist y (L β₀ : Set H) = ‖(L β₀)ᗮ.starProjection y‖ := by
    rw [infDist_eq_norm_sub_convexProjection ⟨0, (L β₀).zero_mem⟩ (hclosed β₀) (Submodule.convex _),
      convexProjection_submodule_eq_starProjection]
    congr 1
    exact sub_eq_of_eq_add'
      (Submodule.starProjection_add_starProjection_orthogonal (K := L β₀) y).symm
  set w := (L β₀)ᗮ.starProjection y
  have hw_mem : w ∈ (L β₀)ᗮ := Submodule.starProjection_apply_mem (L β₀)ᗮ y
  have hD_att : ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = ‖w‖ := by
    by_cases hw : w = 0
    · have hbot : (L β₀)ᗮ ≠ ⊥ := fun hbot ↦ by
        have htop : L β₀ = ⊤ := by
          have := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := L β₀)
          rwa [hbot, sup_bot_eq] at this
        exact hproper β₀ htop
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hzD : ‖z‖⁻¹ • z ∈ D := ⟨Set.mem_iUnion.mpr ⟨β₀, (L β₀)ᗮ.smul_mem _ hz⟩,
        by simp [norm_smul, norm_ne_zero_iff.mpr hz0]⟩
      refine ⟨‖z‖⁻¹ • z, hzD, ?_⟩
      have h0 : ‖⟪‖z‖⁻¹ • z, y⟫_ℝ‖ ≤ 0 := by
        have h := hle_β₀ (‖z‖⁻¹ • z) hzD
        rwa [hdist_eq, hw, norm_zero] at h
      rw [hw, norm_zero]
      exact le_antisymm h0 (norm_nonneg _)
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hwn)
      refine ⟨‖w‖⁻¹ • w, ⟨Set.mem_iUnion.mpr ⟨β₀, (L β₀)ᗮ.smul_mem _ hw_mem⟩,
        by simp [norm_smul, hwn]⟩, ?_⟩
      have hdecomp : y = (L β₀).starProjection y + w :=
        (Submodule.starProjection_add_starProjection_orthogonal y).symm
      have ho : ⟪w, (L β₀).starProjection y⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (L β₀) w).mp hw_mem _
          (Submodule.starProjection_apply_mem (L β₀) y)
      have hwy : ⟪w, y⟫_ℝ = ‖w‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, ho, zero_add, real_inner_self_eq_norm_sq]
      rw [inner_smul_left, conj_trivial, hwy,
        show ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ by field_simp [hwpos.ne'], Real.norm_of_nonneg hwpos.le]
  obtain ⟨d, hdD, hdy⟩ := hD_att
  refine ⟨d, hdD, le_antisymm (le_csSup (hD.bddAbove_norm_inner y) ⟨d, hdD, rfl⟩) ?_⟩
  refine csSup_le ⟨‖⟪d, y⟫_ℝ‖, d, hdD, rfl⟩ ?_
  rintro _ ⟨u, huD, rfl⟩
  rw [hdy, ← hdist_eq]
  exact hle_β₀ u huD

/-- Orthogonal projection onto the line `ℝ ∙ v` for a unit vector `v`. -/
private lemma convexProjection_line_unit {v : H} (hv : ‖v‖ = 1) (z : H) :
    convexProjection ((ℝ ∙ v : Submodule ℝ H) : Set H) z = ⟪v, z⟫_ℝ • v := by
  have hcl : IsClosed ((ℝ ∙ v : Submodule ℝ H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  have hne : ((ℝ ∙ v : Submodule ℝ H) : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
  rw [convexProjection_eq_iff_inner_le_zero hne hcl (Submodule.convex _)]
  refine ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), fun w hw ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  have hv2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hcalc : ⟪z - ⟪v, z⟫_ℝ • v, c • v - ⟪v, z⟫_ℝ • v⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hv2,
      real_inner_comm z v]
    simp; ring
  linarith

/-- Squared distance to the line `ℝ ∙ v` for a unit vector `v`. -/
private lemma infDist_line_unit_sq {v : H} (hv : ‖v‖ = 1) (z : H) :
    Metric.infDist z ((ℝ ∙ v : Submodule ℝ H) : Set H) ^ 2 = ‖z‖ ^ 2 - ⟪v, z⟫_ℝ ^ 2 := by
  have hcl : IsClosed ((ℝ ∙ v : Submodule ℝ H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  have hne : ((ℝ ∙ v : Submodule ℝ H) : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
  rw [infDist_eq_norm_sub_convexProjection hne hcl (Submodule.convex _),
    convexProjection_line_unit hv z, norm_sub_sq_real, norm_smul, hv, mul_one,
    Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm z v]
  ring

/-- Distance comparison for two unit-vector lines. -/
private lemma infDist_line_le_of_abs_inner_le {v₁ v₂ : H} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    {z : H} (h : |⟪v₂, z⟫_ℝ| ≤ |⟪v₁, z⟫_ℝ|) :
    Metric.infDist z ((ℝ ∙ v₁ : Submodule ℝ H) : Set H) ≤
      Metric.infDist z ((ℝ ∙ v₂ : Submodule ℝ H) : Set H) := by
  have hsq1 := infDist_line_unit_sq hv₁ z
  have hsq2 := infDist_line_unit_sq hv₂ z
  have habs_sq : ⟪v₂, z⟫_ℝ ^ 2 ≤ ⟪v₁, z⟫_ℝ ^ 2 := by
    rw [← sq_abs ⟪v₂, z⟫_ℝ, ← sq_abs ⟪v₁, z⟫_ℝ]
    exact sq_le_sq' (by linarith [abs_nonneg ⟪v₂, z⟫_ℝ, abs_nonneg ⟪v₁, z⟫_ℝ]) h
  nlinarith [Metric.infDist_nonneg (x := z) (s := ((ℝ ∙ v₁ : Submodule ℝ H) : Set H)),
    Metric.infDist_nonneg (x := z) (s := ((ℝ ∙ v₂ : Submodule ℝ H) : Set H))]

/-- **Theorem 3, `(iii) ⇒ (i)` (`main.tex:648-686`)**: On any real Hilbert space `H` containing two
orthonormal vectors (i.e., `dim H ≥ 2`), if every Weak Greedy Algorithm realization with parameters
`t` (satisfying max-inner-product attainment whenever `∃ n, t n = 1`) has `0` as a partial weak
limit, then `∑ t_n^2 = ∞`. -/
theorem theorem3_iii_to_i {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hdim2 : ∃ s u : H, ‖s‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪s, u⟫_ℝ = 0)
    (hiii : ∀ {D : Set H}, InnerProductSpace.IsHilbertDictionary ℝ D →
      ((∃ n, t n = 1) → ∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) →
      ∀ {x₀ : H} {x g : ℕ → H},
        InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g → HasPartialWeakLimit x 0) :
    ¬ Summable (fun n ↦ t n ^ 2) := by
  intro hsum_t
  obtain ⟨s, u, hs, hu, hsu⟩ := hdim2
  let τ : ℕ → ℝ := fun n ↦ max (t n) (1 / (n + 1 : ℝ))
  have ht_le_τ : ∀ n, t n ≤ τ n := fun n ↦ le_max_left _ _
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsum_inv_sq : Summable (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ 2) := by
    have h := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by omega))
    have hshift := (summable_nat_add_iff 1).mpr h
    exact hshift.congr fun n ↦ by push_cast; rw [one_div, inv_pow]
  have hsum_τ : Summable (fun n ↦ τ n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (hsum_t.add hsum_inv_sq)
    dsimp only [τ]
    rcases le_total (t n) (1 / (n + 1 : ℝ)) with hle | hle
    · rw [max_eq_right hle]; linarith [sq_nonneg (t n)]
    · rw [max_eq_left hle]; linarith [sq_nonneg (1 / (n + 1 : ℝ))]
  have htail_zero : Tendsto (fun m ↦ ∑' k, τ (m + k) ^ 2) atTop (𝓝 0) := by
    have hsum_tend := hsum_τ.hasSum.tendsto_sum_nat
    have hdiff : Tendsto (fun m ↦ (∑' k, τ k ^ 2) - ∑ k ∈ Finset.range m, τ k ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' k, τ k ^ 2)).sub hsum_tend
      rwa [sub_self] at h1
    refine hdiff.congr fun m ↦ ?_
    have hsplit := hsum_τ.sum_add_tsum_nat_add m
    have hcomm : (∑' k, τ (k + m) ^ 2) = ∑' k, τ (m + k) ^ 2 := by
      congr 1; ext k; rw [Nat.add_comm]
    linarith
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp htail_zero) (1 / 4) (by norm_num)
  let m : ℕ := max m₀ 1
  have hm_pos : 1 ≤ m := le_max_right _ _
  have hm_tail : ∑' k, τ (m + k) ^ 2 < 1 / 4 := by
    have hlt := hm₀ m (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hlt
    exact hlt
  have hτ_lt_half : ∀ k, τ (m + k) < 1 / 2 := fun k ↦ by
    have hle : τ (m + k) ^ 2 ≤ ∑' j, τ (m + j) ^ 2 := by
      have hsum_m : Summable (fun j ↦ τ (m + j) ^ 2) :=
        ((summable_nat_add_iff m).mpr hsum_τ).congr fun j ↦ by rw [Nat.add_comm]
      exact hsum_m.le_tsum k fun _ _ ↦ sq_nonneg _
    nlinarith [hτ_pos (m + k)]
  -- Planar unit circle `v θ = cos θ • s + sin θ • u`
  let v : ℝ → H := fun θ ↦ Real.cos θ • s + Real.sin θ • u
  have hv_inner : ∀ θ₁ θ₂, ⟪v θ₁, v θ₂⟫_ℝ = Real.cos (θ₁ - θ₂) := fun θ₁ θ₂ ↦ by
    have hs2 : ⟪s, s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs, one_pow]
    have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hus : ⟪u, s⟫_ℝ = 0 := by rw [real_inner_comm, hsu]
    dsimp only [v]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hs2, hu2, hsu, hus, Real.cos_sub]
    simp
  have hv_norm : ∀ θ, ‖v θ‖ = 1 := fun θ ↦ by
    have hsq : ‖v θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hv_inner, sub_self, Real.cos_zero]
    nlinarith [norm_nonneg (v θ)]
  have hv_inner_s : ∀ θ, ⟪v θ, s⟫_ℝ = Real.cos θ := fun θ ↦ by
    have hs2 : ⟪s, s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs, one_pow]
    have hus : ⟪u, s⟫_ℝ = 0 := by rw [real_inner_comm, hsu]
    dsimp only [v]
    rw [inner_add_left, inner_smul_left, inner_smul_left, hs2, hus]
    simp
  have hcos_arc : ∀ θ ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6), Real.sqrt 3 / 2 ≤ Real.cos θ := by
    intro θ hθ
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩).trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
  -- Sequence of angles `φ k ∈ [-π/6, π/6]` for `k ≥ 0` (representing index `m + k`)
  let φ : ℕ → ℝ := Nat.rec (Real.pi / 6) fun k prev ↦
    if 0 ≤ prev then prev - Real.arcsin (τ (m + k)) else prev + Real.arcsin (τ (m + k))
  have harcsin_pos : ∀ k, 0 < Real.arcsin (τ (m + k)) := fun k ↦
    Real.arcsin_pos.mpr (hτ_pos (m + k))
  have harcsin_lt : ∀ k, Real.arcsin (τ (m + k)) < Real.pi / 6 := fun k ↦ by
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [← hhalf]
    exact Real.strictMonoOn_arcsin ⟨by linarith [hτ_pos (m + k)], by linarith [hτ_lt_half k]⟩
      ⟨by norm_num, by norm_num⟩ (hτ_lt_half k)
  have hφ_mem : ∀ k, φ k ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6) := fun k ↦ by
    induction k with
    | zero =>
      change Real.pi / 6 ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6)
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    | succ k ih =>
      change (if 0 ≤ φ k then φ k - Real.arcsin (τ (m + k))
        else φ k + Real.arcsin (τ (m + k))) ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6)
      split_ifs with h0
      · exact ⟨by linarith [harcsin_lt k], by linarith [ih.2, harcsin_pos k]⟩
      · exact ⟨by linarith [ih.1, harcsin_pos k], by linarith [harcsin_lt k]⟩
  have hv_step_inner : ∀ k, ⟪v (φ (k + 1)), v (φ k)⟫_ℝ = Real.sqrt (1 - τ (m + k) ^ 2) := fun k ↦ by
    rw [hv_inner]
    have hdiff : φ (k + 1) - φ k =
        if 0 ≤ φ k then -Real.arcsin (τ (m + k)) else Real.arcsin (τ (m + k)) := by
      change (if 0 ≤ φ k then φ k - Real.arcsin (τ (m + k))
        else φ k + Real.arcsin (τ (m + k))) - φ k = _
      split_ifs <;> ring
    rw [hdiff]
    split_ifs
    · rw [Real.cos_neg, Real.cos_arcsin]
    · rw [Real.cos_arcsin]
  -- Compact arc family of 1D subspaces `L : [-π/6, π/6] → Submodule ℝ H`
  let θ_seq : ℕ → ℝ := fun i ↦ match i with
    | 0 => Real.pi / 6
    | 1 => -Real.pi / 6
    | k + 2 => φ k
  have hθ_mem : ∀ i, θ_seq i ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6) := fun i ↦ by
    match i with
    | 0 =>
      change Real.pi / 6 ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6)
      exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    | 1 =>
      change -Real.pi / 6 ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6)
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    | k + 2 => exact hφ_mem k
  let Arc := Set.Icc (-Real.pi / 6) (Real.pi / 6)
  have : Nonempty Arc := ⟨⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  let L : Arc → Submodule ℝ H := fun θ ↦ ℝ ∙ v (θ : ℝ)
  have hL_closed : ∀ θ : Arc, IsClosed (L θ : Set H) := fun _ ↦
    Submodule.isClosed_of_finiteDimensional _
  have hL_proper : ∀ θ : Arc, L θ ≠ ⊤ := fun θ htop ↦ by
    let w := v ((θ : ℝ) + Real.pi / 2)
    have hw_mem : w ∈ L θ := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hw_mem with ⟨c, hc⟩
    have h0 : ⟪v (θ : ℝ), w⟫_ℝ = 0 := by
      rw [hv_inner, show (θ : ℝ) - ((θ : ℝ) + Real.pi / 2) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
    have h1 : ⟪v (θ : ℝ), w⟫_ℝ = c := by
      rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hc0 : c = 0 := by linarith
    have hw0 : w = 0 := by rw [← hc, hc0, zero_smul]
    have hn : ‖w‖ = 1 := hv_norm _
    rw [hw0, norm_zero] at hn
    norm_num at hn
  have hcos_neg_pi6 : Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_six]
  have hsin_neg_pi6 : Real.sin (-Real.pi / 6) = -(1 / 2) := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_six]
  have hL_inter : (⋂ θ : Arc, (L θ : Set H)) = {0} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hz
      rcases Submodule.mem_span_singleton.mp (hz ⟨θ_seq 0, hθ_mem 0⟩) with ⟨c₁, hc₁⟩
      rcases Submodule.mem_span_singleton.mp (hz ⟨θ_seq 1, hθ_mem 1⟩) with ⟨c₂, hc₂⟩
      have hv0u : ⟪v (Real.pi / 6), u⟫_ℝ = 1 / 2 := by
        have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        dsimp only [v]; rw [inner_add_left, inner_smul_left, inner_smul_left, hsu, hu2]
        simp [Real.sin_pi_div_six]
      have hv1u : ⟪v (-Real.pi / 6), u⟫_ℝ = -1 / 2 := by
        have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        dsimp only [v]; rw [inner_add_left, inner_smul_left, inner_smul_left, hsu, hu2,
          hsin_neg_pi6]
        simp; ring
      have heq_s : c₁ * (Real.sqrt 3 / 2) = c₂ * (Real.sqrt 3 / 2) := by
        have h1 : ⟪z, s⟫_ℝ = c₁ * (Real.sqrt 3 / 2) := by
          rw [← hc₁, inner_smul_left, hv_inner_s]; simp [θ_seq, Real.cos_pi_div_six]
        have h2 : ⟪z, s⟫_ℝ = c₂ * (Real.sqrt 3 / 2) := by
          rw [← hc₂, inner_smul_left, hv_inner_s]; simp [θ_seq, hcos_neg_pi6]
        linarith
      have heq_u : c₁ * (1 / 2) = c₂ * (-1 / 2) := by
        have h1 : ⟪z, u⟫_ℝ = c₁ * (1 / 2) := by
          rw [← hc₁, inner_smul_left]; simpa [θ_seq] using congrArg (c₁ * ·) hv0u
        have h2 : ⟪z, u⟫_ℝ = c₂ * (-1 / 2) := by
          rw [← hc₂, inner_smul_left]; simpa [θ_seq] using congrArg (c₂ * ·) hv1u
        linarith
      have hsq3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      have hc12 : c₁ = c₂ := mul_right_cancel₀ hsq3.ne' heq_s
      have hc10 : c₁ = 0 := by linarith
      rw [← hc₁, hc10, zero_smul]
    · rintro rfl θ; exact Submodule.zero_mem _
  have hL_att : HasAttainedMaxDist (fun θ : Arc ↦ (L θ : Set H)) :=
    hasAttainedMaxDist_iff.mpr fun y ↦ by
      let f : ℝ → ℝ := fun θ ↦ Real.sqrt (‖y‖ ^ 2 - ⟪v θ, y⟫_ℝ ^ 2)
      have hf_eq : ∀ θ : ℝ, Metric.infDist y ((ℝ ∙ v θ : Submodule ℝ H) : Set H) = f θ := fun θ ↦ by
        rw [← Real.sqrt_sq Metric.infDist_nonneg, infDist_line_unit_sq (hv_norm θ) y]
      have hv_cont : Continuous v :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      have hf_cont : Continuous f :=
        Real.continuous_sqrt.comp
          (continuous_const.sub ((hv_cont.inner continuous_const).pow 2))
      obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ :=
        (isCompact_Icc (a := -Real.pi / 6) (b := Real.pi / 6)).exists_isMaxOn
          ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hf_cont.continuousOn
      have hbdd_y : BddAbove (Set.range fun θ : Arc ↦ Metric.infDist y (L θ : Set H)) :=
        bddAbove_range_infDist_of_mem_iInter (a := 0)
          (Set.mem_iInter.mpr fun θ ↦ (L θ).zero_mem) y
      refine ⟨⟨θ_max, hθ_max_mem⟩, le_antisymm (le_ciSup hbdd_y ⟨θ_max, hθ_max_mem⟩) ?_⟩
      refine ciSup_le fun θ ↦ ?_
      change Metric.infDist y ((ℝ ∙ v (θ : ℝ) : Submodule ℝ H) : Set H) ≤
        Metric.infDist y ((ℝ ∙ v θ_max : Submodule ℝ H) : Set H)
      rw [hf_eq (θ : ℝ), hf_eq θ_max]
      exact hθ_max θ.2
  -- Index sequence `α` (and arc-valued `αArc`) and explicit radius sequence `r`
  let α : ℕ → ℕ := fun n ↦ if n < m then (m - 1 - n) % 2 else n - m + 3
  let αArc : ℕ → Arc := fun n ↦ ⟨θ_seq (α n), hθ_mem (α n)⟩
  let x : ℕ → H := Nat.rec s fun n prev ↦ convexProjection (L (αArc n) : Set H) prev
  have hx_rec : ∀ n, x (n + 1) = convexProjection (L (αArc n) : Set H) (x n) := fun _ ↦ rfl
  let r₀ : ℝ := (Real.sqrt 3 / 2) * (1 / 2 : ℝ) ^ (m - 1)
  have hr₀_pos : 0 < r₀ := by positivity
  -- Explicit formula for `x n` on `1 ≤ n ≤ m`
  have hx_pre : ∀ n, 1 ≤ n → n ≤ m →
      x n = ((Real.sqrt 3 / 2) * (1 / 2 : ℝ) ^ (n - 1)) • v (θ_seq (α (n - 1))) := by
    intro n hn1 hnm
    induction n with
    | zero => omega
    | succ k ih =>
      rw [hx_rec k, convexProjection_line_unit (hv_norm _)]
      cases k with
      | zero =>
        have hα0_lt : α 0 < 2 := by
          have hlt : 0 < m := by omega
          simp only [α, hlt, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
        have hcos0 : ⟪v (θ_seq (α 0)), s⟫_ℝ = Real.sqrt 3 / 2 := by
          rw [hv_inner_s]
          interval_cases (α 0)
          · exact Real.cos_pi_div_six
          · exact hcos_neg_pi6
        change ⟪v (θ_seq (α 0)), s⟫_ℝ • v (θ_seq (α 0)) = _
        rw [hcos0]; simp
      | succ j =>
        have hj1 : 1 ≤ j + 1 := by omega
        have hjm : j + 1 ≤ m := by omega
        rw [ih hj1 hjm, inner_smul_right, hv_inner]
        have hlt1 : j < m := by omega
        have hlt2 : j + 1 < m := by omega
        have hαj : α j = (m - 1 - j) % 2 := by simp [α, hlt1]
        have hαj1 : α (j + 1) = (m - 1 - (j + 1)) % 2 := by simp [α, hlt2]
        have hdiff_mod : (α j = 0 ∧ α (j + 1) = 1) ∨ (α j = 1 ∧ α (j + 1) = 0) := by omega
        have hcos_half : Real.cos (θ_seq (α (j + 1)) - θ_seq (α j)) = 1 / 2 := by
          rcases hdiff_mod with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            have : θ_seq 1 - θ_seq 0 = -(Real.pi / 3) := by dsimp only [θ_seq]; ring
            rw [this, Real.cos_neg, Real.cos_pi_div_three]
          · rw [h1, h2]
            have : θ_seq 0 - θ_seq 1 = Real.pi / 3 := by dsimp only [θ_seq]; ring
            rw [this, Real.cos_pi_div_three]
        simp only [Nat.add_sub_cancel]
        rw [hcos_half]
        congr 1; rw [pow_succ]; ring
  have hxm : x m = r₀ • v (φ 0) := by
    have h := hx_pre m hm_pos le_rfl
    have hlt : m - 1 < m := by omega
    have hαm : α (m - 1) = 0 := by simp [α, hlt]
    rw [hαm] at h
    exact h
  -- Explicit radius sequence `r k` for `x (m + k)`
  let r : ℕ → ℝ := Nat.rec r₀ fun k prev ↦ prev * Real.sqrt (1 - τ (m + k) ^ 2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    induction k with
    | zero => exact hr₀_pos
    | succ k ih =>
      exact mul_pos ih (Real.sqrt_pos.mpr (by nlinarith [hτ_lt_half k, hτ_pos (m + k)]))
  have hr_le : ∀ k, r k ≤ r₀ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hsq : Real.sqrt (1 - τ (m + k) ^ 2) ≤ 1 := calc
        Real.sqrt (1 - τ (m + k) ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (τ (m + k))])
        _ = 1 := Real.sqrt_one
      exact (mul_le_of_le_one_right (hr_pos k).le hsq).trans ih
  have hx_post : ∀ k, x (m + k) = r k • v (φ k) := fun k ↦ by
    induction k with
    | zero => exact hxm
    | succ k ih =>
      rw [← Nat.add_assoc, hx_rec (m + k), ih, convexProjection_line_unit (hv_norm _)]
      have hnotlt : ¬ (m + k < m) := by omega
      have hαk : α (m + k) = k + 3 := by simp only [α, hnotlt, ↓reduceIte]; omega
      change ⟪v (θ_seq (α (m + k))), r k • v (φ k)⟫_ℝ • v (θ_seq (α (m + k))) = _
      rw [hαk]
      change ⟪v (φ (k + 1)), r k • v (φ k)⟫_ℝ • v (φ (k + 1)) = _
      rw [inner_smul_right, hv_step_inner k]
  -- Verify `IsRemoteProjectionSeq` for all `n`
  have hrem : IsRemoteProjectionSeq (fun θ : Arc ↦ (L θ : Set H)) t s x αArc := by
    rw [isRemoteProjectionSeq_iff]
    refine ⟨rfl, fun n ↦ ⟨rfl, ?_⟩⟩
    have hbdd_n : BddAbove (Set.range fun θ : Arc ↦ Metric.infDist (x n) (L θ : Set H)) :=
      bddAbove_range_infDist_of_mem_iInter (a := 0)
        (Set.mem_iInter.mpr fun θ ↦ (L θ).zero_mem) (x n)
    by_cases hnm : n < m
    · -- For `n < m`, `L (αArc n)` is actually remotest among all `L θ`
      have hremotest : ∀ θ : Arc, Metric.infDist (x n) (L θ : Set H) ≤
          Metric.infDist (x n) (L (αArc n) : Set H) := fun θ ↦ by
        refine infDist_line_le_of_abs_inner_le (hv_norm _) (hv_norm _) ?_
        cases n with
        | zero =>
          change |⟪v (θ_seq (α 0)), s⟫_ℝ| ≤ |⟪v (θ : ℝ), s⟫_ℝ|
          rw [hv_inner_s, hv_inner_s]
          have hα0_lt : α 0 < 2 := by
            simp only [α, hnm, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
          have hcos0 : Real.cos (θ_seq (α 0)) = Real.sqrt 3 / 2 := by
            interval_cases (α 0)
            · exact Real.cos_pi_div_six
            · exact hcos_neg_pi6
          have hci := hcos_arc (θ : ℝ) θ.2
          rw [hcos0, abs_of_nonneg (by positivity),
            abs_of_nonneg (by linarith [Real.sqrt_nonneg 3])]
          exact hci
        | succ j =>
          have hxn := hx_pre (j + 1) (by omega) hnm.le
          rw [hxn, inner_smul_right, inner_smul_right,
            abs_mul (Real.sqrt 3 / 2 * (1 / 2 : ℝ) ^ (j + 1 - 1)),
            abs_mul (Real.sqrt 3 / 2 * (1 / 2 : ℝ) ^ (j + 1 - 1))]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [hv_inner, hv_inner]
          have hlt1 : j < m := by omega
          have hαj : α j = (m - 1 - j) % 2 := by simp [α, hlt1]
          have hαj1 : α (j + 1) = (m - 1 - (j + 1)) % 2 := by simp [α, hnm]
          have hdiff_mod : (α j = 0 ∧ α (j + 1) = 1) ∨ (α j = 1 ∧ α (j + 1) = 0) := by omega
          have hcos_half : Real.cos (θ_seq (α (j + 1)) - θ_seq (α j)) = 1 / 2 := by
            rcases hdiff_mod with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              have : θ_seq 1 - θ_seq 0 = -(Real.pi / 3) := by dsimp only [θ_seq]; ring
              rw [this, Real.cos_neg, Real.cos_pi_div_three]
            · rw [h1, h2]
              have : θ_seq 0 - θ_seq 1 = Real.pi / 3 := by dsimp only [θ_seq]; ring
              rw [this, Real.cos_pi_div_three]
          have hθ1 := θ.2
          have hθ2 := hθ_mem (α j)
          have habs_diff : |(θ : ℝ) - θ_seq (α j)| ≤ Real.pi / 3 :=
            abs_le.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩
          have hcos_ge : 1 / 2 ≤ Real.cos ((θ : ℝ) - θ_seq (α j)) := by
            rw [← Real.cos_abs, ← Real.cos_pi_div_three]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, habs_diff.trans (by linarith [Real.pi_pos])⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_diff
          simp only [Nat.add_sub_cancel]
          change |Real.cos (θ_seq (α (j + 1)) - θ_seq (α j))| ≤
            |Real.cos ((θ : ℝ) - θ_seq (α j))|
          rw [hcos_half, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
          exact hcos_ge
      have hsup_le : (⨆ θ : Arc, Metric.infDist (x n) (L θ : Set H)) ≤
          Metric.infDist (x n) (L (αArc n) : Set H) := ciSup_le hremotest
      calc t n * (⨆ θ : Arc, Metric.infDist (x n) (L θ : Set H))
          ≤ 1 * Metric.infDist (x n) (L (αArc n) : Set H) :=
            mul_le_mul (ht n).2 hsup_le
              (Metric.infDist_nonneg.trans (le_ciSup hbdd_n (αArc n))) zero_le_one
        _ = Metric.infDist (x n) (L (αArc n) : Set H) := one_mul _
    · -- For `n = m + k`, `dist(x n, L (αArc n)) = r k * τ n ≥ t n * ‖x n‖`
      set k := n - m with hk_def
      have hnk : n = m + k := by omega
      rw [hnk]
      have hnotlt : ¬ (m + k < m) := by omega
      have hαk : α (m + k) = k + 3 := by simp only [α, hnotlt, ↓reduceIte]; omega
      have hnorm_xk : ‖x (m + k)‖ = r k := by
        rw [hx_post k, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (hr_pos k).le]
      have hdist_eq :
          Metric.infDist (x (m + k)) (L (αArc (m + k)) : Set H) = r k * τ (m + k) := by
        have hsq : Metric.infDist (x (m + k)) (L (αArc (m + k)) : Set H) ^ 2 =
            (r k * τ (m + k)) ^ 2 := by
          rw [infDist_line_unit_sq (hv_norm _), hnorm_xk, hx_post k]
          change r k ^ 2 - ⟪v (θ_seq (α (m + k))), r k • v (φ k)⟫_ℝ ^ 2 = _
          rw [hαk]
          change r k ^ 2 - ⟪v (φ (k + 1)), r k • v (φ k)⟫_ℝ ^ 2 = _
          rw [inner_smul_right, hv_step_inner k, mul_pow,
            Real.sq_sqrt (by nlinarith [hτ_lt_half k, hτ_pos (m + k)])]
          ring
        nlinarith [Metric.infDist_nonneg (x := x (m + k)) (s := (L (αArc (m + k)) : Set H)),
          mul_pos (hr_pos k) (hτ_pos (m + k))]
      have hsup_le : (⨆ θ : Arc, Metric.infDist (x (m + k)) (L θ : Set H)) ≤ r k := by
        refine ciSup_le fun θ ↦ ?_
        have h0 : Metric.infDist (x (m + k)) (L θ : Set H) ≤ ‖x (m + k) - 0‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (L θ).zero_mem
        simpa [hnorm_xk] using h0
      rw [hdist_eq]
      calc t (m + k) * (⨆ θ : Arc, Metric.infDist (x (m + k)) (L θ : Set H))
          ≤ t (m + k) * r k := mul_le_mul_of_nonneg_left hsup_le (ht (m + k)).1
        _ ≤ τ (m + k) * r k := mul_le_mul_of_nonneg_right (ht_le_τ (m + k)) (hr_pos k).le
        _ = r k * τ (m + k) := mul_comm _ _
  -- Lower bound `r k^2 ≥ (3/4) r₀^2` and `⟪s, x (m + k)⟫ ≥ (3/4) r₀`
  have hr_sq_lower : ∀ k, (3 / 4 : ℝ) * r₀ ^ 2 ≤ r k ^ 2 := fun k ↦ by
    have htel : ∀ j, r j ^ 2 = r₀ ^ 2 - ∑ i ∈ Finset.range j, r i ^ 2 * τ (m + i) ^ 2 := fun j ↦ by
      induction j with
      | zero => simp [r]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hstep : r (j + 1) ^ 2 = r j ^ 2 * (1 - τ (m + j) ^ 2) := by
          change (r j * Real.sqrt (1 - τ (m + j) ^ 2)) ^ 2 = _
          rw [mul_pow, Real.sq_sqrt (by nlinarith [hτ_lt_half j, hτ_pos (m + j)])]
        linarith
    have hsum_m : Summable (fun i ↦ τ (m + i) ^ 2) :=
      ((summable_nat_add_iff m).mpr hsum_τ).congr fun i ↦ by rw [Nat.add_comm]
    have hsum_le : ∑ i ∈ Finset.range k, r i ^ 2 * τ (m + i) ^ 2 ≤
        r₀ ^ 2 * ∑' i, τ (m + i) ^ 2 := by
      calc ∑ i ∈ Finset.range k, r i ^ 2 * τ (m + i) ^ 2
          ≤ ∑ i ∈ Finset.range k, r₀ ^ 2 * τ (m + i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            nlinarith [hr_pos i, hr_le i]
        _ = r₀ ^ 2 * ∑ i ∈ Finset.range k, τ (m + i) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ r₀ ^ 2 * ∑' i, τ (m + i) ^ 2 :=
            mul_le_mul_of_nonneg_left (hsum_m.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    nlinarith [htel k, hm_tail, sq_nonneg r₀]
  have hinner_lower : ∀ n ≥ m, (3 / 4 : ℝ) * r₀ ≤ ⟪s, x n⟫_ℝ := fun n hn ↦ by
    set k := n - m
    have hnk : n = m + k := by omega
    rw [hnk, hx_post k, inner_smul_right, real_inner_comm, hv_inner_s]
    have hrk : (Real.sqrt 3 / 2) * r₀ ≤ r k := by
      have h1 := hr_sq_lower k
      have hsq : ((Real.sqrt 3 / 2) * r₀) ^ 2 = (3 / 4 : ℝ) * r₀ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [hr_pos k, hr₀_pos, Real.sqrt_nonneg 3]
    have hcos : Real.sqrt 3 / 2 ≤ Real.cos (φ k) := hcos_arc (φ k) (hφ_mem k)
    have hmul : (Real.sqrt 3 / 2) * r₀ * (Real.sqrt 3 / 2) ≤ r k * Real.cos (φ k) :=
      mul_le_mul hrk hcos (by positivity) (hr_pos k).le
    have hsimp : (Real.sqrt 3 / 2) * r₀ * (Real.sqrt 3 / 2) = (3 / 4 : ℝ) * r₀ := calc
      (Real.sqrt 3 / 2) * r₀ * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 * r₀ := by ring
      _ = 3 / 4 * r₀ := by rw [Real.mul_self_sqrt (by norm_num)]
    linarith
  have hD := remark_WGA_isHilbertDictionary L hL_closed hL_inter
  have hD_att := remark_WGA_attainedMax_of_attainedMaxDist L hL_closed hL_proper hL_inter hL_att
  obtain ⟨g, hg⟩ := remark_WGA_remoteProjection_to_weakGreedy L hL_closed hL_proper hL_inter hrem
  obtain ⟨ψ, hψ_strict, hψ_lim⟩ := hasPartialWeakLimit_iff.mp (hiii hD (fun _ ↦ hD_att) hg)
  have hs_zero : Tendsto (fun j ↦ ⟪s, x (ψ j)⟫_ℝ) atTop (𝓝 0) := by
    simpa using tendstoWeakly_iff_forall_inner.mp hψ_lim s
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hs_zero) ((3 / 4 : ℝ) * r₀) (by positivity)
  have hge : m ≤ ψ (max J m) := (le_max_right J m).trans (hψ_strict.id_le _)
  have hlt := hJ (max J m) (le_max_left J m)
  rw [Real.dist_eq, sub_zero] at hlt
  have hlow := hinner_lower (ψ (max J m)) hge
  linarith [(abs_lt.mp hlt).2]

/-- **Theorem 3 (`\label{theorem3}`, `main.tex:631-686`)** on a fixed real Hilbert space `H` of
dimension at least `2`: equivalence of `(i)`, `(ii)`, and `(iii)`, including the standing
max-attainment requirement (`main.tex:120, 138`) whenever `∃ n, t n = 1`. -/
theorem theorem3 {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hdim2 : ∃ s u : H, ‖s‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪s, u⟫_ℝ = 0) :
    List.TFAE
      [ ¬ Summable (fun n ↦ t n ^ 2),
        ∀ {Ω : Type u} {C : Ω → Set H},
          (∀ β, IsClosed (C β)) → (∀ β, Convex ℝ (C β)) → (⋂ β, C β).Nonempty →
          ((∃ n, t n = 1) → HasAttainedMaxDist C) →
          ∀ {x₀ : H} {x : ℕ → H} {α : ℕ → Ω},
            IsRemoteProjectionSeq C t x₀ x α → ∃ w ∈ ⋂ β, C β, HasPartialWeakLimit x w,
        ∀ {D : Set H}, InnerProductSpace.IsHilbertDictionary ℝ D →
          ((∃ n, t n = 1) → ∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) →
          ∀ {x₀ : H} {x g : ℕ → H},
            InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g →
              HasPartialWeakLimit x 0 ] := by
  tfae_have 1 → 2 := fun hdiv _ _ hcl hcv hi _ _ _ _ hr ↦
    theorem3_i_to_ii ht hdiv hcl hcv hi hr
  tfae_have 2 → 3 := fun hii _ hD hatt _ _ _ hr ↦
    theorem3_ii_to_iii hii hD hatt hr
  tfae_have 3 → 1 := fun hiii ↦
    theorem3_iii_to_i ht hdim2 hiii
  tfae_finish

/-- **Theorem 3 (universal form, `\label{theorem3}`, `main.tex:631-686`)**: Equivalence of
`(i)`, `(ii)`, and `(iii)` quantified over all real Hilbert spaces `H : Type u`, including the
standing max-attainment requirement (`main.tex:120, 138`) whenever `∃ n, t n = 1`. -/
theorem theorem3_univ {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE
      [ ¬ Summable (fun n ↦ t n ^ 2),
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          {Ω : Type u} {C : Ω → Set H},
          (∀ β, IsClosed (C β)) → (∀ β, Convex ℝ (C β)) → (⋂ β, C β).Nonempty →
          ((∃ n, t n = 1) → HasAttainedMaxDist C) →
          ∀ {x₀ : H} {x : ℕ → H} {α : ℕ → Ω},
            IsRemoteProjectionSeq C t x₀ x α → ∃ w ∈ ⋂ β, C β, HasPartialWeakLimit x w,
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          {D : Set H}, InnerProductSpace.IsHilbertDictionary ℝ D →
          ((∃ n, t n = 1) → ∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) →
          ∀ {x₀ : H} {x g : ℕ → H},
            InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g →
              HasPartialWeakLimit x 0 ] := by
  tfae_have 1 → 2 := fun hdiv H _ _ _ _ _ hcl hcv hi _ _ _ _ hr ↦
    theorem3_i_to_ii ht hdiv hcl hcv hi hr
  tfae_have 2 → 3 := fun hii H _ _ _ _ hD hatt _ _ _ hr ↦
    theorem3_ii_to_iii (fun {_ _} hcl hcv hi hattC {_ _ _} hrem ↦ hii H hcl hcv hi hattC hrem)
      hD hatt hr
  tfae_have 3 → 1 := fun hiii ↦ by
    let E := EuclideanSpace ℝ (ULift.{u} (Fin 2))
    let s : E := EuclideanSpace.single (ULift.up (0 : Fin 2)) 1
    let u : E := EuclideanSpace.single (ULift.up (1 : Fin 2)) 1
    have hs : ‖s‖ = 1 := by
      dsimp only [s]; rw [PiLp.norm_single, norm_one]
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [PiLp.norm_single, norm_one]
    have hsu : ⟪s, u⟫_ℝ = 0 := by
      dsimp only [s, u]
      rw [EuclideanSpace.inner_single_left]
      simp
    exact theorem3_iii_to_i (H := E) ht ⟨s, u, hs, hu, hsu⟩
      fun {D} hD hatt {x₀ x g} hr ↦ hiii E hD hatt hr
  tfae_finish

end Theorem3Section

/-! ### 3. Remark 4 (`\label{spanning set}`, `main.tex:851-867`) -/

section RemarkSpanningSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open scoped Pointwise in
/-- **Remark 4 (`\label{spanning set}`, `main.tex:851-867`)**: If the affine hull of the
intersection `C = ⋂_α C_α` is dense in `H`, then every remote projection sequence onto `{C_α}`
converges weakly for every starting point `x₀` and arbitrary weakness parameters `t`. -/
theorem remark_spanning_set {Ω : Type*} {C : Ω → Set H}
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hinter : (⋂ β, C β).Nonempty)
    (hdense : Dense (affineSpan ℝ (⋂ β, C β) : Set H))
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α) :
    ∃ w : H, TendstoWeakly x w := by
  obtain ⟨hx0, _⟩ := isRemoteProjectionSeq_iff.mp hrem
  obtain ⟨a, ha⟩ := hinter
  have hnorm_conv : ∀ v ∈ ⋂ β, C β, ∃ L : ℝ, Tendsto (fun n ↦ ‖x n - v‖ ^ 2) atTop (𝓝 L) := by
    intro v hv
    have hanti : Antitone (fun n ↦ ‖x n - v‖) := hrem.antitone_norm_sub hclosed hconv hv
    have htend : Tendsto (fun n ↦ ‖x n - v‖) atTop (𝓝 (⨅ n, ‖x n - v‖)) :=
      tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
    exact ⟨(⨅ n, ‖x n - v‖) ^ 2, htend.pow 2⟩
  obtain ⟨La, hLa⟩ := hnorm_conv a ha
  have hinner_diff : ∀ v ∈ ⋂ β, C β,
      ∃ L : ℝ, Tendsto (fun n ↦ ⟪x n - a, v - a⟫_ℝ) atTop (𝓝 L) := by
    intro v hv
    obtain ⟨Lv, hLv⟩ := hnorm_conv v hv
    refine ⟨(La + ‖v - a‖ ^ 2 - Lv) / 2, ?_⟩
    have htend : Tendsto (fun n ↦ (‖x n - a‖ ^ 2 + ‖v - a‖ ^ 2 - ‖x n - v‖ ^ 2) / 2)
        atTop (𝓝 ((La + ‖v - a‖ ^ 2 - Lv) / 2)) :=
      ((hLa.add tendsto_const_nhds).sub hLv).div_const 2
    refine htend.congr fun n ↦ ?_
    have hsq : ‖x n - v‖ ^ 2 = ‖x n - a‖ ^ 2 - 2 * ⟪x n - a, v - a⟫_ℝ + ‖v - a‖ ^ 2 := by
      have hsplit : x n - v = (x n - a) - (v - a) := by abel
      rw [hsplit, norm_sub_sq_real]
    linarith
  let S : Submodule ℝ H := Submodule.span ℝ ((fun v ↦ v - a) '' (⋂ β, C β))
  have hinner_S : ∀ y ∈ S, ∃ L : ℝ, Tendsto (fun n ↦ ⟪x n - a, y⟫_ℝ) atTop (𝓝 L) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
      ∃ L : ℝ, Tendsto (fun n ↦ ⟪x n - a, y⟫_ℝ) atTop (𝓝 L)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, hv, rfl⟩; exact hinner_diff v hv
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
      exact ⟨L₁ + L₂, by simpa only [inner_add_right] using hL₁.add hL₂⟩
    · rintro c y _ ⟨L, hL⟩
      exact ⟨c * L, by simpa only [inner_smul_right] using hL.const_mul c⟩
  have hS_dense : Dense (S : Set H) := by
    have hsub : (fun z ↦ z - a) '' (affineSpan ℝ (⋂ β, C β) : Set H) ⊆ (S : Set H) := by
      rintro _ ⟨z, hz, rfl⟩
      have hv : z -ᵥ a ∈ vectorSpan ℝ (⋂ β, C β) :=
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz (subset_affineSpan ℝ _ ha)
      rw [vectorSpan_def] at hv
      have hle : Submodule.span ℝ ((⋂ β, C β) -ᵥ (⋂ β, C β)) ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, v, hv', rfl⟩
        have heq : (fun x1 x2 ↦ x1 -ᵥ x2) u v = (u - a) - (v - a) := by simp [vsub_eq_sub]
        rw [heq]
        exact S.sub_mem (Submodule.subset_span ⟨u, hu, rfl⟩) (Submodule.subset_span ⟨v, hv', rfl⟩)
      exact hle hv
    refine Dense.mono hsub (Metric.dense_iff.mpr fun y r hr ↦ ?_)
    obtain ⟨z, hz_ball, hz_aff⟩ := Metric.dense_iff.mp hdense (y + a) r hr
    refine ⟨z - a, ?_, z, hz_aff, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    have heq : (z - a) - y = z - (y + a) := by abel
    rw [heq]; exact hz_ball
  have hbdd_a : ∀ n, ‖x n - a‖ ≤ ‖x₀ - a‖ := fun n ↦ by
    rw [← hx0]; exact hrem.antitone_norm_sub hclosed hconv ha (Nat.zero_le n)
  have hbdd : ∀ n, ‖x n‖ ≤ ‖x₀ - a‖ + ‖a‖ := fun n ↦ by
    have htri : ‖x n‖ ≤ ‖x n - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (x n - a) a
    linarith [hbdd_a n]
  obtain ⟨w, hw_pwl⟩ := exists_subseq_tendstoWeakly_of_bdd hbdd
  obtain ⟨φ, hφ_strict, hw_lim⟩ := hasPartialWeakLimit_iff.mp hw_pwl
  refine ⟨w, tendstoWeakly_iff_forall_inner.mpr fun y ↦ ?_⟩
  have hcauchy : CauchySeq (fun n ↦ ⟪x n - a, y⟫_ℝ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := ‖x₀ - a‖ + 1
    have hMpos : 0 < M := by positivity
    have hopen : IsOpen (Metric.ball y (ε / (3 * M))) := Metric.isOpen_ball
    obtain ⟨z, hz_ball, hz_S⟩ := hS_dense.inter_open_nonempty _ hopen
      ⟨y, Metric.mem_ball_self (by positivity)⟩
    have hyz : ‖y - z‖ < ε / (3 * M) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz_ball
    obtain ⟨Lz, hLz⟩ := hinner_S z hz_S
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hLz.cauchySeq) (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |⟪x m - a, y - z⟫_ℝ| ≤ ‖x₀ - a‖ * ‖y - z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd_a m) (norm_nonneg _))
    have h2 : |⟪x n - a, y - z⟫_ℝ| ≤ ‖x₀ - a‖ * ‖y - z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd_a n) (norm_nonneg _))
    have h3 : |⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    have hsplit : ⟪x m - a, y⟫_ℝ - ⟪x n - a, y⟫_ℝ =
        ⟪x m - a, y - z⟫_ℝ + (⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ) - ⟪x n - a, y - z⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; ring
    have hbound_yz : ‖x₀ - a‖ * ‖y - z‖ < ε / 3 := by
      calc ‖x₀ - a‖ * ‖y - z‖ ≤ M * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hyz hMpos
        _ = ε / 3 := by field_simp [hMpos.ne']
    have habs_add : |⟪x m - a, y - z⟫_ℝ + (⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ)| ≤
        |⟪x m - a, y - z⟫_ℝ| + |⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ| := abs_add_le _ _
    have habs : |⟪x m - a, y⟫_ℝ - ⟪x n - a, y⟫_ℝ| ≤
        |⟪x m - a, y - z⟫_ℝ| + |⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ| + |⟪x n - a, y - z⟫_ℝ| := by
      rw [hsplit]
      calc |⟪x m - a, y - z⟫_ℝ + (⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ) - ⟪x n - a, y - z⟫_ℝ|
          ≤ |⟪x m - a, y - z⟫_ℝ + (⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ)| +
            |⟪x n - a, y - z⟫_ℝ| := abs_sub _ _
        _ ≤ |⟪x m - a, y - z⟫_ℝ| + |⟪x m - a, z⟫_ℝ - ⟪x n - a, z⟫_ℝ| +
            |⟪x n - a, y - z⟫_ℝ| := by linarith
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfull : Tendsto (fun n ↦ ⟪y, x n⟫_ℝ) atTop (𝓝 (L + ⟪y, a⟫_ℝ)) := by
    have hadd := hL.add_const ⟪y, a⟫_ℝ
    refine hadd.congr fun n ↦ ?_
    rw [real_inner_comm y (x n - a), inner_sub_right]; ring
  have hsub_lim : Tendsto (fun k ↦ ⟪y, x (φ k)⟫_ℝ) atTop (𝓝 ⟪y, w⟫_ℝ) :=
    tendstoWeakly_iff_forall_inner.mp hw_lim y
  have hLeq : L + ⟪y, a⟫_ℝ = ⟪y, w⟫_ℝ :=
    tendsto_nhds_unique (hfull.comp hφ_strict.tendsto_atTop) hsub_lim
  rwa [← hLeq]

end RemarkSpanningSet

end Papers.arxiv_2312_17574
end
end

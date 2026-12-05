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

public import Papers.arxiv_2312_17574.Defs
public import Papers.arxiv_2312_17574.TemlyakovNecessity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Norm Convergence of Remote Projections

This module formalizes Section 1 (`\label{norm}`) and the strictness assertions for condition `(T)`
(`main.tex:154-158`) of Borodin and Kopecká (*Convergence of remote projections onto convex sets*,
`arXiv:2312.17574`):

* `theorem1_i_to_ii`: Sufficiency of Temlyakov's condition `(T)` for norm convergence of remote
  projections onto uniformly quasi-symmetric families of closed convex sets.
* `theorem1`, `theorem1_univ`: Full equivalence of Theorem 1 (`\label{theorem1}`,
  `main.tex:199-303`), combining sufficiency with Temlyakov's necessity theorem from
  `TemlyakovNecessity`.
* `corollary_almostperiodic`: Corollary 1.1 (`\label{almostperiodic}`, `main.tex:313-348`), norm
  convergence of quasi-periodic projections onto finitely many closed, convex, quasi-symmetric
  sets.
* `example_not_to_P_C_x_0`: Example 1 (`\label{not_to_P_C_x_0}`, `main.tex:358-373`), two closed
  convex symmetric sets in `ℝ²` where remotest projections do not converge to `P_{C₁ ∩ C₂} x₀`.
* `conditionT_not_implies_not_summable_div`, `not_summable_sq_not_implies_conditionT`: strictness
  of the implications `∑ t_m / m = ∞ ⇒ (T) ⇒ ∑ t_m² = ∞` (`main.tex:154-158`).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Theorem 1 (`\label{theorem1}`, `main.tex:199-303`) -/

section Theorem1Section

private lemma isClosed_image_sub_norm {H : Type*} [NormedAddCommGroup H] {K : Set H}
    (hK : IsClosed K) (a : H) : IsClosed ((fun x ↦ x - a) '' K) := by
  have heq : (fun x ↦ x - a) '' K = (fun x ↦ x + a) ⁻¹' K := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, sub_add_cancel],
      fun hy ↦ ⟨y + a, hy, add_sub_cancel_right y a⟩⟩
  rw [heq]
  exact hK.preimage (continuous_id.add continuous_const)

private lemma convex_image_sub_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set H} (hK : Convex ℝ K) (a : H) : Convex ℝ ((fun x ↦ x - a) '' K) := by
  have heq : (fun x ↦ x - a) '' K = (fun x ↦ -a + x) '' K := by
    ext z; simp [sub_eq_add_neg, add_comm]
  rw [heq]
  exact hK.translate (-a)

private lemma sum_Ico_sub_eq {H : Type*} [AddCommGroup H] (x : ℕ → H) {n m : ℕ} (hnm : n ≤ m) :
    ∑ ν ∈ Finset.Ico n m, (x ν - x (ν + 1)) = x n - x m := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    rw [Finset.sum_Ico_succ_top hnk, ih]
    abel

/-- **Theorem 1, `(i) ⇒ (ii)` (`\label{theorem1}`, `main.tex:199-303`)**:
If `{t_n}` in `[0, 1]` satisfies Temlyakov's condition `(T)`, and `{C_α}` is a family of closed
convex sets in a real Hilbert space `H` that is uniformly quasi-symmetric with respect to a common
point `a ∈ ⋂_α C_α`, then every remote projection sequence with parameters `{t_n}` converges in
norm to a point in `⋂_α C_α`. -/
theorem theorem1_i_to_ii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} {C : Ω → Set H}
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    {a : H} (ha : a ∈ ⋂ β, C β) (huqs : IsUniformlyQuasiSymmetricAt C a)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (hT : SatisfiesConditionT t)
    {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α) :
    ∃ w ∈ ⋂ β, C β, Tendsto x atTop (𝓝 w) := by
  -- Step 1: Translate by `-a` so that `0 ∈ ⋂ β, C' β` and `C'` is uniformly quasi-symmetric.
  let C' : Ω → Set H := fun β ↦ (fun z ↦ z - a) '' C β
  let x' : ℕ → H := fun n ↦ x n - a
  have hne : ∀ β, (C β).Nonempty := fun β ↦ ⟨a, Set.mem_iInter.mp ha β⟩
  have hclosed' : ∀ β, IsClosed (C' β) := fun β ↦ isClosed_image_sub_norm (hclosed β) a
  have hconv' : ∀ β, Convex ℝ (C' β) := fun β ↦ convex_image_sub_norm (hconv β) a
  have h0_mem : (0 : H) ∈ ⋂ β, C' β := Set.mem_iInter.mpr fun β ↦
    ⟨a, Set.mem_iInter.mp ha β, sub_self a⟩
  have hne' : ∀ β, (C' β).Nonempty := fun β ↦ ⟨0, Set.mem_iInter.mp h0_mem β⟩
  have huqs' : IsUniformlyQuasiSymmetric C' := isUniformlyQuasiSymmetricAt_iff.mp huqs
  have hrem' : IsRemoteProjectionSeq C' t (x₀ - a) x' α :=
    hrem.translate hclosed hconv hne a
  have hrem'_eq := isRemoteProjectionSeq_iff.mp hrem'
  -- Step 1 (norms and step sequence `y_n = x'_n - x'_{n+1}`).
  let y : ℕ → H := fun n ↦ x' n - x' (n + 1)
  have hanti : Antitone (fun n ↦ ‖x' n‖) := by
    simpa only [sub_zero] using hrem'.antitone_norm_sub hclosed' hconv' h0_mem
  have hnorm_le0 : ∀ n, ‖x' n‖ ≤ ‖x' 0‖ := fun n ↦ hanti (Nat.zero_le n)
  set R : ℝ := ⨅ n, ‖x' n‖
  have hR_lim : Tendsto (fun n ↦ ‖x' n‖) atTop (𝓝 R) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have hR_nonneg : 0 ≤ R := le_ciInf fun n ↦ norm_nonneg (x' n)
  -- Trivial case `R = 0`: `x' n → 0`, hence `x n → a ∈ ⋂ β, C β`.
  by_cases hR0 : R = 0
  · refine ⟨a, ha, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [hR0] using hR_lim
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
  have hx0_pos : 0 < ‖x' 0‖ :=
    lt_of_lt_of_le hR_pos (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩ 0)
  -- `∑ ‖y_n‖^2 < ∞`, so condition `(T)` yields a witness subsequence `φ`.
  have hsum_y2 : Summable (fun n ↦ ‖y n‖ ^ 2) :=
    hrem'.summable_step_norm_sq hclosed' hconv' h0_mem
  obtain ⟨φ, hφ_strict, hφ_pos, hφ_lim⟩ :=
    hT.exists_subseq (fun n ↦ norm_nonneg (y n)) hsum_y2
  -- Step 2: `s_n = ⟪y_n, x'_{n+1}⟫ ≥ 0` is summable (`|y_n| |x'_{n+1}| sin ε_n` in `main.tex`).
  let s : ℕ → ℝ := fun n ↦ ⟪y n, x' (n + 1)⟫_ℝ
  have hinner_le : ∀ n : ℕ, ∀ z ∈ C' (α n), ⟪y n, z⟫_ℝ ≤ s n := fun n z hz ↦ by
    have hproj := convexProjection_inner_le_zero (hne' (α n)) (hclosed' (α n)) (hconv' (α n))
      (x' n) hz
    rw [← (hrem'_eq.2 n).1] at hproj
    have hsub : ⟪y n, z - x' (n + 1)⟫_ℝ = ⟪y n, z⟫_ℝ - s n := inner_sub_right _ _ _
    linarith
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n ↦ by
    have h0 := hinner_le n 0 (Set.mem_iInter.mp h0_mem (α n))
    rw [inner_zero_right] at h0
    linarith
  have hs_le_diff : ∀ n, 2 * s n ≤ ‖x' n‖ ^ 2 - ‖x' (n + 1)‖ ^ 2 := fun n ↦ by
    have hdecomp : x' n = x' (n + 1) + y n := by dsimp only [y]; abel
    have hsq : ‖x' n‖ ^ 2 = ‖x' (n + 1)‖ ^ 2 + 2 * ⟪x' (n + 1), y n⟫_ℝ + ‖y n‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      exact norm_add_sq_real _ _
    rw [real_inner_comm] at hsq
    nlinarith [sq_nonneg ‖y n‖]
  have hs_sum : Summable s := by
    refine summable_of_sum_range_le (c := ‖x' 0‖ ^ 2 / 2) hs_nonneg fun N ↦ ?_
    have htel : ∀ M, ∑ n ∈ Finset.range M, 2 * s n ≤ ‖x' 0‖ ^ 2 - ‖x' M‖ ^ 2 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        linarith [hs_le_diff M]
    have hN := htel N
    rw [← Finset.mul_sum] at hN
    nlinarith [sq_nonneg ‖x' N‖]
  -- Step 3: Uniform quasi-symmetry at radius `2 ‖x' 0‖` bounds `|⟪y_ν, z⟫| ≤ θ⁻¹ s_ν`.
  obtain ⟨θ, ⟨hθ_pos, hθ_le1⟩, hθ⟩ := (isUniformlyQuasiSymmetric_iff.mp huqs').2
    (2 * ‖x' 0‖) (by positivity)
  have hbound_z : ∀ (ν : ℕ) (z : H), z ∈ C' (α ν) ∩ Metric.closedBall (0 : H) (2 * ‖x' 0‖) →
      |⟪y ν, z⟫_ℝ| ≤ θ⁻¹ * s ν := fun ν z hz ↦ by
    have hpos_dir : ⟪y ν, z⟫_ℝ ≤ θ⁻¹ * s ν := by
      have h1 : ⟪y ν, z⟫_ℝ ≤ s ν := hinner_le ν z hz.1
      have h1le : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ_pos).mpr hθ_le1
      nlinarith [hs_nonneg ν]
    have hneg_mem : -θ • z ∈ C' (α ν) := hθ (α ν) z hz
    have hneg_dir : -⟪y ν, z⟫_ℝ ≤ θ⁻¹ * s ν := by
      have h1 : ⟪y ν, -θ • z⟫_ℝ ≤ s ν := hinner_le ν (-θ • z) hneg_mem
      rw [neg_smul, inner_neg_right, inner_smul_right] at h1
      have h2 : θ * (-⟪y ν, z⟫_ℝ) ≤ s ν := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul] at h3
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  -- Step 4: For every `m, ν` with `0 < t m`,
  -- `|⟪x'_m, y_ν⟫| ≤ (‖y_m‖ / t_m) * ‖y_ν‖ + θ⁻¹ * s_ν` (`\label{m_nu}`).
  have hm_nu : ∀ m ν : ℕ, 0 < t m →
      |⟪x' m, y ν⟫_ℝ| ≤ (‖y m‖ / t m) * ‖y ν‖ + θ⁻¹ * s ν := fun m ν htm ↦ by
    set z := convexProjection (C' (α ν)) (x' m)
    have hz_mem : z ∈ C' (α ν) := convexProjection_mem (hne' (α ν)) (hclosed' (α ν))
      (hconv' (α ν)) (x' m)
    have hz_dist : ‖x' m - z‖ = Metric.infDist (x' m) (C' (α ν)) :=
      (infDist_eq_norm_sub_convexProjection (hne' (α ν)) (hclosed' (α ν))
        (hconv' (α ν)) (x' m)).symm
    have hz_le_xm : ‖x' m - z‖ ≤ ‖x' m‖ := by
      rw [hz_dist, show ‖x' m‖ = dist (x' m) 0 by simp [dist_zero_right]]
      exact Metric.infDist_le_dist_of_mem (Set.mem_iInter.mp h0_mem (α ν))
    have hz_ball : z ∈ Metric.closedBall (0 : H) (2 * ‖x' 0‖) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖x' m - z‖ + ‖x' m‖ := by
        calc ‖z‖ = ‖x' m - (x' m - z)‖ := congrArg norm (by abel)
          _ ≤ ‖x' m‖ + ‖x' m - z‖ := norm_sub_le _ _
          _ = ‖x' m - z‖ + ‖x' m‖ := add_comm _ _
      linarith [hnorm_le0 m]
    have hdist_le : ‖x' m - z‖ ≤ ‖y m‖ / t m := by
      have hbdd := bddAbove_range_infDist_of_mem_iInter h0_mem (x' m)
      have hsup : Metric.infDist (x' m) (C' (α ν)) ≤ ⨆ β : Ω, Metric.infDist (x' m) (C' β) :=
        le_ciSup hbdd (α ν)
      have hrem_m : t m * (⨆ β : Ω, Metric.infDist (x' m) (C' β)) ≤
          Metric.infDist (x' m) (C' (α m)) := (hrem'_eq.2 m).2
      have hym : ‖y m‖ = Metric.infDist (x' m) (C' (α m)) :=
        hrem'.norm_step_eq_infDist hclosed' hconv' hne' m
      rw [hz_dist, le_div_iff₀ htm, mul_comm]
      exact (mul_le_mul_of_nonneg_left hsup htm.le).trans (hym ▸ hrem_m)
    have hcs : |⟪x' m - z, y ν⟫_ℝ| ≤ (‖y m‖ / t m) * ‖y ν‖ :=
      (abs_real_inner_le_norm (x' m - z) (y ν)).trans
        (mul_le_mul_of_nonneg_right hdist_le (norm_nonneg (y ν)))
    have hzy : |⟪z, y ν⟫_ℝ| ≤ θ⁻¹ * s ν := by
      rw [real_inner_comm]; exact hbound_z ν z ⟨hz_mem, hz_ball⟩
    have hsplit : ⟪x' m, y ν⟫_ℝ = ⟪x' m - z, y ν⟫_ℝ + ⟪z, y ν⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hcs hzy)
  -- Step 5: `{x'_n}` is Cauchy, hence converges in norm to some `w' : H`.
  have hcauchy : CauchySeq x' := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ : ℝ := (ε / 2) ^ 2
    have hδ : 0 < δ := by positivity
    have hnorm_sq_cauchy : CauchySeq (fun n ↦ ‖x' n‖ ^ 2) := (hR_lim.pow 2).cauchySeq
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hnorm_sq_cauchy (δ / 3) (by positivity)
    have hs_part_cauchy : CauchySeq (fun n ↦ ∑ ν ∈ Finset.range n, s ν) :=
      hs_sum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hs_part_cauchy (θ * δ / 6) (by positivity)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hφ_lim) (δ / 6) (by positivity)
    let N := max N₁ N₂
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    let k := max K (max n₁ n₂ + 1)
    have hkK : K ≤ k := le_max_left _ _
    have hφk_gt₁ : n₁ < φ k :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left n₁ n₂))
        ((le_max_right K _).trans (hφ_strict.id_le k))
    have hφk_gt₂ : n₂ < φ k :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right n₁ n₂))
        ((le_max_right K _).trans (hφ_strict.id_le k))
    have hid_gen : ∀ u v : H, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - ‖v‖ ^ 2 - 2 * ⟪u - v, v⟫_ℝ := fun u v ↦ by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hclose : ∀ n, N ≤ n → n < φ k → ‖x' n - x' (φ k)‖ < ε / 2 := fun n hn hlt ↦ by
      have hid := hid_gen (x' n) (x' (φ k))
      have hterm1 : |‖x' n‖ ^ 2 - ‖x' (φ k)‖ ^ 2| < δ / 3 := by
        simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn) (φ k)
          ((le_max_left N₁ N₂).trans (hn.trans hlt.le))
      have hinner_est : |⟪x' n - x' (φ k), x' (φ k)⟫_ℝ| ≤
          (‖y (φ k)‖ / t (φ k)) * ∑ ν ∈ Finset.range (φ k + 1), ‖y ν‖ +
            θ⁻¹ * ∑ ν ∈ Finset.Ico n (φ k), s ν := by
        rw [← sum_Ico_sub_eq x' hlt.le, sum_inner]
        calc |∑ ν ∈ Finset.Ico n (φ k), ⟪y ν, x' (φ k)⟫_ℝ|
            ≤ ∑ ν ∈ Finset.Ico n (φ k), |⟪y ν, x' (φ k)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ν ∈ Finset.Ico n (φ k), ((‖y (φ k)‖ / t (φ k)) * ‖y ν‖ + θ⁻¹ * s ν) := by
              refine Finset.sum_le_sum fun ν _ ↦ ?_
              rw [real_inner_comm]
              exact hm_nu (φ k) ν (hφ_pos k)
          _ = (‖y (φ k)‖ / t (φ k)) * ∑ ν ∈ Finset.Ico n (φ k), ‖y ν‖ +
                θ⁻¹ * ∑ ν ∈ Finset.Ico n (φ k), s ν := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (‖y (φ k)‖ / t (φ k)) * ∑ ν ∈ Finset.range (φ k + 1), ‖y ν‖ +
                θ⁻¹ * ∑ ν ∈ Finset.Ico n (φ k), s ν := by
              have hsub : Finset.Ico n (φ k) ⊆ Finset.range (φ k + 1) := fun ν hν ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hν).2)
              have hle_sum : ∑ ν ∈ Finset.Ico n (φ k), ‖y ν‖ ≤
                  ∑ ν ∈ Finset.range (φ k + 1), ‖y ν‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
              have hfac : 0 ≤ ‖y (φ k)‖ / t (φ k) := div_nonneg (norm_nonneg _) (hφ_pos k).le
              linarith [mul_le_mul_of_nonneg_left hle_sum hfac]
      have hterm2 : (‖y (φ k)‖ / t (φ k)) * ∑ ν ∈ Finset.range (φ k + 1), ‖y ν‖ < δ / 6 := by
        have hklt := hK k hkK
        rw [Real.dist_eq, sub_zero] at hklt
        exact (le_abs_self _).trans_lt hklt
      have hterm3 : θ⁻¹ * ∑ ν ∈ Finset.Ico n (φ k), s ν < δ / 6 := by
        have hdiff : ∑ ν ∈ Finset.Ico n (φ k), s ν =
            (∑ ν ∈ Finset.range (φ k), s ν) - (∑ ν ∈ Finset.range n, s ν) := by
          have := Finset.sum_range_add_sum_Ico s hlt.le
          linarith
        have hlt_s : ∑ ν ∈ Finset.Ico n (φ k), s ν < θ * δ / 6 := by
          have h2 := hN₂ (φ k) ((le_max_right N₁ N₂).trans (hn.trans hlt.le)) n
            ((le_max_right N₁ N₂).trans hn)
          rw [Real.dist_eq, ← hdiff] at h2
          exact (le_abs_self _).trans_lt h2
        calc θ⁻¹ * ∑ ν ∈ Finset.Ico n (φ k), s ν < θ⁻¹ * (θ * δ / 6) :=
              mul_lt_mul_of_pos_left hlt_s (inv_pos.mpr hθ_pos)
          _ = δ / 6 := by field_simp [hθ_pos.ne']
      have hsq_lt : ‖x' n - x' (φ k)‖ ^ 2 < (ε / 2) ^ 2 := by
        have h1 : ‖x' n‖ ^ 2 - ‖x' (φ k)‖ ^ 2 < δ / 3 := (le_abs_self _).trans_lt hterm1
        have h2 : -⟪x' n - x' (φ k), x' (φ k)⟫_ℝ ≤ |⟪x' n - x' (φ k), x' (φ k)⟫_ℝ| :=
          neg_le_abs _
        dsimp only [δ] at h1 hterm2 hterm3
        linarith
      nlinarith [norm_nonneg (x' n - x' (φ k)), hε]
    rw [dist_eq_norm]
    calc ‖x' n₁ - x' n₂‖ ≤ ‖x' n₁ - x' (φ k)‖ + ‖x' (φ k) - x' n₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x' n₁ - x' (φ k)‖ + ‖x' n₂ - x' (φ k)‖ := by rw [norm_sub_rev (x' (φ k))]
      _ < ε / 2 + ε / 2 := add_lt_add (hclose n₁ hn₁ hφk_gt₁) (hclose n₂ hn₂ hφk_gt₂)
      _ = ε := add_halves ε
  obtain ⟨w', hw'_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 6: `w' ∈ ⋂ β, C' β` since `∑ t_n^2 = ∞` by condition `(T)`.
  have hw'_mem : w' ∈ ⋂ β, C' β := by
    rw [Set.mem_iInter]
    intro β
    by_contra hnot
    have hdist_pos : 0 < Metric.infDist w' (C' β) := by
      have hne0 : Metric.infDist w' (C' β) ≠ 0 := by
        intro h0
        exact hnot (((hclosed' β).mem_iff_infDist_zero (hne' β)).mpr h0)
      exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
    set δ : ℝ := Metric.infDist w' (C' β) / 2 with hδ_def
    have hδ_pos : 0 < δ := by positivity
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (x' n) (C' β)) atTop
        (𝓝 (Metric.infDist w' (C' β))) :=
      (Metric.continuous_infDist_pt (C' β)).continuousAt.tendsto.comp hw'_lim
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hdist_lim) δ hδ_pos
    have ht2_le : ∀ n ≥ n₀, δ ^ 2 * t n ^ 2 ≤ ‖y n‖ ^ 2 := fun n hn ↦ by
      have hclose := hn₀ n hn
      rw [Real.dist_eq] at hclose
      have hge : δ ≤ Metric.infDist (x' n) (C' β) := by
        linarith [(abs_lt.mp hclose).1, hδ_def]
      have hbdd := bddAbove_range_infDist_of_mem_iInter h0_mem (x' n)
      have htn0 : 0 ≤ t n := (ht n).1
      have h1 : t n * δ ≤ ‖y n‖ := by
        calc t n * δ ≤ t n * Metric.infDist (x' n) (C' β) :=
              mul_le_mul_of_nonneg_left hge htn0
          _ ≤ t n * (⨆ γ : Ω, Metric.infDist (x' n) (C' γ)) :=
              mul_le_mul_of_nonneg_left (le_ciSup hbdd β) htn0
          _ ≤ Metric.infDist (x' n) (C' (α n)) := (hrem'_eq.2 n).2
          _ = ‖y n‖ := (hrem'.norm_step_eq_infDist hclosed' hconv' hne' n).symm
      have h2 : (t n * δ) ^ 2 ≤ ‖y n‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg htn0 hδ_pos.le) h1 2
      nlinarith
    have hsum_tail : Summable (fun k ↦ t (k + n₀) ^ 2) := by
      have h1 : Summable (fun k ↦ δ ^ 2 * t (k + n₀) ^ 2) :=
        Summable.of_nonneg_of_le (fun k ↦ by positivity)
          (fun k ↦ ht2_le (k + n₀) (Nat.le_add_left n₀ k))
          ((summable_nat_add_iff n₀).mpr hsum_y2)
      exact (h1.mul_left (δ ^ 2)⁻¹).congr fun k ↦ by field_simp [hδ_pos.ne']
    exact hT.not_summable_sq (fun n ↦ (ht n).1) ((summable_nat_add_iff n₀).mp hsum_tail)
  -- Translate back to `w = w' + a ∈ ⋂ β, C β`.
  refine ⟨w' + a, ?_, ?_⟩
  · rw [Set.mem_iInter]
    intro β
    rcases Set.mem_iInter.mp hw'_mem β with ⟨z, hz, hza⟩
    have : z = w' + a := by rw [← hza, sub_add_cancel]
    rwa [← this]
  · have hlim := hw'_lim.add tendsto_const_nhds (b := a)
    exact hlim.congr fun n ↦ sub_add_cancel (x n) a

/-- **Theorem 1 (`\label{theorem1}`, `main.tex:199-303`)** on a fixed infinite-dimensional real
Hilbert space `H : Type u`: condition `(T)` is necessary and sufficient for norm convergence of
all remote projection sequences onto uniformly quasi-symmetric families of closed convex sets. -/
theorem theorem1.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) :
    SatisfiesConditionT t ↔
      ∀ {Ω : Type u} [Nonempty Ω] {C : Ω → Set H},
        (∀ β, IsClosed (C β)) → (∀ β, Convex ℝ (C β)) →
        ∀ {a : H}, a ∈ ⋂ β, C β → IsUniformlyQuasiSymmetricAt C a →
        ((∃ n, t n = 1) → HasAttainedMaxDist C) →
        ∀ {x₀ : H} {x : ℕ → H} {α : ℕ → Ω},
          IsRemoteProjectionSeq C t x₀ x α →
            ∃ w ∈ ⋂ β, C β, Tendsto x atTop (𝓝 w) := by
  constructor
  · intro hT _ _ _ hcl hcv _ ha huqs _ _ _ _ hrem
    exact theorem1_i_to_ii hcl hcv ha huqs ht hT hrem
  · intro hii
    by_contra hnotT
    obtain ⟨Ω, hΩne, C, hcl, hcv, h0, _, huqs, hatt, x₀, x, α, hrem, hnotconv⟩ :=
      exists_hyperplane_remoteProjection_not_convergent_of_not_conditionT hinf ht hnotT
    exact hnotconv (@hii Ω hΩne C hcl hcv 0 h0 huqs (fun _ ↦ hatt) x₀ x α hrem)

private lemma not_finiteDimensional_lp_ulift.{u} :
    ¬ FiniteDimensional ℝ (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) := by
  intro hfin
  let E := lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2
  let d := Module.finrank ℝ E
  let f : Fin (d + 1) → E := fun i ↦ lp.single 2 (ULift.up i.1) (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have heval := congrArg (fun x : E ↦ x (ULift.up i.1)) hg
    simp only [lp.coeFn_zero, Pi.zero_apply] at heval
    have hsum_eval : ∀ (s : Finset (Fin (d + 1))),
        (∑ j ∈ s, g j • f j) (ULift.up i.1) = ∑ j ∈ s, g j * (f j (ULift.up i.1)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum_eval] at heval
    have hterm : ∀ j ∈ Finset.univ, g j * (f j (ULift.up i.1)) = if j = i then g i else 0 :=
      fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simp [f, lp.single_apply]
        · have hne : ULift.up.{u} j.1 ≠ ULift.up.{u} i.1 :=
            fun h ↦ hji (Fin.ext (ULift.up.inj h))
          simp [f, hji, lp.single_apply, Ne.symm hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at heval
    simpa using heval
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard; omega

/-- **Theorem 1 (universal form, `\label{theorem1}`, `main.tex:199-303`)**:
Condition `(T)` is equivalent to norm convergence of remote projections onto uniformly
quasi-symmetric families across all real Hilbert spaces `H : Type u`. -/
theorem theorem1_univ.{u} {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) :
    SatisfiesConditionT t ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {Ω : Type u} [Nonempty Ω] {C : Ω → Set H},
        (∀ β, IsClosed (C β)) → (∀ β, Convex ℝ (C β)) →
        ∀ {a : H}, a ∈ ⋂ β, C β → IsUniformlyQuasiSymmetricAt C a →
        ((∃ n, t n = 1) → HasAttainedMaxDist C) →
        ∀ {x₀ : H} {x : ℕ → H} {α : ℕ → Ω},
          IsRemoteProjectionSeq C t x₀ x α →
            ∃ w ∈ ⋂ β, C β, Tendsto x atTop (𝓝 w) := by
  constructor
  · intro hT H _ _ _ _ _ _ hcl hcv _ ha huqs _ _ _ _ hrem
    exact theorem1_i_to_ii hcl hcv ha huqs ht hT hrem
  · intro hii
    exact (theorem1 (H := lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2)
      not_finiteDimensional_lp_ulift ht).mpr
      fun {_ _ _} hcl hcv {_} ha huqs hatt {_ _ _} hrem ↦
        hii (lp (fun _ : ULift.{u} ℕ ↦ ℝ) 2) hcl hcv ha huqs hatt hrem

end Theorem1Section

/-! ### 2. Corollary 1.1 (`\label{almostperiodic}`, `main.tex:313-348`) -/

section CorollaryAlmostPeriodic

/-- A finite family of convex sets that are each quasi-symmetric at a common point `a` is
uniformly quasi-symmetric at `a` (`main.tex:318`). -/
private lemma isUniformlyQuasiSymmetricAt_of_finite {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {K : ℕ} (hK : 0 < K) {C : Fin K → Set H}
    (hconv : ∀ j, Convex ℝ (C j)) {a : H} (hqs : ∀ j, IsQuasiSymmetricAt (C j) a) :
    IsUniformlyQuasiSymmetricAt C a := by
  rw [isUniformlyQuasiSymmetricAt_iff, isUniformlyQuasiSymmetric_iff]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine ⟨fun j ↦ (isQuasiSymmetric_iff.mp (isQuasiSymmetricAt_iff.mp (hqs j))).1, fun r hr ↦ ?_⟩
  have hex : ∀ j : Fin K, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x ∈ ((fun z ↦ z - a) '' C j) ∩ Metric.closedBall 0 r,
        -θ • x ∈ (fun z ↦ z - a) '' C j := fun j ↦
    (isQuasiSymmetric_iff.mp (isQuasiSymmetricAt_iff.mp (hqs j))).2 r hr
  choose θ hθ_Ioc hθ_mem using hex
  let θmin : ℝ := Finset.univ.inf' hne θ
  have hθmin_pos : 0 < θmin :=
    (Finset.lt_inf'_iff hne).mpr fun j _ ↦ (hθ_Ioc j).1
  have hθmin_le : ∀ j : Fin K, θmin ≤ θ j := fun j ↦ Finset.inf'_le θ (Finset.mem_univ j)
  have hθmin_le1 : θmin ≤ 1 := (hθmin_le ⟨0, hK⟩).trans (hθ_Ioc ⟨0, hK⟩).2
  refine ⟨θmin, ⟨hθmin_pos, hθmin_le1⟩, fun j x hx ↦ ?_⟩
  have hCconv : Convex ℝ ((fun z ↦ z - a) '' C j) := convex_image_sub_norm (hconv j) a
  have h0mem : (0 : H) ∈ (fun z ↦ z - a) '' C j :=
    (isQuasiSymmetric_iff.mp (isQuasiSymmetricAt_iff.mp (hqs j))).1
  have hneg : -θ j • x ∈ (fun z ↦ z - a) '' C j := hθ_mem j x hx
  have hθj_pos : 0 < θ j := (hθ_Ioc j).1
  set c : ℝ := θmin / θ j
  have hc0 : 0 ≤ c := div_nonneg hθmin_pos.le hθj_pos.le
  have hc1 : c ≤ 1 := (div_le_one hθj_pos).mpr (hθmin_le j)
  have hcomb : (1 - c) • (0 : H) + c • (-θ j • x) ∈ (fun z ↦ z - a) '' C j :=
    hCconv h0mem hneg (by linarith) hc0 (by ring)
  have heq : (1 - c) • (0 : H) + c • (-θ j • x) = -θmin • x := by
    rw [smul_zero, zero_add, neg_smul, smul_neg, smul_smul, neg_smul]
    congr 1
    have : c * θ j = θmin := div_mul_cancel₀ θmin hθj_pos.ne'
    rw [this]
  rwa [heq] at hcomb

/-- If every window `[n, n + M)` contains an index `k` with `t k ≥ c > 0`, then
`∑ t_m / (m + 1) = ∞` (`main.tex:328`). -/
private lemma not_summable_div_of_window_lower {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hwin : ∀ n : ℕ, ∃ k ∈ Finset.Ico n (n + M), c ≤ t k) :
    ¬ Summable (fun m : ℕ ↦ t m / (m + 1 : ℝ)) := by
  intro hsum
  choose k hk_mem hk_ge using fun j : ℕ ↦ hwin (j * M)
  have hblock : ∀ j : ℕ, (c / M) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Ico (j * M) ((j + 1) * M), t m / (m + 1 : ℝ) := fun j ↦ by
    have hmem : k j ∈ Finset.Ico (j * M) ((j + 1) * M) := by
      have hm := Finset.mem_Ico.mp (hk_mem j)
      exact Finset.mem_Ico.mpr ⟨hm.1, by rw [Nat.succ_mul]; exact hm.2⟩
    have hsingle : t (k j) / ((k j : ℝ) + 1) ≤
        ∑ m ∈ Finset.Ico (j * M) ((j + 1) * M), t m / (m + 1 : ℝ) :=
      Finset.single_le_sum (f := fun m : ℕ ↦ t m / (m + 1 : ℝ))
        (fun m _ ↦ div_nonneg (ht0 m) (by positivity)) hmem
    have hk_lt : k j + 1 ≤ (j + 1) * M := (Finset.mem_Ico.mp hmem).2
    have hden_le : (k j : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) * (M : ℝ) := by
      exact_mod_cast hk_lt
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hlow : (c / M) * (1 / ((j + 1 : ℕ) : ℝ)) ≤ t (k j) / ((k j : ℝ) + 1) := by
      calc (c / M) * (1 / ((j + 1 : ℕ) : ℝ)) = c / (((j + 1 : ℕ) : ℝ) * M) := by ring
        _ ≤ t (k j) / (((j + 1 : ℕ) : ℝ) * M) :=
            div_le_div_of_nonneg_right (hk_ge j) (by positivity)
        _ ≤ t (k j) / ((k j : ℝ) + 1) :=
            div_le_div_of_nonneg_left (hc.le.trans (hk_ge j)) (by positivity) hden_le
    exact hlow.trans hsingle
  have hsum_blocks : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (c / M) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.range (N * M), t m / (m + 1 : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.succ_mul, ← Finset.sum_range_add_sum_Ico _
        (Nat.le_add_right (N * M) M)]
      have hblk := hblock N
      rw [Nat.succ_mul] at hblk
      linarith
  have hharm : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) := by
    have hcm : 0 < c / (M : ℝ) := by positivity
    have hsc : Summable (fun j : ℕ ↦ (c / M) * (1 / ((j + 1 : ℕ) : ℝ))) := by
      refine summable_of_sum_range_le (c := ∑' m, t m / (m + 1 : ℝ))
        (fun j ↦ by positivity) fun N ↦ (hsum_blocks N).trans ?_
      exact hsum.sum_le_tsum (Finset.range (N * M)) fun m _ ↦ div_nonneg (ht0 m) (by positivity)
    exact (hsc.mul_left (c / (M : ℝ))⁻¹).congr fun j ↦ by field_simp [hcm.ne']
  have hharm' : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    exact hharm.congr fun j ↦ by push_cast; ring
  exact Real.not_summable_one_div_natCast hharm'

/-- **Corollary 1.1 (`\label{almostperiodic}`, `main.tex:313-348`)**:
If `C_0, ..., C_{K-1}` are finitely many closed, convex sets in a real Hilbert space `H` that are
quasi-symmetric with respect to a common point `a ∈ ⋂_j C_j`, and `α : ℕ → Fin K` is
quasi-periodic, then the consecutive projection sequence `x_{n+1} = P_{α(n)} x_n` converges in norm
to a point in `⋂_j C_j` for any starting point `x₀ ∈ H`. -/
theorem corollary_almostperiodic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : ℕ} (hK : 0 < K) {C : Fin K → Set H}
    (hclosed : ∀ j, IsClosed (C j)) (hconv : ∀ j, Convex ℝ (C j))
    {a : H} (ha : a ∈ ⋂ j, C j) (hqs : ∀ j, IsQuasiSymmetricAt (C j) a)
    {α : ℕ → Fin K} (hqp : IsQuasiPeriodic α)
    (x₀ : H) (x : ℕ → H) (hx0 : x 0 = x₀)
    (hxrec : ∀ n, x (n + 1) = convexProjection (C (α n)) (x n)) :
    ∃ w ∈ ⋂ j, C j, Tendsto x atTop (𝓝 w) := by
  have huqs := isUniformlyQuasiSymmetricAt_of_finite hK hconv hqs
  obtain ⟨t, M, hM, ht, hrem, hwin⟩ :=
    exists_remoteProjection_params_of_quasiPeriodic hK hclosed hconv ⟨a, ha⟩ hqp x₀ x hx0 hxrec
  have hdiv : ¬ Summable (fun m : ℕ ↦ t m / (m + 1 : ℝ)) :=
    not_summable_div_of_window_lower (fun n ↦ (ht n).1) hM (by positivity) hwin
  have hT : SatisfiesConditionT t :=
    SatisfiesConditionT.of_not_summable_div (fun n ↦ (ht n).1) hdiv
  exact theorem1_i_to_ii hclosed hconv ha huqs ht hT hrem

end CorollaryAlmostPeriodic

/-! ### 3. Example 1 (`\label{not_to_P_C_x_0}`, `main.tex:358-373`) -/

section ExampleNotToProj

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (s t : ℝ) : R2 := WithLp.toLp 2 ![s, t]

private lemma vec2_apply0 (s t : ℝ) : vec2 s t 0 = s := rfl
private lemma vec2_apply1 (s t : ℝ) : vec2 s t 1 = t := rfl

private lemma inner_R2 (p q : R2) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_R2 (p : R2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R2]; ring

/-- **Example 1 (`\label{not_to_P_C_x_0}`, `main.tex:358-373`)**:
In `ℝ²`, there exist two closed, convex, symmetric sets `C₀, C₁` with `0 ∈ C₀ ∩ C₁` and a starting
point `x₀` such that the remotest projection sequence (`t_n ≡ 1`) exists, converges to a point
`w ∈ C₀ ∩ C₁`, and every remotest projection sequence from `x₀` converges to
`w ≠ P_{C₀ ∩ C₁} x₀`. -/
theorem example_not_to_P_C_x_0 :
    ∃ (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (x₀ w : EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsClosed (C i)) ∧
      (∀ i, Convex ℝ (C i)) ∧
      (∀ i, ∀ p ∈ C i, -p ∈ C i) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i, C i) ∧
      IsUniformlyQuasiSymmetricAt C 0 ∧
      HasAttainedMaxDist C ∧
      w ∈ ⋂ i, C i ∧
      w ≠ convexProjection (⋂ i, C i) x₀ ∧
      (∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → Fin 2),
        IsRemoteProjectionSeq C (fun _ ↦ 1) x₀ x α ∧ Tendsto x atTop (𝓝 w)) ∧
      (∀ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → Fin 2),
        IsRemoteProjectionSeq C (fun _ ↦ 1) x₀ x α → Tendsto x atTop (𝓝 w)) := by
  let C₁ : Set R2 := {p | p 0 = 0}
  let C₂ : Set R2 := {p | p 0 - 2 ≤ p 1 ∧ p 1 ≤ p 0 + 2}
  let C : Fin 2 → Set R2 := ![C₁, C₂]
  let x₀ : R2 := vec2 (-4) 4
  let x₁ : R2 := vec2 (-1) 1
  let w : R2 := vec2 0 1
  have hcont0 : Continuous (fun p : R2 ↦ p 0) := EuclideanSpace.proj 0 |>.continuous
  have hcont1 : Continuous (fun p : R2 ↦ p 1) := EuclideanSpace.proj 1 |>.continuous
  have hC₁_cl : IsClosed C₁ := isClosed_eq hcont0 continuous_const
  have hC₂_cl : IsClosed C₂ :=
    (isClosed_le (hcont0.sub continuous_const) hcont1).inter
      (isClosed_le hcont1 (hcont0.add continuous_const))
  have hC₁_conv : Convex ℝ C₁ := fun p hp q hq a b _ _ _ ↦ by
    change (a • p + b • q) 0 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp, hq]; ring
  have hC₂_conv : Convex ℝ C₂ := fun p hp q hq a b ha hb hab ↦ by
    change (a • p + b • q) 0 - 2 ≤ (a • p + b • q) 1 ∧ (a • p + b • q) 1 ≤ (a • p + b • q) 0 + 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hC₁_sym : ∀ p ∈ C₁, -p ∈ C₁ := fun p hp ↦ by
    change (-p) 0 = 0
    simp only [PiLp.neg_apply, neg_eq_zero]
    exact hp
  have hC₂_sym : ∀ p ∈ C₂, -p ∈ C₂ := fun p hp ↦ by
    change (-p) 0 - 2 ≤ (-p) 1 ∧ (-p) 1 ≤ (-p) 0 + 2
    simp only [PiLp.neg_apply]; constructor <;> linarith [hp.1, hp.2]
  have h0_C₁ : (0 : R2) ∈ C₁ := rfl
  have h0_C₂ : (0 : R2) ∈ C₂ := by
    change (0 : ℝ) - 2 ≤ 0 ∧ (0 : ℝ) ≤ 0 + 2; norm_num
  have hcl : ∀ i, IsClosed (C i) := fun i ↦ by fin_cases i <;> assumption
  have hcv : ∀ i, Convex ℝ (C i) := fun i ↦ by fin_cases i <;> assumption
  have hsym : ∀ i, ∀ p ∈ C i, -p ∈ C i := fun i ↦ by fin_cases i <;> assumption
  have h0_inter : (0 : R2) ∈ ⋂ i, C i := Set.mem_iInter.mpr fun i ↦ by fin_cases i <;> assumption
  have hne : ∀ i, (C i).Nonempty := fun i ↦ ⟨0, Set.mem_iInter.mp h0_inter i⟩
  have huqs : IsUniformlyQuasiSymmetricAt C 0 := by
    rw [isUniformlyQuasiSymmetricAt_iff, isUniformlyQuasiSymmetric_iff]
    refine ⟨fun i ↦ ⟨0, Set.mem_iInter.mp h0_inter i, by simp⟩,
      fun r _ ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, fun i p hp ↦ ?_⟩⟩
    rcases hp.1 with ⟨q, hq, rfl⟩
    exact ⟨-q, hsym i q hq, by simp⟩
  have hatt : HasAttainedMaxDist C := by
    rw [hasAttainedMaxDist_iff]
    intro y
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2))
      (fun j ↦ Metric.infDist y (C j)) Finset.univ_nonempty
    refine ⟨i, le_antisymm
      (le_ciSup (f := fun j : Fin 2 ↦ Metric.infDist y (C j))
        (Set.Finite.bddAbove (Set.finite_range _)) i)
      (ciSup_le fun j ↦ hi j (Finset.mem_univ j))⟩
  -- Explicit projections of `x₀` onto `C₁`, `C₂`, and `C₁ ∩ C₂`, and of `x₁` onto `C₁`.
  have hP1_x0 : convexProjection C₁ x₀ = vec2 0 4 := by
    rw [convexProjection_eq_iff_inner_le_zero ⟨0, h0_C₁⟩ hC₁_cl hC₁_conv]
    refine ⟨rfl, fun z hz ↦ ?_⟩
    rw [inner_R2]; simp only [PiLp.sub_apply, x₀, vec2_apply0, vec2_apply1]; rw [hz]; ring_nf; rfl
  have hP2_x0 : convexProjection C₂ x₀ = x₁ := by
    rw [convexProjection_eq_iff_inner_le_zero ⟨0, h0_C₂⟩ hC₂_cl hC₂_conv]
    refine ⟨by change (-1 : ℝ) - 2 ≤ 1 ∧ (1 : ℝ) ≤ -1 + 2; norm_num, fun z hz ↦ ?_⟩
    rw [inner_R2]; simp only [PiLp.sub_apply, x₀, x₁, vec2_apply0, vec2_apply1]
    linarith [hz.2]
  have hP1_x1 : convexProjection C₁ x₁ = w := by
    rw [convexProjection_eq_iff_inner_le_zero ⟨0, h0_C₁⟩ hC₁_cl hC₁_conv]
    refine ⟨rfl, fun z hz ↦ ?_⟩
    rw [inner_R2]
    simp only [PiLp.sub_apply, x₁, w, vec2_apply0, vec2_apply1]
    rw [hz]; ring_nf; rfl
  have hinter_eq : (⋂ i, C i) = C₁ ∩ C₂ := by
    ext p; simp [C, Fin.forall_fin_two]
  have hPinter_x0 : convexProjection (⋂ i, C i) x₀ = vec2 0 2 := by
    rw [hinter_eq]
    have hne12 : (C₁ ∩ C₂).Nonempty := ⟨0, h0_C₁, h0_C₂⟩
    rw [convexProjection_eq_iff_inner_le_zero hne12 (hC₁_cl.inter hC₂_cl)
      (hC₁_conv.inter hC₂_conv)]
    refine ⟨⟨rfl, by change (0 : ℝ) - 2 ≤ 2 ∧ (2 : ℝ) ≤ 0 + 2; norm_num⟩, fun z hz ↦ ?_⟩
    rw [inner_R2]; simp only [PiLp.sub_apply, x₀, vec2_apply0, vec2_apply1]
    have hz0 : z 0 = 0 := hz.1
    have hz1 : z 1 ≤ 2 := by linarith [hz.2.2]
    rw [hz0]; nlinarith
  have hw_mem : w ∈ ⋂ i, C i := by
    rw [hinter_eq]
    exact ⟨rfl, by change (0 : ℝ) - 2 ≤ 1 ∧ (1 : ℝ) ≤ 0 + 2; norm_num⟩
  have hw_ne : w ≠ convexProjection (⋂ i, C i) x₀ := by
    rw [hPinter_x0]
    intro heq
    have h1 : w 1 = (vec2 0 2) 1 := congrArg (fun p : R2 ↦ p 1) heq
    norm_num [w, vec2_apply1] at h1
  -- Distance comparisons at `x₀` and `x₁`.
  have hd0_1 : Metric.infDist x₀ C₁ = 4 := by
    rw [infDist_eq_norm_sub_convexProjection ⟨0, h0_C₁⟩ hC₁_cl hC₁_conv, hP1_x0]
    have hsq : ‖x₀ - vec2 0 4‖ ^ 2 = 16 := by
      rw [norm_sq_R2]; simp only [PiLp.sub_apply, x₀, vec2_apply0, vec2_apply1]; norm_num
    nlinarith [norm_nonneg (x₀ - vec2 0 4)]
  have hd0_2_sq : Metric.infDist x₀ C₂ ^ 2 = 18 := by
    rw [infDist_eq_norm_sub_convexProjection ⟨0, h0_C₂⟩ hC₂_cl hC₂_conv, hP2_x0, norm_sq_R2]
    simp only [PiLp.sub_apply, x₀, x₁, vec2_apply0, vec2_apply1]; norm_num
  have hd0_lt : Metric.infDist x₀ C₁ < Metric.infDist x₀ C₂ := by
    have hnn : 0 ≤ Metric.infDist x₀ C₂ := Metric.infDist_nonneg
    nlinarith [hd0_1, hd0_2_sq]
  have hd1_1 : Metric.infDist x₁ C₁ = 1 := by
    rw [infDist_eq_norm_sub_convexProjection ⟨0, h0_C₁⟩ hC₁_cl hC₁_conv, hP1_x1]
    have hsq : ‖x₁ - w‖ ^ 2 = 1 := by
      rw [norm_sq_R2]; simp only [PiLp.sub_apply, x₁, w, vec2_apply0, vec2_apply1]; norm_num
    nlinarith [norm_nonneg (x₁ - w)]
  have hd1_2 : Metric.infDist x₁ C₂ = 0 := by
    exact Metric.infDist_zero_of_mem
      (by change (-1 : ℝ) - 2 ≤ 1 ∧ (1 : ℝ) ≤ -1 + 2; norm_num)
  have hsup0 : (⨆ i : Fin 2, Metric.infDist x₀ (C i)) = Metric.infDist x₀ C₂ := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup (f := fun j : Fin 2 ↦ Metric.infDist x₀ (C j))
        (Set.Finite.bddAbove (Set.finite_range _)) (1 : Fin 2))
    fin_cases i
    · exact hd0_lt.le
    · exact le_rfl
  have hsup1 : (⨆ i : Fin 2, Metric.infDist x₁ (C i)) = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · change Metric.infDist x₁ C₁ ≤ 1; linarith
      · change Metric.infDist x₁ C₂ ≤ 1; linarith
    · rw [← hd1_1]
      exact le_ciSup (f := fun j : Fin 2 ↦ Metric.infDist x₁ (C j))
        (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin 2)
  have hsupw : (⨆ i : Fin 2, Metric.infDist w (C i)) = 0 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rw [Metric.infDist_zero_of_mem (Set.mem_iInter.mp hw_mem i)]
    · exact Metric.infDist_nonneg.trans
        (le_ciSup (f := fun j : Fin 2 ↦ Metric.infDist w (C j))
          (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin 2))
  -- Construct the explicit remotest projection sequence `(x, α)`.
  let x : ℕ → R2 := fun n ↦ match n with | 0 => x₀ | 1 => x₁ | _ + 2 => w
  let α : ℕ → Fin 2 := fun n ↦ match n with | 0 => 1 | _ => 0
  have hrem : IsRemoteProjectionSeq C (fun _ ↦ 1) x₀ x α := by
    rw [isRemoteProjectionSeq_iff]
    refine ⟨rfl, fun n ↦ ?_⟩
    match n with
    | 0 =>
      refine ⟨hP2_x0.symm, ?_⟩
      change 1 * (⨆ β : Fin 2, Metric.infDist x₀ (C β)) ≤ Metric.infDist x₀ C₂
      rw [one_mul, hsup0]
    | 1 =>
      refine ⟨hP1_x1.symm, ?_⟩
      change 1 * (⨆ β : Fin 2, Metric.infDist x₁ (C β)) ≤ Metric.infDist x₁ C₁
      rw [one_mul, hsup1, hd1_1]
    | k + 2 =>
      refine ⟨(convexProjection_eq_self_of_mem (hne 0) (hcl 0) (hcv 0)
        (Set.mem_iInter.mp hw_mem 0)).symm, ?_⟩
      simp [x, α, hsupw, Metric.infDist_zero_of_mem (Set.mem_iInter.mp hw_mem 0)]
  have htend : Tendsto x atTop (𝓝 w) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
  -- Uniqueness: every remotest projection sequence from `x₀` hits `x₁`, then `w`, and stays at `w`.
  have huniq : ∀ (x' : ℕ → R2) (α' : ℕ → Fin 2),
      IsRemoteProjectionSeq C (fun _ ↦ 1) x₀ x' α' → Tendsto x' atTop (𝓝 w) := by
    intro x' α' hrem'
    obtain ⟨hx'0, hrem'_step⟩ := isRemoteProjectionSeq_iff.mp hrem'
    have hα0 : α' 0 = 1 := by
      have hge := (hrem'_step 0).2
      rw [hx'0, one_mul, hsup0] at hge
      by_contra hne1
      have h0 : α' 0 = 0 := by
        have hlt := (α' 0).isLt
        have hval : (α' 0).val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        exact Fin.ext (by omega)
      rw [h0] at hge
      change Metric.infDist x₀ C₂ ≤ Metric.infDist x₀ C₁ at hge
      linarith
    have hx'1 : x' 1 = x₁ := by
      rw [(hrem'_step 0).1, hx'0, hα0]; exact hP2_x0
    have hα1 : α' 1 = 0 := by
      have hge := (hrem'_step 1).2
      rw [hx'1, one_mul, hsup1] at hge
      by_contra hne0
      have h1 : α' 1 = 1 := by
        have hlt := (α' 1).isLt
        have hval : (α' 1).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        exact Fin.ext (by omega)
      rw [h1] at hge
      change 1 ≤ Metric.infDist x₁ C₂ at hge
      linarith
    have hx'2 : x' 2 = w := by
      rw [(hrem'_step 1).1, hx'1, hα1]; exact hP1_x1
    have hx'const : ∀ n ≥ 2, x' n = w := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => exact hx'2
      | succ k _ ih =>
        rw [(hrem'_step k).1, ih]
        exact convexProjection_eq_self_of_mem (hne (α' k)) (hcl (α' k)) (hcv (α' k))
          (Set.mem_iInter.mp hw_mem (α' k))
    exact tendsto_atTop_of_eventually_const (i₀ := 2) hx'const
  exact ⟨C, x₀, w, hcl, hcv, hsym, h0_inter, huqs, hatt, hw_mem, hw_ne, ⟨x, α, hrem, htend⟩, huniq⟩

end ExampleNotToProj

/-! ### 4. Strictness of Condition (T) Implications (`main.tex:154-158`) -/

section ConditionTStrictness

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {f : ι → Finset α} {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ s.biUnion f, g a ≤ ∑ i ∈ s, ∑ a ∈ f i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := f i) (s₂ := s.biUnion f) (f := g)
    have hnn : 0 ≤ ∑ a ∈ f i ∩ s.biUnion f, g a := Finset.sum_nonneg fun a _ ↦ hg a
    linarith

/-- `∑ t_m / (m + 1) = ∞` is strictly stronger than condition `(T)` (`main.tex:154-158`):
taking `t_m = 1` on rapidly spaced blocks `[M_k, M_k + L_k)` with `L_k / M_k ~ 1 / k²` gives
`∑ t_m / (m + 1) < ∞`, while AM-GM on block energies forces `SatisfiesConditionT t`. -/
theorem conditionT_not_implies_not_summable_div :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      SatisfiesConditionT t ∧ Summable (fun m : ℕ ↦ t m / (m + 1 : ℝ)) := by
  classical
  let M : ℕ → ℕ := fun k ↦ 4 ^ (k ^ 2)
  let L : ℕ → ℕ := fun k ↦ M k / (k + 1) ^ 2
  have hM_ge : ∀ k ≥ 2, (k + 1) ^ 4 ≤ M k := fun k hk ↦ by
    dsimp only [M]
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have hpow : 4 ^ ((j + 1) ^ 2) = 4 ^ (j ^ 2) * 4 ^ (2 * j + 1) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      have h4 : 16 ≤ 4 ^ (2 * j + 1) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpoly : (j + 2) ^ 4 ≤ (j + 1) ^ 4 * 16 := by
        have h1 : j + 2 ≤ 2 * (j + 1) := by omega
        calc (j + 2) ^ 4 ≤ (2 * (j + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
          _ = (j + 1) ^ 4 * 16 := by ring
      exact hpoly.trans (Nat.mul_le_mul ih h4)
  have hM_step : ∀ k ≥ 2, 2 * M k * (k + 2) ^ 4 ≤ M (k + 1) := fun k hk ↦ by
    have h2 : 2 * (k + 2) ^ 4 ≤ 4 ^ (2 * k + 1) := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        have hp : 4 ^ (2 * (j + 1) + 1) = 4 ^ (2 * j + 1) * 16 := by
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; norm_num
        rw [hp]
        have h1 : j + 3 ≤ 2 * (j + 2) := by omega
        have hpoly : 2 * (j + 3) ^ 4 ≤ 2 * (j + 2) ^ 4 * 16 := by
          calc 2 * (j + 3) ^ 4 ≤ 2 * (2 * (j + 2)) ^ 4 :=
                Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 4)
            _ = 2 * (j + 2) ^ 4 * 16 := by ring
        exact hpoly.trans (Nat.mul_le_mul_right 16 ih)
    calc 2 * M k * (k + 2) ^ 4 = 4 ^ (k ^ 2) * (2 * (k + 2) ^ 4) := by dsimp [M]; ring
      _ ≤ 4 ^ (k ^ 2) * 4 ^ (2 * k + 1) := Nat.mul_le_mul_left _ h2
      _ = M (k + 1) := by dsimp [M]; rw [← pow_add]; congr 1; ring
  have hL_le_M : ∀ k, L k ≤ M k := fun k ↦ Nat.div_le_self _ _
  have hL_ge : ∀ k ≥ 2, (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ L k := fun k hk ↦ by
    have hd_pos : 0 < (k + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos k)
    have hdiv_ge : (k + 1) ^ 2 ≤ L k := by
      dsimp only [L]
      rw [Nat.le_div_iff_mul_le hd_pos]
      calc (k + 1) ^ 2 * (k + 1) ^ 2 = (k + 1) ^ 4 := by ring
        _ ≤ M k := hM_ge k hk
    have hmul : M k ≤ (L k + 1) * (k + 1) ^ 2 := by
      have hdm := Nat.div_add_mod (M k) ((k + 1) ^ 2)
      have hml := Nat.mod_lt (M k) hd_pos
      have hmul_eq : (k + 1) ^ 2 * L k + M k % (k + 1) ^ 2 = M k := hdm
      nlinarith
    have hL1 : L k + 1 ≤ 2 * L k := by
      have h1 : 1 ≤ L k := Nat.one_le_iff_ne_zero.mpr (by omega)
      omega
    have hM2 : M k ≤ 2 * L k * (k + 1) ^ 2 := hmul.trans (Nat.mul_le_mul_right _ hL1)
    have hM2R : (M k : ℝ) ≤ 2 * (L k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hM2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hdisj : ∀ k ≥ 2, M k + L k ≤ M (k + 1) := fun k hk ↦ by
    have h1 := hM_step k hk
    have h2 : 0 < (k + 2) ^ 4 := Nat.pow_pos (Nat.succ_pos _)
    have h3 : 2 * M k ≤ 2 * M k * (k + 2) ^ 4 := Nat.le_mul_of_pos_right _ h2
    have h4 : M k + L k ≤ 2 * M k := by have := hL_le_M k; omega
    exact h4.trans (h3.trans h1)
  let t : ℕ → ℝ := fun m ↦ if ∃ k ≥ 2, m ∈ Finset.Ico (M k) (M k + L k) then 1 else 0
  have ht_Icc : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    dsimp only [t]; split_ifs <;> norm_num
  -- Part 1: `∑ t_m / (m + 1) < ∞`.
  have hsum_div : Summable (fun m : ℕ ↦ t m / (m + 1 : ℝ)) := by
    have hsum_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h2 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h2
      exact h2.congr fun k ↦ by push_cast; ring
    refine summable_of_sum_range_le (c := ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)
      (fun m ↦ div_nonneg (ht_Icc m).1 (by positivity)) fun N ↦ ?_
    have hM_gt : ∀ k, k < M k := fun k ↦ by
      dsimp only [M]
      calc k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
        _ ≤ 4 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    let U : Finset ℕ := (Finset.Ico 2 (N + 2)).biUnion fun k ↦ Finset.Ico (M k) (M k + L k)
    have hsub : (Finset.range N).filter (fun m ↦ t m ≠ 0) ⊆ U := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      have hex : ∃ k ≥ 2, m ∈ Finset.Ico (M k) (M k + L k) := by
        by_contra hno
        exact hm.2 (by dsimp only [t]; exact ite_eq_right hno)
      obtain ⟨k, hk2, hmk⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk2, ?_⟩, hmk⟩
      have hkm : k < m := (hM_gt k).trans_le (Finset.mem_Ico.mp hmk).1
      omega
    have hsum_eq : ∑ m ∈ Finset.range N, t m / (m + 1 : ℝ) =
        ∑ m ∈ (Finset.range N).filter (fun m ↦ t m ≠ 0), t m / (m + 1 : ℝ) := by
      symm; refine Finset.sum_filter_of_ne fun m _ hne ↦ ?_
      intro h0; exact hne (by simp [h0])
    rw [hsum_eq]
    calc ∑ m ∈ (Finset.range N).filter (fun m ↦ t m ≠ 0), t m / (m + 1 : ℝ)
        ≤ ∑ m ∈ U, t m / (m + 1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
            div_nonneg (ht_Icc m).1 (by positivity)
      _ ≤ ∑ k ∈ Finset.Ico 2 (N + 2),
            ∑ m ∈ Finset.Ico (M k) (M k + L k), t m / (m + 1 : ℝ) :=
          sum_biUnion_le_of_nonneg fun m ↦ div_nonneg (ht_Icc m).1 (by positivity)
      _ ≤ ∑ k ∈ Finset.Ico 2 (N + 2), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hMpos : 0 < M k := by dsimp only [M]; positivity
          calc ∑ m ∈ Finset.Ico (M k) (M k + L k), t m / (m + 1 : ℝ)
              ≤ ∑ _m ∈ Finset.Ico (M k) (M k + L k), (1 : ℝ) / (M k : ℝ) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hm1 : (M k : ℝ) ≤ (m : ℝ) + 1 := by
                  have := (Finset.mem_Ico.mp hm).1; exact_mod_cast Nat.le_succ_of_le this
                exact (div_le_div_of_nonneg_right (ht_Icc m).2 (by positivity)).trans
                  (div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hMpos) hm1)
            _ = (L k : ℝ) / (M k : ℝ) := by
                simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
                ring
            _ ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
                have hLM : L k * (k + 1) ^ 2 ≤ M k := Nat.div_mul_le_self _ _
                have hLMR : (L k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ M k := by exact_mod_cast hLM
                rw [div_le_div_iff₀ (by exact_mod_cast hMpos) (by positivity)]
                linarith
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          hsum_sq.sum_le_tsum _ fun k _ ↦ by positivity
  -- Part 2: `SatisfiesConditionT t`.
  have hT : SatisfiesConditionT t := by
    rw [satisfiesConditionT_iff]
    intro a ha0 ha2
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, N₀, hN₀⟩ := hnot
    set S₂ : ℝ := ∑' n, a n ^ 2
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun n ↦ sq_nonneg (a n)
    -- Disjoint epoch energies `E k = ∑_{ν ∈ [B (k - 1), B k)} a ν ^ 2` for `k ≥ 3`.
    let B : ℕ → ℕ := fun k ↦ M k + L k
    have hB_le : ∀ k ≥ 2, B k ≤ M (k + 1) := hdisj
    have hB_mono : ∀ k ≥ 2, B k ≤ B (k + 1) := fun k hk ↦
      (hB_le k hk).trans (Nat.le_add_right _ _)
    let E : ℕ → ℝ := fun k ↦ ∑ ν ∈ Finset.Ico (B (k - 1)) (B k), a ν ^ 2
    have hE_nn : ∀ k, 0 ≤ E k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hE_sum : Summable (fun j : ℕ ↦ E (j + 3)) := by
      refine summable_of_sum_range_le (c := S₂) (fun j ↦ hE_nn (j + 3)) fun K ↦ ?_
      have htel : ∀ K, ∑ j ∈ Finset.range K, E (j + 3) =
          ∑ ν ∈ Finset.Ico (B 2) (B (K + 2)), a ν ^ 2 := fun K ↦ by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [E]
          have hsub : K + 3 - 1 = K + 2 := by omega
          rw [hsub]
          have hle1 : B 2 ≤ B (K + 2) := by
            clear ih hsub
            induction K with
            | zero => exact le_rfl
            | succ j ihj => exact ihj.trans (hB_mono (j + 2) (by omega))
          have hle2 : B (K + 2) ≤ B (K + 3) := hB_mono (K + 2) (by omega)
          exact Finset.sum_Ico_consecutive (fun ν ↦ a ν ^ 2) hle1 hle2
      rw [htel K]
      exact ha2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    let k₀ : ℕ := max 3 N₀
    have hstep : ∀ k ≥ k₀,
        ε / (2 * ((k + 1 : ℕ) : ℝ)) ≤
          2 * E k + S₂ / ((k + 1 : ℕ) : ℝ) ^ 4 := fun k hk ↦ by
      have hk3 : 3 ≤ k := (le_max_left 3 N₀).trans hk
      have hk2 : 2 ≤ k := by omega
      have hMk_ge_N0 : N₀ ≤ M k := by
        have hkn : N₀ ≤ k := (le_max_right 3 N₀).trans hk
        have hkm : k ≤ M k := by
          dsimp only [M]
          exact le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4)))
            (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
        exact hkn.trans hkm
      set A : ℝ := ∑ ν ∈ Finset.range (B k), a ν
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ ha0 _
      have hprev_le : B (k - 1) ≤ B k := by
        have := hB_mono (k - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
      have hA_split : A = (∑ ν ∈ Finset.range (B (k - 1)), a ν) +
          (∑ ν ∈ Finset.Ico (B (k - 1)) (B k), a ν) :=
        (Finset.sum_range_add_sum_Ico a hprev_le).symm
      have hcs1 : ∑ ν ∈ Finset.range (B (k - 1)), a ν ≤
          Real.sqrt (B (k - 1) : ℝ) * Real.sqrt S₂ := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (B (k - 1)))
          (fun _ ↦ (1 : ℝ)) a
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at h1
        have h2 : ∑ ν ∈ Finset.range (B (k - 1)), a ν ^ 2 ≤ S₂ :=
          ha2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
        have h3 : (∑ ν ∈ Finset.range (B (k - 1)), a ν) ^ 2 ≤ (B (k - 1) : ℝ) * S₂ :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le h3
      have hcs2 : ∑ ν ∈ Finset.Ico (B (k - 1)) (B k), a ν ≤
          Real.sqrt (B k : ℝ) * Real.sqrt (E k) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (B (k - 1)) (B k))
          (fun _ ↦ (1 : ℝ)) a
        simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h1
        have hcard : ((B k - B (k - 1) : ℕ) : ℝ) ≤ (B k : ℝ) := by
          exact_mod_cast Nat.sub_le (B k) (B (k - 1))
        have h3 : (∑ ν ∈ Finset.Ico (B (k - 1)) (B k), a ν) ^ 2 ≤ (B k : ℝ) * E k :=
          h1.trans (mul_le_mul_of_nonneg_right hcard (hE_nn k))
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le h3
      have hBprev_bound : (B (k - 1) : ℝ) ≤ (M k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4 := by
        have hstep1 := hM_step (k - 1) (by omega)
        have hsub1 : k - 1 + 1 = k := by omega
        have hsub2 : k - 1 + 2 = k + 1 := by omega
        rw [hsub1, hsub2] at hstep1
        have hB1 : B (k - 1) ≤ 2 * M (k - 1) := by dsimp only [B]; have := hL_le_M (k - 1); omega
        have hmul : B (k - 1) * (k + 1) ^ 4 ≤ M k :=
          (Nat.mul_le_mul_right _ hB1).trans hstep1
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast hmul
      have hBk_le : (B k : ℝ) ≤ 2 * (M k : ℝ) := by
        dsimp only [B]; have := hL_le_M k; exact_mod_cast (show M k + L k ≤ 2 * M k by omega)
      have hA_bound : A ≤ Real.sqrt (M k : ℝ) *
          (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 + Real.sqrt (2 * E k)) := by
        have h1 : Real.sqrt (B (k - 1) : ℝ) ≤
            Real.sqrt (M k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          calc Real.sqrt (B (k - 1) : ℝ)
              ≤ Real.sqrt ((M k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4) := Real.sqrt_le_sqrt hBprev_bound
            _ = Real.sqrt (M k : ℝ) / Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 4) :=
                Real.sqrt_div (by positivity) _
            _ = Real.sqrt (M k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
                rw [show (((k + 1 : ℕ) : ℝ) ^ 4) = (((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]
        have h2 : Real.sqrt (B k : ℝ) * Real.sqrt (E k) ≤
            Real.sqrt (M k : ℝ) * Real.sqrt (2 * E k) := by
          calc Real.sqrt (B k : ℝ) * Real.sqrt (E k)
              ≤ Real.sqrt (2 * (M k : ℝ)) * Real.sqrt (E k) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBk_le) (Real.sqrt_nonneg _)
            _ = Real.sqrt (M k : ℝ) * Real.sqrt (2 * E k) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
        rw [hA_split, mul_add]
        have h3 : Real.sqrt (B (k - 1) : ℝ) * Real.sqrt S₂ ≤
            Real.sqrt (M k : ℝ) * (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg S₂)
          linarith [show (Real.sqrt (M k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt S₂ =
            Real.sqrt (M k : ℝ) * (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2) by ring]
        linarith
      have ha_low : ∀ m ∈ Finset.Ico (M k) (B k), ε ≤ a m * A := fun m hm ↦ by
        have hm_ge : N₀ ≤ m := hMk_ge_N0.trans (Finset.mem_Ico.mp hm).1
        have htm : t m = 1 := by
          dsimp only [t]; exact ite_eq_left ⟨k, hk2, hm⟩
        have hge := hN₀ m hm_ge (by linarith : 0 < t m)
        rw [htm, div_one] at hge
        have hsub : Finset.range (m + 1) ⊆ Finset.range (B k) :=
          Finset.range_mono (Finset.mem_Ico.mp hm).2
        have hsum_le : ∑ ν ∈ Finset.range (m + 1), a ν ≤ A :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha0 _
        exact hge.trans (mul_le_mul_of_nonneg_left hsum_le (ha0 m))
      have hA_pos : 0 < A := by
        have hLpos : 0 < L k := by
          have := hL_ge k hk2
          have hMpos : (0 : ℝ) < M k := by dsimp only [M]; positivity
          have : (0 : ℝ) < L k := lt_of_lt_of_le (by positivity) this
          exact_mod_cast this
        have hmem : M k ∈ Finset.Ico (M k) (B k) := Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [B]; omega⟩
        have h1 := ha_low (M k) hmem
        by_contra hle
        have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA_nn
        rw [hA0, mul_zero] at h1; linarith
      have hsub_Ico : Finset.Ico (M k) (B k) ⊆ Finset.Ico (B (k - 1)) (B k) := by
        intro m hm
        have h1 := Finset.mem_Ico.mp hm
        have h2 : B (k - 1) ≤ M k := by
          have := hB_le (k - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
        exact Finset.mem_Ico.mpr ⟨h2.trans h1.1, h1.2⟩
      have hE_low : (L k : ℝ) * (ε / A) ^ 2 ≤ E k := by
        calc (L k : ℝ) * (ε / A) ^ 2
            = ∑ _m ∈ Finset.Ico (M k) (B k), (ε / A) ^ 2 := by
              simp only [Finset.sum_const, Nat.card_Ico, B, Nat.add_sub_cancel_left, nsmul_eq_mul]
          _ ≤ ∑ m ∈ Finset.Ico (M k) (B k), a m ^ 2 := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have h1 : ε / A ≤ a m := (div_le_iff₀ hA_pos).mpr (ha_low m hm)
              exact pow_le_pow_left₀ (by positivity) h1 2
          _ ≤ E k := Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ ↦ sq_nonneg _
      have hsqrt_low : Real.sqrt (L k : ℝ) * ε ≤ A * Real.sqrt (E k) := by
        have h1 : (Real.sqrt (L k : ℝ) * ε) ^ 2 ≤ (A * Real.sqrt (E k)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hE_nn k)]
          have h2 := mul_le_mul_of_nonneg_left hE_low (sq_nonneg A)
          have h3 : A ^ 2 * ((L k : ℝ) * (ε / A) ^ 2) = (L k : ℝ) * ε ^ 2 := by
            field_simp [hA_pos.ne']
          linarith
        have hnn1 : 0 ≤ Real.sqrt (L k : ℝ) * ε := by positivity
        have hnn2 : 0 ≤ A * Real.sqrt (E k) := by positivity
        nlinarith
      have hMk_pos : (0 : ℝ) < M k := by dsimp only [M]; positivity
      have hsqrtM_pos : 0 < Real.sqrt (M k : ℝ) := Real.sqrt_pos.mpr hMk_pos
      have hL_sqrt : Real.sqrt (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ≤ Real.sqrt (L k : ℝ) := by
        have h1 : (Real.sqrt (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) ^ 2 ≤ (L k : ℝ) := by
          rw [div_pow, Real.sq_sqrt hMk_pos.le]
          calc (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ^ 2
              ≤ (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                refine div_le_div_of_nonneg_left hMk_pos.le (by positivity) ?_
                nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 by positivity]
            _ ≤ (L k : ℝ) := hL_ge k hk2
        exact Real.le_sqrt_of_sq_le h1
      have hcomb : Real.sqrt (M k : ℝ) * (ε / (2 * ((k + 1 : ℕ) : ℝ))) ≤
          Real.sqrt (M k : ℝ) *
            ((Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 + Real.sqrt (2 * E k)) * Real.sqrt (E k)) := by
        calc Real.sqrt (M k : ℝ) * (ε / (2 * ((k + 1 : ℕ) : ℝ)))
            = (Real.sqrt (M k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) * ε := by ring
          _ ≤ Real.sqrt (L k : ℝ) * ε := mul_le_mul_of_nonneg_right hL_sqrt hε.le
          _ ≤ A * Real.sqrt (E k) := hsqrt_low
          _ ≤ Real.sqrt (M k : ℝ) *
                (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 + Real.sqrt (2 * E k)) *
                Real.sqrt (E k) :=
              mul_le_mul_of_nonneg_right hA_bound (Real.sqrt_nonneg _)
          _ = Real.sqrt (M k : ℝ) *
                ((Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 + Real.sqrt (2 * E k)) *
                  Real.sqrt (E k)) := by ring
      have hcancel : ε / (2 * ((k + 1 : ℕ) : ℝ)) ≤
          (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 + Real.sqrt (2 * E k)) * Real.sqrt (E k) :=
        le_of_mul_le_mul_left hcomb hsqrtM_pos
      have hamgm : (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (E k) ≤
          S₂ / ((k + 1 : ℕ) : ℝ) ^ 4 + E k / 2 := by
        have hsq := sq_nonneg (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (E k))
        have h1 : (Real.sqrt S₂ / ((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 = S₂ / ((k + 1 : ℕ) : ℝ) ^ 4 := by
          rw [div_pow, Real.sq_sqrt hS₂_nn]; ring
        have h2 : Real.sqrt (E k) ^ 2 = E k := Real.sq_sqrt (hE_nn k)
        nlinarith [div_nonneg hS₂_nn (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 4)]
      have h2E : Real.sqrt (2 * E k) * Real.sqrt (E k) ≤ (3 / 2 : ℝ) * E k := by
        rw [← Real.sqrt_mul (mul_nonneg zero_le_two (hE_nn k)),
          show 2 * E k * E k = 2 * E k ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (hE_nn k)]
        have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_iff]; norm_num
        nlinarith [hE_nn k]
      nlinarith
    have hsum_rhs : Summable (fun j : ℕ ↦
        2 * E (j + k₀) + S₂ / ((j + k₀ + 1 : ℕ) : ℝ) ^ 4) := by
      have hE_shift : Summable (fun j : ℕ ↦ E (j + k₀)) := by
        have h1 := (summable_nat_add_iff (k₀ - 3)).mpr hE_sum
        exact h1.congr fun j ↦ by congr 1; omega
      have h4 : Summable (fun j : ℕ ↦ S₂ / ((j + k₀ + 1 : ℕ) : ℝ) ^ 4) := by
        have hp := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)
        have hsh := (summable_nat_add_iff (k₀ + 1)).mpr hp
        exact (hsh.mul_left S₂).congr fun j ↦ by
          have : ((j + (k₀ + 1) : ℕ) : ℝ) = ((j + k₀ + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
      exact (hE_shift.mul_left 2).add h4
    have hsum_harm : Summable (fun j : ℕ ↦ ε / (2 * ((j + k₀ + 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun j ↦ by positivity)
        (fun j ↦ hstep (j + k₀) (Nat.le_add_left k₀ j)) hsum_rhs
    have h1div : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff (k₀ + 1)]
      exact (hsum_harm.mul_left (2 / ε)).congr fun j ↦ by
        have hne : ((j + k₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have heq : ((j + (k₀ + 1) : ℕ) : ℝ) = ((j + k₀ + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [heq]; field_simp [hε.ne', hne]
    exact Real.not_summable_one_div_natCast h1div
  exact ⟨t, ht_Icc, hT, hsum_div⟩

/-- Condition `(T)` is strictly stronger than `∑ t_m² = ∞` (`main.tex:154-158`):
`t_m = 1 / √(m + 1)` satisfies `∑ t_m² = ∞` yet fails condition `(T)` (witnessed by
`a_m = (m + 1)^(-3/4)`). -/
theorem not_summable_sq_not_implies_conditionT :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ Summable (fun n : ℕ ↦ t n ^ 2) ∧ ¬ SatisfiesConditionT t := by
  let t : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)
  have ht_Icc : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    dsimp only [t]
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdiv_sq : ¬ Summable (fun n : ℕ ↦ t n ^ 2) := by
    intro hsum
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine hsum.congr fun n ↦ ?_
      dsimp only [t]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring
    exact Real.not_summable_one_div_natCast h1
  have hnotT : ¬ SatisfiesConditionT t := by
    intro hT
    let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))
    have ha0 : ∀ n, 0 ≤ a n := fun n ↦ Real.rpow_nonneg (by positivity) _
    have ha2 : Summable (fun n ↦ a n ^ 2) := by
      have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      rw [← summable_nat_add_iff 1] at hp
      refine hp.congr fun n ↦ ?_
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hexp : -(3 / 4 : ℝ) * (2 : ℕ) = -(3 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hpos.le, one_div]
      push_cast; rfl
    obtain ⟨m, _, _, hlt⟩ := satisfiesConditionT_iff.mp hT a ha0 ha2 1 one_pos 0
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsum_ge : ((m : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ∑ ν ∈ Finset.range (m + 1), a ν := by
      have hterm : ∀ ν ∈ Finset.range (m + 1), a m ≤ a ν := fun ν hν ↦ by
        have hle : (ν : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          have : ν ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
          exact_mod_cast Nat.succ_le_succ this
        dsimp only [a]
        rw [Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (ν : ℝ) + 1)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hle (by norm_num))
      have h1 : ((m : ℝ) + 1) * a m ≤ ∑ ν ∈ Finset.range (m + 1), a ν := by
        calc ((m : ℝ) + 1) * a m = ∑ _ν ∈ Finset.range (m + 1), a m := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ ν ∈ Finset.range (m + 1), a ν := Finset.sum_le_sum hterm
      have h2 : ((m : ℝ) + 1) * a m = ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by
        dsimp only [a]
        calc ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ))
            = ((m : ℝ) + 1) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      linarith
    have hratio : a m / t m = ((m : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
      dsimp only [a, t]
      rw [div_eq_mul_inv, one_div, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      norm_num
    have hprod : 1 ≤ (a m / t m) * ∑ ν ∈ Finset.range (m + 1), a ν := by
      rw [hratio]
      calc (1 : ℝ) = ((m : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hm_pos]; norm_num
        _ ≤ ((m : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ∑ ν ∈ Finset.range (m + 1), a ν :=
            mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_nonneg hm_pos.le _)
    linarith
  exact ⟨t, ht_Icc, hdiv_sq, hnotT⟩

end ConditionTStrictness

end Papers.arxiv_2312_17574
end
end

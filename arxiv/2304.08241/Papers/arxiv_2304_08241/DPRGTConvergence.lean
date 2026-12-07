module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangkang Deng, Jiang Hu, "Decentralized
   projected Riemannian gradient method for smooth optimization on compact submanifolds",
   arXiv:2304.08241, https://arxiv.org/abs/2304.08241v4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08241.DPRGTMajorized

/-!
# Convergence Complexity of DPRGT (`Theorem \label{thm:dprgt}`)

This module formalizes the $O(1 / (\alpha K))$ stationarity and $O(1 / K)$ consensus complexity
bounds (`Theorem \label{thm:dprgt}`) for DPRGT (`Algorithm \label{alg:drgta}`) from Section 5.2 of
Kangkang Deng and Jiang Hu, "Decentralized projected Riemannian gradient method for smooth
optimization on compact submanifolds" (`arXiv:2304.08241`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_08241

open Filter Matrix Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

section DPRGTConvergence

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M]

/-! ### 1. Complexity Constants -/

/-- Constant `\tilde{C}_0 = 2 / (1 - 2 * σ₂^t)^2` from `Theorem \label{thm:dprgt}`. -/
noncomputable def dprgtC0Tilde {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) : ℝ :=
  2 / (1 - 2 * net.secondLargestSV ^ t) ^ 2

theorem dprgtC0Tilde_def {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    dprgtC0Tilde net t = 2 / (1 - 2 * net.secondLargestSV ^ t) ^ 2 := by
  rw [dprgtC0Tilde]

theorem dprgtC0Tilde_nonneg {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    0 ≤ dprgtC0Tilde net t := by
  rw [dprgtC0Tilde_def]; positivity

/-- Constant `\tilde{C}_2 = 2 / (1 - σ₂^t)^2` from `Theorem \label{thm:dprgt}`. -/
noncomputable def dprgtC2Tilde {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) : ℝ :=
  2 / (1 - net.secondLargestSV ^ t) ^ 2

theorem dprgtC2Tilde_def {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    dprgtC2Tilde net t = 2 / (1 - net.secondLargestSV ^ t) ^ 2 := by
  rw [dprgtC2Tilde]

theorem dprgtC2Tilde_nonneg {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    0 ≤ dprgtC2Tilde net t := by
  rw [dprgtC2Tilde_def]; positivity

/-- Constant `D₀ = 128 / (1 - 2 * σ₂^t)^2` from `Lemma \label{lemma:dpgta:consensus}`. -/
noncomputable def dprgtD0 {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) : ℝ :=
  128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2

theorem dprgtD0_def {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    dprgtD0 net t = 128 / (1 - 2 * net.secondLargestSV ^ t) ^ 2 := by
  rw [dprgtD0]

theorem dprgtD0_nonneg {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n) (t : ℕ) :
    0 ≤ dprgtD0 net t := by
  rw [dprgtD0_def]; positivity

/-! ### 2. Modular Telescoping and Sum Bounds -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma sum_pow_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      ring
  have hle : (1 - r) * ∑ k ∈ Finset.range m, r ^ k ≤ 1 := by
    rw [hsum]; linarith [pow_nonneg hr0 m]
  exact (le_div_iff₀ hpos).mpr (by linarith)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma exists_le_div_succ {f : ℕ → ℝ} {B : ℝ} (K : ℕ)
    (hsum : ∑ k ∈ Finset.range (K + 1), f k ≤ B) :
    ∃ k ≤ K, f k ≤ B / ((K : ℝ) + 1) := by
  have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (Finset.range (K + 1)) f hne
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmul : ((K : ℝ) + 1) * f k ≤ B := by
    have h1 : ((K : ℝ) + 1) * f k = ∑ _ ∈ Finset.range (K + 1), f k := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ _ ∈ Finset.range (K + 1), f k ≤ ∑ j ∈ Finset.range (K + 1), f j :=
      Finset.sum_le_sum fun j hj ↦ hkmin j hj
    linarith
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  exact ⟨k, hk_le, (le_div_iff₀ hpos).mpr (by linarith)⟩

private lemma norm_avgRiemGrad_sub_gHat_sq_le'
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n)
    {x : PiLp 2 fun _ : Fin n ↦ V} (hx : ∀ i, x i ∈ ctx.manifoldSet) :
    ‖prob.avgRiemGrad (ctx.projMean x) - eucMean (prob.gradVec x)‖ ^ 2 ≤
      prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x - replicateVec (ctx.projMean x)‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
  let xBar := ctx.projMean x
  let gHat := eucMean (prob.gradVec x)
  have hxBar_mem : xBar ∈ ctx.manifoldSet := ctx.projMean_mem_manifoldSet x
  have hdiff_eq : prob.avgRiemGrad xBar - gHat =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i)) := by
    rw [prob.avgRiemGrad_eq_avg, show gHat = (n : ℝ)⁻¹ • ∑ i : Fin n, prob.riemGrad i (x i) by
      simp [gHat, eucMean_def, SmoothDecentralizedProblem.gradVec_apply]]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm : ‖prob.avgRiemGrad xBar - gHat‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (prob.riemGrad i xBar - prob.riemGrad i (x i))‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖prob.riemGrad i xBar - prob.riemGrad i (x i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖ := by
          gcongr with i _; exact prob.norm_riemGrad_sub_le_L hxBar_mem (hx i)
  have hsum_eq : ∑ i : Fin n, prob.L * ‖xBar - x i‖ = prob.L * ∑ i : Fin n, ‖x i - xBar‖ := by
    rw [← Finset.mul_sum]
    exact congrArg (prob.L * ·) (Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _)
  have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i - xBar‖)
  have hcs1 : (∑ i : Fin n, ‖x i - xBar‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
    simpa using hcs0
  have hnorm_sq : ‖x - replicateVec xBar‖ ^ 2 = ∑ i : Fin n, ‖x i - xBar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, replicateVec_apply]
  have hcs : ((n : ℝ)⁻¹ * ∑ i : Fin n, prob.L * ‖xBar - x i‖) ^ 2 ≤
      prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x - replicateVec xBar‖ ^ 2) := by
    rw [hsum_eq, mul_pow, mul_pow, hnorm_sq]
    have hm := mul_le_mul_of_nonneg_left hcs1
      (mul_nonneg (sq_nonneg ((n : ℝ)⁻¹)) (sq_nonneg prob.L))
    calc (n : ℝ)⁻¹ ^ 2 * (prob.L ^ 2 * (∑ i : Fin n, ‖x i - xBar‖) ^ 2)
        ≤ (n : ℝ)⁻¹ ^ 2 * (prob.L ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖x i - xBar‖ ^ 2)) := by
          linarith
      _ = prob.L ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - xBar‖ ^ 2) := by field_simp [hn]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma norm_gHat_sq_le_avg_s' {n : ℕ} [NeZero n]
    {s : PiLp 2 fun _ : Fin n ↦ V} {gHat : V} (hs : eucMean s = gHat) :
    ‖gHat‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h0 := CompactSubmanifoldContext.norm_sub_replicateVec_sq s 0
  have hrep0 : replicateVec (n := n) (0 : V) = 0 := by ext i; simp [replicateVec_apply]
  rw [hrep0, sub_zero, hs, sub_zero] at h0
  have h1 : (n : ℝ) * ‖gHat‖ ^ 2 ≤ ‖s‖ ^ 2 := by linarith [sq_nonneg ‖s - replicateVec gHat‖]
  have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
  calc ‖gHat‖ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ‖gHat‖ ^ 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ‖s‖ ^ 2 := hm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma two_mul_sv_pow_lt_one {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4) :
    2 * net.secondLargestSV ^ t < 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast net.two_le_card
  have hsqrt : (1 : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  nlinarith [pow_nonneg net.secondLargestSV_nonneg t]

private lemma dprgt_consensus_sum_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
        (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
          replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
      4 * dprgtC0Tilde net t * α ^ 2 *
          ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 +
        (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) *
          ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hρ_lt : 2 * net.secondLargestSV ^ t < 1 := two_mul_sv_pow_lt_one net ht_s
  have hρ_nn : 0 ≤ 2 * net.secondLargestSV ^ t :=
    mul_nonneg zero_le_two (pow_nonneg net.secondLargestSV_nonneg t)
  let a : ℕ → ℝ := fun k ↦
    ‖dprgtX prob net t α x₀ k - replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖
  let b : ℕ → ℝ := fun k ↦ 2 * α * ‖dprgtV prob net t α x₀ k‖
  have hrec : ∀ k, a (k + 1) ≤ (2 * net.secondLargestSV ^ t) * a k + b k :=
    fun k ↦ dprgt_consensus_rec prob net ht ht_bound ht_s hα_pos.le hα_nbhd hx₀ k
  have hsum := sum_sq_le_of_linear_rec_paper hρ_nn hρ_lt (a := a) (b := b)
    (fun _ ↦ norm_nonneg _) hrec K
  have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hbv : ∀ k, (n : ℝ)⁻¹ * b k ^ 2 ≤
      4 * α ^ 2 * ((n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2) := fun k ↦ by
    have hv_le := (norm_dprgtV_le prob net ht ht_bound ht_s hα_pos.le hα_nbhd hx₀ k).1
    have hsq : b k ^ 2 ≤ 4 * α ^ 2 * ‖dprgtS prob net t α x₀ k‖ ^ 2 := by
      dsimp only [b]; rw [mul_pow, mul_pow]
      have hvs : ‖dprgtV prob net t α x₀ k‖ ^ 2 ≤ ‖dprgtS prob net t α x₀ k‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      nlinarith [sq_nonneg α]
    linarith [mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hn_pos.le)]
  have ha0 : a 0 = ‖x₀ - replicateVec (ctx.projMean x₀)‖ := by dsimp only [a]; rw [dprgtX_zero]
  have hC0_nn := dprgtC0Tilde_nonneg net t
  calc ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * a k ^ 2
      = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), a k ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ)⁻¹ * ((2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * a 0 ^ 2 +
          (2 / (1 - 2 * net.secondLargestSV ^ t) ^ 2) * ∑ k ∈ Finset.range K, b k ^ 2) := hm
    _ = (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * ((n : ℝ)⁻¹ * a 0 ^ 2) +
          dprgtC0Tilde net t * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * b k ^ 2 := by
        rw [← dprgtC0Tilde_def net t, mul_add]
        congr 1
        · ring
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) *
            ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) +
          dprgtC0Tilde net t * ∑ k ∈ Finset.range K,
            4 * α ^ 2 * ((n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2) := by
        rw [ha0]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ hbv k) hC0_nn)
    _ = 4 * dprgtC0Tilde net t * α ^ 2 *
            ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 +
          (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) *
            ((n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring

private lemma dprgt_grad_tracking_link
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (K : ℕ) :
    let c0 := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
    let C₁t := (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * c0
    let C₃t := (2 / (1 - (net.secondLargestSV ^ t) ^ 2)) *
      ((n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ 0 -
        replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ 0)))‖ ^ 2);
    -∑ k ∈ Finset.range (K + 1), ‖eucMean (prob.gradVec (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
      (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 * α ^ 2 - 1 / 2) *
          ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 +
        32 * C₁t * dprgtC2Tilde net t * prob.L ^ 2 + C₃t := by
  intro c0 C₁t C₃t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hx₀_mem : ∀ i, x₀ i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp hx₀).1
  have hσ_lt : net.secondLargestSV ^ t < 1 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast net.two_le_card
    have hsqrt : (1 : ℝ) < Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith [pow_nonneg net.secondLargestSV_nonneg t]
  have hσ_nn : 0 ≤ net.secondLargestSV ^ t := pow_nonneg net.secondLargestSV_nonneg t
  let x := dprgtX prob net t α x₀
  let s := dprgtS prob net t α x₀
  let v := dprgtV prob net t α x₀
  let gHat : ℕ → V := fun k ↦ eucMean (prob.gradVec (x k))
  let xBar : ℕ → V := fun k ↦ ctx.projMean (x k)
  let a : ℕ → ℝ := fun k ↦ ‖s k - replicateVec (gHat k)‖
  let b : ℕ → ℝ := fun k ↦
    4 * prob.L * ‖x k - replicateVec (xBar k)‖ + 2 * prob.L * α * ‖v k‖
  have hrec : ∀ k, a (k + 1) ≤ net.secondLargestSV ^ t * a k + b k := fun k ↦
    (dprgt_tracker_consensus_rec prob net ht α x₀ k).trans
      (add_le_add le_rfl (dprgt_grad_diff_le prob net t hα_pos.le hx₀_mem k))
  have hsum := sum_sq_le_of_linear_rec_paper hσ_nn hσ_lt (a := a) (b := b)
    (fun _ ↦ norm_nonneg _) hrec K
  have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hbk : ∀ k, (n : ℝ)⁻¹ * b k ^ 2 ≤
      32 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
        8 * prob.L ^ 2 * α ^ 2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) := fun k ↦ by
    have hv_le := (norm_dprgtV_le prob net ht ht_bound ht_s hα_pos.le hα_nbhd hx₀ k).1
    have hsq : b k ^ 2 ≤ 32 * prob.L ^ 2 * ‖x k - replicateVec (xBar k)‖ ^ 2 +
        8 * prob.L ^ 2 * α ^ 2 * ‖s k‖ ^ 2 := by
      dsimp only [b]
      have hsq2 : (4 * prob.L * ‖x k - replicateVec (xBar k)‖ + 2 * prob.L * α * ‖v k‖) ^ 2 ≤
          2 * (4 * prob.L * ‖x k - replicateVec (xBar k)‖) ^ 2 +
            2 * (2 * prob.L * α * ‖v k‖) ^ 2 := by
        nlinarith [sq_nonneg (4 * prob.L * ‖x k - replicateVec (xBar k)‖ -
          2 * prob.L * α * ‖v k‖)]
      have hvs : ‖v k‖ ^ 2 ≤ ‖s k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      nlinarith [mul_le_mul_of_nonneg_left hvs (show 0 ≤ 8 * prob.L ^ 2 * α ^ 2 by positivity)]
    linarith [mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hn_pos.le)]
  have hcons_full : ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 ≤
      4 * dprgtC0Tilde net t * α ^ 2 * ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 +
        C₁t := by
    have h1 := dprgt_consensus_sum_le prob net ht ht_bound ht_s hα_pos hα_nbhd hx₀ K
    have hle : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖s k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      linarith [mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg ‖s K‖)]
    have hc : 0 ≤ 4 * dprgtC0Tilde net t * α ^ 2 := by
      have := dprgtC0Tilde_nonneg net t; positivity
    linarith [mul_le_mul_of_nonneg_left hle hc]
  have hb_sum : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * b k ^ 2 ≤
      (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 * α ^ 2 *
          ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 +
        32 * C₁t * prob.L ^ 2 := by
    have hsum1 : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * b k ^ 2 ≤
        32 * prob.L ^ 2 * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 +
          8 * prob.L ^ 2 * α ^ 2 * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
      calc ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * b k ^ 2
          ≤ ∑ k ∈ Finset.range K,
              (32 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
                8 * prob.L ^ 2 * α ^ 2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦ hbk k
        _ = 32 * prob.L ^ 2 *
              ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 +
            8 * prob.L ^ 2 * α ^ 2 * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.mul_sum]
    have hpre1 : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      linarith [mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg ‖x K - replicateVec (xBar K)‖)]
    have hpre2 : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖s k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      linarith [mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg ‖s K‖)]
    have hm1 := mul_le_mul_of_nonneg_left (hpre1.trans hcons_full)
      (show 0 ≤ 32 * prob.L ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hpre2 (show 0 ≤ 8 * prob.L ^ 2 * α ^ 2 by positivity)
    linarith
  have hC2_nn := dprgtC2Tilde_nonneg net t
  have htrack_sum : ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * a k ^ 2 ≤
      dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 * α ^ 2 *
          ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 +
        32 * C₁t * dprgtC2Tilde net t * prob.L ^ 2 + C₃t := by
    calc ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * a k ^ 2
        = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), a k ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (n : ℝ)⁻¹ * ((2 / (1 - (net.secondLargestSV ^ t) ^ 2)) * a 0 ^ 2 +
            (2 / (1 - net.secondLargestSV ^ t) ^ 2) * ∑ k ∈ Finset.range K, b k ^ 2) := hm
      _ = C₃t + dprgtC2Tilde net t * ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * b k ^ 2 := by
          rw [← dprgtC2Tilde_def net t, mul_add]
          congr 1
          · dsimp only [C₃t, a, s, gHat]; ring
          · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C₃t + dprgtC2Tilde net t * ((128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 * α ^ 2 *
            ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 + 32 * C₁t * prob.L ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_sum hC2_nn)
      _ = dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 * α ^ 2 *
            ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 +
          32 * C₁t * dprgtC2Tilde net t * prob.L ^ 2 + C₃t := by ring
  have hpt : ∀ k, -(‖gHat k‖ ^ 2) ≤
      (n : ℝ)⁻¹ * a k ^ 2 - (1 / 2) * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) := fun k ↦ by
    have htri : ‖s k‖ ≤ a k + ‖replicateVec (n := n) (gHat k)‖ := by
      calc ‖s k‖ = ‖(s k - replicateVec (gHat k)) + replicateVec (n := n) (gHat k)‖ := by
            rw [sub_add_cancel]
        _ ≤ a k + ‖replicateVec (n := n) (gHat k)‖ := norm_add_le _ _
    have hsq : ‖s k‖ ^ 2 ≤ 2 * a k ^ 2 + 2 * (n : ℝ) * ‖gHat k‖ ^ 2 := by
      have hrep : ‖replicateVec (n := n) (gHat k)‖ = Real.sqrt n * ‖gHat k‖ :=
        norm_replicateVec (gHat k)
      have h1 : ‖s k‖ ^ 2 ≤ (a k + Real.sqrt n * ‖gHat k‖) ^ 2 := by
        rw [← hrep]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (a k + Real.sqrt n * ‖gHat k‖) ^ 2 ≤
          2 * a k ^ 2 + 2 * (Real.sqrt n * ‖gHat k‖) ^ 2 := by
        nlinarith [sq_nonneg (a k - Real.sqrt n * ‖gHat k‖)]
      have h3 : (Real.sqrt n * ‖gHat k‖) ^ 2 = (n : ℝ) * ‖gHat k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hn_pos.le)
    have hdiv : (n : ℝ)⁻¹ * (2 * (n : ℝ) * ‖gHat k‖ ^ 2) = 2 * ‖gHat k‖ ^ 2 := by field_simp [hn]
    linarith
  have hsum_pt : -∑ k ∈ Finset.range (K + 1), ‖gHat k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * a k ^ 2 -
        (1 / 2) * ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hpt k
  linarith

/-- Auxiliary coefficient `B_ek` in the DPRGT telescoping sum. -/
noncomputable def dprgtBek (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) : ℝ :=
  2 * prob.L * ctx.secondDerivBound +
    3 * prob.L * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
      ctx.secondDerivBound) ^ 2 * ctx.γ ^ 2 +
    3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2

theorem dprgtBek_def (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) :
    dprgtBek ctx prob =
      2 * prob.L * ctx.secondDerivBound +
        3 * prob.L * (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst +
          ctx.secondDerivBound) ^ 2 * ctx.γ ^ 2 +
        3 * prob.L * ctx.secondDerivBound ^ 2 * ctx.γ ^ 2 := by
  rw [dprgtBek]

theorem dprgtBek_nonneg (ctx : CompactSubmanifoldContext (V := V) (M := M) I)
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) :
    0 ≤ dprgtBek ctx prob := by
  rw [dprgtBek_def]
  have hQ := ctx.projQuadConst_nonneg
  have hM := ctx.secondDerivBound_nonneg
  have hL := prob.L_nonneg
  positivity

private noncomputable def dprgtE0
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    (t : ℕ) (α : ℝ) (x₀ : PiLp 2 fun _ : Fin n ↦ V) : ℝ :=
  let C₂t := dprgtC2Tilde net t
  let D₀ := dprgtD0 net t
  let C₂ := dprgtC2 ctx prob n D₀ α
  let c0 := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
  let C₁t := (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * c0
  let C₃t := (2 / (1 - (net.secondLargestSV ^ t) ^ 2)) *
    ((n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ 0 -
      replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ 0)))‖ ^ 2)
  (prob.obj (ctx.projMean x₀) - prob.minObj) + ((C₂ + C₂) + dprgtBek ctx prob) * C₁t +
    (1 / 2) * (32 * C₁t * C₂t * prob.L ^ 2 + C₃t)

private lemma dprgt_direct_step_rewritten
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_L2 : α < 1 / prob.L ^ 2)
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) (k : ℕ) :
    let x := dprgtX prob net t α x₀
    let s := dprgtS prob net t α x₀
    let gHat : ℕ → V := fun j ↦ eucMean (prob.gradVec (x j))
    let xBar : ℕ → V := fun j ↦ ctx.projMean (x j)
    let c0 := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
    prob.obj (xBar (k + 1)) - prob.obj (xBar k) ≤
      -(α / 2) * ‖gHat k‖ ^ 2 +
        dprgtC1 ctx prob α * α ^ 2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) +
        dprgtC2 ctx prob n (dprgtD0 net t) α *
          ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
        dprgtC3 ctx prob (dprgtD0 net t) α *
          ((n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2) +
        dprgtBek ctx prob * (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0) := by
  have hd := dprgt_direct_descent prob net ht hL_pos ht_bound ht_s hα_pos hα_nbhd hx₀ k
  have hα_half : α / 2 ≤ α - prob.L ^ 2 / 2 * α ^ 2 := by
    have h1 : prob.L ^ 2 * α < 1 := (lt_div_iff₀' (sq_pos_of_pos hL_pos)).mp hα_L2
    nlinarith [hα_pos]
  have hg_le : -(α - prob.L ^ 2 / 2 * α ^ 2) *
      ‖eucMean (prob.gradVec (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
      -(α / 2) * ‖eucMean (prob.gradVec (dprgtX prob net t α x₀ k))‖ ^ 2 := by
    nlinarith [sq_nonneg ‖eucMean (prob.gradVec (dprgtX prob net t α x₀ k))‖]
  rw [← dprgtD0_def net t, ← dprgtBek_def ctx prob] at hd
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [TopologicalSpace H] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [CompactSpace M] [Nonempty M] in
private lemma dprgt_s_sum_alg
    {α L C₀t C₂t C1 C₂ C₁t C₃t B_ek S G obj0 minObj : ℝ}
    (hα_pos : 0 < α) (hα_lt_1 : α < 1)
    (hC₀t : 0 ≤ C₀t) (hC₂t : 0 ≤ C₂t) (hC₁t : 0 ≤ C₁t) (hC₃t : 0 ≤ C₃t)
    (hS_nn : 0 ≤ S)
    (hα_big : α < 1 / (4 * (C₂t * (128 * C₀t + 8) * L ^ 2 + 2 * (C1 + 4 * C₀t * (C₂ + C₂)))))
    (hpos_M : 0 < C₂t * (128 * C₀t + 8) * L ^ 2 + 2 * (C1 + 4 * C₀t * (C₂ + C₂)))
    (hdesc : minObj - obj0 ≤ (α / 2) * (-G) + (C1 + 4 * C₀t * (C₂ + C₂)) * α ^ 2 * S +
      ((C₂ + C₂) + B_ek) * C₁t)
    (htrack : -G ≤ (C₂t * (128 * C₀t + 8) * L ^ 2 * α ^ 2 - 1 / 2) * S +
      32 * C₁t * C₂t * L ^ 2 + C₃t) :
    S ≤ 8 * ((obj0 - minObj) + ((C₂ + C₂) + B_ek) * C₁t +
      (1 / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t)) / α := by
  let M_big : ℝ := C₂t * (128 * C₀t + 8) * L ^ 2 + 2 * (C1 + 4 * C₀t * (C₂ + C₂))
  have hM_alpha : M_big * α ≤ 1 / 4 := by
    have h1 := (lt_div_iff₀' (show 0 < 4 * M_big by positivity)).mp hα_big
    linarith
  have hcoeff_le : (C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2) +
      2 * (C1 + 4 * C₀t * (C₂ + C₂)) * α ≤ -(1 / 4 : ℝ) := by
    have heq : C₂t * (128 * C₀t + 8) * L ^ 2 * α +
        2 * (C1 + 4 * C₀t * (C₂ + C₂)) * α = M_big * α := by dsimp only [M_big]; ring
    linarith
  have hα_sq_le : α ^ 2 ≤ α := by
    calc α ^ 2 = α * α := sq α
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα_lt_1.le hα_pos.le
      _ = α := mul_one α
  have hlead : C₂t * (128 * C₀t + 8) * L ^ 2 * α ^ 2 - 1 / 2 ≤
      C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2 := by
    have hc : 0 ≤ C₂t * (128 * C₀t + 8) * L ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hα_sq_le hc]
  have hconst_tail : (α / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t) ≤
      (1 / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t) := by
    have hc : 0 ≤ 32 * C₁t * C₂t * L ^ 2 + C₃t := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hc
  have hcomb1 : (α / 2) * (-G) ≤
      (α / 2) * (C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2) * S +
        (1 / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t) := by
    have hg1 := mul_le_mul_of_nonneg_left htrack (show 0 ≤ α / 2 by positivity)
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlead (show 0 ≤ α / 2 by positivity)) hS_nn
    have h2 : (α / 2) * ((C₂t * (128 * C₀t + 8) * L ^ 2 * α ^ 2 - 1 / 2) * S +
          (32 * C₁t * C₂t * L ^ 2 + C₃t)) =
        (α / 2) * (C₂t * (128 * C₀t + 8) * L ^ 2 * α ^ 2 - 1 / 2) * S +
          (α / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t) := by ring
    linarith
  have hcomb2 : (α / 2) * (C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2) * S +
        (C1 + 4 * C₀t * (C₂ + C₂)) * α ^ 2 * S ≤ -((α / 2) * (1 / 4 : ℝ)) * S := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff_le (show 0 ≤ α / 2 by positivity)) hS_nn
    have h2 : (α / 2) * ((C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2) +
          2 * (C1 + 4 * C₀t * (C₂ + C₂)) * α) * S =
        (α / 2) * (C₂t * (128 * C₀t + 8) * L ^ 2 * α - 1 / 2) * S +
          (C1 + 4 * C₀t * (C₂ + C₂)) * α ^ 2 * S := by ring
    have h3 : (α / 2) * -(1 / 4 : ℝ) * S = -((α / 2) * (1 / 4 : ℝ)) * S := by ring
    linarith
  have hmain : (α / 2) * (1 / 4 : ℝ) * S ≤ (obj0 - minObj) + ((C₂ + C₂) + B_ek) * C₁t +
      (1 / 2) * (32 * C₁t * C₂t * L ^ 2 + C₃t) := by
    linarith
  exact (le_div_iff₀ hα_pos).mpr (by linarith)

private lemma dprgt_s_sum_le
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    0 ≤ dprgtE0 prob net t α x₀ ∧ ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤
        (8 * dprgtE0 prob net t α x₀) / α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hα_L2 : α < 1 / prob.L ^ 2 :=
    hα_step.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_lt_1 : α < 1 :=
    hα_step.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  let C₀t : ℝ := dprgtC0Tilde net t
  let C₂t : ℝ := dprgtC2Tilde net t
  let D₀ : ℝ := dprgtD0 net t
  let C1 : ℝ := dprgtC1 ctx prob α
  let C₂ : ℝ := dprgtC2 ctx prob n D₀ α
  let C3 : ℝ := dprgtC3 ctx prob D₀ α
  let B_ek : ℝ := dprgtBek ctx prob
  let c0 : ℝ := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
  let C₁t : ℝ := (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * c0
  let C₃t : ℝ := (2 / (1 - (net.secondLargestSV ^ t) ^ 2)) *
    ((n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ 0 -
      replicateVec (eucMean (prob.gradVec (dprgtX prob net t α x₀ 0)))‖ ^ 2)
  have hα_big : α < 1 / (4 * (C₂t * (128 * C₀t + 8) * prob.L ^ 2 +
      2 * (C1 + 4 * C₀t * (C₂ + C₂)))) :=
    hα_step.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ_nn : 0 ≤ 2 * net.secondLargestSV ^ t := by
    have := pow_nonneg net.secondLargestSV_nonneg t; linarith
  have hρ_lt : 2 * net.secondLargestSV ^ t < 1 := two_mul_sv_pow_lt_one net ht_s
  have hD₀_nn : 0 ≤ D₀ := dprgtD0_nonneg net t
  have hC₀t_nn : 0 ≤ C₀t := dprgtC0Tilde_nonneg net t
  have hC₂t_nn : 0 ≤ C₂t := dprgtC2Tilde_nonneg net t
  have hC1_nn : 0 ≤ C1 := dprgtC1_nonneg ctx prob α
  have hC2_nn : 0 ≤ C₂ := dprgtC2_nonneg ctx prob n hD₀_nn α
  have hC3_nn : 0 ≤ C3 := dprgtC3_nonneg ctx prob hD₀_nn α
  have hC3_le_C2 : C3 ≤ C₂ := by
    dsimp only [C3, C₂]; rw [dprgtC3_def, dprgtC2_def]
    have h1 : 0 ≤ 4 * prob.L * ctx.projQuadConst + 4 * prob.L := by
      have hQ := ctx.projQuadConst_nonneg; positivity
    have hsub : ctx.secondDerivBound ^ 2 ≤
        (8 * ctx.projQuadConst + Real.sqrt n * ctx.tangentLipConst + ctx.secondDerivBound) ^ 2 := by
      have hQ := ctx.projQuadConst_nonneg
      have hL2 := ctx.tangentLipConst_nonneg
      have hM := ctx.secondDerivBound_nonneg
      exact pow_le_pow_left₀ hM (by linarith [mul_nonneg (Real.sqrt_nonneg n) hL2]) 2
    have h2 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 4 * D₀ * prob.L ^ 3 * α ^ 2 by positivity)
    linarith
  have hc0_nn : 0 ≤ c0 := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hC₁t_nn : 0 ≤ C₁t := by
    have hpos : 0 < 1 - (2 * net.secondLargestSV ^ t) ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg (by norm_num) hpos.le) hc0_nn
  have hC₃t_nn : 0 ≤ C₃t := by
    have hσ_nn : 0 ≤ net.secondLargestSV ^ t := pow_nonneg net.secondLargestSV_nonneg t
    have hσ_lt : net.secondLargestSV ^ t < 1 := by linarith
    have hpos : 0 < 1 - (net.secondLargestSV ^ t) ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg (by norm_num) hpos.le)
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _))
  have hB_ek_nn : 0 ≤ B_ek := dprgtBek_nonneg ctx prob
  have hE₀_eq : dprgtE0 prob net t α x₀ =
      (prob.obj (ctx.projMean x₀) - prob.minObj) + ((C₂ + C₂) + B_ek) * C₁t +
        (1 / 2) * (32 * C₁t * C₂t * prob.L ^ 2 + C₃t) := by
    rw [dprgtE0]
  have hE₀_nn : 0 ≤ dprgtE0 prob net t α x₀ := by
    have hmin := prob.minObj_le (ctx.projMean_mem_manifoldSet x₀)
    have h1 : 0 ≤ prob.obj (ctx.projMean x₀) - prob.minObj := sub_nonneg.mpr hmin
    have h2 : 0 ≤ ((C₂ + C₂) + B_ek) * C₁t := mul_nonneg (by linarith) hC₁t_nn
    have h3 : 0 ≤ (1 / 2 : ℝ) * (32 * C₁t * C₂t * prob.L ^ 2 + C₃t) := by
      have hL := hL_pos.le; positivity
    rw [hE₀_eq]; linarith
  refine ⟨hE₀_nn, fun K ↦ ?_⟩
  let x := dprgtX prob net t α x₀
  let s := dprgtS prob net t α x₀
  let gHat : ℕ → V := fun k ↦ eucMean (prob.gradVec (x k))
  let xBar : ℕ → V := fun k ↦ ctx.projMean (x k)
  let S : ℝ := ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2
  let G : ℝ := ∑ k ∈ Finset.range (K + 1), ‖gHat k‖ ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hstep_k : ∀ k : ℕ,
      prob.obj (xBar (k + 1)) - prob.obj (xBar k) ≤
        -(α / 2) * ‖gHat k‖ ^ 2 + C1 * α ^ 2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) +
          C₂ * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
          C3 * ((n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2) +
          B_ek * (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0) := fun k ↦
    dprgt_direct_step_rewritten prob net ht hL_pos ht_bound ht_s hα_pos hα_nbhd hα_L2 hx₀ k
  have htel : prob.obj (xBar (K + 1)) - prob.obj (xBar 0) =
      ∑ k ∈ Finset.range (K + 1), (prob.obj (xBar (k + 1)) - prob.obj (xBar k)) :=
    (Finset.sum_range_sub (fun k ↦ prob.obj (xBar k)) (K + 1)).symm
  have hsum_k : prob.obj (xBar (K + 1)) - prob.obj (xBar 0) ≤
      -(α / 2) * G + C1 * α ^ 2 * S +
        C₂ * ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 +
        C3 * ∑ k ∈ Finset.range (K + 1),
          (n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2 +
        B_ek * ∑ k ∈ Finset.range (K + 1), (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0) := by
    rw [htel]
    calc ∑ k ∈ Finset.range (K + 1), (prob.obj (xBar (k + 1)) - prob.obj (xBar k))
        ≤ ∑ k ∈ Finset.range (K + 1),
            (-(α / 2) * ‖gHat k‖ ^ 2 + C1 * α ^ 2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) +
              C₂ * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
              C3 * ((n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2) +
              B_ek * (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_k k
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib]
          congr 1
          · congr 1
            · congr 1
              · congr 1 <;> rw [Finset.mul_sum]
              · rw [Finset.mul_sum]
            · rw [Finset.mul_sum]
          · rw [Finset.mul_sum]
  have hx_le1 : ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 2), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 := by
    have hs := Finset.sum_range_succ
      (fun k ↦ (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) (K + 1)
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ‖x (K + 1) - replicateVec (xBar (K + 1))‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    linarith
  have hx_le2 :
      ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2 ≤
      ∑ k ∈ Finset.range (K + 2), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 := by
    have hs' := Finset.sum_range_succ'
      (fun k ↦ (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) (K + 1)
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ‖x 0 - replicateVec (xBar 0)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    linarith
  have hcons_k1 := dprgt_consensus_sum_le prob net ht ht_bound ht_s hα_pos hα_nbhd hx₀ (K + 1)
  have hsum_nn_x : 0 ≤ ∑ k ∈ Finset.range (K + 2),
      (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
  have hx_comb : C₂ * ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 +
        C3 * ∑ k ∈ Finset.range (K + 1),
          (n : ℝ)⁻¹ * ‖x (k + 1) - replicateVec (xBar (k + 1))‖ ^ 2 ≤
      (C₂ + C₂) * (4 * C₀t * α ^ 2 * S + C₁t) := by
    have h1 := mul_le_mul_of_nonneg_left hx_le1 hC2_nn
    have h2 := (mul_le_mul_of_nonneg_left hx_le2 hC3_nn).trans
      (mul_le_mul_of_nonneg_right hC3_le_C2 hsum_nn_x)
    have h3 : (C₂ + C₂) * ∑ k ∈ Finset.range (K + 2),
        (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 ≤
        (C₂ + C₂) * (4 * C₀t * α ^ 2 * S + C₁t) :=
      mul_le_mul_of_nonneg_left hcons_k1 (by linarith)
    linarith
  have hek_sum : ∑ k ∈ Finset.range (K + 1), (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0) ≤
      C₁t := by
    have hr2_nn : 0 ≤ (2 * net.secondLargestSV ^ t) ^ 2 := sq_nonneg _
    have hr2_lt : (2 * net.secondLargestSV ^ t) ^ 2 < 1 := by nlinarith
    have hgeom := sum_pow_range_le hr2_nn hr2_lt (K + 1)
    have heq : ∑ k ∈ Finset.range (K + 1), (2 * (2 * net.secondLargestSV ^ t) ^ (2 * k) * c0) =
        (2 * c0) * ∑ k ∈ Finset.range (K + 1), ((2 * net.secondLargestSV ^ t) ^ 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, mul_comm 2 k]; ring
    rw [heq]
    calc (2 * c0) * ∑ k ∈ Finset.range (K + 1), ((2 * net.secondLargestSV ^ t) ^ 2) ^ k
        ≤ (2 * c0) * (1 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C₁t := by dsimp only [C₁t]; ring
  have hek_mul := mul_le_mul_of_nonneg_left hek_sum hB_ek_nn
  have hmin_le : prob.minObj ≤ prob.obj (xBar (K + 1)) :=
    prob.minObj_le (ctx.projMean_mem_manifoldSet (x (K + 1)))
  have hx0_eq : xBar 0 = ctx.projMean x₀ := by dsimp only [xBar, x]; rw [dprgtX_zero]
  have hdesc : prob.minObj - prob.obj (ctx.projMean x₀) ≤
      (α / 2) * (-G) + (C1 + 4 * C₀t * (C₂ + C₂)) * α ^ 2 * S +
        ((C₂ + C₂) + B_ek) * C₁t := by
    have hmin_sub : prob.minObj - prob.obj (ctx.projMean x₀) ≤
        prob.obj (xBar (K + 1)) - prob.obj (xBar 0) := by
      rw [hx0_eq]; linarith [hmin_le]
    have hcomb_all : prob.obj (xBar (K + 1)) - prob.obj (xBar 0) ≤
        -(α / 2) * G + C1 * α ^ 2 * S +
          (C₂ + C₂) * (4 * C₀t * α ^ 2 * S + C₁t) + B_ek * C₁t := by
      linarith [hsum_k, hx_comb, hek_mul]
    have hrhs_eq : -(α / 2) * G + C1 * α ^ 2 * S +
          (C₂ + C₂) * (4 * C₀t * α ^ 2 * S + C₁t) + B_ek * C₁t =
        (α / 2) * (-G) + (C1 + 4 * C₀t * (C₂ + C₂)) * α ^ 2 * S +
          ((C₂ + C₂) + B_ek) * C₁t := by
      ring
    exact (hmin_sub.trans hcomb_all).trans_eq hrhs_eq
  have htrack : -G ≤ (C₂t * (128 * C₀t + 8) * prob.L ^ 2 * α ^ 2 - 1 / 2) * S +
      32 * C₁t * C₂t * prob.L ^ 2 + C₃t :=
    dprgt_grad_tracking_link prob net ht ht_bound ht_s hα_pos hα_nbhd hx₀ K
  have hpos_M : 0 < C₂t * (128 * C₀t + 8) * prob.L ^ 2 + 2 * (C1 + 4 * C₀t * (C₂ + C₂)) := by
    have hC1_pos : 0 < C1 := by
      dsimp only [C1]; rw [dprgtC1_def]
      have hQ := ctx.projQuadConst_nonneg
      have h1 : 0 ≤ 192 * ctx.projQuadConst ^ 2 * α ^ 2 * prob.L ^ 3 := by positivity
      have h2 : 0 < (2 * ctx.projQuadConst + 3) * prob.L := mul_pos (by linarith) hL_pos
      linarith
    have h3 : 0 ≤ C₂t * (128 * C₀t + 8) * prob.L ^ 2 := by positivity
    have h4 : 0 ≤ 4 * C₀t * (C₂ + C₂) := by positivity
    linarith
  have hfin := dprgt_s_sum_alg hα_pos hα_lt_1 hC₀t_nn hC₂t_nn hC₁t_nn hC₃t_nn hS_nn
    hα_big hpos_M hdesc htrack
  rw [hE₀_eq]
  exact hfin

private lemma dprgt_sum_bounds_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∃ M_s M_c M_g : ℝ, 0 ≤ M_s ∧ 0 ≤ M_c ∧ 0 ≤ M_g ∧ ∀ K : ℕ,
      (∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / α) ∧
      (∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c) ∧
      (∑ k ∈ Finset.range (K + 1),
        ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_g / α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hα_lt_1 : α < 1 :=
    hα_step.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hE₀_nn, hs_sum_le⟩ :=
    dprgt_s_sum_le prob net ht hL_pos ht_bound ht_s hα_pos hα_nbhd hα_step hx₀
  set C₀t : ℝ := dprgtC0Tilde net t
  set c0 : ℝ := (n : ℝ)⁻¹ * ‖x₀ - replicateVec (ctx.projMean x₀)‖ ^ 2
  set C₁t : ℝ := (2 / (1 - (2 * net.secondLargestSV ^ t) ^ 2)) * c0
  set E₀ : ℝ := dprgtE0 prob net t α x₀
  have hC₀t_nn : 0 ≤ C₀t := dprgtC0Tilde_nonneg net t
  have hC₁t_nn : 0 ≤ C₁t := by
    have hρ_nn : 0 ≤ 2 * net.secondLargestSV ^ t := by
      have := pow_nonneg net.secondLargestSV_nonneg t; linarith
    have hρ_lt : 2 * net.secondLargestSV ^ t < 1 := two_mul_sv_pow_lt_one net ht_s
    have hpos : 0 < 1 - (2 * net.secondLargestSV ^ t) ^ 2 := by nlinarith
    have hc0_nn : 0 ≤ c0 := mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    exact mul_nonneg (div_nonneg (by norm_num) hpos.le) hc0_nn
  set M_s : ℝ := 8 * E₀
  set M_c : ℝ := 4 * C₀t * α * M_s + C₁t
  set M_g : ℝ := 2 * prob.L ^ 2 * M_c + 2 * M_s
  have hM_s_nn : 0 ≤ M_s := by positivity
  have hM_c_nn : 0 ≤ M_c := by positivity
  have hM_g_nn : 0 ≤ M_g := by positivity
  have hc_sum_le : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1),
      (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c := fun K ↦ by
    have hc1 := dprgt_consensus_sum_le prob net ht ht_bound ht_s hα_pos hα_nbhd hx₀ K
    have hpre : ∑ k ∈ Finset.range K, (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 := by
      rw [Finset.sum_range_succ]
      linarith [mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg ‖dprgtS prob net t α x₀ K‖)]
    have hm := mul_le_mul_of_nonneg_left (hpre.trans (hs_sum_le K))
      (show 0 ≤ 4 * C₀t * α ^ 2 by positivity)
    have hid : 4 * C₀t * α ^ 2 * (M_s / α) = 4 * C₀t * α * M_s := by field_simp [hα_pos.ne']
    linarith
  refine ⟨M_s, M_c, M_g, hM_s_nn, hM_c_nn, hM_g_nn, fun K ↦ ⟨hs_sum_le K, hc_sum_le K, ?_⟩⟩
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα_pos.le hα_nbhd hx₀
  let x := dprgtX prob net t α x₀
  let s := dprgtS prob net t α x₀
  let gHat : ℕ → V := fun k ↦ eucMean (prob.gradVec (x k))
  let xBar : ℕ → V := fun k ↦ ctx.projMean (x k)
  have hpt : ∀ k : ℕ, ‖prob.avgRiemGrad (xBar k)‖ ^ 2 ≤
      2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
        2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2) := fun k ↦ by
    have hxk_mem : ∀ i, x k i ∈ ctx.manifoldSet := (ctx.mem_neighborhood_iff.mp (hinv k).1).1
    have htri : ‖prob.avgRiemGrad (xBar k)‖ ≤
        ‖prob.avgRiemGrad (xBar k) - gHat k‖ + ‖gHat k‖ := by
      simpa [sub_add_cancel] using norm_add_le (prob.avgRiemGrad (xBar k) - gHat k) (gHat k)
    have hsq : ‖prob.avgRiemGrad (xBar k)‖ ^ 2 ≤
        2 * ‖prob.avgRiemGrad (xBar k) - gHat k‖ ^ 2 + 2 * ‖gHat k‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖prob.avgRiemGrad (xBar k) - gHat k‖ - ‖gHat k‖)]
    have hd := norm_avgRiemGrad_sub_gHat_sq_le' prob hxk_mem
    have hg := norm_gHat_sq_le_avg_s' (eucMean_dprgtS prob net t α x₀ k)
    linarith
  have hsum_g : ∑ k ∈ Finset.range (K + 1), ‖prob.avgRiemGrad (xBar k)‖ ^ 2 ≤
      2 * prob.L ^ 2 * M_c + 2 * (M_s / α) := by
    calc ∑ k ∈ Finset.range (K + 1), ‖prob.avgRiemGrad (xBar k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range (K + 1),
            (2 * prob.L ^ 2 * ((n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2) +
              2 * ((n : ℝ)⁻¹ * ‖s k‖ ^ 2)) := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = 2 * prob.L ^ 2 * ∑ k ∈ Finset.range (K + 1),
            (n : ℝ)⁻¹ * ‖x k - replicateVec (xBar k)‖ ^ 2 +
          2 * ∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖s k‖ ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> rw [Finset.mul_sum]
      _ ≤ 2 * prob.L ^ 2 * M_c + 2 * (M_s / α) :=
          add_le_add (mul_le_mul_of_nonneg_left (hc_sum_le K) (by positivity))
            (mul_le_mul_of_nonneg_left (hs_sum_le K) zero_le_two)
  have hMc_div : M_c ≤ M_c / α := (le_div_iff₀ hα_pos).mpr (by nlinarith)
  have hid : 2 * prob.L ^ 2 * (M_c / α) + 2 * (M_s / α) = M_g / α := by
    dsimp only [M_g]; ring
  linarith [mul_le_mul_of_nonneg_left hMc_div (show 0 ≤ 2 * prob.L ^ 2 by positivity)]

/-! ### 3. Main DPRGT Convergence Theorems (`Theorem \label{thm:dprgt}`) -/

/-- Complexity bounds for DPRGT under explicit mixing and step-size conditions
(`Theorem \label{thm:dprgt}`). -/
theorem dprgt_convergence_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    (∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
      (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / (α * ((K : ℝ) + 1)) ∧
      (1 ≤ K → (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / (α * (K : ℝ)))) ∧
    (∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ K : ℕ, ∃ k ≤ K,
      (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c / ((K : ℝ) + 1) ∧
      (1 ≤ K → (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c / (K : ℝ))) ∧
    (∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ K : ℕ, ∃ k ≤ K,
      ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        M_g / (α * ((K : ℝ) + 1)) ∧
      (1 ≤ K → ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        M_g / (α * (K : ℝ)))) := by
  obtain ⟨M_s, M_c, M_g, hMs, hMc, hMg, hsums⟩ :=
    dprgt_sum_bounds_of_bound prob net ht hL_pos ht_bound ht_s hα_pos hα_nbhd hα_step hx₀
  refine ⟨⟨M_s, hMs, fun K ↦ ?_⟩, ⟨M_c, hMc, fun K ↦ ?_⟩, ⟨M_g, hMg, fun K ↦ ?_⟩⟩
  · obtain ⟨k, hk, hle⟩ := exists_le_div_succ K (hsums K).1
    have hle' : (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / (α * ((K : ℝ) + 1)) := by
      simpa [div_div] using hle
    refine ⟨k, hk, hle', fun hK ↦ hle'.trans (div_le_div_of_nonneg_left hMs ?_ ?_)⟩
    · have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      exact mul_pos hα_pos hK0
    · nlinarith [hα_pos]
  · obtain ⟨k, hk, hle⟩ := exists_le_div_succ K (hsums K).2.1
    refine ⟨k, hk, hle, fun hK ↦ hle.trans (div_le_div_of_nonneg_left hMc ?_ ?_)⟩
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    · linarith
  · obtain ⟨k, hk, hle⟩ := exists_le_div_succ K (hsums K).2.2
    have hle' : ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        M_g / (α * ((K : ℝ) + 1)) := by
      simpa [div_div] using hle
    refine ⟨k, hk, hle', fun hK ↦ hle'.trans (div_le_div_of_nonneg_left hMg ?_ ?_)⟩
    · have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      exact mul_pos hα_pos hK0
    · nlinarith [hα_pos]

private lemma dprgt_mixing_of_log
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (net : DoublyStochasticNetwork n)
    {t : ℕ} (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    (ht_log :
      max (Real.logb net.secondLargestSV (1 / (4 * Real.sqrt n)))
        (Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))) ≤ (t : ℝ)) :
    Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24 ∧
      Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4 := by
  have hn_pos : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hc1 : 0 < 1 / (4 * Real.sqrt n) := by positivity
  have hc2 : 0 < ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    div_pos ctx.γ_pos (mul_pos (mul_pos (by norm_num) hn_pos) hdiam)
  have hpow1 : net.secondLargestSV ^ t ≤ 1 / (4 * Real.sqrt n) :=
    net.logb_le_imp_pow_le hσ hc1 ((le_max_left _ _).trans ht_log)
  have hpow2 : net.secondLargestSV ^ t ≤ ctx.γ / (24 * Real.sqrt n * ctx.diam) :=
    net.logb_le_imp_pow_le hσ hc2 ((le_max_right _ _).trans ht_log)
  refine ⟨?_, ?_⟩
  · calc Real.sqrt n * net.secondLargestSV ^ t * ctx.diam
        ≤ Real.sqrt n * (ctx.γ / (24 * Real.sqrt n * ctx.diam)) * ctx.diam := by gcongr
      _ = ctx.γ / 24 := by field_simp [hn_pos.ne', hdiam.ne']
  · calc Real.sqrt n * net.secondLargestSV ^ t
        ≤ Real.sqrt n * (1 / (4 * Real.sqrt n)) := by gcongr
      _ = 1 / 4 := by field_simp [hn_pos.ne']

/-- Logarithmic-threshold version of `dprgt_convergence_of_bound`
(`Theorem \label{thm:dprgt}`). -/
theorem dprgt_convergence
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    (ht_log :
      max (Real.logb net.secondLargestSV (1 / (4 * Real.sqrt n)))
        (Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))) ≤ (t : ℝ))
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    (∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ K : ℕ, ∃ k ≤ K,
      (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / (α * ((K : ℝ) + 1)) ∧
      (1 ≤ K → (n : ℝ)⁻¹ * ‖dprgtS prob net t α x₀ k‖ ^ 2 ≤ M_s / (α * (K : ℝ)))) ∧
    (∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ K : ℕ, ∃ k ≤ K,
      (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c / ((K : ℝ) + 1) ∧
      (1 ≤ K → (n : ℝ)⁻¹ * ‖dprgtX prob net t α x₀ k -
        replicateVec (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤ M_c / (K : ℝ))) ∧
    (∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ K : ℕ, ∃ k ≤ K,
      ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        M_g / (α * ((K : ℝ) + 1)) ∧
      (1 ≤ K → ‖prob.avgRiemGrad (ctx.projMean (dprgtX prob net t α x₀ k))‖ ^ 2 ≤
        M_g / (α * (K : ℝ)))) := by
  have hm := dprgt_mixing_of_log net hσ hdiam ht_log
  exact dprgt_convergence_of_bound prob net ht hL_pos hm.1 hm.2 hα_pos hα_nbhd hα_step hx₀

/-- Joint `IsEpsStationary` convergence rate `O(1 / (α * (K + 1)))` for DPRGT under explicit
mixing bounds (`Theorem \label{thm:dprgt}`). -/
theorem dprgt_isEpsStationary_of_bound
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (ht_bound : Real.sqrt n * net.secondLargestSV ^ t * ctx.diam ≤ ctx.γ / 24)
    (ht_s : Real.sqrt n * net.secondLargestSV ^ t ≤ 1 / 4)
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∃ M_stat : ℝ, 0 ≤ M_stat ∧ ∀ K : ℕ, ∃ k ≤ K,
      prob.IsEpsStationary (M_stat / (α * ((K : ℝ) + 1))) (dprgtX prob net t α x₀ k) := by
  have hα_lt_1 : α < 1 :=
    hα_step.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨_, M_c, M_g, _, hMc, hMg, hsums⟩ :=
    dprgt_sum_bounds_of_bound prob net ht hL_pos ht_bound ht_s hα_pos hα_nbhd hα_step hx₀
  have hinv := dprgt_stay_and_tracker_bound_of_bound prob net ht ht_bound ht_s hα_pos.le hα_nbhd hx₀
  let x := dprgtX prob net t α x₀
  let M_stat : ℝ := M_c + M_g
  refine ⟨M_stat, by positivity, fun K ↦ ?_⟩
  let w : ℕ → ℝ := fun k ↦
    (n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2 +
      ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2
  have hsum_w : ∑ k ∈ Finset.range (K + 1), w k ≤ M_stat / α := by
    have h1 := (hsums K).2.1
    have h2 := (hsums K).2.2
    have hMc_div : M_c ≤ M_c / α := (le_div_iff₀ hα_pos).mpr (by nlinarith)
    have hsum_eq : ∑ k ∈ Finset.range (K + 1), w k =
        (∑ k ∈ Finset.range (K + 1), (n : ℝ)⁻¹ * ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2) +
          (∑ k ∈ Finset.range (K + 1), ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2) :=
      Finset.sum_add_distrib
    have hdiv : M_c / α + M_g / α = M_stat / α := by dsimp only [M_stat]; ring
    linarith
  obtain ⟨k, hk, hwk⟩ := exists_le_div_succ K hsum_w
  have hw_le : w k ≤ M_stat / (α * ((K : ℝ) + 1)) := by simpa [div_div] using hwk
  have hnorm_sum : ∑ i : Fin n, ‖x k i - ctx.projMean (x k)‖ ^ 2 =
      ‖x k - replicateVec (ctx.projMean (x k))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, replicateVec_apply]
  have hcons_k : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x k i - ctx.projMean (x k)‖ ^ 2 ≤
      M_stat / (α * ((K : ℝ) + 1)) := by
    rw [hnorm_sum]
    exact (le_add_of_nonneg_right (sq_nonneg ‖prob.avgRiemGrad (ctx.projMean (x k))‖)).trans hw_le
  have hgrad_k : ‖prob.avgRiemGrad (ctx.projMean (x k))‖ ^ 2 ≤ M_stat / (α * ((K : ℝ) + 1)) :=
    (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (sq_nonneg _))).trans hw_le
  exact ⟨k, hk, prob.isEpsStationary_of_projMean
    ((ctx.mem_neighborhood_iff.mp (hinv k).1).1) hcons_k hgrad_k⟩

/-- Logarithmic-threshold version of `dprgt_isEpsStationary_of_bound`
(`Theorem \label{thm:dprgt}`). -/
theorem dprgt_isEpsStationary
    {ctx : CompactSubmanifoldContext (V := V) (M := M) I}
    {n : ℕ} [NeZero n] (prob : SmoothDecentralizedProblem ctx n) (net : DoublyStochasticNetwork n)
    {t : ℕ} (ht : 1 ≤ t) (hL_pos : 0 < prob.L)
    (hσ : 0 < net.secondLargestSV) (hdiam : 0 < ctx.diam)
    (ht_log :
      max (Real.logb net.secondLargestSV (1 / (4 * Real.sqrt n)))
        (Real.logb net.secondLargestSV (ctx.γ / (24 * Real.sqrt n * ctx.diam))) ≤ (t : ℝ))
    {α : ℝ} (hα_pos : 0 < α) (hα_nbhd : α < ctx.γ / (96 * prob.L))
    (hα_step : α < min (ctx.γ / (32 * prob.L)) (min (1 / (24 * prob.L)) (min (1 / prob.L ^ 2)
      (min 1 (1 / (4 * (dprgtC2Tilde net t * (128 * dprgtC0Tilde net t + 8) * prob.L ^ 2 +
        2 * (dprgtC1 ctx prob α + 4 * dprgtC0Tilde net t *
          (dprgtC2 ctx prob n (dprgtD0 net t) α +
            dprgtC2 ctx prob n (dprgtD0 net t) α)))))))))
    {x₀ : PiLp 2 fun _ : Fin n ↦ V} (hx₀ : x₀ ∈ ctx.neighborhood) :
    ∃ M_stat : ℝ, 0 ≤ M_stat ∧ ∀ K : ℕ, ∃ k ≤ K,
      prob.IsEpsStationary (M_stat / (α * ((K : ℝ) + 1))) (dprgtX prob net t α x₀ k) := by
  have hm := dprgt_mixing_of_log net hσ hdiam ht_log
  exact dprgt_isEpsStationary_of_bound prob net ht hL_pos hm.1 hm.2 hα_pos hα_nbhd hα_step hx₀

end DPRGTConvergence

end Papers.arxiv_2304_08241

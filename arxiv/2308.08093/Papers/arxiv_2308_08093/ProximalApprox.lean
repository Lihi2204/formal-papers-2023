module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.ProxRegularProps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hilbert-Space Borwein–Preiss Principle and Approximate Projections

This module proves the approximate-projection results from Section 2 of Juan Guillermo Garrido
and Emilio Vilches, *"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping
Processes"* (`arXiv:2308.08093`):

- A self-contained Hilbert-space Borwein–Preiss variational principle for approximate projections.
- Lemma 1 (`lemma1_proximal_approx`): approximate proximal normal approximation for points in
  `proj_S^ε(x)`.
- Proposition 2 (`prop2a_approxProj_tendsto`, `prop2b_approxProj_ineq`): convergence of approximate
  projections and the quantitative hypomonotonicity estimate on `γρ`-enlargements.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Hilbert-space Borwein–Preiss variational principle and Lemma 1 -/

private lemma borwein_preiss_approxProj [CompleteSpace H] {S : Set H} (hS : IsClosed S)
    {x z : H} {ε : ℝ} (hε : 0 < ε) (hz : z ∈ approxProjSet S ε x) :
    ∃ v ∈ approxProjSet S ε x, ‖z - v‖ < 2 * Real.sqrt ε ∧
      ∃ w ∈ Optimization.proximalNormalCone S v, ‖(x - v) - w‖ ≤ Real.sqrt ε := by
  obtain ⟨hzS, hz_lt⟩ := mem_approxProjSet_iff.mp hz
  have hd_le_z : Metric.infDist x S ≤ ‖x - z‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzS
  let δ₀ : ℝ := ‖x - z‖ ^ 2 - Metric.infDist x S ^ 2
  have hδ₀_nn : 0 ≤ δ₀ := by
    dsimp only [δ₀]; nlinarith [Metric.infDist_nonneg (x := x) (s := S)]
  have hδ₀_lt : δ₀ < ε := by dsimp only [δ₀]; linarith
  let q : ℝ := (ε - δ₀) / (2 * ε)
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hδ₀_lt_1q : δ₀ < (1 - q) * ε := by
    have : (1 - q) * ε = (ε + δ₀) / 2 := by dsimp only [q]; field_simp [hε.ne']; ring
    linarith
  let μ : ℕ → ℝ := fun n ↦ (1 - q) * q ^ n
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ mul_pos h1q_pos (pow_pos hq_pos n)
  have hμ_sum : HasSum μ 1 := by
    have hg := hasSum_geometric_of_lt_one hq_pos.le hq_lt1
    have hmul := hg.mul_left (1 - q)
    rwa [mul_inv_cancel₀ h1q_pos.ne'] at hmul
  let α : ℝ := 1 / 4
  have hα_pos : 0 < α := by norm_num
  have hdiv_lt : δ₀ / (1 - q) < ε := (div_lt_iff₀ h1q_pos).mpr (by linarith)
  let Δ : ℝ := 2 * Real.sqrt ε - 2 * Real.sqrt (δ₀ / (1 - q))
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hlt := Real.sqrt_lt_sqrt (div_nonneg hδ₀_nn h1q_pos.le) hdiv_lt
    linarith
  let s : ℕ → ℝ := fun n ↦ (Δ / 4) * (1 / 2 : ℝ) ^ n
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  let r : ℕ → ℝ := fun n ↦ α * μ n * (s (n - 1)) ^ 2
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    dsimp only [r]; exact mul_pos (mul_pos hα_pos (hμ_pos n)) (sq_pos_of_pos (hs_pos _))
  -- Build finite prefixes of length n + 1 recursively.
  let stepFn : (n : ℕ) → (p : Fin (n + 1) → H) → (∀ i, p i ∈ S) →
      {y : H // y ∈ S ∧
        let ψ := fun u : H ↦ ‖x - u‖ ^ 2 + α * ∑ i : Fin (n + 1), μ i * ‖u - p i‖ ^ 2
        ψ y ≤ sInf (ψ '' S) + r (n + 1) ∧ ψ y ≤ ψ (p (Fin.last n))} := by
    intro n p hp
    let ψ := fun u : H ↦ ‖x - u‖ ^ 2 + α * ∑ i : Fin (n + 1), μ i * ‖u - p i‖ ^ 2
    have hne_im : (ψ '' S).Nonempty := ⟨ψ (p (Fin.last n)), p (Fin.last n), hp (Fin.last n), rfl⟩
    have hbdd : BddBelow (ψ '' S) := ⟨0, by
      rintro _ ⟨u, -, rfl⟩
      dsimp only [ψ]
      have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), μ i * ‖u - p i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_pos i).le (sq_nonneg _)
      positivity⟩
    have hex : ∃ y ∈ S, ψ y ≤ sInf (ψ '' S) + r (n + 1) ∧ ψ y ≤ ψ (p (Fin.last n)) := by
      by_cases hle : ψ (p (Fin.last n)) ≤ sInf (ψ '' S) + r (n + 1)
      · exact ⟨p (Fin.last n), hp (Fin.last n), hle, le_rfl⟩
      · push Not at hle
        have hlt : sInf (ψ '' S) < sInf (ψ '' S) + r (n + 1) := by linarith [hr_pos (n + 1)]
        obtain ⟨_, ⟨y, hyS, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne_im hlt
        exact ⟨y, hyS, hy_lt.le, (hy_lt.trans hle).le⟩
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let pref : (n : ℕ) → {p : Fin (n + 1) → H // ∀ i, p i ∈ S} :=
    Nat.rec ⟨fun _ ↦ z, fun _ ↦ hzS⟩ fun n prev ↦
      let nxt := stepFn n prev.1 prev.2
      ⟨Fin.snoc prev.1 nxt.1, Fin.lastCases (by simpa [Fin.snoc_last] using nxt.2.1) (fun i ↦ by
        simpa [Fin.snoc_castSucc] using prev.2 i)⟩
  let v : ℕ → H := fun n ↦ (pref n).1 (Fin.last n)
  have hpref_eq : ∀ n (i : Fin (n + 1)), (pref n).1 i = v i.1 := by
    intro n
    induction n with
    | zero =>
      intro i
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      subst hi; rfl
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rfl
      · change (Fin.snoc (α := fun _ ↦ H) (pref n).1 (stepFn n (pref n).1 (pref n).2).1
          j.castSucc) = v j.1
        rw [Fin.snoc_castSucc]
        exact ih j
  have hv0 : v 0 = z := rfl
  have hvS : ∀ n, v n ∈ S := fun n ↦ (pref n).2 (Fin.last n)
  let Φ : ℕ → H → ℝ := fun n u ↦ ‖x - u‖ ^ 2 + α * ∑ i ∈ Finset.range n, μ i * ‖u - v i‖ ^ 2
  have hΦ_eq_fin : ∀ n u, Φ (n + 1) u =
      ‖x - u‖ ^ 2 + α * ∑ i : Fin (n + 1), μ i * ‖u - (pref n).1 i‖ ^ 2 := by
    intro n u
    dsimp only [Φ]
    congr 2
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ μ i * ‖u - v i‖ ^ 2) (n + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpref_eq n i]
  have hΦ_succ : ∀ n u, Φ (n + 1) u = Φ n u + α * μ n * ‖u - v n‖ ^ 2 := by
    intro n u
    dsimp only [Φ]
    rw [Finset.sum_range_succ]; ring
  have hΦ_succ_self : ∀ n, Φ (n + 1) (v n) = Φ n (v n) := by
    intro n; rw [hΦ_succ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hΦ_step : ∀ n, Φ (n + 1) (v (n + 1)) ≤ sInf (Φ (n + 1) '' S) + r (n + 1) ∧
      Φ (n + 1) (v (n + 1)) ≤ Φ n (v n) := by
    intro n
    have hfun : (fun u ↦ ‖x - u‖ ^ 2 + α * ∑ i : Fin (n + 1), μ i * ‖u - (pref n).1 i‖ ^ 2) =
        Φ (n + 1) := by ext u; exact (hΦ_eq_fin n u).symm
    have hvn1 : v (n + 1) = (stepFn n (pref n).1 (pref n).2).1 := by
      change Fin.snoc (α := fun _ ↦ H) (pref n).1 (stepFn n (pref n).1 (pref n).2).1
        (Fin.last (n + 1)) = _
      exact Fin.snoc_last _ _
    have hspec1 := (stepFn n (pref n).1 (pref n).2).2.2.1
    have hspec2 := (stepFn n (pref n).1 (pref n).2).2.2.2
    dsimp only at hspec1 hspec2
    rw [← hvn1] at hspec1 hspec2
    have hlast : (pref n).1 (Fin.last n) = v n := rfl
    rw [hlast] at hspec2
    refine ⟨?_, ?_⟩
    · rwa [← hfun]
    · rw [← hΦ_succ_self n, ← hfun]
      exact hspec2
  have hΦ_anti : ∀ {n m}, n ≤ m → Φ m (v m) ≤ Φ n (v n) := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | @step m _ ih => exact (hΦ_step m).2.trans ih
  have hΦ_bdd : ∀ n, BddBelow (Φ n '' S) := by
    intro n
    refine ⟨0, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    dsimp only [Φ]
    have hnn : 0 ≤ ∑ i ∈ Finset.range n, μ i * ‖u - v i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_pos i).le (sq_nonneg _)
    positivity
  have hΦ_mono : ∀ {n m} u, n ≤ m → Φ n u ≤ Φ m u := by
    intro n m u hnm
    induction hnm with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [hΦ_succ]
      have hnn : 0 ≤ α * μ m * ‖u - v m‖ ^ 2 :=
        mul_nonneg (mul_nonneg hα_pos.le (hμ_pos m).le) (sq_nonneg _)
      linarith
  have hv10 : ‖v 1 - v 0‖ ≤ 2 * Real.sqrt (δ₀ / (1 - q)) := by
    have h1 := (hΦ_step 0).2
    rw [hΦ_succ] at h1
    simp only [Nat.zero_add] at h1
    have hΦ0_v1 : Metric.infDist x S ^ 2 ≤ Φ 0 (v 1) := by
      dsimp only [Φ]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hd : Metric.infDist x S ≤ ‖x - v 1‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hvS 1)
      nlinarith [Metric.infDist_nonneg (x := x) (s := S)]
    have hΦ0_v0 : Φ 0 (v 0) = ‖x - z‖ ^ 2 := by
      dsimp only [Φ]; simp [hv0]
    have hμ0 : μ 0 = 1 - q := by dsimp only [μ]; simp
    have hsq : ‖v 1 - v 0‖ ^ 2 ≤ 4 * (δ₀ / (1 - q)) := by
      have hmul : α * (1 - q) * ‖v 1 - v 0‖ ^ 2 ≤ δ₀ := by
        dsimp only [δ₀]; rw [hμ0] at h1; linarith
      have : ‖v 1 - v 0‖ ^ 2 * (1 - q) ≤ 4 * δ₀ := by dsimp only [α] at hmul; linarith
      have hdiv := (le_div_iff₀ h1q_pos).mpr this
      simpa [mul_div_assoc] using hdiv
    have hrhs : (2 * Real.sqrt (δ₀ / (1 - q))) ^ 2 = 4 * (δ₀ / (1 - q)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hδ₀_nn h1q_pos.le)]; ring
    nlinarith [norm_nonneg (v 1 - v 0), Real.sqrt_nonneg (δ₀ / (1 - q))]
  have hvk : ∀ k, ‖v (k + 2) - v (k + 1)‖ ≤ s k := by
    intro k
    have h1 := (hΦ_step (k + 1)).2
    have h2 := (hΦ_step k).1
    rw [hΦ_succ (k + 1) (v (k + 2))] at h1
    have hc_le : sInf (Φ (k + 1) '' S) ≤ Φ (k + 1) (v (k + 2)) :=
      csInf_le (hΦ_bdd (k + 1)) ⟨v (k + 2), hvS (k + 2), rfl⟩
    have hmul : α * μ (k + 1) * ‖v (k + 2) - v (k + 1)‖ ^ 2 ≤ r (k + 1) := by linarith
    have hcoeff_pos : 0 < α * μ (k + 1) := mul_pos hα_pos (hμ_pos (k + 1))
    have hsq : ‖v (k + 2) - v (k + 1)‖ ^ 2 ≤ (s k) ^ 2 := by
      have hreq : r (k + 1) = (α * μ (k + 1)) * (s k) ^ 2 := by dsimp only [r]; simp
      rw [hreq] at hmul
      exact le_of_mul_le_mul_left hmul hcoeff_pos
    nlinarith [norm_nonneg (v (k + 2) - v (k + 1)), (hs_pos k).le]
  have hcauchy_shift : CauchySeq (fun k ↦ v (k + 1)) :=
    cauchySeq_of_le_geometric (1 / 2) (Δ / 4) (by norm_num) fun k ↦ by
      rw [dist_eq_norm, norm_sub_rev]; exact hvk k
  obtain ⟨v_lim, hv_lim_shift⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
  have hv_lim : Tendsto v atTop (𝓝 v_lim) :=
    (tendsto_add_atTop_iff_nat 1).mp hv_lim_shift
  have hv_lim_S : v_lim ∈ S := hS.mem_of_tendsto hv_lim (Eventually.of_forall hvS)
  have hv_lim_approx : v_lim ∈ approxProjSet S ε x := by
    rw [mem_approxProjSet_iff]
    refine ⟨hv_lim_S, ?_⟩
    have hle : ‖x - v_lim‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      have hlim_sq : Tendsto (fun n ↦ ‖x - v n‖ ^ 2) atTop (𝓝 (‖x - v_lim‖ ^ 2)) :=
        ((tendsto_const_nhds.sub hv_lim).norm).pow 2
      refine le_of_tendsto_of_tendsto' hlim_sq tendsto_const_nhds fun n ↦ ?_
      have h1 : ‖x - v n‖ ^ 2 ≤ Φ n (v n) := by
        dsimp only [Φ]
        have hnn : 0 ≤ ∑ i ∈ Finset.range n, μ i * ‖v n - v i‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_pos i).le (sq_nonneg _)
        nlinarith
      have h2 : Φ n (v n) ≤ Φ 0 (v 0) := hΦ_anti (Nat.zero_le n)
      have h3 : Φ 0 (v 0) = ‖x - z‖ ^ 2 := by dsimp only [Φ]; simp [hv0]
      linarith
    exact lt_of_le_of_lt hle hz_lt
  have hv_tail : ∀ k, ‖v_lim - v (k + 1)‖ ≤ Δ / 2 := by
    intro k
    have hle := dist_le_of_le_geometric_of_tendsto (1 / 2) (Δ / 4) (by norm_num)
      (fun j ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hvk j) hv_lim_shift k
    rw [dist_eq_norm, norm_sub_rev] at hle
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbound : (Δ / 4) * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) ≤ Δ / 2 := by
      have : (Δ / 4) * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) = (Δ / 2) * (1 / 2 : ℝ) ^ k := by ring
      rw [this]; nlinarith
    exact hle.trans hbound
  have hv_dist_z : ‖z - v_lim‖ < 2 * Real.sqrt ε := by
    rw [norm_sub_rev, ← hv0]
    calc ‖v_lim - v 0‖ = ‖(v_lim - v 1) + (v 1 - v 0)‖ := by congr 1; abel
      _ ≤ ‖v_lim - v 1‖ + ‖v 1 - v 0‖ := norm_add_le _ _
      _ ≤ Δ / 2 + 2 * Real.sqrt (δ₀ / (1 - q)) := add_le_add (hv_tail 0) hv10
      _ = 2 * Real.sqrt ε - Δ / 2 := by dsimp only [Δ]; ring
      _ < 2 * Real.sqrt ε := by linarith
  have hv_dist_all : ∀ i, ‖v_lim - v i‖ ≤ 2 * Real.sqrt ε := by
    intro i
    cases i with
    | zero => rw [hv0, norm_sub_rev]; exact hv_dist_z.le
    | succ k =>
      have h1 := hv_tail k
      have hΔ_le : Δ ≤ 2 * Real.sqrt ε := by
        dsimp only [Δ]; linarith [Real.sqrt_nonneg (δ₀ / (1 - q))]
      linarith
  have hsum_norm : Summable (fun i ↦ ‖μ i • (v_lim - v i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hμ_sum.summable.mul_right (2 * Real.sqrt ε))
    rw [norm_smul, Real.norm_of_nonneg (hμ_pos i).le]
    exact mul_le_mul_of_nonneg_left (hv_dist_all i) (hμ_pos i).le
  have hsum_vec : Summable (fun i ↦ μ i • (v_lim - v i)) := hsum_norm.of_norm
  have hsum_sq : ∀ u : H, Summable (fun i ↦ μ i * ‖u - v i‖ ^ 2) := by
    intro u
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hμ_pos i).le (sq_nonneg _))
      (fun i ↦ ?_) (hμ_sum.summable.mul_right ((‖u - v_lim‖ + 2 * Real.sqrt ε) ^ 2))
    have htri : ‖u - v i‖ ≤ ‖u - v_lim‖ + 2 * Real.sqrt ε := by
      calc ‖u - v i‖ = ‖(u - v_lim) + (v_lim - v i)‖ := by congr 1; abel
        _ ≤ ‖u - v_lim‖ + ‖v_lim - v i‖ := norm_add_le _ _
        _ ≤ ‖u - v_lim‖ + 2 * Real.sqrt ε := by linarith [hv_dist_all i]
    have hsq : ‖u - v i‖ ^ 2 ≤ (‖u - v_lim‖ + 2 * Real.sqrt ε) ^ 2 := by
      nlinarith [norm_nonneg (u - v i), norm_nonneg (u - v_lim), Real.sqrt_nonneg ε]
    exact mul_le_mul_of_nonneg_left hsq (hμ_pos i).le
  let Φ_inf : H → ℝ := fun u ↦ ‖x - u‖ ^ 2 + α * ∑' i, μ i * ‖u - v i‖ ^ 2
  have hmin : ∀ y ∈ S, Φ_inf v_lim ≤ Φ_inf y := by
    intro y hyS
    have hr_lim : Tendsto (fun n ↦ r (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hr_pos (n + 1)).le) (fun n ↦ ?_)
        (by
          have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using hpow.const_mul (α * (Δ / 4) ^ 2))
      dsimp only [r, s, μ]
      simp only [Nat.add_sub_cancel]
      have hμ_le1 : (1 - q) * q ^ (n + 1) ≤ 1 := by
        have hqp : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
        nlinarith only [h1q_pos, hq_pos, hqp]
      have hsq : ((Δ / 4) * (1 / 2 : ℝ) ^ n) ^ 2 = (Δ / 4) ^ 2 * (1 / 4 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [hsq]
      calc α * ((1 - q) * q ^ (n + 1)) * ((Δ / 4) ^ 2 * (1 / 4 : ℝ) ^ n)
          ≤ α * 1 * ((Δ / 4) ^ 2 * (1 / 4 : ℝ) ^ n) := by gcongr
        _ = α * (Δ / 4) ^ 2 * ((4 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]; ring
    have hstep_n : ∀ n, Φ_inf v_lim ≤ Φ_inf y + r (n + 1) := by
      intro n
      have hstep_N : ∀ N, Φ N v_lim ≤ Φ_inf y + r (n + 1) := by
        intro N
        have hcont : Tendsto (fun m ↦ Φ N (v m)) atTop (𝓝 (Φ N v_lim)) := by
          have hΦ_cont : Continuous (Φ N) := by
            dsimp only [Φ]
            fun_prop
          exact (hΦ_cont.tendsto v_lim).comp hv_lim
        refine le_of_tendsto hcont (eventually_atTop.mpr ⟨max N (n + 1), fun m hm ↦ ?_⟩)
        have h1 : Φ N (v m) ≤ Φ m (v m) := hΦ_mono (v m) (le_of_max_le_left hm)
        have h2 : Φ m (v m) ≤ Φ (n + 1) (v (n + 1)) := hΦ_anti (le_of_max_le_right hm)
        have h3 : Φ (n + 1) (v (n + 1)) ≤ sInf (Φ (n + 1) '' S) + r (n + 1) := (hΦ_step n).1
        have h4 : sInf (Φ (n + 1) '' S) ≤ Φ (n + 1) y :=
          csInf_le (hΦ_bdd (n + 1)) ⟨y, hyS, rfl⟩
        have h5 : Φ (n + 1) y ≤ Φ_inf y := by
          dsimp only [Φ, Φ_inf]
          have hsum_le : ∑ i ∈ Finset.range (n + 1), μ i * ‖y - v i‖ ^ 2 ≤
              ∑' i, μ i * ‖y - v i‖ ^ 2 :=
            (hsum_sq y).sum_le_tsum (Finset.range (n + 1))
              (fun i _ ↦ mul_nonneg (hμ_pos i).le (sq_nonneg _))
          gcongr
        linarith only [h1, h2, h3, h4, h5]
      have hΦ_lim : Tendsto (fun N ↦ Φ N v_lim) atTop (𝓝 (Φ_inf v_lim)) := by
        dsimp only [Φ, Φ_inf]
        exact tendsto_const_nhds.add
          (((hsum_sq v_lim).hasSum.tendsto_sum_nat).const_mul α)
      exact le_of_tendsto hΦ_lim (Eventually.of_forall hstep_N)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hr_lim) hstep_n
  let errVec : H := α • ∑' i, μ i • (v_lim - v i)
  let w : H := (x - v_lim) - errVec
  refine ⟨v_lim, hv_lim_approx, hv_dist_z, w, ?_, ?_⟩
  · rw [Optimization.mem_proximalNormalCone_iff]
    refine ⟨hv_lim_S, (1 + α) / 2, by positivity, fun y hyS ↦ ?_⟩
    have hdiff_nn : 0 ≤ Φ_inf y - Φ_inf v_lim := sub_nonneg.mpr (hmin y hyS)
    have hmain_sq : ‖x - y‖ ^ 2 - ‖x - v_lim‖ ^ 2 =
        -2 * ⟪x - v_lim, y - v_lim⟫_ℝ + ‖y - v_lim‖ ^ 2 := by
      have : x - y = (x - v_lim) - (y - v_lim) := by abel
      rw [this, norm_sub_sq_real]; ring
    have hsum_inner : Summable (fun i ↦ ⟪μ i • (v_lim - v i), y - v_lim⟫_ℝ) :=
      (innerSLFlip ℝ (y - v_lim)).summable hsum_vec
    have htsum_eq : ∑' i, μ i * ‖y - v i‖ ^ 2 - ∑' i, μ i * ‖v_lim - v i‖ ^ 2 =
        2 * ⟪∑' i, μ i • (v_lim - v i), y - v_lim⟫_ℝ + ‖y - v_lim‖ ^ 2 := by
      rw [← (hsum_sq y).tsum_sub (hsum_sq v_lim)]
      have hterm : (fun i ↦ μ i * ‖y - v i‖ ^ 2 - μ i * ‖v_lim - v i‖ ^ 2) =
          fun i ↦ 2 * ⟪μ i • (v_lim - v i), y - v_lim⟫_ℝ + μ i * ‖y - v_lim‖ ^ 2 := by
        ext i
        have : y - v i = (v_lim - v i) + (y - v_lim) := by abel
        rw [this, norm_add_sq_real, inner_smul_left, RCLike.conj_to_real]
        ring
      rw [hterm, Summable.tsum_add (hsum_inner.mul_left 2) (hμ_sum.summable.mul_right _),
        tsum_mul_left, tsum_mul_right, hμ_sum.tsum_eq, one_mul]
      have hmap := (innerSLFlip ℝ (y - v_lim)).map_tsum hsum_vec
      simp only [innerSLFlip_apply_apply] at hmap
      rw [hmap]
    have hexpand : Φ_inf y - Φ_inf v_lim =
        -2 * ⟪w, y - v_lim⟫_ℝ + (1 + α) * ‖y - v_lim‖ ^ 2 := by
      dsimp only [Φ_inf, w, errVec]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have h1 : (‖x - y‖ ^ 2 + α * ∑' i, μ i * ‖y - v i‖ ^ 2) -
          (‖x - v_lim‖ ^ 2 + α * ∑' i, μ i * ‖v_lim - v i‖ ^ 2) =
          (‖x - y‖ ^ 2 - ‖x - v_lim‖ ^ 2) +
            α * (∑' i, μ i * ‖y - v i‖ ^ 2 - ∑' i, μ i * ‖v_lim - v i‖ ^ 2) := by ring
      rw [h1, hmain_sq, htsum_eq]
      ring
    have hhalf : (1 + α) * ‖y - v_lim‖ ^ 2 = 2 * (((1 + α) / 2) * ‖y - v_lim‖ ^ 2) := by ring
    rw [hexpand, hhalf] at hdiff_nn
    linarith only [hdiff_nn]
  · have hsub : (x - v_lim) - w = errVec := by dsimp only [w]; abel
    rw [hsub]
    dsimp only [errVec]
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    have htsum_norm : ‖∑' i, μ i • (v_lim - v i)‖ ≤ ∑' i, ‖μ i • (v_lim - v i)‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    have htsum_le : ∑' i, ‖μ i • (v_lim - v i)‖ ≤ 2 * Real.sqrt ε := by
      calc ∑' i, ‖μ i • (v_lim - v i)‖
          ≤ ∑' i, μ i * (2 * Real.sqrt ε) := by
            refine hsum_norm.tsum_le_tsum (fun i ↦ ?_) (hμ_sum.summable.mul_right _)
            rw [norm_smul, Real.norm_of_nonneg (hμ_pos i).le]
            exact mul_le_mul_of_nonneg_left (hv_dist_all i) (hμ_pos i).le
        _ = (∑' i, μ i) * (2 * Real.sqrt ε) := tsum_mul_right
        _ = 2 * Real.sqrt ε := by rw [hμ_sum.tsum_eq, one_mul]
    have hbound : α * ‖∑' i, μ i • (v_lim - v i)‖ ≤ (1 / 2) * Real.sqrt ε := by
      calc α * ‖∑' i, μ i • (v_lim - v i)‖
          ≤ α * (2 * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left (htsum_norm.trans htsum_le) hα_pos.le
        _ = (1 / 2) * Real.sqrt ε := by dsimp only [α]; ring
    exact hbound.trans (by linarith only [Real.sqrt_nonneg ε])

/-- Lemma 1: for any closed set `S ⊆ H`, `ε > 0`, and
`z ∈ proj_S^ε(x)`, there exists `v ∈ proj_S^ε(x)` with `‖z - v‖ < 2√ε` and
`x - z ∈ (4√ε + d_S(x)) • ∂_P d_S(v) + closedBall 0 (3√ε)`. -/
theorem lemma1_proximal_approx [CompleteSpace H] {S : Set H} (hS : IsClosed S)
    {x z : H} {ε : ℝ} (hε : 0 < ε) (hz : z ∈ approxProjSet S ε x) :
    ∃ v ∈ approxProjSet S ε x, ‖z - v‖ < 2 * Real.sqrt ε ∧
      x - z ∈ (4 * Real.sqrt ε + Metric.infDist x S) •
        proximalSubdiff (fun y ↦ Metric.infDist y S) v + Metric.closedBall 0 (3 * Real.sqrt ε) := by
  obtain ⟨v, hv_approx, hzv, w, hwN, hxw⟩ := borwein_preiss_approxProj hS hε hz
  have hvS : v ∈ S := (mem_approxProjSet_iff.mp hv_approx).1
  refine ⟨v, hv_approx, hzv, ?_⟩
  let r : ℝ := 4 * Real.sqrt ε + Metric.infDist x S
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    linarith [Metric.infDist_nonneg (x := x) (s := S)]
  let b : H := (x - v - w) + (v - z)
  have hb_mem : b ∈ Metric.closedBall (0 : H) (3 * Real.sqrt ε) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(x - v - w) + (v - z)‖
        ≤ ‖x - v - w‖ + ‖v - z‖ := norm_add_le _ _
      _ ≤ Real.sqrt ε + 2 * Real.sqrt ε := by rw [norm_sub_rev v z]; linarith
      _ = 3 * Real.sqrt ε := by ring
  have hw_norm : ‖w‖ ≤ r := by
    have hxz : ‖x - z‖ ≤ Metric.infDist x S + Real.sqrt ε :=
      norm_sub_le_of_mem_approxProjSet hε.le hz
    have hweq : w = (x - z) - b := by dsimp only [b]; abel
    rw [hweq]
    have hb_norm : ‖b‖ ≤ 3 * Real.sqrt ε := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hb_mem
    calc ‖(x - z) - b‖ ≤ ‖x - z‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ (Metric.infDist x S + Real.sqrt ε) + 3 * Real.sqrt ε := by linarith
      _ = r := by dsimp only [r]; ring
  let ξ : H := r⁻¹ • w
  have hξ_mem : ξ ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) v := by
    rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hvS]
    refine ⟨Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hr_pos.le) hwN, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc r⁻¹ * ‖w‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hw_norm (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  rw [Set.mem_add]
  refine ⟨r • ξ, Set.smul_mem_smul_set hξ_mem, b, hb_mem, ?_⟩
  dsimp only [ξ, b]
  rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  abel

/-! ### Proposition 2: Convergence and quantitative stability of approximate projections -/

omit [InnerProductSpace ℝ H] in
private lemma infDist_lt_of_mem_enlargementScale' {S : Set H} {ρ : ℝ≥0∞} {γ : ℝ}
    {u : H} (hu : u ∈ enlargementScale S ρ γ) :
    S.Nonempty ∧ ENNReal.ofReal (Metric.infDist u S) < ENNReal.ofReal γ * ρ := by
  rw [mem_enlargementScale_iff] at hu
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.infEDist_empty] at hu
    exact not_top_lt hu
  have hne_top : Metric.infEDist u S ≠ ⊤ := Metric.infEDist_ne_top hne
  refine ⟨hne, ?_⟩
  rw [Metric.infDist, ENNReal.ofReal_toReal hne_top]
  exact hu

/-- Proposition 2(a): if `S` is uniformly `ρ`-prox-regular, `x ∈ U_ρ(S)`,
`x_n → x`, `ε_n → 0⁺`, and `z_n ∈ proj_S^{ε_n}(x_n)`, then `z_n → proj_S(x)`. -/
theorem prop2a_approxProj_tendsto [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) {x : H} (hx : x ∈ enlargement S ρ)
    {xseq zseq : ℕ → H} {εseq : ℕ → ℝ}
    (hx_lim : Tendsto xseq atTop (𝓝 x)) (hε_pos : ∀ n, 0 < εseq n)
    (hε_lim : Tendsto εseq atTop (𝓝 0))
    (hz : ∀ n, zseq n ∈ approxProjSet S (εseq n) (xseq n)) :
    Tendsto zseq atTop (𝓝 (Metric.nearestPointProj S x)) := by
  have hne : S.Nonempty := ⟨zseq 0, (mem_approxProjSet_iff.mp (hz 0)).1⟩
  have hx_lt : ENNReal.ofReal (Metric.infDist x S) < ρ := by
    rw [mem_enlargement_iff] at hx
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]
    exact hx
  have hx_unp : x ∈ Metric.unpSet S := hS.mem_unpSet_of_infDist_lt hne hx_lt
  let p := Metric.nearestPointProj S x
  have hpS : p ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
  have hxp_dist : ‖x - p‖ = Metric.infDist x S := by
    rw [← dist_eq_norm]
    have hu := Metric.mem_unpSet_iff.mp hx_unp
    rw [Metric.hasUniqueNearestPoint_iff] at hu
    exact Metric.dist_nearestPointProj hu.exists
  have hxpN : x - p ∈ Optimization.proximalNormalCone S p :=
    hS.sub_nearestPointProj_mem_proximalNormalCone hne hx_lt
  let c : ℝ := 1 - (ρ⁻¹).toReal * Metric.infDist x S
  have hc_pos : 0 < c := by
    dsimp only [c]
    by_cases htop : ρ = ⊤
    · subst htop; simp
    · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hS.pos.ne' htop
      have hd_lt : Metric.infDist x S < ρ.toReal := by
        rw [← ENNReal.ofReal_toReal htop] at hx_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hx_lt
      rw [ENNReal.toReal_inv]
      have := mul_lt_mul_of_pos_left hd_lt (inv_pos.mpr hρ_pos)
      rw [inv_mul_cancel₀ hρ_pos.ne'] at this
      linarith
  let rhs : ℕ → ℝ := fun n ↦
    (‖x - xseq n‖ + Metric.infDist (xseq n) S + Real.sqrt (εseq n)) ^ 2 -
      Metric.infDist x S ^ 2
  have hineq : ∀ n, c * ‖zseq n - p‖ ^ 2 ≤ rhs n := by
    intro n
    have hinner := hS.inner_le hpS hxpN (mem_approxProjSet_iff.mp (hz n)).1
    rw [hxp_dist] at hinner
    have hexpand : ‖x - zseq n‖ ^ 2 =
        ‖x - p‖ ^ 2 - 2 * ⟪x - p, zseq n - p⟫_ℝ + ‖zseq n - p‖ ^ 2 := by
      have : x - zseq n = (x - p) - (zseq n - p) := by abel
      rw [this, norm_sub_sq_real]
    have htri : ‖x - zseq n‖ ≤
        ‖x - xseq n‖ + Metric.infDist (xseq n) S + Real.sqrt (εseq n) := by
      calc ‖x - zseq n‖ = ‖(x - xseq n) + (xseq n - zseq n)‖ := by congr 1; abel
        _ ≤ ‖x - xseq n‖ + ‖xseq n - zseq n‖ := norm_add_le _ _
        _ ≤ ‖x - xseq n‖ + (Metric.infDist (xseq n) S + Real.sqrt (εseq n)) := by
            linarith [norm_sub_le_of_mem_approxProjSet (hε_pos n).le (hz n)]
        _ = ‖x - xseq n‖ + Metric.infDist (xseq n) S + Real.sqrt (εseq n) := by ring
    have hsq : ‖x - zseq n‖ ^ 2 ≤
        (‖x - xseq n‖ + Metric.infDist (xseq n) S + Real.sqrt (εseq n)) ^ 2 := by
      nlinarith [norm_nonneg (x - zseq n), norm_nonneg (x - xseq n),
        Metric.infDist_nonneg (x := xseq n) (s := S), Real.sqrt_nonneg (εseq n)]
    dsimp only [c, rhs]
    rw [hxp_dist] at hexpand
    linarith
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    dsimp only [rhs]
    have h1 : Tendsto (fun n ↦ ‖x - xseq n‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x)).sub hx_lim).norm
    have h2 : Tendsto (fun n ↦ Metric.infDist (xseq n) S) atTop (𝓝 (Metric.infDist x S)) :=
      (Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hx_lim
    have h3 : Tendsto (fun n ↦ Real.sqrt (εseq n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim
    have hsum : Tendsto (fun n ↦ ‖x - xseq n‖ + Metric.infDist (xseq n) S + Real.sqrt (εseq n))
        atTop (𝓝 (Metric.infDist x S)) := by
      simpa using (h1.add h2).add h3
    have hsub := (hsum.pow 2).sub (tendsto_const_nhds (x := Metric.infDist x S ^ 2))
    rwa [sub_self] at hsub
  have hsq_lim : Tendsto (fun n ↦ ‖zseq n - p‖ ^ 2) atTop (𝓝 0) := by
    have hcmul : Tendsto (fun n ↦ c * ‖zseq n - p‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hineq hrhs_lim
    have hdiv := hcmul.const_mul c⁻¹
    simpa [hc_pos.ne'] using hdiv
  have hnorm_lim : Tendsto (fun n ↦ ‖zseq n - p‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- Proposition 2(b): quantitative approximate-projection hypomonotonicity
estimate on `γρ`-enlargements of a uniformly `ρ`-prox-regular set. -/
theorem prop2b_approxProj_ineq [CompleteSpace H] {S : Set H} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : Optimization.IsUniformlyProxRegular S (ENNReal.ofReal ρ))
    {γ ε ε₀ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1) (_hε0_pos : 0 < ε₀)
    (_hε0 : γ + 4 * Real.sqrt ε₀ * (1 + γ + ρ⁻¹ * (1 + 4 * Real.sqrt ε₀)) = 1)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ ε₀) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x₁ ∈ enlargementScale S (ENNReal.ofReal ρ) γ,
      ∀ x₂ ∈ enlargementScale S (ENNReal.ofReal ρ) γ,
      ∀ z₁ ∈ approxProjSet S ε x₁, ∀ z₂ ∈ approxProjSet S ε x₂,
        let α := max (Metric.infDist x₁ S) (Metric.infDist x₂ S)
        let digamma := α / ρ + 4 * Real.sqrt ε * (1 + α / ρ + ρ⁻¹ * (1 + Real.sqrt ε))
        (1 - digamma) * ‖z₁ - z₂‖ ^ 2 ≤
          Real.sqrt ε * ‖x₁ - x₂‖ ^ 2 + M * Real.sqrt ε + ⟪x₁ - x₂, z₁ - z₂⟫_ℝ := by
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
  let M : ℝ := (11 + 24 * s) + (γ + 4 * s / ρ) * (16 + 16 * s)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM_nn, fun x₁ hx₁ x₂ hx₂ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  dsimp only
  let α : ℝ := max (Metric.infDist x₁ S) (Metric.infDist x₂ S)
  let digamma : ℝ := α / ρ + 4 * s * (1 + α / ρ + ρ⁻¹ * (1 + s))
  change (1 - digamma) * ‖z₁ - z₂‖ ^ 2 ≤ s * ‖x₁ - x₂‖ ^ 2 + M * s + ⟪x₁ - x₂, z₁ - z₂⟫_ℝ
  have hα_nn : 0 ≤ α := le_max_of_le_left Metric.infDist_nonneg
  have hinf_le : ∀ x ∈ enlargementScale S (ENNReal.ofReal ρ) γ, Metric.infDist x S ≤ γ * ρ := by
    intro x hx
    obtain ⟨-, hlt⟩ := infDist_lt_of_mem_enlargementScale' hx
    rw [← ENNReal.ofReal_mul hγ0.le] at hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hγ0 hρ)).mp hlt).le
  have hα_le : α ≤ γ * ρ := max_le (hinf_le x₁ hx₁) (hinf_le x₂ hx₂)
  have hαρ_le : α / ρ ≤ γ := (div_le_iff₀ hρ).mpr hα_le
  obtain ⟨v₁, hv₁_approx, hzv₁, hmem₁⟩ := lemma1_proximal_approx hS.isClosed hε_pos hz₁
  obtain ⟨v₂, hv₂_approx, hzv₂, hmem₂⟩ := lemma1_proximal_approx hS.isClosed hε_pos hz₂
  have hv₁S : v₁ ∈ S := (mem_approxProjSet_iff.mp hv₁_approx).1
  have hv₂S : v₂ ∈ S := (mem_approxProjSet_iff.mp hv₂_approx).1
  rw [Set.mem_add] at hmem₁ hmem₂
  obtain ⟨_, ⟨ξ₁, hξ₁, rfl⟩, u₁, hu₁, heq₁⟩ := hmem₁
  obtain ⟨_, ⟨ξ₂, hξ₂, rfl⟩, u₂, hu₂, heq₂⟩ := hmem₂
  rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv₁S] at hξ₁
  rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv₂S] at hξ₂
  obtain ⟨hξ₁N, hξ₁B⟩ := hξ₁
  obtain ⟨hξ₂N, hξ₂B⟩ := hξ₂
  rw [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂ hξ₁B hξ₂B
  let A : ℝ := 4 * s + α
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let c₁ : ℝ := (4 * s + Metric.infDist x₁ S) / A
  let c₂ : ℝ := (4 * s + Metric.infDist x₂ S) / A
  have hc₁_nn : 0 ≤ c₁ :=
    div_nonneg (by linarith [Metric.infDist_nonneg (x := x₁) (s := S)]) hA_pos.le
  have hc₂_nn : 0 ≤ c₂ :=
    div_nonneg (by linarith [Metric.infDist_nonneg (x := x₂) (s := S)]) hA_pos.le
  have hc₁_le1 : c₁ ≤ 1 := (div_le_one hA_pos).mpr
    (by dsimp only [A, α]; linarith [le_max_left (Metric.infDist x₁ S) (Metric.infDist x₂ S)])
  have hc₂_le1 : c₂ ≤ 1 := (div_le_one hA_pos).mpr
    (by dsimp only [A, α]; linarith [le_max_right (Metric.infDist x₁ S) (Metric.infDist x₂ S)])
  let ζ₁ : H := c₁ • ξ₁
  let ζ₂ : H := c₂ • ξ₂
  have hζ₁ : ζ₁ ∈ Optimization.proximalNormalCone S v₁ ∩ Metric.closedBall 0 1 := by
    refine ⟨Optimization.smul_mem_proximalNormalCone hc₁_nn hξ₁N, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc₁_nn]
    nlinarith only [hc₁_nn, hc₁_le1, hξ₁B, norm_nonneg ξ₁]
  have hζ₂ : ζ₂ ∈ Optimization.proximalNormalCone S v₂ ∩ Metric.closedBall 0 1 := by
    refine ⟨Optimization.smul_mem_proximalNormalCone hc₂_nn hξ₂N, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc₂_nn]
    nlinarith only [hc₂_nn, hc₂_le1, hξ₂B, norm_nonneg ξ₂]
  have hAζ₁ : A • ζ₁ = x₁ - z₁ - u₁ := by
    dsimp only [ζ₁, c₁]
    rw [smul_smul, mul_div_cancel₀ _ hA_pos.ne']
    exact eq_sub_of_add_eq heq₁
  have hAζ₂ : A • ζ₂ = x₂ - z₂ - u₂ := by
    dsimp only [ζ₂, c₂]
    rw [smul_smul, mul_div_cancel₀ _ hA_pos.ne']
    exact eq_sub_of_add_eq heq₂
  have hhypo := hS.hypomonotone v₁ hv₁S ζ₁ hζ₁ v₂ hv₂S ζ₂ hζ₂
  have hinv_rho : ((ENNReal.ofReal ρ)⁻¹).toReal = ρ⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hρ.le]
  rw [hinv_rho] at hhypo
  have hscaled : -(A / ρ) * ‖v₁ - v₂‖ ^ 2 ≤
      ⟪(x₁ - x₂) - (z₁ - z₂) - (u₁ - u₂), v₁ - v₂⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hhypo hA_pos.le
    have hlhs : A * -(ρ⁻¹ * ‖v₁ - v₂‖ ^ 2) = -(A / ρ) * ‖v₁ - v₂‖ ^ 2 := by ring
    have hrhs : A * ⟪ζ₁ - ζ₂, v₁ - v₂⟫_ℝ = ⟪(x₁ - x₂) - (z₁ - z₂) - (u₁ - u₂), v₁ - v₂⟫_ℝ := by
      have hsmul : ⟪A • (ζ₁ - ζ₂), v₁ - v₂⟫_ℝ = A * ⟪ζ₁ - ζ₂, v₁ - v₂⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real]
      rw [← hsmul]
      congr 1
      rw [smul_sub, hAζ₁, hAζ₂]; abel
    linarith only [hmul, hlhs, hrhs]
  let w : H := (v₁ - z₁) - (v₂ - z₂)
  have hw_norm : ‖w‖ ≤ 4 * s := by
    dsimp only [w]
    calc ‖(v₁ - z₁) - (v₂ - z₂)‖ ≤ ‖v₁ - z₁‖ + ‖v₂ - z₂‖ := norm_sub_le _ _
      _ = ‖z₁ - v₁‖ + ‖z₂ - v₂‖ := by rw [norm_sub_rev v₁ z₁, norm_sub_rev v₂ z₂]
      _ ≤ 4 * s := by linarith only [hzv₁, hzv₂]
  have hu_norm : ‖u₁ - u₂‖ ≤ 6 * s := by
    calc ‖u₁ - u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_sub_le _ _
      _ ≤ 6 * s := by linarith only [hu₁, hu₂]
  have hv_split : v₁ - v₂ = (z₁ - z₂) + w := by dsimp only [w]; abel
  have hinner_split : ⟪(x₁ - x₂) - (z₁ - z₂) - (u₁ - u₂), v₁ - v₂⟫_ℝ =
      ⟪x₁ - x₂, z₁ - z₂⟫_ℝ + ⟪x₁ - x₂, w⟫_ℝ - ‖z₁ - z₂‖ ^ 2 - ⟪z₁ - z₂, w⟫_ℝ -
        ⟪u₁ - u₂, z₁ - z₂⟫_ℝ - ⟪u₁ - u₂, w⟫_ℝ := by
    rw [hv_split, inner_sub_left, inner_sub_left, inner_add_right, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hb1 : ⟪x₁ - x₂, w⟫_ℝ ≤ s * ‖x₁ - x₂‖ ^ 2 + 4 * s := by
    have h1 := real_inner_le_norm (x₁ - x₂) w
    have h2 : ‖x₁ - x₂‖ * ‖w‖ ≤ ‖x₁ - x₂‖ * (4 * s) :=
      mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
    have hsq := mul_nonneg hs_pos.le (sq_nonneg (‖x₁ - x₂‖ - 2))
    linarith only [h1, h2, hsq]
  have hb2 : -⟪z₁ - z₂, w⟫_ℝ ≤ s * ‖z₁ - z₂‖ ^ 2 + 4 * s := by
    have h1 := neg_le_abs ⟪z₁ - z₂, w⟫_ℝ
    have h2 := abs_real_inner_le_norm (z₁ - z₂) w
    have h3 : ‖z₁ - z₂‖ * ‖w‖ ≤ ‖z₁ - z₂‖ * (4 * s) :=
      mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
    have hsq := mul_nonneg hs_pos.le (sq_nonneg (‖z₁ - z₂‖ - 2))
    linarith only [h1, h2, h3, hsq]
  have hb3 : -⟪u₁ - u₂, z₁ - z₂⟫_ℝ ≤ 3 * s * ‖z₁ - z₂‖ ^ 2 + 3 * s := by
    have h1 := neg_le_abs ⟪u₁ - u₂, z₁ - z₂⟫_ℝ
    have h2 := abs_real_inner_le_norm (u₁ - u₂) (z₁ - z₂)
    have h3 : ‖u₁ - u₂‖ * ‖z₁ - z₂‖ ≤ (6 * s) * ‖z₁ - z₂‖ :=
      mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)
    have hsq := mul_nonneg hs_pos.le (sq_nonneg (‖z₁ - z₂‖ - 1))
    linarith only [h1, h2, h3, hsq]
  have hb4 : -⟪u₁ - u₂, w⟫_ℝ ≤ 24 * s * s := by
    have h1 := neg_le_abs ⟪u₁ - u₂, w⟫_ℝ
    have h2 := abs_real_inner_le_norm (u₁ - u₂) w
    have h3 : ‖u₁ - u₂‖ * ‖w‖ ≤ (6 * s) * (4 * s) :=
      mul_le_mul hu_norm hw_norm (norm_nonneg _) (by positivity)
    linarith only [h1, h2, h3]
  have hv_norm_sq : ‖v₁ - v₂‖ ^ 2 ≤ (1 + s) * ‖z₁ - z₂‖ ^ 2 + (16 + 16 * s) * s := by
    have htri : ‖v₁ - v₂‖ ≤ ‖z₁ - z₂‖ + 4 * s := by
      rw [hv_split]
      exact (norm_add_le _ _).trans (by linarith only [hw_norm])
    have hsq : ‖v₁ - v₂‖ ^ 2 ≤ (‖z₁ - z₂‖ + 4 * s) ^ 2 := by
      nlinarith only [htri, norm_nonneg (v₁ - v₂), norm_nonneg (z₁ - z₂), hs_pos]
    have hsq2 := mul_nonneg hs_pos.le (sq_nonneg (‖z₁ - z₂‖ - 4))
    linarith only [hsq, hsq2]
  have hArho_nn : 0 ≤ A / ρ := div_nonneg hA_pos.le hρ.le
  have hArho_eq : A / ρ = α / ρ + 4 * s / ρ := by dsimp only [A]; ring
  have hArho_le : A / ρ ≤ γ + 4 * s / ρ := by linarith only [hArho_eq, hαρ_le]
  have hcoeff_le : 1 - digamma ≤ 1 - 4 * s - (A / ρ) * (1 + s) := by
    dsimp only [digamma]
    rw [hArho_eq]
    have hαρ_nn : 0 ≤ α / ρ := div_nonneg hα_nn hρ.le
    have hinv_eq : 4 * s / ρ = 4 * s * ρ⁻¹ := div_eq_mul_inv _ _
    rw [hinv_eq]
    have h1 : 0 ≤ 3 * s * (α / ρ) := mul_nonneg (by linarith only [hs_pos]) hαρ_nn
    linarith only [h1]
  have hconst_le : (11 + 24 * s) * s + (A / ρ) * ((16 + 16 * s) * s) ≤ M * s := by
    dsimp only [M]
    have hpos : 0 ≤ (16 + 16 * s) * s := by positivity
    have hmul := mul_le_mul_of_nonneg_right hArho_le hpos
    linarith only [hmul]
  have hmul_v : (A / ρ) * ‖v₁ - v₂‖ ^ 2 ≤
      (A / ρ) * (1 + s) * ‖z₁ - z₂‖ ^ 2 + (A / ρ) * ((16 + 16 * s) * s) := by
    have h := mul_le_mul_of_nonneg_left hv_norm_sq hArho_nn
    linarith only [h]
  have hfinal_z : (1 - digamma) * ‖z₁ - z₂‖ ^ 2 ≤
      (1 - 4 * s - (A / ρ) * (1 + s)) * ‖z₁ - z₂‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
  linarith only [hscaled, hinner_split, hb1, hb2, hb3, hb4, hconst_le, hmul_v, hfinal_z]

end

end Papers.arxiv_2308_08093

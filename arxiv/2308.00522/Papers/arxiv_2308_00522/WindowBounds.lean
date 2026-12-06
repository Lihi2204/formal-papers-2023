module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.DriftRecursions

import Mathlib.Tactic.Positivity

/-!
# Zero-Padded EMA Sliding Window Bounds for Appendix B.2 (`A_k^t` and `R_{2.a}`)

Zero-padded `K`-step sliding-window sequences `padZero`, `windowAvg`, and `clientWindowVec` for
bounding `R_{2.a}` and the partial-participation client-average term in Appendix B.2.2 of
`arXiv:2308.00522v1`. Separating the pointwise EMA window recursion (`norm_windowAvg_succ_sq_le`,
`norm_windowAvg_sq_le`, `norm_clientWindowVec_succ_sq_le`, `norm_clientWindowVec_sq_le`) allows
both the deterministic bounds (`r2a_window_bound`, `r2a_client_window_bound`) and their
stochastic expectations in `OneRoundDescent.lean` to reuse the same `ak_recursion_le` +
`ak_bound_of_bk` reduction.

## Main declarations

- `Papers.arxiv_2308_00522.padZero`, `Papers.arxiv_2308_00522.padZero_of_le_zero`,
  `Papers.arxiv_2308_00522.padZero_nat`, `Papers.arxiv_2308_00522.padZero_ema`
- `Papers.arxiv_2308_00522.windowAvg`, `Papers.arxiv_2308_00522.windowAvg_def`,
  `Papers.arxiv_2308_00522.windowAvg_zero`, `Papers.arxiv_2308_00522.windowAvg_K`,
  `Papers.arxiv_2308_00522.norm_windowAvg_succ_sq_le`,
  `Papers.arxiv_2308_00522.norm_windowAvg_sq_le`
- `Papers.arxiv_2308_00522.clientWindowVec`, `Papers.arxiv_2308_00522.clientWindowVec_def`,
  `Papers.arxiv_2308_00522.clientWindowVec_zero`, `Papers.arxiv_2308_00522.clientWindowVec_K`,
  `Papers.arxiv_2308_00522.norm_clientWindowVec_succ_sq_le`,
  `Papers.arxiv_2308_00522.norm_clientWindowVec_sq_le`
- `Papers.arxiv_2308_00522.r2a_window_bound`,
  `Papers.arxiv_2308_00522.r2a_client_window_bound`

## Source correspondence

- `src/appendix.tex:309-358, 465-475`: Zero-padded `A_k^t` and `B_k^t` recursions.
-/

public section

namespace Papers.arxiv_2308_00522

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

noncomputable section

section WindowBounds

variable {d m : ℕ}

private lemma sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Zero-padding a `ℕ → E` sequence to `ℤ → E` (`0` for `z ≤ 0`) for the `A_k^t`/`B_k^t`
`K`-step sliding window (`src/appendix.tex:317-343`). -/
@[expose]
def padZero (f : ℕ → EuclideanSpace ℝ (Fin d)) (z : ℤ) : EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ z then f z.toNat else 0

@[simp, grind =]
theorem padZero_of_le_zero (f : ℕ → EuclideanSpace ℝ (Fin d)) {z : ℤ} (hz : z ≤ 0) :
    padZero f z = 0 := by
  simp [padZero, not_le.mpr (Int.lt_of_le_of_lt hz Int.zero_lt_one)]

@[simp, grind =]
theorem padZero_nat (f : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    padZero f (n : ℤ) = f n := by
  have hz : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
  simp [padZero, hz]

/-- Zero-padded EMA identity `padZero mBar z = β₁ • padZero mBar (z - 1) + (1 - β₁) • padZero u z`
for all `z : ℤ` whenever `mBar 0 = 0` and `mBar (n + 1) = β₁ • mBar n + (1 - β₁) • u (n + 1)`. -/
theorem padZero_ema (β₁ : ℝ) (mBar u : ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : mBar 0 = 0)
    (hmStep : ∀ n : ℕ, mBar (n + 1) = β₁ • mBar n + (1 - β₁) • u (n + 1)) (z : ℤ) :
    padZero mBar z = β₁ • padZero mBar (z - 1) + (1 - β₁) • padZero u z := by
  by_cases hz : (1 : ℤ) ≤ z
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = ((n + 1 : ℕ) : ℤ) :=
      ⟨(z - 1).toNat, by omega⟩
    by_cases hn : n = 0
    · subst hn
      simp [padZero, hm0, hmStep 0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hz1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hz1, padZero_nat mBar (by omega), padZero_nat mBar hn1, padZero_nat u (by omega)]
      exact hmStep n
  · have hz0 : z ≤ 0 := by omega
    have hz1 : z - 1 ≤ 0 := by omega
    simp [padZero_of_le_zero _ hz0, padZero_of_le_zero _ hz1]

/-- Sliding `K`-step window average across all `m` clients at step `k`:
`(1 / (m * K)) • ∑ i, ∑ s ∈ range K, hadamard (padZero (f i) (k - s) - c i) w`. -/
@[expose]
def windowAvg (m K : ℕ) (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / ((m : ℝ) * (K : ℝ))) •
    ∑ i : Fin m, ∑ s ∈ Finset.range K, hadamard (padZero (f i) ((k : ℤ) - s) - c i) w

/-- Definitional unfolding of `windowAvg`. -/
theorem windowAvg_def (m K : ℕ) (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    windowAvg m K f c w k =
      (1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ s ∈ Finset.range K, hadamard (padZero (f i) ((k : ℤ) - s) - c i) w := rfl

/-- At `k = 0`, `‖windowAvg m K f c w 0‖^2 = ‖hadamard ((1 / m) • ∑ i, c i) w‖^2`. -/
theorem windowAvg_zero_norm_sq {K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    ‖windowAvg m K f c w 0‖ ^ 2 =
      ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [windowAvg_def]
  have hzero : ∀ i : Fin m,
      (∑ s ∈ Finset.range K, hadamard (padZero (f i) ((0 : ℤ) - s) - c i) w) =
        (K : ℝ) • hadamard (-c i) w := by
    intro i
    have h1 : ∀ s ∈ Finset.range K,
        hadamard (padZero (f i) ((0 : ℤ) - s) - c i) w = hadamard (-c i) w := by
      intro s _
      have hz : (0 : ℤ) - (s : ℤ) ≤ 0 := by omega
      rw [padZero_of_le_zero _ hz, zero_sub]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hzero_sum :
      (∑ i : Fin m, ∑ s ∈ Finset.range K, hadamard (padZero (f i) (((0 : ℕ) : ℤ) - s) - c i) w) =
        ∑ i : Fin m, (K : ℝ) • hadamard (-c i) w := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Nat.cast_zero] using hzero i
  rw [hzero_sum]
  have hneg :
      (1 / ((m : ℝ) * (K : ℝ))) • ∑ i : Fin m, (K : ℝ) • hadamard (-c i) w =
        -hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w := by
    ext j
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, sum_apply,
      hadamard_apply, neg_mul, mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp [hm_ne, hK_ne]
  rw [hneg, norm_neg]

/-- At `k = K`, `windowAvg m K f c w K` equals the standard average over `τ ∈ Icc 1 K`. -/
theorem windowAvg_K (m K : ℕ) (f : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    windowAvg m K f c w K =
      (1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (f i τ - c i) w := by
  rw [windowAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun s _ ↦ K - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
  · intro s₁ hs₁ s₂ hs₂ _; rw [Finset.mem_range] at hs₁ hs₂; omega
  · intro τ hτ; rw [Finset.mem_Icc] at hτ
    exact ⟨K - τ, Finset.mem_range.mpr (by omega), by omega⟩
  · intro s hs
    rw [Finset.mem_range] at hs
    have hz : ((K : ℤ) - (s : ℤ)) = ((K - s : ℕ) : ℤ) := by omega
    rw [hz, padZero_nat (f i) (by omega)]

/-- One-step convexity recursion for `windowAvg` under EMA `mBar (n + 1) = β₁ • mBar n +
(1 - β₁) • u (n + 1)` with `mBar 0 = 0`. -/
theorem norm_windowAvg_succ_sq_le {β₁ : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ ≤ 1) (m K : ℕ)
    (mBar u : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ i, mBar i 0 = 0)
    (hmStep : ∀ i n, mBar i (n + 1) = β₁ • mBar i n + (1 - β₁) • u i (n + 1))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖windowAvg m K mBar c w (k + 1)‖ ^ 2 ≤
      β₁ * ‖windowAvg m K mBar c w k‖ ^ 2 + (1 - β₁) * ‖windowAvg m K u c w (k + 1)‖ ^ 2 := by
  have hcomb :
      windowAvg m K mBar c w (k + 1) =
        β₁ • windowAvg m K mBar c w k + (1 - β₁) • windowAvg m K u c w (k + 1) := by
    ext j
    simp only [windowAvg_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_apply,
      hadamard_apply, PiLp.sub_apply]
    have hterm : ∀ i : Fin m, ∀ s : ℕ,
        (padZero (mBar i) (((k + 1 : ℕ) : ℤ) - s) j - c i j) * w j =
          β₁ * ((padZero (mBar i) ((k : ℤ) - s) j - c i j) * w j) +
            (1 - β₁) * ((padZero (u i) (((k + 1 : ℕ) : ℤ) - s) j - c i j) * w j) := by
      intro i s
      have hema := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
        (padZero_ema β₁ (mBar i) (u i) (hm0 i) (hmStep i) (((k + 1 : ℕ) : ℤ) - s))
      have hzsub : (((k + 1 : ℕ) : ℤ) - (s : ℤ)) - 1 = (k : ℤ) - (s : ℤ) := by omega
      rw [hzsub] at hema
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hema
      rw [hema]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hcomb]
  exact norm_convex_comb_sq_le hβ0 hβ1

/-- Splitting bound for `‖windowAvg m K u c w k‖^2` (`src/appendix.tex:346-350`). -/
theorem norm_windowAvg_sq_le {K k : ℕ} (hK : 0 < K) (hk : k ≤ K)
    (m : ℕ) (hm : 0 < m)
    (u : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (c : Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖windowAvg m K u c w k‖ ^ 2 ≤
      (1 / ((m : ℝ) * (K : ℝ))) *
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 +
        (1 - (k : ℝ) / (K : ℝ)) * ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hsplit_inner : ∀ i : Fin m,
      (∑ s ∈ Finset.range K, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w) =
        (∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w) +
          ((K - k : ℕ) : ℝ) • hadamard (-c i) w := by
    intro i
    have hsplit_sum :
        (∑ s ∈ Finset.range K, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w) =
          (∑ s ∈ Finset.range k, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w) +
            ∑ s ∈ Finset.Ico k K, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w := by
      rw [← Finset.sum_range_add_sum_Ico _ hk]
    rw [hsplit_sum]
    congr 1
    · refine Finset.sum_bij (fun s _ ↦ k - s) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
      · intro s₁ hs₁ s₂ hs₂ _; rw [Finset.mem_range] at hs₁ hs₂; omega
      · intro τ hτ; rw [Finset.mem_Icc] at hτ
        exact ⟨k - τ, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        rw [Finset.mem_range] at hs
        have hz : ((k : ℤ) - (s : ℤ)) = ((k - s : ℕ) : ℤ) := by omega
        rw [hz, padZero_nat (u i) (by omega)]
    · have hIco :
          (∑ s ∈ Finset.Ico k K, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w) =
            ∑ _s ∈ Finset.Ico k K, hadamard (-c i) w := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_Ico] at hs
        have hz : (k : ℤ) - (s : ℤ) ≤ 0 := by omega
        rw [padZero_of_le_zero _ hz, zero_sub]
      rw [hIco, Finset.sum_const, Nat.card_Ico, Nat.cast_smul_eq_nsmul]
  let U : EuclideanSpace ℝ (Fin d) :=
    (1 / ((m : ℝ) * (K : ℝ))) • ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w
  let V : EuclideanSpace ℝ (Fin d) := hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w
  have hvec : windowAvg m K u c w k = U - (1 - (k : ℝ) / (K : ℝ)) • V := by
    rw [windowAvg_def]
    ext j
    have hsum_split :
        (∑ i : Fin m, ∑ s ∈ Finset.range K, hadamard (padZero (u i) ((k : ℤ) - s) - c i) w) =
          (∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w) +
            ∑ i : Fin m, ((K - k : ℕ) : ℝ) • hadamard (-c i) w := by
      simp_rw [hsplit_inner, Finset.sum_add_distrib]
    rw [hsum_split]
    have hK_sub : ((K - k : ℕ) : ℝ) = (K : ℝ) - (k : ℝ) := Nat.cast_sub hk
    simp only [U, V, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sum_apply, hadamard_apply, PiLp.neg_apply, neg_mul, hK_sub]
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
    field_simp [hm_ne, hK_ne]
    simp_rw [mul_comm (w.ofLp j)]
    ring
  rw [hvec]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp [U, V]
  · let α_w : ℝ := (k : ℝ) / (K : ℝ)
    have hα0 : 0 ≤ α_w := by positivity
    have hα1 : α_w ≤ 1 := (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk)
    let U₀ : EuclideanSpace ℝ (Fin d) :=
      (1 / ((m : ℝ) * (k : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w
    have hU : U = α_w • U₀ := by
      dsimp only [U, U₀, α_w]
      rw [smul_smul]
      congr 1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp [hm_ne, hK_ne, hk_ne]
    have hconv :
        ‖α_w • U₀ + (1 - α_w) • (-V)‖ ^ 2 ≤ α_w * ‖U₀‖ ^ 2 + (1 - α_w) * ‖-V‖ ^ 2 :=
      norm_convex_comb_sq_le hα0 hα1
    have hsub_eq : U - (1 - (k : ℝ) / (K : ℝ)) • V = α_w • U₀ + (1 - α_w) • (-V) := by
      rw [hU]
      dsimp only [α_w]
      rw [smul_neg, sub_eq_add_neg]
    have hU0_sq :
        ‖U₀‖ ^ 2 ≤
          (1 / ((m : ℝ) * (k : ℝ))) *
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 := by
      dsimp only [U₀]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcs1 :
          ‖∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w‖ ^ 2 ≤
            (m : ℝ) * ∑ i : Fin m, ‖∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w‖ ^ 2 := by
        simpa using norm_sum_sq_le_card_mul_sum Finset.univ
          (fun i : Fin m ↦ ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w)
      have hcs2 :
          ∑ i : Fin m, ‖∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w‖ ^ 2 ≤
            ∑ i : Fin m, (k : ℝ) * ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hkcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by simp
        rw [← hkcard]
        exact norm_sum_sq_le_card_mul_sum (Finset.Icc 1 k) _
      rw [← Finset.mul_sum] at hcs2
      have hcomb := hcs1.trans (mul_le_mul_of_nonneg_left hcs2 hm_pos.le)
      calc
        (1 / ((m : ℝ) * (k : ℝ))) ^ 2 *
            ‖∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, hadamard (u i τ - c i) w‖ ^ 2
          ≤ (1 / ((m : ℝ) * (k : ℝ))) ^ 2 *
              ((m : ℝ) * ((k : ℝ) *
                ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
        _ = (1 / ((m : ℝ) * (k : ℝ))) *
              ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 := by
            field_simp [hm_ne, Nat.cast_ne_zero.mpr hk_pos.ne']
    rw [hsub_eq]
    calc
      ‖α_w • U₀ + (1 - α_w) • (-V)‖ ^ 2 ≤ α_w * ‖U₀‖ ^ 2 + (1 - α_w) * ‖-V‖ ^ 2 := hconv
      _ = α_w * ‖U₀‖ ^ 2 + (1 - α_w) * ‖V‖ ^ 2 := by rw [norm_neg]
      _ ≤ α_w * ((1 / ((m : ℝ) * (k : ℝ))) *
              ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2) +
            (1 - α_w) * ‖V‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hU0_sq hα0) le_rfl
      _ = (1 / ((m : ℝ) * (K : ℝ))) *
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 +
          (1 - (k : ℝ) / (K : ℝ)) * ‖V‖ ^ 2 := by
          dsimp only [α_w]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
          field_simp [hm_ne, hK_ne, hk_ne]

/-- Per-client sliding `K`-step window average `(1 / K) • ∑ s ∈ range K, hadamard (padZero f_i
(k - s) - c_i) w`. -/
@[expose]
def clientWindowVec (K : ℕ) (f_i : ℕ → EuclideanSpace ℝ (Fin d))
    (c_i w : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (K : ℝ)) • ∑ s ∈ Finset.range K, hadamard (padZero f_i ((k : ℤ) - s) - c_i) w

/-- Definitional unfolding of `clientWindowVec`. -/
theorem clientWindowVec_def (K : ℕ) (f_i : ℕ → EuclideanSpace ℝ (Fin d))
    (c_i w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    clientWindowVec K f_i c_i w k =
      (1 / (K : ℝ)) • ∑ s ∈ Finset.range K, hadamard (padZero f_i ((k : ℤ) - s) - c_i) w := rfl

private lemma clientWindowVec_eq_windowAvg_one (K : ℕ) (f_i : ℕ → EuclideanSpace ℝ (Fin d))
    (c_i w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    clientWindowVec K f_i c_i w k = windowAvg 1 K (fun _ ↦ f_i) (fun _ ↦ c_i) w k := by
  simp [clientWindowVec_def, windowAvg_def]

/-- At `k = 0`, `‖clientWindowVec K f_i c_i w 0‖^2 = ‖hadamard c_i w‖^2`. -/
theorem clientWindowVec_zero_norm_sq {K : ℕ} (hK : 0 < K)
    (f_i : ℕ → EuclideanSpace ℝ (Fin d)) (c_i w : EuclideanSpace ℝ (Fin d)) :
    ‖clientWindowVec K f_i c_i w 0‖ ^ 2 = ‖hadamard c_i w‖ ^ 2 := by
  rw [clientWindowVec_eq_windowAvg_one, windowAvg_zero_norm_sq one_pos hK]
  simp

/-- At `k = K`, `clientWindowVec K f_i c_i w K` averages `hadamard (f_i τ - c_i) w`. -/
theorem clientWindowVec_K (K : ℕ) (f_i : ℕ → EuclideanSpace ℝ (Fin d))
    (c_i w : EuclideanSpace ℝ (Fin d)) :
    clientWindowVec K f_i c_i w K =
      (1 / (K : ℝ)) • ∑ τ ∈ Finset.Icc 1 K, hadamard (f_i τ - c_i) w := by
  rw [clientWindowVec_eq_windowAvg_one, windowAvg_K]
  simp

/-- One-step convexity recursion for `clientWindowVec`. -/
theorem norm_clientWindowVec_succ_sq_le {β₁ : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ ≤ 1) (K : ℕ)
    (mBar_i u_i : ℕ → EuclideanSpace ℝ (Fin d)) (hm0 : mBar_i 0 = 0)
    (hmStep : ∀ n : ℕ, mBar_i (n + 1) = β₁ • mBar_i n + (1 - β₁) • u_i (n + 1))
    (c_i w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖clientWindowVec K mBar_i c_i w (k + 1)‖ ^ 2 ≤
      β₁ * ‖clientWindowVec K mBar_i c_i w k‖ ^ 2 +
        (1 - β₁) * ‖clientWindowVec K u_i c_i w (k + 1)‖ ^ 2 := by
  simp only [clientWindowVec_eq_windowAvg_one]
  exact norm_windowAvg_succ_sq_le hβ0 hβ1 1 K (fun _ ↦ mBar_i) (fun _ ↦ u_i)
    (fun _ ↦ hm0) (fun _ ↦ hmStep) (fun _ ↦ c_i) w k

/-- Splitting bound for `‖clientWindowVec K u_i c_i w k‖^2`. -/
theorem norm_clientWindowVec_sq_le {K k : ℕ} (hK : 0 < K) (hk : k ≤ K)
    (u_i : ℕ → EuclideanSpace ℝ (Fin d)) (c_i w : EuclideanSpace ℝ (Fin d)) :
    ‖clientWindowVec K u_i c_i w k‖ ^ 2 ≤
      (1 / (K : ℝ)) * ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u_i τ - c_i) w‖ ^ 2 +
        (1 - (k : ℝ) / (K : ℝ)) * ‖hadamard c_i w‖ ^ 2 := by
  rw [clientWindowVec_eq_windowAvg_one]
  simpa using norm_windowAvg_sq_le hK hk 1 one_pos (fun _ ↦ u_i) (fun _ ↦ c_i) w

/-- **Appendix B.2.2 (`A_K^t` / `R_{2.a}` window bound, `src/appendix.tex:309-349, 465-475`)**. -/
theorem r2a_window_bound {β₁ B_const : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1)
    (hm : 0 < m) {K : ℕ} (hK : 0 < K) (hB_const : 0 ≤ B_const)
    (mBar u : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ i, mBar i 0 = 0)
    (hmStep : ∀ i n, mBar i (n + 1) = β₁ • mBar i n + (1 - β₁) • u i (n + 1))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (hB : ∀ k ∈ Finset.Icc 1 K,
      (1 / ((m : ℝ) * (K : ℝ))) *
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 ≤ B_const) :
    ‖(1 / ((m : ℝ) * (K : ℝ))) •
        ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ - c i) w‖ ^ 2 ≤
      (β₁ / ((1 - β₁) * (K : ℝ))) * ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 +
        B_const := by
  let A : ℕ → ℝ := fun k ↦ ‖windowAvg m K mBar c w k‖ ^ 2
  let B : ℕ → ℝ := fun k ↦ ‖windowAvg m K u c w k‖ ^ 2
  have hA0 : A 0 = ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 :=
    windowAvg_zero_norm_sq hm hK mBar c w
  have hB_bound : ∀ k ∈ Finset.Icc 1 K,
      B k ≤ B_const + (1 - (k : ℝ) / (K : ℝ)) * A 0 := by
    intro k hk
    rw [hA0]
    exact (norm_windowAvg_sq_le hK (Finset.mem_Icc.mp hk).2 m hm u c w).trans
      (add_le_add (hB k hk) le_rfl)
  have hfinal := ak_bound_of_bk hβ0 hβ1 hK (sq_nonneg _) hB_const B hB_bound
  have hrec := ak_recursion_le hβ0 A B K fun k _ ↦
    norm_windowAvg_succ_sq_le hβ0 hβ1.le m K mBar u hm0 hmStep c w k
  have hAK_eq :
      A K =
        ‖(1 / ((m : ℝ) * (K : ℝ))) •
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ - c i) w‖ ^ 2 := by
    simp only [A, windowAvg_K]
  have hA0_rw :
      ‖windowAvg m K mBar c w 0‖ ^ 2 =
        ‖hadamard ((1 / (m : ℝ)) • ∑ i : Fin m, c i) w‖ ^ 2 := hA0
  rw [hA0_rw] at hfinal
  rw [hA0] at hrec
  rw [← hAK_eq]
  exact hrec.trans hfinal

/-- Per-client average version of `r2a_window_bound` for the partial-participation variance
bound in `OneRoundDescent` (`src/appendix.tex:266, 309-349`). -/
theorem r2a_client_window_bound {β₁ B_const : ℝ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1)
    (hm : 0 < m) {K : ℕ} (hK : 0 < K) (hB_const : 0 ≤ B_const)
    (mBar u : Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hm0 : ∀ i, mBar i 0 = 0)
    (hmStep : ∀ i n, mBar i (n + 1) = β₁ • mBar i n + (1 - β₁) • u i (n + 1))
    (c : Fin m → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (hB : ∀ k ∈ Finset.Icc 1 K,
      (1 / ((m : ℝ) * (K : ℝ))) *
          ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 ≤ B_const) :
    (1 / (m : ℝ)) * ∑ i : Fin m,
        ‖(1 / (K : ℝ)) • ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ - c i) w‖ ^ 2 ≤
      (β₁ / ((1 - β₁) * (K : ℝ))) *
          ((1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (c i) w‖ ^ 2) +
        B_const := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let A : ℕ → ℝ := fun k ↦ (1 / (m : ℝ)) * ∑ i : Fin m, ‖clientWindowVec K (mBar i) (c i) w k‖ ^ 2
  let B : ℕ → ℝ := fun k ↦ (1 / (m : ℝ)) * ∑ i : Fin m, ‖clientWindowVec K (u i) (c i) w k‖ ^ 2
  have hA0 : A 0 = (1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (c i) w‖ ^ 2 := by
    simp [A, clientWindowVec_zero_norm_sq hK]
  have hstep : ∀ k < K, A (k + 1) ≤ β₁ * A k + (1 - β₁) * B (k + 1) := by
    intro k _
    calc
      A (k + 1)
        ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
            (β₁ * ‖clientWindowVec K (mBar i) (c i) w k‖ ^ 2 +
              (1 - β₁) * ‖clientWindowVec K (u i) (c i) w (k + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              norm_clientWindowVec_succ_sq_le hβ0 hβ1.le K (mBar i) (u i) (hm0 i) (hmStep i)
                (c i) w k)
            (by positivity)
      _ = β₁ * A k + (1 - β₁) * B (k + 1) := by
          simp only [A, B, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hB_bound : ∀ k ∈ Finset.Icc 1 K,
      B k ≤ B_const + (1 - (k : ℝ) / (K : ℝ)) * A 0 := by
    intro k hk
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    calc
      B k
        ≤ (1 / (m : ℝ)) * ∑ i : Fin m,
            ((1 / (K : ℝ)) * ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 +
              (1 - (k : ℝ) / (K : ℝ)) * ‖hadamard (c i) w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ norm_clientWindowVec_sq_le hK hk_le (u i) (c i) w)
            (by positivity)
      _ = (1 / ((m : ℝ) * (K : ℝ))) *
            ∑ i : Fin m, ∑ τ ∈ Finset.Icc 1 k, ‖hadamard (u i τ - c i) w‖ ^ 2 +
          (1 - (k : ℝ) / (K : ℝ)) * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖hadamard (c i) w‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ B_const + (1 - (k : ℝ) / (K : ℝ)) * A 0 := by
          rw [hA0]
          exact add_le_add (hB k hk) le_rfl
  have hA0_nonneg : 0 ≤ A 0 := by
    rw [hA0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfinal := ak_bound_of_bk hβ0 hβ1 hK hA0_nonneg hB_const B hB_bound
  have hrec := ak_recursion_le hβ0 A B K hstep
  have hAK_eq :
      A K = (1 / (m : ℝ)) * ∑ i : Fin m,
        ‖(1 / (K : ℝ)) • ∑ τ ∈ Finset.Icc 1 K, hadamard (mBar i τ - c i) w‖ ^ 2 := by
    simp only [A, clientWindowVec_K]
  rw [← hAK_eq, ← hA0]
  exact hrec.trans hfinal

end WindowBounds

end

end Papers.arxiv_2308_00522

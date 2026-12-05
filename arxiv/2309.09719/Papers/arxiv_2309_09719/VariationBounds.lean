module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.MomentumBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FedLALR Cumulative Second-Moment Variation and Momentum-Difference Bounds

Formalizes the cumulative `L¹` and `L²` variation bounds on `flatVHat` and `flatVHatBar` across
Appendix 1.2, Appendix 2.2, and Appendix 3.2 of Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun,
Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates
Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), together with the sharpened
cumulative `L¹` and `L²` bounds on `flatMomentumDiff`, under standard Lean axioms.

## Main declarations

- **Single-step and cumulative `L¹` variation (Lemmas 18–20, 30, Appendix 3 Lemmas 32–34)**:
  `sum_norm_l1_flatVHat_sub_bar_le`, `sum_Icc_norm_l1_flatVHat_sub_bar_le_vHatBar`,
  `sum_Icc_norm_l1_flatVHat_sub_bar_le`, `sum_Icc_norm_l1_flatVHat_sub_bar_le_of_mono`,
  `sum_Icc_pred_norm_l1_flatVHat_sub_bar_le`, `sum_Icc_norm_l1_flatVHat_diff_le`.
- **Cumulative squared `L²` variation (Lemmas 24–25, 31, Appendix 3 Lemmas 35–36)**:
  `sum_Icc_norm_sq_flatVHat_sub_bar_le`, `sum_Icc_pred_norm_sq_flatVHat_sub_bar_le`,
  `sum_Icc_pred_norm_sq_flatVHat_sub_bar_le_of_mono`,
  `sum_sum_norm_sq_flatVHat_diff_le_two_mul_sq`, `sum_sum_norm_sq_flatVHat_diff_le`.
- **Combined momentum-difference bounds**:
  `flatMomentumDiff`, `sum_norm_l1_flatMomentumDiff_le`, `sum_norm_sq_flatMomentumDiff_le`.

## Source correspondence

- `6-Appendix.tex:953-1042`: Lemmas 18–20.
- `6-Appendix.tex:1136-1184`: Lemmas 24–25.
- `6-Appendix-2.tex:119-184`: Lemmas 30–31 (`sync = .maximize`).
- `6-Appendix-3.tex:164-310` (`\label{lemma:l1-v-vbar-adap}`–
  `\label{lemma:sumt-l2-square-v-t-1-adap}`): Adaptive-interval variation lemmas.

## Formalization Notes

- In `6-Appendix-3.tex:180-202` and `257-278`, replacing `K_t` by `K_{T-1}` requires `Monotone K`
  (or an explicit upper bound `∀ t < T, K t ≤ K_max`); both forms are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2309_09719

section CumulativeVariation
variable {d N : ℕ}

private theorem sum_Icc_one_eq_add_two {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 m, f k = f 1 + ∑ k ∈ Finset.Icc 2 m, f k := by
  rw [show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by ext k; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc])]

private theorem sum_Icc_two_sub_eq {u : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, (u k - u (k - 1)) = u m - u 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
      ext k; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp [Finset.mem_Icc]), ih,
      Nat.add_sub_cancel]; ring

private theorem sum_Icc_pred_le_sum_Icc (M : ℕ) {F : ℕ → ℝ} (hF0 : F 0 = 0)
    (hF_nn : ∀ r, 0 ≤ F r) : ∑ r ∈ Finset.Icc 1 M, F (r - 1) ≤ ∑ r ∈ Finset.Icc 1 M, F r := by
  cases M with
  | zero => simp
  | succ m =>
    rw [sum_Icc_one_eq_add_two (Nat.succ_pos m), Nat.sub_self, hF0, zero_add]
    have hsh : ∑ r ∈ Finset.Icc 2 (m + 1), F (r - 1) = ∑ r ∈ Finset.Icc 1 m, F r :=
      Finset.sum_nbij' (· - 1) (· + 1) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    rw [hsh]; exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega) (fun r _ _ ↦ hF_nn r)

private theorem sum_round_quad_le (hN : 0 < N) {Δ : ℕ → ℝ} {M : ℝ} (hΔ : ∀ t, 0 ≤ Δ t)
    (m : ℕ) (hsum : ∑ t ∈ Finset.range (m + 1), Δ t ≤ M) :
    let aN : ℝ := 2 * ((N : ℝ) - 1) / (N : ℝ)
    (∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2)) +
      (Δ 0) ^ 2 ≤ (20 / 11 : ℝ) * (N : ℝ) * M ^ 2 := by
  intro aN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  have haN : 0 ≤ aN := by positivity
  have hQP : ∀ n : ℕ, (∑ t ∈ Finset.range (n + 1), (Δ t) ^ 2) +
      2 * ∑ τ ∈ Finset.range n, Δ τ * Δ (τ + 1) ≤
      (∑ t ∈ Finset.range (n + 1), Δ t) ^ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun t ↦ (Δ t) ^ 2),
        Finset.sum_range_succ (f := fun τ ↦ Δ τ * Δ (τ + 1)), Finset.sum_range_succ (f := Δ)]
      have hl : Δ k ≤ ∑ t ∈ Finset.range (k + 1), Δ t :=
        Finset.single_le_sum (fun t _ ↦ hΔ t) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      nlinarith [ih, hΔ (k + 1)]
  have hsp : (∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) +
        (Δ (τ + 1)) ^ 2)) + (Δ 0) ^ 2 ≤ (1 + aN ^ 2) * (∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2) +
        aN * (2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ τ ∈ Finset.range m, (Δ τ) ^ 2 ≤ ∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2 := by
      rw [Finset.sum_range_succ]; linarith [sq_nonneg (Δ m)]
    have h2 := (Finset.sum_range_succ' (fun t ↦ (Δ t) ^ 2) m).symm
    have h3 : ∑ τ ∈ Finset.range m, 2 * aN * Δ τ * Δ (τ + 1) =
        aN * (2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    nlinarith [sq_nonneg aN, h1, h2, h3]
  have hp1 : 1 + aN ^ 2 ≤ (20 / 11 : ℝ) * (N : ℝ) := by
    rw [← sub_nonneg, show (20 / 11 : ℝ) * (N : ℝ) - (1 + aN ^ 2) =
      (((N : ℝ) - 1) * (20 * ((N : ℝ) - 7 / 8) ^ 2 + 37 + 11 / 16) + 9) / (11 * (N : ℝ) ^ 2) by
      dsimp only [aN]; field_simp [hNpos.ne']; ring]; positivity
  have hp2 : aN ≤ (20 / 11 : ℝ) * (N : ℝ) := by nlinarith [sq_nonneg (aN - 1), hp1]
  have hQ : 0 ≤ ∑ t ∈ Finset.range (m + 1), (Δ t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP : 0 ≤ 2 * ∑ τ ∈ Finset.range m, Δ τ * Δ (τ + 1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hΔ τ) (hΔ (τ + 1)))
  have hsq : (∑ t ∈ Finset.range (m + 1), Δ t) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hΔ t) hsum 2
  have hc20 : (0 : ℝ) ≤ (20 / 11 : ℝ) * (N : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hQP m) hc20
  have h2 := mul_le_mul_of_nonneg_left hsq hc20
  nlinarith [mul_le_mul_of_nonneg_right hp1 hQ, mul_le_mul_of_nonneg_right hp2 hP]

variable {mom : MomentumStrategy} {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ} {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
  (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
  (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
  (hg : IsBoundedTrajectoryGrad g G_inf)

section
include hK
private theorem sum_Icc_two_flatVHat_sub (t : ℕ) (i : Fin N) (j : Fin d) :
    ∑ k ∈ Finset.Icc 2 (K t), (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i j -
        flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k - 1) i j) =
      flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) i j -
        flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i j := by
  have hc : ∑ k ∈ Finset.Icc 2 (K t), (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i j -
      flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k - 1) i j) =
      ∑ k ∈ Finset.Icc 2 (K t), (localVHat mom sync x0 α β₁ β₂ ε K g t k i j -
        localVHat mom sync x0 α β₁ β₂ ε K g t (k - 1) i j) := Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; have hp : cumSteps K t + k - 1 = cumSteps K t + (k - 1) := by omega
    rw [hp, flatVHat_cumSteps_add hK t (by omega) hk.2 i,
      flatVHat_cumSteps_add hK t (by omega) (by omega) i]
  rw [hc, sum_Icc_two_sub_eq (hK t), cumSteps_succ,
    flatVHat_cumSteps_add hK t (hK t) le_rfl i, flatVHat_cumSteps_add hK t le_rfl (hK t) i]

private theorem sum_Icc_two_flatVHatBar_sub (t : ℕ) (j : Fin d) :
    ∑ k ∈ Finset.Icc 2 (K t), (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k - 1) j) =
      flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) j -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) j := by
  rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [show cumSteps K t + k - 1 = cumSteps K t + (k - 1) by rw [Finset.mem_Icc] at hk; omega],
    sum_Icc_two_sub_eq (u := fun k ↦ flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j)
      (hK t), ← cumSteps_succ]

private theorem flatVHat_step_nonneg (t : ℕ) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ K t)
    (i : Fin N) (j : Fin d) :
    0 ≤ flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i j -
      flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k - 1) i j := by
  rw [show cumSteps K t + k - 1 = cumSteps K t + (k - 1) by omega,
    flatVHat_cumSteps_add hK t (by omega) hk2 i,
    flatVHat_cumSteps_add hK t (by omega) (by omega) i]
  exact sub_nonneg.mpr (localVHat_mono_k t (by omega) i j)

include hN
/-- Single-step `L¹` dispersion of client `flatVHat` around `flatVHatBar`. -/
theorem sum_norm_l1_flatVHat_sub_bar_le (t : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ K t) :
    ∑ i : Fin N, ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k)).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1))
        - flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t)).ofLp‖ := by
  have h1 := sum_norm_l1_sub_avg_le hN
    (fun i ↦ flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k) i)
    (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t))
    (fun i j ↦ flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t hk1 hk2 i j)
  dsimp only at h1; rw [← flatVHatBar_def] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith))
  have hadd := norm_l1_flatVHatBar_add (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (ε := ε) (g := g) hN hK (r₃ := cumSteps K (t + 1))
    (Nat.le_add_right (cumSteps K t) k) (by rw [cumSteps_succ]; omega)
  linarith [norm_nonneg (WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) -
    flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t + k)).ofLp)]

/-- Intermediate cumulative `L¹` dispersion bound in terms of `flatVHatBar (cumSteps K T)`. -/
theorem sum_Icc_norm_l1_flatVHat_sub_bar_le_vHatBar {T K_max : ℕ}
    (hK_max : ∀ t < T, K t ≤ K_max) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * (K_max : ℝ) *
        ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K T) -
          flatVHatBar mom sync x0 α β₁ β₂ ε K g 0).ofLp‖ := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  let Vb := flatVHatBar mom sync x0 α β₁ β₂ ε K g; rw [sum_Icc_cumSteps_eq hK T]
  calc _ ≤ 2 * ((N : ℝ) - 1) * (K_max : ℝ) * ∑ t ∈ Finset.range T,
          ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        refine (Finset.sum_le_sum fun k hk ↦ sum_norm_l1_flatVHat_sub_bar_le hN hK t
          (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).trans ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hKt : (K t : ℝ) ≤ (K_max : ℝ) := Nat.cast_le.mpr (hK_max t (Finset.mem_range.mp ht))
        have hm := mul_le_mul_of_nonneg_right hKt (show 0 ≤ 2 * ((N : ℝ) - 1) *
          ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ by positivity)
        linarith
    _ = 2 * ((N : ℝ) - 1) * (K_max : ℝ) *
        ‖WithLp.toLp 1 (Vb (cumSteps K T) - Vb 0).ofLp‖ := by
        rw [sum_norm_l1_of_mono (fun _ _ j h ↦ flatVHatBar_mono hN hK (cumSteps_mono K h) j) T,
          cumSteps_zero]
end

section
include hN hβ₂0 hβ₂1 hε hεG hg
private theorem norm_l1_flatVHatBar_sub_zero_le (r : ℕ) :
    ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g r -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g 0).ofLp‖ ≤ (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  rw [norm_toLp_one_eq_sum]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hb := flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (K := K) hN hβ₂0 hβ₂1 hε hεG hg r j
  rw [PiLp.sub_apply, flatVHatBar_zero hN, constVec_apply, abs_of_nonneg (sub_nonneg.mpr hb.1)]
  linarith [hb.2]

include hK
private theorem sum_range_norm_l1_flatVHatBar_cumSteps_le (T : ℕ) :
    ∑ t ∈ Finset.range T, ‖WithLp.toLp 1 (flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1))
        - flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t)).ofLp‖ ≤
      (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  rw [sum_norm_l1_of_mono (fun _ _ j h ↦ flatVHatBar_mono hN hK (cumSteps_mono K h) j) T,
    cumSteps_zero]
  exact norm_l1_flatVHatBar_sub_zero_le hN hβ₂0 hβ₂1 hε hεG hg _

/-- Cumulative `L¹` dispersion of `flatVHat ... r i - flatVHatBar ... r`. -/
theorem sum_Icc_norm_l1_flatVHat_sub_bar_le {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  refine (sum_Icc_norm_l1_flatVHat_sub_bar_le_vHatBar hN hK hK_max).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (norm_l1_flatVHatBar_sub_zero_le hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K T))
    (by positivity)).trans_eq (by ring)

/-- Cumulative `L¹` dispersion under `Monotone K` with `K (T - 1)`. -/
theorem sum_Icc_norm_l1_flatVHat_sub_bar_le_of_mono (hmono : Monotone K) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * (K (T - 1) : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) :=
  sum_Icc_norm_l1_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1 hε hεG hg fun t ht ↦ hmono (by omega)

/-- Shifted cumulative `L¹` dispersion of `flatVHat ... (r - 1) i - flatVHatBar ... (r - 1)`. -/
theorem sum_Icc_pred_norm_l1_flatVHat_sub_bar_le {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (r - 1)).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) :=
  (sum_Icc_pred_le_sum_Icc (cumSteps K T)
    (Finset.sum_eq_zero fun _ _ ↦ by
      rw [flatVHatBar_zero hN, flatVHat_zero, sub_self, WithLp.ofLp_zero, WithLp.toLp_zero,
        norm_zero])
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
    (sum_Icc_norm_l1_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1 hε hεG hg hK_max)

/-- Cumulative round-boundary `L¹` jump sum over `0 ≤ t < T`. -/
theorem sum_range_round_boundary_norm_l1_le (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        (roundState mom sync x0 α β₁ β₂ ε K g t).vHat).ofLp‖ ≤
      (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  let Vb := flatVHatBar mom sync x0 α β₁ β₂ ε K g
  calc _ ≤ (N : ℝ) * ∑ t ∈ Finset.range T,
          ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
        refine (Finset.sum_le_sum fun i _ ↦
          norm_l1_flatVHat_cumSteps_add_one_sub_roundState_le hN hK t i).trans ?_
        have h1 := sum_norm_l1_sub_lower_eq hN
          (fun i ↦ flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i) (Vb (cumSteps K t))
          (fun i j ↦ flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t le_rfl (hK t) i j)
        dsimp only at h1; rw [← flatVHatBar_def] at h1; rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        have hadd := norm_l1_flatVHatBar_add (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hN hK (r₃ := cumSteps K (t + 1))
          (Nat.le_add_right (cumSteps K t) 1) (by rw [cumSteps_succ]; have := hK t; omega)
        have hnn :=
          norm_nonneg (WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t + 1)).ofLp)
        linarith
    _ ≤ (N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2)) := mul_le_mul_of_nonneg_left
        (sum_range_norm_l1_flatVHatBar_cumSteps_le hN hK hβ₂0 hβ₂1 hε hεG hg T) (Nat.cast_nonneg N)
    _ = _ := by ring

/-- Cumulative round-boundary `L¹` jump sum over `1 ≤ t < T`. -/
theorem sum_round_boundary_norm_l1_le (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) i -
        (roundState mom sync x0 α β₁ β₂ ε K g t).vHat).ofLp‖ ≤
      (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
    (sum_range_round_boundary_norm_l1_le hN hK hβ₂0 hβ₂1 hε hεG hg T)

/-- Cumulative `L¹` step-to-step variation of `flatVHat` across `1 ≤ r ≤ cumSteps K T`. -/
theorem sum_Icc_norm_l1_flatVHat_diff_le (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖WithLp.toLp 1 (flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i).ofLp‖ ≤
      (3 * (N : ℝ) - 2) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  let V := flatVHat mom sync x0 α β₁ β₂ ε K g; let Vb := flatVHatBar mom sync x0 α β₁ β₂ ε K g
  rw [sum_Icc_cumSteps_eq hK T]
  have hround : ∀ t : ℕ, ∑ k ∈ Finset.Icc 1 (K t), ∑ i : Fin N,
        ‖WithLp.toLp 1 (V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i).ofLp‖ ≤
      (N : ℝ) * ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ +
        ∑ i : Fin N, ‖WithLp.toLp 1 (Vb (cumSteps K t) - V (cumSteps K t) i).ofLp‖ := fun t ↦ by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun i ↦
      ‖WithLp.toLp 1 (V (cumSteps K (t + 1)) i - Vb (cumSteps K t)).ofLp‖ +
        ‖WithLp.toLp 1 (Vb (cumSteps K t) - V (cumSteps K t) i).ofLp‖) fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_add_distrib]
      have hlow := sum_norm_l1_sub_lower_eq hN
        (fun i ↦ V (cumSteps K (t + 1)) i) (Vb (cumSteps K t))
        (fun i j ↦ by dsimp only [V, Vb]; rw [cumSteps_succ]; exact
          flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t (hK t) le_rfl i j)
      dsimp only at hlow; dsimp only [V, Vb] at hlow ⊢; rw [← flatVHatBar_def] at hlow; rw [hlow])
    rw [sum_Icc_one_eq_add_two (hK t), Nat.add_sub_cancel]
    have htri :=
      norm_toLp_one_sub_le (V (cumSteps K t + 1) i) (Vb (cumSteps K t)) (V (cumSteps K t) i)
    have htel : ‖WithLp.toLp 1 (V (cumSteps K t + 1) i - Vb (cumSteps K t)).ofLp‖ +
        ∑ k ∈ Finset.Icc 2 (K t), ‖WithLp.toLp 1 (V (cumSteps K t + k) i -
          V (cumSteps K t + k - 1) i).ofLp‖ =
        ‖WithLp.toLp 1 (V (cumSteps K (t + 1)) i - Vb (cumSteps K t)).ofLp‖ := by
      simp only [norm_toLp_one_eq_sum, PiLp.sub_apply]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : Vb (cumSteps K t) j ≤ V (cumSteps K t + 1) i j :=
        flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t le_rfl (hK t) i j
      have hK1 : Vb (cumSteps K t) j ≤ V (cumSteps K (t + 1)) i j := by
        dsimp only [V, Vb]; rw [cumSteps_succ]
        exact flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK t (hK t) le_rfl i j
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hK1),
        (Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (flatVHat_step_nonneg (mom := mom)
          (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hK t
          (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 i j)).trans
          (sum_Icc_two_flatVHat_sub hK t i j)]; ring
    linarith
  have hdisp : ∑ t ∈ Finset.range T, ∑ i : Fin N,
      ‖WithLp.toLp 1 (Vb (cumSteps K t) - V (cumSteps K t) i).ofLp‖ ≤
      2 * ((N : ℝ) - 1) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2)) := by
    cases T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg d)
        (sub_nonneg.mpr (pow_le_pow_left₀ hε.le hεG 2)))
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : ∑ i : Fin N, ‖WithLp.toLp 1 (Vb (cumSteps K 0) - V (cumSteps K 0) i).ofLp‖ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [V, Vb, cumSteps_zero, flatVHatBar_zero hN]
      rw [h0, add_zero]
      refine ((Finset.sum_le_sum (g := fun τ ↦ 2 * ((N : ℝ) - 1) *
          ‖WithLp.toLp 1 (Vb (cumSteps K (τ + 1)) - Vb (cumSteps K τ)).ofLp‖) fun τ _ ↦ by
        rw [Finset.sum_congr rfl fun _ _ ↦ by rw [cumSteps_succ, norm_toLp_one_sub_comm]]
        exact sum_norm_l1_flatVHat_sub_bar_le hN hK τ (hK τ) le_rfl).trans_eq
          (Finset.mul_sum ..).symm).trans (mul_le_mul_of_nonneg_left
            (sum_range_norm_l1_flatVHatBar_cumSteps_le hN hK hβ₂0 hβ₂1 hε hεG hg m) (by linarith))
  have hmain : ∑ t ∈ Finset.range T, (N : ℝ) *
      ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ ≤
      (N : ℝ) * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2)) := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
      (sum_range_norm_l1_flatVHatBar_cumSteps_le hN hK hβ₂0 hβ₂1 hε hεG hg T) (Nat.cast_nonneg N)
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hround t
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- Cumulative squared `L²` dispersion of `flatVHat ... r i - flatVHatBar ... r`. -/
theorem sum_Icc_norm_sq_flatVHat_sub_bar_le {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K g r i - flatVHatBar mom sync x0 α β₁ β₂ ε K g r‖ ^ 2 ≤
      4 * (K_max : ℝ) * ((N : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 := by
  let V := flatVHat mom sync x0 α β₁ β₂ ε K g; let Vb := flatVHatBar mom sync x0 α β₁ β₂ ε K g
  rw [sum_Icc_cumSteps_eq hK T]
  calc _ ≤ 4 * (K_max : ℝ) * ((N : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range T,
          ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ 4 * ((N : ℝ) - 1) ^ 2 *
          ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ ^ 2)
          fun k hk ↦ ?_).trans ?_
        · have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (sum_norm_l1_flatVHat_sub_bar_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
              (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hN hK t
              (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2) 2
          have h2 : ∑ i : Fin N, ‖V (cumSteps K t + k) i - Vb (cumSteps K t + k)‖ ^ 2 ≤
              (∑ i : Fin N,
                ‖WithLp.toLp 1 (V (cumSteps K t + k) i - Vb (cumSteps K t + k)).ofLp‖) ^ 2 :=
            (Finset.sum_le_sum fun _ _ ↦ norm_sq_le_norm_toLp_one_sq _).trans
              (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
          linarith
        · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have hm := mul_le_mul_of_nonneg_right
            (show (K t : ℝ) ≤ (K_max : ℝ) from Nat.cast_le.mpr (hK_max t (Finset.mem_range.mp ht)))
            (show 0 ≤ 4 * ((N : ℝ) - 1) ^ 2 *
              ‖WithLp.toLp 1 (Vb (cumSteps K (t + 1)) - Vb (cumSteps K t)).ofLp‖ ^ 2 by positivity)
          linarith
    _ ≤ 4 * (K_max : ℝ) * ((N : ℝ) - 1) ^ 2 * ((d : ℝ) * (G_inf ^ 2 - ε ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sum_sq_norm_l1_le_of_mono
          (fun _ _ j h ↦ flatVHatBar_mono hN hK (cumSteps_mono K h) j) T).trans (by
            rw [cumSteps_zero]; exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_l1_flatVHatBar_sub_zero_le hN hβ₂0 hβ₂1 hε hεG hg _) 2)) (by positivity)
    _ = _ := by ring

/-- Shifted cumulative squared `L²` dispersion of `flatVHat (r - 1) i - flatVHatBar (r - 1)`. -/
theorem sum_Icc_pred_norm_sq_flatVHat_sub_bar_le {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (r - 1)‖ ^ 2 ≤
      4 * (K_max : ℝ) * ((N : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  (sum_Icc_pred_le_sum_Icc (cumSteps K T)
    (Finset.sum_eq_zero fun _ _ ↦ by
      rw [flatVHatBar_zero hN, flatVHat_zero, sub_self, norm_zero, zero_pow two_ne_zero])
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
    (sum_Icc_norm_sq_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1 hε hεG hg hK_max)

/-- Shifted cumulative squared `L²` dispersion under `Monotone K` with `K (T - 1)`. -/
theorem sum_Icc_pred_norm_sq_flatVHat_sub_bar_le_of_mono (hmono : Monotone K) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i -
        flatVHatBar mom sync x0 α β₁ β₂ ε K g (r - 1)‖ ^ 2 ≤
      4 * (K (T - 1) : ℝ) * ((N : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  sum_Icc_pred_norm_sq_flatVHat_sub_bar_le hN hK hβ₂0 hβ₂1 hε hεG hg fun t ht ↦ hmono (by omega)

private theorem sum_Icc_sq_flatVHat_diff_coord_le (T : ℕ) (j : Fin d) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      (flatVHat mom sync x0 α β₁ β₂ ε K g r i j -
        flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i j) ^ 2 ≤
      2 * (N : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  set M : ℝ := G_inf ^ 2 - ε ^ 2; have hM : 0 ≤ M := sub_nonneg.mpr (pow_le_pow_left₀ hε.le hεG 2)
  let V : ℕ → Fin N → ℝ := fun r i ↦ flatVHat mom sync x0 α β₁ β₂ ε K g r i j
  let b : ℕ → ℝ := fun t ↦ flatVHatBar mom sync x0 α β₁ β₂ ε K g (cumSteps K t) j
  have hbt : ∀ m : ℕ, ∑ t ∈ Finset.range m, (b (t + 1) - b t) ≤ M := fun m ↦ by
    rw [Finset.sum_range_sub b m, show b 0 = ε ^ 2 by simp [b, cumSteps_zero, flatVHatBar_zero hN]]
    linarith [(flatVHatBar_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K m) j).2]
  rw [sum_Icc_cumSteps_eq hK T]
  have hround : ∀ t : ℕ, ∑ k ∈ Finset.Icc 1 (K t), ∑ i : Fin N,
        (V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i) ^ 2 ≤
      2 * (N : ℝ) * M * (b (t + 1) - b t) +
        2 * ∑ i : Fin N, (b t - V (cumSteps K t) i) ^ 2 := fun t ↦ by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun i ↦ 2 * M * (V (cumSteps K (t + 1)) i - b t) +
      2 * (b t - V (cumSteps K t) i) ^ 2) fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ i : Fin N, (V (cumSteps K (t + 1)) i - b t) = (N : ℝ) * (b (t + 1) - b t) by
          simp only [V, b, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; field_simp [hNpos.ne']]; ring)
    rw [sum_Icc_one_eq_add_two (hK t), Nat.add_sub_cancel]
    have h1 := flatVHatBar_cumSteps_le_flatVHat_cumSteps_add (mom := mom) (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hN hK t le_rfl (hK t) i j
    have hrest : ∑ k ∈ Finset.Icc 2 (K t),
        (V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i) ^ 2 ≤
        (V (cumSteps K (t + 1)) i - V (cumSteps K t + 1) i) ^ 2 := by
      rw [← sum_Icc_two_flatVHat_sub (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) (g := g) hK t i j]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun k hk ↦
        flatVHat_step_nonneg hK t (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 i j
    have hst : V (cumSteps K t + 1) i ≤ V (cumSteps K (t + 1)) i := by
      dsimp only [V]; rw [cumSteps_succ, flatVHat_cumSteps_add hK t le_rfl (hK t) i,
        flatVHat_cumSteps_add hK t (hK t) le_rfl i]; exact localVHat_mono_k t (hK t) i j
    have hbd := (flatVHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := K) hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K (t + 1)) i j).2
    have hlo := eps_sq_le_flatVHatBar (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (β₂ := β₂) (ε := ε) (K := K) (g := g) hN (cumSteps K t) j
    nlinarith [sq_nonneg ((V (cumSteps K t + 1) i - b t) - (b t - V (cumSteps K t) i))]
  have hdisp : 2 * ∑ t ∈ Finset.range T, ∑ i : Fin N, (b t - V (cumSteps K t) i) ^ 2 ≤
      2 * (N : ℝ) * ((N : ℝ) - 1) * M ^ 2 := by
    cases T with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : ∑ i : Fin N, (b 0 - V (cumSteps K 0) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [V, b, cumSteps_zero, flatVHatBar_zero hN]
      rw [h0, add_zero]
      have hst : ∀ τ : ℕ, ∑ i : Fin N, (b (τ + 1) - V (cumSteps K (τ + 1)) i) ^ 2 ≤
          (N : ℝ) * ((N : ℝ) - 1) * (b (τ + 1) - b τ) ^ 2 := fun τ ↦ by
        rw [show ∑ i : Fin N, (b (τ + 1) - V (cumSteps K (τ + 1)) i) ^ 2 =
          ∑ i : Fin N, (V (cumSteps K (τ + 1)) i - b (τ + 1)) ^ 2 from
          Finset.sum_congr rfl fun _ _ ↦ by ring]
        simpa only [V, b, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply] using
          sum_sq_sub_avg_le hN (fun i ↦ V (cumSteps K (τ + 1)) i) (b τ) (fun i ↦ by
            dsimp only [V, b]; rw [cumSteps_succ]
            exact flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK τ (hK τ) le_rfl i j)
      have hsq : ∑ τ ∈ Finset.range m, (b (τ + 1) - b τ) ^ 2 ≤ M ^ 2 :=
        (Finset.sum_sq_le_sq_sum_of_nonneg fun τ _ ↦ sub_nonneg.mpr
          (flatVHatBar_mono hN hK (cumSteps_mono K (Nat.le_succ τ)) j)).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun τ _ ↦ sub_nonneg.mpr
            (flatVHatBar_mono hN hK (cumSteps_mono K (Nat.le_succ τ)) j)) (hbt m) 2)
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun τ _ ↦ hst τ).trans_eq
        (Finset.mul_sum ..).symm) (by positivity)).trans ?_
      exact (by ring : 2 * ((N : ℝ) * ((N : ℝ) - 1) * _) =
        2 * (N : ℝ) * ((N : ℝ) - 1) * _).trans_le (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hround t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hf := mul_le_mul_of_nonneg_left (hbt T) (show (0 : ℝ) ≤ 2 * (N : ℝ) * M by positivity)
  nlinarith

/-- Cumulative squared `L²` step-to-step variation bounded with factor `2 * N ^ 2`. -/
theorem sum_sum_norm_sq_flatVHat_diff_le_two_mul_sq (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦
    sum_Icc_sq_flatVHat_diff_coord_le hN hK hβ₂0 hβ₂1 hε hεG hg T j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Cumulative squared `L²` step-to-step variation bounded with factor `2 * N * (2 * N - 1)`. -/
theorem sum_sum_norm_sq_flatVHat_diff_le (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T), ∑ i : Fin N,
      ‖flatVHat mom sync x0 α β₁ β₂ ε K g r i -
        flatVHat mom sync x0 α β₁ β₂ ε K g (r - 1) i‖ ^ 2 ≤
      2 * (N : ℝ) * (2 * (N : ℝ) - 1) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 :=
  (sum_sum_norm_sq_flatVHat_diff_le_two_mul_sq hN hK hβ₂0 hβ₂1 hε hεG hg T).trans (by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hm := mul_le_mul_of_nonneg_right
      (show 2 * (N : ℝ) ^ 2 ≤ 2 * (N : ℝ) * (2 * (N : ℝ) - 1) by nlinarith)
      (show 0 ≤ (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 by positivity); linarith)
end

/-- Momentum-difference vector `Ũ_r` appearing in the one-step decomposition of `flatZ`. -/
noncomputable def flatMomentumDiff (mom : MomentumStrategy) (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
    (hadamard (flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i)
        (flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i) -
      hadamard (localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i)
        (flatTheta mom sync x0 α β₁ β₂ ε K g r i)))

theorem flatMomentumDiff_def (mom : MomentumStrategy) (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    flatMomentumDiff mom sync x0 α β₁ β₂ ε K g r =
      (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
        (hadamard (flatM mom sync x0 α β₁ β₂ ε K g (r - 1) i)
            (flatTheta mom sync x0 α β₁ β₂ ε K g (r - 1) i) -
          hadamard (localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i)
            (flatTheta mom sync x0 α β₁ β₂ ε K g r i))) := rfl

private noncomputable def flatMomentumDiffCore (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (r : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (N : ℝ)) • ∑ i : Fin N,
    (hadamard (flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i)
        (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i) -
      hadamard (localM .syncAverage sync x0 α β₁ β₂ ε K g (adapRound K r)
        (adapLocalStep K r - 1) i) (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i))

section
include hN hK hβ₁0 hβ₁1 hε hεG hg

private theorem abs_flatMomentumDiffCore_step_le (t : ℕ) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ K t)
    (j : Fin d) :
    |flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j| ≤
      (G_inf / (2 * ε ^ 3)) *
        (flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K t + k - 1) j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hG : 0 ≤ G_inf := hε.le.trans hεG
  let V := fun r i ↦ flatVHat .syncAverage sync x0 α β₁ β₂ ε K g r i j
  let Vb := fun r ↦ flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g r j
  have hp : cumSteps K t + k - 1 = cumSteps K t + (k - 1) := by omega
  simp only [flatMomentumDiffCore, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
    adapRound_cumSteps_add hK t (by omega) hk2,
    adapLocalStep_cumSteps_add hK t (by omega) hk2]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i ↦ (G_inf / (2 * ε ^ 3)) *
      (V (cumSteps K t + k) i - V (cumSteps K t + k - 1) i)) fun i _ ↦ ?_))
    (by positivity)).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]; ring)
  rw [PiLp.sub_apply, hadamard_apply, hadamard_apply, hp,
    flatM_cumSteps_add hK t (by omega) (by omega) i, ← mul_sub, abs_mul]
  have hnn := flatVHat_step_nonneg (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (g := g) hK t hk1 hk2 i j
  rw [hp] at hnn
  have hlip : |1 / Real.sqrt (V (cumSteps K t + (k - 1)) i) -
      1 / Real.sqrt (V (cumSteps K t + k) i)| ≤
      (1 / (2 * ε ^ 3)) * (V (cumSteps K t + k) i - V (cumSteps K t + (k - 1)) i) := by
    rw [← abs_of_nonneg hnn]
    exact abs_inv_sqrt_sub_le hε (eps_sq_le_flatVHat hN _ i j) (eps_sq_le_flatVHat hN _ i j)
  have hm := mul_le_mul (abs_localM_le (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α)
    (β₂ := β₂) (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg t (k - 1) i j) hlip (abs_nonneg _) hG
  rw [← mul_assoc, mul_one_div] at hm; simpa only [V, flatTheta_def, vecInvSqrt_apply] using hm

private theorem flatMomentumDiffCore_inner_l1_le (t : ℕ) (j : Fin d) :
    ∑ k ∈ Finset.Icc 2 (K t),
      |flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j| ≤
      (G_inf / (2 * ε ^ 3)) *
        (flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) j -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) j) := by
  refine ((Finset.sum_le_sum fun k hk ↦ abs_flatMomentumDiffCore_step_le hN hK hβ₁0 hβ₁1 hε hεG hg t
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 j).trans_eq (Finset.mul_sum ..).symm).trans_eq
    ?_
  rw [sum_Icc_two_flatVHatBar_sub hK t j]

private theorem flatMomentumDiffCore_inner_le (t : ℕ) (j : Fin d) :
    ∑ k ∈ Finset.Icc 2 (K t),
      (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) *
        (flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (t + 1)) j -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K t + 1) j) ^ 2 := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  let Vb := fun r ↦ flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g r j
  have hterm : ∀ k ∈ Finset.Icc 2 (K t),
      (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K t + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) * (Vb (cumSteps K t + k) - Vb (cumSteps K t + k - 1)) ^ 2 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hw := abs_flatMomentumDiffCore_step_le (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
      hN hK hβ₁0 hβ₁1 hε hεG hg t hk.1 hk.2 j
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hw 2; rw [sq_abs] at hsq
    exact hsq.trans_eq (by dsimp only [Vb]; ring)
  refine ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sum_Icc_two_flatVHatBar_sub hK t j]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k hk ↦ sub_nonneg.mpr
    (flatVHatBar_mono hN hK (by rw [Finset.mem_Icc] at hk; omega) j)

private theorem flatMomentumDiffCore_boundary_le (τ : ℕ) (j : Fin d) :
    |flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + 1) j| ≤
      (G_inf / (2 * ε ^ 3)) * ((2 * ((N : ℝ) - 1) / (N : ℝ)) *
          (flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1)) j -
            flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K τ) j) +
        (flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + 1) j -
          flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1)) j)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hG : 0 ≤ G_inf := hε.le.trans hεG
  let V := fun r i ↦ flatVHat .syncAverage sync x0 α β₁ β₂ ε K g r i j
  let Θ := fun r i ↦ flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i j
  let Vb := fun r ↦ flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g r j
  let b := fun t ↦ Vb (cumSteps K t)
  let c : ℝ := flatThetaBar .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1)) j
  let m := fun i ↦ flatM .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1)) i j
  let mBar : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, m i
  have hm0 : ∀ i : Fin N, localM .syncAverage sync x0 α β₁ β₂ ε K g (τ + 1) 0 i j = mBar :=
    fun _ ↦ by
      rw [localM_zero, initLocalState_m, roundState_succ, serverUpdate_m]
      simp only [mBar, m, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
      congr 1; exact Finset.sum_congr rfl fun i' _ ↦ by
        rw [cumSteps_succ, flatM_cumSteps_add hK τ (hK τ) le_rfl i', localM_def, localTrace_def]
  have hw_eq : flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + 1) j =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (m i * (Θ (cumSteps K (τ + 1)) i - c) + mBar * (c - Θ (cumSteps K (τ + 1) + 1) i)) := by
    simp only [flatMomentumDiffCore, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
      adapRound_cumSteps_add hK (τ + 1) le_rfl (hK (τ + 1)),
      adapLocalStep_cumSteps_add hK (τ + 1) le_rfl (hK (τ + 1)),
      Nat.sub_self, Nat.add_sub_cancel, PiLp.sub_apply, hadamard_apply]
    simp_rw [hm0]; congr 1
    have hmc : ∑ i : Fin N, (m i * c - mBar * c) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; simp only [mBar]; field_simp [hNpos.ne']; ring
    have hd : ∑ i : Fin N, (m i * (Θ (cumSteps K (τ + 1)) i - c) +
          mBar * (c - Θ (cumSteps K (τ + 1) + 1) i)) -
        ∑ i : Fin N, (m i * Θ (cumSteps K (τ + 1)) i - mBar * Θ (cumSteps K (τ + 1) + 1) i) =
        - ∑ i : Fin N, (m i * c - mBar * c) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [m, Θ] at hd hmc ⊢; linarith
  have hmB : |mBar| ≤ G_inf := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_flatM_le hN hβ₁0 hβ₁1 hG hg _ i j))
      (by positivity)).trans_eq (by simp [hNpos.ne'])
  rw [hw_eq, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  have hsa : |∑ i : Fin N, (m i * (Θ (cumSteps K (τ + 1)) i - c) +
        mBar * (c - Θ (cumSteps K (τ + 1) + 1) i))| ≤ (G_inf / (2 * ε ^ 3)) *
      ((∑ i : Fin N, |V (cumSteps K (τ + 1)) i - b (τ + 1)|) +
        (∑ i : Fin N, |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)|)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hm_i : |m i| ≤ G_inf := abs_flatM_le hN hβ₁0 hβ₁1 hG hg _ i j
    have hl1 : |Θ (cumSteps K (τ + 1)) i - c| ≤
        (1 / (2 * ε ^ 3)) * |V (cumSteps K (τ + 1)) i - b (τ + 1)| := by
      rw [abs_sub_comm (V _ i)]
      exact abs_inv_sqrt_sub_le hε (eps_sq_le_flatVHat hN _ i j) (eps_sq_le_flatVHatBar hN _ j)
    have hl2 : |c - Θ (cumSteps K (τ + 1) + 1) i| ≤
        (1 / (2 * ε ^ 3)) * |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)| :=
      abs_inv_sqrt_sub_le hε (eps_sq_le_flatVHatBar hN _ j) (eps_sq_le_flatVHat hN _ i j)
    have ha1 := mul_le_mul hm_i hl1 (abs_nonneg _) hG
    have ha2 := mul_le_mul hmB hl2 (abs_nonneg _) hG
    rw [← abs_mul] at ha1 ha2
    have htri := abs_add_le (m i * (Θ (cumSteps K (τ + 1)) i - c))
      (mBar * (c - Θ (cumSteps K (τ + 1) + 1) i))
    have hc : G_inf * ((1 / (2 * ε ^ 3)) * |V (cumSteps K (τ + 1)) i - b (τ + 1)|) +
        G_inf * ((1 / (2 * ε ^ 3)) * |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)|) =
        (G_inf / (2 * ε ^ 3)) * (|V (cumSteps K (τ + 1)) i - b (τ + 1)| +
          |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)|) := by ring
    dsimp only [m] at htri ⊢; linarith
  have hd1 : ∑ i : Fin N, |V (cumSteps K (τ + 1)) i - b (τ + 1)| ≤
      2 * ((N : ℝ) - 1) * (b (τ + 1) - b τ) := by
    simpa only [V, b, Vb, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply] using
      sum_abs_sub_avg_le hN (fun i ↦ V (cumSteps K (τ + 1)) i) (b τ) (fun i ↦ by
        dsimp only [V, b, Vb]; rw [cumSteps_succ]
        exact flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK τ (hK τ) le_rfl i j)
  have hd2 : ∑ i : Fin N, |V (cumSteps K (τ + 1) + 1) i - b (τ + 1)| =
      (N : ℝ) * (Vb (cumSteps K (τ + 1) + 1) - b (τ + 1)) := by
    have heq := sum_abs_sub_lower_eq hN (fun i ↦ V (cumSteps K (τ + 1) + 1) i) (b (τ + 1))
      (fun i ↦ flatVHatBar_cumSteps_le_flatVHat_cumSteps_add hN hK (τ + 1) le_rfl (hK (τ + 1)) i j)
    rw [show (1 / (N : ℝ)) * ∑ i : Fin N, V (cumSteps K (τ + 1) + 1) i = Vb (cumSteps K (τ + 1) + 1)
      by simp only [V, Vb, flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply],
      abs_of_nonneg (sub_nonneg.mpr (flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j))] at heq
    exact heq
  have hstep := mul_le_mul_of_nonneg_left
    (hsa.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2.le) (by positivity)))
    (one_div_nonneg.mpr hNpos.le)
  exact hstep.trans_eq (by dsimp only [b, Vb]; field_simp [hNpos.ne', hε.ne'])

omit hN hβ₁0 hβ₁1 hε hεG hg in
private theorem flatMomentumDiffCore_zero_one (j : Fin d) :
    flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K 0 + 1) j = 0 := by
  rw [flatMomentumDiffCore, adapRound_cumSteps_add hK 0 le_rfl (hK 0),
    adapLocalStep_cumSteps_add hK 0 le_rfl (hK 0)]
  simp [cumSteps_zero, localM_zero, initLocalState_m, roundState_zero, initServerState_m,
    hadamard_def]

include hβ₂0 hβ₂1

/-- Sharpened cumulative `L¹` bound on `flatMomentumDiff` for `mom = .syncAverage`. -/
theorem sum_norm_l1_flatMomentumDiff_le (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖WithLp.toLp 1 (flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K g r).ofLp‖ ≤
      |α * β₁ / (1 - β₁)| * (G_inf / (2 * ε ^ 3)) *
        ((3 * (N : ℝ) - 2) / (N : ℝ)) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  have hM : 0 ≤ G_inf ^ 2 - ε ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hε.le hεG 2)
  rw [show ∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖WithLp.toLp 1 (flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K g r).ofLp‖ =
      |α * β₁ / (1 - β₁)| * ∑ r ∈ Finset.Icc 1 (cumSteps K T),
        ‖WithLp.toLp 1 (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g r).ofLp‖ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [flatMomentumDiff_def, ← flatMomentumDiffCore, WithLp.ofLp_smul, WithLp.toLp_smul,
      norm_smul, Real.norm_eq_abs]]
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp_rw [norm_toLp_one_eq_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ (G_inf / (2 * ε ^ 3)) *
    (((3 * (N : ℝ) - 2) / (N : ℝ)) * (G_inf ^ 2 - ε ^ 2))) fun j _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  let Vb := fun r ↦ flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g r j
  let b := fun t ↦ Vb (cumSteps K t); let Δ := fun t ↦ b (t + 1) - b t
  let aN : ℝ := 2 * ((N : ℝ) - 1) / (N : ℝ); have haN : 0 ≤ aN := by positivity
  have hΔ : ∀ t : ℕ, 0 ≤ Δ t := fun t ↦ sub_nonneg.mpr
    (flatVHatBar_mono hN hK (cumSteps_mono K (Nat.le_succ t)) j)
  have hsumΔ : ∀ n : ℕ, ∑ t ∈ Finset.range n, Δ t ≤ G_inf ^ 2 - ε ^ 2 := fun n ↦ by
    rw [Finset.sum_range_sub b n,
      show b 0 = ε ^ 2 by simp [b, Vb, cumSteps_zero, flatVHatBar_zero hN]]
    linarith [(flatVHatBar_bounds (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (K := K) hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K n) j).2]
  have hzero : ∑ k ∈ Finset.Icc 1 (K 0),
      |flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K 0 + k) j| ≤
      (G_inf / (2 * ε ^ 3)) * Δ 0 := by
    rw [sum_Icc_one_eq_add_two (hK 0), flatMomentumDiffCore_zero_one hK j, abs_zero, zero_add]
    refine (flatMomentumDiffCore_inner_l1_le hN hK hβ₁0 hβ₁1 hε hεG hg 0 j).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : b 0 ≤ Vb (cumSteps K 0 + 1) := flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j
    dsimp only [Δ, b, Vb] at *; linarith
  have hsucc : ∀ τ : ℕ, ∑ k ∈ Finset.Icc 1 (K (τ + 1)),
      |flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + k) j| ≤
      (G_inf / (2 * ε ^ 3)) * (aN * Δ τ + Δ (τ + 1)) := fun τ ↦ by
    rw [sum_Icc_one_eq_add_two (hK (τ + 1))]
    have hb := flatMomentumDiffCore_boundary_le (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
      hN hK hβ₁0 hβ₁1 hε hεG hg τ j
    have hi := flatMomentumDiffCore_inner_l1_le (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
      hN hK hβ₁0 hβ₁1 hε hεG hg (τ + 1) j
    dsimp only [aN, Δ, b, Vb] at hb hi ⊢; linarith
  rw [sum_Icc_cumSteps_eq hK T]; cases T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (by linarith) hNpos.le) hM)
  | succ m =>
    rw [Finset.sum_range_succ']
    have hs1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.range m) ↦ hsucc τ
    rw [← Finset.mul_sum] at hs1
    refine (by linarith : _ ≤ (G_inf / (2 * ε ^ 3)) *
      ((∑ τ ∈ Finset.range m, (aN * Δ τ + Δ (τ + 1))) + Δ 0)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht1 : ∑ τ ∈ Finset.range m, Δ (τ + 1) + Δ 0 = ∑ t ∈ Finset.range (m + 1), Δ t :=
      (Finset.sum_range_succ' Δ m).symm
    rw [add_assoc, ht1]
    have hm1 := mul_le_mul_of_nonneg_left (hsumΔ m) haN
    have hm2 := hsumΔ (m + 1)
    have hcomb : aN * (G_inf ^ 2 - ε ^ 2) + (G_inf ^ 2 - ε ^ 2) =
        ((3 * (N : ℝ) - 2) / (N : ℝ)) * (G_inf ^ 2 - ε ^ 2) := by
      dsimp only [aN]; field_simp [hNpos.ne']; ring
    linarith

/-- Sharpened cumulative squared-norm bound on `flatMomentumDiff` for `mom = .syncAverage`. -/
theorem sum_norm_sq_flatMomentumDiff_le (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K g r‖ ^ 2 ≤
      (α * β₁ / (1 - β₁)) ^ 2 * (G_inf ^ 2 / (4 * ε ^ 6)) *
        ((20 / 11 : ℝ) * (N : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  rw [show ∑ r ∈ Finset.Icc 1 (cumSteps K T),
      ‖flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K g r‖ ^ 2 =
      (α * β₁ / (1 - β₁)) ^ 2 * ∑ r ∈ Finset.Icc 1 (cumSteps K T),
        ‖flatMomentumDiffCore sync x0 α β₁ β₂ ε K g r‖ ^ 2 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [flatMomentumDiff_def, ← flatMomentumDiffCore, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs], mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ (G_inf ^ 2 / (4 * ε ^ 6)) *
    ((20 / 11 : ℝ) * (N : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)) fun j _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  let Vb := fun r ↦ flatVHatBar .syncAverage sync x0 α β₁ β₂ ε K g r j
  let b := fun t ↦ Vb (cumSteps K t); let Δ := fun t ↦ b (t + 1) - b t
  let aN : ℝ := 2 * ((N : ℝ) - 1) / (N : ℝ); have haN : 0 ≤ aN := by positivity
  have hΔ : ∀ t : ℕ, 0 ≤ Δ t := fun t ↦ sub_nonneg.mpr
    (flatVHatBar_mono hN hK (cumSteps_mono K (Nat.le_succ t)) j)
  have hsumΔ : ∑ t ∈ Finset.range T, Δ t ≤ G_inf ^ 2 - ε ^ 2 := by
    rw [Finset.sum_range_sub b T,
      show b 0 = ε ^ 2 by simp [b, Vb, cumSteps_zero, flatVHatBar_zero hN]]
    linarith [(flatVHatBar_bounds (mom := .syncAverage) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (K := K) hN hβ₂0 hβ₂1 hε hεG hg (cumSteps K T) j).2]
  have hzero : ∑ k ∈ Finset.Icc 1 (K 0),
      (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K 0 + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) * (Δ 0) ^ 2 := by
    rw [sum_Icc_one_eq_add_two (hK 0), flatMomentumDiffCore_zero_one hK j,
      zero_pow two_ne_zero, zero_add]
    refine (flatMomentumDiffCore_inner_le hN hK hβ₁0 hβ₁1 hε hεG hg 0 j).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : b 0 ≤ Vb (cumSteps K 0 + 1) := flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j
    have h2 : Vb (cumSteps K 0 + 1) ≤ b 1 := flatVHatBar_mono hN hK
      (by rw [cumSteps_succ K 0]; have := hK 0; omega) j
    dsimp only [Δ, b, Vb] at *; nlinarith
  have hsucc : ∀ τ : ℕ, ∑ k ∈ Finset.Icc 1 (K (τ + 1)),
      (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + k) j) ^ 2 ≤
      (G_inf ^ 2 / (4 * ε ^ 6)) *
        (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2) := fun τ ↦ by
    rw [sum_Icc_one_eq_add_two (hK (τ + 1))]
    set δ₁ : ℝ := Vb (cumSteps K (τ + 1) + 1) - b (τ + 1)
    set δ₂ : ℝ := b (τ + 2) - Vb (cumSteps K (τ + 1) + 1)
    have hδ₁ : 0 ≤ δ₁ := sub_nonneg.mpr (flatVHatBar_mono hN hK (Nat.le_add_right _ 1) j)
    have hδ₂ : 0 ≤ δ₂ := sub_nonneg.mpr (flatVHatBar_mono hN hK
      (by rw [cumSteps_succ K (τ + 1)]; have := hK (τ + 1); omega) j)
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      (flatMomentumDiffCore_boundary_le (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
        hN hK hβ₁0 hβ₁1 hε hεG hg τ j) 2
    rw [sq_abs] at hsq
    have hw_sq : (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + 1) j) ^ 2 ≤
        (G_inf ^ 2 / (4 * ε ^ 6)) * (aN * Δ τ + δ₁) ^ 2 := by
      dsimp only [aN, Δ, b, Vb, δ₁] at *; exact hsq.trans_eq (by ring)
    have hr2 := flatMomentumDiffCore_inner_le (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
      hN hK hβ₁0 hβ₁1 hε hεG hg (τ + 1) j
    have hcomb : (aN * Δ τ + δ₁) ^ 2 + δ₂ ^ 2 ≤
        aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) + (Δ (τ + 1)) ^ 2 := by
      rw [show Δ (τ + 1) = δ₁ + δ₂ by dsimp only [δ₁, δ₂, Δ]; ring]
      nlinarith [mul_nonneg (mul_nonneg haN (hΔ τ)) hδ₂, mul_nonneg hδ₁ hδ₂]
    have hadd : (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + 1) j) ^ 2 +
        ∑ k ∈ Finset.Icc 2 (K (τ + 1)),
          (flatMomentumDiffCore sync x0 α β₁ β₂ ε K g (cumSteps K (τ + 1) + k) j) ^ 2 ≤
        (G_inf ^ 2 / (4 * ε ^ 6)) * ((aN * Δ τ + δ₁) ^ 2 + δ₂ ^ 2) := by linarith
    exact hadd.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
  rw [sum_Icc_cumSteps_eq hK T]; cases T with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    have hs1 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.range m) ↦ hsucc τ
    rw [← Finset.mul_sum] at hs1
    exact (by linarith : _ ≤ (G_inf ^ 2 / (4 * ε ^ 6)) *
      ((∑ τ ∈ Finset.range m, (aN ^ 2 * (Δ τ) ^ 2 + 2 * aN * Δ τ * Δ (τ + 1) +
        (Δ (τ + 1)) ^ 2)) + (Δ 0) ^ 2)).trans
      (mul_le_mul_of_nonneg_left (sum_round_quad_le hN hΔ m hsumΔ) (by positivity))
end
end CumulativeVariation

end Papers.arxiv_2309_09719

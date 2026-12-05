module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v1),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import PaperLib.Optimization.Convex.NormedConvexDuality
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Core Theory of Dual Averaging with D-Adaptation

Formalization of Dual Averaging with D-Adaptation (`alg:mainalg`), the modified regularized
AdaGrad-Norm stepsize (`eq:g-lr`), and the core theoretical lemmas and distance lower bounds in
`opt2022.tex` (`arXiv:2301.07733v1`).

## Main declarations

- **Subgradient selection, Lipschitz & Jensen bounds**:
  `Papers.arxiv_2301_07733.exists_subgrad_selector`,
  `Papers.arxiv_2301_07733.norm_subgrad_le_of_lipschitzWith`,
  `Papers.arxiv_2301_07733.f_weightedAvg_sub_le`.
- **General weighted dual-averaging inner-product & regret bounds**:
  `Papers.arxiv_2301_07733.inner_sum_eq`,
  `Papers.arxiv_2301_07733.inner_sum_eq_of_const_step`,
  `Papers.arxiv_2301_07733.inner_sum_eq_of_const_step_one`,
  `Papers.arxiv_2301_07733.weighted_suboptimality_le`,
  `Papers.arxiv_2301_07733.distCand_le_dist`,
  `Papers.arxiv_2301_07733.norm_direction_succ_le`.
- **Adaptive gradient sum bounds**:
  `Papers.arxiv_2301_07733.sum_norm_sq_div_sqrt_add_le`,
  `Papers.arxiv_2301_07733.sum_regStepSize_mul_norm_sq_le`.
- **Dual Averaging with D-Adaptation sequences & core bounds**:
  `Papers.arxiv_2301_07733.daDir`, `Papers.arxiv_2301_07733.daStepSize`,
  `Papers.arxiv_2301_07733.daDistCand`, `Papers.arxiv_2301_07733.daDistBound`,
  `Papers.arxiv_2301_07733.daIterate`, `Papers.arxiv_2301_07733.daGrad`,
  `Papers.arxiv_2301_07733.daAvgIterate`, `Papers.arxiv_2301_07733.norm_daDir_succ_le`,
  `Papers.arxiv_2301_07733.daDistBound_le_dist`,
  `Papers.arxiv_2301_07733.sum_daStepSize_mul_norm_sq_le`,
  `Papers.arxiv_2301_07733.sum_daDistBound_mul_suboptimality_le`,
  `Papers.arxiv_2301_07733.daRegDir`, `Papers.arxiv_2301_07733.daRegStepSize`,
  `Papers.arxiv_2301_07733.daRegDistCand`, `Papers.arxiv_2301_07733.daRegDistBound`,
  `Papers.arxiv_2301_07733.daRegIterate`, `Papers.arxiv_2301_07733.daRegGrad`,
  `Papers.arxiv_2301_07733.daRegAvgIterate`, `Papers.arxiv_2301_07733.norm_daRegDir_succ_le`,
  `Papers.arxiv_2301_07733.daRegDistBound_le_dist`,
  `Papers.arxiv_2301_07733.two_div_daRegStepSize_add_sum_le`,
  `Papers.arxiv_2301_07733.sum_daRegDistBound_mul_suboptimality_le`.

## Source correspondence

- `alg:mainalg` (`opt2022.tex:91-122`): `daIterate`, `daGrad`, `daDir`, `daStepSize`,
  `daDistCand`, `daDistBound`, `daAvgIterate`, `f_weightedAvg_sub_le`.
- `eq:g-lr` (`opt2022.tex:167-169`): `daRegIterate`, `daRegGrad`, `daRegDir`, `daRegStepSize`,
  `daRegDistCand`, `daRegDistBound`, `daRegAvgIterate`.
- `lem:ip-expansion` (`opt2022.tex:613-645`): `inner_sum_eq`, `inner_sum_eq_of_const_step_one`,
  `inner_sum_eq_of_const_step`.
- `lem:key` (`opt2022.tex:647-671`): `weighted_suboptimality_le`.
- `thm:D-lower-bound` (`opt2022.tex:673-700`): `distCand_le_dist`, `daDistBound_le_dist`,
  `daRegDistBound_le_dist`.
- `lem:snp1-bound` (`opt2022.tex:701-727`): `norm_direction_succ_le`, `norm_daDir_succ_le`,
  `norm_daRegDir_succ_le`.
- `prop:gradient-bound` (`opt2022.tex:729-739, 793-797, 956-958`):
  `sum_norm_sq_div_sqrt_add_le`, `sum_regStepSize_mul_norm_sq_le`,
  `sum_daStepSize_mul_norm_sq_le`, `two_div_daRegStepSize_add_sum_le`.
- `lem:putting-together` (`opt2022.tex:741-770`): `sum_daDistBound_mul_suboptimality_le`,
  `sum_daRegDistBound_mul_suboptimality_le`.

## Formalization Notes

None in this module (the non-asymptotic rate discrepancy in `thm:main_nonasymp` is treated in
`Papers.arxiv_2301_07733.NonAsymptotic`).
-/

public section

open Finset
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2301_07733

/-! ### Subgradient selectors, Lipschitz bounds, and weighted Jensen inequality -/

section SubgradientHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every globally convex real-valued function on a finite-dimensional real inner product space
admits a global Hilbert subgradient selector. -/
theorem exists_subgrad_selector [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ∃ g : E → E, ∀ x, g x ∈ Optimization.hilbertSubdiff f x := by
  classical
  have hex : ∀ x : E, ∃ p : E, ∀ y ∈ Set.univ, f x + inner ℝ (y - x) p ≤ f y :=
    fun x ↦ ConvexOn.exists_forall_add_inner_le isOpen_univ hf (Set.mem_univ x)
  refine ⟨fun x ↦ Classical.choose (hex x), fun x ↦ ?_⟩
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [real_inner_comm]
  exact Classical.choose_spec (hex x) y (Set.mem_univ y)

/-- Every Hilbert subgradient of a globally `G`-Lipschitz function has norm at most `G`. -/
theorem norm_subgrad_le_of_lipschitzWith {f : E → ℝ} {G : ℝ≥0} (hlip : LipschitzWith G f)
    {x p : E} (hp : p ∈ Optimization.hilbertSubdiff f x) : ‖p‖ ≤ (G : ℝ) :=
  Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hlip x (Set.mem_univ x) p hp

end SubgradientHelpers

section WeightedJensen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Jensen suboptimality bound for weighted iterate averages**: for any globally convex `f`,
nonnegative weights `w` with positive sum, and reference value `fStar`,
`f ((∑ k ≤ n, w k)⁻¹ • ∑ k ≤ n, w k • x k) - fStar
  ≤ (∑ k ≤ n, w k)⁻¹ * ∑ k ≤ n, w k * (f (x k) - fStar)`. -/
theorem f_weightedAvg_sub_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : ℕ → E} {w : ℕ → ℝ} {fStar : ℝ} {n : ℕ}
    (hw : ∀ k ∈ range (n + 1), 0 ≤ w k)
    (hsum : 0 < ∑ k ∈ range (n + 1), w k) :
    f ((∑ k ∈ range (n + 1), w k)⁻¹ • ∑ k ∈ range (n + 1), w k • x k) - fStar ≤
      (∑ k ∈ range (n + 1), w k)⁻¹ * ∑ k ∈ range (n + 1), w k * (f (x k) - fStar) := by
  have hj := hf.map_centerMass_le hw hsum (p := x) (fun k _ ↦ Set.mem_univ (x k))
  simp only [Finset.centerMass, Function.comp_apply, smul_eq_mul] at hj
  have hrhs :
      (∑ k ∈ range (n + 1), w k)⁻¹ * ∑ k ∈ range (n + 1), w k * (f (x k) - fStar) =
        (∑ k ∈ range (n + 1), w k)⁻¹ * (∑ k ∈ range (n + 1), w k * f (x k)) - fStar := by
    have hsplit :
        ∑ k ∈ range (n + 1), w k * (f (x k) - fStar) =
          (∑ k ∈ range (n + 1), w k * f (x k)) - (∑ k ∈ range (n + 1), w k) * fStar := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, mul_sub, ← mul_assoc, inv_mul_cancel₀ hsum.ne', one_mul]
  linarith

end WeightedJensen

/-! ### General weighted dual-averaging identities and bounds -/

section GeneralTheory

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Candidate distance lower bound `dHat_{n+1}` for general weighted dual averaging. -/
noncomputable def distCand (s g : ℕ → E) (γ lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  (γ (k + 1) * ‖s (k + 1)‖ ^ 2 - ∑ i ∈ range (k + 1), γ i * lam i ^ 2 * ‖g i‖ ^ 2) /
    (2 * ‖s (k + 1)‖)

/-- Definitional unfolding of `distCand`. -/
theorem distCand_def (s g : ℕ → E) (γ lam : ℕ → ℝ) (k : ℕ) :
    distCand s g γ lam k =
      (γ (k + 1) * ‖s (k + 1)‖ ^ 2 - ∑ i ∈ range (k + 1), γ i * lam i ^ 2 * ‖g i‖ ^ 2) /
        (2 * ‖s (k + 1)‖) := by
  rw [distCand]

/-- **Direction norm bound**: if `distCand s g γ lam n ≤ d_{n+1}` with `d_{n+1} > 0` and
`γ (n + 1) > 0`, then
`‖s (n + 1)‖ ≤ 2 * d_{n+1} / γ (n + 1) + (∑ k ≤ n, γ k * lam k ^ 2 * ‖g k‖ ^ 2) / (2 * d_{n+1})`. -/
theorem norm_direction_succ_le {s g : ℕ → E} {γ lam : ℕ → ℝ} {dNext : ℝ} (n : ℕ)
    (hdPos : 0 < dNext) (hγPos : 0 < γ (n + 1)) (hγNonneg : ∀ k ≤ n, 0 ≤ γ k)
    (hdCand : distCand s g γ lam n ≤ dNext) :
    ‖s (n + 1)‖ ≤
      2 * dNext / γ (n + 1) + (∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2) / (2 * dNext) := by
  have hmul :
      (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2 ≤
        dNext * ‖s (n + 1)‖ := by
    by_cases hsZero : ‖s (n + 1)‖ = 0
    · have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2 :=
        sum_nonneg fun k hk ↦
          mul_nonneg (mul_nonneg (hγNonneg k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (sq_nonneg _)) (sq_nonneg _)
      rw [hsZero]
      linarith
    · have hsPos : 0 < 2 * ‖s (n + 1)‖ :=
        mul_pos two_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsZero))
      have hdiv := (div_le_iff₀ hsPos).mp (by simpa [distCand_def] using hdCand)
      linarith
  have hquad :
      0 ≤ 2 * (dNext / Real.sqrt (γ (n + 1)) - Real.sqrt (γ (n + 1)) / 2 * ‖s (n + 1)‖) ^ 2 :=
    mul_nonneg zero_le_two (sq_nonneg _)
  have hsq :
      2 * dNext * ‖s (n + 1)‖ ≤
        2 * dNext ^ 2 / γ (n + 1) + (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 := by
    have hsqrt_sq : Real.sqrt (γ (n + 1)) ^ 2 = γ (n + 1) := Real.sq_sqrt hγPos.le
    have hsqrt_ne : Real.sqrt (γ (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hγPos).ne'
    have hexpand :
        2 * (dNext / Real.sqrt (γ (n + 1)) - Real.sqrt (γ (n + 1)) / 2 * ‖s (n + 1)‖) ^ 2 =
          2 * dNext ^ 2 / γ (n + 1) - 2 * dNext * ‖s (n + 1)‖ +
            (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 := by
      field_simp [hsqrt_ne]
      rw [hsqrt_sq]
      ring
    linarith
  have hd_step :
      dNext * ‖s (n + 1)‖ ≤
        2 * dNext ^ 2 / γ (n + 1) +
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2 := by
    linarith
  have hdiv :
      ‖s (n + 1)‖ ≤
        (2 * dNext ^ 2 / γ (n + 1) +
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2) / dNext :=
    (le_div_iff₀ hdPos).mpr (by rw [mul_comm]; exact hd_step)
  have hident :
      (2 * dNext ^ 2 / γ (n + 1) +
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2) / dNext =
        2 * dNext / γ (n + 1) +
          (∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2) / (2 * dNext) := by
    field_simp [hdPos.ne']
  rwa [hident] at hdiv

end NormedDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step expansion of the weighted squared norm `2⁻¹ * γ * ‖s‖ ^ 2`. -/
private lemma half_mul_norm_sq_step (γ₀ γ₁ lam : ℝ) (s g : E) :
    (1 / 2 : ℝ) * γ₁ * ‖s + lam • g‖ ^ 2 - (1 / 2 : ℝ) * γ₀ * ‖s‖ ^ 2 =
      lam * γ₀ * ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * γ₀ * lam ^ 2 * ‖g‖ ^ 2 +
        (1 / 2 : ℝ) * (γ₁ - γ₀) * ‖s + lam • g‖ ^ 2 := by
  have hnorm : ‖s + lam • g‖ ^ 2 = ‖s‖ ^ 2 + 2 * lam * ⟪g, s⟫_ℝ + lam ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm s g, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm]
  ring

/-- **Inner product expansion identity**: for any sequence `s` with `s 0 = 0` and
`s (k + 1) = s k + lam k • g k`,
`-∑ k ≤ n, γ k * lam k * ⟪g k, s k⟫ = -(γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2
  + ∑ k ≤ n, (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2
  + (1 / 2) * ∑ k ≤ n, (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2`. -/
theorem inner_sum_eq {s g : ℕ → E} {γ lam : ℕ → ℝ} (hs0 : s 0 = 0)
    (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    -(∑ k ∈ range (n + 1), γ k * lam k * ⟪g k, s k⟫_ℝ) =
      -(γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 +
        ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2 := by
  have htel :
      (1 / 2 : ℝ) * γ (n + 1) * ‖s (n + 1)‖ ^ 2 =
        ∑ k ∈ range (n + 1),
          (lam k * γ k * ⟪g k, s k⟫_ℝ + (1 / 2 : ℝ) * γ k * lam k ^ 2 * ‖g k‖ ^ 2 +
            (1 / 2 : ℝ) * (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2) := by
    have hsum :
        (1 / 2 : ℝ) * γ (n + 1) * ‖s (n + 1)‖ ^ 2 =
          ∑ k ∈ range (n + 1),
            ((1 / 2 : ℝ) * γ (k + 1) * ‖s (k + 1)‖ ^ 2 -
              (1 / 2 : ℝ) * γ k * ‖s k‖ ^ 2) := by
      rw [sum_range_sub (fun k ↦ (1 / 2 : ℝ) * γ k * ‖s k‖ ^ 2) (n + 1)]
      simp [hs0]
    rw [hsum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hs k]
    exact half_mul_norm_sq_step (γ k) (γ (k + 1)) (lam k) (s k) (g k)
  simp only [sum_add_distrib] at htel
  have hcomm :
      ∑ k ∈ range (n + 1), lam k * γ k * ⟪g k, s k⟫_ℝ =
        ∑ k ∈ range (n + 1), γ k * lam k * ⟪g k, s k⟫_ℝ :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hcomm] at htel
  have hhalf1 :
      ∑ k ∈ range (n + 1), (1 / 2 : ℝ) * γ k * lam k ^ 2 * ‖g k‖ ^ 2 =
        ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 :=
    sum_congr rfl fun k _ ↦ by ring
  have hhalf2 :
      ∑ k ∈ range (n + 1), (1 / 2 : ℝ) * (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hhalf1, hhalf2] at htel
  linarith

/-- Constant-stepsize specialization of `inner_sum_eq` with arbitrary weights `lam`. -/
theorem inner_sum_eq_of_const_step {s g : ℕ → E} {lam : ℕ → ℝ} {γc : ℝ} (hs0 : s 0 = 0)
    (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    -(γc * ∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ) =
      -(γc / 2) * ‖s (n + 1)‖ ^ 2 + (γc / 2) * ∑ k ∈ range (n + 1), lam k ^ 2 * ‖g k‖ ^ 2 := by
  have h := inner_sum_eq (γ := fun _ ↦ γc) hs0 hs n
  have h1 :
      ∑ k ∈ range (n + 1), γc * lam k * ⟪g k, s k⟫_ℝ =
        γc * ∑ k ∈ range (n + 1), lam k * ⟪g k, s k⟫_ℝ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have h2 :
      ∑ k ∈ range (n + 1), (γc / 2) * lam k ^ 2 * ‖g k‖ ^ 2 =
        (γc / 2) * ∑ k ∈ range (n + 1), lam k ^ 2 * ‖g k‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp only [sub_self, zero_mul, sum_const_zero, mul_zero, add_zero] at h
  rw [h1, h2] at h
  exact h

/-- Constant-stepsize specialization of `inner_sum_eq` with unit weights `lam k = 1`. -/
theorem inner_sum_eq_of_const_step_one {s g : ℕ → E} {γc : ℝ} (hs0 : s 0 = 0)
    (hs : ∀ k, s (k + 1) = s k + g k) (n : ℕ) :
    -(γc * ∑ k ∈ range (n + 1), ⟪g k, s k⟫_ℝ) =
      -(γc / 2) * ‖s (n + 1)‖ ^ 2 + (γc / 2) * ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 := by
  have h := inner_sum_eq_of_const_step (lam := fun _ ↦ (1 : ℝ)) (γc := γc) hs0
    (fun k ↦ by simpa using hs k) n
  simpa using h

/-- Telescope identity expressing `s (n + 1)` as the weighted sum of `g k`. -/
private lemma dir_eq_sum_smul {s g : ℕ → E} {lam : ℕ → ℝ} (hs0 : s 0 = 0)
    (hs : ∀ k, s (k + 1) = s k + lam k • g k) (n : ℕ) :
    s (n + 1) = ∑ k ∈ range (n + 1), lam k • g k := by
  induction n with
  | zero => simp [hs 0, hs0]
  | succ k ih => rw [hs (k + 1), sum_range_succ, ih]

/-- **Key weighted suboptimality inequality**: for nonincreasing `γ` and nonnegative weights `lam`,
`∑ k ≤ n, lam k * (f (x k) - f xStar) ≤ ‖x₀ - xStar‖ * ‖s (n + 1)‖
  + ∑ k ≤ n, (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 - (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2`. -/
theorem weighted_suboptimality_le {f : E → ℝ} {x s g : ℕ → E} {γ lam : ℕ → ℝ} {x₀ xStar : E}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx : ∀ k, x k = x₀ - γ k • s k)
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k) (hγ : ∀ k, γ (k + 1) ≤ γ k) (n : ℕ) :
    ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
      ‖x₀ - xStar‖ * ‖s (n + 1)‖ +
        ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 -
        (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 := by
  have hsub :
      ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
        ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ := by
    refine sum_le_sum fun k _ ↦ ?_
    have hk := Optimization.mem_hilbertSubdiff_iff.mp (hg k) xStar
    have hneg : f (x k) - f xStar ≤ ⟪g k, x k - xStar⟫_ℝ := by
      have hsub_inner : ⟪g k, xStar - x k⟫_ℝ = -⟪g k, x k - xStar⟫_ℝ := by
        rw [← neg_sub (x k) xStar, inner_neg_right]
      linarith
    exact mul_le_mul_of_nonneg_left hneg (hlam k)
  have hsplit :
      ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ =
        ⟪s (n + 1), x₀ - xStar⟫_ℝ - ∑ k ∈ range (n + 1), γ k * lam k * ⟪g k, s k⟫_ℝ := by
    rw [dir_eq_sum_smul hs0 hs n, sum_inner]
    have hterm :
        ∀ k ∈ range (n + 1),
          lam k * ⟪g k, x k - xStar⟫_ℝ =
            ⟪lam k • g k, x₀ - xStar⟫_ℝ - γ k * lam k * ⟪g k, s k⟫_ℝ := by
      intro k _
      rw [hx k, show x₀ - γ k • s k - xStar = (x₀ - xStar) - γ k • s k by abel,
        inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [sum_congr rfl hterm, sum_sub_distrib]
  have hcs : ⟪s (n + 1), x₀ - xStar⟫_ℝ ≤ ‖x₀ - xStar‖ * ‖s (n + 1)‖ := by
    rw [real_inner_comm]
    exact real_inner_le_norm (x₀ - xStar) (s (n + 1))
  have hip := inner_sum_eq (γ := γ) hs0 hs n
  have hnonpos :
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2 ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
    exact sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hγ k)) (sq_nonneg _)
  linarith

/-- **Initial distance lower bound**: `distCand s g γ lam n ≤ ‖x₀ - xStar‖` whenever `xStar`
minimizes `f`. -/
theorem distCand_le_dist {f : E → ℝ} {x s g : ℕ → E} {γ lam : ℕ → ℝ} {x₀ xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx : ∀ k, x k = x₀ - γ k • s k)
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k) (hγ : ∀ k, γ (k + 1) ≤ γ k) (n : ℕ) :
    distCand s g γ lam n ≤ ‖x₀ - xStar‖ := by
  rw [distCand_def]
  by_cases hsZero : ‖s (n + 1)‖ = 0
  · simp [hsZero]
  · have hsPos : 0 < 2 * ‖s (n + 1)‖ := by
      positivity [lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsZero)]
    rw [div_le_iff₀ hsPos]
    have hkey := weighted_suboptimality_le (xStar := xStar) hs0 hs hx hg hlam hγ n
    have hnonneg : 0 ≤ ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) :=
      sum_nonneg fun k _ ↦
        mul_nonneg (hlam k) (sub_nonneg.mpr (isMinOn_iff.mp hmin (x k) (Set.mem_univ _)))
    have hsum_eq :
        ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq] at hkey
    linarith

end GeneralTheory

/-! ### Adaptive gradient-norm summation bounds -/

section GradientSumBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- **AdaGrad-Norm gradient sum bound**: if `‖g k‖ ≤ G` for all `k ≤ n`, then
`∑ k ≤ n, ‖g k‖ ^ 2 / √(G ^ 2 + ∑ i < k, ‖g i‖ ^ 2) ≤ 2 * √(∑ k ≤ n, ‖g k‖ ^ 2)`. -/
theorem sum_norm_sq_div_sqrt_add_le {g : ℕ → E} {G : ℝ}
    (hg : ∀ k, ‖g k‖ ≤ G) (n : ℕ) :
    ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 / Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2) ≤
      2 * Real.sqrt (∑ k ∈ range (n + 1), ‖g k‖ ^ 2) := by
  have hbase :=
    TauCeti.sum_div_sqrt_sum_le_two_sqrt (a := fun k ↦ ‖g k‖ ^ 2) (n := n + 1)
      (fun i _ ↦ sq_nonneg _)
  refine le_trans (sum_le_sum fun k _ ↦ ?_) hbase
  have hdenom_le : ∑ i ∈ range (k + 1), ‖g i‖ ^ 2 ≤ G ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2 := by
    rw [sum_range_succ]
    have hgk : ‖g k‖ ^ 2 ≤ G ^ 2 := by
      nlinarith [norm_nonneg (g k), hg k]
    linarith
  by_cases hsumZero : ∑ i ∈ range (k + 1), ‖g i‖ ^ 2 = 0
  · have hsum_nn : ∀ i ∈ range (k + 1), 0 ≤ ‖g i‖ ^ 2 := fun i _ ↦ sq_nonneg _
    have hgk_sq : ‖g k‖ ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg hsum_nn).mp hsumZero k (mem_range.mpr (Nat.lt_succ_self k))
    simp [hgk_sq]
  · have hsumPos : 0 < ∑ i ∈ range (k + 1), ‖g i‖ ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hsumZero)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hsumPos)
      (Real.sqrt_le_sqrt hdenom_le)

/-- **Second AdaGrad-Norm gradient sum bound**: with
`γ k = (√(G ^ 2 + ∑ i < k, ‖g i‖ ^ 2))⁻¹` and `‖g k‖ ≤ G`,
`∑ k ≤ n, (γ k / 2) * ‖g k‖ ^ 2 ≤ γ (n + 1) * (G ^ 2 + ∑ k ≤ n, ‖g k‖ ^ 2)`. -/
theorem sum_regStepSize_mul_norm_sq_le {g : ℕ → E} {G : ℝ} (hG : 0 < G)
    (hg : ∀ k, ‖g k‖ ≤ G) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2))⁻¹ / 2) * ‖g k‖ ^ 2 ≤
      (Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2))⁻¹ *
        (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2) := by
  have h1 := sum_norm_sq_div_sqrt_add_le hg n
  have hrew :
      ∑ k ∈ range (n + 1),
          ((Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2))⁻¹ / 2) * ‖g k‖ ^ 2 =
        (1 / 2 : ℝ) *
          ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 / Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
  have htot_pos : 0 < G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2 := by positivity
  have hrhs :
      (Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2))⁻¹ *
          (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2) =
        Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2) := by
    have hsqrt_ne : Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr htot_pos).ne'
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt htot_pos.le]
  rw [hrhs]
  have hsqrt_le :
      Real.sqrt (∑ k ∈ range (n + 1), ‖g k‖ ^ 2) ≤
        Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖g k‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg G])
  linarith

end GradientSumBounds

/-! ### Dual Averaging with D-Adaptation (Algorithm 1 and regularized stepsize) -/

section DualAveragingAlgorithm

section NormedDA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal state tuple for Dual Averaging with D-Adaptation:
`(x, s, d, gamma, sumGradSq, sumWeightedSq)`. -/
private structure DARecState (E : Type*) where
  x : E
  s : E
  d : ℝ
  gamma : ℝ
  sumGradSq : ℝ
  sumWeightedSq : ℝ

private noncomputable def daRec (reg : Bool) (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    ℕ → DARecState E
  | 0 =>
    let g₀ := g x₀
    let γ₀ := if reg then G⁻¹ else ‖g₀‖⁻¹
    ⟨x₀, 0, d₀, γ₀, ‖g₀‖ ^ 2, γ₀ * d₀ ^ 2 * ‖g₀‖ ^ 2⟩
  | k + 1 =>
    let st := daRec reg g G x₀ d₀ k
    let gₖ := g st.x
    let sNext := st.s + st.d • gₖ
    let γNext :=
      if reg then (Real.sqrt (G ^ 2 + st.sumGradSq))⁻¹
      else (Real.sqrt st.sumGradSq)⁻¹
    let dHat := (γNext * ‖sNext‖ ^ 2 - st.sumWeightedSq) / (2 * ‖sNext‖)
    let dNext := max st.d dHat
    let xNext := x₀ - γNext • sNext
    let gNext := g xNext
    ⟨xNext, sNext, dNext, γNext, st.sumGradSq + ‖gNext‖ ^ 2,
      st.sumWeightedSq + γNext * dNext ^ 2 * ‖gNext‖ ^ 2⟩

private lemma daRec_zero (reg : Bool) (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    daRec reg g G x₀ d₀ 0 =
      let g₀ := g x₀
      let γ₀ := if reg then G⁻¹ else ‖g₀‖⁻¹
      ⟨x₀, 0, d₀, γ₀, ‖g₀‖ ^ 2, γ₀ * d₀ ^ 2 * ‖g₀‖ ^ 2⟩ := rfl

private lemma daRec_succ (reg : Bool) (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRec reg g G x₀ d₀ (k + 1) =
      let st := daRec reg g G x₀ d₀ k
      let gₖ := g st.x
      let sNext := st.s + st.d • gₖ
      let γNext :=
        if reg then (Real.sqrt (G ^ 2 + st.sumGradSq))⁻¹
        else (Real.sqrt st.sumGradSq)⁻¹
      let dHat := (γNext * ‖sNext‖ ^ 2 - st.sumWeightedSq) / (2 * ‖sNext‖)
      let dNext := max st.d dHat
      let xNext := x₀ - γNext • sNext
      let gNext := g xNext
      ⟨xNext, sNext, dNext, γNext, st.sumGradSq + ‖gNext‖ ^ 2,
        st.sumWeightedSq + γNext * dNext ^ 2 * ‖gNext‖ ^ 2⟩ := rfl

private lemma daRec_sumGradSq (reg : Bool) (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (daRec reg g G x₀ d₀ k).sumGradSq =
      ∑ i ∈ range (k + 1), ‖g (daRec reg g G x₀ d₀ i).x‖ ^ 2 := by
  induction k with
  | zero => simp [daRec_zero]
  | succ m ih =>
    change (daRec reg g G x₀ d₀ m).sumGradSq + ‖g (daRec reg g G x₀ d₀ (m + 1)).x‖ ^ 2 = _
    rw [ih, sum_range_succ (n := m + 1)]

private lemma daRec_sumWeightedSq (reg : Bool) (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (daRec reg g G x₀ d₀ k).sumWeightedSq =
      ∑ i ∈ range (k + 1),
        (daRec reg g G x₀ d₀ i).gamma * (daRec reg g G x₀ d₀ i).d ^ 2 *
          ‖g (daRec reg g G x₀ d₀ i).x‖ ^ 2 := by
  induction k with
  | zero => simp [daRec_zero]
  | succ m ih =>
    change (daRec reg g G x₀ d₀ m).sumWeightedSq +
      (daRec reg g G x₀ d₀ (m + 1)).gamma * (daRec reg g G x₀ d₀ (m + 1)).d ^ 2 *
        ‖g (daRec reg g G x₀ d₀ (m + 1)).x‖ ^ 2 = _
    rw [ih, sum_range_succ (n := m + 1)]

/-- Iterate `x_k` of Dual Averaging with D-Adaptation. -/
noncomputable def daIterate (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daRec false g 0 x₀ d₀ k).x

/-- Subgradient `g_k = g (x_k)` evaluated along Dual Averaging with D-Adaptation. -/
noncomputable def daGrad (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  g (daIterate g x₀ d₀ k)

/-- Accumulated direction `s_k` of Dual Averaging with D-Adaptation. -/
noncomputable def daDir (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daRec false g 0 x₀ d₀ k).s

/-- AdaGrad-Norm stepsize `γ_k` of Dual Averaging with D-Adaptation. -/
noncomputable def daStepSize (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daRec false g 0 x₀ d₀ k).gamma

/-- Distance lower-bound estimate `d_k` of Dual Averaging with D-Adaptation. -/
noncomputable def daDistBound (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daRec false g 0 x₀ d₀ k).d

/-- Candidate distance lower bound `dHat_{k+1}` of Dual Averaging with D-Adaptation. -/
noncomputable def daDistCand (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  distCand (daDir g x₀ d₀) (daGrad g x₀ d₀) (daStepSize g x₀ d₀) (daDistBound g x₀ d₀) k

/-- Weighted average iterate `xHat_n` returned by Dual Averaging with D-Adaptation. -/
noncomputable def daAvgIterate (g : E → E) (x₀ : E) (d₀ : ℝ) (n : ℕ) : E :=
  by
    classical
    exact if g x₀ = 0 then x₀
    else (∑ k ∈ range (n + 1), daDistBound g x₀ d₀ k)⁻¹ •
      ∑ k ∈ range (n + 1), daDistBound g x₀ d₀ k • daIterate g x₀ d₀ k

theorem daGrad_def (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daGrad g x₀ d₀ k = g (daIterate g x₀ d₀ k) := by
  rw [daGrad]

theorem daDistCand_def (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daDistCand g x₀ d₀ k =
      distCand (daDir g x₀ d₀) (daGrad g x₀ d₀) (daStepSize g x₀ d₀) (daDistBound g x₀ d₀) k := by
  rw [daDistCand]

theorem daAvgIterate_def (g : E → E) (x₀ : E) (d₀ : ℝ) (n : ℕ) :
    daAvgIterate g x₀ d₀ n =
      by
        classical
        exact if g x₀ = 0 then x₀
        else (∑ k ∈ range (n + 1), daDistBound g x₀ d₀ k)⁻¹ •
          ∑ k ∈ range (n + 1), daDistBound g x₀ d₀ k • daIterate g x₀ d₀ k := by
  rw [daAvgIterate]

@[simp]
theorem daDir_zero (g : E → E) (x₀ : E) (d₀ : ℝ) : daDir g x₀ d₀ 0 = 0 := by
  rw [daDir, daRec_zero]

@[simp]
theorem daDir_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daDir g x₀ d₀ (k + 1) = daDir g x₀ d₀ k + daDistBound g x₀ d₀ k • daGrad g x₀ d₀ k := by
  rw [daDir, daRec_succ]
  rfl

@[simp]
theorem daIterate_zero (g : E → E) (x₀ : E) (d₀ : ℝ) : daIterate g x₀ d₀ 0 = x₀ := by
  rw [daIterate, daRec_zero]

@[simp]
theorem daStepSize_zero (g : E → E) (x₀ : E) (d₀ : ℝ) :
    daStepSize g x₀ d₀ 0 = ‖g x₀‖⁻¹ := by
  simp [daStepSize, daRec_zero]

@[simp]
theorem daStepSize_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daStepSize g x₀ d₀ (k + 1) =
      (Real.sqrt (∑ i ∈ range (k + 1), ‖daGrad g x₀ d₀ i‖ ^ 2))⁻¹ := by
  rw [daStepSize, daRec_succ]
  simp [daRec_sumGradSq, daGrad, daIterate]

@[simp]
theorem daIterate_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daIterate g x₀ d₀ (k + 1) = x₀ - daStepSize g x₀ d₀ (k + 1) • daDir g x₀ d₀ (k + 1) := by
  rw [daIterate, daStepSize, daDir, daRec_succ]

theorem daIterate_eq (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daIterate g x₀ d₀ k = x₀ - daStepSize g x₀ d₀ k • daDir g x₀ d₀ k := by
  cases k with
  | zero => simp
  | succ m => simp

@[simp]
theorem daDistBound_zero (g : E → E) (x₀ : E) (d₀ : ℝ) : daDistBound g x₀ d₀ 0 = d₀ := by
  rw [daDistBound, daRec_zero]

@[simp]
theorem daDistBound_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daDistBound g x₀ d₀ (k + 1) = max (daDistBound g x₀ d₀ k) (daDistCand g x₀ d₀ k) := by
  rw [daDistBound, daRec_succ]
  simp [daDistCand_def, distCand_def, daRec_sumWeightedSq, daStepSize, daDir, daGrad, daIterate]
  rfl

/-- Monotonicity of `daDistBound`: `d_k ≤ d_{k+1}`. -/
theorem daDistBound_le_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daDistBound g x₀ d₀ k ≤ daDistBound g x₀ d₀ (k + 1) := by
  rw [daDistBound_succ]
  exact le_max_left _ _

/-- Monotonicity of `daDistBound` over arbitrary `j ≤ k`. -/
theorem daDistBound_mono (g : E → E) (x₀ : E) (d₀ : ℝ) :
    Monotone (daDistBound g x₀ d₀) :=
  monotone_nat_of_le_succ (daDistBound_le_succ g x₀ d₀)

/-- Positivity of `daDistBound` whenever `0 < d₀`. -/
theorem daDistBound_pos (g : E → E) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) (k : ℕ) :
    0 < daDistBound g x₀ d₀ k :=
  lt_of_lt_of_le hd₀ (daDistBound_mono g x₀ d₀ (Nat.zero_le k))

/-- Nonnegativity of `daStepSize`. -/
theorem daStepSize_nonneg (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    0 ≤ daStepSize g x₀ d₀ k := by
  cases k with
  | zero => rw [daStepSize_zero]; positivity
  | succ m => rw [daStepSize_succ]; positivity

/-- Strict positivity of `daStepSize` when `g x₀ ≠ 0`. -/
theorem daStepSize_pos (g : E → E) (x₀ : E) (d₀ : ℝ) (hg₀ : g x₀ ≠ 0) (k : ℕ) :
    0 < daStepSize g x₀ d₀ k := by
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  cases k with
  | zero => rw [daStepSize_zero]; exact inv_pos.mpr hg₀_pos
  | succ m =>
    rw [daStepSize_succ]
    refine inv_pos.mpr (Real.sqrt_pos.mpr ?_)
    have h0_mem : 0 ∈ range (m + 1) := mem_range.mpr (Nat.zero_lt_succ m)
    have h0_le :
        ‖daGrad g x₀ d₀ 0‖ ^ 2 ≤ ∑ i ∈ range (m + 1), ‖daGrad g x₀ d₀ i‖ ^ 2 :=
      single_le_sum (f := fun i ↦ ‖daGrad g x₀ d₀ i‖ ^ 2) (fun i _ ↦ sq_nonneg _) h0_mem
    have h0_eq : daGrad g x₀ d₀ 0 = g x₀ := by simp [daGrad_def]
    rw [h0_eq] at h0_le
    nlinarith

/-- Nonincreasing property of `daStepSize`: `γ_{k+1} ≤ γ_k`. -/
theorem daStepSize_anti (g : E → E) (x₀ : E) (d₀ : ℝ) (hg₀ : g x₀ ≠ 0) (k : ℕ) :
    daStepSize g x₀ d₀ (k + 1) ≤ daStepSize g x₀ d₀ k := by
  cases k with
  | zero =>
    rw [daStepSize_succ, daStepSize_zero]
    simp [daGrad_def, Real.sqrt_sq (norm_nonneg (g x₀))]
  | succ m =>
    rw [daStepSize_succ, daStepSize_succ]
    have hpos : 0 < Real.sqrt (∑ i ∈ range (m + 1), ‖daGrad g x₀ d₀ i‖ ^ 2) :=
      inv_pos.mp (by simpa [daStepSize_succ] using daStepSize_pos g x₀ d₀ hg₀ (m + 1))
    refine inv_anti₀ hpos (Real.sqrt_le_sqrt ?_)
    rw [sum_range_succ (f := fun i ↦ ‖daGrad g x₀ d₀ i‖ ^ 2) (m + 1)]
    linarith [sq_nonneg ‖daGrad g x₀ d₀ (m + 1)‖]

/-- **Direction norm bound for Dual Averaging with D-Adaptation**: whenever `g x₀ ≠ 0` and
`0 < d₀`,
`‖s_{n+1}‖ ≤ 2 * d_{n+1} / γ_{n+1} + (∑ k ≤ n, γ_k * d_k ^ 2 * ‖g_k‖ ^ 2) / (2 * d_{n+1})`. -/
theorem norm_daDir_succ_le {g : E → E} {x₀ : E} {d₀ : ℝ}
    (hg₀ : g x₀ ≠ 0) (hd₀ : 0 < d₀) (n : ℕ) :
    ‖daDir g x₀ d₀ (n + 1)‖ ≤
      2 * daDistBound g x₀ d₀ (n + 1) / daStepSize g x₀ d₀ (n + 1) +
        (∑ k ∈ range (n + 1),
          daStepSize g x₀ d₀ k * daDistBound g x₀ d₀ k ^ 2 * ‖daGrad g x₀ d₀ k‖ ^ 2) /
          (2 * daDistBound g x₀ d₀ (n + 1)) :=
  norm_direction_succ_le n (daDistBound_pos g x₀ hd₀ (n + 1))
    (daStepSize_pos g x₀ d₀ hg₀ (n + 1)) (fun k _ ↦ daStepSize_nonneg g x₀ d₀ k)
    (by rw [← daDistCand_def, daDistBound_succ]; exact le_max_right _ _)

/-- **Unregularized AdaGrad-Norm telescoping gradient sum bound**: when `g x₀ ≠ 0` and
`‖g_k‖ ≤ G`,
`∑ k ≤ n, γ_k * ‖g_k‖ ^ 2 ≤ 2 * √(∑ k ≤ n, ‖g_k‖ ^ 2) + 2 * G ^ 2 / ‖g x₀‖`. -/
theorem sum_daStepSize_mul_norm_sq_le {g : E → E} {x₀ : E} {d₀ G : ℝ}
    (hg₀ : g x₀ ≠ 0) (hg : ∀ k, ‖daGrad g x₀ d₀ k‖ ≤ G) (n : ℕ) :
    ∑ k ∈ range (n + 1), daStepSize g x₀ d₀ k * ‖daGrad g x₀ d₀ k‖ ^ 2 ≤
      2 * Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) +
        2 * G ^ 2 / ‖g x₀‖ := by
  set a : ℕ → ℝ := fun k ↦ ‖daGrad g x₀ d₀ k‖ ^ 2
  set T : ℕ → ℝ := fun k ↦ ∑ i ∈ range (k + 1), a i
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  have ha0 : a 0 = ‖g x₀‖ ^ 2 := by simp [a, daGrad_def]
  have ha_le : ∀ k, a k ≤ G ^ 2 := fun k ↦ by
    dsimp [a]
    nlinarith [norm_nonneg (daGrad g x₀ d₀ k), hg k]
  have hT0 : Real.sqrt (T 0) = ‖g x₀‖ := by
    simp [T, ha0, Real.sqrt_sq hg₀_pos.le]
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by
    have h0 : a 0 ≤ T k :=
      single_le_sum (f := a) (fun i _ ↦ sq_nonneg _) (mem_range.mpr (Nat.zero_lt_succ k))
    rw [ha0] at h0
    nlinarith
  have hsqrtT_pos : ∀ k, 0 < Real.sqrt (T k) := fun k ↦ Real.sqrt_pos.mpr (hT_pos k)
  have hsplit :
      ∑ k ∈ range (n + 1), daStepSize g x₀ d₀ k * a k =
        (∑ k ∈ range (n + 1), a k / Real.sqrt (T k)) +
          ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
    rw [sum_range_succ' (fun k ↦ daStepSize g x₀ d₀ k * a k) n]
    have hzero_term : daStepSize g x₀ d₀ 0 * a 0 = a 0 / Real.sqrt (T 0) := by
      rw [daStepSize_zero, hT0, inv_mul_eq_div]
    have hsucc_terms :
        ∑ k ∈ range n, daStepSize g x₀ d₀ (k + 1) * a (k + 1) =
          (∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) +
            ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [daStepSize_succ]
      change (Real.sqrt (T k))⁻¹ * a (k + 1) =
        a (k + 1) / Real.sqrt (T (k + 1)) +
          a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹)
      ring
    rw [hzero_term, hsucc_terms,
      show (∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) +
          (∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹)) +
          a 0 / Real.sqrt (T 0) =
        ((∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) + a 0 / Real.sqrt (T 0)) +
          ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) by ring,
      ← sum_range_succ' (fun k ↦ a k / Real.sqrt (T k)) n]
  have hsum1 : ∑ k ∈ range (n + 1), a k / Real.sqrt (T k) ≤ 2 * Real.sqrt (T n) :=
    TauCeti.sum_div_sqrt_sum_le_two_sqrt (a := a) (n := n + 1) (fun i _ ↦ sq_nonneg _)
  have htel_eq :
      ∀ m, ∑ k ∈ range m, ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) =
        (Real.sqrt (T 0))⁻¹ - (Real.sqrt (T m))⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih]; ring
  have hsum2 :
      ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) ≤
        2 * G ^ 2 / ‖g x₀‖ := by
    have hle :
        ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) ≤
          ∑ k ∈ range n, G ^ 2 * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
      refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ha_le (k + 1)) ?_
      have hT_mono : T k ≤ T (k + 1) := by
        dsimp [T]
        rw [sum_range_succ (n := k + 1)]
        linarith [sq_nonneg ‖daGrad g x₀ d₀ (k + 1)‖]
      exact sub_nonneg.mpr (inv_anti₀ (hsqrtT_pos k) (Real.sqrt_le_sqrt hT_mono))
    rw [← mul_sum, htel_eq n, hT0] at hle
    have hdrop : G ^ 2 * (‖g x₀‖⁻¹ - (Real.sqrt (T n))⁻¹) ≤ G ^ 2 / ‖g x₀‖ := by
      have hinv_nn : 0 ≤ (Real.sqrt (T n))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg G]
    have hdiv_nn : 0 ≤ G ^ 2 / ‖g x₀‖ := div_nonneg (sq_nonneg G) hg₀_pos.le
    rw [mul_div_assoc]
    linarith
  change ∑ k ∈ range (n + 1), daStepSize g x₀ d₀ k * a k ≤
    2 * Real.sqrt (T n) + 2 * G ^ 2 / ‖g x₀‖
  rw [hsplit]
  linarith

end NormedDA

section InnerProductDA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Distance lower bound for Dual Averaging**: if `xStar` minimizes `f`, `g` selects
subgradients of `f`, `g x₀ ≠ 0`, `0 < d₀`, and `d₀ ≤ ‖x₀ - xStar‖`, then
`daDistBound g x₀ d₀ k ≤ ‖x₀ - xStar‖` for all `k`. -/
theorem daDistBound_le_dist {f : E → ℝ} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (k : ℕ) :
    daDistBound g x₀ d₀ k ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => rw [daDistBound_zero]; exact hd₀
  | succ m ih =>
    rw [daDistBound_succ]
    refine max_le ih ?_
    exact distCand_le_dist hmin (daDir_zero g x₀ d₀) (daDir_succ g x₀ d₀)
      (daIterate_eq g x₀ d₀) (fun j ↦ hg _)
      (fun j ↦ (daDistBound_pos g x₀ hd₀_pos j).le)
      (daStepSize_anti g x₀ d₀ hg₀) m

/-- **Combined suboptimality bound for Dual Averaging**: setting `λ_k = d_k`,
`∑ k ≤ n, d_k * (f (x_k) - f xStar)
  ≤ 2 * D * d_{n+1} * √(∑ k ≤ n, ‖g_k‖ ^ 2) + D * d_{n+1} * ∑ k ≤ n, γ_k * ‖g_k‖ ^ 2`. -/
theorem sum_daDistBound_mul_suboptimality_le {f : E → ℝ} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (n : ℕ) :
    ∑ k ∈ range (n + 1), daDistBound g x₀ d₀ k * (f (daIterate g x₀ d₀ k) - f xStar) ≤
      2 * ‖x₀ - xStar‖ * daDistBound g x₀ d₀ (n + 1) *
          Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) +
        ‖x₀ - xStar‖ * daDistBound g x₀ d₀ (n + 1) *
          ∑ k ∈ range (n + 1), daStepSize g x₀ d₀ k * ‖daGrad g x₀ d₀ k‖ ^ 2 := by
  set d := daDistBound g x₀ d₀
  set γ := daStepSize g x₀ d₀
  set s := daDir g x₀ d₀
  set gk := daGrad g x₀ d₀
  set D := ‖x₀ - xStar‖
  have hkey := weighted_suboptimality_le (f := f) (x₀ := x₀) (xStar := xStar)
    (daDir_zero g x₀ d₀) (daDir_succ g x₀ d₀) (daIterate_eq g x₀ d₀)
    (fun j ↦ hg (daIterate g x₀ d₀ j)) (fun j ↦ (daDistBound_pos g x₀ hd₀_pos j).le)
    (daStepSize_anti g x₀ d₀ hg₀) n
  change ∑ k ∈ range (n + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) ≤
    D * ‖s (n + 1)‖ + (∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2) -
      (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 at hkey
  have hs_nonneg : 0 ≤ (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg (daStepSize_nonneg g x₀ d₀ (n + 1)) (by norm_num)) (sq_nonneg _)
  have hdNext_pos : 0 < d (n + 1) := daDistBound_pos g x₀ hd₀_pos (n + 1)
  have hγNext_pos : 0 < γ (n + 1) := daStepSize_pos g x₀ d₀ hg₀ (n + 1)
  have hdCand_le : distCand s gk γ d n ≤ d (n + 1) := by
    have hsucc := daDistBound_succ g x₀ d₀ n
    change d (n + 1) = max (d n) (distCand s gk γ d n) at hsucc
    rw [hsucc]
    exact le_max_right _ _
  have hdir_bound := norm_direction_succ_le (s := s) (g := gk) (γ := γ) (lam := d) n
    hdNext_pos hγNext_pos (fun k _ ↦ daStepSize_nonneg g x₀ d₀ k) hdCand_le
  have hD_nonneg : 0 ≤ D := norm_nonneg _
  have hd_le : ∀ k ∈ range (n + 1), d k ≤ d (n + 1) := fun k hk ↦
    daDistBound_mono g x₀ d₀ (Nat.le_of_lt (mem_range.mp hk))
  have hd_le_D : d (n + 1) ≤ D := daDistBound_le_dist hmin hg hg₀ hd₀_pos hd₀ (n + 1)
  have hsum_sq_le :
      ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_le : d k ≤ d (n + 1) := hd_le k hk
    have hdk_nn : 0 ≤ d k := (daDistBound_pos g x₀ hd₀_pos k).le
    have hdk_sq : d k ^ 2 ≤ d (n + 1) ^ 2 := by nlinarith
    have hγg_nn : 0 ≤ γ k * ‖gk k‖ ^ 2 :=
      mul_nonneg (daStepSize_nonneg g x₀ d₀ k) (sq_nonneg _)
    calc γ k * d k ^ 2 * ‖gk k‖ ^ 2
        = d k ^ 2 * (γ k * ‖gk k‖ ^ 2) := by ring
      _ ≤ d (n + 1) ^ 2 * (γ k * ‖gk k‖ ^ 2) := mul_le_mul_of_nonneg_right hdk_sq hγg_nn
  have hinv_γ : 1 / γ (n + 1) = Real.sqrt (∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    change 1 / daStepSize g x₀ d₀ (n + 1) = Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2)
    rw [daStepSize_succ]
    simp
  have hterm1 :
      D * (2 * d (n + 1) / γ (n + 1)) =
        2 * D * d (n + 1) * Real.sqrt (∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    rw [show 2 * d (n + 1) / γ (n + 1) = 2 * d (n + 1) * (1 / γ (n + 1)) by ring, hinv_γ]
    ring
  have hterm2 :
      D * ((∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1))) ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have h1 :
        (∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1)) ≤
          (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) :=
      div_le_div_of_nonneg_right hsum_sq_le (by linarith)
    have h2 :
        (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) =
          (1 / 2 : ℝ) * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      field_simp [hdNext_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hD_nonneg
    linarith
  have hterm3 :
      ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have hrew :
        ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 :=
      sum_nonneg fun k _ ↦ mul_nonneg (daStepSize_nonneg g x₀ d₀ k) (sq_nonneg _)
    have h4 :
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 ≤
          D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le_D hdNext_pos.le) hsum_nn
    linarith
  have hDdir := mul_le_mul_of_nonneg_left hdir_bound hD_nonneg
  rw [mul_add, hterm1] at hDdir
  linarith

end InnerProductDA

/-! ### Dual Averaging with regularized AdaGrad-Norm stepsize (`eq:g-lr`) -/

section NormedDAReg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate `x_k` of Dual Averaging with regularized stepsize
`γ_{k+1} = (√(G ^ 2 + ∑ i ≤ k, ‖g_i‖ ^ 2))⁻¹`. -/
noncomputable def daRegIterate (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daRec true g G x₀ d₀ k).x

/-- Subgradient `g_k = g (x_k)` evaluated along Dual Averaging with regularized stepsize. -/
noncomputable def daRegGrad (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  g (daRegIterate g G x₀ d₀ k)

/-- Accumulated direction `s_k` of Dual Averaging with regularized stepsize. -/
noncomputable def daRegDir (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daRec true g G x₀ d₀ k).s

/-- Regularized AdaGrad-Norm stepsize `γ_k = (√(G ^ 2 + ∑ i < k, ‖g_i‖ ^ 2))⁻¹`. -/
noncomputable def daRegStepSize (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daRec true g G x₀ d₀ k).gamma

/-- Distance lower-bound estimate `d_k` of Dual Averaging with regularized stepsize. -/
noncomputable def daRegDistBound (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daRec true g G x₀ d₀ k).d

/-- Candidate distance lower bound `dHat_{k+1}` of Dual Averaging with regularized stepsize. -/
noncomputable def daRegDistCand (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  distCand (daRegDir g G x₀ d₀) (daRegGrad g G x₀ d₀)
    (daRegStepSize g G x₀ d₀) (daRegDistBound g G x₀ d₀) k

/-- Weighted average iterate `xHat_n` of Dual Averaging with regularized stepsize. -/
noncomputable def daRegAvgIterate (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (n : ℕ) : E :=
  by
    classical
    exact if g x₀ = 0 then x₀
    else (∑ k ∈ range (n + 1), daRegDistBound g G x₀ d₀ k)⁻¹ •
      ∑ k ∈ range (n + 1), daRegDistBound g G x₀ d₀ k • daRegIterate g G x₀ d₀ k

theorem daRegGrad_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegGrad g G x₀ d₀ k = g (daRegIterate g G x₀ d₀ k) := by
  rw [daRegGrad]

theorem daRegDistCand_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegDistCand g G x₀ d₀ k =
      distCand (daRegDir g G x₀ d₀) (daRegGrad g G x₀ d₀)
        (daRegStepSize g G x₀ d₀) (daRegDistBound g G x₀ d₀) k := by
  rw [daRegDistCand]

theorem daRegAvgIterate_def (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (n : ℕ) :
    daRegAvgIterate g G x₀ d₀ n =
      by
        classical
        exact if g x₀ = 0 then x₀
        else (∑ k ∈ range (n + 1), daRegDistBound g G x₀ d₀ k)⁻¹ •
          ∑ k ∈ range (n + 1), daRegDistBound g G x₀ d₀ k • daRegIterate g G x₀ d₀ k := by
  rw [daRegAvgIterate]

@[simp]
theorem daRegDir_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    daRegDir g G x₀ d₀ 0 = 0 := by
  rw [daRegDir, daRec_zero]

@[simp]
theorem daRegDir_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegDir g G x₀ d₀ (k + 1) =
      daRegDir g G x₀ d₀ k + daRegDistBound g G x₀ d₀ k • daRegGrad g G x₀ d₀ k := by
  rw [daRegDir, daRec_succ]
  rfl

@[simp]
theorem daRegIterate_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    daRegIterate g G x₀ d₀ 0 = x₀ := by
  rw [daRegIterate, daRec_zero]

@[simp]
theorem daRegStepSize_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    daRegStepSize g G x₀ d₀ 0 = G⁻¹ := by
  simp [daRegStepSize, daRec_zero]

@[simp]
theorem daRegStepSize_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegStepSize g G x₀ d₀ (k + 1) =
      (Real.sqrt (G ^ 2 + ∑ i ∈ range (k + 1), ‖daRegGrad g G x₀ d₀ i‖ ^ 2))⁻¹ := by
  rw [daRegStepSize, daRec_succ]
  simp [daRec_sumGradSq, daRegGrad, daRegIterate]

@[simp]
theorem daRegIterate_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegIterate g G x₀ d₀ (k + 1) =
      x₀ - daRegStepSize g G x₀ d₀ (k + 1) • daRegDir g G x₀ d₀ (k + 1) := by
  rw [daRegIterate, daRegStepSize, daRegDir, daRec_succ]

theorem daRegIterate_eq (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegIterate g G x₀ d₀ k = x₀ - daRegStepSize g G x₀ d₀ k • daRegDir g G x₀ d₀ k := by
  cases k with
  | zero => simp
  | succ m => simp

@[simp]
theorem daRegDistBound_zero (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    daRegDistBound g G x₀ d₀ 0 = d₀ := by
  rw [daRegDistBound, daRec_zero]

@[simp]
theorem daRegDistBound_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegDistBound g G x₀ d₀ (k + 1) =
      max (daRegDistBound g G x₀ d₀ k) (daRegDistCand g G x₀ d₀ k) := by
  rw [daRegDistBound, daRec_succ]
  simp [daRegDistCand_def, distCand_def, daRec_sumWeightedSq, daRegStepSize, daRegDir,
    daRegGrad, daRegIterate]
  rfl

/-- Monotonicity of `daRegDistBound`: `d_k ≤ d_{k+1}`. -/
theorem daRegDistBound_le_succ (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegDistBound g G x₀ d₀ k ≤ daRegDistBound g G x₀ d₀ (k + 1) := by
  rw [daRegDistBound_succ]
  exact le_max_left _ _

/-- Monotonicity of `daRegDistBound` over arbitrary `j ≤ k`. -/
theorem daRegDistBound_mono (g : E → E) (G : ℝ) (x₀ : E) (d₀ : ℝ) :
    Monotone (daRegDistBound g G x₀ d₀) :=
  monotone_nat_of_le_succ (daRegDistBound_le_succ g G x₀ d₀)

/-- Positivity of `daRegDistBound` whenever `0 < d₀`. -/
theorem daRegDistBound_pos (g : E → E) (G : ℝ) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) (k : ℕ) :
    0 < daRegDistBound g G x₀ d₀ k :=
  lt_of_lt_of_le hd₀ (daRegDistBound_mono g G x₀ d₀ (Nat.zero_le k))

/-- Positivity of `daRegStepSize` when `0 < G`. -/
theorem daRegStepSize_pos (g : E → E) {G : ℝ} (hG : 0 < G) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    0 < daRegStepSize g G x₀ d₀ k := by
  cases k with
  | zero => rw [daRegStepSize_zero]; exact inv_pos.mpr hG
  | succ m =>
    rw [daRegStepSize_succ]
    have hsum_nn : 0 ≤ ∑ i ∈ range (m + 1), ‖daRegGrad g G x₀ d₀ i‖ ^ 2 :=
      sum_nonneg fun i _ ↦ sq_nonneg _
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Nonincreasing property of `daRegStepSize`: `γ_{k+1} ≤ γ_k`. -/
theorem daRegStepSize_anti (g : E → E) {G : ℝ} (hG : 0 < G) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daRegStepSize g G x₀ d₀ (k + 1) ≤ daRegStepSize g G x₀ d₀ k := by
  cases k with
  | zero =>
    rw [daRegStepSize_succ, daRegStepSize_zero]
    refine inv_anti₀ hG ?_
    have h0_nn : 0 ≤ ∑ i ∈ range 1, ‖daRegGrad g G x₀ d₀ i‖ ^ 2 :=
      sum_nonneg fun i _ ↦ sq_nonneg _
    calc G = Real.sqrt (G ^ 2) := (Real.sqrt_sq hG.le).symm
      _ ≤ Real.sqrt (G ^ 2 + ∑ i ∈ range 1, ‖daRegGrad g G x₀ d₀ i‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
  | succ m =>
    rw [daRegStepSize_succ, daRegStepSize_succ]
    have hpos : 0 < Real.sqrt (G ^ 2 + ∑ i ∈ range (m + 1), ‖daRegGrad g G x₀ d₀ i‖ ^ 2) :=
      inv_pos.mp (by simpa [daRegStepSize_succ] using daRegStepSize_pos g hG x₀ d₀ (m + 1))
    refine inv_anti₀ hpos (Real.sqrt_le_sqrt ?_)
    rw [sum_range_succ (f := fun i ↦ ‖daRegGrad g G x₀ d₀ i‖ ^ 2) (m + 1)]
    linarith [sq_nonneg ‖daRegGrad g G x₀ d₀ (m + 1)‖]

/-- **Direction norm bound for Dual Averaging with regularized stepsize**: whenever `0 < G` and
`0 < d₀`,
`‖s_{n+1}‖ ≤ 2 * d_{n+1} / γ_{n+1} + (∑ k ≤ n, γ_k * d_k ^ 2 * ‖g_k‖ ^ 2) / (2 * d_{n+1})`. -/
theorem norm_daRegDir_succ_le {g : E → E} {G : ℝ} (hG : 0 < G) {x₀ : E} {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) :
    ‖daRegDir g G x₀ d₀ (n + 1)‖ ≤
      2 * daRegDistBound g G x₀ d₀ (n + 1) / daRegStepSize g G x₀ d₀ (n + 1) +
        (∑ k ∈ range (n + 1),
          daRegStepSize g G x₀ d₀ k * daRegDistBound g G x₀ d₀ k ^ 2 *
            ‖daRegGrad g G x₀ d₀ k‖ ^ 2) /
          (2 * daRegDistBound g G x₀ d₀ (n + 1)) :=
  norm_direction_succ_le n (daRegDistBound_pos g G x₀ hd₀ (n + 1))
    (daRegStepSize_pos g hG x₀ d₀ (n + 1)) (fun k _ ↦ (daRegStepSize_pos g hG x₀ d₀ k).le)
    (by rw [← daRegDistCand_def, daRegDistBound_succ]; exact le_max_right _ _)

/-- **Combined factor bound for regularized AdaGrad-Norm stepsize**: if `0 < G` and
`‖g_k‖ ≤ G` for all `k`, then
`2 / γ_{t+1} + ∑ k ≤ t, γ_k * ‖g_k‖ ^ 2 ≤ 4 * G * √(t + 1)`. -/
theorem two_div_daRegStepSize_add_sum_le {g : E → E} {G : ℝ} (hG : 0 < G)
    {x₀ : E} {d₀ : ℝ} (hg : ∀ k, ‖daRegGrad g G x₀ d₀ k‖ ≤ G) (t : ℕ) :
    2 / daRegStepSize g G x₀ d₀ (t + 1) +
        ∑ k ∈ range (t + 1), daRegStepSize g G x₀ d₀ k * ‖daRegGrad g G x₀ d₀ k‖ ^ 2 ≤
      4 * G * Real.sqrt ((t : ℝ) + 1) := by
  set a : ℕ → ℝ := fun k ↦ ‖daRegGrad g G x₀ d₀ k‖ ^ 2
  set U : ℕ → ℝ := fun k ↦ G ^ 2 + ∑ i ∈ range k, a i
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ sq_nonneg _
  have ha_le : ∀ k, a k ≤ G ^ 2 := fun k ↦ by
    dsimp [a]
    nlinarith [norm_nonneg (daRegGrad g G x₀ d₀ k), hg k]
  have hU_pos : ∀ k, 0 < U k := fun k ↦ by
    have hsum_nn : 0 ≤ ∑ i ∈ range k, a i := sum_nonneg fun i _ ↦ ha_nn i
    dsimp [U]
    positivity
  have hsqrtU_pos : ∀ k, 0 < Real.sqrt (U k) := fun k ↦ Real.sqrt_pos.mpr (hU_pos k)
  have hU0 : Real.sqrt (U 0) = G := by simp [U, Real.sqrt_sq hG.le]
  have hγ_eq : ∀ k, daRegStepSize g G x₀ d₀ k = (Real.sqrt (U k))⁻¹ := by
    intro k
    cases k with
    | zero => rw [daRegStepSize_zero, hU0]
    | succ m => rw [daRegStepSize_succ]
  have hfirst : 2 / daRegStepSize g G x₀ d₀ (t + 1) = 2 * Real.sqrt (U (t + 1)) := by
    rw [hγ_eq (t + 1), div_inv_eq_mul]
  have hsplit :
      ∑ k ∈ range (t + 1), daRegStepSize g G x₀ d₀ k * a k =
        (∑ k ∈ range (t + 1), a k / Real.sqrt (U (k + 1))) +
          ∑ k ∈ range (t + 1), a k * ((Real.sqrt (U k))⁻¹ - (Real.sqrt (U (k + 1)))⁻¹) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hγ_eq k]
    ring
  have hsum1 :
      ∑ k ∈ range (t + 1), a k / Real.sqrt (U (k + 1)) ≤
        2 * Real.sqrt (U (t + 1)) - 2 * G := by
    have hbase :=
      TauCeti.sum_div_sqrt_add_sum_le_two_sqrt (a₀ := G ^ 2) (a := a) (n := t + 1)
        (sq_nonneg G) (fun i _ ↦ ha_nn i)
    rw [Real.sqrt_sq hG.le] at hbase
    change ∑ k ∈ range (t + 1), a k / Real.sqrt (U (k + 1)) ≤
      2 * (Real.sqrt (U (t + 1)) - G) at hbase
    linarith
  have htel_eq :
      ∀ m, ∑ k ∈ range m, ((Real.sqrt (U k))⁻¹ - (Real.sqrt (U (k + 1)))⁻¹) =
        (Real.sqrt (U 0))⁻¹ - (Real.sqrt (U m))⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih]; ring
  have hsum2 :
      ∑ k ∈ range (t + 1), a k * ((Real.sqrt (U k))⁻¹ - (Real.sqrt (U (k + 1)))⁻¹) ≤
        G - G ^ 2 / Real.sqrt (U (t + 1)) := by
    have hle :
        ∑ k ∈ range (t + 1), a k * ((Real.sqrt (U k))⁻¹ - (Real.sqrt (U (k + 1)))⁻¹) ≤
          ∑ k ∈ range (t + 1), G ^ 2 * ((Real.sqrt (U k))⁻¹ - (Real.sqrt (U (k + 1)))⁻¹) := by
      refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ha_le k) ?_
      have hU_mono : U k ≤ U (k + 1) := by
        dsimp [U]
        rw [sum_range_succ]
        linarith [ha_nn k]
      exact sub_nonneg.mpr (inv_anti₀ (hsqrtU_pos k) (Real.sqrt_le_sqrt hU_mono))
    rw [← mul_sum, htel_eq (t + 1), hU0] at hle
    have hrhs_eq :
        G ^ 2 * (G⁻¹ - (Real.sqrt (U (t + 1)))⁻¹) = G - G ^ 2 / Real.sqrt (U (t + 1)) := by
      field_simp [hG.ne', (hsqrtU_pos (t + 1)).ne']
    linarith
  set x : ℝ := (t : ℝ) + 1
  set u : ℝ := Real.sqrt x
  set v : ℝ := Real.sqrt (x + 1)
  have hx_ge_one : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hu_ge_one : 1 ≤ u := by
    dsimp [u]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx_ge_one
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = x := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hs_le : Real.sqrt (U (t + 1)) ≤ G * v := by
    have hU_le : U (t + 1) ≤ (G * v) ^ 2 := by
      have hsum_le : ∑ i ∈ range (t + 1), a i ≤ ∑ _i ∈ range (t + 1), G ^ 2 :=
        sum_le_sum fun i _ ↦ ha_le i
      rw [sum_const, card_range, nsmul_eq_mul] at hsum_le
      push_cast at hsum_le
      rw [mul_pow, hv_sq]
      dsimp [U, x]
      linarith
    calc Real.sqrt (U (t + 1))
        ≤ Real.sqrt ((G * v) ^ 2) := Real.sqrt_le_sqrt hU_le
      _ = G * v := Real.sqrt_sq (by positivity)
  have hdiv_ge : G * (1 / v) ≤ G ^ 2 / Real.sqrt (U (t + 1)) := by
    have h1 : G ^ 2 / (G * v) ≤ G ^ 2 / Real.sqrt (U (t + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg G) (hsqrtU_pos (t + 1)) hs_le
    have h2 : G ^ 2 / (G * v) = G * (1 / v) := by
      field_simp [hG.ne', hv_pos.ne']
    rwa [h2] at h1
  have hscalar : 4 * v - 1 - 1 / v ≤ 4 * u := by
    have hsq_le : (4 * u ^ 2 + 3) ^ 2 ≤ ((4 * u + 1) * v) ^ 2 := by
      have hpoly :
          ((4 * u + 1) * v) ^ 2 - (4 * u ^ 2 + 3) ^ 2 =
            8 * (u - 1) ^ 3 + 17 * (u - 1) ^ 2 + 18 * (u - 1) + 1 := by
        rw [mul_pow, hv_sq, ← hu_sq]
        ring
      have hu1 : 0 ≤ u - 1 := sub_nonneg.mpr hu_ge_one
      have hpos : 0 ≤ 8 * (u - 1) ^ 3 + 17 * (u - 1) ^ 2 + 18 * (u - 1) + 1 := by positivity
      linarith
    have hB_nn : 0 ≤ (4 * u + 1) * v := by positivity
    have hle_mul : 4 * u ^ 2 + 3 ≤ (4 * u + 1) * v :=
      (abs_le_of_sq_le_sq' hsq_le hB_nn).2
    have hmul_v : 4 * v ^ 2 - v - 1 ≤ 4 * u * v := by
      rw [hv_sq, ← hu_sq]
      linarith
    have hdiv : (4 * v ^ 2 - v - 1) / v ≤ 4 * u := (div_le_iff₀ hv_pos).mpr hmul_v
    have hlhs : 4 * v - 1 - 1 / v = (4 * v ^ 2 - v - 1) / v := by
      field_simp [hv_pos.ne']
    rwa [hlhs]
  have hG_scalar : G * (4 * v - 1 - 1 / v) ≤ 4 * G * u := by
    have hm := mul_le_mul_of_nonneg_left hscalar hG.le
    linarith
  change 2 / daRegStepSize g G x₀ d₀ (t + 1) +
    ∑ k ∈ range (t + 1), daRegStepSize g G x₀ d₀ k * a k ≤ 4 * G * u
  rw [hfirst, hsplit]
  linarith

end NormedDAReg

section InnerProductDAReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Distance lower bound for Dual Averaging with regularized stepsize**:
`daRegDistBound g G x₀ d₀ k ≤ ‖x₀ - xStar‖` for all `k`. -/
theorem daRegDistBound_le_dist {f : E → ℝ} {g : E → E} {G : ℝ} (hG : 0 < G)
    {x₀ xStar : E} {d₀ : ℝ} (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (k : ℕ) :
    daRegDistBound g G x₀ d₀ k ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => rw [daRegDistBound_zero]; exact hd₀
  | succ m ih =>
    rw [daRegDistBound_succ]
    refine max_le ih ?_
    exact distCand_le_dist hmin (daRegDir_zero g G x₀ d₀) (daRegDir_succ g G x₀ d₀)
      (daRegIterate_eq g G x₀ d₀) (fun j ↦ hg _)
      (fun j ↦ (daRegDistBound_pos g G x₀ hd₀_pos j).le)
      (daRegStepSize_anti g hG x₀ d₀) m

/-- **Combined suboptimality bound for Dual Averaging with regularized stepsize**:
`∑ k ≤ n, d_k * (f (x_k) - f xStar)
  ≤ 2 * D * d_{n+1} * √(G ^ 2 + ∑ k ≤ n, ‖g_k‖ ^ 2) + D * d_{n+1} * ∑ k ≤ n, γ_k * ‖g_k‖ ^ 2`. -/
theorem sum_daRegDistBound_mul_suboptimality_le {f : E → ℝ} {g : E → E} {G : ℝ} (hG : 0 < G)
    {x₀ xStar : E} {d₀ : ℝ} (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        daRegDistBound g G x₀ d₀ k * (f (daRegIterate g G x₀ d₀ k) - f xStar) ≤
      2 * ‖x₀ - xStar‖ * daRegDistBound g G x₀ d₀ (n + 1) *
          Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖daRegGrad g G x₀ d₀ k‖ ^ 2) +
        ‖x₀ - xStar‖ * daRegDistBound g G x₀ d₀ (n + 1) *
          ∑ k ∈ range (n + 1), daRegStepSize g G x₀ d₀ k * ‖daRegGrad g G x₀ d₀ k‖ ^ 2 := by
  set d := daRegDistBound g G x₀ d₀
  set γ := daRegStepSize g G x₀ d₀
  set s := daRegDir g G x₀ d₀
  set gk := daRegGrad g G x₀ d₀
  set D := ‖x₀ - xStar‖
  have hkey := weighted_suboptimality_le (f := f) (x₀ := x₀) (xStar := xStar)
    (daRegDir_zero g G x₀ d₀) (daRegDir_succ g G x₀ d₀) (daRegIterate_eq g G x₀ d₀)
    (fun j ↦ hg (daRegIterate g G x₀ d₀ j))
    (fun j ↦ (daRegDistBound_pos g G x₀ hd₀_pos j).le)
    (daRegStepSize_anti g hG x₀ d₀) n
  change ∑ k ∈ range (n + 1), d k * (f (daRegIterate g G x₀ d₀ k) - f xStar) ≤
    D * ‖s (n + 1)‖ + (∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2) -
      (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 at hkey
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ (daRegStepSize_pos g hG x₀ d₀ k).le
  have hs_nonneg : 0 ≤ (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg (hγ_nn (n + 1)) (by norm_num)) (sq_nonneg _)
  have hdNext_pos : 0 < d (n + 1) := daRegDistBound_pos g G x₀ hd₀_pos (n + 1)
  have hγNext_pos : 0 < γ (n + 1) := daRegStepSize_pos g hG x₀ d₀ (n + 1)
  have hdCand_le : distCand s gk γ d n ≤ d (n + 1) := by
    have hsucc := daRegDistBound_succ g G x₀ d₀ n
    change d (n + 1) = max (d n) (distCand s gk γ d n) at hsucc
    rw [hsucc]
    exact le_max_right _ _
  have hdir_bound := norm_direction_succ_le (s := s) (g := gk) (γ := γ) (lam := d) n
    hdNext_pos hγNext_pos (fun k _ ↦ hγ_nn k) hdCand_le
  have hD_nonneg : 0 ≤ D := norm_nonneg _
  have hd_le : ∀ k ∈ range (n + 1), d k ≤ d (n + 1) := fun k hk ↦
    daRegDistBound_mono g G x₀ d₀ (Nat.le_of_lt (mem_range.mp hk))
  have hd_le_D : d (n + 1) ≤ D := daRegDistBound_le_dist hG hmin hg hd₀_pos hd₀ (n + 1)
  have hsum_sq_le :
      ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_le : d k ≤ d (n + 1) := hd_le k hk
    have hdk_nn : 0 ≤ d k := (daRegDistBound_pos g G x₀ hd₀_pos k).le
    have hdk_sq : d k ^ 2 ≤ d (n + 1) ^ 2 := by nlinarith
    have hγg_nn : 0 ≤ γ k * ‖gk k‖ ^ 2 := mul_nonneg (hγ_nn k) (sq_nonneg _)
    calc γ k * d k ^ 2 * ‖gk k‖ ^ 2
        = d k ^ 2 * (γ k * ‖gk k‖ ^ 2) := by ring
      _ ≤ d (n + 1) ^ 2 * (γ k * ‖gk k‖ ^ 2) := mul_le_mul_of_nonneg_right hdk_sq hγg_nn
  have hinv_γ : 1 / γ (n + 1) = Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    change 1 / daRegStepSize g G x₀ d₀ (n + 1) =
      Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖daRegGrad g G x₀ d₀ k‖ ^ 2)
    rw [daRegStepSize_succ]
    simp
  have hterm1 :
      D * (2 * d (n + 1) / γ (n + 1)) =
        2 * D * d (n + 1) * Real.sqrt (G ^ 2 + ∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    rw [show 2 * d (n + 1) / γ (n + 1) = 2 * d (n + 1) * (1 / γ (n + 1)) by ring, hinv_γ]
    ring
  have hterm2 :
      D * ((∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1))) ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have h1 :
        (∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1)) ≤
          (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) :=
      div_le_div_of_nonneg_right hsum_sq_le (by linarith)
    have h2 :
        (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) =
          (1 / 2 : ℝ) * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      field_simp [hdNext_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hD_nonneg
    linarith
  have hterm3 :
      ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have hrew :
        ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 :=
      sum_nonneg fun k _ ↦ mul_nonneg (hγ_nn k) (sq_nonneg _)
    have h4 :
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 ≤
          D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le_D hdNext_pos.le) hsum_nn
    linarith
  have hDdir := mul_le_mul_of_nonneg_left hdir_bound hD_nonneg
  rw [mul_add, hterm1] at hDdir
  linarith

end InnerProductDAReg

end DualAveragingAlgorithm

end Papers.arxiv_2301_07733

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.Defs
public import PaperLib.Analysis.Fourier.FejerStability

/-!
# Part 1: Equispaced Minimum, $L^1$ Bounds, and Fejér Gap Stability (`arXiv:2305.01532`)

Formalization of Part 1 of the proof (Sections 5.1–5.4) of Faulhuber and Steinerberger
(*Maximal polarization for periodic configurations on the real line*, IMRN 2024,
`arXiv:2305.01532`), proving that any configuration on `UnitAddCircle` whose minimum periodic
theta sum is at least that of the equispaced grid has exponentially small low-frequency Fourier
coefficients and is therefore exponentially close (up to permutation and global shift) to an
equispaced grid. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* **Equispaced minimizer and asymptotics (Section 5.1)**:
  `Papers.arxiv_2305_01532.minCircleThetaSum_equispaced_eq_midpoint`,
  `Papers.arxiv_2305_01532.circleThetaSum_equispaced_eq_min_iff`,
  `Papers.arxiv_2305_01532.circleThetaSum_equispaced_eq_min_iff_exists`,
  `Papers.arxiv_2305_01532.minCircleThetaSum_equispaced_eq_tsum`,
  `Papers.arxiv_2305_01532.minCircleThetaSum_equispaced_asymptotic`.
* **$L^1$ estimates and truncated Fourier bounds (Section 5.2)**:
  `Papers.arxiv_2305_01532.minCircleThetaSum_sub_le_neg_half_l1`,
  `Papers.arxiv_2305_01532.truncCircleThetaSum`,
  `Papers.arxiv_2305_01532.abs_circleThetaSum_sub_truncCircleThetaSum_le`,
  `Papers.arxiv_2305_01532.l1_lower_bound_circleThetaSum_mcGPS`,
  `Papers.arxiv_2305_01532.l1_lower_bound_circleThetaSum_referee`.
* **Exponentially small low-frequency Fourier coefficients (Section 5.3)**:
  `Papers.arxiv_2305_01532.fourier_coeff_small_of_max_min`,
  `Papers.arxiv_2305_01532.expSum_small_of_max_min`,
  `Papers.arxiv_2305_01532.fourier_coeff_stronger_of_large`.
* **Regularity of gaps and Part 1 conclusion (Section 5.4)**:
  `Papers.arxiv_2305_01532.regular_gaps_of_expSum_small`,
  `Papers.arxiv_2305_01532.regular_gaps_zero_sum_of_expSum_small`,
  `Papers.arxiv_2305_01532.optimal_config_exp_close_to_equispaced`.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 5.1 (`polarization_final_arxiv.tex:448-450`, Proposition 5.1.1):
    `minCircleThetaSum_equispaced_eq_midpoint`, `circleThetaSum_equispaced_eq_min_iff`,
    `minCircleThetaSum_equispaced_eq_tsum`, `minCircleThetaSum_equispaced_asymptotic`.
  * Section 5.2 (`polarization_final_arxiv.tex:493-542`, Lemma 5.2.1, McGehee–Pigno–Smith and
    referee inequalities, Lemma 5.2.2):
    `minCircleThetaSum_sub_le_neg_half_l1`, `truncCircleThetaSum`,
    `l1_lower_bound_circleThetaSum_mcGPS`, `l1_lower_bound_circleThetaSum_referee`.
  * Section 5.3 (`polarization_final_arxiv.tex:544-572`, Lemma 5.3.1 and Remark):
    `fourier_coeff_small_of_max_min`, `expSum_small_of_max_min`,
    `fourier_coeff_stronger_of_large`.
  * Section 5.4 (`polarization_final_arxiv.tex:575-617`, Lemma 5.4.1):
    `regular_gaps_of_expSum_small`, `regular_gaps_zero_sum_of_expSum_small`,
    `optimal_config_exp_close_to_equispaced`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_01532

open Complex MeasureTheory Real

/-! ### Common series and Fourier helpers -/

private lemma real_abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun m : ℕ ↦ |f m|) :
    |∑' m : ℕ, f m| ≤ ∑' m : ℕ, |f m| := by
  have h1 : ∑' m : ℕ, f m ≤ ∑' m : ℕ, |f m| := hf.of_abs.tsum_le_tsum (fun m ↦ le_abs_self _) hf
  have h2 : -(∑' m : ℕ, |f m|) ≤ ∑' m : ℕ, f m := by
    rw [← tsum_neg]
    exact hf.neg.tsum_le_tsum (fun m ↦ neg_abs_le _) hf.of_abs
  exact abs_le.mpr ⟨h2, h1⟩

private lemma abs_tsum_le_div_of_exp_bound {f : ℕ → ℝ} {A B : ℝ}
    (hB : 0 < B) (hf : ∀ m : ℕ, |f m| ≤ Real.exp (-A) * (Real.exp (-B)) ^ m) :
    Summable f ∧ |∑' m : ℕ, f m| ≤ Real.exp (-A) / (1 - Real.exp (-B)) := by
  set q : ℝ := Real.exp (-B)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hB)
  have hgeom : Summable fun m : ℕ ↦ Real.exp (-A) * q ^ m :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have habs_summ : Summable fun m : ℕ ↦ |f m| :=
    hgeom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hf
  refine ⟨habs_summ.of_abs, ?_⟩
  have hsum_eq : ∑' m : ℕ, Real.exp (-A) * q ^ m = Real.exp (-A) / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  exact (real_abs_tsum_le_tsum_abs habs_summ).trans
    ((habs_summ.tsum_le_tsum hf hgeom).trans_eq hsum_eq)

private lemma nat_le_sq_real (m : ℕ) : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
  rcases m with _ | m
  · simp
  · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith

private lemma exp_tail_sum_le (c : ℝ) (hc : 0 < c) (N : ℕ) :
    (Summable fun m : ℕ ↦ Real.exp (-c * ((m + N + 1 : ℕ) : ℝ) ^ 2)) ∧
      ∑' m : ℕ, Real.exp (-c * ((m + N + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-c * ((N + 1 : ℕ) : ℝ) ^ 2) / (1 - Real.exp (-c * (2 * (N : ℝ) + 3))) := by
  have hB : 0 < c * (2 * (N : ℝ) + 3) := by positivity
  have hf : ∀ m : ℕ, |Real.exp (-c * ((m + N + 1 : ℕ) : ℝ) ^ 2)| ≤
      Real.exp (-(c * ((N + 1 : ℕ) : ℝ) ^ 2)) *
        (Real.exp (-(c * (2 * (N : ℝ) + 3)))) ^ m := fun m ↦ by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : ((N + 1 : ℕ) : ℝ) ^ 2 + (m : ℝ) * (2 * (N : ℝ) + 3) ≤
        ((m + N + 1 : ℕ) : ℝ) ^ 2 := by
      have hm := nat_le_sq_real m
      push_cast
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpoly hc.le]
  obtain ⟨hsumm, hle⟩ := abs_tsum_le_div_of_exp_bound hB hf
  have hnn : 0 ≤ ∑' m : ℕ, Real.exp (-c * ((m + N + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [abs_of_nonneg hnn] at hle
  refine ⟨hsumm, ?_⟩
  simpa only [neg_mul] using hle

private lemma coe_int_unitAddCircle (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

private lemma nsmul_coe_unitAddCircle (n : ℕ) (t : ℝ) :
    n • (t : UnitAddCircle) = (((n : ℝ) * t : ℝ) : UnitAddCircle) := by
  simp

private lemma nsmul_midpoint_eq_half {n : ℕ} (hn : 0 < n) (ℓ : ℤ) :
    n • ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [nsmul_coe_unitAddCircle, mul_div_cancel₀ _ hn_ne, AddCircle.coe_add,
    coe_int_unitAddCircle, zero_add]

/-- Relation between `fourier (-k)` on `UnitAddCircle` and complex exponential on `ℝ`. -/
theorem fourier_neg_coe_unitAddCircle (k : ℤ) (t : ℝ) :
    fourier (-k) (t : UnitAddCircle) = Complex.exp (-2 * Real.pi * Complex.I * k * t) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  congr 1; push_cast; ring

private lemma re_fourier_coe_unitAddCircle (k : ℤ) (t : ℝ) :
    (fourier k (t : UnitAddCircle)).re = Real.cos (2 * Real.pi * (k : ℝ) * t) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
      ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma im_fourier_coe_unitAddCircle (k : ℤ) (t : ℝ) :
    (fourier k (t : UnitAddCircle)).im = Real.sin (2 * Real.pi * (k : ℝ) * t) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
      ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

private lemma fourier_sub_eq (k : ℤ) (u v : UnitAddCircle) :
    fourier k (u - v) = fourier k u * fourier (-k) v := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, smul_neg, ← neg_smul]

/-! ### 1. Minimizer for Equidistributed Points -/

/-- Minimum value of the equispaced theta sum expressed via `AddCircle.periodicTheta` at `1 / 2`. -/
theorem minCircleThetaSum_equispaced_eq_mul_half {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) =
      (n : ℝ) * AddCircle.periodicTheta ((n : ℝ) ^ 2 * α) ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hαn : 0 < (n : ℝ) ^ 2 * α := by positivity
  refine le_antisymm ?_ ?_
  · let y₀ : UnitAddCircle := ((((0 : ℤ) : ℝ) + 1 / 2) / n : ℝ)
    have hle := minCircleThetaSum_le hα (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) y₀
    rw [circleThetaSum_equispaced_eq hα hn y₀, nsmul_midpoint_eq_half hn 0] at hle
    exact hle
  · refine le_minCircleThetaSum α _ fun y ↦ ?_
    rw [circleThetaSum_equispaced_eq hα hn y]
    exact mul_le_mul_of_nonneg_left (AddCircle.periodicTheta_half_le hαn (n • y))
      (Nat.cast_nonneg n)

/-- Midpoint attainment of the equispaced minimum for arbitrary integer index `ℓ : ℤ`. -/
theorem minCircleThetaSum_equispaced_eq_midpoint_int {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (ℓ : ℤ) :
    minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) =
      circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle))
        ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) := by
  rw [minCircleThetaSum_equispaced_eq_mul_half hα hn, circleThetaSum_equispaced_eq hα hn,
    nsmul_midpoint_eq_half hn ℓ]

/-- For equispaced points on `UnitAddCircle`, the minimum of the periodic theta sum is attained
at every midpoint `(ℓ + 1 / 2) / n` (`0 ≤ ℓ < n`). -/
theorem minCircleThetaSum_equispaced_eq_midpoint {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (ℓ : Fin n) :
    minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) =
      circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle))
        ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) := by
  simpa using minCircleThetaSum_equispaced_eq_midpoint_int hα hn (ℓ : ℤ)

/-- Characterization of minimizers of the equispaced theta sum via `n • x = 1 / 2`. -/
theorem circleThetaSum_equispaced_eq_min_iff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : UnitAddCircle) :
    circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) x =
        minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ↔
      n • x = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hαn : 0 < (n : ℝ) ^ 2 * α := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [circleThetaSum_equispaced_eq hα hn x, minCircleThetaSum_equispaced_eq_mul_half hα hn]
  constructor
  · intro heq
    have hpt : AddCircle.periodicTheta ((n : ℝ) ^ 2 * α) (n • x) =
        AddCircle.periodicTheta ((n : ℝ) ^ 2 * α) ((1 / 2 : ℝ) : UnitAddCircle) :=
      mul_left_cancel₀ hn_pos.ne' heq
    by_contra hne
    linarith [AddCircle.periodicTheta_half_lt hαn hne]
  · intro hx; rw [hx]

/-- Explicit midpoint characterization of minimizers of the equispaced theta sum. -/
theorem circleThetaSum_equispaced_eq_min_iff_exists {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : UnitAddCircle) :
    circleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) x =
        minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ↔
      ∃ k : ℤ, x = ((((k : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle) := by
  rw [circleThetaSum_equispaced_eq_min_iff hα hn x]
  constructor
  · intro hx
    induction x using QuotientAddGroup.induction_on with | H t =>
    rw [nsmul_coe_unitAddCircle] at hx
    have hsub : (((n : ℝ) * t - 1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hx, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    have hk_eq : (k : ℝ) = (n : ℝ) * t - 1 / 2 := by simpa using hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have ht : t = ((k : ℝ) + 1 / 2) / n := by field_simp [hn_ne]; linarith
    exact ⟨k, by rw [ht]⟩
  · rintro ⟨k, rfl⟩; exact nsmul_midpoint_eq_half hn k

/-- Exact alternating cosine series for the minimum of the equispaced periodic theta sum. -/
theorem minCircleThetaSum_equispaced_eq_tsum {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) =
      (n : ℝ) + 2 * (n : ℝ) * ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) *
        Real.exp (-Real.pi * α * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have hαn : 0 < (n : ℝ) ^ 2 * α := by positivity
  rw [minCircleThetaSum_equispaced_eq_mul_half hα hn, AddCircle.periodicTheta_coe,
    Real.periodicTheta_eq_cosineSeries hαn (1 / 2)]
  have htsum :
      (∑' ℓ : ℕ, Real.exp (-Real.pi * ((n : ℝ) ^ 2 * α) * (ℓ + 1 : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (ℓ + 1 : ℝ) * (1 / 2))) =
        ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 1) *
          Real.exp (-Real.pi * α * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    refine tsum_congr fun ℓ ↦ ?_
    have hcos : Real.cos (2 * Real.pi * (ℓ + 1 : ℝ) * (1 / 2)) = (-1 : ℝ) ^ (ℓ + 1) := by
      have harg : 2 * Real.pi * (ℓ + 1 : ℝ) * (1 / 2) = ((ℓ + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_nat_mul_pi]
    have hexp : -Real.pi * ((n : ℝ) ^ 2 * α) * (ℓ + 1 : ℝ) ^ 2 =
        -Real.pi * α * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 := by push_cast; ring
    rw [hcos, hexp, mul_comm]
  rw [htsum]; ring

/-- Quantitative asymptotic lower bound and tail estimate for the equispaced theta-sum minimum. -/
theorem minCircleThetaSum_equispaced_asymptotic {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ≤
      minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle))) ∧
    |minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) -
        ((n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2))| ≤
      2 * (n : ℝ) * Real.exp (-4 * Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-5 * Real.pi * α * (n : ℝ) ^ 2)) := by
  let f : ℕ → ℝ := fun ℓ ↦
    (-1 : ℝ) ^ (ℓ + 1) * Real.exp (-Real.pi * α * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf1 : ∀ ℓ : ℕ, |f ℓ| ≤ Real.exp (-(Real.pi * α * (n : ℝ) ^ 2)) *
      (Real.exp (-(3 * Real.pi * α * (n : ℝ) ^ 2))) ^ ℓ := fun ℓ ↦ by
    dsimp only [f]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : 1 + 3 * (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
      have hm := nat_le_sq_real ℓ; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ Real.pi * α * (n : ℝ) ^ 2)]
  obtain ⟨hsumm, htail1⟩ := abs_tsum_le_div_of_exp_bound (by positivity) hf1
  have h1 : (n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
      (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ≤
      minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) := by
    rw [minCircleThetaSum_equispaced_eq_tsum hα hn]
    have hneg : -(Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2))) ≤ ∑' ℓ : ℕ, f ℓ := by
      simpa only [neg_mul] using (abs_le.mp htail1).1
    have hmul := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2 * (n : ℝ))
    have hdiv_eq : 2 * (n : ℝ) * -(Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2))) =
        -(2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
          (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2))) := by ring
    linarith
  have hf2 : ∀ m : ℕ, |f (m + 1)| ≤ Real.exp (-(4 * Real.pi * α * (n : ℝ) ^ 2)) *
      (Real.exp (-(5 * Real.pi * α * (n : ℝ) ^ 2))) ^ m := fun m ↦ by
    dsimp only [f]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : 4 + 5 * (m : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
      have hm := nat_le_sq_real m; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ Real.pi * α * (n : ℝ) ^ 2)]
  obtain ⟨_, htail2⟩ := abs_tsum_le_div_of_exp_bound (by positivity) hf2
  have h2 : |minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) -
      ((n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2))| ≤
      2 * (n : ℝ) * Real.exp (-4 * Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-5 * Real.pi * α * (n : ℝ) ^ 2)) := by
    rw [minCircleThetaSum_equispaced_eq_tsum hα hn]
    have hsplit : ∑' ℓ : ℕ, f ℓ =
        -Real.exp (-Real.pi * α * (n : ℝ) ^ 2) + ∑' m : ℕ, f (m + 1) := by
      rw [hsumm.tsum_eq_zero_add]; simp [f]
    have hdiff : ((n : ℝ) + 2 * (n : ℝ) * ∑' ℓ : ℕ, f ℓ) -
        ((n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) =
        2 * (n : ℝ) * ∑' m : ℕ, f (m + 1) := by rw [hsplit]; ring
    change |(n : ℝ) + 2 * (n : ℝ) * ∑' ℓ : ℕ, f ℓ -
        ((n : ℝ) - 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2))| ≤ _
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left htail2 (by positivity : 0 ≤ 2 * (n : ℝ))
    simpa only [neg_mul, mul_div_assoc] using hmul
  exact ⟨h1, h2⟩

/-! ### 2. $L^1$ Estimates and Truncated Fourier Lower Bounds -/

/-- Mean-zero minimum upper bound for `circleThetaSum` in terms of its $L^1$ deviation from `n`. -/
theorem minCircleThetaSum_sub_le_neg_half_l1 {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) :
    minCircleThetaSum α x - (n : ℝ) ≤
      -(∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)|) / 2 := by
  let g : UnitAddCircle → ℝ := fun u ↦ circleThetaSum α x u - (n : ℝ)
  have hg : Continuous g := (continuous_circleThetaSum hα x).sub continuous_const
  have hint_c : Integrable (circleThetaSum α x) :=
    (continuous_circleThetaSum hα x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hvol : volume.real (Set.univ : Set UnitAddCircle) = 1 := by
    simp [Measure.real, AddCircle.measure_univ]
  have hmean : ∫ u : UnitAddCircle, g u = 0 := by
    dsimp only [g]
    rw [integral_sub hint_c (integrable_const _), integral_circleThetaSum hα x,
      integral_const, smul_eq_mul, hvol, one_mul, sub_self]
  obtain ⟨u₀, hu₀⟩ := AddCircle.min_continuous_periodic_le_neg_half_l1 hg hmean
  have hle := minCircleThetaSum_le hα x u₀
  dsimp only [g] at hu₀
  linarith

/-- Symmetric Fourier truncation of `circleThetaSum α x u` keeping frequencies `|k| ≤ N`. -/
def truncCircleThetaSum (α : ℝ) (N : ℕ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (u : UnitAddCircle) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).re

/-- Definitional unfolding of `truncCircleThetaSum`. -/
theorem truncCircleThetaSum_def (α : ℝ) (N : ℕ) {n : ℕ} (x : Fin n → UnitAddCircle)
    (u : UnitAddCircle) :
    truncCircleThetaSum α N x u =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).re := by rfl

private lemma continuous_truncCircleThetaSum (α : ℝ) (N : ℕ) {n : ℕ}
    (x : Fin n → UnitAddCircle) : Continuous (truncCircleThetaSum α N x) := by
  have hterm (k : ℤ) : Continuous (fun u : UnitAddCircle ↦
      Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).re) := by
    refine continuous_const.mul ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
      have hc : Continuous (fun u : UnitAddCircle ↦ (fourier k (u - x j)).re) :=
        Complex.continuous_re.comp
          ((fourier k).continuous.comp (continuous_id.sub continuous_const))
      have hfun : (fun u : UnitAddCircle ↦ ∑ i ∈ insert j s, (fourier k (u - x i)).re) =
          fun u ↦ (fourier k (u - x j)).re + ∑ i ∈ s, (fourier k (u - x i)).re := by
        funext u; exact Finset.sum_insert hj
      rw [hfun]; exact hc.add ih
  have hfun : truncCircleThetaSum α N x = fun u : UnitAddCircle ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).re :=
    funext (truncCircleThetaSum_def α N x)
  rw [hfun]
  induction (Finset.Icc (-(N : ℤ)) N) using Finset.induction with
  | empty => simp [continuous_const]
  | @insert k s hk ih =>
    have hadd : (fun u : UnitAddCircle ↦ ∑ m ∈ insert k s,
          Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ∑ j : Fin n, (fourier m (u - x j)).re) =
        fun u ↦ Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).re +
          ∑ m ∈ s, Real.exp (-Real.pi * α * (m : ℝ) ^ 2) *
            ∑ j : Fin n, (fourier m (u - x j)).re := by
      funext u; exact Finset.sum_insert hk
    rw [hadd]; exact (hterm k).add ih

private lemma im_fourier_neg_eq (k : ℤ) (y : UnitAddCircle) :
    (fourier (-k) y).im = -(fourier k y).im := by
  induction y using QuotientAddGroup.induction_on with | H t =>
  rw [im_fourier_coe_unitAddCircle, im_fourier_coe_unitAddCircle]
  have harg : 2 * Real.pi * ((-k : ℤ) : ℝ) * t = -(2 * Real.pi * (k : ℝ) * t) := by
    push_cast; ring
  rw [harg, Real.sin_neg]

private lemma ofReal_truncCircleThetaSum_sub_eq (α : ℝ) (N : ℕ) {n : ℕ}
    (x : Fin n → UnitAddCircle) (u : UnitAddCircle) :
    (truncCircleThetaSum α N x u - (n : ℝ) : ℂ) =
      ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) * ∑ j : Fin n, fourier (-k) (x j)) *
          fourier k u := by
  let S : ℂ := ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) * ∑ j : Fin n, fourier k (u - x j)
  have hS_re : S.re = truncCircleThetaSum α N x u := by
    dsimp only [S]
    rw [truncCircleThetaSum_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.re_ofReal_mul, Complex.re_sum]
  have hS_im : S.im = 0 := by
    dsimp only [S]
    rw [Complex.im_sum]
    simp_rw [Complex.im_ofReal_mul, Complex.im_sum]
    have hneg :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).im) =
          -∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ∑ j : Fin n, (fourier k (u - x j)).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩) (fun k _ ↦ ?_)
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · simp_rw [Int.cast_neg, neg_sq, im_fourier_neg_eq, Finset.sum_neg_distrib]
        ring
    linarith
  have hcoe : (truncCircleThetaSum α N x u : ℂ) = S := by
    apply Complex.ext <;> simp [hS_re, hS_im]
  have hS_split : S = (n : ℂ) + ∑ k ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
      ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) * ∑ j : Fin n, fourier (-k) (x j)) *
        fourier k u := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
    dsimp only [S]
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [fourier_sub_eq, ← Finset.mul_sum]; ring
  rw [hcoe, hS_split]; simp

private lemma sum_Icc_neg_self (N : ℕ) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, g k =
      g 0 + ∑ k ∈ Finset.range N, (g (k + 1 : ℕ) + g (-((k + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem1 : ((N + 1 : ℕ) : ℤ) ∉
        insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, Finset.sum_range_succ]; ring

private lemma trunc_single_eq_cosine_partial {α : ℝ} (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * (fourier k (t : UnitAddCircle)).re =
      1 + 2 * ∑ k ∈ Finset.range N,
        Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) := by
  rw [sum_Icc_neg_self]
  have h0 : Real.exp (-Real.pi * α * ((0 : ℤ) : ℝ) ^ 2) *
      (fourier (0 : ℤ) (t : UnitAddCircle)).re = 1 := by simp
  rw [h0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [re_fourier_coe_unitAddCircle, re_fourier_coe_unitAddCircle]
  push_cast
  have hcos : Real.cos (2 * Real.pi * -((k : ℝ) + 1) * t) =
      Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t) := by
    rw [show 2 * Real.pi * -((k : ℝ) + 1) * t = -(2 * Real.pi * ((k : ℝ) + 1) * t) by ring,
      Real.cos_neg]
  rw [hcos]
  ring

/-- Uniform ($L^\infty$) truncation error bound for `truncCircleThetaSum α N x`. -/
theorem abs_circleThetaSum_sub_truncCircleThetaSum_le {α : ℝ} (hα : 0 < α) (N : ℕ) {n : ℕ}
    (x : Fin n → UnitAddCircle) (u : UnitAddCircle) :
    |circleThetaSum α x u - truncCircleThetaSum α N x u| ≤
      2 * (n : ℝ) * ∑' m : ℕ, Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2) := by
  have htrunc_swap : truncCircleThetaSum α N x u = ∑ j : Fin n,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * (fourier k (u - x j)).re := by
    rw [truncCircleThetaSum_def]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [circleThetaSum_def, htrunc_swap, ← Finset.sum_sub_distrib]
  have hpt : ∀ j : Fin n,
      |AddCircle.periodicTheta α (u - x j) - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * (fourier k (u - x j)).re| ≤
        2 * ∑' m : ℕ, Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2) := fun j ↦ by
    generalize u - x j = y
    induction y using QuotientAddGroup.induction_on with | H t =>
    rw [AddCircle.periodicTheta_coe, Real.periodicTheta_eq_cosineSeries hα t,
      trunc_single_eq_cosine_partial N t]
    let g : ℕ → ℝ := fun k ↦ Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)
    have hg_bound : ∀ k : ℕ,
        |g k| ≤ Real.exp (-(Real.pi * α)) * (Real.exp (-(3 * Real.pi * α))) ^ k := fun k ↦ by
      dsimp only [g]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
      calc Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) *
            |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)|
          ≤ Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ = Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) := mul_one _
        _ ≤ Real.exp (-(Real.pi * α) + (k : ℝ) * -(3 * Real.pi * α)) := by
            refine Real.exp_le_exp.mpr ?_
            have hpoly : 1 + 3 * (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have hm := nat_le_sq_real k; push_cast; nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ Real.pi * α)]
    have hg_summ : Summable g :=
      (abs_tsum_le_div_of_exp_bound (by positivity) hg_bound).1
    have hg_abs_summ : Summable fun m : ℕ ↦ |g (m + N)| :=
      (hg_summ.abs).comp_injective (add_left_injective N)
    have hsplit : (1 + 2 * ∑' k : ℕ, g k) - (1 + 2 * ∑ k ∈ Finset.range N, g k) =
        2 * ∑' m : ℕ, g (m + N) := by
      have hst := hg_summ.sum_add_tsum_nat_add N
      change (1 + 2 * ∑' k : ℕ, g k) - (1 + 2 * ∑ k ∈ Finset.range N, g k) =
        2 * ∑' m : ℕ, g (m + N)
      linarith
    have hdiff :
        (1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * α * (k + 1 : ℝ) ^ 2) *
            Real.cos (2 * Real.pi * (k + 1 : ℝ) * t)) -
          (1 + 2 * ∑ k ∈ Finset.range N, Real.exp (-Real.pi * α * ((k + 1 : ℕ) : ℝ) ^ 2) *
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)) =
          2 * ∑' m : ℕ, g (m + N) := by
      simpa only [g, Nat.cast_add, Nat.cast_one] using hsplit
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htail_summ : Summable fun m : ℕ ↦
        Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2) := by
      simpa only [neg_mul] using (exp_tail_sum_le (Real.pi * α) (by positivity) N).1
    have hpt_tail : ∀ m : ℕ, |g (m + N)| ≤
        Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
      dsimp only [g]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), show (m + N + 1 : ℕ) = m + N + 1 from rfl]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact mul_le_mul_of_nonneg_left
      ((real_abs_tsum_le_tsum_abs hg_abs_summ).trans
        (hg_abs_summ.tsum_le_tsum hpt_tail htail_summ)) (by norm_num)
  calc |∑ j : Fin n, (AddCircle.periodicTheta α (u - x j) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * (fourier k (u - x j)).re)|
      ≤ ∑ j : Fin n, |AddCircle.periodicTheta α (u - x j) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * (fourier k (u - x j)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n,
          (2 * ∑' m : ℕ, Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = 2 * (n : ℝ) * ∑' m : ℕ, Real.exp (-Real.pi * α * ((m + N + 1 : ℕ) : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma integral_abs_trunc_sub_le {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) :
    ∫ u : UnitAddCircle, |truncCircleThetaSum α n x u - (n : ℝ)| ≤
      (∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)|) +
        2 * (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
          (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) := by
  let E : ℝ := 2 * (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
    (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3))))
  have htail :
      ∑' m : ℕ, Real.exp (-Real.pi * α * ((m + n + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
          (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3))) := by
    simpa only [neg_mul] using (exp_tail_sum_le (Real.pi * α) (by positivity) n).2
  have hpt : ∀ u : UnitAddCircle,
      |truncCircleThetaSum α n x u - (n : ℝ)| ≤ |circleThetaSum α x u - (n : ℝ)| + E := fun u ↦ by
    have htri : |truncCircleThetaSum α n x u - (n : ℝ)| ≤
        |circleThetaSum α x u - (n : ℝ)| +
          |circleThetaSum α x u - truncCircleThetaSum α n x u| := by
      have hsub : truncCircleThetaSum α n x u - (n : ℝ) =
          (circleThetaSum α x u - (n : ℝ)) - (circleThetaSum α x u - truncCircleThetaSum α n x u) :=
        by ring
      rw [hsub]; exact abs_sub _ _
    have herr := (abs_circleThetaSum_sub_truncCircleThetaSum_le hα n x u).trans
      (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * (n : ℝ)))
    linarith
  have hi1 : Integrable (fun u : UnitAddCircle ↦ |truncCircleThetaSum α n x u - (n : ℝ)|) :=
    ((continuous_truncCircleThetaSum α n x).sub
      continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun u : UnitAddCircle ↦ |circleThetaSum α x u - (n : ℝ)|) :=
    ((continuous_circleThetaSum hα x).sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hvol : volume.real (Set.univ : Set UnitAddCircle) = 1 := by
    simp [Measure.real, AddCircle.measure_univ]
  have hmono := integral_mono hi1 (hi2.add (integrable_const E)) hpt
  have hadd : ∫ u : UnitAddCircle, (|circleThetaSum α x u - (n : ℝ)| + E) =
      (∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)|) + E := by
    rw [integral_add hi2 (integrable_const E), integral_const, smul_eq_mul, hvol, one_mul]
  exact hmono.trans_eq hadd

private lemma card_erase_zero_Icc (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n).erase 0).card = 2 * n := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr (by omega)
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

/-- McGehee–Pigno–Smith $L^1$ lower bound on the deviation of `circleThetaSum α x` from its mean
`n`, in terms of its first `n` nonzero Fourier coefficients. -/
theorem l1_lower_bound_circleThetaSum_mcGPS {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) :
    (1 / (400 * (n : ℝ))) *
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
          Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ -
      2 * (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
        (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) ≤
      ∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_nonneg (fun _ ↦ abs_nonneg _)]
  let s : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).erase 0
  let c : ℤ → ℂ := fun k ↦
    (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) * ∑ j : Fin n, fourier (-k) (x j)
  have hc_norm : ∀ k : ℤ,
      ‖c k‖ = Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ :=
    fun k ↦ by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcard : s.card = 2 * n := card_erase_zero_Icc n
  have hmps := AddCircle.mcGeheePignoSmith_l1_lower_bound_int_one_div_200 s c
  have htrunc_eq : ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ =
      ∫ u : UnitAddCircle, |truncCircleThetaSum α n x u - (n : ℝ)| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [s, c]
    rw [← ofReal_truncCircleThetaSum_sub_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hterm : (1 / (400 * (n : ℝ))) *
      ∑ k ∈ s, Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
      (1 / 200 : ℝ) * ∑ k ∈ s, ‖c k‖ / ((s.filter fun m ↦ m ≤ k).card : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hc_norm]
    have hflt_pos : 0 < (s.filter fun m ↦ m ≤ k).card :=
      Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, le_rfl⟩⟩
    have hflt_le : ((s.filter fun m ↦ m ≤ k).card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcard
    have hdiv : 1 / (2 * (n : ℝ)) ≤ 1 / ((s.filter fun m ↦ m ≤ k).card : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hflt_pos) hflt_le
    have hcoeff_nn : 0 ≤ Real.exp (-Real.pi * α * (k : ℝ) ^ 2) *
        ‖∑ j : Fin n, fourier (-k) (x j)‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    calc (1 / (400 * (n : ℝ))) *
          (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖)
        = (1 / 200 : ℝ) * (1 / (2 * (n : ℝ))) *
            (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖) := by
          ring
      _ ≤ (1 / 200 : ℝ) * (1 / ((s.filter fun m ↦ m ≤ k).card : ℝ)) *
            (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖) := by
          gcongr
      _ = (1 / 200 : ℝ) *
            (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ /
              ((s.filter fun m ↦ m ≤ k).card : ℝ)) := by
          ring
  linarith [hterm, hmps, htrunc_eq, integral_abs_trunc_sub_le hα x]

/-- Elementary referee's averaged $L^1$ lower bound on the deviation of `circleThetaSum α x`
from its mean `n`. -/
theorem l1_lower_bound_circleThetaSum_referee {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → UnitAddCircle) :
    (1 / (2 * (n : ℝ))) *
        ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
          Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ -
      2 * (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
        (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) ≤
      ∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [integral_nonneg (fun _ ↦ abs_nonneg _)]
  let s : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).erase 0
  let c : ℤ → ℂ := fun k ↦
    (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℂ) * ∑ j : Fin n, fourier (-k) (x j)
  have havg := AddCircle.l1_lower_bound_avg_of_trigPoly s c
  have hcard : s.card = 2 * n := card_erase_zero_Icc n
  have hmax : (max 1 s.card : ℝ) = 2 * (n : ℝ) := by
    rw [hcard]
    have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    push_cast
    exact max_eq_right h1
  have hsum_norm : ∑ k ∈ s, ‖c k‖ = ∑ k ∈ s,
      Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htrunc_eq : ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ =
      ∫ u : UnitAddCircle, |truncCircleThetaSum α n x u - (n : ℝ)| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [s, c]
    rw [← ofReal_truncCircleThetaSum_sub_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hmax, hsum_norm, htrunc_eq] at havg
  linarith [havg, integral_abs_trunc_sub_le hα x]

/-! ### 3. Exponentially Small First `n - 1` Fourier Coefficients -/

private lemma fourier_coeff_stronger_core {α : ℝ} (hα : 0 < α) {n : ℕ} (hn2 : 2 ≤ n)
    (hlarge : 2000 * (n : ℝ) < Real.exp (Real.pi * α * (2 * (n : ℝ) - 1)))
    (x : Fin n → UnitAddCircle)
    (hmin : minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
      minCircleThetaSum α x)
    {k : ℤ} (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs ≤ n) :
    ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
      2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) := by
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hk_mem : k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hsingle : Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
      ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
        Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-m) (x j)‖ :=
    Finset.single_le_sum (f := fun m : ℤ ↦
      Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-m) (x j)‖)
      (fun m _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hk_mem
  have hasy := (minCircleThetaSum_equispaced_asymptotic hα hn_pos).1
  have hbasic := minCircleThetaSum_sub_le_neg_half_l1 hα x
  have hmc := l1_lower_bound_circleThetaSum_mcGPS hα x
  have hmc_half : (1 / (800 * (n : ℝ))) *
      ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
        Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-m) (x j)‖ -
      (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
        (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) ≤
      (∫ u : UnitAddCircle, |circleThetaSum α x u - (n : ℝ)|) / 2 := by
    have hdiv := div_le_div_of_nonneg_right hmc (by norm_num : (0 : ℝ) ≤ 2)
    have hlin : ((1 / (400 * (n : ℝ))) *
        ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
          Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-m) (x j)‖ -
        2 * (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
          (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3))))) / 2 =
        (1 / (800 * (n : ℝ))) *
          ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).erase 0,
            Real.exp (-Real.pi * α * (m : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-m) (x j)‖ -
        (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
          (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) := by ring
    rwa [hlin] at hdiv
  have hterm_le : (1 / (800 * (n : ℝ))) *
      (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖) ≤
      2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
          (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) +
        (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
          (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) :=
    (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans (by linarith)
  have hexp_inv : Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) < 1 / 4000 := by
    have h4000 : (4000 : ℝ) < Real.exp (Real.pi * α * (2 * (n : ℝ) - 1)) := by linarith
    rw [show -Real.pi * α * (2 * (n : ℝ) - 1) = -(Real.pi * α * (2 * (n : ℝ) - 1)) by ring,
      Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) h4000
  have hexp_2n1 : Real.exp (-Real.pi * α * (2 * (n : ℝ) + 1)) < 1 / 4000 :=
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans_lt hexp_inv
  have hexp_2n3 : Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)) < 1 / 4000 :=
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans_lt hexp_inv
  have hexp_3n2 : Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2) < 1 / 4000 := by
    refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_inv
    have h3 : 2 * (n : ℝ) - 1 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.pi * α)]
  have hden1 : (3999 / 4000 : ℝ) < 1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2) := by linarith
  have hden2 : (3999 / 4000 : ℝ) < 1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)) := by linarith
  have hsplit_exp : Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) =
      Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * Real.exp (-Real.pi * α * (2 * (n : ℝ) + 1)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hbound1 : 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
      (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ≤
      (8000 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by
    calc 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
          (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2))
        ≤ 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) / (3999 / 4000) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden1.le
      _ = (8000 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by ring
  have hbound2 : (n : ℝ) * (Real.exp (-Real.pi * α * ((n + 1 : ℕ) : ℝ) ^ 2) /
      (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3)))) ≤
      (1 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by
    rw [hsplit_exp]
    have hnum_le : Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
        Real.exp (-Real.pi * α * (2 * (n : ℝ) + 1)) ≤
        Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * (1 / 4000) :=
      mul_le_mul_of_nonneg_left hexp_2n1.le (Real.exp_pos _).le
    calc (n : ℝ) * (Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
            Real.exp (-Real.pi * α * (2 * (n : ℝ) + 1)) /
            (1 - Real.exp (-Real.pi * α * (2 * (n : ℝ) + 3))))
        ≤ (n : ℝ) * ((Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * (1 / 4000)) / (3999 / 4000)) := by
          gcongr
      _ = (1 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by ring
  have hmul_800 : Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
      2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by
    have hcomb := hterm_le.trans (add_le_add hbound1 hbound2)
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 800 * (n : ℝ))
    have h800_eq : 800 * (n : ℝ) * ((1 / (800 * (n : ℝ))) *
        (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖)) =
        Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖ := by
      field_simp [hn_r.ne']
    rw [h800_eq] at hmul
    have hrhs : 800 * (n : ℝ) *
        ((8000 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) +
          (1 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) ≤
        2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) := by
      rw [show 800 * (n : ℝ) *
          ((8000 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) +
            (1 / 3999 : ℝ) * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) =
          (6400800 / 3999 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) by ring,
        show 2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) =
          (2000 : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hmul.trans hrhs
  have hfin := mul_le_mul_of_nonneg_left hmul_800 (Real.exp_pos (Real.pi * α * (k : ℝ) ^ 2)).le
  have hlhs_fin : Real.exp (Real.pi * α * (k : ℝ) ^ 2) *
      (Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖∑ j : Fin n, fourier (-k) (x j)‖) =
      ‖∑ j : Fin n, fourier (-k) (x j)‖ := by
    rw [← mul_assoc, ← Real.exp_add, show Real.pi * α * (k : ℝ) ^ 2 +
      -Real.pi * α * (k : ℝ) ^ 2 = 0 by ring, Real.exp_zero, one_mul]
  have hrhs_fin : Real.exp (Real.pi * α * (k : ℝ) ^ 2) *
      (2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2)) =
      2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rwa [hlhs_fin, hrhs_fin] at hfin

/-- Exponentially small upper bound on the first `n - 1` Fourier coefficients of any
configuration on `UnitAddCircle` whose minimum periodic theta sum is at least the equispaced
minimum. -/
theorem fourier_coeff_small_of_max_min {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {x : Fin n → UnitAddCircle}
    (hmin : minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
      minCircleThetaSum α x)
    {k : ℤ} (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < n) :
    ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
      2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
  have hn2 : 2 ≤ n := by omega
  rcases le_or_gt (Real.exp (Real.pi * α * (2 * (n : ℝ) - 1))) (2000 * (n : ℝ)) with
      hsmall | hlarge
  · have hsum_le : ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤ (n : ℝ) := by
      calc ‖∑ j : Fin n, fourier (-k) (x j)‖
          ≤ ∑ j : Fin n, ‖fourier (-k) (x j)‖ := norm_sum_le _ _
        _ = (n : ℝ) := by simp [fourier_apply]
    have hexp_ge : 1 ≤ 2000 * (n : ℝ) * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
      have hdiv := mul_le_mul_of_nonneg_right hsmall
        (Real.exp_pos (-Real.pi * α * (2 * (n : ℝ) - 1))).le
      rwa [← Real.exp_add, show Real.pi * α * (2 * (n : ℝ) - 1) +
        -Real.pi * α * (2 * (n : ℝ) - 1) = 0 by ring, Real.exp_zero] at hdiv
    calc ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤ (n : ℝ) := hsum_le
      _ ≤ (n : ℝ) * (2000 * (n : ℝ) * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1))) :=
          le_mul_of_one_le_right (Nat.cast_nonneg n) hexp_ge
      _ = 2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by ring
  · have hstr := fourier_coeff_stronger_core hα hn2 hlarge x hmin hk1 hk2.le
    have hkn : (k.natAbs : ℝ) ≤ (n : ℝ) - 1 := by
      have hr : (k.natAbs : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k.natAbs + 1 ≤ n)
      linarith
    have hksq : (k : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
      have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs]; exact congrArg Int.cast (Int.abs_eq_natAbs k)
      rw [← sq_abs (k : ℝ), hka]
      exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]) hkn
    have hexp_le : Real.exp (-Real.pi * α * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) ≤
        Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hgap : 2 * (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ Real.pi * α)]
    exact hstr.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- Real-coordinate version of `fourier_coeff_small_of_max_min`. -/
theorem expSum_small_of_max_min {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hmin : minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
      minCircleThetaSum α (fun j : Fin n ↦ (x j : UnitAddCircle)))
    {k : ℤ} (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < n) :
    ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤
      2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
  simpa only [fourier_neg_coe_unitAddCircle] using
    fourier_coeff_small_of_max_min hα hn hmin hk1 hk2

private lemma exists_nat_pow_mul_exp_lt {α : ℝ} (hα : 0 < α) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      (n : ℝ) ^ p * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) < c := by
  let a : ℝ := 2 * Real.pi * α
  have ha : 0 < a := by positivity
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (a * (n : ℝ)) ^ p * Real.exp (-(a * (n : ℝ))))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
      (Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)))
      Filter.atTop (nhds 0) := by
    have hconst := hbase.const_mul (Real.exp (Real.pi * α) / a ^ p)
    rw [mul_zero] at hconst
    refine hconst.congr fun n ↦ ?_
    have hmul_pow : (a * (n : ℝ)) ^ p / a ^ p = (n : ℝ) ^ p := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero p ha.ne')]
    have hexp_eq : Real.exp (Real.pi * α) * Real.exp (-(a * (n : ℝ))) =
        Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    calc Real.exp (Real.pi * α) / a ^ p * ((a * (n : ℝ)) ^ p * Real.exp (-(a * (n : ℝ))))
        = ((a * (n : ℝ)) ^ p / a ^ p) * (Real.exp (Real.pi * α) * Real.exp (-(a * (n : ℝ)))) := by
          ring
      _ = (n : ℝ) ^ p * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by rw [hmul_pow, hexp_eq]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc))
  exact ⟨max 2 N₀, le_max_left _ _, fun n hn ↦ hN₀ n ((le_max_right 2 N₀).trans hn)⟩

/-- Sharper remark bound on the first `n` Fourier coefficients for `n` sufficiently large
depending on `α`. -/
theorem fourier_coeff_stronger_of_large {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → UnitAddCircle,
      minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
        minCircleThetaSum α x →
      ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs ≤ n →
        ‖∑ j : Fin n, fourier (-k) (x j)‖ ≤
          2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) := by
  obtain ⟨N, hN2, hN⟩ := exists_nat_pow_mul_exp_lt hα 1 (by norm_num : (0 : ℝ) < 1 / 2000)
  refine ⟨N, hN2, fun n hn x hmin k hk1 hk2 ↦ ?_⟩
  have hlt := hN n hn
  rw [pow_one] at hlt
  have hlarge : 2000 * (n : ℝ) < Real.exp (Real.pi * α * (2 * (n : ℝ) - 1)) := by
    have he := mul_lt_mul_of_pos_right hlt (Real.exp_pos (Real.pi * α * (2 * (n : ℝ) - 1)))
    have hlhs : (n : ℝ) * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) *
        Real.exp (Real.pi * α * (2 * (n : ℝ) - 1)) = (n : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, show -Real.pi * α * (2 * (n : ℝ) - 1) +
        Real.pi * α * (2 * (n : ℝ) - 1) = 0 by ring, Real.exp_zero, mul_one]
    rw [hlhs] at he
    linarith
  exact fourier_coeff_stronger_core hα (hN2.trans hn) hlarge x hmin hk1 hk2

/-! ### 4. Regularity of Gaps and Part 1 Conclusion -/

private lemma inv_1000_pow_four_le {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (1000 * (n : ℝ) ^ 4) ≤ 1 / (4 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Regularity of gaps via Fejér stability: if the first `n - 1` exponential sums are bounded by
`ε ≤ 1 / (1000 * n ^ 4)`, then up to permutation and a shift `z ∈ [0, 1]`, the points are within
`ε` of the equispaced grid on `UnitAddCircle`. -/
theorem regular_gaps_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (1000 * (n : ℝ) ^ 4))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε) :
    ∃ perm : Equiv.Perm (Fin n), ∃ z ∈ Set.Icc (0 : ℝ) 1,
      ∀ j : Fin n, ‖((x (perm j) - (j : ℝ) / n - z : ℝ) : UnitAddCircle)‖ ≤ ε := by
  obtain ⟨perm, z₀, hbound⟩ := AddCircle.exists_perm_shift_of_expSum_small hn hε0
    (hε1.trans (inv_1000_pow_four_le hn)) hexp
  refine ⟨perm, Int.fract z₀, ⟨Int.fract_nonneg z₀, (Int.fract_lt_one z₀).le⟩, fun j ↦ ?_⟩
  have hdiff : x (perm j) - (j : ℝ) / n - Int.fract z₀ =
      (x (perm j) - (j : ℝ) / n - z₀) + ((⌊z₀⌋ : ℤ) : ℝ) := by rw [Int.fract]; ring
  rw [hdiff, AddCircle.coe_add, coe_int_unitAddCircle, add_zero]
  exact hbound j

/-- Zero-sum perturbation form of `regular_gaps_of_expSum_small`. -/
theorem regular_gaps_zero_sum_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (1000 * (n : ℝ) ^ 4))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε) :
    ∃ perm : Equiv.Perm (Fin n), ∃ z ∈ Set.Icc (0 : ℝ) 1, ∃ η : Fin n → ℝ,
      (∑ j : Fin n, η j = 0) ∧ (∀ j : Fin n, |η j| ≤ 2 * ε) ∧
      (∀ j : Fin n,
        ((x (perm j) : ℝ) : UnitAddCircle) = (((j : ℝ) / n + z + η j : ℝ) : UnitAddCircle)) := by
  obtain ⟨perm, z₀, η, hsum, hη, hcoe⟩ := AddCircle.exists_perm_shift_zero_sum_of_expSum_small hn
    hε0 (hε1.trans (inv_1000_pow_four_le hn)) hexp
  refine ⟨perm, Int.fract z₀, ⟨Int.fract_nonneg z₀, (Int.fract_lt_one z₀).le⟩,
    η, hsum, hη, fun j ↦ ?_⟩
  have hshift : (j : ℝ) / n + z₀ + η j =
      ((j : ℝ) / n + Int.fract z₀ + η j) + ((⌊z₀⌋ : ℤ) : ℝ) := by rw [Int.fract]; ring
  rw [hcoe j, hshift, AddCircle.coe_add, coe_int_unitAddCircle, add_zero]

/-- **Part 1 conclusion**: for every `α > 0` and all sufficiently large `n`, any configuration
`x : Fin n → UnitAddCircle` with minimum theta sum at least that of the equispaced grid can be
written (up to permutation and shift `z`) as `j / n + z + ε_j` with `∑ ε_j = 0` and
`|ε_j| ≤ 4000 * n ^ 2 * exp (-π * α * (2 * n - 1)) ≤ 1 / (1000 * n ^ 4)`. -/
theorem optimal_config_exp_close_to_equispaced {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → UnitAddCircle,
      minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
        minCircleThetaSum α x →
      ∃ perm : Equiv.Perm (Fin n), ∃ z : ℝ, ∃ ε : Fin n → ℝ,
        (∑ j : Fin n, ε j = 0) ∧
        (∀ j : Fin n,
          |ε j| ≤ 4000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1))) ∧
        (∀ j : Fin n, |ε j| ≤ 1 / (1000 * (n : ℝ) ^ 4)) ∧
        (∀ j : Fin n, x (perm j) = (((j : ℝ) / n + z + ε j : ℝ) : UnitAddCircle)) := by
  obtain ⟨N, hN2, hN⟩ := exists_nat_pow_mul_exp_lt hα 6 (by norm_num : (0 : ℝ) < 1 / 4000000)
  refine ⟨N, hN2, fun n hn x hmin ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let ε₀ : ℝ := 2000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  have h2ε₀_le : 2 * ε₀ ≤ 1 / (1000 * (n : ℝ) ^ 4) := by
    have hlt := hN n hn
    have h4 : 4000000 * ((n : ℝ) ^ 6 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1))) < 1 := by
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hmul : 2 * ε₀ * (1000 * (n : ℝ) ^ 4) =
        4000000 * ((n : ℝ) ^ 6 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1))) := by
      dsimp only [ε₀]; ring
    linarith
  have hε₀_le : ε₀ ≤ 1 / (1000 * (n : ℝ) ^ 4) := by linarith
  let xr : Fin n → ℝ := fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 (x j)).1
  have hxr_coe : ∀ j : Fin n, (xr j : UnitAddCircle) = x j := fun j ↦
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x j)
  have hmin_r : minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ≤
      minCircleThetaSum α (fun j : Fin n ↦ (xr j : UnitAddCircle)) := by
    simpa only [hxr_coe] using hmin
  have hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * xr j)‖ ≤ ε₀ := fun k hk1 hk2 ↦
    expSum_small_of_max_min hα hn_pos hmin_r hk1 hk2
  obtain ⟨perm, z, _, η, hsum, hη, hcoe⟩ :=
    regular_gaps_zero_sum_of_expSum_small hn_pos hε₀_pos hε₀_le hexp
  refine ⟨perm, z, η, hsum, fun j ↦ ?_, fun j ↦ (hη j).trans h2ε₀_le, fun j ↦ ?_⟩
  · have h2 : 2 * ε₀ = 4000 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (2 * (n : ℝ) - 1)) := by
      dsimp only [ε₀]; ring
    exact (hη j).trans_eq h2
  · rw [← hxr_coe (perm j), hcoe j]

end Papers.arxiv_2305_01532

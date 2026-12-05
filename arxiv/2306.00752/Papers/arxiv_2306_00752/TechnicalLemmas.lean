module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2306_00752.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Technical Lemmas: Orlicz Norms, Scalar Bernstein, Submatrix Compression, and Frobenius Bounds

Formalizes the technical tools from Appendices F.1, H.3, and H.4 of `arXiv:2306.00752v1` under
standard Lean axioms:
- Lemma 2 (`main.tex:715-717`, Vershynin Lemma 5.14: `psiOrliczNorm_sq_bounds`) and Proposition 1
  (`\label{th:bernstein}`, Vershynin Corollary 5.17: `subexponential_bernstein_avg`,
  `subexponential_bernstein_avg_ge_log_two`), together with the Rademacher counterexample at small
  `t > 0` without the prefactor `2` (`not_subexponential_bernstein_avg_without_factor_two`).
- Coordinate-restriction compression matrices `coordRestrict` (`Q_J`) and their transpose right
  inverses (`coordRestrict_mul_transpose`, `transpose_mul_coordRestrict`, and diagonal-factor
  multiplicativity `coordRestrict_mul_of_isDiag_left` / `coordRestrict_mul_of_isDiag_right`) from
  Appendix H.3 (`main.tex:1412-1425`).
- Exact and upper-bounded expected squared Frobenius norms under independent Bernoulli missingness
  (`integral_frobenius_sq_hadamard_bernoulli_eq`, `integral_frobenius_sq_hadamard_bernoulli_le`)
  from Appendix H.4 (`\label{proof:frobenius}`).

## Main declarations

* `Papers.«arxiv-2306.00752».psiOrliczNorm_sq_bounds`
* `Papers.«arxiv-2306.00752».subexponential_bernstein_avg`
* `Papers.«arxiv-2306.00752».subexponential_bernstein_avg_ge_log_two`
* `Papers.«arxiv-2306.00752».not_subexponential_bernstein_avg_without_factor_two`
* `Papers.«arxiv-2306.00752».coordRestrict`, `coordRestrict_def`, `coordRestrict_apply`
* `Papers.«arxiv-2306.00752».coordRestrict_mul_transpose`, `transpose_mul_coordRestrict`
* `Papers.«arxiv-2306.00752».coordRestrict_mul_of_isDiag_left`,
  `Papers.«arxiv-2306.00752».coordRestrict_mul_of_isDiag_right`
* `Papers.«arxiv-2306.00752».integral_frobenius_sq_hadamard_bernoulli_eq`
* `Papers.«arxiv-2306.00752».integral_frobenius_sq_hadamard_bernoulli_le`

## Source correspondence

* Appendix F.1 (`\label{th:bernstein}` and `main.tex:715-717`): `psiOrliczNorm_sq_bounds`,
  `subexponential_bernstein_avg`, `subexponential_bernstein_avg_ge_log_two`,
  `not_subexponential_bernstein_avg_without_factor_two`.
* Appendix H.3 (`main.tex:1412-1425`): `coordRestrict`, `coordRestrict_mul_transpose`,
  `transpose_mul_coordRestrict`, `coordRestrict_mul_of_isDiag_left`,
  `coordRestrict_mul_of_isDiag_right`.
* Appendix H.4 (`\label{proof:frobenius}`): `integral_frobenius_sq_hadamard_bernoulli_eq`,
  `integral_frobenius_sq_hadamard_bernoulli_le`.

## Formalization notes

* **Small-`t` prefactor in Appendix F.1 (`\label{th:bernstein}`)**: Vershynin Corollary 5.17 gives
  confidence `1 - 2 * exp (-t)` for all `t > 0` (`subexponential_bernstein_avg`), or `1 - exp (-t)`
  for `t ≥ log 2` (`subexponential_bernstein_avg_ge_log_two`); the printed `1 - exp (-t)` bound for
  all `t > 0` fails at small `t > 0` (`not_subexponential_bernstein_avg_without_factor_two`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Orlicz and scalar Bernstein inequalities -/

section OrliczBernstein

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-sided Orlicz comparison between `‖V^2‖_{ψ_1}` and `‖V‖_{ψ_2}^2` (Vershynin Lemma 5.14). -/
theorem psiOrliczNorm_sq_bounds (V : Ω → ℝ) (μ : Measure Ω) :
    (psiOrliczNorm 2 V μ) ^ 2 ≤ psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ ∧
      psiOrliczNorm 1 (fun ω ↦ (V ω) ^ 2) μ ≤ 2 * (psiOrliczNorm 2 V μ) ^ 2 :=
  psiOrliczNorm_two_sq_le_one_sq_and_le_two_mul V μ

/-- **Sub-exponential Bernstein inequality for empirical averages** (Vershynin Corollary 5.17):
there exists an absolute constant `C > 0` such that for any `n ≥ 1`, independent centered
`Z : Fin n → Ω' → ℝ` with `‖Z i‖_{ψ_1} ≤ K` (`K > 0`), and every `t > 0`,
`μ.real {ω | |(n : ℝ)⁻¹ * ∑ i, Z i ω| ≤ C * K * max √(t / n) (t / n)} ≥ 1 - 2 * exp (-t)`. -/
theorem subexponential_bernstein_avg :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω' : Type u} [MeasurableSpace Ω'] {μ : Measure Ω'}
      [IsProbabilityMeasure μ] {n : ℕ}, 0 < n → ∀ {Z : Fin n → Ω' → ℝ} {K : ℝ}, 0 < K →
      iIndepFun Z μ → (∀ i, AEStronglyMeasurable (Z i) μ) → (∀ i, MemOrliczPsi 1 (Z i) μ) →
      (∀ i, ∫ ω, Z i ω ∂μ = 0) → (∀ i, psiOrliczNorm 1 (Z i) μ ≤ K) → ∀ t : ℝ, 0 < t →
        1 - 2 * Real.exp (-t) ≤
          μ.real {ω | |(n : ℝ)⁻¹ * ∑ i, Z i ω| ≤
            C * K * max (Real.sqrt (t / (n : ℝ))) (t / (n : ℝ))} := by
  obtain ⟨K₀, hK₀, hbern⟩ := exists_bernstein_tail_of_memOrliczPsi_one.{u}
  refine ⟨max (Real.sqrt K₀) K₀, lt_of_lt_of_le hK₀ (le_max_right _ _),
    fun {Ω'} _ {μ} _ {n} hn {Z} {K} hK hindep hZm hmem hmean hle t ht ↦ ?_⟩
  set C : ℝ := max (Real.sqrt K₀) K₀
  have hC_pos : 0 < C := lt_of_lt_of_le hK₀ (le_max_right _ _)
  have hC_sq : K₀ ≤ C ^ 2 := by
    simpa only [Real.sq_sqrt hK₀.le] using
      pow_le_pow_left₀ (Real.sqrt_nonneg K₀) (le_max_left (Real.sqrt K₀) K₀) 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set u : ℝ := C * K * max (Real.sqrt (t / (n : ℝ))) (t / (n : ℝ))
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hC_pos.le hK.le)
    ((Real.sqrt_nonneg _).trans (le_max_left _ _))
  set A : Set Ω' := {ω | |(n : ℝ)⁻¹ * ∑ i, Z i ω| ≤ u}
  set B : Set Ω' := {ω | (n : ℝ) * u ≤ |∑ i, Z i ω|}
  have hSm : AEStronglyMeasurable (fun ω ↦ ∑ i, Z i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hZm i
  have hA_meas : NullMeasurableSet A μ :=
    nullMeasurableSet_le ((hSm.const_mul (n : ℝ)⁻¹).norm.aemeasurable) aemeasurable_const
  have hcompl : Aᶜ ⊆ B := fun ω (hω : ¬ |(n : ℝ)⁻¹ * ∑ i, Z i ω| ≤ u) ↦ by
    have hlt := not_le.mp hω
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hlt
    exact ((lt_inv_mul_iff₀ hn_pos).mp hlt).le
  have hprob_add : μ.real A + μ.real Aᶜ = 1 := by
    simpa [probReal_univ] using measureReal_add_measureReal_compl₀ hA_meas
  have htail : μ.real B ≤ 2 * Real.exp (-t) := by
    refine (hbern hn hK hindep hZm hmem hmean hle ((n : ℝ) * u) (mul_nonneg hn_pos.le hu_nn)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have h1 : t ≤ (1 / K₀) * (((n : ℝ) * u) ^ 2 / ((n : ℝ) * K ^ 2)) := by
      have hpow := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hC_pos.le hK.le) :
          C * K * Real.sqrt (t / (n : ℝ)) ≤ u) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg ht.le hn_pos.le)] at hpow
      rw [show ((n : ℝ) * u) ^ 2 / ((n : ℝ) * K ^ 2) = (n : ℝ) * (u ^ 2 / K ^ 2) by
        field_simp [hn_pos.ne', hK.ne'], one_div, inv_mul_eq_div, le_div_iff₀ hK₀]
      have hmuln := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (sq_pos_of_pos hK)).mpr (by linarith) : C ^ 2 * (t / (n : ℝ)) ≤ u ^ 2 / K ^ 2)
        hn_pos.le
      rw [show (n : ℝ) * (C ^ 2 * (t / (n : ℝ))) = C ^ 2 * t by field_simp [hn_pos.ne']] at hmuln
      nlinarith
    have h2 : t ≤ (1 / K₀) * ((n : ℝ) * u / K) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hK₀, le_div_iff₀ hK]
      have hmuln := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hC_pos.le hK.le) :
          C * K * (t / (n : ℝ)) ≤ u) hn_pos.le
      rw [show (n : ℝ) * (C * K * (t / (n : ℝ))) = C * K * t by field_simp [hn_pos.ne']] at hmuln
      linarith [mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt K₀) K₀) (mul_pos hK ht).le]
    have hmin : t ≤ (1 / K₀) * min (((n : ℝ) * u) ^ 2 / ((n : ℝ) * K ^ 2)) ((n : ℝ) * u / K) := by
      rw [mul_min_of_nonneg _ _ (one_div_nonneg.mpr hK₀.le)]; exact le_min h1 h2
    linarith
  have hcompl_le : μ.real Aᶜ ≤ μ.real B := measureReal_mono hcompl
  linarith

/-- **One-sided confidence `1 - exp (-t)` Bernstein inequality for `t ≥ Real.log 2`**:
when `Real.log 2 ≤ t`, the factor of `2` in `subexponential_bernstein_avg` is absorbed into `C`. -/
theorem subexponential_bernstein_avg_ge_log_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω' : Type u} [MeasurableSpace Ω'] {μ : Measure Ω'}
      [IsProbabilityMeasure μ] {n : ℕ}, 0 < n → ∀ {Z : Fin n → Ω' → ℝ} {K : ℝ}, 0 < K →
      iIndepFun Z μ → (∀ i, AEStronglyMeasurable (Z i) μ) → (∀ i, MemOrliczPsi 1 (Z i) μ) →
      (∀ i, ∫ ω, Z i ω ∂μ = 0) → (∀ i, psiOrliczNorm 1 (Z i) μ ≤ K) →
      ∀ t : ℝ, Real.log 2 ≤ t → 1 - Real.exp (-t) ≤ μ.real {ω | |(n : ℝ)⁻¹ * ∑ i, Z i ω| ≤
        C * K * max (Real.sqrt (t / (n : ℝ))) (t / (n : ℝ))} := by
  obtain ⟨C₀, hC₀, havg⟩ := subexponential_bernstein_avg.{u}
  refine ⟨2 * C₀, mul_pos two_pos hC₀,
    fun {Ω'} _ {μ} _ {n} hn {Z} {K} hK hindep hZm hmem hmean hle t ht ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep := havg hn hK hindep hZm hmem hmean hle (t + Real.log 2) (by linarith)
  rw [show 2 * Real.exp (-(t + Real.log 2)) = Real.exp (-t) by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]; ring] at hstep
  refine hstep.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiv_le : (t + Real.log 2) / (n : ℝ) ≤ 2 * (t / (n : ℝ)) := by
    rw [show 2 * (t / (n : ℝ)) = (2 * t) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsqrt_le : Real.sqrt ((t + Real.log 2) / (n : ℝ)) ≤ 2 * Real.sqrt (t / (n : ℝ)) :=
    (Real.sqrt_le_sqrt hdiv_le).trans <| Real.sqrt_mul zero_le_two _ ▸
      mul_le_mul_of_nonneg_right ((Real.sqrt_le_left zero_le_two).mpr (by norm_num))
        (Real.sqrt_nonneg _)
  have hmax : max (Real.sqrt ((t + Real.log 2) / (n : ℝ))) ((t + Real.log 2) / (n : ℝ)) ≤
      2 * max (Real.sqrt (t / (n : ℝ))) (t / (n : ℝ)) := by
    rw [mul_max_of_nonneg _ _ zero_le_two]; exact max_le_max hsqrt_le hdiv_le
  exact hω.trans ((mul_le_mul_of_nonneg_left hmax (mul_nonneg hC₀.le hK.le)).trans_eq (by ring))

/-- **Sharpness counterexample for `subexponential_bernstein_avg` without the prefactor `2` at
small `t > 0`**: for a single Rademacher variable (`n = 1`, `|Z_0| = 1` a.s., `K = (log 2)⁻¹`),
no `C > 0` satisfies `1 - exp (-t) ≤ μ.real {|Z_0| ≤ C * K * max (√t) t}` for all `t > 0`. -/
theorem not_subexponential_bernstein_avg_without_factor_two (C : ℝ) (hC : 0 < C) :
    let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let Z : Fin 1 → ℝ → ℝ := fun _ x ↦ x; let K : ℝ := (Real.log 2)⁻¹
    ∃ t : ℝ, 0 < t ∧ ¬ (1 - Real.exp (-t) ≤
      μ.real {x | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, Z i x| ≤
        C * K * max (Real.sqrt (t / ((1 : ℕ) : ℝ))) (t / ((1 : ℕ) : ℝ))}) := by
  intro μ Z K
  have hK : 0 < K := inv_pos.mpr (Real.log_pos one_lt_two)
  have hCK : 0 < C * K := mul_pos hC hK
  set t : ℝ := min (1 / 2) ((2 * C * K)⁻¹ ^ 2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_sqrt : t ≤ Real.sqrt t :=
    (Real.mul_self_sqrt ht.le).symm.trans_le <| (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_one.mpr ((min_le_left _ _).trans (by norm_num)))
      (Real.sqrt_nonneg _)).trans_eq (one_mul _)
  have hsqrt_le : Real.sqrt t ≤ (2 * C * K)⁻¹ :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hthresh_lt : C * K * max (Real.sqrt (t / ((1 : ℕ) : ℝ))) (t / ((1 : ℕ) : ℝ)) < 1 := by
    rw [Nat.cast_one, div_one, max_eq_left ht_le_sqrt]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hCK.le
    rw [show C * K * (2 * C * K)⁻¹ = 1 / 2 by field_simp [hC.ne', hK.ne']] at hmul; linarith
  refine ⟨t, ht, fun hle ↦ ?_⟩
  have hsub : {x : ℝ | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, Z i x| ≤
      C * K * max (Real.sqrt (t / ((1 : ℕ) : ℝ))) (t / ((1 : ℕ) : ℝ))} ⊆ {x : ℝ | |x| ≠ 1} := by
    intro x hx habs
    have hx' : |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, Z i x| ≤
        C * K * max (Real.sqrt (t / ((1 : ℕ) : ℝ))) (t / ((1 : ℕ) : ℝ)) := hx
    simp only [Z, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at hx'; linarith
  have hnull : μ {x : ℝ | |x| ≠ 1} = 0 := by
    rw [show {x : ℝ | |x| ≠ 1} = {x : ℝ | ¬ |x| = 1} by rfl, ← ae_iff]
    exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := μ) (ε := id) (Measure.map_id)).mono fun x hx ↦ by
      rcases hx with hx | hx <;> simpa [id_eq] using congrArg abs hx
  rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero] at hle
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]

end OrliczBernstein

/-! ### Section 2: Coordinate-restriction matrices `Q_J` (Appendix E.3) -/

section SubmatrixCompression

variable {p : ℕ}

/-- Coordinate-restriction matrix `Q_J : Matrix J (Fin p) ℝ` projecting `ℝ^p` onto the coordinates
indexed by `J : Finset (Fin p)`, with transpose `Q_Jᵀ` acting as its right inverse. -/
def coordRestrict (J : Finset (Fin p)) : Matrix J (Fin p) ℝ :=
  Matrix.of fun (r : J) (k : Fin p) ↦ if (r : Fin p) = k then 1 else 0

lemma coordRestrict_def (J : Finset (Fin p)) :
    coordRestrict J = Matrix.of fun (r : J) (k : Fin p) ↦ if (r : Fin p) = k then 1 else 0 := by rfl

@[simp, grind =]
lemma coordRestrict_apply (J : Finset (Fin p)) (r : J) (k : Fin p) :
    coordRestrict J r k = if (r : Fin p) = k then 1 else 0 := by rfl

/-- `Q_J * Q_Jᵀ = 1` on the kept coordinate subspace `J` (`Q_i Q_i^* = I_{d_i}`). -/
@[simp]
theorem coordRestrict_mul_transpose (J : Finset (Fin p)) :
    coordRestrict J * (coordRestrict J)ᵀ = 1 := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [coordRestrict_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single (r : Fin p)
      (fun k _ hkr ↦ by simp [hkr.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · have hval : (r : Fin p) ≠ (s : Fin p) := fun h ↦ hrs (Subtype.ext h)
    simp only [hrs, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hrk : (r : Fin p) = k
    · subst hrk; simp [hval.symm]
    · simp [hrk]

/-- `Q_Jᵀ * Q_J` equals the diagonal indicator projection onto `J` (`Q_i^* Q_i = I^{(J_i)}_p`). -/
theorem transpose_mul_coordRestrict (J : Finset (Fin p)) :
    (coordRestrict J)ᵀ * coordRestrict J =
      Matrix.diagonal (fun k : Fin p ↦ if k ∈ J then (1 : ℝ) else 0) := by
  classical
  ext j k
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.diagonal_apply_eq]
    by_cases hj : j ∈ J
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩
        (fun r _ hr ↦ by
          have hrj : (r : Fin p) ≠ j := fun h ↦ hr (Subtype.ext h)
          simp [hrj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hrj : (r : Fin p) ≠ j := fun h ↦ hj (h ▸ r.2)
      simp [hrj]
  · rw [Matrix.diagonal_apply_ne _ hjk]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : (r : Fin p) = j
    · subst hrj; simp [hjk]
    · simp [hrj]

/-- Compression identity `(Q_J * A * Q_Jᵀ) r s = A r s` for every `r, s : J`. -/
@[simp]
theorem coordRestrict_conj_apply (J : Finset (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (r s : J) :
    (coordRestrict J * A * (coordRestrict J)ᵀ) r s = A r s := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (s : Fin p)
    (fun k _ hks ↦ by simp [coordRestrict_apply, hks.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Matrix.mul_apply, Finset.sum_eq_single (r : Fin p)
    (fun m _ hmr ↦ by simp [coordRestrict_apply, hmr.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- When `A` is diagonal, `(Q_J A Q_Jᵀ) (Q_J B Q_Jᵀ) = Q_J (A B) Q_Jᵀ` (Appendix E.3). -/
theorem coordRestrict_mul_of_isDiag_left (J : Finset (Fin p))
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsDiag) (B : Matrix (Fin p) (Fin p) ℝ) :
    (coordRestrict J * A * (coordRestrict J)ᵀ) * (coordRestrict J * B * (coordRestrict J)ᵀ) =
      coordRestrict J * (A * B) * (coordRestrict J)ᵀ := by
  ext r s
  rw [Matrix.mul_apply, coordRestrict_conj_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single r
    (fun t _ htr ↦ by
      rw [coordRestrict_conj_apply, hA (fun h ↦ htr (Subtype.ext h.symm)), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [coordRestrict_conj_apply, coordRestrict_conj_apply,
    Finset.sum_eq_single (r : Fin p)
      (fun m _ hmr ↦ by rw [hA hmr.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]

/-- When `B` is diagonal, `(Q_J A Q_Jᵀ) (Q_J B Q_Jᵀ) = Q_J (A B) Q_Jᵀ` (Appendix E.3). -/
theorem coordRestrict_mul_of_isDiag_right (J : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsDiag) :
    (coordRestrict J * A * (coordRestrict J)ᵀ) * (coordRestrict J * B * (coordRestrict J)ᵀ) =
      coordRestrict J * (A * B) * (coordRestrict J)ᵀ := by
  ext r s
  rw [Matrix.mul_apply, coordRestrict_conj_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single s
    (fun t _ hts ↦ by
      rw [coordRestrict_conj_apply, coordRestrict_conj_apply,
        hB (fun h ↦ hts (Subtype.ext h)), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [coordRestrict_conj_apply, coordRestrict_conj_apply,
    Finset.sum_eq_single (s : Fin p)
      (fun m _ hms ↦ by rw [hB hms, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]

end SubmatrixCompression

/-! ### Section 3: Frobenius-norm expectation bounds under missingness (Appendix E.4) -/

section FrobeniusMissingness

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma proj_meas' {p : ℕ} (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

/-- **Exact expected squared Frobenius norm under independent Bernoulli missingness**
(Appendix E.4, with the diagonal entry squared). -/
theorem integral_frobenius_sq_hadamard_bernoulli_eq {p : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Matrix (Fin p) (Fin p) ℝ) {d : Ω → EuclideanSpace ℝ (Fin p)}
    {δ : ℝ} (hd_meas : Measurable d) (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) :
    ∫ ω, ∑ j : Fin p, ∑ k : Fin p, ((outerProd (d ω) (d ω) ⊙ P) j k) ^ 2 ∂μ =
      ∑ j : Fin p, (δ * (P j j) ^ 2 + ∑ k ∈ Finset.univ.erase j, δ ^ 2 * (P j k) ^ 2) := by
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas' r).comp hd_meas
  have hterm_int (j k : Fin p) : Integrable (fun ω ↦ ((outerProd (d ω) (d ω) ⊙ P) j k) ^ 2) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ((outerProd (d ω) (d ω) ⊙ P) j k) ^ 2) μ := by
      simp_rw [Matrix.hadamard_apply, outerProd_apply]
      exact (Measurable.pow_const (Measurable.mul_const ((hd_m j).mul (hd_m k)) (P j k))
        2).aestronglyMeasurable
    refine Integrable.of_bound hmeas ((P j k) ^ 2) ?_
    filter_upwards [hd_bool j, hd_bool k] with ω hj hk
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Matrix.hadamard_apply, outerProd_apply]
    rcases hj with hj | hj <;> rcases hk with hk | hk <;> simp [hj, hk, sq_nonneg]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    hterm_int j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int j k,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · rw [integral_congr_ae (g := fun ω ↦ d ω j * (P j j) ^ 2) ((hd_bool j).mono fun ω hj ↦ by
        simp only [Matrix.hadamard_apply, outerProd_apply]; rcases hj with hj | hj <;> simp [hj]),
      integral_mul_const, hd_mean j]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_congr_ae (g := fun ω ↦ (d ω j * d ω k) * (P j k) ^ 2) (by
          filter_upwards [hd_bool j, hd_bool k] with ω hj hk'
          simp only [Matrix.hadamard_apply, outerProd_apply]
          rcases hj with hj | hj <;> rcases hk' with hk' | hk' <;> simp [hj, hk']),
      integral_mul_const, (hd_iIndep.indepFun
        (Finset.ne_of_mem_erase hk).symm).integral_fun_mul_eq_mul_integral
        (hd_m j).aestronglyMeasurable (hd_m k).aestronglyMeasurable,
      hd_mean j, hd_mean k, ← sq]

/-- **Upper bound on the expected squared Frobenius norm under Bernoulli missingness**
(Appendix E.4): for `δ ∈ [0, 1]`,
`∫ ω, ∑ j, ∑ k, ((outerProd (d ω) (d ω) ⊙ P) j k) ^ 2 ∂μ ≤ δ * ∑ j, ∑ k, (P j k) ^ 2`. -/
theorem integral_frobenius_sq_hadamard_bernoulli_le {p : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Matrix (Fin p) (Fin p) ℝ) {d : Ω → EuclideanSpace ℝ (Fin p)}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hd_meas : Measurable d)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) :
    ∫ ω, ∑ j : Fin p, ∑ k : Fin p, ((outerProd (d ω) (d ω) ⊙ P) j k) ^ 2 ∂μ ≤
      δ * ∑ j : Fin p, ∑ k : Fin p, (P j k) ^ 2 := by
  rw [integral_frobenius_sq_hadamard_bernoulli_eq P hd_meas hd_iIndep hd_bool hd_mean,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (P j k) ^ 2) (Finset.mem_univ j),
    mul_add, Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (by nlinarith : δ ^ 2 ≤ δ) (sq_nonneg _))

end FrobeniusMissingness

end Papers.arxiv_2306_00752

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.EulerIntegrals

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Half-Argument Euler Transformations: Theorem 3 and Corollary 2

Formalizes Theorem 3 (`\label{thm3}`, `main.tex:204-225`) and Corollary 2 (`\label{cor2}`,
`main.tex:226-231`) of Pal and Kumari, *"Euler-type integrals for the generalized hypergeometric
matrix function"* (`arXiv:2302.14322`):

* `integral_beta_one_sub_sq_pow_eq`: Beta integral evaluation of `(1 - u^2)^m` in terms of
  `(R - Q)_m * (R)_m⁻¹ * {}_2F_1(-mI, Q; R + mI; -1)`.
* `thm3_counterexample`, `cor2_counterexample`: `Fin 1` counterexample (`P = !![2]`, `Q = !![1]`,
  `R = !![2]`) refuting the unconditioned `z = 1/2` expansions (both `tsum` and ordered partial
  sums diverge).
* `thm3_repaired_tendsto`, `cor2_repaired_tendsto`: sharp conditionally convergent repairs adding
  `IsPositiveStable (Q - 2 • P + 2 • 1)` via split-interval Beta bounds, summation by parts,
  Abel's limit theorem, and dominated convergence.
* `thm3_repaired_summable`, `thm3_repaired`, `cor2_repaired_summable`, `cor2_repaired`:
  unconditionally convergent `tsum` repairs adding `IsPositiveStable (Q - 2 • P)`.

## Main declarations

* `matrixPow_inv_ofReal`, `integral_beta_one_sub_sq_pow_eq`.
* `thm3_counterexample`, `thm3_repaired_tendsto`, `thm3_repaired_summable`, `thm3_repaired`.
* `cor2_counterexample`, `cor2_repaired_tendsto`, `cor2_repaired_summable`, `cor2_repaired`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 2
(`thm3`, `cor2`, lines 204-231).

## Formalization Notes

In `main.tex:204-231`, Theorem 3 and Corollary 2 omit the convergence condition on `Q - 2P`.
Without it, the right-hand series can diverge (`thm3_counterexample`, `cor2_counterexample`).
Adding `IsPositiveStable (Q - 2 • P + 2 • 1)` yields ordered partial-sum convergence, while
`IsPositiveStable (Q - 2 • P)` yields unconditional summability.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section HalfArgHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Negative-exponent inversion in a positive real base: `(x⁻¹)^P = x^(-P)` for `x > 0`. -/
theorem matrixPow_inv_ofReal {x : ℝ} (hx : 0 < x) (P : Matrix n n ℂ) :
    matrixPow ((x⁻¹ : ℝ) : ℂ) P = matrixPow (x : ℂ) (-P) := by
  rw [matrixPow_def, matrixPow_def, ← Complex.ofReal_log (inv_pos.mpr hx).le,
    ← Complex.ofReal_log hx.le, Real.log_inv, Complex.ofReal_neg, neg_smul, smul_neg]

private lemma norm_matrixPochhammer_le (P : Matrix n n ℂ) (m : ℕ) :
    ‖matrixPochhammer P m‖ ≤ (ascPochhammer ℝ m).eval ‖P‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Subsingleton.elim (matrixPochhammer P m) 0, norm_zero]
    exact Nat.rec (by simp) (fun _ ih ↦ by rw [ascPochhammer_succ_eval]; positivity) m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ascPochhammer_succ_eval]
    refine (norm_mul_le _ _).trans (mul_le_mul ih
      ((norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_natCast, norm_one, mul_one]))
      (norm_nonneg _) (le_trans (norm_nonneg _) ih))

private lemma summable_norm_matrixPochhammer_div_factorial (P : Matrix n n ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m‖ := by
  have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
  refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz'
    (r := ‖P‖)).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖P‖ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le P m)
    (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m)).trans_eq ?_
  rw [← hm]; have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hfac]

private lemma commute_gammaPrefactor_three {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) :
    Commute P (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) :=
  ((matrixGamma_comm hPR (isUnit_add_nat_smul_one_of_isPositiveStable hR)).mul_right
    (inv_matrixGamma_comm hPQ (isUnit_add_nat_smul_one_of_isPositiveStable hQ))).mul_right
    (inv_matrixGamma_comm (hPR.sub_right hPQ) (isUnit_add_nat_smul_one_of_isPositiveStable hRQ))

private lemma continuousOn_matrixPow_Ioo_beta (A B : Matrix n n ℂ) :
    ContinuousOn
      (fun u : ℝ ↦ matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (B - 1))
      (Set.Ioo (0 : ℝ) 1) :=
  ((continuousOn_matrixPow_Ioi (A - 1)).mono Set.Ioo_subset_Ioi_self).mul
    ((continuousOn_matrixPow_Ioi (B - 1)).comp
      (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ sub_pos.mpr hu.2)

private lemma genHypergeomMatrix_neg_nat_eq_sum (k : ℕ) (ps qs : List (Matrix n n ℂ)) (z : ℂ) :
    genHypergeomMatrix (-(k : ℂ) • (1 : Matrix n n ℂ) :: ps) qs z =
      ∑ m ∈ Finset.range (k + 1),
        genHypergeomTerm (-(k : ℂ) • (1 : Matrix n n ℂ) :: ps) qs z m := by
  rw [genHypergeomMatrix_def]
  exact tsum_eq_sum fun m hm ↦ by
    rw [genHypergeomTerm_def, List.map_cons, List.prod_cons,
      matrixPochhammer_neg_nat_eq_zero (by have := Finset.mem_range.not.mp hm; omega),
      Matrix.zero_mul, Matrix.zero_mul, smul_zero]

private lemma genHypergeomTerm_smul_pow (ps qs : List (Matrix n n ℂ)) (z : ℂ) (m : ℕ) :
    genHypergeomTerm ps qs z m = z ^ m • genHypergeomTerm ps qs 1 m := by
  simp only [genHypergeomTerm_def, one_pow, mul_one, smul_smul, mul_comm]

omit [DecidableEq n] in
private lemma mul_idem_split {A B E : Matrix n n ℂ} (hE : E * E = E) (hBE : Commute B E) :
    (A * B) * E = (A * E) * (B * E) := by
  rw [Matrix.mul_assoc A E (B * E), ← Matrix.mul_assoc E B E, hBE.symm.eq,
    Matrix.mul_assoc B E E, hE, ← Matrix.mul_assoc A B E]

omit [Fintype n] [DecidableEq n] in
private lemma min3_div8_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε < b ∧ 4 * ε < c :=
  ⟨min (min a b) c / 8, div_pos (lt_min (lt_min ha hb) hc) (by norm_num),
    by linarith [min_le_left (min a b) c, min_le_left a b],
    by linarith [min_le_left (min a b) c, min_le_right a b],
    by linarith [min_le_right (min a b) c]⟩

omit [Fintype n] [DecidableEq n] in
private lemma summable_nat_add_one_rpow {p : ℝ} (hp : p < -1) :
    Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ p := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

private lemma spec_re_pos {P Q R L : Matrix n n ℂ} {t : ℂ × ℂ × ℂ}
    (h : ∀ a b c k : ℂ, a * t.1 + b * t.2.1 + c * t.2.2 + k ∈
      spectrum ℂ (a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)))
    (hL_pos : IsPositiveStable L) (w a b c k : ℂ)
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) : 0 < w.re :=
  (isPositiveStable_def L).mp hL_pos w (by rw [hL, hw]; exact h a b c k)

private lemma nil_lin {P Q R E : Matrix n n ℂ} {t : ℂ × ℂ × ℂ} {D : ℕ}
    (h : ∀ a b c k : ℂ, ((a • P + b • Q + c • R + k • (1 : Matrix n n ℂ)) -
      (a * t.1 + b * t.2.1 + c * t.2.2 + k) • (1 : Matrix n n ℂ)) ^ D * E = 0)
    (w a b c k : ℂ) {L : Matrix n n ℂ}
    (hL : L = a • P + b • Q + c • R + k • (1 : Matrix n n ℂ))
    (hw : w = a * t.1 + b * t.2.1 + c * t.2.2 + k) :
    (L - w • (1 : Matrix n n ℂ)) ^ D * E = 0 := by
  rw [hL, hw]; exact h a b c k

private lemma continuous_sum_range {α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (N : ℕ) (f : ℕ → α → E) (hf : ∀ k, Continuous (f k)) :
    Continuous fun x ↦ ∑ k ∈ Finset.range N, f k x := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
    have hadd : Continuous fun x ↦ (∑ k ∈ Finset.range N, f k x) + f N x := ih.add (hf N)
    simpa only [Finset.sum_range_succ] using hadd

private lemma ascPochhammer_eval_nat (k m : ℕ) :
    (ascPochhammer ℂ m).eval ((k + 1 : ℕ) : ℂ) = ((m + k).factorial : ℂ) / (k.factorial : ℂ) := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  induction m with
  | zero => simp [hk]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, show m + 1 + k = (m + k) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast; field_simp [hk]; ring

private lemma smul_one_inv {a : ℂ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = a⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.one_mul])

private lemma fin_one_eq_smul_one (c : ℂ) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp

private def finOneReCLM : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ where
  toFun A := (A 0 0).re
  map_add' A B := Complex.add_re (A 0 0) (B 0 0)
  map_smul' r A := by simp
  cont := Complex.continuous_re.comp (Continuous.matrix_elem continuous_id 0 0)

/-- Beta-moment identity for `(1 - u^2)^m`:
`(Γ(R) Γ(Q)⁻¹ Γ(R - Q)⁻¹) * ∫_{0}^{1} u^{Q-1} (1-u)^{R-Q-1} (1 - u^2)^m du` equals
`(R - Q)_m (R)_m⁻¹ {}_2F_1(-mI, Q; R + mI; -1)`. -/
theorem integral_beta_one_sub_sq_pow_eq {Q R : Matrix n n ℂ}
    (hQR : Commute Q R) (hQ : IsPositiveStable Q)
    (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q)) (m : ℕ) :
    (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
      ∫ u in Set.Ioo (0 : ℝ) 1,
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ)) =
      (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹) *
        hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q
          (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let ps := [-(m : ℂ) • (1 : Matrix n n ℂ), (2⁻¹ : ℂ) • Q, (2⁻¹ : ℂ) • (Q + 1)]
  let qs := [(2⁻¹ : ℂ) • R, (2⁻¹ : ℂ) • (R + 1)]
  have hLHS_cont : Continuous fun r : ℝ ↦
      hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (r : ℂ) := by
    have hfun : (fun r : ℝ ↦ hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
        ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (r : ℂ)) =
        fun r : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (r : ℂ) ^ k • genHypergeomTerm ps qs 1 k := by
      funext r
      rw [hypergeomMatrix3F2_def, genHypergeomMatrix_neg_nat_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ genHypergeomTerm_smul_pow ps qs (r : ℂ) k
    rw [hfun]
    exact continuous_sum_range (m + 1) _ fun k ↦
      (Complex.continuous_ofReal.pow k).smul continuous_const
  have hLHS_tend : Filter.Tendsto (fun r : ℝ ↦
      hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (r : ℂ))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹) *
        hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q
          (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1))) := by
    rw [← cor1 hQR hR hRQ m]
    have ht1 := (hLHS_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rwa [Complex.ofReal_one] at ht1
  let ker : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hker_int : IntegrableOn ker (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hRHS_tend : Filter.Tendsto (fun r : ℝ ↦
      ∫ u in Set.Ioo (0 : ℝ) 1, ker u * ((1 - (r : ℂ) * (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, ker u * ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖ker u‖)
      ?_ ?_ hker_int.norm ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r _
      exact ContinuousOn.aestronglyMeasurable
        ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
          ((((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.pow 2))).pow
            m).smul continuous_const).continuousOn)) measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)
      have hru_norm : ‖(1 - (r : ℂ) * (u : ℂ) ^ 2) ^ m‖ ≤ 1 := by
        have hcast : 1 - (r : ℂ) * (u : ℂ) ^ 2 = ((1 - r * u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_pow, hcast, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith [hr.1, hr.2, hu.1, hu.2])]
        exact pow_le_one₀ (by nlinarith [hr.1, hr.2, hu.1, hu.2])
          (by nlinarith [hr.1, hu.1.le])
      rw [mul_smul_comm, Matrix.mul_one, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hru_norm
    · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u _
      have hcont_at : ContinuousAt
          (fun r : ℝ ↦ ker u * ((1 - (r : ℂ) * (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) 1 :=
        continuousAt_const.mul (((continuousAt_const.sub
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow m).smul
          continuousAt_const)
      simpa only [Complex.ofReal_one, one_mul] using
        hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have hev : (fun r : ℝ ↦
      hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (r : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦
        (matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹) *
          ∫ u in Set.Ioo (0 : ℝ) 1,
            ker u * ((1 - (r : ℂ) * (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [corAfterThm1 hQR hQ hR hRQ hr_norm m]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hne : 1 - (r : ℂ) * (u : ℂ) ^ 2 ≠ 0 := by
      have hcast : 1 - (r : ℂ) * (u : ℂ) ^ 2 = ((1 - r * u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2, hu.1, hu.2])
    rw [matrixPow_nat_smul_one hne m]
  exact (tendsto_nhds_unique (hLHS_tend.congr' hev) (hRHS_tend.const_mul _)).symm

end HalfArgHelpers

section ScalarSplitBounds

private lemma integrableOn_rpow_mul_one_sub_rpow_pow_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1) * u ^ k * (1 - u ^ 2) ^ m)
      (Set.Ioo (0 : ℝ) 1) := by
  refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).mono' ?_ ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (a - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hu ↦ Or.inl hu.1.ne'
    have h2 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (b - 1)) (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.rpow (continuous_const.sub continuous_id).continuousOn continuousOn_const
        fun _ hu ↦ Or.inl (sub_pos.mpr hu.2).ne'
    exact ((h1.mul h2).mul (continuous_pow k).continuousOn).mul
      ((continuous_const.sub (continuous_pow 2)).pow m).continuousOn
  · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
    have hnn1 : 0 ≤ u ^ (a - 1) * (1 - u) ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    have hnn2 : 0 ≤ u ^ k * (1 - u ^ 2) ^ m :=
      mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (by nlinarith [hu.1, hu.2]) _)
    have hpow_u : u ^ k ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
    have hpow_1u : (1 - u ^ 2) ^ m ≤ 1 :=
      pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
    have hle2 : u ^ k * (1 - u ^ 2) ^ m ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg (by nlinarith [hu.1, hu.2]) _) hpow_u).trans hpow_1u
    calc ‖u ^ (a - 1) * (1 - u) ^ (b - 1) * u ^ k * (1 - u ^ 2) ^ m‖
        = (u ^ (a - 1) * (1 - u) ^ (b - 1)) * (u ^ k * (1 - u ^ 2) ^ m) := by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hnn1 (pow_nonneg hu.1.le _))
            (pow_nonneg (by nlinarith [hu.1, hu.2]) _))]; ring
      _ ≤ u ^ (a - 1) * (1 - u) ^ (b - 1) := mul_le_of_le_one_right hnn1 hle2

private lemma integral_Ioo_rpow_one_sub_pow_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (c - 1) * (1 - u) ^ m) ≤ C * (m + 1 : ℝ) ^ (-c) := by
  obtain ⟨C, hC_pos, hC⟩ := beta_shift_le (a := (1 : ℝ)) (b := c) zero_lt_one hc (by omega : 1 ≤ 1)
  refine ⟨C, hC_pos, fun m ↦ ?_⟩
  have hcomp := (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ ↦ u ^ (c - 1) * (1 - u) ^ m) 1).symm
  simp only [sub_zero, sub_self] at hcomp
  have hswap : (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (c - 1) * (1 - u) ^ m) =
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (1 + ((1 * m : ℕ) : ℝ) - 1) * (1 - u) ^ (c - 1) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hcomp,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [sub_sub_cancel, one_mul, show (1 : ℝ) + (m : ℝ) - 1 = (m : ℝ) by ring,
      Real.rpow_natCast, mul_comm]
  exact hswap.symm ▸ hC m

private lemma integral_Ioo_half_rpow_one_sub_sq_pow_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) (1 / 2), u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m) ≤
        C * (m + 1 : ℝ) ^ (-(a + k) / 2) := by
  let c : ℝ := (a + k) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := integral_Ioo_rpow_one_sub_pow_le hc
  refine ⟨C₀ / 2, by positivity, fun m ↦ ?_⟩
  have himg_set : (fun u : ℝ ↦ u ^ 2) '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (0 : ℝ) (1 / 4) := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩
    · intro hy; refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy.1, ?_⟩, Real.sq_sqrt hy.1.le⟩
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hy.1.le hy.2
  have hinj : Set.InjOn (fun u : ℝ ↦ u ^ 2) (Set.Ioo (0 : ℝ) (1 / 2)) :=
    fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Set.Ioo (0 : ℝ) (1 / 2)) u :=
    fun u _ ↦ ((hasDerivAt_pow 2 u).hasDerivWithinAt).congr_deriv (by simp)
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun y : ℝ ↦ y ^ (c - 1) * (1 - y) ^ m)
  rw [himg_set] at hsub
  have heq_Ioo : (∫ u in Set.Ioo (0 : ℝ) (1 / 2),
        |(2 : ℝ) * u| • ((u ^ 2) ^ (c - 1) * (1 - u ^ 2) ^ m)) =
      (2 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) (1 / 2), u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by linarith [hu.1]),
      show (u ^ 2) ^ (c - 1) = (u ^ (2 : ℝ)) ^ (c - 1) by norm_cast,
      ← Real.rpow_mul hu.1.le, show (2 : ℝ) * (c - 1) = a + (k : ℝ) - 2 by dsimp [c]; ring,
      show 2 * u * (u ^ (a + (k : ℝ) - 2) * (1 - u ^ 2) ^ m) =
        2 * ((u ^ (1 : ℝ) * u ^ (a + (k : ℝ) - 2)) * (1 - u ^ 2) ^ m) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hu.1, show (1 : ℝ) + (a + (k : ℝ) - 2) = a + (k : ℝ) - 1 by ring]
  have hdom1 : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1) * (1 - y) ^ m) (Set.Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨hc, (by positivity : (0 : ℝ) < m + 1)⟩).congr_fun
      (fun y _ ↦ by
        dsimp only
        rw [show ((m : ℝ) + 1) - 1 = (m : ℝ) by ring]
        congr 1
        exact Real.rpow_natCast _ m) measurableSet_Ioo
  have hmono : (∫ y in Set.Ioo (0 : ℝ) (1 / 4), y ^ (c - 1) * (1 - y) ^ m) ≤
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (c - 1) * (1 - y) ^ m :=
    MeasureTheory.setIntegral_mono_set hdom1
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy ↦
        mul_nonneg (Real.rpow_nonneg hy.1.le _) (pow_nonneg (sub_pos.mpr hy.2).le _)))
      (ae_of_all volume fun _ hy ↦ Set.Ioo_subset_Ioo_right (by norm_num) hy)
  have hhalf_le : 2 * ∫ u in Set.Ioo (0 : ℝ) (1 / 2), u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m ≤
      C₀ * (m + 1 : ℝ) ^ (-(a + k) / 2) := by
    rw [← heq_Ioo, ← hsub]
    exact hmono.trans ((hC₀ m).trans_eq (by dsimp [c]; rw [neg_div]))
  linarith

private lemma geom_three_fourths_mul_rpow_le (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (3 / 4 : ℝ) ^ m ≤ C * (m + 1 : ℝ) ^ (-s) := by
  let N : ℕ := Nat.ceil (max s 0)
  let t : ℝ := -Real.log (3 / 4)
  have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have htend : Filter.Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m)
      Filter.atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (Filter.Tendsto.const_mul_atTop ht_pos
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
    have heq : (fun m : ℕ ↦ (m + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m) =
        fun m : ℕ ↦ ((4 / 3 : ℝ) * t⁻¹ ^ N) *
          ((t * ((m + 1 : ℕ) : ℝ)) ^ N * Real.exp (-(t * ((m + 1 : ℕ) : ℝ)))) := by
      funext m
      have hexp : Real.exp (-(t * ((m + 1 : ℕ) : ℝ))) = (3 / 4 : ℝ) ^ (m + 1) := by
        rw [show -(t * ((m + 1 : ℕ) : ℝ)) = Real.log (3 / 4) * ((m + 1 : ℕ) : ℝ) by
            dsimp [t]; ring,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_natCast]
      rw [hexp, pow_succ]
      have h1 : t ^ N * t⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht_pos.ne', one_pow]
      push_cast
      calc ((m : ℝ) + 1) ^ N * (3 / 4 : ℝ) ^ m
          = (t ^ N * t⁻¹ ^ N) * (((m : ℝ) + 1) ^ N * (3 / 4 : ℝ) ^ m) := by rw [h1, one_mul]
        _ = (4 / 3 : ℝ) * t⁻¹ ^ N *
              ((t ^ N * ((m : ℝ) + 1) ^ N) * ((3 / 4 : ℝ) ^ m * (3 / 4 : ℝ))) := by ring
        _ = (4 / 3 : ℝ) * t⁻¹ ^ N *
              ((t * ((m : ℝ) + 1)) ^ N * ((3 / 4 : ℝ) ^ m * (3 / 4 : ℝ))) := by rw [← mul_pow]
    rw [heq]; simpa using h0.const_mul ((4 / 3 : ℝ) * t⁻¹ ^ N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hfin : ∀ K : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m < K, (m + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m ≤ C₀ :=
    fun K ↦ by
      induction K with
      | zero => exact ⟨1, zero_lt_one, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
      | succ k ih =>
        obtain ⟨C₀, hC₀, hk⟩ := ih
        refine ⟨max C₀ ((k + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ k), lt_max_of_lt_left hC₀, fun m hm ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl
        · exact (hk m h).trans (le_max_left _ _)
        · exact le_max_right _ _
  obtain ⟨C₀, hC₀, hfin_le⟩ := hfin M
  refine ⟨max C₀ 1, by positivity, fun m ↦ ?_⟩
  have hpowN : (m + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m ≤ max C₀ 1 := by
    by_cases hm : m < M
    · exact (hfin_le m hm).trans (le_max_left _ _)
    · have h1 := hM m (le_of_not_gt hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_right _ _)
  have hs_le : s ≤ (N : ℝ) := (le_max_left s 0).trans (Nat.le_ceil _)
  have hrpow_le : (m + 1 : ℝ) ^ s ≤ (m + 1 : ℝ) ^ N := by
    rw [← Real.rpow_natCast (m + 1 : ℝ) N]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs_le
  have hrpos : 0 < (m + 1 : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  calc (3 / 4 : ℝ) ^ m
      = ((m + 1 : ℝ) ^ s * (3 / 4 : ℝ) ^ m) * (m + 1 : ℝ) ^ (-s) := by
        rw [Real.rpow_neg (by positivity), mul_comm ((m + 1 : ℝ) ^ s), mul_assoc,
          mul_inv_cancel₀ hrpos.ne', mul_one]
    _ ≤ ((m + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m) * (m + 1 : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
          (Real.rpow_nonneg (by positivity) _)
    _ ≤ max C₀ 1 * (m + 1 : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right hpowN (Real.rpow_nonneg (by positivity) _)

private lemma integral_Ioo_rpow_one_sub_sq_pow_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) * u ^ k * (1 - u ^ 2) ^ m) ≤
        C * (m + 1 : ℝ) ^ (-(a + k) / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_Ioo_half_rpow_one_sub_sq_pow_le ha k
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := geom_three_fourths_mul_rpow_le ((a + k) / 2)
  let K_b : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  let I_ab : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1)
  have hI_nn : 0 ≤ I_ab := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  refine ⟨K_b * C₁ + I_ab * C₂ + 1, by positivity, fun m ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ u ^ (a - 1) * (1 - u) ^ (b - 1) * u ^ k * (1 - u ^ 2) ^ m
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_rpow_mul_one_sub_rpow_pow_Ioo ha hb k m
  have hsplit : (∫ u in Set.Ioo (0 : ℝ) 1, g u) =
      (∫ u in Set.Ioo (0 : ℝ) (1 / 2), g u) + ∫ u in Set.Ico (1 / 2 : ℝ) 1, g u := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ico
        (hg_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
        (hg_int.mono_set (Set.Ico_subset_Ioo_left (by norm_num))),
      Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)]
  have hlo : (∫ u in Set.Ioo (0 : ℝ) (1 / 2), g u) ≤ K_b * (C₁ * (m + 1 : ℝ) ^ (-(a + k) / 2)) := by
    have hdom_base : IntegrableOn (fun u : ℝ ↦ u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m)
        (Set.Ioo (0 : ℝ) (1 / 2)) :=
      ((integrableOn_rpow_mul_one_sub_rpow_pow_Ioo
          (by positivity : 0 < a + k) zero_lt_one 0 m).mono_set
        (Set.Ioo_subset_Ioo_right (by norm_num))).congr_fun
        (fun u _ ↦ by simp only [sub_self, Real.rpow_zero, mul_one, pow_zero]) measurableSet_Ioo
    have hdom_int : IntegrableOn (fun u : ℝ ↦ K_b * (u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m))
        (Set.Ioo (0 : ℝ) (1 / 2)) := hdom_base.const_mul K_b
    have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))),
        g u ≤ K_b * (u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m) := by
      rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
      have hb_le : (1 - u) ^ (b - 1) ≤ K_b := by
        rcases le_or_gt 0 (b - 1) with hb1 | hb1
        · exact (Real.rpow_le_one (sub_pos.mpr (by linarith [hu.2])).le
            (by linarith [hu.1]) hb1).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2])
            hb1.le).trans (le_max_right _ _)
      have hpow_u : u ^ (a - 1) * u ^ k = u ^ (a + (k : ℝ) - 1) := by
        rw [← Real.rpow_natCast u k, ← Real.rpow_add hu.1]; congr 1; ring
      dsimp only [g]
      calc u ^ (a - 1) * (1 - u) ^ (b - 1) * u ^ k * (1 - u ^ 2) ^ m
          = (1 - u) ^ (b - 1) * ((u ^ (a - 1) * u ^ k) * (1 - u ^ 2) ^ m) := by ring
        _ ≤ K_b * (u ^ (a + (k : ℝ) - 1) * (1 - u ^ 2) ^ m) := by
            rw [hpow_u]
            exact mul_le_mul_of_nonneg_right hb_le
              (mul_nonneg (Real.rpow_nonneg hu.1.le _) (pow_nonneg (by nlinarith [hu.1, hu.2]) _))
    refine (MeasureTheory.integral_mono_ae
      (hg_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num))) hdom_int hpt).trans ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC₁ m) (by positivity)
  have hhi : (∫ u in Set.Ico (1 / 2 : ℝ) 1, g u) ≤ I_ab * (C₂ * (m + 1 : ℝ) ^ (-(a + k) / 2)) := by
    have hdom_ab := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
    have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ico (1 / 2 : ℝ) 1)),
        g u ≤ (3 / 4 : ℝ) ^ m * (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
      rw [ae_restrict_iff' measurableSet_Ico]; filter_upwards with u hu
      have hpow_u : u ^ k ≤ 1 := pow_le_one₀ (by linarith [hu.1]) hu.2.le
      have hpow_1u : (1 - u ^ 2) ^ m ≤ (3 / 4 : ℝ) ^ m :=
        pow_le_pow_left₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2]) m
      have hpow_le : u ^ k * (1 - u ^ 2) ^ m ≤ (3 / 4 : ℝ) ^ m :=
        (mul_le_of_le_one_left (pow_nonneg (by nlinarith [hu.1, hu.2]) _) hpow_u).trans hpow_1u
      dsimp only [g]
      rw [mul_assoc, mul_comm ((3 / 4 : ℝ) ^ m)]
      exact mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)
          (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))
    have hmono1 := MeasureTheory.integral_mono_ae
      (hg_int.mono_set (Set.Ico_subset_Ioo_left (by norm_num)))
      ((hdom_ab.mono_set (Set.Ico_subset_Ioo_left (by norm_num))).const_mul ((3 / 4 : ℝ) ^ m)) hpt
    rw [MeasureTheory.integral_const_mul] at hmono1
    have hmono2 : (∫ u in Set.Ico (1 / 2 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1)) ≤ I_ab :=
      MeasureTheory.setIntegral_mono_set hdom_ab
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
          mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)))
        (ae_of_all volume fun _ hu ↦ Set.Ico_subset_Ioo_left (by norm_num) hu)
    calc (∫ u in Set.Ico (1 / 2 : ℝ) 1, g u)
        ≤ (3 / 4 : ℝ) ^ m * I_ab := hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
      _ = I_ab * (3 / 4 : ℝ) ^ m := mul_comm _ _
      _ ≤ I_ab * (C₂ * (m + 1 : ℝ) ^ (-((a + k) / 2))) :=
          mul_le_mul_of_nonneg_left (hC₂ m) hI_nn
      _ = I_ab * (C₂ * (m + 1 : ℝ) ^ (-(a + k) / 2)) := by rw [neg_div]
  rw [hsplit]
  refine (add_le_add hlo hhi).trans ?_
  rw [show K_b * (C₁ * (m + 1 : ℝ) ^ (-(a + k) / 2)) +
        I_ab * (C₂ * (m + 1 : ℝ) ^ (-(a + k) / 2)) =
      (K_b * C₁ + I_ab * C₂) * (m + 1 : ℝ) ^ (-(a + k) / 2) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)

end ScalarSplitBounds

section TheoremThree

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma thm3_block_decay {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    {c : ℝ} (hcond : IsPositiveStable (Q - (2 : ℂ) • P + (c : ℂ) • (1 : Matrix n n ℂ))) :
    ∃ (T : Finset (ℂ × ℂ × ℂ)) (E : ℂ × ℂ × ℂ → Matrix n n ℂ),
      (∑ t ∈ T, E t = 1) ∧ ∀ t ∈ T, ∃ C > 0, ∃ C' > 0, ∃ δ > 0, ∀ m : ℕ,
        let a := fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • matrixPochhammer P k) *
          (matrixPochhammer (R - Q) k * (matrixPochhammer R k)⁻¹ *
            hypergeomMatrix2F1 (-(k : ℂ) • (1 : Matrix n n ℂ)) Q
              (R + (k : ℂ) • (1 : Matrix n n ℂ)) (-1))
        ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (c / 2 - 1 - δ) ∧
        ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (c / 2 - 2 - δ) := by
  obtain ⟨T, E, D, hD, _, hE_sum, hE_idem, _, hE_comm, hE_nil, hE_spec⟩ :=
    exists_joint_spectral_idempotents hPQ hPR hQR
  refine ⟨T, E, hE_sum, fun t ht ↦ ?_⟩
  by_cases hEt : E t = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ ↦ ?_⟩
    simp only [hEt, Matrix.mul_zero, norm_zero, one_mul]
    exact ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_nonneg (by positivity) _⟩
  obtain ⟨ε, hε_pos, hεμ, hεβ, h4εγ⟩ := min3_div8_bounds
    (spec_re_pos (hE_spec t ht hEt) hQ t.2.1 0 1 0 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hRQ (t.2.2 - t.2.1) 0 (-1) 1 0 (by module) (by ring))
    (spec_re_pos (hE_spec t ht hEt) hcond (t.2.1 - 2 * t.1 + (c : ℂ))
      (-2) 1 0 (c : ℂ) (by module) (by ring))
  let δ : ℝ := (t.2.1 - 2 * t.1 + (c : ℂ)).re / 2 - (3 / 2) * ε
  have hδ_pos : 0 < δ := by
    dsimp [δ]; simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re] at h4εγ ⊢; linarith
  have hQ1E : Commute (Q - 1) (E t) := (hE_comm t ht).2.1.sub_left (Commute.one_left _)
  have hRQ1E : Commute (R - Q - 1) (E t) :=
    ((hE_comm t ht).2.2.sub_left (hE_comm t ht).2.1).sub_left (Commute.one_left _)
  obtain ⟨C₁₀, hC₁₀, hB₁⟩ := norm_matrixPochhammer_div_factorial_le_of_spectrum_singleton
    (spectrum_spectralBlockShift_subset (hE_idem t ht) (hE_comm t ht).1 hD
      (nil_lin (hE_nil t ht) t.1 1 0 0 0 (by module) (by ring))) hε_pos
  obtain ⟨C₂, _, hB₂⟩ := norm_matrixPow_Ioo_le
    (spectrum_spectralBlockShift_subset (hE_idem t ht) hQ1E hD
      (nil_lin (hE_nil t ht) (t.2.1 - 1) 0 1 0 (-1) (by module) (by ring))) hε_pos
  obtain ⟨C₃, _, hB₃⟩ := norm_matrixPow_Ioo_le
    (spectrum_spectralBlockShift_subset (hE_idem t ht) hRQ1E hD
      (nil_lin (hE_nil t ht) (t.2.2 - t.2.1 - 1) 0 (-1) 1 (-1) (by module) (by ring))) hε_pos
  let a₀ : ℝ := t.2.1.re - ε
  let b₀ : ℝ := (t.2.2 - t.2.1).re - ε
  have ha₀ : 0 < a₀ := sub_pos.mpr hεμ
  have hb₀ : 0 < b₀ := sub_pos.mpr hεβ
  obtain ⟨K₀, _, hK₀⟩ := integral_Ioo_rpow_one_sub_sq_pow_le ha₀ hb₀ 0
  obtain ⟨K₂, _, hK₂⟩ := integral_Ioo_rpow_one_sub_sq_pow_le ha₀ hb₀ 2
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  have hcomm_Cg : Commute P C_g := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  have hcomm_CgE : Commute C_g (E t) :=
    (((matrixGamma_comm (hE_comm t ht).2.2.symm
      (isUnit_add_nat_smul_one_of_isPositiveStable hR)).mul_right
      (inv_matrixGamma_comm (hE_comm t ht).2.1.symm
        (isUnit_add_nat_smul_one_of_isPositiveStable hQ))).mul_right
      (inv_matrixGamma_comm ((hE_comm t ht).2.2.symm.sub_right (hE_comm t ht).2.1.symm)
        (isUnit_add_nat_smul_one_of_isPositiveStable hRQ))).symm
  let LE : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (E t)
  have hint_ker : ∀ (g : ℝ → ℂ), ContinuousOn g (Set.Ioo (0 : ℝ) 1) →
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖g u‖ ≤ 1) →
      IntegrableOn (fun u : ℝ ↦
        matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          (g u • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) := fun g hg hgb ↦ by
    refine (integrableOn_matrixBeta hQ hRQ).norm.mono'
      (ContinuousOn.aestronglyMeasurable
        ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (hg.smul continuousOn_const))
        measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
        rw [mul_smul_comm, Matrix.mul_one, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hgb u hu)))
  have hint_norm_bound : ∀ (k m : ℕ) (K : ℝ),
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a₀ - 1) * (1 - u) ^ (b₀ - 1) * u ^ k * (1 - u ^ 2) ^ m) ≤
        K * (m + 1 : ℝ) ^ (-(a₀ + k) / 2) →
      ‖(∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            (((u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m) • (1 : Matrix n n ℂ))) * E t‖ ≤
        (C₂ * C₃ * ‖E t‖ ^ 2 * K) * (m + 1 : ℝ) ^ (-(a₀ + k) / 2) := by
    intro k m K hK
    have hg : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m)
        (Set.Ioo (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.pow k).mul
        ((continuous_const.sub (Complex.continuous_ofReal.pow 2)).pow m)).continuousOn
    have hgb : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m‖ ≤ 1 := fun u hu ↦ by
      have hcast : (u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m =
          ((u ^ k * (1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _)
        (pow_nonneg (by nlinarith [hu.1, hu.2]) _))]
      exact (mul_le_of_le_one_left (pow_nonneg (by nlinarith [hu.1, hu.2]) _)
        (pow_le_one₀ hu.1.le hu.2.le)).trans
        (pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1]))
    have hint := hint_ker _ hg hgb
    have hmul_int := (LE.integral_comp_comm hint).symm
    dsimp only [LE, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hmul_int
    rw [hmul_int]
    have hdom_int := (integrableOn_rpow_mul_one_sub_rpow_pow_Ioo ha₀ hb₀ k m).const_mul
      (C₂ * C₃ * ‖E t‖ ^ 2)
    have hnorm_le : ‖∫ u in Set.Ioo (0 : ℝ) 1,
          (matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            (((u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m) • (1 : Matrix n n ℂ))) * E t‖ ≤
        (C₂ * C₃ * ‖E t‖ ^ 2) * ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (a₀ - 1) * (1 - u) ^ (b₀ - 1) * u ^ k * (1 - u ^ 2) ^ m := by
      rw [← MeasureTheory.integral_const_mul]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans (MeasureTheory.integral_mono_ae
        (LE.integrable_comp hint).norm hdom_int ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hcast : (u : ℂ) ^ k * (1 - (u : ℂ) ^ 2) ^ m =
          ((u ^ k * (1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
        mul_idem_split (hE_idem t ht) (matrixPow_comm hRQ1E.symm).symm,
        ← matrixPow_spectralBlockShift_mul (w := t.2.1 - 1) _ (hE_idem t ht) hQ1E,
        ← matrixPow_spectralBlockShift_mul (w := t.2.2 - t.2.1 - 1) _ (hE_idem t ht) hRQ1E,
        norm_smul, hcast, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.1.le _)
          (pow_nonneg (by nlinarith [hu.1, hu.2]) _))]
      have hm1 := (norm_mul_le _ (E t)).trans
        (mul_le_mul_of_nonneg_right (hB₂ u hu) (norm_nonneg _))
      have hm2 := (norm_mul_le _ (E t)).trans (mul_le_mul_of_nonneg_right
        (hB₃ (1 - u) ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩) (norm_nonneg _))
      have hm12 := (norm_mul_le _ _).trans (mul_le_mul hm1 hm2 (norm_nonneg _)
        ((norm_nonneg _).trans hm1))
      refine (mul_le_mul_of_nonneg_left hm12 (mul_nonneg (pow_nonneg hu.1.le _)
        (pow_nonneg (by nlinarith [hu.1, hu.2]) _))).trans_eq ?_
      have he1 : (t.2.1 - 1).re - ε = a₀ - 1 := by dsimp [a₀]; ring
      have he2 : (t.2.2 - t.2.1 - 1).re - ε = b₀ - 1 := by dsimp [b₀]; ring
      rw [he1, he2]; ring
    exact (hnorm_le.trans (mul_le_mul_of_nonneg_left hK (by positivity))).trans_eq (by ring)
  let I_mat : ℕ → Matrix n n ℂ := fun m ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
      ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))
  let J_mat : ℕ → Matrix n n ℂ := fun m ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
      (((u : ℂ) ^ 2 * (1 - (u : ℂ) ^ 2) ^ m) • (1 : Matrix n n ℂ))
  have hI_le : ∀ m : ℕ, ‖I_mat m * E t‖ ≤ (C₂ * C₃ * ‖E t‖ ^ 2 * K₀) *
      (m + 1 : ℝ) ^ (-a₀ / 2) := fun m ↦ by
    simpa [I_mat] using hint_norm_bound 0 m K₀ (by simpa using hK₀ m)
  have hJ_le : ∀ m : ℕ, ‖J_mat m * E t‖ ≤ (C₂ * C₃ * ‖E t‖ ^ 2 * K₂) *
      (m + 1 : ℝ) ^ (-a₀ / 2 - 1) := fun m ↦ by
    have hb := hint_norm_bound 2 m K₂ (by simpa only [Nat.cast_ofNat] using hK₂ m)
    rwa [show -(a₀ + (2 : ℕ)) / 2 = -a₀ / 2 - 1 by push_cast; ring] at hb
  have hI_int : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦
      matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
        ((1 - (u : ℂ) ^ 2) ^ k • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) := fun k ↦
    hint_ker (fun u : ℝ ↦ (1 - (u : ℂ) ^ 2) ^ k)
      ((continuous_const.sub (Complex.continuous_ofReal.pow 2)).pow k).continuousOn fun u hu ↦ by
        have hc : (1 - (u : ℂ) ^ 2) ^ k = (((1 - u ^ 2) ^ k : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
        exact pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
  have hIJ_sub : ∀ m : ℕ, I_mat (m + 1) - I_mat m = -J_mat m := fun m ↦ by
    dsimp only [I_mat, J_mat]
    rw [← MeasureTheory.integral_sub (hI_int (m + 1)) (hI_int m), ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [← Matrix.mul_sub, ← sub_smul, pow_succ', show (1 - (u : ℂ) ^ 2) * (1 - (u : ℂ) ^ 2) ^ m -
      (1 - (u : ℂ) ^ 2) ^ m = -((u : ℂ) ^ 2 * (1 - (u : ℂ) ^ 2) ^ m) by ring,
      neg_smul, Matrix.mul_neg]
  let p_m : ℕ → Matrix n n ℂ := fun k ↦ ((k.factorial : ℂ)⁻¹) • matrixPochhammer P k
  have hcomm_IE : ∀ m : ℕ, Commute (I_mat m) (E t) := fun m ↦ by
    let L1 := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (E t)
    let L2 := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (E t)
    have h1 := (L1.integral_comp_comm (hI_int m)).symm
    have h2 := (L2.integral_comp_comm (hI_int m)).symm
    dsimp only [L1, L2, ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at h1 h2
    rw [commute_iff_eq]; dsimp only [I_mat]; rw [h1, h2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
      ← Matrix.mul_assoc (E t), (matrixPow_comm hQ1E.symm).eq,
      Matrix.mul_assoc _ (E t), (matrixPow_comm hRQ1E.symm).eq, ← Matrix.mul_assoc]
  have hcomm_JE : ∀ m : ℕ, Commute (J_mat m) (E t) := fun m ↦ by
    have h := (hcomm_IE (m + 1)).sub_left (hcomm_IE m)
    rw [hIJ_sub m] at h
    simpa using h.neg_left
  let C₁ : ℝ := C₁₀ * ‖E t‖ + 1
  let C_I : ℝ := C₂ * C₃ * ‖E t‖ ^ 2 * K₀
  let C_J : ℝ := C₂ * C₃ * ‖E t‖ ^ 2 * K₂
  let C : ℝ := ‖C_g‖ * C₁ * C_I + 1
  let C' : ℝ := ‖C_g‖ * (C₁ * C_J + C₁ * ‖P - 1‖ * C_I) + 1
  refine ⟨C, by positivity, C', by positivity, δ, hδ_pos, fun m ↦ ?_⟩
  let a := fun k : ℕ ↦ p_m k * (matrixPochhammer (R - Q) k * (matrixPochhammer R k)⁻¹ *
    hypergeomMatrix2F1 (-(k : ℂ) • (1 : Matrix n n ℂ)) Q (R + (k : ℂ) • (1 : Matrix n n ℂ)) (-1))
  change ‖a m * E t‖ ≤ _ ∧ ‖(a (m + 1) - a m) * E t‖ ≤ _
  have ha_eq : ∀ k : ℕ, a k = C_g * (p_m k * I_mat k) := fun k ↦ by
    dsimp only [a, p_m, I_mat]
    rw [← integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ k, smul_mul_assoc,
      ← Matrix.mul_assoc (matrixPochhammer P k), (matrixPochhammer_comm hcomm_Cg.symm k).symm.eq,
      Matrix.mul_assoc C_g, ← mul_smul_comm ((k.factorial : ℂ)⁻¹) C_g,
      ← smul_mul_assoc ((k.factorial : ℂ)⁻¹)]
  have hpm_le : ∀ k : ℕ, ‖p_m k * E t‖ ≤ C₁ * (k + 1 : ℝ) ^ (t.1.re - 1 + ε) := fun k ↦ by
    dsimp only [p_m]
    rw [smul_mul_assoc, ← matrixPochhammer_spectralBlockShift_mul (w := t.1) (hE_idem t ht)
      (hE_comm t ht).1 k, ← smul_mul_assoc]
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB₁ k) (norm_nonneg _))).trans ?_
    rw [mul_comm _ ‖E t‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Real.rpow_nonneg (by positivity) _)
  have hexp_eq : t.1.re - 1 + ε + -a₀ / 2 = c / 2 - 1 - δ := by
    dsimp [a₀, δ]
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have h_am : ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (c / 2 - 1 - δ) := by
    rw [ha_eq m, Matrix.mul_assoc C_g, mul_idem_split (hE_idem t ht) (hcomm_IE m)]
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hpm_le m) (hI_le m) (norm_nonneg _) (by positivity))) (norm_nonneg _))).trans ?_
    rw [show ‖C_g‖ * ((C₁ * (m + 1 : ℝ) ^ (t.1.re - 1 + ε)) * (C_I * (m + 1 : ℝ) ^ (-a₀ / 2))) =
        (‖C_g‖ * C₁ * C_I) * ((m + 1 : ℝ) ^ (t.1.re - 1 + ε) * (m + 1 : ℝ) ^ (-a₀ / 2)) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < m + 1), show t.1.re - 1 + ε + -a₀ / 2 =
        c / 2 - 1 - δ by exact hexp_eq]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (by positivity) _)
  refine ⟨h_am, ?_⟩
  have hpm_diff : p_m (m + 1) - p_m m =
      ((m + 1 : ℂ)⁻¹) • (p_m m * (P - 1)) := by
    dsimp only [p_m]
    have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    have heq : (P + (m : ℂ) • (1 : Matrix n n ℂ)) - (m + 1 : ℂ) • (1 : Matrix n n ℂ) = P - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    calc ((m + 1).factorial : ℂ)⁻¹ • matrixPochhammer P (m + 1) -
          (m.factorial : ℂ)⁻¹ • matrixPochhammer P m
        = ((m + 1 : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) •
            (matrixPochhammer P m * (P + (m : ℂ) • 1)) -
          ((m + 1 : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) •
            (matrixPochhammer P m * ((m + 1 : ℂ) • (1 : Matrix n n ℂ))) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, matrixPochhammer_succ,
            mul_smul_comm (m + 1 : ℂ), Matrix.mul_one, smul_smul,
            show ((m + 1 : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) * (m + 1 : ℂ) =
              (m.factorial : ℂ)⁻¹ by rw [mul_comm (m + 1 : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hm1,
                mul_one]]
      _ = ((m + 1 : ℂ)⁻¹) • (((m.factorial : ℂ)⁻¹ • matrixPochhammer P m) *
            ((P + (m : ℂ) • 1) - (m + 1 : ℂ) • (1 : Matrix n n ℂ))) := by
          rw [← smul_sub, ← Matrix.mul_sub, ← smul_smul, ← smul_mul_assoc]
      _ = ((m + 1 : ℂ)⁻¹) • (((m.factorial : ℂ)⁻¹ • matrixPochhammer P m) * (P - 1)) := by
          rw [heq]
  have ha_diff : a (m + 1) - a m = C_g * (-(p_m m * J_mat m) +
      ((m + 1 : ℂ)⁻¹) • (p_m m * (P - 1) * I_mat (m + 1))) := by
    rw [ha_eq (m + 1), ha_eq m, ← Matrix.mul_sub]
    congr 1
    calc p_m (m + 1) * I_mat (m + 1) - p_m m * I_mat m
        = p_m m * (I_mat (m + 1) - I_mat m) + (p_m (m + 1) - p_m m) * I_mat (m + 1) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = -(p_m m * J_mat m) + ((m + 1 : ℂ)⁻¹) • (p_m m * (P - 1) * I_mat (m + 1)) := by
          rw [hIJ_sub m, Matrix.mul_neg, hpm_diff]
          rw [smul_mul_assoc ((m + 1 : ℂ)⁻¹)]
  rw [ha_diff, Matrix.mul_assoc C_g, Matrix.add_mul, Matrix.neg_mul,
    mul_idem_split (hE_idem t ht) (hcomm_JE m), smul_mul_assoc ((m + 1 : ℂ)⁻¹),
    mul_idem_split (hE_idem t ht) (hcomm_IE (m + 1)), Matrix.mul_assoc (p_m m) (P - 1) (E t),
    ((hE_comm t ht).1.sub_left (Commute.one_left _)).eq, ← Matrix.mul_assoc (p_m m) (E t) (P - 1)]
  have hterm1 : ‖-(p_m m * E t * (J_mat m * E t))‖ ≤
      (C₁ * C_J) * (m + 1 : ℝ) ^ (c / 2 - 2 - δ) := by
    rw [norm_neg]
    refine ((norm_mul_le _ _).trans (mul_le_mul (hpm_le m) (hJ_le m) (norm_nonneg _)
      (by positivity))).trans_eq ?_
    rw [show (C₁ * (m + 1 : ℝ) ^ (t.1.re - 1 + ε)) * (C_J * (m + 1 : ℝ) ^ (-a₀ / 2 - 1)) =
        (C₁ * C_J) * ((m + 1 : ℝ) ^ (t.1.re - 1 + ε) * (m + 1 : ℝ) ^ (-a₀ / 2 - 1)) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < m + 1),
      show t.1.re - 1 + ε + (-a₀ / 2 - 1) = c / 2 - 2 - δ by linarith]
  have hI_succ : ‖I_mat (m + 1) * E t‖ ≤ C_I * (m + 1 : ℝ) ^ (-a₀ / 2) := by
    refine (hI_le (m + 1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    push_cast
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [ha₀])
  have hterm2 : ‖((m + 1 : ℂ)⁻¹) • ((p_m m * E t) * (P - 1) * (I_mat (m + 1) * E t))‖ ≤
      (C₁ * ‖P - 1‖ * C_I) * (m + 1 : ℝ) ^ (c / 2 - 2 - δ) := by
    rw [norm_smul, norm_inv, show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have h12 := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hpm_le m) (norm_nonneg (P - 1)))
    have h123 := (norm_mul_le _ _).trans (mul_le_mul h12 hI_succ (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h123 (by positivity)).trans_eq ?_
    rw [show (m + 1 : ℝ)⁻¹ * (C₁ * (m + 1 : ℝ) ^ (t.1.re - 1 + ε) * ‖P - 1‖ *
          (C_I * (m + 1 : ℝ) ^ (-a₀ / 2))) =
        (C₁ * ‖P - 1‖ * C_I) * (((m + 1 : ℝ)⁻¹ * (m + 1 : ℝ) ^ (t.1.re - 1 + ε)) *
          (m + 1 : ℝ) ^ (-a₀ / 2)) by ring,
      ← Real.rpow_neg_one (m + 1 : ℝ), ← Real.rpow_add (by positivity),
      ← Real.rpow_add (by positivity),
      show (-1 : ℝ) + (t.1.re - 1 + ε) + -a₀ / 2 = c / 2 - 2 - δ by linarith]
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) (norm_nonneg _))).trans ?_
  rw [← add_mul, show ‖C_g‖ * ((C₁ * C_J + C₁ * ‖P - 1‖ * C_I) * (m + 1 : ℝ) ^ (c / 2 - 2 - δ)) =
      (‖C_g‖ * (C₁ * C_J + C₁ * ‖P - 1‖ * C_I)) * (m + 1 : ℝ) ^ (c / 2 - 2 - δ) by ring]
  exact mul_le_mul_of_nonneg_right (by dsimp [C']; linarith) (Real.rpow_nonneg (by positivity) _)

private lemma summable_alternating_of_block_decay
    {T : Finset (ℂ × ℂ × ℂ)} {E : ℂ × ℂ × ℂ → Matrix n n ℂ}
    (hE_sum : ∑ t ∈ T, E t = 1) (a : ℕ → Matrix n n ℂ)
    (hDecay : ∀ t ∈ T, ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ‖a m * E t‖ ≤ C * (m + 1 : ℝ) ^ (-δ) ∧
      ‖(a (m + 1) - a m) * E t‖ ≤ C' * (m + 1 : ℝ) ^ (-1 - δ)) :
    ∃ S : Matrix n n ℂ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • a m) Filter.atTop (𝓝 S) := by
  have hblock_conv : ∀ t ∈ T, Filter.Tendsto (fun m : ℕ ↦ a m * E t) Filter.atTop (𝓝 0) ∧
      Summable fun m : ℕ ↦ ‖(a (m + 1) - a m) * E t‖ := fun t ht ↦ by
    obtain ⟨C, _, C', _, δ, hδ_pos, hbound⟩ := hDecay t ht
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hbound m).1) ?_), ((summable_nat_add_one_rpow (by linarith : -1 - δ < -1)).mul_left
        C').of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ (hbound m).2⟩
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero] using
      ((tendsto_rpow_neg_atTop hδ_pos).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul C
  have hsum_tend : ∀ S : Finset (ℂ × ℂ × ℂ), (∀ t ∈ S, Filter.Tendsto (fun m : ℕ ↦ a m * E t)
      Filter.atTop (𝓝 0)) → Filter.Tendsto (fun m ↦ ∑ t ∈ S, a m * E t) Filter.atTop (𝓝 0) :=
    fun S ↦ Finset.induction_on S (fun _ ↦ by simp) fun t S ht ih hS ↦ by
      simp_rw [Finset.sum_insert ht]
      simpa only [add_zero] using (hS t (Finset.mem_insert_self t S)).add
        (ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
  have ha_tend : Filter.Tendsto a Filter.atTop (𝓝 0) :=
    (hsum_tend T fun t ht ↦ (hblock_conv t ht).1).congr fun m ↦ by
      rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  exact @tendsto_sum_range_alternating_of_diff (Matrix n n ℂ) _ _
    (FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)) a ha_tend
    ((summable_sum fun t ht ↦ (hblock_conv t ht).2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ (congrArg norm (by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one])).trans_le
        (norm_sum_le T fun t ↦ (a (m + 1) - a m) * E t))

/-- Concrete `Fin 1` counterexample (`P = !![2]`, `Q = !![1]`, `R = !![2]`) satisfying all §1/§2
hypotheses (including Hermitianity and positive stability of `P`, `Q`, `R`, `R - Q`) while refuting
both the `tsum` identity and ordered partial-sum convergence of Theorem 3 (`main.tex:204-225`). -/
theorem thm3_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - Q) ∧
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) ≠
        matrixPow 2 P * ∑' m : ℕ,
          matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
            hypergeomMatrix2F1 (-(m : ℂ) • 1) Q (R + (m : ℂ) • 1) (-1)) ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ,
        Filter.Tendsto
          (fun N : ℕ ↦
            matrixPow 2 P * ∑ m ∈ Finset.range N,
              matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
                hypergeomMatrix2F1 (-(m : ℂ) • 1) Q (R + (m : ℂ) • 1) (-1)))
          Filter.atTop (𝓝 S) := by
  intro P Q R
  have hP_s : P = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hQ_s : Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by simpa using fin_one_eq_smul_one 1
  have hR_s : R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fin_one_eq_smul_one 2
  have hRQ_s : R - Q = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hR_s, hQ_s]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hHermP : P.IsHermitian := by rw [hP_s]; ext i j; fin_cases i; fin_cases j; simp
  have hHermQ : Q.IsHermitian := by rw [hQ_s]; exact Matrix.isHermitian_one
  have hHermR : R.IsHermitian := by rw [hR_s]; ext i j; fin_cases i; fin_cases j; simp
  have hPQ : Commute P Q := by rw [hQ_s]; exact Commute.one_right P
  have hPR : Commute P R := by rw [hP_s, hR_s]
  have hQR : Commute Q R := by rw [hQ_s]; exact Commute.one_left R
  have hP := isPositiveStable_fin_one (c := (2 : ℂ)) (by norm_num)
  have hQ := isPositiveStable_fin_one (c := (1 : ℂ)) (by norm_num)
  have hR := isPositiveStable_fin_one (c := (2 : ℂ)) (by norm_num)
  have hRQ : IsPositiveStable (R - Q) := by rw [hRQ_s]; exact isPositiveStable_one
  let rhsTerm : ℕ → Matrix (Fin 1) (Fin 1) ℂ := fun m ↦
    matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
      hypergeomMatrix2F1 (-(m : ℂ) • 1) Q (R + (m : ℂ) • 1) (-1))
  have hG2 : matrixGamma R = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hc : ∀ k : ℕ, (2 : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hR_s, matrixGamma_smul_one hc, show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, one_smul]
  have hC_eq : matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ = 1 := by
    rw [hG2, hRQ_s, hQ_s, matrixGamma_one]; simp
  have hrhs_eq : ∀ m : ℕ, matrixPow 2 P * rhsTerm m =
      (4 * (-1 : ℂ) ^ m * (m + 1 : ℂ) * ((∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m : ℝ) : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun m ↦ by
    have h2P : matrixPow 2 P = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hP_s, matrixPow_smul_one (by norm_num : (2 : ℂ) ≠ 0) 2, Complex.cpow_ofNat]; norm_num
    have hch : matrixChoose (-P) m =
        ((-1 : ℂ) ^ m * (m + 1 : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [matrixChoose_neg, hP_s, show (2 : ℂ) = ((1 + 1 : ℕ) : ℂ) by norm_num,
        matrixPochhammer_smul_one, ascPochhammer_eval_nat 1 m, smul_smul, Nat.factorial_one,
        Nat.cast_one, div_one, Nat.add_one, Nat.factorial_succ, Nat.cast_mul]
      have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      congr 1; field_simp [hf]; push_cast; ring
    have hint_eq : matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
        hypergeomMatrix2F1 (-(m : ℂ) • 1) Q (R + (m : ℂ) • 1) (-1) =
        ((∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m : ℝ) : ℂ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [← integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m, hC_eq, Matrix.one_mul]
      have hcongr : Set.EqOn
          (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
            ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
          (fun u : ℝ ↦ ((1 - u ^ 2) ^ m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (Set.Ioo (0 : ℝ) 1) := fun u _ ↦ by
        dsimp only
        rw [hRQ_s, hQ_s, sub_self]
        simp only [matrixPow_zero_exp, Matrix.one_mul]
        rw [← Complex.coe_smul]
        congr 1; push_cast; rfl
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
      have hint_s : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ m) (Set.Ioo (0 : ℝ) 1) :=
        ((continuous_const.sub (continuous_pow 2)).pow m).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      let L1 : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 1) (Fin 1) ℂ)
      have hL := L1.integral_comp_comm hint_s
      dsimp only [L1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hL
      rw [hL, Complex.coe_smul]
    dsimp only [rhsTerm]
    rw [h2P, hch, hint_eq, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_one, Matrix.mul_one]
    congr 1; ring
  have hrhs_ge_one : ∀ m : ℕ, 1 ≤ ‖matrixPow 2 P * rhsTerm m‖ := fun m ↦ by
    let c : ℝ := (Real.sqrt (2 * (m + 1 : ℝ)))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hc_lt : c < 1 := by
      have hs : 1 < Real.sqrt (2 * (m + 1 : ℝ)) :=
        Real.lt_sqrt_of_sq_lt (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact inv_lt_one_of_one_lt₀ hs
    have hint_lo : 1 / (2 * Real.sqrt (2 * (m + 1 : ℝ))) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m := by
      have hint_full : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ m) (Set.Ioo (0 : ℝ) 1) :=
        ((continuous_const.sub (continuous_pow 2)).pow m).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      have hmono1 : (∫ u in Set.Ioo (0 : ℝ) c, (1 - u ^ 2) ^ m) ≤
          ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m :=
        MeasureTheory.setIntegral_mono_set hint_full
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
            pow_nonneg (by nlinarith [hu.1, hu.2]) m))
          (ae_of_all volume fun _ hu ↦ Set.Ioo_subset_Ioo_right hc_lt.le hu)
      have hpt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) c)), (1 / 2 : ℝ) ≤ (1 - u ^ 2) ^ m := by
        rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
        have huc : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
        have hc2 : c ^ 2 = (2 * (m + 1 : ℝ))⁻¹ := by
          dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]
        have hm_le : (m : ℝ) * u ^ 2 ≤ 1 / 2 := by
          rw [hc2] at huc
          calc (m : ℝ) * u ^ 2 ≤ (m : ℝ) * (2 * (m + 1 : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg m)
            _ ≤ (m + 1 : ℝ) * (2 * (m + 1 : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 1 / 2 := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        have hbern := one_add_mul_le_pow (a := -u ^ 2) (by
          have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2, hc_lt]
          linarith) m
        rw [← sub_eq_add_neg] at hbern
        linarith
      have hhalf_int : (1 / 2 : ℝ) * c ≤ ∫ u in Set.Ioo (0 : ℝ) c, (1 - u ^ 2) ^ m := by
        have hc_const : (∫ _ in Set.Ioo (0 : ℝ) c, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * c := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hc_pos.le, sub_zero,
            smul_eq_mul, mul_comm]
        rw [← hc_const]
        exact MeasureTheory.integral_mono_ae (integrableOn_const (by simp))
          (hint_full.mono_set (Set.Ioo_subset_Ioo_right hc_lt.le)) hpt
      refine le_trans ?_ (hhalf_int.trans hmono1)
      dsimp [c]; ring_nf; rfl
    have hnorm_eq : ‖matrixPow 2 P * rhsTerm m‖ =
        4 * (m + 1 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m := by
      rw [hrhs_eq m, norm_smul, norm_one, mul_one, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        show (m + 1 : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_of_nonneg
          (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu ↦
            pow_nonneg (by nlinarith [hu.1, hu.2]) m)]
    rw [hnorm_eq]
    have h_low : 4 * (m + 1 : ℝ) * (1 / (2 * Real.sqrt (2 * (m + 1 : ℝ)))) ≤
        4 * (m + 1 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - u ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left hint_lo (by positivity)
    refine le_trans ?_ h_low
    have hsq_pos : 0 < Real.sqrt (2 * (m + 1 : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [show 4 * (m + 1 : ℝ) * (1 / (2 * Real.sqrt (2 * (m + 1 : ℝ)))) =
        (2 * (m + 1 : ℝ)) / Real.sqrt (2 * (m + 1 : ℝ)) by ring,
      le_div_iff₀ hsq_pos, one_mul, Real.sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hnot_tend : ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ, Filter.Tendsto
      (fun N : ℕ ↦ matrixPow 2 P * ∑ m ∈ Finset.range N, rhsTerm m) Filter.atTop (𝓝 S) := by
    rintro ⟨S, hS⟩
    have h2Pinv : (matrixPow 2 P)⁻¹ * matrixPow 2 P = 1 := by
      rw [hP_s, matrixPow_smul_one (by norm_num : (2 : ℂ) ≠ 0) 2, Complex.cpow_ofNat]
      have h4pos : IsPositiveStable ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
        isPositiveStable_ofReal_smul_one (r := 4) (by norm_num)
      rw [show ((2 : ℂ) ^ (2 : ℕ)) = 4 by norm_num]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_of_isPositiveStable h4pos))
    have hS' : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, rhsTerm m) Filter.atTop
        (𝓝 ((matrixPow 2 P)⁻¹ * S)) := by
      refine ((continuous_const_mul (matrixPow 2 P)⁻¹).continuousAt.tendsto.comp hS).congr
        fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [← Matrix.mul_assoc, h2Pinv, Matrix.one_mul]
    have hdiff := (hS'.comp (Filter.tendsto_add_atTop_nat 1)).sub hS'
    rw [sub_self] at hdiff
    have hterm_zero : Filter.Tendsto (fun N : ℕ ↦ matrixPow 2 P * rhsTerm N)
        Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto rhsTerm Filter.atTop (𝓝 0) :=
        hdiff.congr fun N ↦ by dsimp [Function.comp_def]; rw [Finset.sum_range_succ]; abel
      simpa [mul_zero] using h0.const_mul (matrixPow 2 P)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hterm_zero.norm 1 zero_lt_one
    have h1 := hN N le_rfl
    rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    linarith [hrhs_ge_one N]
  have hrhs_zero : ∑' m : ℕ, rhsTerm m = 0 := by
    refine tsum_eq_zero_of_not_summable fun hs ↦ hnot_tend ⟨matrixPow 2 P * ∑' m, rhsTerm m, ?_⟩
    exact hs.hasSum.tendsto_sum_nat.const_mul _
  have hlhs_pos : 0 < (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) 0 0).re := by
    rw [thm1 hPQ hPR hQR hQ hR hRQ (by norm_num : ‖(1 / 2 : ℂ)‖ < 1), hC_eq, Matrix.one_mul]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1) *
          matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ) ^ 2) (-P))
        (fun u : ℝ ↦ ((1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ) : ℝ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only
      rw [hRQ_s, hQ_s, sub_self]
      simp only [matrixPow_zero_exp, Matrix.one_mul]
      rw [hP_s, ← neg_smul, show (1 - (1 / 2 : ℂ) * (u : ℂ) ^ 2) =
          ((1 - 1 / 2 * u ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        matrixPow_smul_one (Complex.ofReal_ne_zero.mpr (by nlinarith [hu.1, hu.2])) (-2),
        show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by nlinarith [hu.1, hu.2]), Complex.coe_smul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hint : IntegrableOn (fun u : ℝ ↦ (1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      ((ContinuousOn.rpow
          (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
        continuousOn_const fun u (hu : u ∈ Set.Icc (0 : ℝ) 1) ↦ Or.inl (by
          change 1 - 1 / 2 * u ^ 2 ≠ 0
          have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
          linarith))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hmap := finOneReCLM.integral_comp_comm (hint.smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ))
    change finOneReCLM (∫ u in Set.Ioo (0 : ℝ) 1,
      ((1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) > 0
    rw [← hmap]
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) ≤ finOneReCLM (((1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ) : ℝ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) := fun u hu ↦ by
      change (1 : ℝ) ≤
        ((((1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re
      rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
        Complex.ofReal_re]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by nlinarith [hu.1, hu.2]),
        Real.rpow_natCast, one_le_inv₀ (pow_pos (by nlinarith [hu.1, hu.2]) 2)]
      exact pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
    have h_ge : (1 : ℝ) ≤ ∫ u in Set.Ioo (0 : ℝ) 1,
        finOneReCLM (((1 - 1 / 2 * u ^ 2) ^ (-2 : ℝ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
          smul_eq_mul, mul_one]
      nth_rw 1 [← h1]
      exact MeasureTheory.integral_mono_ae (integrableOn_const (by simp))
        (finOneReCLM.integrable_comp (hint.smul_const 1))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    linarith
  refine ⟨hHermP, hHermQ, hHermR, hPQ, hPR, hQR, hP, hQ, hR, hRQ, fun heq ↦ ?_, hnot_tend⟩
  have heq' : (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) 0 0).re = 0 := by
    rw [heq, hrhs_zero, Matrix.mul_zero]; simp
  linarith

/-- Sharp conditionally convergent half-argument transformation (repaired Theorem 3,
`main.tex:204-225`): adds `IsPositiveStable (Q - 2 • P + 2 • 1)` so ordered partial sums of
`2^P * ∑_{m<N} binom(-P, m) * (R-Q)_m (R)_m⁻¹ {}_2F_1(-mI, Q; R+mI; -1)` converge to
`{}_3F_2(P, Q/2, (Q+I)/2; R/2, (R+I)/2; 1/2)`. -/
theorem thm3_repaired_tendsto {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P + (2 : ℂ) • (1 : Matrix n n ℂ))) :
    Filter.Tendsto
      (fun N : ℕ ↦
        matrixPow 2 P * ∑ m ∈ Finset.range N,
          matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
            hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q
              (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1)))
      Filter.atTop
      (𝓝 (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2))) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  let a : ℕ → Matrix n n ℂ := fun m ↦ (((m.factorial : ℂ)⁻¹) • matrixPochhammer P m) *
    (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
      hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1))
  let c : ℕ → Matrix n n ℂ := fun m ↦
    matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
      hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1))
  have hc_eq : ∀ m : ℕ, c m = ((-1 : ℂ) ^ m) • a m := fun m ↦ by
    dsimp only [c, a]
    rw [matrixChoose_neg, div_eq_mul_inv, ← smul_smul, smul_mul_assoc, smul_mul_assoc]
  obtain ⟨T, E, hE_sum, hDecay⟩ := thm3_block_decay hPQ hPR hQR hQ hR hRQ (c := 2)
    (by simpa only [Complex.ofReal_ofNat] using hcond)
  obtain ⟨S, hS_term⟩ := summable_alternating_of_block_decay hE_sum a fun t ht ↦ by
    obtain ⟨C, hC, C', hC', δ, hδ, hb⟩ := hDecay t ht
    refine ⟨C, hC, C', hC', δ, hδ, fun m ↦ ?_⟩
    simpa only [show (2 : ℝ) / 2 - 1 - δ = -δ by ring,
      show (2 : ℝ) / 2 - 2 - δ = -1 - δ by ring] using hb m
  have hS_c : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c m) Filter.atTop (𝓝 S) :=
    hS_term.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ (hc_eq m).symm
  have habel := tendsto_tsum_pow_nhdsLT_one hS_c
  let C_g := matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹
  let betaKer : ℝ → Matrix n n ℂ := fun u ↦
    matrixPow (u : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (R - Q - 1)
  have hbeta_int : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) := integrableOn_matrixBeta hQ hRQ
  have hcomm_Cg : Commute P C_g := commute_gammaPrefactor_three hPQ hPR hQ hR hRQ
  have hr_eq : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      (∑' m : ℕ, (r : ℂ) ^ m • c m) = C_g * ∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (r : ℂ) * (1 - (u : ℂ) ^ 2)) (-P) := by
    intro r hr
    let G : ℕ → ℝ → Matrix n n ℂ := fun m u ↦
      betaKer u * (((r : ℂ) * (1 - (u : ℂ) ^ 2)) ^ m • matrixChoose (-P) m)
    have hG_norm : ∀ m : ℕ, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ‖G m u‖ ≤ ‖((m.factorial : ℂ)⁻¹ * (-(r : ℂ)) ^ m) • matrixPochhammer P m‖ * ‖betaKer u‖ :=
      fun m u hu ↦ by
        have h1u : ‖(1 - (u : ℂ) ^ 2) ^ m‖ ≤ 1 := by
          have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
          exact pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1])
        dsimp only [G]
        rw [mul_pow]
        have hnorm_fac : ‖((r : ℂ) ^ m * (1 - (u : ℂ) ^ 2) ^ m) • matrixChoose (-P) m‖ ≤
            ‖((m.factorial : ℂ)⁻¹ * (-(r : ℂ)) ^ m) • matrixPochhammer P m‖ := by
          rw [matrixChoose_neg, smul_smul, div_eq_inv_mul,
            show ((r : ℂ) ^ m * (1 - (u : ℂ) ^ 2) ^ m) * ((m.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ m) =
              (1 - (u : ℂ) ^ 2) ^ m * ((m.factorial : ℂ)⁻¹ * (-(r : ℂ)) ^ m) by
              rw [neg_eq_neg_one_mul (r : ℂ), mul_pow]; ring,
            ← smul_smul, norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) h1u
        rw [mul_comm _ ‖betaKer u‖]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hnorm_fac (norm_nonneg _))
    have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
      (hbeta_int.norm.const_mul _).mono' (ContinuousOn.aestronglyMeasurable
        ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
          ((((continuous_const.mul (continuous_const.sub
            (Complex.continuous_ofReal.pow 2))).pow m).smul continuous_const).continuousOn))
        measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))
    have hr_lt : ‖-(r : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    have hG_sum : Summable fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖G m u‖ :=
      ((summable_norm_matrixPochhammer_div_factorial P hr_lt).mul_left
        (∫ u in Set.Ioo (0 : ℝ) 1, ‖betaKer u‖)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦
        (MeasureTheory.integral_mono_ae (hG_int m).norm (hbeta_int.norm.const_mul _)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (hG_norm m)))).trans_eq
          (by rw [MeasureTheory.integral_const_mul, mul_comm])
    have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
    have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' m : ℕ, G m u) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          betaKer u * matrixPow (1 + (r : ℂ) * (1 - (u : ℂ) ^ 2)) (-P) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hzu : ‖(r : ℂ) * (1 - (u : ℂ) ^ 2)‖ < 1 := by
        have hc : (r : ℂ) * (1 - (u : ℂ) ^ 2) = ((r * (1 - u ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (mul_pos hr.1 h1u_pos).le]
        nlinarith [hr.1, hr.2]
      let Lu := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (betaKer u)
      simpa [G, Lu] using ((hasSum_matrixChoose_mul_pow (-P) hzu).map Lu Lu.continuous).tsum_eq
    rw [hcongr] at hswap
    let LC := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) C_g
    have hterm_eq : ∀ m : ℕ, LC (∫ u in Set.Ioo (0 : ℝ) 1, G m u) = (r : ℂ) ^ m • c m := fun m ↦ by
      dsimp only [LC, ContinuousLinearMap.mul_apply', c, G]
      have hcomm_ker : ∀ u : ℝ, Commute (matrixChoose (-P) m) (betaKer u) := fun u ↦
        (matrixPow_comm ((matrixChoose_comm hPQ.symm.neg_right m).symm.sub_right
          (Commute.one_right _))).mul_right
          (matrixPow_comm ((matrixChoose_comm
            (hPR.symm.sub_left hPQ.symm).neg_right m).symm.sub_right (Commute.one_right _)))
      have hterm_m := integral_beta_one_sub_sq_pow_eq hQR hQ hR hRQ m
      have hint_beta : IntegrableOn (fun u : ℝ ↦
          betaKer u * ((1 - (u : ℂ) ^ 2) ^ m • (1 : Matrix n n ℂ))) (Set.Ioo (0 : ℝ) 1) :=
        hbeta_int.norm.mono' (ContinuousOn.aestronglyMeasurable
          ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
            (((continuous_const.sub (Complex.continuous_ofReal.pow 2)).pow m).smul
              continuous_const).continuousOn) measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
            have hc : (1 - (u : ℂ) ^ 2) ^ m = (((1 - u ^ 2) ^ m : ℝ) : ℂ) := by push_cast; rfl
            rw [mul_smul_comm, Matrix.mul_one, norm_smul, hc, Complex.norm_real,
              Real.norm_of_nonneg (pow_nonneg (by nlinarith [hu.1, hu.2]) _)]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (pow_le_one₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1]))))
      let Lm := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) ((r : ℂ) ^ m • matrixChoose (-P) m)
      have hLm := (Lm.integral_comp_comm hint_beta).symm
      dsimp only [Lm, ContinuousLinearMap.mul_apply'] at hLm
      have hcomm_ch_Cg : Commute (matrixChoose (-P) m) C_g :=
        (matrixChoose_comm hcomm_Cg.symm.neg_right m).symm
      rw [← hterm_m, ← Matrix.mul_assoc (matrixChoose (-P) m) C_g, hcomm_ch_Cg.eq,
        Matrix.mul_assoc C_g, ← mul_smul_comm ((r : ℂ) ^ m) C_g,
        ← smul_mul_assoc ((r : ℂ) ^ m) (matrixChoose (-P) m), hLm]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ Eq.symm (by
        rw [smul_mul_assoc, ← Matrix.mul_assoc, (hcomm_ker u).eq, Matrix.mul_assoc,
          mul_smul_comm, Matrix.mul_one, mul_smul_comm, smul_smul, mul_pow, ← mul_smul_comm])
    have hhas := (hswap.map LC LC.continuous).congr_fun fun m ↦ (hterm_eq m).symm
    exact hhas.tsum_eq
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((continuousOn_matrixPow_Ioi (-P)).mono fun x hx ↦
      Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hx).1]))
  let M : ℝ := max M₀ 0
  have hcongr_ru : ∀ r u : ℝ,
      matrixPow (1 + (r : ℂ) * (1 - (u : ℂ) ^ 2)) (-P) =
        matrixPow ((1 + r * (1 - u ^ 2) : ℝ) : ℂ) (-P) := fun r u ↦ by
    congr 1; push_cast; rfl
  have hint_tend : Filter.Tendsto (fun r : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        betaKer u * matrixPow (1 + (r : ℂ) * (1 - (u : ℂ) ^ 2)) (-P))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, betaKer u * matrixPow ((2 - u ^ 2 : ℝ) : ℂ) (-P))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ M * ‖betaKer u‖) ?_ ?_ (hbeta_int.norm.const_mul M) ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
      refine ContinuousOn.aestronglyMeasurable
        ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul (ContinuousOn.congr
          ((continuousOn_matrixPow_Ioi (-P)).comp
            (continuous_const.add (continuous_const.mul
              (continuous_const.sub (continuous_pow 2)))).continuousOn
            fun u hu ↦ Set.mem_Ioi.mpr (by
              have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
              change 0 < 1 + r * (1 - u ^ 2); nlinarith [hr.1]))
          fun u _ ↦ hcongr_ru r u)) measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)
      have hnorm : ‖matrixPow (1 + (r : ℂ) * (1 - (u : ℂ) ^ 2)) (-P)‖ ≤ M := by
        have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
        rw [hcongr_ru]
        exact (hM₀ (1 + r * (1 - u ^ 2)) ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩).trans
          (le_max_left _ _)
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq
        (mul_comm _ M))
    · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with u hu
      have hcont_at : ContinuousAt (fun r : ℝ ↦ matrixPow ((1 + r * (1 - u ^ 2) : ℝ) : ℂ) (-P)) 1 :=
        ContinuousAt.comp (g := fun x : ℝ ↦ matrixPow (x : ℂ) (-P))
          (f := fun r : ℝ ↦ 1 + r * (1 - u ^ 2)) (x := (1 : ℝ))
          ((continuousOn_matrixPow_Ioi (-P)).continuousAt
            (Ioi_mem_nhds (by nlinarith [hu.1, hu.2] : (0 : ℝ) < 1 + 1 * (1 - u ^ 2))))
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      have hlim := (Filter.Tendsto.const_mul (betaKer u)
        (hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ))))).congr
        fun r ↦ congrArg (betaKer u * ·) (hcongr_ru r u).symm
      rwa [show 1 + (1 : ℝ) * (1 - u ^ 2) = 2 - u ^ 2 by ring] at hlim
  have hS_eq := tendsto_nhds_unique (habel.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr; exact hr_eq r hr))
    (hint_tend.const_mul C_g)
  have h2P_comm_Cg : Commute (matrixPow 2 P) C_g := (matrixPow_comm hcomm_Cg.symm).symm
  have hint_2u : IntegrableOn
      (fun u : ℝ ↦ betaKer u * matrixPow ((2 - u ^ 2 : ℝ) : ℂ) (-P)) (Set.Ioo (0 : ℝ) 1) :=
    (hbeta_int.norm.const_mul M).mono'
      (ContinuousOn.aestronglyMeasurable ((continuousOn_matrixPow_Ioo_beta Q (R - Q)).mul
        ((continuousOn_matrixPow_Ioi (-P)).comp
          (continuous_const.sub (continuous_pow 2)).continuousOn
          fun u hu ↦ Set.mem_Ioi.mpr (by nlinarith [hu.1, hu.2]))) measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
          ((hM₀ (2 - u ^ 2) ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1]⟩).trans
            (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ M))))
  let L2P := ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (matrixPow 2 P)
  have hL2P := (L2P.integral_comp_comm hint_2u).symm
  dsimp only [L2P, ContinuousLinearMap.mul_apply'] at hL2P
  have h2P_mul_S : matrixPow 2 P * S =
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) := by
    rw [hS_eq, ← Matrix.mul_assoc, h2P_comm_Cg.eq, Matrix.mul_assoc, hL2P,
      thm1 hPQ hPR hQR hQ hR hRQ (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcomm_2P_ker : Commute (matrixPow 2 P) (betaKer u) :=
      (matrixPow_comm_matrixPow (hPQ.sub_right (Commute.one_right P))).mul_right
        (matrixPow_comm_matrixPow ((hPR.sub_right hPQ).sub_right (Commute.one_right P)))
    have h2u_pos : (0 : ℝ) < 1 - (1 / 2 : ℝ) * u ^ 2 := by nlinarith [hu.1, hu.2]
    have h2_eq : matrixPow ((2 - u ^ 2 : ℝ) : ℂ) (-P) =
        matrixPow (2 : ℂ) (-P) * matrixPow ((1 - (1 / 2 : ℝ) * u ^ 2 : ℝ) : ℂ) (-P) := by
      rw [show (2 - u ^ 2 : ℝ) = 2 * (1 - (1 / 2 : ℝ) * u ^ 2) by ring,
        matrixPow_ofReal_mul (by norm_num) h2u_pos (-P), Complex.ofReal_ofNat]
    have h2P_cancel : matrixPow (2 : ℂ) P * matrixPow (2 : ℂ) (-P) = 1 := by
      rw [← matrixPow_add_of_commute 2 (Commute.refl P).neg_right, add_neg_cancel,
        matrixPow_zero_exp]
    rw [← Matrix.mul_assoc, hcomm_2P_ker.eq, Matrix.mul_assoc (betaKer u), h2_eq,
      ← Matrix.mul_assoc (matrixPow 2 P) (matrixPow 2 (-P)), h2P_cancel, Matrix.one_mul]
    congr 2; push_cast; rfl
  rw [← h2P_mul_S]
  exact hS_c.const_mul (matrixPow 2 P)

/-- Unconditional summability of the repaired Theorem 3 right-hand series when
`IsPositiveStable (Q - 2 • P)`. -/
theorem thm3_repaired_summable {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P)) :
    Summable fun m : ℕ ↦
      matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
        hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q
          (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1)) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact summable_zero.congr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨T, E, hE_sum, hDecay⟩ := thm3_block_decay hPQ hPR hQR hQ hR hRQ (c := 0)
    (by simpa using hcond)
  refine (summable_sum fun t ht ↦ ?_).congr fun m ↦ by rw [← Finset.mul_sum, hE_sum, Matrix.mul_one]
  obtain ⟨C, _, _, _, δ, _, hb⟩ := hDecay t ht
  refine ((summable_nat_add_one_rpow (by linarith : -1 - δ < -1)).mul_left C).of_norm_bounded
    fun m ↦ ?_
  rw [matrixChoose_neg, div_eq_mul_inv, ← smul_smul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← smul_mul_assoc]
  simpa only [zero_div, zero_sub] using (hb m).1

/-- Unconditional `tsum` repair of Theorem 3 (`main.tex:204-225`): adds
`IsPositiveStable (Q - 2 • P)` so the right-hand series is unconditionally summable. -/
theorem thm3_repaired {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P)) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) =
      matrixPow 2 P * ∑' m : ℕ,
        matrixChoose (-P) m * (matrixPochhammer (R - Q) m * (matrixPochhammer R m)⁻¹ *
          hypergeomMatrix2F1 (-(m : ℂ) • (1 : Matrix n n ℂ)) Q
            (R + (m : ℂ) • (1 : Matrix n n ℂ)) (-1)) := by
  have hsum := thm3_repaired_summable hPQ hPR hQR hQ hR hRQ hcond
  have htend := thm3_repaired_tendsto hPQ hPR hQR hQ hR hRQ
    (by simpa only [Nat.cast_ofNat] using
      isPositiveStable_add_smul_one hcond (c := (2 : ℂ)) (by norm_num))
  exact tendsto_nhds_unique htend (hsum.hasSum.tendsto_sum_nat.const_mul _)

end TheoremThree

section CorollaryTwo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Concrete `Fin 1` counterexample (`P = !![2]`, `Q = !![1]`, `R = !![2]`) refuting both the
`tsum` identity and ordered partial-sum convergence of Corollary 2 (`main.tex:226-231`). -/
theorem cor2_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)]]
    let R : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(2 : ℂ)]]
    P.IsHermitian ∧ Q.IsHermitian ∧ R.IsHermitian ∧
      Commute P Q ∧ Commute P R ∧ Commute Q R ∧
      IsPositiveStable P ∧ IsPositiveStable Q ∧ IsPositiveStable R ∧
      IsPositiveStable (R - Q) ∧
      hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) ≠
        matrixPow 2 P * ∑' m : ℕ,
          matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
              ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℂ,
        Filter.Tendsto
          (fun N : ℕ ↦
            matrixPow 2 P * ∑ m ∈ Finset.range N,
              matrixChoose (-P) m *
                hypergeomMatrix3F2 (-(m : ℂ) • 1) ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
                  ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)
          Filter.atTop (𝓝 S) := by
  obtain ⟨hHP, hHQ, hHR, hPQ, hPR, hQR, hP, hQ, hR, hRQ, hne, hnt⟩ := thm3_counterexample
  have hcongr : ∀ m : ℕ,
      hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        ((2⁻¹ : ℂ) • Matrix.of ![![(1 : ℂ)]]) ((2⁻¹ : ℂ) • (Matrix.of ![![(1 : ℂ)]] + 1))
        ((2⁻¹ : ℂ) • Matrix.of ![![(2 : ℂ)]]) ((2⁻¹ : ℂ) • (Matrix.of ![![(2 : ℂ)]] + 1)) 1 =
      (matrixPochhammer (Matrix.of ![![(2 : ℂ)]] - Matrix.of ![![(1 : ℂ)]]) m *
        (matrixPochhammer (Matrix.of ![![(2 : ℂ)]]) m)⁻¹) *
        hypergeomMatrix2F1 (-(m : ℂ) • 1) (Matrix.of ![![(1 : ℂ)]])
          (Matrix.of ![![(2 : ℂ)]] + (m : ℂ) • 1) (-1) := fun m ↦ cor1 hQR hR hRQ m
  refine ⟨hHP, hHQ, hHR, hPQ, hPR, hQR, hP, hQ, hR, hRQ, ?_, ?_⟩
  · simpa only [hcongr] using hne
  · simpa only [hcongr] using hnt

/-- Sharp conditionally convergent half-argument reduction (repaired Corollary 2,
`main.tex:226-231`): adds `IsPositiveStable (Q - 2 • P + 2 • 1)` so ordered partial sums
converge. -/
theorem cor2_repaired_tendsto {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P + (2 : ℂ) • (1 : Matrix n n ℂ))) :
    Filter.Tendsto
      (fun N : ℕ ↦
        matrixPow 2 P * ∑ m ∈ Finset.range N,
          matrixChoose (-P) m *
            hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
              ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1)
      Filter.atTop
      (𝓝 (hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
        ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2))) := by
  simpa only [cor1 hQR hR hRQ] using thm3_repaired_tendsto hPQ hPR hQR hQ hR hRQ hcond

/-- Unconditional summability of the repaired Corollary 2 right-hand series when
`IsPositiveStable (Q - 2 • P)`. -/
theorem cor2_repaired_summable {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P)) :
    Summable fun m : ℕ ↦
      matrixChoose (-P) m *
        hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
          ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 := by
  simpa only [cor1 hQR hR hRQ] using thm3_repaired_summable hPQ hPR hQR hQ hR hRQ hcond

/-- Unconditional `tsum` repair of Corollary 2 (`main.tex:226-231`): adds
`IsPositiveStable (Q - 2 • P)` so the right-hand series is unconditionally summable. -/
theorem cor2_repaired {P Q R : Matrix n n ℂ}
    (hPQ : Commute P Q) (hPR : Commute P R) (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hR : IsPositiveStable R) (hRQ : IsPositiveStable (R - Q))
    (hcond : IsPositiveStable (Q - (2 : ℂ) • P)) :
    hypergeomMatrix3F2 P ((2⁻¹ : ℂ) • Q) ((2⁻¹ : ℂ) • (Q + 1))
      ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) (1 / 2) =
      matrixPow 2 P * ∑' m : ℕ,
        matrixChoose (-P) m *
          hypergeomMatrix3F2 (-(m : ℂ) • (1 : Matrix n n ℂ)) ((2⁻¹ : ℂ) • Q)
            ((2⁻¹ : ℂ) • (Q + 1)) ((2⁻¹ : ℂ) • R) ((2⁻¹ : ℂ) • (R + 1)) 1 := by
  simpa only [cor1 hQR hR hRQ] using thm3_repaired hPQ hPR hQR hQ hR hRQ hcond

end CorollaryTwo

end Papers.arxiv_2302_14322

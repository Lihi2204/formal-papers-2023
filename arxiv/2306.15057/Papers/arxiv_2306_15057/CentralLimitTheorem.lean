module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15057.CentralLimitBlocks

/-!
# Quantitative Central Limit Theorem for Symbolic Equilibrium States

Formalizes under standard Lean axioms the quantitative central limit theorem
(Theorem `\label{clt}` and its proof in Section 3) from Leonid A. Bunimovich and Yaofeng Su,
*Estimates of constants in the limit theorems for chaotic dynamical systems*, `arXiv:2306.15057v1`.

## Main declarations

- `cltErrorBound`, `cltFullErrorBound`, `cltAllTErrorBound`: explicit quantitative error bounds
  for the normalized Birkhoff sum characteristic function against $\exp(-t^2 \Sigma^2 / 2)$.
- `clt_characteristic_error_all_t_le`, `clt_characteristic_error_full_le`,
  `clt_characteristic_error_le`: explicit quantitative CLT error bounds for symbolic equilibrium
  states.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2306.15057v1`), Section 2
Theorem `\label{clt}` (lines 251–256) and Section 3 Proof of Theorem `\label{clt}` (lines 346–391).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2306_15057

/-! ### 4. Error bound definitions and Quantitative Central Limit Theorem -/

section MainTheorem

/-- Quantitative CLT error bound $C_{t,n}$ from Theorem `\label{clt}` (lines 254–255). -/
noncomputable def cltErrorBound (θ C_p C_ϕ ε z₀ t : ℝ) (n : ℕ) : ℝ :=
  6922 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4) +
    t ^ 2 * z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) +
    64 * (t ^ 2 * (n : ℝ) ^ 3 * C_ϕ ^ 2 * Real.exp (2 * C_p * θ * (1 - θ)⁻¹) * C_p ^ 2 *
      (Real.sqrt z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
      ((1 - θ) ^ 2 * mixingScaleD θ C_p ε z₀ ^ 2))

/-- Definitional equation for `cltErrorBound`. -/
lemma cltErrorBound_def (θ C_p C_ϕ ε z₀ t : ℝ) (n : ℕ) :
    cltErrorBound θ C_p C_ϕ ε z₀ t n =
      6922 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4) +
        t ^ 2 * z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) +
        64 * (t ^ 2 * (n : ℝ) ^ 3 * C_ϕ ^ 2 * Real.exp (2 * C_p * θ * (1 - θ)⁻¹) * C_p ^ 2 *
          (Real.sqrt z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
          ((1 - θ) ^ 2 * mixingScaleD θ C_p ε z₀ ^ 2)) := rfl

/-- Quantitative CLT error bound retaining the line-379 variance-convergence term
$\frac{t^2 C_\phi^2 z_0^{-1/2}}{n D^2}$ prior to $|t| \ge 1$ absorption (line 380). -/
noncomputable def cltFullErrorBound (θ C_p C_ϕ ε z₀ t : ℝ) (n : ℕ) : ℝ :=
  6921 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4)) +
    6922 * (t ^ 2 * z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) +
    64 * (t ^ 2 * (n : ℝ) ^ 3 * C_ϕ ^ 2 * Real.exp (2 * C_p * θ * (1 - θ)⁻¹) * C_p ^ 2 *
      (Real.sqrt z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
      ((1 - θ) ^ 2 * mixingScaleD θ C_p ε z₀ ^ 2)) +
    t ^ 2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2)

/-- Definitional equation for `cltFullErrorBound`. -/
lemma cltFullErrorBound_def (θ C_p C_ϕ ε z₀ t : ℝ) (n : ℕ) :
    cltFullErrorBound θ C_p C_ϕ ε z₀ t n =
      6921 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4)) +
        6922 * (t ^ 2 * z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) +
        64 * (t ^ 2 * (n : ℝ) ^ 3 * C_ϕ ^ 2 * Real.exp (2 * C_p * θ * (1 - θ)⁻¹) * C_p ^ 2 *
          (Real.sqrt z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
          ((1 - θ) ^ 2 * mixingScaleD θ C_p ε z₀ ^ 2)) +
        t ^ 2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) := rfl

/-- Unconditional quantitative CLT error bound valid for all $t \in \mathbb{R}$ and $n \ge 1$,
retaining the small-$|t|$ terms $O(t^2 n^{-0.1} D^{-2} + |t|^3 n^{-0.1} D^{-3})$ alongside
`cltFullErrorBound`. -/
noncomputable def cltAllTErrorBound (θ C_p C_ϕ ε z₀ t : ℝ) (n : ℕ) : ℝ :=
  6856 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4)) +
    6922 * (t ^ 2 * z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) +
    64 * (t ^ 2 * (n : ℝ) ^ 3 * C_ϕ ^ 2 * Real.exp (2 * C_p * θ * (1 - θ)⁻¹) * C_p ^ 2 *
      (Real.sqrt z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
      ((1 - θ) ^ 2 * mixingScaleD θ C_p ε z₀ ^ 2)) +
    t ^ 2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
    55 * t ^ 2 * C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
    9 * |t| ^ 3 * C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 3)

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  rcases le_or_gt u v with hle | hgt
  · rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
      (abs_nonneg _)).trans_eq (one_mul _)).trans
      ((abs_exp_neg_sub_one_le (sub_nonneg.mpr hle)).trans_eq
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]))
  · rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-v) * (Real.exp (-(u - v)) - 1) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
      (abs_nonneg _)).trans_eq (one_mul _)).trans
      ((abs_exp_neg_sub_one_le (sub_nonneg.mpr hgt.le)).trans_eq
        (by rw [abs_of_pos (sub_pos.mpr hgt)]))

private lemma integral_shift_iterate_eq {S : Type*} [Finite S] {μ : Measure (ShiftSpace S)}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving leftShift μ μ) {f : ShiftSpace S → ℝ}
    (hf : Continuous f) (k : ℕ) :
    ∫ x, f (leftShift^[k] x) ∂μ = ∫ x, f x ∂μ := by
  have hk := hmp.iterate k; rw [← integral_map hk.aemeasurable
    (by rw [hk.map_eq]; exact (integrable_shift_cont μ hf).aestronglyMeasurable), hk.map_eq]

private lemma asymptoticVar_le_three_mul_div_mixingScaleD {S : Type*} [Fintype S]
    {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    asymptoticVar ϕ μ ≤ 3 * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀ := by
  have : IsProbabilityMeasure μ := hμ.1; have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hD_pos := mixingScaleD_pos hε hz₀; have hD_lt1 := mixingScaleD_lt_one hθ hϕ_p.1 hε hz₀
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hcont_p := hϕ_p.continuous hθ; have hcont_ϕ := hϕ.continuous hθ
  have hϕ_int := integrable_shift_cont μ hcont_ϕ
  set q : ℝ := z₀ ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := Real.rpow_nonneg hz₀_pos.le _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  set L₀ : ℝ := Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)
  have hL₀_pos : 0 < L₀ :=
    mul_pos (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1))
      (by linarith [hε.2.trans_le (min_le_left _ _)])
  have hterm : ∀ i : ℕ, |∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ| ≤ (C_ϕ ^ 2 / L₀) * q ^ (i + 1) :=
    fun i ↦ by
      have hm : MemLp ϕ ∞ μ := memLp_top_of_bound hϕ_int.aestronglyMeasurable C_ϕ
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hϕ.2.1 x)
      rw [show (∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) =
          ∫ x, ϕ (leftShift^[i + 1] x) * ϕ x ∂μ by simp_rw [mul_comm],
        ← ((hμ.isTransferOperator hcont_p hnorm).iterate hμ.2.1 (i + 1)).integral_mul hϕ_int hm]
      have hdec := correlation_decay_error_le hθ hnorm hϕ_p hμ hϕ hε hz₀ (i + 1)
      have hPn_cont := continuous_transferOp_iterate hcont_p hcont_ϕ (i + 1)
      have hPn_bd : ∀ x, |(transferOp ϕ_p)^[i + 1] ϕ x| ≤ q ^ (i + 1) / L₀ * C_ϕ := fun x ↦ by
        have habs : |(transferOp ϕ_p)^[i + 1] ϕ x| ≤
            supNorm (fun y ↦ (transferOp ϕ_p)^[i + 1] (fun z ↦ ϕ z - ∫ w, ϕ w ∂μ) y) := by
          simp only [hmean, sub_zero]; exact abs_le_supNorm hPn_cont x
        refine habs.trans (hdec.trans_eq ?_)
        rw [Real.rpow_neg (Real.sqrt_nonneg z₀), Real.rpow_natCast, ← inv_pow,
          ← (by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz₀_pos.le] :
            z₀ ^ (-(1 / 2 : ℝ)) = (Real.sqrt z₀)⁻¹)]
      refine abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_shift_cont μ (hcont_ϕ.mul hPn_cont).abs)
        (integrable_const ((C_ϕ ^ 2 / L₀) * q ^ (i + 1))) fun x ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]))
      dsimp only [Pi.mul_apply]
      rw [abs_mul]; exact (mul_le_mul (hϕ.2.1 x) (hPn_bd x) (abs_nonneg _) hCϕ_nn).trans_eq
        (by dsimp [L₀]; ring)
  have hsum : Summable (fun i : ℕ ↦ (C_ϕ ^ 2 / L₀) * q ^ (i + 1)) :=
    ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left ((C_ϕ ^ 2 / L₀) * q)).congr
      fun i ↦ by rw [pow_succ']; ring
  have hsum_int : Summable (fun i : ℕ ↦ ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ) :=
    hsum.of_norm_bounded fun i ↦ by rw [Real.norm_eq_abs]; exact hterm i
  have htsum_le : ∑' i : ℕ, ∫ x, ϕ x * ϕ (leftShift^[i + 1] x) ∂μ ≤
      C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀ := by
    refine (Summable.tsum_le_tsum (fun i ↦ (le_abs_self _).trans (hterm i))
      hsum_int hsum).trans_eq ?_
    have hre : (fun i : ℕ ↦ (C_ϕ ^ 2 / L₀) * q ^ (i + 1)) =
        fun i : ℕ ↦ ((C_ϕ ^ 2 / L₀) * q) * q ^ i := funext fun i ↦ by rw [pow_succ']; ring
    rw [hre, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
    rw [mixingScaleD_def]; dsimp [L₀, q]; field_simp [h1q_pos.ne', hL₀_pos.ne']
  have hϕ2_le : ∫ x, ϕ x ^ 2 ∂μ ≤ C_ϕ ^ 2 := integral_sq_le_of_abs_le hcont_ϕ hCϕ_nn hϕ.2.1
  have := le_div_self (sq_nonneg C_ϕ) hD_pos hD_lt1.le
  have hq_div : C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀ ≤ C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg C_ϕ) hq_lt1.le) hD_pos.le
  have h2q : 2 * (C_ϕ ^ 2 * q / mixingScaleD θ C_p ε z₀) ≤
      2 * (C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) := by linarith
  have h3 : 3 * C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀ =
      C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀ + 2 * (C_ϕ ^ 2 / mixingScaleD θ C_p ε z₀) := by ring
  rw [asymptoticVar_def]; linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Complex.exp_bound (x := (1 : ℂ)) (by simp) (n := 4) (by norm_num)
  have hre : (Complex.exp 1).re = Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [show (∑ m ∈ Finset.range 4, (1 : ℂ) ^ m / m.factorial) = ((8 / 3 : ℝ) : ℂ) by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at hb
  have h1 := (Complex.abs_re_le_norm (Complex.exp 1 - ((8 / 3 : ℝ) : ℂ))).trans hb
  rw [Complex.sub_re, hre, Complex.ofReal_re] at h1; norm_num [Nat.factorial] at h1
  linarith [(abs_le.mp (by linarith : |Real.exp 1 - 8 / 3| ≤ 5 / 72)).2]

private noncomputable def cltCharDiff {S : Type*} (ϕ : ShiftSpace S → ℝ)
    (μ : Measure (ShiftSpace S)) (t : ℝ) (n : ℕ) : ℂ :=
  (∫ x, Complex.exp (Complex.I * (t : ℂ) *
      ((∑ i ∈ Finset.range n, ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂μ) -
    Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar ϕ μ : ℂ) / 2)

private structure CltData (S : Type*) [Fintype S] where
  {θ C_p C_ϕ ε z₀ : ℝ}
  {ϕ_p ϕ : ShiftSpace S → ℝ}
  {μ : Measure (ShiftSpace S)}
  hθ : θ ∈ Set.Ioo 0 1
  hnorm : IsNormalizedPotential ϕ_p
  hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p
  hμ : IsEquilibriumState ϕ_p μ
  hϕ : IsShiftLipschitzWith θ ϕ C_ϕ
  hmean : ∫ z, ϕ z ∂μ = 0
  hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ))
  hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)

private noncomputable def CltData.D {S : Type*} [Fintype S] (d : CltData S) : ℝ :=
  mixingScaleD d.θ d.C_p d.ε d.z₀
private noncomputable def CltData.ψc {S : Type*} [Fintype S] (d : CltData S) (k : ℕ)
    (x : ShiftSpace S) : ℝ :=
  revMartingaleDiff d.ϕ_p d.ϕ k (leftShift^[k] x)
private lemma CltData.prob {S : Type*} [Fintype S] (d : CltData S) : IsProbabilityMeasure d.μ :=
  d.hμ.1
private lemma CltData.z₀_pos {S : Type*} [Fintype S] (d : CltData S) : 0 < d.z₀ :=
  zero_lt_one.trans d.hz₀.1
private lemma CltData.D_pos {S : Type*} [Fintype S] (d : CltData S) : 0 < d.D :=
  mixingScaleD_pos d.hε d.hz₀
private lemma CltData.D_lt1 {S : Type*} [Fintype S] (d : CltData S) : d.D < 1 :=
  mixingScaleD_lt_one d.hθ d.hϕ_p.1 d.hε d.hz₀
private lemma CltData.one_sub_θ_pos {S : Type*} [Fintype S] (d : CltData S) : 0 < 1 - d.θ :=
  sub_pos.mpr d.hθ.2
private lemma CltData.Cϕ_nn {S : Type*} [Fintype S] (d : CltData S) : 0 ≤ d.C_ϕ :=
  zero_le_one.trans d.hϕ.1
private lemma CltData.Cp_nn {S : Type*} [Fintype S] (d : CltData S) : 0 ≤ d.C_p :=
  zero_le_one.trans d.hϕ_p.1
private lemma CltData.cont_p {S : Type*} [Fintype S] (d : CltData S) : Continuous d.ϕ_p :=
  d.hϕ_p.continuous d.hθ
private lemma CltData.cont_ϕ {S : Type*} [Fintype S] (d : CltData S) : Continuous d.ϕ :=
  d.hϕ.continuous d.hθ
private lemma CltData.continuous_ψc {S : Type*} [Fintype S] (d : CltData S) (k : ℕ) :
    Continuous (d.ψc k) :=
  (continuous_revMartingaleDiff d.cont_p d.cont_ϕ k).comp (continuous_leftShift.iterate k)
private lemma CltData.abs_ψc_le {S : Type*} [Fintype S] (d : CltData S) (k : ℕ)
    (x : ShiftSpace S) : |d.ψc k x| ≤ 3 * d.C_ϕ / d.D :=
  abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k (leftShift^[k] x)
private lemma CltData.integral_ψc_eq_zero {S : Type*} [Fintype S] (d : CltData S) (k : ℕ) :
    ∫ x, d.ψc k x ∂d.μ = 0 := by
  have := d.prob; have hψ_int := integrable_shift_cont d.μ
    (continuous_revMartingaleDiff d.cont_p d.cont_ϕ k)
  dsimp only [CltData.ψc]
  rw [integral_shift_iterate_eq d.hμ.2.1 (continuous_revMartingaleDiff d.cont_p d.cont_ϕ k),
    ← d.hμ.integral_transferOp d.cont_p d.hnorm hψ_int]
  simp_rw [transferOp_revMartingaleDiff_eq_zero d.hnorm]; simp

private lemma integrable_shift_complex {S : Type*} [Finite S] (μ : Measure (ShiftSpace S))
    [IsProbabilityMeasure μ] {f : ShiftSpace S → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, ∑ i ∈ s, f i x ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma clt_characteristic_error_small_n_le {S : Type*} [Fintype S] (d : CltData S)
    (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn32 : n < 32) :
    ‖cltCharDiff d.ϕ d.μ t n‖ ≤ cltAllTErrorBound d.θ d.C_p d.C_ϕ d.ε d.z₀ t n := by
  have : IsProbabilityMeasure d.μ := d.prob
  have hz₀_pos := d.z₀_pos; have hD_pos := d.D_pos; have hD_lt1 := d.D_lt1
  have hCϕ_nn := d.Cϕ_nn; have h1θ_pos := d.one_sub_θ_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let X : ShiftSpace S → ℝ := fun x ↦ (∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x)) / Real.sqrt n
  set I_X : ℂ := ∫ x, Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) ∂d.μ
  set E_var : ℂ := Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar d.ϕ d.μ : ℂ) / 2)
  dsimp only [cltCharDiff]; simp_rw [← Complex.ofReal_div]
  change ‖I_X - E_var‖ ≤ _; have hX_cont : Continuous X :=
    (continuous_finset_sum' _ _ fun i _ ↦
      d.cont_ϕ.comp (continuous_leftShift.iterate i)).div_const _
  have hX_mean : ∫ x, X x ∂d.μ = 0 := by
    dsimp only [X]; rw [integral_div, integral_finset_sum_real (Finset.range n)
      (fun i x ↦ d.ϕ (leftShift^[i] x)) fun i _ ↦
        integrable_shift_cont d.μ (d.cont_ϕ.comp (continuous_leftShift.iterate i))]
    simp [integral_shift_iterate_eq d.hμ.2.1 d.cont_ϕ, d.hmean]
  have hX_bd : ∀ x, |X x| ≤ Real.sqrt (n : ℝ) * d.C_ϕ := fun x ↦ by
    dsimp only [X]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
    have hsum : |∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x)| ≤ (n : ℝ) * d.C_ϕ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ d.hϕ.2.1 _).trans_eq (by simp))
    refine (div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)).trans_eq ?_
    nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; field_simp [Real.sqrt_ne_zero'.mpr hn_pos]
  have h1 : ‖I_X - 1‖ ≤ t ^ 2 * (n : ℝ) * d.C_ϕ ^ 2 / 2 := by
    have hX2 := (integral_sq_le_of_abs_le (μ := d.μ) hX_cont (by positivity) hX_bd).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hn_pos.le])
    exact (@integral_cexp_I_mul_sub_one_le _ _ d.μ d.prob X hX_cont.measurable
      (integrable_shift_cont d.μ hX_cont)
      (integrable_shift_cont d.μ (hX_cont.pow 2)) hX_mean t).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX2 (sq_nonneg t))
        two_pos.le).trans_eq (by ring))
  have h2 : ‖(1 : ℂ) - E_var‖ ≤ 3 * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) := by
    set v : ℝ := t ^ 2 * asymptoticVar d.ϕ d.μ / 2
    have hv_nn : 0 ≤ v := div_nonneg (mul_nonneg (sq_nonneg t)
      (asymptoticVar_nonneg d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀)) two_pos.le
    rw [show E_var = Complex.exp ((-v : ℝ) : ℂ) by dsimp [E_var, v]; push_cast; ring_nf,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hVar :=
      asymptoticVar_le_three_mul_div_mixingScaleD d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀
    exact (abs_exp_neg_sub_one_le hv_nn).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hVar (sq_nonneg t)) two_pos.le).trans_eq
      (by dsimp [CltData.D]; ring))
  have htri : ‖I_X - E_var‖ ≤ 2 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / d.D := by
    rw [show I_X - E_var = (I_X - 1) + ((1 : ℂ) - E_var) by ring]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have htc_nn : 0 ≤ t ^ 2 * d.C_ϕ ^ 2 := by positivity
    have hA : t ^ 2 * (n : ℝ) * d.C_ϕ ^ 2 / 2 ≤ (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) := by
      rw [show t ^ 2 * (n : ℝ) * d.C_ϕ ^ 2 / 2 = (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hB : 3 * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) ≤ 3 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hAB : (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) +
        3 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / (2 * d.D) =
        2 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / d.D := by ring
    linarith [norm_add_le (I_X - 1) ((1 : ℂ) - E_var)]
  have hz₀_lt_e2 : d.z₀ < Real.exp 2 := by
    have hz := d.hz₀.2; rw [mixingUpperBoundZ0_def] at hz
    exact hz.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs_lt3 : Real.sqrt d.z₀ < 3 := ((Real.sqrt_lt_sqrt hz₀_pos.le hz₀_lt_e2).trans_eq
    (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos 1).le])).trans exp_one_lt_three
  have hn02_le2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow hn_pos.le (show (n : ℝ) ≤ (32 : ℝ) by exact_mod_cast hn32.le)
      (by norm_num)).trans_eq (by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hrpow_ge : (1 / 9 : ℝ) ≤ (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) :=
    (show (1 / 9 : ℝ) = (3 : ℝ) ^ (-(2 : ℝ)) by norm_num).trans_le
      ((Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hz₀_pos) hs_lt3.le (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le
          (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one d.hz₀.1).le (by linarith)))
  have hexp_ge1 : 1 ≤ Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) :=
    Real.one_le_exp (by have := d.Cp_nn; have := d.hθ.1; positivity)
  have hn3_ge : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hCp2 : 1 ≤ d.C_p ^ 2 := one_le_pow₀ d.hϕ_p.1
  have h1θ2_le : (1 - d.θ) ^ 2 * d.D ^ 2 ≤ d.D := by
    have : 1 - d.θ < 1 := by linarith [d.hθ.1]
    have : (1 - d.θ) ^ 2 ≤ 1 := by nlinarith
    have : d.D ^ 2 ≤ d.D := by nlinarith
    nlinarith
  have hterm3 : 2 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / d.D ≤
      64 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
        (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) ^ 2 * d.D ^ 2)) := by
    have hstep1 : (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 ≤ (n : ℝ) ^ 3 * t ^ 2 * d.C_ϕ ^ 2 := by gcongr
    have hstep2 := le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ) ^ 3 * t ^ 2 * d.C_ϕ ^ 2)
      hexp_ge1
    have hstep3 := le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ) ^ 3 * t ^ 2 * d.C_ϕ ^ 2 *
      Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹)) hCp2
    have hchain : (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 ≤
        (n : ℝ) ^ 3 * t ^ 2 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 := by
      linarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hrpow_ge (by norm_num : (0 : ℝ) ≤ 64))
      hchain (by positivity) (by positivity)
    have hnum : 2 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 ≤
        64 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) *
          d.C_p ^ 2 * (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) := by
      have : 2 * (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 ≤
          64 * (1 / 9) * ((n : ℝ) * t ^ 2 * d.C_ϕ ^ 2) := by
        nlinarith [show 0 ≤ (n : ℝ) * t ^ 2 * d.C_ϕ ^ 2 by positivity]
      linarith [show 64 * (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) *
          ((n : ℝ) ^ 3 * t ^ 2 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2) =
          64 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) *
            d.C_p ^ 2 * (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) by ring]
    exact (div_le_div_of_nonneg_right hnum hD_pos.le).trans
      ((div_le_div_of_nonneg_left
        (by positivity : 0 ≤ 64 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
          Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
          (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))))
        (by positivity) h1θ2_le).trans_eq (by ring))
  have : 0 ≤ 6856 * (|t| ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 4)) +
      6922 * (t ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * d.C_ϕ ^ 2 / d.D) +
      t ^ 2 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2) +
      55 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) +
      9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 3) := by positivity
  refine htri.trans (hterm3.trans ?_); dsimp [cltAllTErrorBound, CltData.D] at *; linarith

private noncomputable def cltBlockCount (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (1 / 5 : ℝ))
private noncomputable def cltBlockLen (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (4 / 5 : ℝ))
private noncomputable def cltBigBlock (n i : ℕ) : Finset ℕ :=
  Finset.Ico (i * cltBlockLen n) (i * cltBlockLen n + (cltBlockLen n - cltBlockCount n))
private noncomputable def cltBigIndices (n : ℕ) : Finset ℕ :=
  (Finset.range (cltBlockCount n)).biUnion (cltBigBlock n)
private noncomputable def cltSmallIndices (n : ℕ) : Finset ℕ := (Finset.range n) \ cltBigIndices n

private lemma clt_block_partition_bounds {n : ℕ} (hn32 : 32 ≤ n) :
    (cltBlockCount n : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) ∧ (cltBlockLen n : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) ∧
    Set.PairwiseDisjoint (↑(Finset.range (cltBlockCount n)) : Set ℕ) (cltBigBlock n) ∧
    cltBigIndices n ⊆ Finset.range n ∧ ((cltSmallIndices n).card : ℝ) ≤ 2 * (n : ℝ) ^ (4 / 5 : ℝ) ∧
    (∀ i ∈ Finset.range (cltBlockCount n), ∀ k ∈ cltBigBlock n i,
      k + 1 ≤ (i + 1) * cltBlockLen n ∧
      (n : ℝ) ^ (1 / 5 : ℝ) ≤ (((i + 1) * cltBlockLen n - k : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
  set m := cltBlockCount n; set L := cltBlockLen n; set b := L - m
  have hn02_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
    (show (2 : ℝ) = ((2 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num).trans_le
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hm_gt : (n : ℝ) ^ (1 / 5 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_le : (L : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hL_gt : (n : ℝ) ^ (4 / 5 : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_L : m ≤ L := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hmL_le_n : m * L ≤ n := (Nat.cast_le (α := ℝ)).mp (by
    rw [Nat.cast_mul]
    exact (mul_le_mul hm_le hL_le (Nat.cast_nonneg _)
      (Real.rpow_nonneg hn_pos.le _)).trans_eq (by rw [← Real.rpow_add hn_pos]; norm_num))
  have hrem_le : n - m * L ≤ m + L := by
    have h1 : (n : ℝ) < ((m * L + m + L + 1 : ℕ) : ℝ) := by
      push_cast; have : (n : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ), Real.rpow_nonneg hn_pos.le (4 / 5 : ℝ)]
    have := Nat.cast_lt.mp h1; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) (cltBigBlock n) := by
    intro i₁ _ i₂ _ hne; change Disjoint (cltBigBlock n i₁) (cltBigBlock n i₂)
    rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [cltBigBlock, Finset.mem_Ico] at hk₁ hk₂
    change i₁ * L ≤ k ∧ k < i₁ * L + b at hk₁; change i₂ * L ≤ k ∧ k < i₂ * L + b at hk₂
    have : b ≤ L := Nat.sub_le L m
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right L hlt; have : i₁ * L + L = (i₁ + 1) * L := by ring
      simp only [Nat.succ_eq_add_one] at *; omega
    · have := Nat.mul_le_mul_right L hgt; have : i₂ * L + L = (i₂ + 1) * L := by ring
      simp only [Nat.succ_eq_add_one] at *; omega
  have hJbig_sub : cltBigIndices n ⊆ Finset.range n := by
    intro k hk; rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hki⟩
    simp only [Finset.mem_range] at hi ⊢; simp only [cltBigBlock, Finset.mem_Ico] at hki
    change i < m at hi; change i * L ≤ k ∧ k < i * L + b at hki
    have := Nat.mul_le_mul_right L hi; have : b ≤ L := Nat.sub_le L m
    have : i * L + L = (i + 1) * L := by ring
    simp only [Nat.succ_eq_add_one] at *; omega
  have hJsmall_card_le : ((cltSmallIndices n).card : ℝ) ≤ 2 * (n : ℝ) ^ (4 / 5 : ℝ) := by
    have hcard : (cltSmallIndices n).card = m * m + (n - m * L) := by
      dsimp only [cltSmallIndices]
      rw [Finset.card_sdiff_of_subset hJbig_sub, Finset.card_range]
      dsimp only [cltBigIndices]; rw [Finset.card_biUnion hdisj]
      simp only [cltBigBlock, Nat.card_Ico, Nat.add_sub_cancel_left, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      change n - m * b = m * m + (n - m * L)
      have : m * b + m * m = m * L := by rw [← Nat.mul_add, show b + m = L by dsimp [b]; omega]
      omega
    rw [hcard]; have h1 : ((n - m * L : ℕ) : ℝ) ≤ ((m + L : ℕ) : ℝ) := Nat.cast_le.mpr hrem_le
    push_cast at h1 ⊢
    have hn02_sq : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have : (4 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by nlinarith
    have : (n : ℝ) ^ (2 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
      have : (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [Real.rpow_nonneg hn_pos.le (2 / 5 : ℝ)]
    have : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
      have : (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) *
          ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      have : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) := by nlinarith
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ)]
    have : (m : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      (mul_le_mul hm_le hm_le (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)).trans_eq hn02_sq
    linarith
  refine ⟨hm_le, hL_le, hdisj, hJbig_sub, hJsmall_card_le, fun i _ k hk ↦ ?_⟩
  simp only [cltBigBlock, Finset.mem_Ico] at hk; change i * L ≤ k ∧ k < i * L + b at hk
  have : b ≤ L := Nat.sub_le L m; have : (i + 1) * L = i * L + L := by ring
  refine ⟨by omega, ?_⟩; have h2 : ((m + 1 : ℕ) : ℝ) ≤ (((i + 1) * L - k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by dsimp [b] at hk; omega)
  push_cast at h2; linarith

private lemma clt_step12_and_small_var_le {S : Type*} [Fintype S] (d : CltData S)
    (t : ℝ) {n : ℕ} (hn32 : 32 ≤ n) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂d.μ) -
      (∫ x, Complex.exp (Complex.I * (t : ℂ) *
        (((∑ k ∈ cltBigIndices n, d.ψc k x) / Real.sqrt n : ℝ) : ℂ)) ∂d.μ)‖ +
    ‖Complex.exp (-(t : ℂ) ^ 2 *
        (((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2) -
      Complex.exp (-(t : ℂ) ^ 2 *
        (((∑ i ∈ Finset.range (cltBlockCount n),
          ∫ x, (∑ k ∈ cltBigBlock n i, d.ψc k x) ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2)‖ ≤
      (109 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by
  have : IsProbabilityMeasure d.μ := d.hμ.1; have hz₀_pos : 0 < d.z₀ := zero_lt_one.trans d.hz₀.1
  have hD_pos : 0 < d.D := mixingScaleD_pos d.hε d.hz₀
  have hCϕ_nn : 0 ≤ d.C_ϕ := zero_le_one.trans d.hϕ.1; have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
  have hcont_p := d.hϕ_p.continuous d.hθ; have hcont_ϕ := d.hϕ.continuous d.hθ
  set Bψ : ℝ := 3 * d.C_ϕ / d.D; have hBψ_nn : 0 ≤ Bψ := by positivity
  obtain ⟨_, _, hdisj, hJbig_sub, hJsmall_card_le, _⟩ := clt_block_partition_bounds hn32
  let Hn : ShiftSpace S → ℝ := fun x ↦ coboundaryH d.ϕ_p d.ϕ n (leftShift^[n] x)
  have hHn_cont := (continuous_coboundaryH hcont_p hcont_ϕ n).comp (continuous_leftShift.iterate n)
  let X : ShiftSpace S → ℝ := fun x ↦ (∑ k ∈ cltBigIndices n, d.ψc k x) / Real.sqrt n
  let Y : ShiftSpace S → ℝ := fun x ↦ (Hn x + ∑ k ∈ cltSmallIndices n, d.ψc k x) / Real.sqrt n
  have hX_cont : Continuous X :=
    (continuous_finset_sum' _ _ fun k _ ↦ d.continuous_ψc k).div_const _
  have hY_cont : Continuous Y :=
    (hHn_cont.add (continuous_finset_sum' _ _ fun k _ ↦ d.continuous_ψc k)).div_const _
  have hXY_eq : ∀ x, X x + Y x = (∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x)) / Real.sqrt n :=
    fun x ↦ by
      dsimp only [X, Y, Hn, CltData.ψc, cltSmallIndices]
      rw [← add_div, add_comm (coboundaryH d.ϕ_p d.ϕ n (leftShift^[n] x)), ← add_assoc,
        add_comm (∑ k ∈ cltBigIndices n, _), Finset.sum_sdiff hJbig_sub,
        sum_revMartingaleDiff_comp_eq]; ring
  have hY_mean : ∫ x, Y x ∂d.μ = 0 := by
    have hX_mean : ∫ x, X x ∂d.μ = 0 := by
      dsimp only [X]; rw [integral_div, integral_finset_sum_real (cltBigIndices n) _
        fun k _ ↦ integrable_shift_cont d.μ (d.continuous_ψc k)]; simp [d.integral_ψc_eq_zero]
    have hXY_mean : ∫ x, (X x + Y x) ∂d.μ = 0 := by
      simp_rw [hXY_eq]; rw [integral_div, integral_finset_sum_real (Finset.range n)
        (fun i x ↦ d.ϕ (leftShift^[i] x)) fun i _ ↦
          integrable_shift_cont d.μ (hcont_ϕ.comp (continuous_leftShift.iterate i))]
      simp [integral_shift_iterate_eq d.hμ.2.1 hcont_ϕ, d.hmean]
    rw [integral_add (integrable_shift_cont d.μ hX_cont) (integrable_shift_cont d.μ hY_cont),
      hX_mean, zero_add] at hXY_mean; exact hXY_mean
  have hX2_le : ∫ x, X x ^ 2 ∂d.μ ≤ (3 * d.C_ϕ / d.D) ^ 2 := by
    dsimp only [X]; simp_rw [div_pow]; rw [integral_div, Real.sq_sqrt hn_pos.le]
    have hcard_le : ((cltBigIndices n).card : ℝ) ≤ (n : ℝ) := by
      have hc := Finset.card_le_card hJbig_sub; rw [Finset.card_range] at hc
      exact Nat.cast_le.mpr hc
    refine (div_le_div_of_nonneg_right ((integral_finset_sum_revMartingaleDiff_sq_le hcont_p d.hnorm
      d.hμ hcont_ϕ (cltBigIndices n) hBψ_nn fun k _ x ↦
        abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k x).trans
      (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg Bψ))) hn_pos.le).trans_eq ?_
    dsimp [Bψ]; field_simp [hn_pos.ne']
  have hn10_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hn10_pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hn45_pos : 0 < (n : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hden_sq : (n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 * d.D ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg d.D)
  have hn_eq : (n : ℝ) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 * (n : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
  have hY2_le : ∫ x, Y x ^ 2 ∂d.μ ≤ (7 * d.C_ϕ / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D)) ^ 2 := by
    dsimp only [Y]; simp_rw [div_pow]; rw [integral_div, Real.sq_sqrt hn_pos.le]
    have hS_cont := continuous_finset_sum' (cltSmallIndices n) _ fun k _ ↦ d.continuous_ψc k
    have hH2 : ∫ x, Hn x ^ 2 ∂d.μ ≤ (d.C_ϕ / d.D) ^ 2 :=
      integral_sq_le_of_abs_le hHn_cont (by positivity) fun x ↦
        (abs_coboundaryH_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ n _).trans
          (div_le_div_of_nonneg_right (mul_le_of_le_one_right hCϕ_nn
            (Real.rpow_lt_one_of_one_lt_of_neg d.hz₀.1 (by norm_num)).le) hD_pos.le)
    have hSsmall : ∫ x, (∑ k ∈ cltSmallIndices n, d.ψc k x) ^ 2 ∂d.μ ≤
        2 * (n : ℝ) ^ (4 / 5 : ℝ) * (3 * d.C_ϕ / d.D) ^ 2 :=
      (integral_finset_sum_revMartingaleDiff_sq_le hcont_p d.hnorm d.hμ hcont_ϕ (cltSmallIndices n)
        hBψ_nn fun k _ x ↦
          abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k x).trans
        (mul_le_mul_of_nonneg_right hJsmall_card_le (sq_nonneg Bψ))
    have hint_num : ∫ x, (Hn x + ∑ k ∈ cltSmallIndices n, d.ψc k x) ^ 2 ∂d.μ ≤
        2 * (d.C_ϕ / d.D) ^ 2 + 2 * (2 * (n : ℝ) ^ (4 / 5 : ℝ) * (3 * d.C_ϕ / d.D) ^ 2) := by
      have hH_int : Integrable (fun x ↦ Hn x ^ 2) d.μ := integrable_shift_cont d.μ (hHn_cont.pow 2)
      have hS_int : Integrable (fun x ↦ (∑ k ∈ cltSmallIndices n, d.ψc k x) ^ 2) d.μ :=
        integrable_shift_cont d.μ (hS_cont.pow 2)
      refine (integral_mono (integrable_shift_cont d.μ ((hHn_cont.add hS_cont).pow 2))
        ((hH_int.const_mul 2).add (hS_int.const_mul 2)) fun x ↦ by
          dsimp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply]
          have := sq_nonneg (Hn x - ∑ k ∈ cltSmallIndices n, d.ψc k x); linarith).trans ?_
      dsimp only [Pi.add_apply]
      rw [integral_add (hH_int.const_mul 2) (hS_int.const_mul 2),
        integral_const_mul, integral_const_mul]; linarith
    have : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hnum_le :
        2 * (d.C_ϕ / d.D) ^ 2 + 2 * (2 * (n : ℝ) ^ (4 / 5 : ℝ) * (3 * d.C_ϕ / d.D) ^ 2) ≤
        49 * (n : ℝ) ^ (4 / 5 : ℝ) * (d.C_ϕ / d.D) ^ 2 := by
      have hsq9 : (3 * d.C_ϕ / d.D) ^ 2 = 9 * (d.C_ϕ / d.D) ^ 2 := by ring
      rw [hsq9]
      have h1 : 2 * (d.C_ϕ / d.D) ^ 2 ≤ 2 * (n : ℝ) ^ (4 / 5 : ℝ) * (d.C_ϕ / d.D) ^ 2 := by
        nlinarith [sq_nonneg (d.C_ϕ / d.D)]
      have hpos_term : 0 ≤ (n : ℝ) ^ (4 / 5 : ℝ) * (d.C_ϕ / d.D) ^ 2 := by positivity
      linarith
    refine (div_le_div_of_nonneg_right (hint_num.trans hnum_le) hn_pos.le).trans_eq ?_
    nth_rw 2 [hn_eq]
    rw [mul_comm (((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2), div_mul_eq_div_div,
      show 49 * (n : ℝ) ^ (4 / 5 : ℝ) * (d.C_ϕ / d.D) ^ 2 / (n : ℝ) ^ (4 / 5 : ℝ) =
        49 * (d.C_ϕ / d.D) ^ 2 by
        rw [mul_comm (49 : ℝ), mul_assoc, mul_div_cancel_left₀ _ hn45_pos.ne'] ]
    rw [show (d.C_ϕ / d.D) ^ 2 = d.C_ϕ ^ 2 / d.D ^ 2 by ring, mul_pow, mul_pow]
    field_simp [hn10_pos.ne', hD_pos.ne']; ring
  have hchar : ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) ∂d.μ) -
      (∫ x, Complex.exp (Complex.I * (t : ℂ) * (X x : ℂ)) ∂d.μ)‖ ≤
      (91 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by
    have hcs := integral_cexp_I_mul_add_sub_le hX_cont.measurable hY_cont.measurable
      (integrable_shift_cont d.μ hY_cont) (integrable_shift_cont d.μ (hX_cont.pow 2))
      (integrable_shift_cont d.μ (hY_cont.pow 2))
      (integrable_shift_cont d.μ (hX_cont.abs.mul hY_cont.abs)) hY_mean t
    have h1 : t ^ 2 * Real.sqrt (∫ x, X x ^ 2 ∂d.μ) * Real.sqrt (∫ x, Y x ^ 2 ∂d.μ) ≤
        21 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by
      have hsq : Real.sqrt (∫ x, X x ^ 2 ∂d.μ) * Real.sqrt (∫ x, Y x ^ 2 ∂d.μ) ≤
          (3 * d.C_ϕ / d.D) * (7 * d.C_ϕ / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D)) :=
        mul_le_mul ((Real.sqrt_le_sqrt hX2_le).trans_eq (Real.sqrt_sq (by positivity)))
          ((Real.sqrt_le_sqrt hY2_le).trans_eq (Real.sqrt_sq (by positivity)))
          (Real.sqrt_nonneg _) (by positivity)
      calc t ^ 2 * Real.sqrt (∫ x, X x ^ 2 ∂d.μ) * Real.sqrt (∫ x, Y x ^ 2 ∂d.μ)
          = t ^ 2 * (Real.sqrt (∫ x, X x ^ 2 ∂d.μ) * Real.sqrt (∫ x, Y x ^ 2 ∂d.μ)) := by ring
        _ ≤ t ^ 2 * ((3 * d.C_ϕ / d.D) * (7 * d.C_ϕ / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D))) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
        _ = 21 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by ring
    have h2 : t ^ 2 * (∫ x, Y x ^ 2 ∂d.μ) / 2 ≤
        (49 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY2_le (sq_nonneg t)) two_pos.le).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq).trans_eq' (by ring))
    have h91_eq :
        21 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) +
        (49 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) =
        (91 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by ring
    linarith
  have hvar : ‖Complex.exp (-(t : ℂ) ^ 2 *
      (((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2) -
      Complex.exp (-(t : ℂ) ^ 2 *
        (((∑ i ∈ Finset.range (cltBlockCount n),
          ∫ x, (∑ k ∈ cltBigBlock n i, d.ψc k x) ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2)‖ ≤
      9 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by
    have hJbig_var : ∑ i ∈ Finset.range (cltBlockCount n),
        ∫ x, (∑ k ∈ cltBigBlock n i, d.ψc k x) ^ 2 ∂d.μ =
        ∑ k ∈ cltBigIndices n, ∫ x, d.ψc k x ^ 2 ∂d.μ := by
      dsimp only [cltBigIndices]
      rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun i _ ↦
        integral_finset_sum_revMartingaleDiff_sq hcont_p d.hnorm d.hμ hcont_ϕ (cltBigBlock n i)
    set v₁ : ℝ := t ^ 2 * ((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ)) / 2
    set v₂ : ℝ := t ^ 2 * ((∑ i ∈ Finset.range (cltBlockCount n),
      ∫ x, (∑ k ∈ cltBigBlock n i, d.ψc k x) ^ 2 ∂d.μ) / (n : ℝ)) / 2
    have hv_diff : v₁ - v₂ =
        t ^ 2 * (∑ k ∈ cltSmallIndices n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (2 * (n : ℝ)) := by
      dsimp only [v₁, v₂, cltSmallIndices]
      rw [hJbig_var, ← Finset.sum_sdiff hJbig_sub]; field_simp [hn_pos.ne']; ring
    rw [show -(t : ℂ) ^ 2 *
          (((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2 =
          ((-v₁ : ℝ) : ℂ) by dsimp [v₁]; push_cast; ring,
      show -(t : ℂ) ^ 2 * (((∑ i ∈ Finset.range (cltBlockCount n),
          ∫ x, (∑ k ∈ cltBigBlock n i, d.ψc k x) ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2 =
          ((-v₂ : ℝ) : ℂ) by dsimp [v₂]; push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hv_diff_nn : 0 ≤ v₁ - v₂ := by
      rw [hv_diff]; exact div_nonneg (mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    refine (abs_exp_neg_sub_exp_neg_le
      (div_nonneg (mul_nonneg (sq_nonneg t) (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) hn_pos.le)) two_pos.le)
      (div_nonneg (mul_nonneg (sq_nonneg t) (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) hn_pos.le)) two_pos.le)).trans ?_
    rw [abs_of_nonneg hv_diff_nn, hv_diff]
    dsimp only [CltData.ψc]
    rw [← integral_finset_sum_revMartingaleDiff_sq hcont_p d.hnorm d.hμ hcont_ϕ]
    have h45 : (n : ℝ) ^ (4 / 5 : ℝ) / (n : ℝ) = 1 / ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := by
      conv_lhs => rhs; rw [hn_eq]
      rw [mul_comm (((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2), div_mul_eq_div_div, div_self hn45_pos.ne']
    calc t ^ 2 * (∫ x, (∑ k ∈ cltSmallIndices n, d.ψc k x) ^ 2 ∂d.μ) / (2 * (n : ℝ))
        ≤ t ^ 2 * (2 * (n : ℝ) ^ (4 / 5 : ℝ) * (3 * d.C_ϕ / d.D) ^ 2) / (2 * (n : ℝ)) := by
          gcongr
          exact (integral_finset_sum_revMartingaleDiff_sq_le hcont_p d.hnorm d.hμ hcont_ϕ
            (cltSmallIndices n) hBψ_nn fun k _ x ↦
              abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k x).trans
            (mul_le_mul_of_nonneg_right hJsmall_card_le (sq_nonneg Bψ))
      _ = 9 * t ^ 2 * d.C_ϕ ^ 2 * ((n : ℝ) ^ (4 / 5 : ℝ) / (n : ℝ)) / d.D ^ 2 := by ring
      _ = 9 * t ^ 2 * d.C_ϕ ^ 2 * (1 / ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2) / d.D ^ 2 := by rw [h45]
      _ = 9 * t ^ 2 * d.C_ϕ ^ 2 / (((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 * d.D ^ 2) := by ring
      _ ≤ 9 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
  have hint_eq :
      (∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂d.μ) =
      (∫ x, Complex.exp (Complex.I * (t : ℂ) * ((X x + Y x : ℝ) : ℂ)) ∂d.μ) := by
    congr 1; ext x; congr 2; rw [← Complex.ofReal_div, ← hXY_eq x]
  rw [hint_eq]
  have h109_eq :
      (91 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) +
      9 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) =
      (109 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) := by ring
  linarith

private noncomputable def cltBlockSum {S : Type*} [Fintype S] (d : CltData S) (n i : ℕ)
    (x : ShiftSpace S) : ℝ :=
  ∑ k ∈ cltBigBlock n i, d.ψc k x

private noncomputable def cltBlockVar {S : Type*} [Fintype S] (d : CltData S) (t : ℝ)
    (n i : ℕ) : ℝ :=
  t ^ 2 * (∫ x, cltBlockSum d n i x ^ 2 ∂d.μ) / (2 * (n : ℝ))

private noncomputable def cltTelescope {S : Type*} [Fintype S] (d : CltData S) (t : ℝ)
    (n r : ℕ) : ℂ :=
  (Real.exp (-∑ j ∈ Finset.range r, cltBlockVar d t n j) : ℂ) *
    ∫ x, Complex.exp (Complex.I * (t : ℂ) *
      (((∑ j ∈ Finset.Ico r (cltBlockCount n), cltBlockSum d n j x) /
        Real.sqrt n : ℝ) : ℂ)) ∂d.μ

private lemma clt_telescoping_step_le {S : Type*} [Fintype S] (d : CltData S)
    (t : ℝ) {n : ℕ} (hn32 : 32 ≤ n) {i : ℕ} (hi : i ∈ Finset.range (cltBlockCount n)) :
    ‖cltTelescope d t n i - cltTelescope d t n (i + 1)‖ ≤
      9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 3) +
      11 * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4) +
      12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 * Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
        (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) * d.D ^ 2) := by
  have : IsProbabilityMeasure d.μ := d.hμ.1; have hz₀_pos : 0 < d.z₀ := zero_lt_one.trans d.hz₀.1
  have hD_pos : 0 < d.D := mixingScaleD_pos d.hε d.hz₀
  have h1θ_pos : 0 < 1 - d.θ := sub_pos.mpr d.hθ.2; have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
  have hcont_p := d.hϕ_p.continuous d.hθ; have hcont_ϕ := d.hϕ.continuous d.hθ
  have hCϕ_nn : 0 ≤ d.C_ϕ := zero_le_one.trans d.hϕ.1
  have hCp_nn : 0 ≤ d.C_p := zero_le_one.trans d.hϕ_p.1
  set Bψ : ℝ := 3 * d.C_ϕ / d.D; have hBψ_nn : 0 ≤ Bψ := by positivity
  obtain ⟨_, hL_le, _, hJbig_sub, _, hblk_idx⟩ := clt_block_partition_bounds hn32
  have hXblk_cont : ∀ j, Continuous (cltBlockSum d n j) := fun j ↦
    continuous_finset_sum' _ _ fun k _ ↦ d.continuous_ψc k
  let Z : ShiftSpace S → ℂ := fun x ↦ Complex.exp (Complex.I * (t : ℂ) *
    (((∑ j ∈ Finset.Ico (i + 1) (cltBlockCount n), cltBlockSum d n j x) /
      Real.sqrt n : ℝ) : ℂ))
  have hZ_norm : ∀ x, ‖Z x‖ = 1 := fun x ↦ by
    dsimp only [Z]; simp [Complex.norm_exp, Complex.mul_re]
  have hZ_cont : Continuous Z := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp
      ((continuous_finset_sum' _ _ fun j _ ↦ hXblk_cont j).div_const _)))
  have hZ_int : Integrable Z d.μ := integrable_shift_complex d.μ hZ_cont
  have hZ_sum_meas : StronglyMeasurable[revFiltration S ((i + 1) * cltBlockLen n)]
      (fun x ↦ ∑ j ∈ Finset.Ico (i + 1) (cltBlockCount n), cltBlockSum d n j x) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        stronglyMeasurable_revMartingaleDiff_comp hcont_p hcont_ϕ
          ((Nat.mul_le_mul_right (cltBlockLen n) (Finset.mem_Ico.mp hj).1).trans
            (Finset.mem_Ico.mp hk).1)
  have hZ_meas : StronglyMeasurable[revFiltration S ((i + 1) * cltBlockLen n)] Z :=
    (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal)).comp_stronglyMeasurable
      (by simpa [div_eq_mul_inv] using hZ_sum_meas.mul_const ((Real.sqrt n)⁻¹))
  have hpref_le1 : |Real.exp (-∑ j ∈ Finset.range i, cltBlockVar d t n j)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦
      show 0 ≤ cltBlockVar d t n j from
        div_nonneg (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity))
  have hsplit_tel : cltTelescope d t n i - cltTelescope d t n (i + 1) =
      (Real.exp (-∑ j ∈ Finset.range i, cltBlockVar d t n j) : ℂ) *
        ∫ x, (Complex.exp (Complex.I * (t : ℂ) *
          ((cltBlockSum d n i x / Real.sqrt n : ℝ) : ℂ)) -
          (Real.exp (-cltBlockVar d t n i) : ℂ)) * Z x ∂d.μ := by
    dsimp only [cltTelescope]
    rw [Finset.sum_range_succ, neg_add, Real.exp_add, Complex.ofReal_mul, mul_assoc, ← mul_sub,
      ← integral_const_mul, ← integral_sub (integrable_cexp_I_mul d.μ
        ((continuous_finset_sum' _ _ fun j _ ↦ hXblk_cont j).div_const _).measurable t)
        (hZ_int.const_mul _)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Z]
    rw [Finset.sum_eq_sum_Ico_succ_bot (Finset.mem_range.mp hi) (fun j ↦ cltBlockSum d n j x),
      add_div, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  rw [hsplit_tel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right hpref_le1 (norm_nonneg _)).trans ?_; rw [one_mul]
  let Uᵢ : ShiftSpace S → ℝ := fun x ↦ cltBlockSum d n i x / Real.sqrt n
  let Δᵢ : ShiftSpace S → ℝ := fun x ↦ cltBlockSum d n i x ^ 2 - ∫ z, cltBlockSum d n i z ^ 2 ∂d.μ
  have hΔ_cont : Continuous Δᵢ := ((hXblk_cont i).pow 2).sub continuous_const
  let R₁ : ShiftSpace S → ℂ := fun x ↦ (Complex.exp (Complex.I * (t : ℂ) * (Uᵢ x : ℂ)) -
    (1 + Complex.I * (t : ℂ) * (Uᵢ x : ℂ) - (((t * Uᵢ x) ^ 2 / 2 : ℝ) : ℂ))) * Z x
  let R₂ : ShiftSpace S → ℂ := fun x ↦
    (Complex.I * (t : ℂ) / Real.sqrt n) * ((cltBlockSum d n i x : ℂ) * Z x)
  let R₃ : ShiftSpace S → ℂ := fun x ↦ ((-(t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)) * ((Δᵢ x : ℂ) * Z x)
  let R₄ : ShiftSpace S → ℂ := fun x ↦
    (((1 - cltBlockVar d t n i - Real.exp (-cltBlockVar d t n i) : ℝ)) : ℂ) * Z x
  have hR₁_int : Integrable R₁ d.μ := integrable_shift_complex d.μ
    (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((hXblk_cont i).div_const _)))).sub
      ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
        ((hXblk_cont i).div_const _)))).sub (Complex.continuous_ofReal.comp
        (((continuous_const.mul ((hXblk_cont i).div_const _)).pow 2).div_const 2)))).mul hZ_cont)
  have hR₂_int : Integrable R₂ d.μ := integrable_shift_complex d.μ
    (continuous_const.mul ((Complex.continuous_ofReal.comp (hXblk_cont i)).mul hZ_cont))
  have hR₃_int : Integrable R₃ d.μ := integrable_shift_complex d.μ
    (continuous_const.mul ((Complex.continuous_ofReal.comp hΔ_cont).mul hZ_cont))
  have hR₄_int : Integrable R₄ d.μ := hZ_int.const_mul _
  simp_rw [show ∀ x, (Complex.exp (Complex.I * (t : ℂ) *
      ((cltBlockSum d n i x / Real.sqrt n : ℝ) : ℂ)) -
      (Real.exp (-cltBlockVar d t n i) : ℂ)) * Z x = (R₁ + R₂ + R₃ + R₄) x from fun x ↦ by
    simp only [Pi.add_apply]
    dsimp only [R₁, R₂, R₃, R₄, Uᵢ, Δᵢ, cltBlockVar]
    have heq : (((t * (cltBlockSum d n i x / Real.sqrt n)) ^ 2 / 2 : ℝ) : ℂ) -
        (((t ^ 2 * (∫ z, cltBlockSum d n i z ^ 2 ∂d.μ) / (2 * (n : ℝ)) : ℝ)) : ℂ) =
        ((t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ) *
          (((cltBlockSum d n i x ^ 2 - ∫ z, cltBlockSum d n i z ^ 2 ∂d.μ : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]; congr 1
      rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
    push_cast at heq ⊢; linear_combination -heq * Z x]
  have hint_sum : ∫ x, (R₁ + R₂ + R₃ + R₄) x ∂d.μ =
      (∫ x, R₁ x ∂d.μ) + (∫ x, R₂ x ∂d.μ) + (∫ x, R₃ x ∂d.μ) + (∫ x, R₄ x ∂d.μ) :=
    (integral_add ((hR₁_int.add hR₂_int).add hR₃_int) hR₄_int).trans
      (congrArg₂ (· + ·) ((integral_add (hR₁_int.add hR₂_int) hR₃_int).trans
        (congrArg₂ (· + ·) (integral_add hR₁_int hR₂_int) rfl)) rfl)
  rw [hint_sum]
  have hX_ce0 : d.μ[cltBlockSum d n i | revFiltration S ((i + 1) * cltBlockLen n)] =ᵐ[d.μ] 0 := by
    have hterm : ∀ k ∈ cltBigBlock n i,
        d.μ[d.ψc k | revFiltration S ((i + 1) * cltBlockLen n)] =ᵐ[d.μ] 0 := fun k hk ↦
      ((condExp_condExp_of_le (antitone_revFiltration S (hblk_idx i hi k hk).1)
        (revFiltration_le S (k + 1))).symm.trans (condExp_congr_ae
          (condExp_revMartingaleDiff_comp_eq_zero hcont_p d.hnorm d.hμ hcont_ϕ k))).trans
        (EventuallyEq.of_eq condExp_zero)
    have hce_sum : d.μ[fun x ↦ ∑ k ∈ cltBigBlock n i, d.ψc k x |
        revFiltration S ((i + 1) * cltBlockLen n)] =ᵐ[d.μ]
        ∑ k ∈ cltBigBlock n i, d.μ[d.ψc k | revFiltration S ((i + 1) * cltBlockLen n)] := by
      classical
      induction (cltBigBlock n i) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq condExp_zero
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hadd := condExp_add (integrable_shift_cont d.μ (d.continuous_ψc a))
          (integrable_shift_cont d.μ (continuous_finset_sum' s _ fun k _ ↦ d.continuous_ψc k))
          (revFiltration S ((i + 1) * cltBlockLen n))
        filter_upwards [hadd, ih] with x hx1 hx2
        change d.μ[d.ψc a + fun y ↦ ∑ k ∈ s, d.ψc k y |
          revFiltration S ((i + 1) * cltBlockLen n)] x =
          (d.μ[d.ψc a | revFiltration S ((i + 1) * cltBlockLen n)] +
            ∑ k ∈ s, d.μ[d.ψc k | revFiltration S ((i + 1) * cltBlockLen n)]) x
        rw [hx1, Pi.add_apply, Pi.add_apply, hx2]
    filter_upwards [hce_sum, ae_finset_sum_eq_zero (cltBigBlock n i) _ hterm] with x h1 h2
    change d.μ[fun y ↦ ∑ k ∈ cltBigBlock n i, d.ψc k y |
      revFiltration S ((i + 1) * cltBlockLen n)] x = 0
    rw [h1, Finset.sum_apply, h2, Pi.zero_apply]
  have hR₂_zero : ∫ x, R₂ x ∂d.μ = 0 := by
    dsimp only [R₂]; rw [integral_const_mul, integral_real_mul_complex_zero_of_condExp_eq_zero
      (revFiltration_le S ((i + 1) * cltBlockLen n))
      (integrable_shift_cont d.μ (hXblk_cont i)) hZ_meas (fun x ↦ (hZ_norm x).le) hX_ce0, mul_zero]
  set b := cltBlockLen n - cltBlockCount n; have hb_le : (b : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) :=
    (Nat.cast_le.mpr (Nat.sub_le (cltBlockLen n) (cltBlockCount n))).trans hL_le
  have hR₁_bound :
      ‖∫ x, R₁ x ∂d.μ‖ ≤ 9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 3) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hR₁_int.norm
      ((integrable_shift_cont d.μ ((hXblk_cont i).abs.pow 3)).const_mul
        (|t| ^ 3 / (6 * (n : ℝ) ^ (3 / 2 : ℝ)))) fun x ↦ ?_).trans ?_)
    · dsimp only [R₁, Uᵢ]
      rw [norm_mul, hZ_norm x, mul_one,
        show Complex.I * (t : ℂ) * ((cltBlockSum d n i x / Real.sqrt n : ℝ) : ℂ) =
          Complex.I * ((t * (cltBlockSum d n i x / Real.sqrt n) : ℝ) : ℂ) by push_cast; ring,
        show (((t * (cltBlockSum d n i x / Real.sqrt n)) ^ 2 / 2 : ℝ) : ℂ) =
          (((t * (cltBlockSum d n i x / Real.sqrt n)) ^ 2 : ℝ) : ℂ) / 2 by
          rw [Complex.ofReal_div]; norm_num]
      refine (norm_cexp_I_mul_sub_quadratic_le _).trans_eq ?_
      rw [Pi.pow_apply, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos), mul_pow, div_pow,
        show Real.sqrt n ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]; ring
    · rw [integral_const_mul]
      have hb32 : (b : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (6 / 5 : ℝ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hn_pos.le]; norm_num)
      have hn310_pos : 0 < (n : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hn65_pos : 0 < (n : ℝ) ^ (6 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      exact (mul_le_mul_of_nonneg_left ((integral_Ico_revMartingaleDiff_abs_pow_three_le hcont_p
        d.hnorm d.hμ hcont_ϕ (i * cltBlockLen n) b hBψ_nn fun k _ x ↦
          abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb32 two_pos.le) (by positivity)))
        (by positivity)).trans_eq (by
          dsimp [Bψ]
          rw [show (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (6 / 5 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) by
            rw [← Real.rpow_add hn_pos]; norm_num]
          field_simp [hn65_pos.ne', hn310_pos.ne', hD_pos.ne']; ring)
  have hR₄_pt : ∀ x, ‖R₄ x‖ ≤ cltBlockVar d t n i ^ 2 / 2 := fun x ↦ by
    dsimp only [R₄]
    rw [norm_mul, hZ_norm x, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact abs_exp_neg_sub_linear_le (div_nonneg (mul_nonneg (sq_nonneg t)
      (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity))
  have hR₄_bound :
      ‖∫ x, R₄ x ∂d.μ‖ ≤ 11 * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4) := by
    refine (norm_integral_le_integral_norm _).trans
      (((integral_mono hR₄_int.norm (integrable_const _) hR₄_pt).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])).trans ?_)
    have hXblk2 : ∫ x, cltBlockSum d n i x ^ 2 ∂d.μ ≤ (n : ℝ) ^ (4 / 5 : ℝ) * Bψ ^ 2 := by
      have h1 := integral_finset_sum_revMartingaleDiff_sq_le hcont_p d.hnorm d.hμ hcont_ϕ
        (cltBigBlock n i) hBψ_nn fun k _ x ↦
          abs_revMartingaleDiff_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean d.hε d.hz₀ k x
      have hcard : ((cltBigBlock n i).card : ℝ) = (b : ℝ) := by simp [cltBigBlock, b]
      rw [hcard] at h1; exact h1.trans (mul_le_mul_of_nonneg_right hb_le (sq_nonneg Bψ))
    have hn15_pos : 0 < (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hn45_pos : 0 < (n : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hv_le : cltBlockVar d t n i ≤
        9 * t ^ 2 * d.C_ϕ ^ 2 / (2 * (n : ℝ) ^ (1 / 5 : ℝ) * d.D ^ 2) := by
      dsimp [cltBlockVar]; exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXblk2
        (sq_nonneg t)) (by positivity)).trans_eq (by
          dsimp [Bψ]; nth_rw 2 [show (n : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) by
            rw [← Real.rpow_add hn_pos]; norm_num]
          field_simp [hn15_pos.ne', hn45_pos.ne', hD_pos.ne']; ring)
    have hn10_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hden : (n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4 ≤ (n : ℝ) ^ (4 / 10 : ℝ) * d.D ^ 4 := by
      rw [show (n : ℝ) ^ (4 / 10 : ℝ) = (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) by
        rw [← Real.rpow_add hn_pos]; norm_num]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (Real.rpow_nonneg hn_pos.le _) hn10_ge1) (by positivity)
    have hv_nn : 0 ≤ cltBlockVar d t n i :=
      div_nonneg (mul_nonneg (sq_nonneg t) (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    calc cltBlockVar d t n i ^ 2 / 2
        ≤ (9 * t ^ 2 * d.C_ϕ ^ 2 / (2 * (n : ℝ) ^ (1 / 5 : ℝ) * d.D ^ 2)) ^ 2 / 2 := by gcongr
      _ = (81 / 8 : ℝ) * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (4 / 10 : ℝ) * d.D ^ 4) := by
          simp only [div_pow, mul_pow, show ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 10 : ℝ) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]; ring
      _ ≤ (81 / 8 : ℝ) * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ 11 * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4) := by gcongr; norm_num
  set K3 : ℝ := 12 * (n : ℝ) * d.C_ϕ ^ 2 * Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
    (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) * d.D ^ 2)
  have hR₃_bound : ‖∫ x, R₃ x ∂d.μ‖ ≤ t ^ 2 * (n : ℝ) * K3 := by
    rw [show (∫ x, R₃ x ∂d.μ) = ((-(t ^ 2 / (2 * (n : ℝ)) : ℝ) : ℂ)) * ∫ x, (Δᵢ x : ℂ) * Z x ∂d.μ by
      rw [← integral_const_mul], norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hce_int_le :
        ∫ x, |d.μ[Δᵢ | revFiltration S ((i + 1) * cltBlockLen n)] x| ∂d.μ ≤ 2 * (n : ℝ) * K3 := by
      dsimp only [Δᵢ, cltBlockSum, CltData.ψc]
      rw [integral_congr_ae ((condExp_block_sq_sub_ae_eq hcont_p d.hnorm d.hμ hcont_ϕ
        (cltBigBlock n i) (m₁ := (i + 1) * cltBlockLen n)
        fun k hk ↦ (hblk_idx i hi k hk).1).mono fun x hx ↦ congrArg abs hx)]
      have habs_int_le : ∀ s : Finset ℕ,
          Integrable (fun x ↦ |∑ k ∈ s, d.μ[fun y ↦ d.ψc k y ^ 2 - ∫ z, d.ψc k z ^ 2 ∂d.μ |
            revFiltration S ((i + 1) * cltBlockLen n)] x|) d.μ ∧
          ∫ x, |∑ k ∈ s, d.μ[fun y ↦ d.ψc k y ^ 2 - ∫ z, d.ψc k z ^ 2 ∂d.μ |
            revFiltration S ((i + 1) * cltBlockLen n)] x| ∂d.μ ≤
          ∑ k ∈ s, ∫ x, |d.μ[fun y ↦ d.ψc k y ^ 2 - ∫ z, d.ψc k z ^ 2 ∂d.μ |
            revFiltration S ((i + 1) * cltBlockLen n)] x| ∂d.μ := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have ha_int : Integrable (fun x ↦ |d.μ[fun y ↦ d.ψc a y ^ 2 - ∫ z, d.ψc a z ^ 2 ∂d.μ |
              revFiltration S ((i + 1) * cltBlockLen n)] x|) d.μ := integrable_condExp.abs
          have hsum_int : Integrable (fun x ↦ |∑ k ∈ s, d.μ[fun y ↦ d.ψc k y ^ 2 -
              ∫ z, d.ψc k z ^ 2 ∂d.μ | revFiltration S ((i + 1) * cltBlockLen n)] x|) d.μ := ih.1
          have hsum_plain : Integrable (fun x ↦ ∑ k ∈ s, d.μ[fun y ↦ d.ψc k y ^ 2 -
              ∫ z, d.ψc k z ^ 2 ∂d.μ | revFiltration S ((i + 1) * cltBlockLen n)] x) d.μ := by
            clear ha_int a ha ih hsum_int; induction s using Finset.induction_on with
            | empty => simp
            | insert b s' hb ihs =>
              simp_rw [Finset.sum_insert hb]; exact integrable_condExp.add ihs
          have htri_int : Integrable (fun x ↦ |d.μ[fun y ↦ d.ψc a y ^ 2 -
              ∫ z, d.ψc a z ^ 2 ∂d.μ | revFiltration S ((i + 1) * cltBlockLen n)] x +
              ∑ k ∈ s, d.μ[fun y ↦ d.ψc k y ^ 2 - ∫ z, d.ψc k z ^ 2 ∂d.μ |
              revFiltration S ((i + 1) * cltBlockLen n)] x|) d.μ :=
            (integrable_condExp.add hsum_plain).abs
          refine ⟨htri_int, (integral_mono htri_int (ha_int.add hsum_int)
            fun x ↦ abs_add_le _ _).trans ?_⟩
          simp only [Pi.add_apply]; rw [integral_add ha_int hsum_int]; exact add_le_add le_rfl ih.2
      dsimp only [CltData.ψc] at habs_int_le
      simp_rw [Finset.sum_apply]
      refine (habs_int_le (cltBigBlock n i)).2.trans ?_
      have hterm_k : ∀ k ∈ cltBigBlock n i,
          ∫ x, |d.μ[fun y ↦ d.ψc k y ^ 2 - ∫ z, d.ψc k z ^ 2 ∂d.μ |
            revFiltration S ((i + 1) * cltBlockLen n)] x| ∂d.μ ≤ 2 * K3 := fun k hk ↦ by
        have hk_sub := hJbig_sub (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩)
        obtain ⟨hkm, hdist_ge⟩ := hblk_idx i hi k hk
        have h2K3 : 2 * K3 =
            6 * (4 * (n : ℝ)) * d.C_ϕ ^ 2 * Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
              (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
              ((1 - d.θ) * mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 2) := by
          dsimp [K3, CltData.D]; ring
        rw [h2K3]
        refine (integral_abs_condExp_revMartingaleDiff_sq_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ d.hmean
          d.hε d.hz₀ (Nat.le_of_succ_le hkm)).trans
          (div_le_div_of_nonneg_right ?_ (by positivity))
        have hk43 : 4 * (k : ℝ) + 3 ≤ 4 * (n : ℝ) := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk_sub)
          push_cast at hk1; linarith
        have hrpow_le : (Real.sqrt d.z₀) ^ (-(((i + 1) * cltBlockLen n - k : ℕ) : ℝ)) ≤
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le
            (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one d.hz₀.1).le (by linarith)
        have hb0 : 0 ≤ 6 * (4 * (n : ℝ)) * d.C_ϕ ^ 2 *
            Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk43 (show (0 : ℝ) ≤ 6 by norm_num))
            (sq_nonneg d.C_ϕ)) (Real.exp_pos (d.C_p * d.θ * (1 - d.θ)⁻¹)).le) hCp_nn) hrpow_le
          (Real.rpow_nonneg (Real.sqrt_nonneg d.z₀) _) hb0
      have hcard_le : ((cltBigBlock n i).card : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr ((Finset.card_le_card (fun k hk ↦
          hJbig_sub (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩))).trans_eq (Finset.card_range n))
      exact ((Finset.sum_le_sum hterm_k).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard_le (show 0 ≤ 2 * K3 by positivity)).trans_eq (by ring))
    have : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc t ^ 2 / (2 * (n : ℝ)) * ‖∫ x, (Δᵢ x : ℂ) * Z x ∂d.μ‖
        ≤ t ^ 2 / (2 * (n : ℝ)) *
            (2 * ∫ x, |d.μ[Δᵢ | revFiltration S ((i + 1) * cltBlockLen n)] x| ∂d.μ) :=
          mul_le_mul_of_nonneg_left (norm_integral_real_mul_complex_le
            (revFiltration_le S ((i + 1) * cltBlockLen n)) (integrable_shift_cont d.μ hΔ_cont)
            hZ_meas (fun x ↦ (hZ_norm x).le)) (by positivity)
      _ ≤ t ^ 2 / (2 * (n : ℝ)) * (2 * (2 * (n : ℝ) * K3)) := by gcongr
      _ = t ^ 2 * (2 * (n : ℝ)) * K3 / (n : ℝ) := by ring
      _ ≤ t ^ 2 * (n : ℝ) ^ 2 * K3 / (n : ℝ) := by gcongr
      _ = t ^ 2 * (n : ℝ) * K3 := by field_simp [hn_pos.ne']
  have htri4 : ‖(∫ x, R₁ x ∂d.μ) + (∫ x, R₂ x ∂d.μ) + (∫ x, R₃ x ∂d.μ) + (∫ x, R₄ x ∂d.μ)‖ ≤
      ‖∫ x, R₁ x ∂d.μ‖ + ‖∫ x, R₃ x ∂d.μ‖ + ‖∫ x, R₄ x ∂d.μ‖ := by
    rw [hR₂_zero, add_zero]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq (by ring)
  have hK3_eq : t ^ 2 * (n : ℝ) * K3 = 12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
      Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
      (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) * d.D ^ 2) := by dsimp [K3]; ring
  linarith

private lemma clt_characteristic_error_large_n_le {S : Type*} [Fintype S] (d : CltData S)
    (t : ℝ) {n : ℕ} (hn32 : 32 ≤ n) :
    ‖cltCharDiff d.ϕ d.μ t n‖ ≤ cltAllTErrorBound d.θ d.C_p d.C_ϕ d.ε d.z₀ t n := by
  have : IsProbabilityMeasure d.μ := d.hμ.1; have hz₀_pos : 0 < d.z₀ := zero_lt_one.trans d.hz₀.1
  have hD_pos : 0 < d.D := mixingScaleD_pos d.hε d.hz₀
  have h1θ_pos : 0 < 1 - d.θ := sub_pos.mpr d.hθ.2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
  have hcont_p := d.hϕ_p.continuous d.hθ; have hcont_ϕ := d.hϕ.continuous d.hθ
  have hCϕ_nn : 0 ≤ d.C_ϕ := zero_le_one.trans d.hϕ.1
  have hCp_nn : 0 ≤ d.C_p := zero_le_one.trans d.hϕ_p.1
  set K4 : ℝ := |t| ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 4)
  set K2 : ℝ := t ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * d.C_ϕ ^ 2 / d.D
  set K3' : ℝ := t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 * Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) *
    d.C_p ^ 2 * (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) ^ 2 * d.D ^ 2)
  obtain ⟨hm_le, _, hdisj, _, _, _⟩ := clt_block_partition_bounds hn32
  have htel0 : cltTelescope d t n 0 = ∫ x, Complex.exp (Complex.I * (t : ℂ) *
      (((∑ k ∈ cltBigIndices n, d.ψc k x) / Real.sqrt n : ℝ) : ℂ)) ∂d.μ := by
    dsimp only [cltTelescope, cltBlockSum, cltBigIndices]
    simp [Nat.Ico_zero_eq_range, Finset.sum_biUnion hdisj]
  have htelm : cltTelescope d t n (cltBlockCount n) = Complex.exp (-(t : ℂ) ^ 2 *
      (((∑ i ∈ Finset.range (cltBlockCount n),
        ∫ x, cltBlockSum d n i x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2) := by
    dsimp only [cltTelescope]; simp only [Finset.Ico_self, Finset.sum_empty, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const, probReal_univ, one_smul,
      mul_one, Complex.ofReal_exp]; congr 1; dsimp [cltBlockVar]
    rw [← Finset.sum_div, ← Finset.mul_sum]; push_cast; ring
  have htel_diff : ‖cltTelescope d t n 0 - cltTelescope d t n (cltBlockCount n)‖ ≤
      9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 3) + 11 * K4 + 12 * K3' := by
    have hsum_tel : cltTelescope d t n 0 - cltTelescope d t n (cltBlockCount n) =
        ∑ i ∈ Finset.range (cltBlockCount n),
          (cltTelescope d t n i - cltTelescope d t n (i + 1)) := by
      induction cltBlockCount n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hsum_tel]; refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
      clt_telescoping_step_le d t hn32 hi).trans_eq
        (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl))).trans ?_
    have hm_le_n : (cltBlockCount n : ℝ) ≤ (n : ℝ) := hm_le.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _))
    have hn02_pos : 0 < (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hn10_pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hp310 : (n : ℝ) ^ (3 / 10 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hterm_a : (cltBlockCount n : ℝ) *
        (9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 3)) ≤
        9 * |t| ^ 3 * d.C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 3) :=
      (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq
        (by rw [hp310]; field_simp [hn02_pos.ne', hn10_pos.ne', hD_pos.ne'])
    have hterm_b : (cltBlockCount n : ℝ) *
        (11 * t ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (3 / 10 : ℝ) * d.D ^ 4)) ≤ 11 * K4 := by
      have ht4 : t ^ 4 = |t| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      refine (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq ?_
      dsimp [K4]; rw [hp310, ht4]; field_simp [hn02_pos.ne', hn10_pos.ne', hD_pos.ne']
    have hθ_pos : 0 < d.θ := d.hθ.1
    have hexp_le :
        Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) ≤ Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ d.C_p * d.θ * (1 - d.θ)⁻¹ := by positivity
      linarith
    have hCp_le : d.C_p ≤ d.C_p ^ 2 := by nlinarith [d.hϕ_p.1]
    have hden_le : (1 - d.θ) ^ 2 * d.D ^ 2 ≤ (1 - d.θ) * d.D ^ 2 := by
      have : (1 - d.θ) ^ 2 ≤ 1 - d.θ := by nlinarith
      nlinarith
    have hterm_c : (cltBlockCount n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
          Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
          (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) * d.D ^ 2)) ≤ 12 * K3' := by
      dsimp [K3']
      have hnum : (cltBlockCount n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
            Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) ≤
          12 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
            Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) := by
        calc (cltBlockCount n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
              Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
              (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))))
            ≤ (n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
              Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
              (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) := by gcongr
          _ = 12 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
              Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
              (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ)))) := by ring
      calc (cltBlockCount n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
            Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) * d.D ^ 2))
          = ((cltBlockCount n : ℝ) * (12 * t ^ 2 * (n : ℝ) ^ 2 * d.C_ϕ ^ 2 *
            Real.exp (d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))))) / ((1 - d.θ) * d.D ^ 2) := by ring
        _ ≤ (12 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
            Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))))) / ((1 - d.θ) * d.D ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (12 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
            Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))))) / ((1 - d.θ) ^ 2 * d.D ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = 12 * (t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
            Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
            (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) / ((1 - d.θ) ^ 2 * d.D ^ 2)) := by ring
    rw [mul_add, mul_add]; linarith
  have hstep12 := clt_step12_and_small_var_le d t hn32; have hstep5 : ‖Complex.exp (-(t : ℂ) ^ 2 *
      (((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2) -
      Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar d.ϕ d.μ : ℂ) / 2)‖ ≤
      t ^ 2 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2) +
      (1 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) + K2 := by
    have hmean_ψ : ∀ k, ∫ x, d.ψc k x ^ 2 ∂d.μ =
        ∫ x, revMartingaleDiff d.ϕ_p d.ϕ k x ^ 2 ∂d.μ := fun k ↦
      integral_shift_iterate_eq d.hμ.2.1 ((continuous_revMartingaleDiff hcont_p hcont_ϕ k).pow 2) k
    set a₁ : ℝ := (∑ k ∈ Finset.range n, ∫ x, revMartingaleDiff d.ϕ_p d.ϕ k x ^ 2 ∂d.μ) / (n : ℝ)
    set a₂ : ℝ := asymptoticVar d.ϕ d.μ; rw [show -(t : ℂ) ^ 2 * (((∑ k ∈ Finset.range n,
          ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2 =
        ((-(t ^ 2 * a₁ / 2) : ℝ) : ℂ) by dsimp [a₁]; simp_rw [hmean_ψ]; push_cast; ring,
      show -(t : ℂ) ^ 2 * (asymptoticVar d.ϕ d.μ : ℂ) / 2 =
        ((-(t ^ 2 * a₂ / 2) : ℝ) : ℂ) by dsimp [a₂]; push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hbd4 := abs_revMartingaleDiff_sq_div_sub_asymptoticVar_le d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ
      d.hmean d.hε d.hz₀ (by omega : 1 ≤ n)
    have hn10_le_n : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
    have hhalf_le :
        (1 / 2 : ℝ) * (t ^ 2 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2)) ≤
        (1 / 2 : ℝ) * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * d.D ^ 2) :=
      (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg d.hz₀.1 (by norm_num)).le)
        (by positivity) (mul_le_mul_of_nonneg_right hn10_le_n (sq_nonneg d.D)))
        (by norm_num)).trans_eq (by ring)
    refine (abs_exp_neg_sub_exp_neg_le
      (div_nonneg (mul_nonneg (sq_nonneg t) (div_nonneg (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) hn_pos.le)) two_pos.le)
      (div_nonneg (mul_nonneg (sq_nonneg t) (asymptoticVar_nonneg d.hθ d.hnorm d.hϕ_p d.hμ d.hϕ
        d.hmean d.hε d.hz₀)) two_pos.le)).trans ?_
    rw [show |t ^ 2 * a₁ / 2 - t ^ 2 * a₂ / 2| = t ^ 2 * |a₁ - a₂| / 2 by
      rw [show t ^ 2 * a₁ / 2 - t ^ 2 * a₂ / 2 = (t ^ 2 / 2) * (a₁ - a₂) by ring, abs_mul,
        abs_of_nonneg (by positivity)]; ring]
    calc t ^ 2 * |a₁ - a₂| / 2
        ≤ t ^ 2 * (3 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2) +
            2 * d.C_ϕ ^ 2 * (d.z₀ ^ (-(1 / 2 : ℝ))) ^ n / d.D) / 2 := by gcongr; exact hbd4
      _ = t ^ 2 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2) +
          (1 / 2 : ℝ) * (t ^ 2 * d.C_ϕ ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * d.D ^ 2)) + K2 := by
          dsimp [K2]
          rw [← Real.rpow_natCast (d.z₀ ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul hz₀_pos.le]; ring
      _ ≤ _ := by linarith
  set I_birk : ℂ := ∫ x, Complex.exp (Complex.I * (t : ℂ) *
    ((∑ i ∈ Finset.range n, d.ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂d.μ
  set E_psi : ℂ := Complex.exp (-(t : ℂ) ^ 2 *
    (((∑ k ∈ Finset.range n, ∫ x, d.ψc k x ^ 2 ∂d.μ) / (n : ℝ) : ℝ) : ℂ) / 2)
  set E_var : ℂ := Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar d.ϕ d.μ : ℂ) / 2)
  have htri_all : ‖cltCharDiff d.ϕ d.μ t n‖ ≤ (‖I_birk - cltTelescope d t n 0‖ +
      ‖E_psi - cltTelescope d t n (cltBlockCount n)‖) +
      ‖cltTelescope d t n 0 - cltTelescope d t n (cltBlockCount n)‖ +
      ‖E_psi - E_var‖ := by
    change ‖I_birk - E_var‖ ≤ _; rw [show I_birk - E_var = ((I_birk - cltTelescope d t n 0) -
        (E_psi - cltTelescope d t n (cltBlockCount n))) +
        (cltTelescope d t n 0 - cltTelescope d t n (cltBlockCount n)) +
        (E_psi - E_var) by ring]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  rw [htel0, htelm] at htri_all htel_diff
  dsimp only [cltBlockSum] at htri_all htel_diff
  dsimp only [cltAllTErrorBound, CltData.D, K4, K2, K3'] at hstep12 htel_diff hstep5 ⊢
  have hK4_nn : 0 ≤ |t| ^ 4 * d.C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) *
      mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 4) := by positivity
  have hK2_nn : 0 ≤ t ^ 2 * d.z₀ ^ (-(1 / 2 : ℝ) * (n : ℝ)) * d.C_ϕ ^ 2 /
      mixingScaleD d.θ d.C_p d.ε d.z₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t)
      (Real.rpow_nonneg hz₀_pos.le _)) (sq_nonneg d.C_ϕ)) hD_pos.le
  have hK3'_nn : 0 ≤ t ^ 2 * (n : ℝ) ^ 3 * d.C_ϕ ^ 2 *
      Real.exp (2 * d.C_p * d.θ * (1 - d.θ)⁻¹) * d.C_p ^ 2 *
      (Real.sqrt d.z₀) ^ (-((n : ℝ) ^ (1 / 5 : ℝ))) /
      ((1 - d.θ) ^ 2 * mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 2) := by positivity
  have h55_eq :
      109 / 2 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 2) +
      1 / 2 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 2) =
      55 * t ^ 2 * d.C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD d.θ d.C_p d.ε d.z₀ ^ 2) := by
    ring
  linarith

/-- Unconditional quantitative CLT characteristic-function error bound valid for all
$t \in \mathbb{R}$ and all $n \ge 1$. -/
theorem clt_characteristic_error_all_t_le {S : Type*} [Fintype S] {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ i ∈ Finset.range n, ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂μ) -
      Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar ϕ μ : ℂ) / 2)‖ ≤
      cltAllTErrorBound θ C_p C_ϕ ε z₀ t n := by
  let d : CltData S := ⟨hθ, hnorm, hϕ_p, hμ, hϕ, hmean, hε, hz₀⟩
  change ‖cltCharDiff d.ϕ d.μ t n‖ ≤ _
  by_cases hn32 : n < 32
  · exact clt_characteristic_error_small_n_le d t hn hn32
  · exact clt_characteristic_error_large_n_le d t (by omega)

private lemma clt_t_pow_dom {θ C_p C_ϕ ε z₀ t : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hCϕ : 1 ≤ C_ϕ) (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (ht : 1 ≤ |t|) :
    t ^ 2 ≤ |t| ^ 4 ∧ |t| ^ 3 ≤ |t| ^ 4 ∧ C_ϕ ^ 2 ≤ C_ϕ ^ 4 ∧ C_ϕ ^ 3 ≤ C_ϕ ^ 4 ∧
      mixingScaleD θ C_p ε z₀ ^ 4 ≤ mixingScaleD θ C_p ε z₀ ^ 2 ∧
      mixingScaleD θ C_p ε z₀ ^ 4 ≤ mixingScaleD θ C_p ε z₀ ^ 3 := by
  have hD_pos := mixingScaleD_pos hε hz₀; have hD_lt1 := mixingScaleD_lt_one hθ hCp hε hz₀
  set D := mixingScaleD θ C_p ε z₀
  have h1t : |t| ≤ |t| ^ 2 := by nlinarith [abs_nonneg t]
  have h1C : C_ϕ ≤ C_ϕ ^ 2 := by nlinarith
  have hD2 : D ^ 2 ≤ D := by nlinarith
  have hD3 : D ^ 3 ≤ D ^ 2 := by nlinarith
  have hD4 : D ^ 4 ≤ D ^ 3 := by nlinarith
  refine ⟨by rw [← sq_abs]; nlinarith [sq_nonneg |t|], by nlinarith [sq_nonneg |t|],
    by nlinarith [sq_nonneg C_ϕ], by nlinarith [sq_nonneg C_ϕ],
    hD4.trans hD3, hD4⟩

private lemma clt_absorb_small_t_terms {θ C_p C_ϕ ε z₀ t : ℝ} {n : ℕ}
    (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) (hCϕ : 1 ≤ C_ϕ)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (ht : 1 ≤ |t|) (hn : 1 ≤ n) :
    55 * t ^ 2 * C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 2) +
      9 * |t| ^ 3 * C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 3) ≤
      64 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4)) := by
  have hD_pos := mixingScaleD_pos hε hz₀
  have hn10_pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  obtain ⟨ht2, ht3, hC2, hC3, hD2, hD3⟩ := clt_t_pow_dom hθ hCp hCϕ hε hz₀ ht
  set D := mixingScaleD θ C_p ε z₀
  have hnum1 : t ^ 2 * C_ϕ ^ 2 ≤ |t| ^ 4 * C_ϕ ^ 4 :=
    mul_le_mul ht2 hC2 (sq_nonneg C_ϕ) (by positivity)
  have hnum2 : |t| ^ 3 * C_ϕ ^ 3 ≤ |t| ^ 4 * C_ϕ ^ 4 :=
    mul_le_mul ht3 hC3 (by positivity) (by positivity)
  have h1_num : 55 * t ^ 2 * C_ϕ ^ 2 ≤ 55 * (|t| ^ 4 * C_ϕ ^ 4) := by
    nlinarith [hnum1]
  have h2_num : 9 * |t| ^ 3 * C_ϕ ^ 3 ≤ 9 * (|t| ^ 4 * C_ϕ ^ 4) := by
    nlinarith [hnum2]
  have h1 : 55 * t ^ 2 * C_ϕ ^ 2 / ((n : ℝ) ^ (1 / 10 : ℝ) * D ^ 2) ≤
      55 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * D ^ 4)) :=
    (div_le_div₀ (by positivity) h1_num (by positivity)
      (mul_le_mul_of_nonneg_left hD2 hn10_pos.le)).trans_eq (by ring)
  have h2 : 9 * |t| ^ 3 * C_ϕ ^ 3 / ((n : ℝ) ^ (1 / 10 : ℝ) * D ^ 3) ≤
      9 * (|t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * D ^ 4)) :=
    (div_le_div₀ (by positivity) h2_num (by positivity)
      (mul_le_mul_of_nonneg_left hD3 hn10_pos.le)).trans_eq (by ring)
  linarith

/-- Quantitative CLT characteristic-function error bound retaining the line-379 variance-convergence
term $\frac{t^2 C_\phi^2 z_0^{-1/2}}{n D^2}$ for all $|t| \ge 1$ and $n \ge 1$. -/
theorem clt_characteristic_error_full_le {S : Type*} [Fintype S] {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ i ∈ Finset.range n, ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂μ) -
      Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar ϕ μ : ℂ) / 2)‖ ≤
      cltFullErrorBound θ C_p C_ϕ ε z₀ t n := by
  have habs := clt_absorb_small_t_terms hθ hϕ_p.1 hϕ.1 hε hz₀ ht hn
  have hD_pos := mixingScaleD_pos hε hz₀
  have hCϕ_nn : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  have hn10_pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hK4_nn : 0 ≤ |t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * mixingScaleD θ C_p ε z₀ ^ 4) := by
    positivity
  refine (clt_characteristic_error_all_t_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ t hn).trans ?_
  dsimp [cltAllTErrorBound, cltFullErrorBound] at habs ⊢
  linarith

/-- Quantitative Central Limit Theorem (Theorem `\label{clt}`, lines 253–255):
for all $t \in \mathbb{R}$ with $|t| \ge 1$ and all $n \ge 1$,
$$\Big|\mathbb{E}\exp\Big(it \frac{\sum_{0 \le i \le n-1}\phi\circ \sigma^i}{\sqrt{n}}\Big) -
\exp\Big(-\frac{t^2\Sigma^2}{2}\Big)\Big| \le C_{t,n}.$$ -/
theorem clt_characteristic_error_le {S : Type*} [Fintype S] {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ) (hmean : ∫ z, ϕ z ∂μ = 0)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε))
    {t : ℝ} (ht : 1 ≤ |t|) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x, Complex.exp (Complex.I * (t : ℂ) *
        ((∑ i ∈ Finset.range n, ϕ (leftShift^[i] x) : ℝ) / Real.sqrt n)) ∂μ) -
      Complex.exp (-(t : ℂ) ^ 2 * (asymptoticVar ϕ μ : ℂ) / 2)‖ ≤
      cltErrorBound θ C_p C_ϕ ε z₀ t n := by
  have hD_pos := mixingScaleD_pos hε hz₀; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn10_pos : 0 < (n : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  obtain ⟨ht2, _, hC2, _, hD2, _⟩ := clt_t_pow_dom hθ hϕ_p.1 hϕ.1 hε hz₀ ht
  set D := mixingScaleD θ C_p ε z₀; have hn10_le_n : (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)).trans_eq
      (Real.rpow_one _)
  have hextra : t ^ 2 * C_ϕ ^ 2 * z₀ ^ (-(1 / 2 : ℝ)) / ((n : ℝ) * D ^ 2) ≤
      |t| ^ 4 * C_ϕ ^ 4 / ((n : ℝ) ^ (1 / 10 : ℝ) * D ^ 4) :=
    div_le_div₀ (by positivity) ((mul_le_of_le_one_right (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hz₀.1 (by norm_num)).le).trans
      (mul_le_mul ht2 hC2 (sq_nonneg C_ϕ) (by positivity))) (by positivity)
      (mul_le_mul hn10_le_n hD2 (pow_nonneg hD_pos.le 4) hn_pos.le)
  refine (clt_characteristic_error_full_le hθ hnorm hϕ_p hμ hϕ hmean hε hz₀ ht hn).trans ?_
  dsimp [cltFullErrorBound, cltErrorBound, D] at hextra ⊢
  simp only [mul_add]
  linarith

end MainTheorem

end Papers.arxiv_2306_15057

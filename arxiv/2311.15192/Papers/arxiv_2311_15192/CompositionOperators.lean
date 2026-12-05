module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Complex
   symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$",
   arXiv:2311.15192, https://arxiv.org/abs/2311.15192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Operators
public import Papers.arxiv_2311_15192.DerivativeCharacterization
public import Papers.arxiv_2311_15192.MultiplicationOperator

/-!
# Hilbert–Schmidt and Complex Symmetric Composition Operators on $\mathcal{H}^2_2(\mathbb{D})$

Formalizes Definition 4.1, Theorem 4.1, and Theorem 4.2 of Molla Basir Ahamed and Taimur Rahman,
*Complex symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$*
(`arXiv:2311.15192`, `main.tex`, Section 4, lines 268–327):

1. **Hilbert–Schmidt criterion for composition operators (Theorem 4.1)**: if $\phi \in
   \mathcal{H}^2_2(\mathbb{D})$ satisfies $\|\phi\|_\infty < 1$, then $C_\phi$ is a bounded
   Hilbert–Schmidt operator on $\mathcal{H}^2_2(\mathbb{D})$ (`h22CompOpOfSupLtOne`,
   `thm_4_1_isHilbertSchmidt`), proved via the second-derivative $H^2$/$A^2$ norm estimate on
   $\phi^n$.
2. **Complex symmetry characterization for composition operators (Theorem 4.2)**: a holomorphic
   self-map $\phi : \mathbb{D} \to \mathbb{D}$ induces a bounded composition operator $C_\phi$ on
   $\mathcal{H}^2_2(\mathbb{D})$ that is complex symmetric with conjugation $\mathcal{J}$
   (`h22SchwarzConj`) if and only if $\phi(z) = a z$ with $a = \phi'(0) \in \overline{\mathbb{D}}$
   (`thm_4_2_forward`, `thm_4_2_converse`).

## Main declarations

* `Papers.arxiv_2311_15192.h22Pow`, `Papers.arxiv_2311_15192.norm_sq_h22Pow_le`,
  `Papers.arxiv_2311_15192.h22CompOpOfSupLtOne`,
  `Papers.arxiv_2311_15192.h22CompOpOfSupLtOne_apply_of_mem`,
  `Papers.arxiv_2311_15192.thm_4_1_isHilbertSchmidt`.
* `Papers.arxiv_2311_15192.thm_4_2_forward`, `Papers.arxiv_2311_15192.h22DilationCompOp`,
  `Papers.arxiv_2311_15192.thm_4_2_converse`.

## Source correspondence

* `main.tex` (Section 4, lines 268–327):
  - Definition (lines 275–277): `ContinuousLinearMap.IsHilbertSchmidt` and
    `Complex.WeightedHardySpace.isHilbertSchmidt_iff_summable_inv_mul_norm_sq`.
  - Theorem 4.1 (lines 280–298): `norm_sq_h22Pow_le`, `h22CompOpOfSupLtOne`,
    `thm_4_1_isHilbertSchmidt`.
  - Theorem 4.2 (lines 300–327): `thm_4_2_forward`, `h22DilationCompOp`,
    `thm_4_2_converse`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric PaperLib Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2311_15192

/-! ### 1. Hilbert–Schmidt Composition Operators (Theorem 4.1) -/

section HilbertSchmidtComposition

/-- Analytic powers $\phi^n$ in `H22Space` defined inductively via `h22Mul`. -/
def h22Pow (φ : H22Space) : ℕ → H22Space
  | 0 => h22Monomial 0
  | n + 1 => h22Mul φ (h22Pow φ n)

/-- Pointwise evaluation of `h22Pow φ n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22Pow_apply_of_mem (φ : H22Space) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : h22Pow φ n z = (φ z) ^ n := by
  induction n with
  | zero => simp [h22Pow, hz]
  | succ n ih => simp [h22Pow, ih, pow_succ']

private lemma sum_range_inv_add_two_sq_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 2)⁻¹ ^ 2 ≤ 1 := by
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hterm : ∀ k ∈ Finset.range N, ((k : ℝ) + 2)⁻¹ ^ 2 ≤ g k - g (k + 1) := fun k _ ↦ by
    dsimp only [g]; push_cast
    set u : ℝ := (k : ℝ) + 1
    have hu : 0 < u := by dsimp [u]; positivity
    have hu1 : 0 < u + 1 := by linarith
    rw [show (k : ℝ) + 2 = u + 1 by dsimp [u]; ring,
      show (k : ℝ) + 1 + 1 = u + 1 by dsimp [u], ← sub_nonneg,
      show u⁻¹ - (u + 1)⁻¹ - (u + 1)⁻¹ ^ 2 =
        1 / (u * (u + 1) ^ 2) by field_simp [hu.ne', hu1.ne']; ring]
    positivity
  have htele : ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N :=
    Finset.sum_range_sub' g N
  have hg0 : g 0 = 1 := by dsimp [g]; norm_num
  have hgN : 0 ≤ g N := by dsimp [g]; positivity
  linarith [(Finset.sum_le_sum hterm).trans_eq htele]

private lemma norm_deriv_le_norm_of_h22 (φ : H22Space) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv φ z‖ ≤ ‖φ‖ := by
  have hderiv_ser : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * φ.coeff (k + 1) * z ^ k)
      (deriv φ z) := by
    have h1 := ((Complex.WeightedHardySpace.diskHardyTwoEquiv
      (derivToDiskHardyTwo φ)).hasSum_coeff_mul_pow hz)
    rw [Complex.WeightedHardySpace.diskHardyTwoEquiv_apply,
      derivToDiskHardyTwo_apply_of_mem φ hz] at h1
    refine h1.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [coeff_derivToDiskHardyTwo φ k]
  have habs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ := by
    have hb_sum : Summable fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine ((((summable_nat_add_iff 1).mpr φ.summable_norm_sq_mul).add hb_sum).div_const
      2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    let a : ℝ := ‖φ.coeff (k + 1)‖ * Real.sqrt (h22Weight (k + 1))
    let b : ℝ := ((k : ℝ) + 1) / Real.sqrt (h22Weight (k + 1))
    have hsqrt : Real.sqrt (h22Weight (k + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (h22Weight_pos (k + 1))).ne'
    have hprod : ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ = a * b := by
      dsimp only [a, b]; field_simp [hsqrt]
    have hamgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith [sq_nonneg (a - b)]
    have ha_sq : a ^ 2 = ‖φ.coeff (k + 1)‖ ^ 2 * h22Weight (k + 1) := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (h22Weight_nonneg (k + 1))]
    have hb_sq : b ^ 2 ≤ 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      dsimp only [b]
      rw [div_pow, Real.sq_sqrt (h22Weight_nonneg (k + 1)), h22Weight_def]
      push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring, div_div_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h12 : (k : ℝ) + 1 ≤ (k : ℝ) + 3 := by linarith
      have h23 : (k : ℝ) + 2 ≤ (k : ℝ) + 3 := by linarith
      calc
        ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ 2
            = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 3 := by ring
        _ ≤ ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 3) ^ 3 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h12 2)
              (pow_le_pow_left₀ (by positivity) h23 3) (by positivity) (by positivity)
        _ = ((k : ℝ) + 3) ^ 5 := by ring
    linarith
  have hterm_le : ∀ k : ℕ,
      ‖((k : ℂ) + 1) * φ.coeff (k + 1) * z ^ k‖ ≤
        ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ := fun k ↦ by
    rw [norm_mul, norm_mul, norm_pow,
      show ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 by
        rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity)]]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
  have hnorm_le : ‖deriv φ z‖ ≤ ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ := by
    rw [← hderiv_ser.tsum_eq]
    calc
      ‖∑' k : ℕ, ((k : ℂ) + 1) * φ.coeff (k + 1) * z ^ k‖
          ≤ ∑' k : ℕ, ‖((k : ℂ) + 1) * φ.coeff (k + 1) * z ^ k‖ :=
            norm_tsum_le_tsum_norm <| habs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ :=
            (habs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum hterm_le habs
  have hfin : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖) ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro N
    let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / Real.sqrt (h22Weight (k + 1))
    let v : ℕ → ℝ := fun k ↦ ‖φ.coeff (k + 1)‖ * Real.sqrt (h22Weight (k + 1))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v
    have huv : ∑ k ∈ Finset.range N, u k * v k =
        ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u, v]
      have hsqrt : Real.sqrt (h22Weight (k + 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (h22Weight_pos (k + 1))).ne'
      field_simp [hsqrt]
    have hu_sq : ∑ k ∈ Finset.range N, u k ^ 2 ≤ 1 := by
      have hterm_u : ∀ k ∈ Finset.range N, u k ^ 2 ≤ ((k : ℝ) + 2)⁻¹ ^ 2 := fun k _ ↦ by
        dsimp only [u]
        rw [div_pow, Real.sq_sqrt (h22Weight_nonneg (k + 1)), h22Weight_def]
        push_cast
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
          show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring, div_div_eq_mul_div,
          div_le_iff₀ (by positivity)]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hpow : ((k : ℝ) + 2) ^ 5 ≤ ((k : ℝ) + 3) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
        have hcube : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 3 := by
          have h2 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc
            ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)
                ≤ ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = ((k : ℝ) + 2) ^ 3 := by ring
        calc
          ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)
              ≤ ((k : ℝ) + 2) ^ 3 := hcube
          _ = ((k : ℝ) + 2)⁻¹ ^ 2 * ((k : ℝ) + 2) ^ 5 := by
              field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]
          _ ≤ ((k : ℝ) + 2)⁻¹ ^ 2 * ((k : ℝ) + 3) ^ 5 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      exact (Finset.sum_le_sum hterm_u).trans (sum_range_inv_add_two_sq_le_one N)
    have hv_sq : ∑ k ∈ Finset.range N, v k ^ 2 ≤ ‖φ‖ ^ 2 := by
      have hv_eq : ∑ k ∈ Finset.range N, v k ^ 2 =
          ∑ k ∈ Finset.range N, ‖φ.coeff (k + 1)‖ ^ 2 * h22Weight (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [v]; rw [mul_pow, Real.sq_sqrt (h22Weight_nonneg (k + 1))]
      rw [hv_eq, Complex.WeightedHardySpace.norm_sq_eq_tsum,
        φ.summable_norm_sq_mul.tsum_eq_zero_add]
      have htail := ((summable_nat_add_iff 1).mpr φ.summable_norm_sq_mul).sum_le_tsum
        (Finset.range N) fun k _ ↦ mul_nonneg (sq_nonneg _) (h22Weight_nonneg (k + 1))
      linarith [mul_nonneg (sq_nonneg ‖φ.coeff 0‖) (h22Weight_nonneg 0)]
    rw [← huv]
    calc
      (∑ k ∈ Finset.range N, u k * v k) ^ 2
          ≤ (∑ k ∈ Finset.range N, u k ^ 2) * ∑ k ∈ Finset.range N, v k ^ 2 := hcs
      _ ≤ 1 * ‖φ‖ ^ 2 :=
          mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
      _ = ‖φ‖ ^ 2 := one_mul _
  have htsum_sq : (∑' k : ℕ, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖) ^ 2 ≤ ‖φ‖ ^ 2 := by
    have htend : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖) ^ 2)
        atTop (𝓝 ((∑' k : ℕ, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp habs.tendsto_sum_tsum_nat
    exact le_of_tendsto htend (Eventually.of_forall hfin)
  have htsum_le : ∑' k : ℕ, ((k : ℝ) + 1) * ‖φ.coeff (k + 1)‖ ≤ ‖φ‖ :=
    (sq_le_sq₀ (tsum_nonneg fun _ ↦ by positivity) (norm_nonneg φ)).mp htsum_sq
  exact hnorm_le.trans htsum_le

private lemma integrable_circle_norm_rpow (h : Complex.DiskHardySpace 2)
    (r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}) :
    Integrable
      (fun θ : AddCircle (1 : ℝ) ↦ ‖h ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ))
      PolydiscHardyCore.unitCircleMeasure := by
  have hmaps : ∀ θ : AddCircle (1 : ℝ),
      (r.1 : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact r.2.2
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      h ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)) :=
    h.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmaps
  exact (hcont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma norm_sq_le_of_pointwise_le_hardy {f g : Complex.DiskHardySpace 2} {A : ℝ}
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ A * ‖g z‖) :
    ‖f‖ ^ 2 ≤ A ^ 2 * ‖g‖ ^ 2 := by
  have : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩
  rw [← Real.rpow_two ‖f‖, Complex.DiskHardySpace.norm_rpow_eq_iSup]
  refine ciSup_le fun r ↦ ?_
  have hr_ball : ∀ θ : AddCircle (1 : ℝ),
      (r.1 : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact r.2.2
  have hmean : Complex.DiskHardySpace.radialMean 2 f r.1 ≤
      A ^ 2 * Complex.DiskHardySpace.radialMean 2 g r.1 := by
    rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def,
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((integrable_circle_norm_rpow g r).const_mul (A ^ 2))
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hpt := hfg _ (hr_ball θ)
    simp only [Real.rpow_two]
    calc
      ‖f ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2
          ≤ (A * ‖g ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = A ^ 2 * ‖g ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 := by ring
  have hg_le : Complex.DiskHardySpace.radialMean 2 g r.1 ≤ ‖g‖ ^ 2 := by
    simpa [Real.rpow_two] using g.radialMean_le_norm_rpow r.2
  exact hmean.trans (mul_le_mul_of_nonneg_left hg_le (sq_nonneg A))

private lemma norm_sq_le_of_pointwise_le_bergman {f g : Complex.DiskBergmanSpace 2} {A : ℝ}
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ A * ‖g z‖) :
    ‖f‖ ^ 2 ≤ A ^ 2 * ‖g‖ ^ 2 := by
  rw [← Real.rpow_two ‖f‖, ← Real.rpow_two ‖g‖,
    Complex.DiskBergmanSpace.norm_rpow_eq_integral,
    Complex.DiskBergmanSpace.norm_rpow_eq_integral, ← integral_const_mul]
  refine integral_mono_ae f.integrable_norm_rpow (g.integrable_norm_rpow.const_mul (A ^ 2)) ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  simp only [Real.rpow_two]
  calc
    ‖f z‖ ^ 2 ≤ (A * ‖g z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfg z hz) 2
    _ = A ^ 2 * ‖g z‖ ^ 2 := by ring

private lemma deriv_h22Pow_eq (φ : H22Space) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (h22Pow φ n) z = (n : ℂ) * (φ z) ^ (n - 1) * deriv φ z := by
  have hev : (h22Pow φ n : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ (φ w) ^ n :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ h22Pow_apply_of_mem φ n hw
  have hφd : DifferentiableAt ℂ φ z :=
    φ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [hev.deriv_eq, deriv_fun_pow hφd n]

private lemma iteratedDeriv_two_h22Pow_eq (φ : H22Space) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (h22Pow φ n) z =
      (n : ℂ) * ((n : ℂ) - 1) * (φ z) ^ (n - 2) * (deriv φ z) ^ 2 +
        (n : ℂ) * (φ z) ^ (n - 1) * iteratedDeriv 2 φ z := by
  rcases n with _ | _ | k
  · have hev : (h22Pow φ 0 : ℂ → ℂ) =ᶠ[𝓝 z] fun _ : ℂ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by simp [hw]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev.deriv.deriv_eq]
    simp
  · have hev : (h22Pow φ 1 : ℂ → ℂ) =ᶠ[𝓝 z] (φ : ℂ → ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by simp [hw]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev.deriv.deriv_eq]
    simp [iteratedDeriv_succ]
  · have hev : deriv (h22Pow φ (k + 2)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ ((k + 2 : ℕ) : ℂ) * (φ w) ^ (k + 1) * deriv φ w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        simpa using deriv_h22Pow_eq φ (k + 2) hw
    have hφd : DifferentiableAt ℂ φ z :=
      φ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdφd : DifferentiableAt ℂ (deriv φ) z :=
      (φ.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev.deriv_eq]
    have hmul :
        HasDerivAt (fun w : ℂ ↦ (((k + 2 : ℕ) : ℂ) * (φ w) ^ (k + 1)) * deriv φ w)
          ((((k + 2 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) * (φ z) ^ k * deriv φ z)) * deriv φ z +
            (((k + 2 : ℕ) : ℂ) * (φ z) ^ (k + 1)) * deriv (deriv φ) z) z :=
      ((hφd.hasDerivAt.pow (k + 1)).const_mul ((k + 2 : ℕ) : ℂ)).mul hdφd.hasDerivAt
    rw [hmul.deriv, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    push_cast
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    ring

private lemma norm_pow_sub_one_le_of_sup_le_one (φ : H22Space) (hφ : h22SupNorm φ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    ‖(φ z) ^ (n - 1)‖ ≤ (h22SupNorm φ) ^ (n - 2) := by
  have hM_nn : 0 ≤ h22SupNorm φ := h22SupNorm_nonneg φ
  rw [norm_pow, show n - 1 = (n - 2) + 1 by omega, pow_succ]
  calc
    ‖φ z‖ ^ (n - 2) * ‖φ z‖ ≤ (h22SupNorm φ) ^ (n - 2) * h22SupNorm φ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_h22SupNorm φ z) _)
        (norm_apply_le_h22SupNorm φ z) (norm_nonneg _) (pow_nonneg hM_nn _)
    _ ≤ (h22SupNorm φ) ^ (n - 2) * 1 := mul_le_mul_of_nonneg_left hφ (pow_nonneg hM_nn _)
    _ = (h22SupNorm φ) ^ (n - 2) := mul_one _

private lemma norm_sq_h22Pow_hardy0 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖toDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤
      ((h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖toDiskHardyTwo φ‖ ^ 2 := by
  refine norm_sq_le_of_pointwise_le_hardy fun z hz ↦ ?_
  rw [toDiskHardyTwo_apply_of_mem _ hz, toDiskHardyTwo_apply_of_mem _ hz,
    h22Pow_apply_of_mem φ n hz, show n = (n - 1) + 1 by omega, pow_succ, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_pow_sub_one_le_of_sup_le_one φ hφ hn z) (norm_nonneg _)

private lemma norm_sq_h22Pow_bergman0 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖toDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤
      ((h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖toDiskBergmanTwo φ‖ ^ 2 := by
  refine norm_sq_le_of_pointwise_le_bergman fun z hz ↦ ?_
  rw [toDiskBergmanTwo_apply_of_mem _ hz, toDiskBergmanTwo_apply_of_mem _ hz,
    h22Pow_apply_of_mem φ n hz, show n = (n - 1) + 1 by omega, pow_succ, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_pow_sub_one_le_of_sup_le_one φ hφ hn z) (norm_nonneg _)

private lemma norm_sq_h22Pow_hardy1 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖derivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤
      ((n : ℝ) * (h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖derivToDiskHardyTwo φ‖ ^ 2 := by
  refine norm_sq_le_of_pointwise_le_hardy fun z hz ↦ ?_
  rw [derivToDiskHardyTwo_apply_of_mem _ hz, derivToDiskHardyTwo_apply_of_mem _ hz,
    deriv_h22Pow_eq φ n hz, norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_pow_sub_one_le_of_sup_le_one φ hφ hn z) (Nat.cast_nonneg n))
    (norm_nonneg _)

private lemma norm_sq_h22Pow_bergman1 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖derivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤
      ((n : ℝ) * (h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖derivToDiskBergmanTwo φ‖ ^ 2 := by
  refine norm_sq_le_of_pointwise_le_bergman fun z hz ↦ ?_
  rw [derivToDiskBergmanTwo_apply_of_mem _ hz, derivToDiskBergmanTwo_apply_of_mem _ hz,
    deriv_h22Pow_eq φ n hz, norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_pow_sub_one_le_of_sup_le_one φ hφ hn z) (Nat.cast_nonneg n))
    (norm_nonneg _)

private lemma norm_secondDeriv_h22Pow_le (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv 2 (h22Pow φ n) z‖ ≤
      (n : ℝ) ^ 2 * (h22SupNorm φ) ^ (n - 2) * ‖φ‖ * ‖deriv φ z‖ +
        (n : ℝ) * (h22SupNorm φ) ^ (n - 2) * ‖iteratedDeriv 2 φ z‖ := by
  have hM_nn : 0 ≤ h22SupNorm φ := h22SupNorm_nonneg φ
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_le_n2 : ‖(φ z) ^ (n - 2)‖ ≤ (h22SupNorm φ) ^ (n - 2) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_h22SupNorm φ z) _
  rw [iteratedDeriv_two_h22Pow_eq φ n hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, sq, norm_mul (deriv φ z), ← mul_assoc,
      show ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 by
        rw [show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by linarith)]]
    have hn1_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      (n : ℝ) * ((n : ℝ) - 1) * ‖(φ z) ^ (n - 2)‖ * ‖deriv φ z‖ * ‖deriv φ z‖
          ≤ ((n : ℝ) ^ 2 * (h22SupNorm φ) ^ (n - 2)) * ‖φ‖ * ‖deriv φ z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (mul_le_mul hn1_le hpow_le_n2 (norm_nonneg _) (by positivity))
              (norm_deriv_le_norm_of_h22 φ hz) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * (h22SupNorm φ) ^ (n - 2) * ‖φ‖ * ‖deriv φ z‖ := by ring
  · rw [norm_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_pow_sub_one_le_of_sup_le_one φ hφ hn z) (Nat.cast_nonneg n))
      (norm_nonneg _)

private lemma norm_sq_h22Pow_hardy2 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖secondDerivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤
      2 * ((n : ℝ) ^ 2 * (h22SupNorm φ) ^ (n - 2) * ‖φ‖) ^ 2 * ‖derivToDiskHardyTwo φ‖ ^ 2 +
        2 * ((n : ℝ) * (h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖secondDerivToDiskHardyTwo φ‖ ^ 2 := by
  have : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩⟩
  let M : ℝ := h22SupNorm φ
  have hM_nn : 0 ≤ M := h22SupNorm_nonneg φ
  rw [← Real.rpow_two ‖secondDerivToDiskHardyTwo (h22Pow φ n)‖,
    Complex.DiskHardySpace.norm_rpow_eq_iSup]
  refine ciSup_le fun r ↦ ?_
  have hr_ball : ∀ θ : AddCircle (1 : ℝ),
      (r.1 : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1,
      PolydiscHardyCore.norm_circleChar, mul_one]
    exact r.2.2
  rw [Complex.DiskHardySpace.radialMean_def]
  let g1 := (integrable_circle_norm_rpow (derivToDiskHardyTwo φ) r).const_mul
    (2 * ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2)
  let g2 := (integrable_circle_norm_rpow (secondDerivToDiskHardyTwo φ) r).const_mul
    (2 * ((n : ℝ) * M ^ (n - 2)) ^ 2)
  have hint_le :
      (∫ θ, ‖secondDerivToDiskHardyTwo (h22Pow φ n)
        ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure) ≤
      ∫ θ, (2 * ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2 *
          ‖derivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ) +
        2 * ((n : ℝ) * M ^ (n - 2)) ^ 2 *
          ‖secondDerivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ))
        ∂PolydiscHardyCore.unitCircleMeasure := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (g1.add g2) (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only [Real.rpow_two]
    have hpt : ‖secondDerivToDiskHardyTwo (h22Pow φ n)
        ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤
        (n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖ *
          ‖derivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ +
        (n : ℝ) * M ^ (n - 2) *
          ‖secondDerivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ := by
      have hz := hr_ball θ
      have h := norm_secondDeriv_h22Pow_le φ hφ hn hz
      simpa [hz] using h
    set x : ℝ := (n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖ *
      ‖derivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖
    set y : ℝ := (n : ℝ) * M ^ (n - 2) *
      ‖secondDerivToDiskHardyTwo φ ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖
    have hsq2 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    calc
      ‖secondDerivToDiskHardyTwo (h22Pow φ n)
          ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2
          ≤ (x + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := hsq2
      _ = _ := by dsimp [x, y]; ring
  rw [integral_add g1 g2, integral_const_mul, integral_const_mul] at hint_le
  have h1 : Complex.DiskHardySpace.radialMean 2 (derivToDiskHardyTwo φ) r.1 ≤
      ‖derivToDiskHardyTwo φ‖ ^ 2 := by
    simpa [Real.rpow_two] using (derivToDiskHardyTwo φ).radialMean_le_norm_rpow r.2
  have h2 : Complex.DiskHardySpace.radialMean 2 (secondDerivToDiskHardyTwo φ) r.1 ≤
      ‖secondDerivToDiskHardyTwo φ‖ ^ 2 := by
    simpa [Real.rpow_two] using (secondDerivToDiskHardyTwo φ).radialMean_le_norm_rpow r.2
  rw [← Complex.DiskHardySpace.radialMean_def, ← Complex.DiskHardySpace.radialMean_def] at hint_le
  exact hint_le.trans (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by positivity)))

private lemma norm_sq_h22Pow_bergman2 (φ : H22Space) (hφ : h22SupNorm φ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖secondDerivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤
      2 * ((n : ℝ) ^ 2 * (h22SupNorm φ) ^ (n - 2) * ‖φ‖) ^ 2 * ‖derivToDiskBergmanTwo φ‖ ^ 2 +
        2 * ((n : ℝ) * (h22SupNorm φ) ^ (n - 2)) ^ 2 * ‖secondDerivToDiskBergmanTwo φ‖ ^ 2 := by
  let M : ℝ := h22SupNorm φ
  have hM_nn : 0 ≤ M := h22SupNorm_nonneg φ
  rw [← Real.rpow_two ‖secondDerivToDiskBergmanTwo (h22Pow φ n)‖,
    Complex.DiskBergmanSpace.norm_rpow_eq_integral]
  let g1 := ((derivToDiskBergmanTwo φ).integrable_norm_rpow).const_mul
    (2 * ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2)
  let g2 := ((secondDerivToDiskBergmanTwo φ).integrable_norm_rpow).const_mul
    (2 * ((n : ℝ) * M ^ (n - 2)) ^ 2)
  have hint_le :
      (∫ z, ‖secondDerivToDiskBergmanTwo (h22Pow φ n) z‖ ^ (2 : ℝ) ∂diskAreaMeasure) ≤
      ∫ z, (2 * ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2 *
          ‖derivToDiskBergmanTwo φ z‖ ^ (2 : ℝ) +
        2 * ((n : ℝ) * M ^ (n - 2)) ^ 2 *
          ‖secondDerivToDiskBergmanTwo φ z‖ ^ (2 : ℝ)) ∂diskAreaMeasure := by
    refine integral_mono_ae ((secondDerivToDiskBergmanTwo (h22Pow φ n)).integrable_norm_rpow)
      (g1.add g2) ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    simp only [Real.rpow_two]
    have hpt : ‖secondDerivToDiskBergmanTwo (h22Pow φ n) z‖ ≤
        (n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖ * ‖derivToDiskBergmanTwo φ z‖ +
          (n : ℝ) * M ^ (n - 2) * ‖secondDerivToDiskBergmanTwo φ z‖ := by
      have h := norm_secondDeriv_h22Pow_le φ hφ hn hz
      simpa [hz] using h
    set x : ℝ := (n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖ * ‖derivToDiskBergmanTwo φ z‖
    set y : ℝ := (n : ℝ) * M ^ (n - 2) * ‖secondDerivToDiskBergmanTwo φ z‖
    have hsq2 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    calc
      ‖secondDerivToDiskBergmanTwo (h22Pow φ n) z‖ ^ 2
          ≤ (x + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := hsq2
      _ = _ := by dsimp [x, y]; ring
  rw [integral_add g1 g2, integral_const_mul, integral_const_mul] at hint_le
  rw [← Real.rpow_two ‖derivToDiskBergmanTwo φ‖,
    ← Real.rpow_two ‖secondDerivToDiskBergmanTwo φ‖,
    Complex.DiskBergmanSpace.norm_rpow_eq_integral,
    Complex.DiskBergmanSpace.norm_rpow_eq_integral]
  exact hint_le

/-- Polynomial-geometric growth bound on `‖h22Pow φ n‖ ^ 2` for `n ≥ 2` when `h22SupNorm φ < 1`. -/
theorem norm_sq_h22Pow_le (φ : H22Space) (hφ : h22SupNorm φ < 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖h22Pow φ n‖ ^ 2 ≤
      (192 * (1 + ‖φ‖ ^ 2) * ‖φ‖ ^ 2) * (n : ℝ) ^ 4 * (h22SupNorm φ) ^ (2 * (n - 2)) := by
  let M : ℝ := h22SupNorm φ
  have hM_nn : 0 ≤ M := h22SupNorm_nonneg φ
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hh0 := norm_sq_h22Pow_hardy0 φ hφ.le hn
  have hb0 := norm_sq_h22Pow_bergman0 φ hφ.le hn
  have hh1 := norm_sq_h22Pow_hardy1 φ hφ.le hn
  have hb1 := norm_sq_h22Pow_bergman1 φ hφ.le hn
  have hh2 := norm_sq_h22Pow_hardy2 φ hφ.le hn
  have hb2 := norm_sq_h22Pow_bergman2 φ hφ.le hn
  have hnorm_φ := norm_sq_eq_hardy_bergman φ
  have hnorm_pow := norm_sq_eq_hardy_bergman (h22Pow φ n)
  have hpow_M : (M ^ (n - 2)) ^ 2 = M ^ (2 * (n - 2)) := by
    rw [← pow_mul, mul_comm (n - 2) 2]
  have hd_h1 : ‖derivToDiskHardyTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have hd_h2 : ‖secondDerivToDiskHardyTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have hd_b1 : ‖derivToDiskBergmanTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have hd_b2 : ‖secondDerivToDiskBergmanTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have hh0_le : ‖toDiskHardyTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have hb0_le : ‖toDiskBergmanTwo φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    linarith [hnorm_φ, sq_nonneg ‖toDiskHardyTwo φ‖, sq_nonneg ‖derivToDiskHardyTwo φ‖,
      sq_nonneg ‖secondDerivToDiskHardyTwo φ‖, sq_nonneg ‖toDiskBergmanTwo φ‖,
      sq_nonneg ‖derivToDiskBergmanTwo φ‖, sq_nonneg ‖secondDerivToDiskBergmanTwo φ‖]
  have h1 : ‖toDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤ M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 :=
    hh0.trans (by rw [hpow_M]; exact mul_le_mul_of_nonneg_left hh0_le (pow_nonneg hM_nn _))
  have h2 : ‖derivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤
      (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 :=
    hh1.trans (by
      rw [mul_pow, hpow_M]
      exact mul_le_mul_of_nonneg_left hd_h1 (mul_nonneg (sq_nonneg _) (pow_nonneg hM_nn _)))
  have h3 : ‖secondDerivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 ≤
      2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
        2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by
    have heq1 : ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2 =
        (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, hpow_M]
    have heq2 : ((n : ℝ) * M ^ (n - 2)) ^ 2 = (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) := by
      rw [mul_pow, hpow_M]
    calc
      ‖secondDerivToDiskHardyTwo (h22Pow φ n)‖ ^ 2
          ≤ 2 * ((n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) * ‖derivToDiskHardyTwo φ‖ ^ 2 +
              2 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2))) * ‖secondDerivToDiskHardyTwo φ‖ ^ 2 := by
            rw [← heq1, ← heq2]; exact hh2
      _ ≤ 2 * ((n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) * ‖φ‖ ^ 2 +
            2 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2))) * ‖φ‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left hd_h1
              (mul_nonneg zero_le_two (mul_nonneg
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (pow_nonneg hM_nn _))
                (sq_nonneg _))))
            (mul_le_mul_of_nonneg_left hd_h2
              (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (pow_nonneg hM_nn _))))
      _ = 2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
            2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by ring
  have h4 : ‖toDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤ M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 :=
    hb0.trans (by rw [hpow_M]; exact mul_le_mul_of_nonneg_left hb0_le (pow_nonneg hM_nn _))
  have h5 : ‖derivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤
      (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 :=
    hb1.trans (by
      rw [mul_pow, hpow_M]
      exact mul_le_mul_of_nonneg_left hd_b1 (mul_nonneg (sq_nonneg _) (pow_nonneg hM_nn _)))
  have h6 : ‖secondDerivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2 ≤
      2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
        2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by
    have heq1 : ((n : ℝ) ^ 2 * M ^ (n - 2) * ‖φ‖) ^ 2 =
        (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, hpow_M]
    have heq2 : ((n : ℝ) * M ^ (n - 2)) ^ 2 = (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) := by
      rw [mul_pow, hpow_M]
    calc
      ‖secondDerivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2
          ≤ 2 * ((n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) * ‖derivToDiskBergmanTwo φ‖ ^ 2 +
              2 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2))) * ‖secondDerivToDiskBergmanTwo φ‖ ^ 2 := by
            rw [← heq1, ← heq2]; exact hb2
      _ ≤ 2 * ((n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) * ‖φ‖ ^ 2 +
            2 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2))) * ‖φ‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left hd_b1
              (mul_nonneg zero_le_two (mul_nonneg
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (pow_nonneg hM_nn _))
                (sq_nonneg _))))
            (mul_le_mul_of_nonneg_left hd_b2
              (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (pow_nonneg hM_nn _))))
      _ = 2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
            2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2 := by ring
  rw [hnorm_pow]
  calc
    31 * ‖toDiskHardyTwo (h22Pow φ n)‖ ^ 2 + 41 * ‖derivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 +
        ‖secondDerivToDiskHardyTwo (h22Pow φ n)‖ ^ 2 + ‖toDiskBergmanTwo (h22Pow φ n)‖ ^ 2 +
        49 * ‖derivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2 +
        11 * ‖secondDerivToDiskBergmanTwo (h22Pow φ n)‖ ^ 2
        ≤ 31 * (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
            41 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
            (2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
              2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
            (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
            49 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
            11 * (2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
              2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) := by linarith
    _ ≤ (192 * (1 + ‖φ‖ ^ 2) * ‖φ‖ ^ 2) * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) := by
          have hcoeff : 31 * (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
              41 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
              (2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
                2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
              (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
              49 * ((n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) +
              11 * (2 * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 4 +
                2 * (n : ℝ) ^ 2 * M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) =
              (32 + 114 * (n : ℝ) ^ 2 + 24 * (n : ℝ) ^ 4 * ‖φ‖ ^ 2) *
                (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) := by ring
          rw [hcoeff]
          have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (1 : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) :=
              mul_le_mul hn_pos hn_pos zero_le_one (Nat.cast_nonneg n)
            linarith
          have hn2_le_n4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
            calc
              (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left h1_le_n2 (sq_nonneg _)
              _ = (n : ℝ) ^ 4 := by ring
          have h1_le_n4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := h1_le_n2.trans hn2_le_n4
          have hpoly : 32 + 114 * (n : ℝ) ^ 2 + 24 * (n : ℝ) ^ 4 * ‖φ‖ ^ 2 ≤
              192 * (1 + ‖φ‖ ^ 2) * (n : ℝ) ^ 4 := by
            have hφ4 : 24 * (n : ℝ) ^ 4 * ‖φ‖ ^ 2 ≤ 192 * ‖φ‖ ^ 2 * (n : ℝ) ^ 4 := by
              have : 24 * ((n : ℝ) ^ 4 * ‖φ‖ ^ 2) ≤ 192 * ((n : ℝ) ^ 4 * ‖φ‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num)
                  (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg _))
              linarith
            linarith
          calc
            (32 + 114 * (n : ℝ) ^ 2 + 24 * (n : ℝ) ^ 4 * ‖φ‖ ^ 2) *
                (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2)
                ≤ (192 * (1 + ‖φ‖ ^ 2) * (n : ℝ) ^ 4) * (M ^ (2 * (n - 2)) * ‖φ‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hpoly
                    (mul_nonneg (pow_nonneg hM_nn _) (sq_nonneg _))
            _ = (192 * (1 + ‖φ‖ ^ 2) * ‖φ‖ ^ 2) * (n : ℝ) ^ 4 * M ^ (2 * (n - 2)) := by ring

private lemma summable_inv_mul_norm_sq_h22Pow (φ : H22Space) (hφ : h22SupNorm φ < 1) :
    Summable fun n : ℕ ↦ (h22Weight n)⁻¹ * ‖h22Pow φ n‖ ^ 2 := by
  rw [← summable_nat_add_iff 2]
  let K : ℝ := 192 * (1 + ‖φ‖ ^ 2) * ‖φ‖ ^ 2
  have hgeom : Summable fun m : ℕ ↦ K * ((h22SupNorm φ) ^ 2) ^ m :=
    (summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [h22SupNorm_nonneg φ])).mul_left K
  refine hgeom.of_nonneg_of_le (fun _ ↦ mul_nonneg (inv_nonneg.mpr (h22Weight_nonneg _))
    (sq_nonneg _)) fun m ↦ ?_
  have hpow_le := norm_sq_h22Pow_le φ hφ (n := m + 2) (by omega)
  rw [show m + 2 - 2 = m by omega, pow_mul] at hpow_le
  have hwt_le : (h22Weight (m + 2))⁻¹ * ((m + 2 : ℕ) : ℝ) ^ 4 ≤ 1 := by
    rw [h22Weight_def, inv_div, div_mul_eq_mul_div, div_le_one (by positivity)]
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h45 : ((m : ℝ) + 2) ^ 4 ≤ ((m : ℝ) + 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h34 : ((m : ℝ) + 2 + 1) ≤ ((m : ℝ) + 4) := by linarith
    calc
      ((m : ℝ) + 2 + 1) * ((m : ℝ) + 2) ^ 4
          ≤ ((m : ℝ) + 4) * ((m : ℝ) + 4) ^ 4 :=
            mul_le_mul h34 h45 (by positivity) (by positivity)
      _ = ((m : ℝ) + 2 + 2) ^ 5 := by ring
  calc
    (h22Weight (m + 2))⁻¹ * ‖h22Pow φ (m + 2)‖ ^ 2
        ≤ (h22Weight (m + 2))⁻¹ * (K * ((m + 2 : ℕ) : ℝ) ^ 4 * ((h22SupNorm φ) ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (h22Weight_nonneg _))
    _ = ((h22Weight (m + 2))⁻¹ * ((m + 2 : ℕ) : ℝ) ^ 4) * (K * ((h22SupNorm φ) ^ 2) ^ m) := by
          ring
    _ ≤ 1 * (K * ((h22SupNorm φ) ^ 2) ^ m) :=
          mul_le_mul_of_nonneg_right hwt_le (by positivity)
    _ = K * ((h22SupNorm φ) ^ 2) ^ m := one_mul _

/-- A function `φ : H22Space` with `h22SupNorm φ < 1` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_ball_of_h22SupNorm_lt_one (φ : H22Space) (hφ : h22SupNorm φ < 1) :
    MapsTo (φ : ℂ → ℂ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z _ ↦ by
  rw [mem_ball_zero_iff]
  exact (norm_apply_le_h22SupNorm φ z).trans_lt hφ

/-- Composition with `φ : H22Space` satisfying `h22SupNorm φ < 1` maps `H22Space` into
`H22Space`. -/
theorem comp_maps_h22_of_sup_lt_one (φ : H22Space) (hφ : h22SupNorm φ < 1)
    (f : H22Space) :
    ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = (1 : ℂ) * f (φ z) := by
  have hφSelf := mapsTo_ball_of_h22SupNorm_lt_one φ hφ
  have hs_pow := summable_inv_mul_norm_sq_h22Pow φ hφ
  let S : ℝ := ∑' n : ℕ, (h22Weight n)⁻¹ * ‖h22Pow φ n‖ ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (h22Weight_nonneg _))
    (sq_nonneg _)
  have hterm_summable : Summable fun n : ℕ ↦ ‖f.coeff n‖ * ‖h22Pow φ n‖ := by
    refine ((f.summable_norm_sq_mul.add hs_pow).div_const 2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    let a : ℝ := ‖f.coeff n‖ * Real.sqrt (h22Weight n)
    let b : ℝ := (Real.sqrt (h22Weight n))⁻¹ * ‖h22Pow φ n‖
    have hsqrt : Real.sqrt (h22Weight n) ≠ 0 := (Real.sqrt_pos.mpr (h22Weight_pos n)).ne'
    have hprod : ‖f.coeff n‖ * ‖h22Pow φ n‖ = a * b := by
      dsimp only [a, b]; field_simp [hsqrt]
    have hamgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by linarith [sq_nonneg (a - b)]
    have ha_sq : a ^ 2 = ‖f.coeff n‖ ^ 2 * h22Weight n := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (h22Weight_nonneg n)]
    have hb_sq : b ^ 2 = (h22Weight n)⁻¹ * ‖h22Pow φ n‖ ^ 2 := by
      dsimp only [b]; rw [mul_pow, inv_pow, Real.sq_sqrt (h22Weight_nonneg n)]
    linarith
  have hsum_h22 : Summable fun n : ℕ ↦ f.coeff n • h22Pow φ n :=
    hterm_summable.of_norm_bounded fun n ↦ by rw [norm_smul]
  refine ⟨∑' n : ℕ, f.coeff n • h22Pow φ n, fun z hz ↦ ?_⟩
  have htsum_z : (∑' n : ℕ, f.coeff n • h22Pow φ n) z =
      ∑' n : ℕ, f.coeff n * (φ z) ^ n := by
    rw [← Complex.WeightedHardySpace.evalCLM_apply h22Weight hz,
      (Complex.WeightedHardySpace.evalCLM h22Weight hz).map_tsum hsum_h22]
    refine tsum_congr fun n ↦ ?_
    simp [hz]
  rw [htsum_z, one_mul, (f.hasSum_coeff_mul_pow (hφSelf hz)).tsum_eq]

/-- Bounded composition operator $C_\phi : \mathcal{H}^2_2(\mathbb{D}) \to
\mathcal{H}^2_2(\mathbb{D})$ induced by `φ : H22Space` with `h22SupNorm φ < 1`. -/
def h22CompOpOfSupLtOne (φ : H22Space) (hφ : h22SupNorm φ < 1) :
    H22Space →L[ℂ] H22Space :=
  WeightedHardySpace.weightedCompOp (fun _ ↦ (1 : ℂ)) φ
    (mapsTo_ball_of_h22SupNorm_lt_one φ hφ) (comp_maps_h22_of_sup_lt_one φ hφ)

/-- Pointwise evaluation of `h22CompOpOfSupLtOne` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22CompOpOfSupLtOne_apply_of_mem (φ : H22Space) (hφ : h22SupNorm φ < 1)
    (f : H22Space) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h22CompOpOfSupLtOne φ hφ f z = f (φ z) := by
  simp [h22CompOpOfSupLtOne, hz]

/-- If $\phi \in \mathcal{H}^2_2(\mathbb{D})$ satisfies $\|\phi\|_\infty < 1$, then the
composition operator $C_\phi$ is Hilbert–Schmidt on $\mathcal{H}^2_2(\mathbb{D})$. -/
theorem thm_4_1_isHilbertSchmidt (φ : H22Space) (hφ : h22SupNorm φ < 1) :
    (h22CompOpOfSupLtOne φ hφ).IsHilbertSchmidt := by
  rw [h22CompOpOfSupLtOne, WeightedHardySpace.isHilbertSchmidt_weightedCompOp_iff]
  refine (summable_inv_mul_norm_sq_h22Pow φ hφ).congr fun n ↦ ?_
  have heq : WeightedHardySpace.weightedCompOp (fun _ ↦ (1 : ℂ)) φ
      (mapsTo_ball_of_h22SupNorm_lt_one φ hφ) (comp_maps_h22_of_sup_lt_one φ hφ)
      (h22Monomial n) = h22Pow φ n := by
    refine WeightedHardySpace.ext fun z hz ↦ ?_
    rw [WeightedHardySpace.weightedCompOp_apply_of_mem _ _ _ _ _ hz, one_mul,
      h22Monomial_apply_of_mem n (mapsTo_ball_of_h22SupNorm_lt_one φ hφ hz),
      h22Pow_apply_of_mem φ n hz]
  rw [h22Monomial_def] at heq
  rw [heq]

end HilbertSchmidtComposition

/-! ### 2. Complex Symmetry Characterization of Composition Operators (Theorem 4.2) -/

section ComplexSymmetricComposition

/-- Forward rigidity of complex symmetric composition operators on `H22Space`: if a holomorphic
self-map $\phi : \mathbb{D} \to \mathbb{D}$ induces a bounded composition operator $C_\phi$ on
$\mathcal{H}^2_2(\mathbb{D})$ that is complex symmetric with conjugation `h22SchwarzConj`
($\mathcal{J}$), then $\phi(0) = 0$, $\|\phi'(0)\| \le 1$, and $\phi(z) = \phi'(0) z$ for all
$z \in \mathbb{D}$. -/
theorem thm_4_2_forward {φ : ℂ → ℂ} (hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = (1 : ℂ) * f (φ z))
    (hsym : (WeightedHardySpace.weightedCompOp (fun _ ↦ (1 : ℂ)) φ hφ hmaps).IsCSymmetric
      h22SchwarzConj) :
    (∀ z ∈ ball (0 : ℂ) 1, φ z = deriv φ 0 * z) ∧ φ 0 = 0 ∧ ‖deriv φ 0‖ ≤ 1 := by
  rw [h22SchwarzConj_def] at hsym
  obtain ⟨hlin, hnorm⟩ :=
    WeightedHardySpace.eq_mul_id_of_isCSymmetric_compOp hφDiff hφ hmaps hsym
  exact ⟨hlin, by simpa using hlin 0 (mem_ball_self zero_lt_one), hnorm⟩

/-- Dilation composition operator $(C_{a\,\mathrm{id}} f)(z) = f(a z)$ on `H22Space` for
`a ∈ Metric.ball (0 : ℂ) 1`. -/
def h22DilationCompOp (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : H22Space →L[ℂ] H22Space :=
  WeightedHardySpace.dilationCompOp h22Weight a (mem_ball_zero_iff.mp ha).le

/-- Pointwise evaluation of `h22DilationCompOp` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22DilationCompOp_apply_of_mem (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
    (f : H22Space) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h22DilationCompOp a ha f z = f (a * z) :=
  WeightedHardySpace.dilationCompOp_apply_of_mem a (mem_ball_zero_iff.mp ha).le f hz

/-- Converse of Theorem 4.2: for every $a \in \mathbb{D}$, the dilation composition operator
$C_{a\,\mathrm{id}}$ on $\mathcal{H}^2_2(\mathbb{D})$ is bounded and complex symmetric with
conjugation `h22SchwarzConj` ($\mathcal{J}$). -/
theorem thm_4_2_converse (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    (h22DilationCompOp a ha).IsCSymmetric h22SchwarzConj := by
  rw [h22DilationCompOp, h22SchwarzConj_def]
  exact WeightedHardySpace.isCSymmetric_schwarzConj_dilationCompOp a
    (mem_ball_zero_iff.mp ha).le

end ComplexSymmetricComposition

end Papers.arxiv_2311_15192

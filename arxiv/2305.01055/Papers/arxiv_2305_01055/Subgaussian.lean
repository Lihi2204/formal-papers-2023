module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.Defs
public import PaperLib.Probability.Independence.BorelCantelli
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Sub-Gaussian Characterizations, Hoeffding Concentration, and Borel–Cantelli

Formalizes the first half of Section 4 (`main.tex`) of
`arXiv:2305.01055v2` under standard Lean axioms: five equivalent sub-Gaussian characterizations
with quantitative constant conversions, $\psi_2$-Orlicz norm API, infinitely-often events and
square-summability, General and Bounded Hoeffding inequalities, and the Borel–Cantelli theorem.

## Main declarations

- `Papers.«arxiv-2305.01055».HasSubgaussianTail`, `Papers.«arxiv-2305.01055».HasSubgaussianMoments`,
  `Papers.«arxiv-2305.01055».HasSubgaussianSqMGFNbhd`, `Papers.«arxiv-2305.01055».subgaussian_tfae`,
  `Papers.«arxiv-2305.01055».HasSubgaussianSqMGFPt`,
  `Papers.«arxiv-2305.01055».HasSubgaussianCenteredMGF`,
  `Papers.«arxiv-2305.01055».subgaussian_centered_tfae`: sub-Gaussian equivalences.
- `Papers.«arxiv-2305.01055».isSubgaussianRV_iff_memOrliczPsi_two`,
  `Papers.«arxiv-2305.01055».subgaussianPsi2Norm_eq_sInf`,
  `Papers.«arxiv-2305.01055».IsSubgaussianRV.sub_integral`,
  `Papers.«arxiv-2305.01055».hasSubgaussianMGF_of_isSubgaussianRV_of_integral_eq_zero`:
  $\psi_2$-Orlicz norm API, centering, scaling, and quantitative centered MGF bridge.
- `Papers.«arxiv-2305.01055».infinitelyOften`, `Papers.«arxiv-2305.01055».general_hoeffding_ineq`,
  `Papers.«arxiv-2305.01055».bounded_hoeffding_ineq`,
  `Papers.«arxiv-2305.01055».borel_cantelli_infinitelyOften`: concentration and Borel–Cantelli.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
`\label{subgaussian_random_variable_defin}`, `\label{rem:1}`, `infinitely often` and
square-summability (`\label{lem:not_io_then_bounded}`), General Hoeffding, Bounded Hoeffding, and
Borel–Cantelli (`HasSubgaussianTail` includes the prefactor `2` per Vershynin Prop. 2.5.2(i); see
`README.md#formalization-notes`).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Sub-Gaussian $L^p$-moment growth predicate with parameter $K \ge 0$: for every $p \ge 1$,
$X \in L^p(\mu)$ and $(\int |X|^p\,d\mu)^{1/p} \le K \sqrt{p}$. -/
def IsSubgaussianMomentBounded {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ p : ℝ, 1 ≤ p →
    MemLp X (ENNReal.ofReal p) μ ∧ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p

private theorem isSubgaussianMomentBounded_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {K : ℝ} :
    IsSubgaussianMomentBounded X μ K ↔
      0 ≤ K ∧ ∀ p : ℝ, 1 ≤ p →
        MemLp X (ENNReal.ofReal p) μ ∧ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p :=
  Iff.rfl

private lemma IsSubgaussianMomentBounded.memLp_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {K : ℝ} (h : IsSubgaussianMomentBounded X μ K)
    {p : ℝ} (hp : 1 ≤ p) : MemLp X (ENNReal.ofReal p) μ :=
  (h.2 p hp).1

private lemma IsSubgaussianMomentBounded.integral_abs_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {K : ℝ} (h : IsSubgaussianMomentBounded X μ K)
    {p : ℝ} (hp : 1 ≤ p) : ∫ ω, |X ω| ^ p ∂μ ≤ (K * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hnn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (h.2 p hp).2 hp_pos.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow

private lemma IsSubgaussianMomentBounded.integrable {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {K : ℝ} (h : IsSubgaussianMomentBounded X μ K) :
    Integrable X μ := by
  have h1 := h.memLp_ofReal le_rfl
  rw [ENNReal.ofReal_one] at h1
  exact memLp_one_iff_integrable.mp h1

private lemma eLpNorm_toReal_eq_rpow_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  congr 1
  have hint : Integrable (fun ω ↦ |f ω| ^ p) μ := by
    have h1 := hf.integrable_norm_rpow hp0 hpt
    rw [ENNReal.toReal_ofReal hp.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have hpt_eq : (fun ω ↦ ‖f ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (|f ω| ^ p) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hpt_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]

private lemma IsSubgaussianMomentBounded.add {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} {K₁ K₂ : ℝ}
    (hX : IsSubgaussianMomentBounded X μ K₁) (hY : IsSubgaussianMomentBounded Y μ K₂) :
    IsSubgaussianMomentBounded (fun ω ↦ X ω + Y ω) μ (K₁ + K₂) := by
  refine ⟨add_nonneg hX.1 hY.1, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmpX := hX.memLp_ofReal hp
  have hmpY := hY.memLp_ofReal hp
  have hmp : MemLp (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) μ := hmpX.add hmpY
  refine ⟨hmp, ?_⟩
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (fun ω ↦ X ω + Y ω) (ENNReal.ofReal p) μ ≤
      eLpNorm X (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ :=
    eLpNorm_add_le h1p
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hmpX.eLpNorm_ne_top, hmpY.eLpNorm_ne_top⟩) htri
  rw [ENNReal.toReal_add hmpX.eLpNorm_ne_top hmpY.eLpNorm_ne_top,
    eLpNorm_toReal_eq_rpow_integral hp_pos hmp,
    eLpNorm_toReal_eq_rpow_integral hp_pos hmpX,
    eLpNorm_toReal_eq_rpow_integral hp_pos hmpY] at hto
  exact hto.trans ((add_le_add (hX.2 p hp).2 (hY.2 p hp).2).trans_eq (add_mul K₁ K₂ _).symm)

private lemma prod_Icc_eq_factorial (k : ℕ) : ∏ i ∈ Finset.Icc 1 k, i = k.factorial := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih, Nat.factorial_succ,
      mul_comm]

private lemma nat_pow_le_factorial_sq (k : ℕ) : k ^ k ≤ k.factorial ^ 2 := by
  have hprod : ∏ i ∈ Finset.Icc 1 k, k ≤ ∏ i ∈ Finset.Icc 1 k, (i * (k + 1 - i)) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hi1, hik⟩
    zify [show i ≤ k + 1 by omega]
    nlinarith
  have hlhs : ∏ _i ∈ Finset.Icc 1 k, k = k ^ k := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hrhs : ∏ i ∈ Finset.Icc 1 k, (i * (k + 1 - i)) = k.factorial ^ 2 := by
    rw [Finset.prod_mul_distrib, sq]
    have hf1 : ∏ i ∈ Finset.Icc 1 k, i = k.factorial := prod_Icc_eq_factorial k
    have hf2 : ∏ i ∈ Finset.Icc 1 k, (k + 1 - i) = k.factorial := by
      rw [← hf1]
      refine Finset.prod_bij (fun i _ ↦ k + 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨k + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    rw [hf1, hf2]
  rwa [hlhs, hrhs] at hprod

private lemma IsSubgaussianMomentBounded.hasSubgaussianMGF_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (h : IsSubgaussianMomentBounded X μ K)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    ProbabilityTheory.HasSubgaussianMGF X ⟨32 * K ^ 2, by positivity⟩ μ := by
  have hX : AEStronglyMeasurable X μ := h.integrable.aestronglyMeasurable
  rcases eq_or_lt_of_le h.1 with hK0 | hK
  · have h1 := h.integral_abs_rpow_le le_rfl
    rw [← hK0, zero_mul, Real.rpow_one] at h1
    have h1' : ∫ ω, |X ω| ∂μ = 0 :=
      le_antisymm (by simpa only [Real.rpow_one] using h1) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae : X =ᵐ[μ] 0 := by
      have habs := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        h.integrable.abs).mp h1'
      filter_upwards [habs] with ω hω
      exact abs_eq_zero.mp hω
    have hzero : (⟨32 * K ^ 2, by positivity⟩ : ℝ≥0) = 0 := by
      ext; simp [← hK0]
    rw [hzero]
    exact (ProbabilityTheory.HasSubgaussianMGF.zero (μ := μ)).congr hae.symm
  · have hquad (t : ℝ) (ω : Ω) :
        t * X ω ≤ 2 * K ^ 2 * t ^ 2 + X ω ^ 2 / (8 * K ^ 2) := by
      have h8 : 0 < 8 * K ^ 2 := by positivity
      exact le_of_mul_le_mul_right (by
        rw [add_mul, div_mul_cancel₀ _ h8.ne']
        nlinarith [sq_nonneg (X ω - 4 * K ^ 2 * t)]) h8
    have hexp_sq_lint :
        (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (8 * K ^ 2))) ∂μ) ≤ ENNReal.ofReal 4 := by
      have hterm_eq (ω : Ω) : ENNReal.ofReal (Real.exp (X ω ^ 2 / (8 * K ^ 2))) =
          ∑' m : ℕ, ENNReal.ofReal ((X ω ^ 2 / (8 * K ^ 2)) ^ m / (m.factorial : ℝ)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
          ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)]
        exact Real.summable_pow_div_factorial _
      simp_rw [hterm_eq]
      rw [lintegral_tsum fun m ↦
        ((((hX.aemeasurable.pow_const 2).div_const (8 * K ^ 2)).pow_const m).div_const
          _).ennreal_ofReal]
      have hbound (m : ℕ) :
          (∫⁻ ω, ENNReal.ofReal ((X ω ^ 2 / (8 * K ^ 2)) ^ m / (m.factorial : ℝ)) ∂μ) ≤
            ENNReal.ofReal ((3 / 4 : ℝ) ^ m) := by
        cases m with
        | zero => simp
        | succ n =>
          set m := n + 1
          have hm1 : (1 : ℝ) ≤ (2 * m : ℕ) := by norm_cast; omega
          have hm_pos : (0 : ℝ) < (2 * m : ℕ) := zero_lt_one.trans_le hm1
          have hmp := h.memLp_ofReal hm1
          have hint_abs : Integrable (fun ω ↦ |X ω| ^ ((2 * m : ℕ) : ℝ)) μ := by
            have h1 := hmp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hm_pos).ne'
              ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hm_pos.le] at h1
            simpa only [Real.norm_eq_abs] using h1
          have hfun_eq : (fun ω ↦ (X ω ^ 2 / (8 * K ^ 2)) ^ m / (m.factorial : ℝ)) =
              fun ω ↦ ((8 * K ^ 2) ^ m * (m.factorial : ℝ))⁻¹ * |X ω| ^ ((2 * m : ℕ) : ℝ) := by
            ext ω
            rw [div_pow, div_div, div_eq_inv_mul, Real.rpow_natCast, pow_mul, sq_abs]
          have hint_m : Integrable (fun ω ↦ (X ω ^ 2 / (8 * K ^ 2)) ^ m / (m.factorial : ℝ)) μ :=
            hfun_eq ▸ hint_abs.const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hfun_eq, integral_const_mul]
          have hm_le := h.integral_abs_rpow_le hm1
          have hfac : ((m : ℝ) ^ m / (m.factorial : ℝ)) ≤ Real.exp (m : ℝ) :=
            Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
          have hsimp : ((8 * K ^ 2) ^ m * (m.factorial : ℝ))⁻¹ *
              (K * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ ((2 * m : ℕ) : ℝ) =
              ((m : ℝ) ^ m / (m.factorial : ℝ)) * (1 / 4 : ℝ) ^ m := by
            have hsq : (K * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ (2 * m) =
                (K ^ 2 * (2 * (m : ℝ))) ^ m := by
              rw [pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
            have h8 : (8 * K ^ 2) ^ m = 4 ^ m * (2 ^ m * (K ^ 2) ^ m) := by
              rw [show (8 * K ^ 2 : ℝ) = 4 * (2 * K ^ 2) by ring, mul_pow, mul_pow]
            rw [Real.rpow_natCast, hsq, h8, mul_pow, mul_pow]
            have hne1 : (K ^ 2) ^ m ≠ 0 := pow_ne_zero m (by positivity)
            have hne2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp [hne1, hne2]
            rw [← mul_pow]
            norm_num
          calc ((8 * K ^ 2) ^ m * (m.factorial : ℝ))⁻¹ * ∫ ω, |X ω| ^ ((2 * m : ℕ) : ℝ) ∂μ
              ≤ ((8 * K ^ 2) ^ m * (m.factorial : ℝ))⁻¹ *
                  (K * Real.sqrt ((2 * m : ℕ) : ℝ)) ^ ((2 * m : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hm_le (by positivity)
            _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * (1 / 4 : ℝ) ^ m := hsimp
            _ ≤ Real.exp (m : ℝ) * (1 / 4 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right hfac (by positivity)
            _ = (Real.exp 1 / 4) ^ m := by
                rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one],
                  ← mul_pow]
                congr 1; ring
            _ ≤ (3 / 4 : ℝ) ^ m := by
                gcongr
                linarith [Real.exp_one_lt_d9]
      calc (∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal ((X ω ^ 2 / (8 * K ^ 2)) ^ m / (m.factorial : ℝ)) ∂μ)
          ≤ ∑' m : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ m) :=
            Summable.tsum_le_tsum hbound CompleteLattice.summable CompleteLattice.summable
        _ = ENNReal.ofReal (∑' m : ℕ, (3 / 4 : ℝ) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ = ENNReal.ofReal 4 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    have hexp_sq_int : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / (8 * K ^ 2))) μ :=
      ⟨(((hX.aemeasurable.pow_const 2).div_const (8 * K ^ 2)).exp).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
          (hexp_sq_lint.trans_lt ENNReal.ofReal_lt_top)⟩
    have hexp_sq_le : ∫ ω, Real.exp (X ω ^ 2 / (8 * K ^ 2)) ∂μ ≤ 4 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        hexp_sq_int.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hexp_sq_lint
    have hint_exp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
      refine (hexp_sq_int.const_mul (Real.exp (2 * K ^ 2 * t ^ 2))).mono'
        (((hX.const_mul t).aemeasurable.exp).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (hquad t ω)
    refine ⟨hint_exp, fun t ↦ ?_⟩
    rw [ProbabilityTheory.mgf]
    change ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (32 * K ^ 2 * t ^ 2 / 2)
    have hrhs : (32 * K ^ 2 * t ^ 2 / 2 : ℝ) = 16 * K ^ 2 * t ^ 2 := by ring
    rw [hrhs]
    by_cases hlarge : 1 / 2 ≤ |t| * K
    · have hdom_le : ∫ ω, Real.exp (t * X ω) ∂μ ≤ 4 * Real.exp (2 * K ^ 2 * t ^ 2) := by
        have hpt (ω : Ω) : Real.exp (t * X ω) ≤
            Real.exp (2 * K ^ 2 * t ^ 2) * Real.exp (X ω ^ 2 / (8 * K ^ 2)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (hquad t ω)
        calc ∫ ω, Real.exp (t * X ω) ∂μ
            ≤ ∫ ω, Real.exp (2 * K ^ 2 * t ^ 2) * Real.exp (X ω ^ 2 / (8 * K ^ 2)) ∂μ :=
              integral_mono (hint_exp t) (hexp_sq_int.const_mul _) hpt
          _ = Real.exp (2 * K ^ 2 * t ^ 2) * ∫ ω, Real.exp (X ω ^ 2 / (8 * K ^ 2)) ∂μ :=
              integral_const_mul _ _
          _ ≤ Real.exp (2 * K ^ 2 * t ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hexp_sq_le (Real.exp_nonneg _)
          _ = 4 * Real.exp (2 * K ^ 2 * t ^ 2) := mul_comm _ _
      have hkt : (1 / 4 : ℝ) ≤ K ^ 2 * t ^ 2 := by
        have hsq := pow_le_pow_left₀ (by norm_num) hlarge 2
        rw [mul_pow, sq_abs] at hsq
        linarith
      have h4le : (4 : ℝ) ≤ Real.exp (14 * K ^ 2 * t ^ 2) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two h2e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (14 * K ^ 2 * t ^ 2) := Real.exp_le_exp.mpr (by linarith)
      calc ∫ ω, Real.exp (t * X ω) ∂μ
          ≤ 4 * Real.exp (2 * K ^ 2 * t ^ 2) := hdom_le
        _ ≤ Real.exp (14 * K ^ 2 * t ^ 2) * Real.exp (2 * K ^ 2 * t ^ 2) :=
            mul_le_mul_of_nonneg_right h4le (Real.exp_nonneg _)
        _ = Real.exp (16 * K ^ 2 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    · push Not at hlarge
      set u : ℝ := |t| * K
      have hu0 : 0 ≤ u := by positivity
      have hterm_int (k : ℕ) : Integrable (fun ω ↦ (t * X ω) ^ k / (k.factorial : ℝ)) μ := by
        cases k with
        | zero => simp
        | succ n =>
          set m := n + 1
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by norm_cast; omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm1
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have h1 := (h.memLp_ofReal hm1).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hm_pos.le] at h1
          have hdom : Integrable (fun ω ↦ (|t| ^ m / (m.factorial : ℝ)) * ‖X ω‖ ^ (m : ℝ)) μ :=
            h1.const_mul _
          refine hdom.mono'
            ((((hX.const_mul t).aemeasurable.pow_const m).div_const _).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, mul_pow,
            abs_of_pos hfac_pos, Real.rpow_natCast, Real.norm_eq_abs, mul_div_right_comm]
      have hterm_norm (k : ℕ) :
          ∫ ω, ‖(t * X ω) ^ k / (k.factorial : ℝ)‖ ∂μ ≤ u ^ k := by
        cases k with
        | zero => simp
        | succ n =>
          set m := n + 1
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by norm_cast; omega
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have hnorm_eq : (fun ω ↦ ‖(t * X ω) ^ m / (m.factorial : ℝ)‖) =
              fun ω ↦ (|t| ^ m / (m.factorial : ℝ)) * |X ω| ^ (m : ℝ) := by
            ext ω
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, mul_pow,
              abs_of_pos hfac_pos, Real.rpow_natCast, mul_div_right_comm]
          rw [hnorm_eq, integral_const_mul]
          have hpow_le : (Real.sqrt (m : ℝ)) ^ m ≤ (m.factorial : ℝ) := by
            have hsq_le : ((Real.sqrt (m : ℝ)) ^ m) ^ 2 ≤ (m.factorial : ℝ) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg m)]
              exact_mod_cast nat_pow_le_factorial_sq m
            exact le_of_sq_le_sq hsq_le (Nat.cast_nonneg _)
          calc (|t| ^ m / (m.factorial : ℝ)) * ∫ ω, |X ω| ^ (m : ℝ) ∂μ
              ≤ (|t| ^ m / (m.factorial : ℝ)) * (K * Real.sqrt (m : ℝ)) ^ (m : ℝ) :=
                mul_le_mul_of_nonneg_left (h.integral_abs_rpow_le hm1) (by positivity)
            _ = u ^ m * ((Real.sqrt (m : ℝ)) ^ m / (m.factorial : ℝ)) := by
                rw [Real.rpow_natCast, mul_pow]; dsimp [u]; rw [mul_pow]; ring
            _ ≤ u ^ m * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hfac_pos).mpr hpow_le) (by positivity)
            _ = u ^ m := mul_one _
      have hsum_u : Summable (fun k : ℕ ↦ u ^ k) :=
        summable_geometric_of_lt_one hu0 (hlarge.trans (by norm_num))
      have hsum_lint : (∑' k : ℕ, ∫⁻ ω, ‖(t * X ω) ^ k / (k.factorial : ℝ)‖ₑ ∂μ) ≠ ⊤ := by
        have hle : (∑' k : ℕ, ∫⁻ ω, ‖(t * X ω) ^ k / (k.factorial : ℝ)‖ₑ ∂μ) ≤
            ENNReal.ofReal (∑' k : ℕ, u ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_u]
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            CompleteLattice.summable CompleteLattice.summable
          have h1 : (∫⁻ ω, ‖(t * X ω) ^ k / (k.factorial : ℝ)‖ₑ ∂μ) =
              ENNReal.ofReal (∫ ω, ‖(t * X ω) ^ k / (k.factorial : ℝ)‖ ∂μ) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hterm_int k).norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)]
            simp only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
          rw [h1]
          exact ENNReal.ofReal_le_ofReal (hterm_norm k)
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      have htsum_eq : ∫ ω, Real.exp (t * X ω) ∂μ =
          ∑' k : ℕ, ∫ ω, (t * X ω) ^ k / (k.factorial : ℝ) ∂μ := by
        have hexp_eq : (fun ω ↦ Real.exp (t * X ω)) =
            fun ω ↦ ∑' k : ℕ, (t * X ω) ^ k / (k.factorial : ℝ) := by
          ext ω; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp_eq, integral_tsum (fun k ↦ (hterm_int k).aestronglyMeasurable) hsum_lint]
      have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, (t * X ω) ^ k / (k.factorial : ℝ) ∂μ) := by
        refine Summable.of_norm_bounded hsum_u fun k ↦ ?_
        exact (norm_integral_le_integral_norm _).trans (hterm_norm k)
      rw [htsum_eq, hsum_int.tsum_eq_zero_add,
        ((summable_nat_add_iff 1).mpr hsum_int).tsum_eq_zero_add]
      have hk0 : ∫ ω, (t * X ω) ^ 0 / ((0 : ℕ).factorial : ℝ) ∂μ = 1 := by simp
      have hk1 : ∫ ω, (t * X ω) ^ 1 / ((1 : ℕ).factorial : ℝ) ∂μ = 0 := by
        simp [integral_const_mul, hmean]
      rw [hk0, hk1, zero_add]
      have htail : (∑' k : ℕ, ∫ ω, (t * X ω) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ) ∂μ) ≤
          ∑' k : ℕ, u ^ (k + 2) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hsum_int)
          ((summable_nat_add_iff 2).mpr hsum_u)
        exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hterm_norm (k + 2)))
      have hgeom : ∑' k : ℕ, u ^ (k + 2) = u ^ 2 * (1 - u)⁻¹ := by
        have hpow : (fun k : ℕ ↦ u ^ (k + 2)) = fun k ↦ u ^ 2 * u ^ k :=
          funext fun k ↦ by rw [pow_add, mul_comm]
        rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hu0 (hlarge.trans (by norm_num))]
      have hbound : 1 + u ^ 2 * (1 - u)⁻¹ ≤ Real.exp (16 * K ^ 2 * t ^ 2) := by
        have h1u : (1 / 2 : ℝ) < 1 - u := by linarith
        have hinv : (1 - u)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) zero_lt_two]
          linarith
        have hu2 : u ^ 2 = K ^ 2 * t ^ 2 := by dsimp [u]; rw [mul_pow, sq_abs]; ring
        have hlin : 1 + u ^ 2 * (1 - u)⁻¹ ≤ 1 + 2 * (K ^ 2 * t ^ 2) := by
          rw [hu2]
          nlinarith [sq_nonneg (K * t)]
        exact hlin.trans ((by linarith [Real.add_one_le_exp (2 * (K ^ 2 * t ^ 2))] :
          1 + 2 * (K ^ 2 * t ^ 2) ≤ Real.exp (2 * (K ^ 2 * t ^ 2))).trans
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (K * t)])))
      linarith

end ProbabilityTheory

namespace Papers.arxiv_2305_01055

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : ∀ᵐ ω ∂μ, ω ∈ S) : μ.real S = 1 := by
  have hnull : μ Sᶜ = 0 := ae_iff.mp hS
  have huniv : μ S = 1 := le_antisymm prob_le_one <|
    (by rw [Set.union_compl_self, measure_univ] : (1 : ℝ≥0∞) = μ (S ∪ Sᶜ)).trans_le <|
      (measure_union_le S Sᶜ).trans_eq (by rw [hnull, add_zero])
  simp [measureReal_def, huniv]
private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c₁ c₂ : ℝ≥0} (h : ProbabilityTheory.HasSubgaussianMGF X c₁ μ) (hle : (c₁ : ℝ) ≤ (c₂ : ℝ)) :
    ProbabilityTheory.HasSubgaussianMGF X c₂ μ :=
  ⟨h.integrable_exp_mul, fun t ↦ (h.mgf_le t).trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg t)) zero_le_two))⟩
private lemma measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}
    {c : ℝ≥0} (h : ProbabilityTheory.HasSubgaussianMGF Z c μ) {k : ℝ} (hk : 0 ≤ k) :
    μ.real {ω | k ≤ |Z ω|} ≤ 2 * Real.exp (-k ^ 2 / (2 * (c : ℝ))) := by
  have hunion : {ω | k ≤ |Z ω|} = {ω | k ≤ Z ω} ∪ {ω | k ≤ -Z ω} := by ext ω; simp [le_abs]
  rw [hunion]; exact (measureReal_union_le _ _).trans
    ((add_le_add (h.measure_ge_le hk) (h.neg.measure_ge_le hk)).trans_eq (by ring))
private lemma measureReal_le_div_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (S : Set Ω) {c B : ℝ} (hc : 0 < c) (hf0 : ∀ ω, 0 ≤ f ω) (hB0 : 0 ≤ B)
    (hint : Integrable f μ) (hB : ∫ ω, f ω ∂μ ≤ B) (hS : ∀ ω ∈ S, c ≤ f ω) :
    μ.real S ≤ B / c := by
  have hsub : S ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (f ω)} :=
    fun ω hω ↦ ENNReal.ofReal_le_ofReal (hS ω hω)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
    ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal _)).trans
      ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hB))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hB0] at hto
  exact (le_div_iff₀' hc).mpr hto
private lemma integrable_and_integral_exp_sq_div_le_two_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {t : ℝ}
    (ht : 0 < t) : (Integrable (fun ω ↦ Real.exp (X ω ^ 2 / t ^ 2)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂μ ≤ 2) ↔
      ProbabilityTheory.eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal t := by
  have ht_coe : ENNReal.ofReal t = ((Real.toNNReal t) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le]
  rw [ht_coe, ProbabilityTheory.eOrliczPsiNorm_le_coe_iff two_pos hX (Real.toNNReal_pos.mpr ht),
    Real.coe_toNNReal t ht.le]
  have hl : (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / t ^ 2)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (ProbabilityTheory.psiOrlicz 2 (|X ω| / t)) ∂μ) + 1 := by
    have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (X ω ^ 2 / t ^ 2)) =
        ENNReal.ofReal (ProbabilityTheory.psiOrlicz 2 (|X ω| / t)) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
        (ProbabilityTheory.psiOrlicz_nonneg 2 (div_nonneg (abs_nonneg _) ht.le)) zero_le_one,
        ProbabilityTheory.psiOrlicz_def, Real.rpow_two, div_pow, sq_abs, sub_add_cancel]
    simp_rw [hpt]; rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
      mul_one]
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  refine ⟨fun ⟨hint, hle⟩ ↦ ?_, fun hmod ↦ ?_⟩
  · have hlint := (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm.trans_le
        ((ENNReal.ofReal_le_ofReal hle).trans_eq h2)
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
      ((hl ▸ hlint).trans_eq one_add_one_eq_two.symm)
  · have hlint := hl.trans_le ((add_le_add_left hmod 1).trans_eq one_add_one_eq_two)
    have hint : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / t ^ 2)) μ :=
      ⟨(((hX.pow 2).aemeasurable.div_const (t ^ 2)).exp).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
          (hlint.trans_lt ENNReal.ofNat_lt_top)⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hint.aestronglyMeasurable]
    exact ⟨hint, ENNReal.toReal_le_of_le_ofReal zero_le_two (hlint.trans_eq h2.symm)⟩

/-! ### 1. Five Equivalent Sub-Gaussian Characterizations -/

section Characterizations
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
/-- Gaussian-decay tail condition: $K_1 > 0$ and $\mathbb{P}(|X| \ge t) \le 2\exp(-t^2/K_1)$. -/
def HasSubgaussianTail (μ : Measure Ω) (X : Ω → ℝ) (K₁ : ℝ) : Prop :=
  0 < K₁ ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / K₁)
theorem hasSubgaussianTail_def (μ : Measure Ω) (X : Ω → ℝ) (K₁ : ℝ) : HasSubgaussianTail μ X K₁ =
    (0 < K₁ ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / K₁)) := by rfl
@[simp, grind =] theorem hasSubgaussianTail_iff {K₁ : ℝ} : HasSubgaussianTail μ X K₁ ↔
    0 < K₁ ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / K₁) := by rfl
/-- Sub-Gaussian $L^p$-moment growth: $K_2 > 0$ and $(\int |X|^p\,d\mu)^{1/p} \le K_2\sqrt{p}$. -/
def HasSubgaussianMoments (μ : Measure Ω) (X : Ω → ℝ) (K₂ : ℝ) : Prop :=
  0 < K₂ ∧ ∀ p : ℝ, 1 ≤ p →
    MemLp X (ENNReal.ofReal p) μ ∧ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K₂ * Real.sqrt p
theorem hasSubgaussianMoments_def (μ : Measure Ω) (X : Ω → ℝ) (K₂ : ℝ) :
    HasSubgaussianMoments μ X K₂ = (0 < K₂ ∧ ∀ p : ℝ, 1 ≤ p →
      MemLp X (ENNReal.ofReal p) μ ∧ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K₂ * Real.sqrt p) := by rfl
@[simp, grind =] theorem hasSubgaussianMoments_iff {K₂ : ℝ} : HasSubgaussianMoments μ X K₂ ↔
    0 < K₂ ∧ ∀ p : ℝ, 1 ≤ p →
      MemLp X (ENNReal.ofReal p) μ ∧ (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K₂ * Real.sqrt p := by rfl
/-- Bridge between `HasSubgaussianMoments` and `IsSubgaussianMomentBounded`. -/
theorem hasSubgaussianMoments_iff_isSubgaussianMomentBounded {K₂ : ℝ} :
    HasSubgaussianMoments μ X K₂ ↔ 0 < K₂ ∧ ProbabilityTheory.IsSubgaussianMomentBounded X μ K₂ :=
  by rw [hasSubgaussianMoments_iff, ProbabilityTheory.isSubgaussianMomentBounded_iff]
     exact ⟨fun ⟨hpos, hm⟩ ↦ ⟨hpos, hpos.le, hm⟩, fun ⟨hpos, _, hm⟩ ↦ ⟨hpos, hm⟩⟩
/-- Quadratic MGF neighborhood condition on $|\lambda| \le 1 / K_3$. -/
def HasSubgaussianSqMGFNbhd (μ : Measure Ω) (X : Ω → ℝ) (K₃ : ℝ) : Prop :=
  0 < K₃ ∧ ∀ lam : ℝ, |lam| ≤ 1 / K₃ → Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) μ ∧
    ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂μ ≤ Real.exp (K₃ ^ 2 * lam ^ 2)
theorem hasSubgaussianSqMGFNbhd_def (μ : Measure Ω) (X : Ω → ℝ) (K₃ : ℝ) :
    HasSubgaussianSqMGFNbhd μ X K₃ = (0 < K₃ ∧ ∀ lam : ℝ, |lam| ≤ 1 / K₃ →
      Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) μ ∧
        ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂μ ≤ Real.exp (K₃ ^ 2 * lam ^ 2)) := by rfl
@[simp, grind =] theorem hasSubgaussianSqMGFNbhd_iff {K₃ : ℝ} : HasSubgaussianSqMGFNbhd μ X K₃ ↔
    0 < K₃ ∧ ∀ lam : ℝ, |lam| ≤ 1 / K₃ → Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) μ ∧
      ∫ ω, Real.exp (lam ^ 2 * X ω ^ 2) ∂μ ≤ Real.exp (K₃ ^ 2 * lam ^ 2) := by rfl
/-- Pointwise quadratic MGF condition: $K_4 > 0$ and $\int \exp(X^2 / K_4)\,d\mu \le 2$. -/
def HasSubgaussianSqMGFPt (μ : Measure Ω) (X : Ω → ℝ) (K₄ : ℝ) : Prop :=
  0 < K₄ ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₄)) μ ∧ ∫ ω, Real.exp (X ω ^ 2 / K₄) ∂μ ≤ 2
theorem hasSubgaussianSqMGFPt_def (μ : Measure Ω) (X : Ω → ℝ) (K₄ : ℝ) :
    HasSubgaussianSqMGFPt μ X K₄ = (0 < K₄ ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₄)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K₄) ∂μ ≤ 2) := by rfl
@[simp, grind =] theorem hasSubgaussianSqMGFPt_iff {K₄ : ℝ} : HasSubgaussianSqMGFPt μ X K₄ ↔
    0 < K₄ ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₄)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K₄) ∂μ ≤ 2 := by rfl
/-- Bridge between `IsSubgaussianRV` and `HasSubgaussianSqMGFPt`. -/
theorem isSubgaussianRV_iff_exists_hasSubgaussianSqMGFPt :
    IsSubgaussianRV μ X ↔ AEStronglyMeasurable X μ ∧ ∃ K₄, HasSubgaussianSqMGFPt μ X K₄ := by
  simp [isSubgaussianRV_iff, hasSubgaussianSqMGFPt_iff]
/-- Centered MGF condition: $K_5 > 0$ and $\int \exp(\lambda X)\,d\mu \le \exp(K_5^2\lambda^2)$. -/
def HasSubgaussianCenteredMGF (μ : Measure Ω) (X : Ω → ℝ) (K₅ : ℝ) : Prop :=
  0 < K₅ ∧ ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
    ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp (K₅ ^ 2 * lam ^ 2)
theorem hasSubgaussianCenteredMGF_def (μ : Measure Ω) (X : Ω → ℝ) (K₅ : ℝ) :
    HasSubgaussianCenteredMGF μ X K₅ = (0 < K₅ ∧ ∀ lam : ℝ,
      Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
        ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp (K₅ ^ 2 * lam ^ 2)) := by rfl
@[simp, grind =] theorem hasSubgaussianCenteredMGF_iff {K₅ : ℝ} : HasSubgaussianCenteredMGF μ X K₅ ↔
    0 < K₅ ∧ ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
      ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp (K₅ ^ 2 * lam ^ 2) := by rfl
/-- Bridge between `HasSubgaussianCenteredMGF` and `ProbabilityTheory.HasSubgaussianMGF`. -/
theorem hasSubgaussianCenteredMGF_iff_hasSubgaussianMGF {K₅ : ℝ} :
    HasSubgaussianCenteredMGF μ X K₅ ↔
      0 < K₅ ∧ ProbabilityTheory.HasSubgaussianMGF X ⟨2 * K₅ ^ 2, by positivity⟩ μ := by
  rw [hasSubgaussianCenteredMGF_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩,
    fun h lam ↦ ⟨h.integrable_exp_mul lam, ?_⟩⟩
  · rw [ProbabilityTheory.mgf]
    exact (h t).2.trans_eq (by congr 1; change K₅ ^ 2 * t ^ 2 = 2 * K₅ ^ 2 * t ^ 2 / 2; ring)
  · have hm := h.mgf_le lam; rw [ProbabilityTheory.mgf] at hm
    change ∫ x, Real.exp (lam * X x) ∂μ ≤ Real.exp (2 * K₅ ^ 2 * lam ^ 2 / 2) at hm
    exact hm.trans_eq (by congr 1; ring)
/-- Universal constant converting $\sqrt{K_1}$ in `HasSubgaussianTail` to $\|X\|_{\psi_2}$. -/
def subgaussianTailToNormConst : ℝ :=
  2 * max ((Real.log (3 / 2)) ^ (-(1 / (2 : ℝ)))) ((2 * (2 : ℝ) + 2) ^ (1 / (2 : ℝ)))
theorem subgaussianTailToNormConst_def : subgaussianTailToNormConst =
    2 * max ((Real.log (3 / 2)) ^ (-(1 / (2 : ℝ)))) ((2 * (2 : ℝ) + 2) ^ (1 / (2 : ℝ))) := by rfl
theorem subgaussianTailToNormConst_pos : 0 < subgaussianTailToNormConst := by
  rw [subgaussianTailToNormConst_def]; exact mul_pos two_pos (lt_of_lt_of_le
    (Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)) _) (le_max_left _ _))
/-- Quantitative implication `(4) → (1)` with parameter $K_1 = K_4$. -/
theorem HasSubgaussianSqMGFPt.hasSubgaussianTail {K₄ : ℝ} (h : HasSubgaussianSqMGFPt μ X K₄) :
    HasSubgaussianTail μ X K₄ := by
  rcases h with ⟨hK₄, hint, hle⟩; refine ⟨hK₄, fun t ht ↦ ?_⟩
  exact (measureReal_le_div_of_integrable {ω | t ≤ |X ω|} (Real.exp_pos (t ^ 2 / K₄))
    (fun _ ↦ Real.exp_nonneg _) zero_le_two hint hle fun _ hω ↦ Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by simpa [sq_abs] using pow_le_pow_left₀ ht hω 2) hK₄.le))
    |>.trans_eq (by rw [div_eq_mul_inv, ← Real.exp_neg, neg_div])
/-- Quantitative implication `(1) → (4)` on a probability space. -/
theorem HasSubgaussianTail.hasSubgaussianSqMGFPt [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {K₁ : ℝ} (h : HasSubgaussianTail μ X K₁) :
    HasSubgaussianSqMGFPt μ X ((subgaussianTailToNormConst * Real.sqrt K₁) ^ 2) := by
  rcases h with ⟨hK₁, htail⟩; have hB : 0 < Real.sqrt K₁ := Real.sqrt_pos.mpr hK₁
  have htail' (t : ℝ) (ht : 0 ≤ t) :
      μ.real {ω | 0 + t ≤ |X ω|} ≤ 2 * Real.exp (-((t / Real.sqrt K₁) ^ (2 : ℝ))) := by
    rw [zero_add, Real.rpow_two, div_pow, Real.sq_sqrt hK₁.le, ← neg_div]; exact htail t ht
  have hmem := ProbabilityTheory.memOrliczPsi_of_subWeibull_tail two_pos zero_le_two le_rfl
    hB hX htail'
  have hnorm := ProbabilityTheory.psiOrliczNorm_le_of_subWeibull_tail two_pos zero_le_two le_rfl
    hB hX htail'
  rw [zero_add, ← subgaussianTailToNormConst_def] at hnorm
  have hs := mul_pos subgaussianTailToNormConst_pos hB
  refine ⟨sq_pos_of_pos hs, (integrable_and_integral_exp_sq_div_le_two_iff hX hs).mpr ?_⟩
  rw [← ENNReal.ofReal_toReal hmem, ← ProbabilityTheory.psiOrliczNorm_def]
  exact ENNReal.ofReal_le_ofReal hnorm
/-- Quantitative implication `(4) → (3)` on a probability space with $K_3 = \sqrt{K_4}$. -/
theorem HasSubgaussianSqMGFPt.hasSubgaussianSqMGFNbhd [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {K₄ : ℝ} (h : HasSubgaussianSqMGFPt μ X K₄) :
    HasSubgaussianSqMGFNbhd μ X (Real.sqrt K₄) := by
  rcases h with ⟨hK₄, hint, hle⟩; have hK₃ : 0 < Real.sqrt K₄ := Real.sqrt_pos.mpr hK₄
  refine ⟨hK₃, fun lam hlam ↦ ?_⟩; set p : ℝ := K₄ * lam ^ 2; have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have h1 := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hK₃).mp hlam) 2
    rw [mul_pow, sq_abs, Real.sq_sqrt hK₄.le] at h1; dsimp [p]; linarith
  have hpt (ω : Ω) : Real.exp (lam ^ 2 * X ω ^ 2) ≤ (1 - p) + p * Real.exp (X ω ^ 2 / K₄) := by
    have hc := convexOn_exp.2 (mem_univ 0) (mem_univ (X ω ^ 2 / K₄))
      (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    exact (Real.exp_le_exp.mpr (by dsimp [p]; field_simp [hK₄.ne']; exact le_rfl)).trans hc
  have hdom : Integrable (fun ω ↦ (1 - p) + p * Real.exp (X ω ^ 2 / K₄)) μ :=
    (integrable_const (1 - p)).add (hint.const_mul p)
  have hint_lam : Integrable (fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2)) μ :=
    hdom.mono' ((((hX.pow 2).aemeasurable.const_mul (lam ^ 2)).exp).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hpt ω))
  refine ⟨hint_lam, (integral_mono hint_lam hdom hpt).trans ?_⟩
  rw [integral_add (integrable_const _) (hint.const_mul p), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  exact (by nlinarith : 1 - p + p * ∫ ω, Real.exp (X ω ^ 2 / K₄) ∂μ ≤ 1 + p).trans
    ((by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans_eq
      (by dsimp [p]; rw [Real.sq_sqrt hK₄.le]))
/-- Quantitative implication `(3) → (4)` with parameter $K_4 = K_3^2 / \log 2$. -/
theorem HasSubgaussianSqMGFNbhd.hasSubgaussianSqMGFPt {K₃ : ℝ}
    (h : HasSubgaussianSqMGFNbhd μ X K₃) : HasSubgaussianSqMGFPt μ X (K₃ ^ 2 / Real.log 2) := by
  rcases h with ⟨hK₃, hnbhd⟩; have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set lam : ℝ := Real.sqrt (Real.log 2) / K₃
  have hspec := hnbhd lam <| (abs_of_nonneg (by positivity)).trans_le <|
    div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr (by linarith [Real.log_two_lt_d9])) hK₃.le
  have hfun : (fun ω ↦ Real.exp (X ω ^ 2 / (K₃ ^ 2 / Real.log 2))) =
      fun ω ↦ Real.exp (lam ^ 2 * X ω ^ 2) := by
    ext ω; dsimp [lam]; rw [div_pow, Real.sq_sqrt hlog2_pos.le]; congr 1
    field_simp [hK₃.ne', hlog2_pos.ne']
  rw [hasSubgaussianSqMGFPt_iff, hfun]; refine ⟨by positivity, hspec.1, hspec.2.trans_eq ?_⟩
  dsimp [lam]; rw [div_pow, Real.sq_sqrt hlog2_pos.le,
    mul_div_cancel₀ _ (pow_ne_zero 2 hK₃.ne'), Real.exp_log zero_lt_two]
/-- Quantitative implication `(4) → (2)` with parameter $K_2 = \sqrt{2 K_4}$. -/
theorem HasSubgaussianSqMGFPt.hasSubgaussianMoments (hX : AEStronglyMeasurable X μ) {K₄ : ℝ}
    (h : HasSubgaussianSqMGFPt μ X K₄) : HasSubgaussianMoments μ X (Real.sqrt (2 * K₄)) := by
  rcases h with ⟨hK₄, hint, hle⟩
  refine ⟨Real.sqrt_pos.mpr (mul_pos two_pos hK₄), fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set a : ℝ := Real.sqrt (K₄ * (p / 2)); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hpt (ω : Ω) : |X ω| ^ p ≤ a ^ p * Real.exp (X ω ^ 2 / K₄) := by
    set u : ℝ := |X ω| / a; have hu : 0 ≤ u := div_nonneg (abs_nonneg _) ha.le
    have h2 := Real.rpow_le_rpow (sq_nonneg u)
      (show u ^ 2 ≤ Real.exp (u ^ 2) by linarith [Real.add_one_le_exp (u ^ 2)]) (half_pos hp_pos).le
    conv_lhs at h2 =>
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu, show ((2 : ℕ) : ℝ) * (p / 2) = p by ring]
    rw [← Real.exp_mul, show u ^ 2 * (p / 2) = X ω ^ 2 / K₄ by
      dsimp [u, a]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
      field_simp [hK₄.ne', hp_pos.ne']] at h2
    exact (by dsimp [u]; rw [← Real.mul_rpow ha.le hu, mul_div_cancel₀ _ ha.ne'] :
      |X ω| ^ p = a ^ p * u ^ p) ▸ mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ha.le p)
  have hint_p : Integrable (fun ω ↦ |X ω| ^ p) μ := (hint.const_mul (a ^ p)).mono'
    ((hX.norm.aemeasurable.pow_const p).aestronglyMeasurable) (ae_of_all _ fun ω ↦
      (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)).trans_le (hpt ω))
  have hmem : MemLp X (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hX (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]; simpa only [Real.norm_eq_abs] using hint_p
  have hint_le : ∫ ω, |X ω| ^ p ∂μ ≤ 2 * a ^ p :=
    (integral_mono hint_p (hint.const_mul (a ^ p)) hpt).trans <| (integral_const_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ha.le p)).trans_eq (mul_comm _ _))
  have h2p := (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ hp hp_pos.le))
    |>.trans_eq (Real.rpow_one 2)
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hint_le (one_div_nonneg.mpr hp_pos.le)
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg ha.le p), ← Real.rpow_mul ha.le,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  refine ⟨hmem, (hrpow.trans (mul_le_mul_of_nonneg_right h2p ha.le)).trans_eq ?_⟩
  rw [show (2 : ℝ) * a = Real.sqrt 4 * Real.sqrt (K₄ * (p / 2)) by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    ← Real.sqrt_mul (by norm_num), show 4 * (K₄ * (p / 2)) = (2 * K₄) * p by ring,
    Real.sqrt_mul (by positivity)]
/-- Quantitative implication `(1) → (2)` on a probability space. -/
theorem HasSubgaussianTail.hasSubgaussianMoments [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) {K₁ : ℝ} (h : HasSubgaussianTail μ X K₁) :
    HasSubgaussianMoments μ X (Real.sqrt 2 * subgaussianTailToNormConst * Real.sqrt K₁) := by
  have h2 := (h.hasSubgaussianSqMGFPt hX).hasSubgaussianMoments hX
  rwa [Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg subgaussianTailToNormConst_pos.le
    (Real.sqrt_nonneg K₁)), ← mul_assoc] at h2
/-- Quantitative implication `(2) → (1)` on a probability space with $K_1 = 8 K_2^2$. -/
theorem HasSubgaussianMoments.hasSubgaussianTail [IsProbabilityMeasure μ] {K₂ : ℝ}
    (h : HasSubgaussianMoments μ X K₂) : HasSubgaussianTail μ X (8 * K₂ ^ 2) := by
  have hK₂ : 0 < K₂ := h.1
  have hmom := (hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp h).2
  refine ⟨by positivity, fun t ht ↦ ?_⟩
  by_cases hsmall : t ^ 2 / (8 * K₂ ^ 2) ≤ Real.log 2
  · have hexp := Real.exp_le_exp.mpr (show -Real.log 2 ≤ -t ^ 2 / (8 * K₂ ^ 2) by
      rw [neg_div]; linarith)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at hexp
    exact measureReal_le_one.trans (by linarith)
  · push Not at hsmall; set p : ℝ := t ^ 2 / (4 * K₂ ^ 2)
    have hp1 : 1 ≤ p := by
      have : t ^ 2 / (4 * K₂ ^ 2) = 2 * (t ^ 2 / (8 * K₂ ^ 2)) := by ring
      dsimp [p]; linarith [Real.log_two_gt_d9]
    have hp_pos : 0 < p := zero_lt_one.trans_le hp1
    have ht_pos : 0 < t := by
      by_contra! ht0; rw [le_antisymm ht0 ht] at hsmall; norm_num at hsmall
      linarith [Real.log_two_gt_d9]
    have hint_p : Integrable (fun ω ↦ |X ω| ^ p) μ := by
      have h1 := (hmom.memLp_ofReal hp1).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp_pos.le] at h1; simpa only [Real.norm_eq_abs] using h1
    have hm_bound : ∫ ω, |X ω| ^ p ∂μ ≤ t ^ p * (2 : ℝ) ^ (-p) :=
      (hmom.integral_abs_rpow_le hp1).trans_eq <| by
        rw [show K₂ * Real.sqrt p = t / 2 by
          dsimp [p]; rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht,
            show (4 * K₂ ^ 2 : ℝ) = (2 * K₂) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          field_simp [hK₂.ne'], div_eq_mul_inv, Real.mul_rpow ht (by positivity),
          ← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two, neg_one_mul]
    have htp := Real.rpow_pos_of_pos ht_pos p
    have hmarkov := measureReal_le_div_of_integrable {ω | t ≤ |X ω|} htp
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (by positivity) hint_p hm_bound
      fun _ hω ↦ Real.rpow_le_rpow ht hω hp_pos.le
    rw [mul_div_cancel_left₀ _ htp.ne', Real.rpow_def_of_pos zero_lt_two] at hmarkov
    have hexp := Real.exp_le_exp.mpr (show Real.log 2 * -p ≤ -t ^ 2 / (8 * K₂ ^ 2) by
      have : -t ^ 2 / (8 * K₂ ^ 2) = -(1 / 2) * p := by dsimp [p]; ring
      nlinarith [Real.log_two_gt_d9])
    exact hmarkov.trans (by linarith [Real.exp_pos (-t ^ 2 / (8 * K₂ ^ 2))])
/-- Quantitative implication `(2) → (3)` on a probability space. -/
theorem HasSubgaussianMoments.hasSubgaussianSqMGFNbhd [IsProbabilityMeasure μ] {K₂ : ℝ}
    (h : HasSubgaussianMoments μ X K₂) :
    HasSubgaussianSqMGFNbhd μ X (subgaussianTailToNormConst * Real.sqrt (8 * K₂ ^ 2)) := by
  have hX := (hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp
    h).2.integrable.aestronglyMeasurable
  have h4 := (h.hasSubgaussianTail.hasSubgaussianSqMGFPt hX).hasSubgaussianSqMGFNbhd hX
  rwa [Real.sqrt_sq (mul_nonneg subgaussianTailToNormConst_pos.le (Real.sqrt_nonneg _))] at h4
/-- Centered quantitative implication `(2) → (5)` with parameter $K_5 = 4 K_2$. -/
theorem HasSubgaussianMoments.hasSubgaussianCenteredMGF_of_integral_eq_zero
    [IsProbabilityMeasure μ] {K₂ : ℝ} (h : HasSubgaussianMoments μ X K₂)
    (hmean : ∫ ω, X ω ∂μ = 0) : HasSubgaussianCenteredMGF μ X (4 * K₂) := by
  have hK₂ : 0 < K₂ := h.1
  have hmgf := ((hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp h).2
    ).hasSubgaussianMGF_of_integral_eq_zero hmean
  exact hasSubgaussianCenteredMGF_iff_hasSubgaussianMGF.mpr ⟨by positivity,
    hasSubgaussianMGF_mono hmgf (by change 32 * K₂ ^ 2 ≤ 2 * (4 * K₂) ^ 2; linarith)⟩
/-- Quantitative implication `(5) → (1)` with parameter $K_1 = 4 K_5^2$. -/
theorem HasSubgaussianCenteredMGF.hasSubgaussianTail {K₅ : ℝ}
    (h : HasSubgaussianCenteredMGF μ X K₅) : HasSubgaussianTail μ X (4 * K₅ ^ 2) := by
  obtain ⟨hK₅, hmgf⟩ := hasSubgaussianCenteredMGF_iff_hasSubgaussianMGF.mp h
  refine ⟨by positivity, fun t ht ↦ (measureReal_abs_ge_le hmgf ht).trans_eq ?_⟩
  change 2 * Real.exp (-t ^ 2 / (2 * (2 * K₅ ^ 2))) = _
  rw [show 2 * (2 * K₅ ^ 2) = 4 * K₅ ^ 2 by ring]
/-- Equivalence of the four general sub-Gaussian characterizations on a probability space. -/
theorem subgaussian_tfae [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    List.TFAE [∃ K₁, HasSubgaussianTail μ X K₁, ∃ K₂, HasSubgaussianMoments μ X K₂,
      ∃ K₃, HasSubgaussianSqMGFNbhd μ X K₃, ∃ K₄, HasSubgaussianSqMGFPt μ X K₄] := by
  refine List.tfae_of_cycle ?_ (fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianTail⟩)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianMoments hX⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianSqMGFNbhd⟩, fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianSqMGFPt⟩⟩
/-- Equivalence of all five sub-Gaussian characterizations for centered random variables. -/
theorem subgaussian_centered_tfae [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    (hmean : ∫ ω, X ω ∂μ = 0) :
    List.TFAE [∃ K₁, HasSubgaussianTail μ X K₁, ∃ K₂, HasSubgaussianMoments μ X K₂,
      ∃ K₃, HasSubgaussianSqMGFNbhd μ X K₃, ∃ K₄, HasSubgaussianSqMGFPt μ X K₄,
      ∃ K₅, HasSubgaussianCenteredMGF μ X K₅] := by
  refine List.tfae_of_cycle ?_ (fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianTail⟩)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianMoments hX⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianSqMGFNbhd⟩, fun ⟨_, h⟩ ↦ ⟨_, h.hasSubgaussianSqMGFPt⟩,
    fun ⟨_, h⟩ ↦ ⟨_, (h.hasSubgaussianMoments hX).hasSubgaussianCenteredMGF_of_integral_eq_zero
      hmean⟩⟩
/-- Counterexample showing that the prefactor `2` in `HasSubgaussianTail` cannot be omitted. -/
theorem rademacher_not_unscaled_subgaussian_tail :
    ¬ ∃ K₁ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      TauCeti.Probability.rademacherMeasure.real {x : ℝ | t ≤ |x|} ≤ Real.exp (-t ^ 2 / K₁) := by
  rintro ⟨K₁, hK₁, htail⟩
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ {x : ℝ | 1 ≤ |x|} := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx; rcases hx with rfl | rfl <;> simp
  have h1 := htail 1 zero_le_one; rw [measureReal_eq_one_of_ae hae] at h1
  linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 ^ 2 : ℝ) < 0) hK₁)]
end Characterizations

/-! ### 2. Sub-Gaussian $\psi_2$-Orlicz Norm API and Structural Properties -/

section SubgaussianNormAPI
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
/-- On a probability space, `IsSubgaussianRV` holds iff $X \in L^{\psi_2}(\mu)$ is measurable. -/
theorem isSubgaussianRV_iff_memOrliczPsi_two [IsProbabilityMeasure μ] :
    IsSubgaussianRV μ X ↔ AEStronglyMeasurable X μ ∧ ProbabilityTheory.MemOrliczPsi 2 X μ := by
  rw [isSubgaussianRV_iff]
  refine and_congr_right fun hX ↦ ⟨fun ⟨K, hK, hint, hle⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have ht : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have ht2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    have he := (integrable_and_integral_exp_sq_div_le_two_iff hX ht).mp ⟨by rwa [ht2], by rwa [ht2]⟩
    exact ProbabilityTheory.memOrliczPsi_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  · set t : ℝ := max (ProbabilityTheory.psiOrliczNorm 2 X μ) 1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have he : ProbabilityTheory.eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal (ProbabilityTheory.memOrliczPsi_iff.mp hmem),
        ← ProbabilityTheory.psiOrliczNorm_def]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    obtain ⟨hint, hle⟩ := (integrable_and_integral_exp_sq_div_le_two_iff hX ht).mpr he
    exact ⟨t ^ 2, sq_pos_of_pos ht, hint, hle⟩
/-- The symmetric Rademacher distribution is sub-Gaussian. -/
theorem rademacher_isSubgaussianRV : IsSubgaussianRV TauCeti.Probability.rademacherMeasure id :=
  isSubgaussianRV_iff_memOrliczPsi_two.mpr ⟨aestronglyMeasurable_id,
    (ProbabilityTheory.memOrliczPsi_id_rademacherMeasure two_pos).1⟩
/-- Extended-norm finiteness characterization of `IsSubgaussianRV` on a probability space. -/
theorem isSubgaussianRV_iff_eOrliczPsiNorm_lt_top [IsProbabilityMeasure μ] :
    IsSubgaussianRV μ X ↔ AEStronglyMeasurable X μ ∧ ProbabilityTheory.eOrliczPsiNorm 2 X μ < ⊤ :=
  by rw [isSubgaussianRV_iff_memOrliczPsi_two, ProbabilityTheory.memOrliczPsi_iff_lt_top]
@[simp] theorem subgaussianPsi2Norm_nonneg (μ : Measure Ω) (X : Ω → ℝ) :
    0 ≤ subgaussianPsi2Norm μ X := by
  rw [subgaussianPsi2Norm_def]; exact ProbabilityTheory.psiOrliczNorm_nonneg 2 X μ
/-- Infimum formula $\|X\|_{\psi_2} = \inf \{t > 0 \mid \mathbb{E}[\exp(X^2 / t^2)] \le 2\}$. -/
theorem subgaussianPsi2Norm_eq_sInf [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) :
    subgaussianPsi2Norm μ X = sInf {t : ℝ | 0 < t ∧
      Integrable (fun ω ↦ Real.exp (X ω ^ 2 / t ^ 2)) μ ∧
        ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂μ ≤ 2} := by
  obtain ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h
  let σ : ℝ := subgaussianPsi2Norm μ X; have hσ_nn : 0 ≤ σ := subgaussianPsi2Norm_nonneg μ X
  have he_eq : ProbabilityTheory.eOrliczPsiNorm 2 X μ = ENNReal.ofReal σ := by
    dsimp [σ]; rw [subgaussianPsi2Norm_def, ProbabilityTheory.psiOrliczNorm_def,
      ENNReal.ofReal_toReal (ProbabilityTheory.memOrliczPsi_iff.mp hmem)]
  set S : Set ℝ := {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (X ω ^ 2 / t ^ 2)) μ ∧
    ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂μ ≤ 2}
  have hS_iff (t : ℝ) : t ∈ S ↔ 0 < t ∧ σ ≤ t :=
    and_congr_right fun ht ↦ (integrable_and_integral_exp_sq_div_le_two_iff hX ht).trans
      (by rw [he_eq, ENNReal.ofReal_le_ofReal_iff ht.le])
  exact le_antisymm (le_csInf ⟨σ + 1, (hS_iff (σ + 1)).mpr ⟨by linarith, by linarith⟩⟩
    fun t ht ↦ ((hS_iff t).mp ht).2) (le_of_forall_pos_lt_add fun ε hε ↦
      (csInf_le ⟨σ, fun t ht ↦ ((hS_iff t).mp ht).2⟩
        ((hS_iff (σ + ε / 2)).mpr ⟨by linarith, by linarith⟩)).trans_lt (by linarith))
/-- If $X = 0$ almost surely, then $\|X\|_{\psi_2} = 0$. -/
theorem subgaussianPsi2Norm_eq_zero_of_ae_eq_zero (h : X =ᵐ[μ] 0) : subgaussianPsi2Norm μ X = 0 :=
  by rw [subgaussianPsi2Norm_def, ProbabilityTheory.psiOrliczNorm_congr_ae h,
       ProbabilityTheory.psiOrliczNorm_zero two_pos]
/-- For sub-Gaussian $X$ on a probability space, $\|X\|_{\psi_2} = 0$ iff $X = 0$ almost surely. -/
theorem subgaussianPsi2Norm_eq_zero_iff_ae_eq_zero [IsProbabilityMeasure μ]
    (h : IsSubgaussianRV μ X) : subgaussianPsi2Norm μ X = 0 ↔ X =ᵐ[μ] 0 := by
  obtain ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h
  rw [subgaussianPsi2Norm_def, ProbabilityTheory.psiOrliczNorm_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (ProbabilityTheory.memOrliczPsi_iff.mp hmem),
    ProbabilityTheory.eOrliczPsiNorm_eq_zero_iff two_pos hX]
/-- Positivity $\|X\|_{\psi_2} > 0$ when $X$ is sub-Gaussian and $\mathbb{P}(X^2 > 0) > 0$. -/
theorem subgaussianPsi2Norm_pos_of_measure_sq_pos [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X)
    (hpos : 0 < μ.real {ω | 0 < X ω ^ 2}) : 0 < subgaussianPsi2Norm μ X := by
  refine lt_of_le_of_ne (subgaussianPsi2Norm_nonneg μ X) fun h0 ↦ ?_
  have hnull : μ {ω | 0 < X ω ^ 2} = 0 := measure_mono_null (t := {ω | X ω ≠ 0})
    (fun _ (hω : 0 < X _ ^ 2) hX0 ↦ by simp [hX0] at hω)
    (ae_iff.mp ((subgaussianPsi2Norm_eq_zero_iff_ae_eq_zero h).mp h0.symm))
  simp [measureReal_def, hnull] at hpos
/-- Almost-surely bounded random variables ($|Y| \le a$ a.e. with $a \ge 0$) are sub-Gaussian. -/
theorem isSubgaussianRV_of_ae_abs_le [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ)
    {a : ℝ} (ha : 0 ≤ a) (hbdd : ∀ᵐ ω ∂μ, |Y ω| ≤ a) : IsSubgaussianRV μ Y := by
  refine isSubgaussianRV_iff_memOrliczPsi_two.mpr ⟨hY, ProbabilityTheory.memOrliczPsi_iff.mpr ?_⟩
  have hle := ProbabilityTheory.eOrliczPsiNorm_mono_ae two_pos
    (Y := fun _ : Ω ↦ a) (hbdd.mono fun _ hω ↦ hω.trans_eq (abs_of_nonneg ha).symm)
  rw [ProbabilityTheory.eOrliczPsiNorm_const two_pos a μ] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
/-- Explicit $\psi_2$-norm bound $\|Y\|_{\psi_2} \le a / \sqrt{\log 2}$ when $|Y| \le a$ a.e. -/
theorem subgaussianPsi2Norm_le_of_ae_abs_le [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a)
    (hbdd : ∀ᵐ ω ∂μ, |Y ω| ≤ a) : subgaussianPsi2Norm μ Y ≤ a / Real.sqrt (Real.log 2) := by
  rw [subgaussianPsi2Norm_def]
  have hconst_mem : ProbabilityTheory.MemOrliczPsi 2 (fun _ : Ω ↦ a) μ := by
    rw [ProbabilityTheory.memOrliczPsi_iff, ProbabilityTheory.eOrliczPsiNorm_const two_pos]
    exact ENNReal.ofReal_ne_top
  have hle := ProbabilityTheory.psiOrliczNorm_mono_ae two_pos hconst_mem
    (hbdd.mono fun _ hω ↦ hω.trans_eq (abs_of_nonneg ha).symm)
  rwa [ProbabilityTheory.psiOrliczNorm_const two_pos a μ, abs_of_nonneg ha,
    ← Real.sqrt_eq_rpow] at hle
/-- Every sub-Gaussian random variable on a probability space belongs to $L^p(\mu)$. -/
theorem IsSubgaussianRV.memLp [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) (p : ℝ≥0) :
    MemLp X (p : ℝ≥0∞) μ :=
  let ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h; hmem.memLp two_pos hX p
/-- Every sub-Gaussian random variable on a probability space is in $L^2(\mu)$. -/
theorem IsSubgaussianRV.memLp_two [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) :
    MemLp X 2 μ := by simpa using h.memLp 2
/-- Every sub-Gaussian random variable on a probability space is Bochner integrable. -/
theorem IsSubgaussianRV.integrable [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) :
    Integrable X μ :=
  let ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h; hmem.integrable two_pos hX
/-- Closure of `IsSubgaussianRV` under addition on a probability space. -/
theorem IsSubgaussianRV.add [IsProbabilityMeasure μ] (hX : IsSubgaussianRV μ X)
    (hY : IsSubgaussianRV μ Y) : IsSubgaussianRV μ (fun ω ↦ X ω + Y ω) := by
  obtain ⟨hXm, _, hX4⟩ := isSubgaussianRV_iff_exists_hasSubgaussianSqMGFPt.mp hX
  obtain ⟨hYm, _, hY4⟩ := isSubgaussianRV_iff_exists_hasSubgaussianSqMGFPt.mp hY
  have hmX :=
    hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp (hX4.hasSubgaussianMoments hXm)
  have hmY :=
    hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp (hY4.hasSubgaussianMoments hYm)
  have hsum := hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mpr
    ⟨add_pos hmX.1 hmY.1, hmX.2.add hmY.2⟩
  exact isSubgaussianRV_iff_exists_hasSubgaussianSqMGFPt.mpr
    ⟨hXm.add hYm, _, hsum.hasSubgaussianTail.hasSubgaussianSqMGFPt (hXm.add hYm)⟩
/-- Centering stability: $X - \mathbb{E}[X]$ is sub-Gaussian when $X$ is sub-Gaussian. -/
theorem IsSubgaussianRV.sub_integral [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) :
    IsSubgaussianRV μ (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) :=
  have hconst : IsSubgaussianRV μ (fun _ : Ω ↦ -(∫ ω', X ω' ∂μ)) :=
    isSubgaussianRV_of_ae_abs_le aestronglyMeasurable_const (abs_nonneg (∫ ω', X ω' ∂μ))
      (ae_of_all _ fun _ ↦ by simp)
  by simpa only [sub_eq_add_neg] using h.add hconst
/-- Scalar-multiplication closure of `IsSubgaussianRV` on a probability space. -/
theorem IsSubgaussianRV.const_mul [IsProbabilityMeasure μ] (h : IsSubgaussianRV μ X) (c : ℝ) :
    IsSubgaussianRV μ (fun ω ↦ c * X ω) := by
  obtain ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h
  refine isSubgaussianRV_iff_memOrliczPsi_two.mpr ⟨hX.const_mul c,
    ProbabilityTheory.memOrliczPsi_iff.mpr ?_⟩
  rw [ProbabilityTheory.eOrliczPsiNorm_const_mul two_pos]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ProbabilityTheory.memOrliczPsi_iff.mp hmem)
/-- Positive homogeneity $\|\lambda X\|_{\psi_2} = |\lambda| \|X\|_{\psi_2}$. -/
@[simp] theorem subgaussianPsi2Norm_const_mul (μ : Measure Ω) (c : ℝ) (X : Ω → ℝ) :
    subgaussianPsi2Norm μ (fun ω ↦ c * X ω) = |c| * subgaussianPsi2Norm μ X := by
  rw [subgaussianPsi2Norm_def, subgaussianPsi2Norm_def,
    ProbabilityTheory.psiOrliczNorm_const_mul two_pos]
/-- Universal variance-proxy factor converting $\|X\|_{\psi_2}^2$ into `HasSubgaussianMGF`. -/
def subgaussianCenteredMGFConst : ℝ≥0 := 64
theorem subgaussianCenteredMGFConst_def : subgaussianCenteredMGFConst = 64 := by rfl
theorem subgaussianCenteredMGFConst_pos : 0 < subgaussianCenteredMGFConst := by
  rw [subgaussianCenteredMGFConst_def]; norm_num
/-- Quantitative centered MGF bridge for sub-Gaussian random variables with $\int X\,d\mu = 0$. -/
theorem hasSubgaussianMGF_of_isSubgaussianRV_of_integral_eq_zero [IsProbabilityMeasure μ]
    (h : IsSubgaussianRV μ X) (hmean : ∫ ω, X ω ∂μ = 0) :
    ProbabilityTheory.HasSubgaussianMGF X
      (subgaussianCenteredMGFConst * Real.toNNReal (subgaussianPsi2Norm μ X ^ 2)) μ := by
  let σ : ℝ := subgaussianPsi2Norm μ X
  rcases eq_or_lt_of_le (subgaussianPsi2Norm_nonneg μ X) with h0 | hσ_pos
  · have hae : X =ᵐ[μ] 0 := (subgaussianPsi2Norm_eq_zero_iff_ae_eq_zero h).mp h0.symm
    have hc0 : subgaussianCenteredMGFConst * Real.toNNReal (σ ^ 2) = 0 := by
      dsimp [σ]; rw [← h0]; simp
    rw [hc0]; exact (ProbabilityTheory.HasSubgaussianMGF.zero (μ := μ)).congr hae.symm
  · obtain ⟨hX, hmem⟩ := isSubgaussianRV_iff_memOrliczPsi_two.mp h
    have he : ProbabilityTheory.eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal σ := by
      dsimp [σ]; rw [subgaussianPsi2Norm_def, ProbabilityTheory.psiOrliczNorm_def,
        ENNReal.ofReal_toReal (ProbabilityTheory.memOrliczPsi_iff.mp hmem)]
    have hpt : HasSubgaussianSqMGFPt μ X (σ ^ 2) :=
      ⟨sq_pos_of_pos hσ_pos, (integrable_and_integral_exp_sq_div_le_two_iff hX hσ_pos).mpr he⟩
    have hmgf := ((hasSubgaussianMoments_iff_isSubgaussianMomentBounded.mp
      (hpt.hasSubgaussianMoments hX)).2).hasSubgaussianMGF_of_integral_eq_zero hmean
    refine hasSubgaussianMGF_mono hmgf ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), subgaussianCenteredMGFConst_def,
      NNReal.coe_ofNat]; change 32 * (Real.sqrt (2 * σ ^ 2)) ^ 2 ≤ 64 * σ ^ 2
    rw [Real.sq_sqrt (by positivity)]; linarith
end SubgaussianNormAPI

/-! ### 3. Infinitely-Often Events and Almost-Sure Square-Summability -/

section InfinitelyOften
/-- Event $\{A_n \text{ i.o.}\} = \limsup_{n \to \infty} A_n$ that infinitely many $A_n$ occur. -/
def infinitelyOften {Ω : Type*} (A : ℕ → Set Ω) : Set Ω := Filter.limsup A Filter.atTop
theorem infinitelyOften_def {Ω : Type*} (A : ℕ → Set Ω) :
    infinitelyOften A = Filter.limsup A Filter.atTop := by rfl
/-- Zero-indexed and one-indexed intersection-of-unions representations of `infinitelyOften`. -/
theorem infinitelyOften_eq_iInter_iUnion {Ω : Type*} (A : ℕ → Set Ω) :
    infinitelyOften A = (⋂ n : ℕ, ⋃ k ≥ n, A k) ∧
      infinitelyOften A = (⋂ n ≥ (1 : ℕ), ⋃ k ≥ n, A k) := by
  have h0 : infinitelyOften A = ⋂ n : ℕ, ⋃ k ≥ n, A k := by
    rw [infinitelyOften_def, Filter.limsup_eq_iInf_iSup_of_nat]; simp
  refine ⟨h0, h0.trans ?_⟩; ext ω; simp only [Set.mem_iInter, Set.mem_iUnion]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨k, _, hk⟩ := h 1 le_rfl; exact ⟨k, Nat.zero_le k, hk⟩
  · exact h n (Nat.one_le_iff_ne_zero.mpr hn)
@[simp] theorem mem_infinitelyOften_iff {Ω : Type*} {A : ℕ → Set Ω} {ω : Ω} :
    ω ∈ infinitelyOften A ↔ ∃ᶠ k in Filter.atTop, ω ∈ A k := by
  rw [(infinitelyOften_eq_iInter_iUnion A).1, Filter.frequently_atTop]; simp
/-- Convergence of $\sum_{t=1}^\infty t^{-(1 + 0.5 \varepsilon)}$ for every $\varepsilon > 0$. -/
theorem summable_one_div_rpow_one_add_half_mul {ε : ℝ} (hε : 0 < ε) :
    Summable (fun t : ℕ ↦ 1 / ((t : ℝ) ^ (1 + 0.5 * ε))) ∧
      Summable (fun t : ℕ ↦ 1 / (((t + 1 : ℕ) : ℝ) ^ (1 + 0.5 * ε))) :=
  have hs := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + 0.5 * ε)
  ⟨hs, (summable_nat_add_iff 1).mpr hs⟩
/-- Almost-sure square-summability $\sum_t \|\delta_t\|^2 < \infty$ when i.o. event is null. -/
theorem ae_summable_norm_sq_of_measure_infinitelyOften_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℕ → Ω → E} {ε C : ℝ}
    (hε : 0 < ε) (hio : μ (infinitelyOften
      (fun t : ℕ ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) < ‖δ t ω‖})) = 0) :
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦ ‖δ t ω‖ ^ 2)) ∧
      μ.real {ω | Summable (fun t : ℕ ↦ ‖δ t ω‖ ^ 2)} = 1 := by
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun t : ℕ ↦ ‖δ t ω‖ ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr hio] with ω hω
    change ω ∉ infinitelyOften _ at hω
    rw [mem_infinitelyOften_iff, Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨K, hK⟩ := hω; rw [← summable_nat_add_iff (K + 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
      (((summable_nat_add_iff (K + 1)).mpr
        (summable_one_div_rpow_one_add_half_mul hε).1).mul_left ((max C 0) ^ 2))
    have ht_pos : 0 < ((t + (K + 1) : ℕ) : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((not_lt.mp (hK (t + (K + 1)) (by omega))).trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg ht_pos.le _))) 2
    rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul ht_pos.le,
      show (0.5 + 0.25 * ε) * ((2 : ℕ) : ℝ) = 1 + 0.5 * ε by push_cast; ring] at hsq
    exact hsq.trans_eq (div_eq_mul_one_div _ _)
  exact ⟨hae_sum, measureReal_eq_one_of_ae hae_sum⟩
end InfinitelyOften

/-! ### 4. General Hoeffding's Inequality -/

section GeneralHoeffding
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Explicit universal positive constant $c = 1 / 128$ in General Hoeffding's inequality. -/
def generalHoeffdingConst : ℝ := (2 * (subgaussianCenteredMGFConst : ℝ))⁻¹
theorem generalHoeffdingConst_def :
    generalHoeffdingConst = (2 * (subgaussianCenteredMGFConst : ℝ))⁻¹ := by rfl
theorem generalHoeffdingConst_pos : 0 < generalHoeffdingConst := by
  rw [generalHoeffdingConst_def, subgaussianCenteredMGFConst_def]; norm_num
/-- Positivity-guarded General Hoeffding's inequality when $\sum_{i \in s} \|X_i\|_{\psi_2}^2 > 0$.
-/
theorem general_hoeffding_ineq_of_pos {ι : Type*} {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ) (hsubG : ∀ i ∈ s, IsSubgaussianRV μ (X i))
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hpos : 0 < ∑ i ∈ s, subgaussianPsi2Norm μ (X i) ^ 2)
    {k : ℝ} (hk : 0 ≤ k) :
    μ.real {ω | k ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-generalHoeffdingConst * k ^ 2 / ∑ i ∈ s, subgaussianPsi2Norm μ (X i) ^ 2) := by
  let c : ι → ℝ≥0 := fun i ↦
    subgaussianCenteredMGFConst * Real.toNNReal (subgaussianPsi2Norm μ (X i) ^ 2)
  have hsum_mgf := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun (s := s) (c := c) hindep
    fun i hi ↦ hasSubgaussianMGF_of_isSubgaussianRV_of_integral_eq_zero (hsubG i hi) (hmean i hi)
  have hcsum : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) =
      (subgaussianCenteredMGFConst : ℝ) * ∑ i ∈ s, subgaussianPsi2Norm μ (X i) ^ 2 := by
    rw [NNReal.coe_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [c]; rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
  have hc_ne : (subgaussianCenteredMGFConst : ℝ) ≠ 0 := by
    rw [subgaussianCenteredMGFConst_def]; norm_num
  exact (measureReal_abs_ge_le hsum_mgf hk).trans_eq (by
    congr 2; rw [hcsum, generalHoeffdingConst_def]; field_simp [hpos.ne', hc_ne])
/-- General Hoeffding's inequality over a finite index set $s$, valid for all $k \ge 0$. -/
theorem general_hoeffding_ineq {ι : Type*} {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ) (hsubG : ∀ i ∈ s, IsSubgaussianRV μ (X i))
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) {k : ℝ} (hk : 0 ≤ k) :
    μ.real {ω | k < |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-generalHoeffdingConst * k ^ 2 / ∑ i ∈ s, subgaussianPsi2Norm μ (X i) ^ 2) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ s) ↦
    sq_nonneg (subgaussianPsi2Norm μ (X i))) with h0 | hpos
  · have hall : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 := fun i hi ↦
      (subgaussianPsi2Norm_eq_zero_iff_ae_eq_zero (hsubG i hi)).mp (sq_eq_zero_iff.mp
        (le_antisymm ((Finset.single_le_sum (f := fun j ↦ subgaussianPsi2Norm μ (X j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hi).trans_eq h0.symm) (sq_nonneg _)))
    have hsum_ae : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset s).mpr hall] with _ hω
      exact Finset.sum_eq_zero hω
    have hnull : μ {ω | k < |∑ i ∈ s, X i ω|} = 0 := measure_mono_null
      (t := {ω | ∑ i ∈ s, X i ω ≠ 0}) (fun _ (hω : k < |∑ i ∈ s, X i _|) hz ↦ by
        rw [hz, abs_zero] at hω; linarith) (ae_iff.mp hsum_ae)
    simp only [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · have hsub : {ω | k < |∑ i ∈ s, X i ω|} ⊆ {ω | k ≤ |∑ i ∈ s, X i ω|} :=
      fun _ (hω : k < |∑ i ∈ s, X i _|) ↦ hω.le
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (general_hoeffding_ineq_of_pos hindep hsubG hmean hpos hk)
/-- One-indexed specialization of General Hoeffding's inequality for $\sum_{i=1}^m X_i$. -/
theorem general_hoeffding_ineq_Icc (m : ℕ) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hsubG : ∀ i ∈ Finset.Icc 1 m, IsSubgaussianRV μ (X i))
    (hmean : ∀ i ∈ Finset.Icc 1 m, ∫ ω, X i ω ∂μ = 0) {k : ℝ} (hk : 0 ≤ k) :
    μ.real {ω | k < |∑ i ∈ Finset.Icc 1 m, X i ω|} ≤ 2 * Real.exp
      (-generalHoeffdingConst * k ^ 2 / ∑ i ∈ Finset.Icc 1 m, subgaussianPsi2Norm μ (X i) ^ 2) :=
  general_hoeffding_ineq hindep hsubG hmean hk
/-- `Fin m`-indexed specialization of General Hoeffding's inequality. -/
theorem general_hoeffding_ineq_fin {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ) (hsubG : ∀ i : Fin m, IsSubgaussianRV μ (X i))
    (hmean : ∀ i : Fin m, ∫ ω, X i ω ∂μ = 0) {k : ℝ} (hk : 0 ≤ k) :
    μ.real {ω | k < |∑ i : Fin m, X i ω|} ≤
      2 * Real.exp (-generalHoeffdingConst * k ^ 2 / ∑ i : Fin m, subgaussianPsi2Norm μ (X i) ^ 2)
  := general_hoeffding_ineq hindep (fun i _ ↦ hsubG i) (fun i _ ↦ hmean i) hk
end GeneralHoeffding

/-! ### 5. Bounded Hoeffding's Inequality -/

section BoundedHoeffding
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Bounded Hoeffding's inequality for independent random variables valued a.s. in $[a, b]$. -/
theorem bounded_hoeffding_ineq {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a < b) {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ i ∈ Finset.Icc 1 m, AEMeasurable (X i) μ)
    (hbdd : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) {k : ℝ} (hk : 0 < k) :
    μ.real {ω | k < |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 m, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(2 * (m : ℝ) * k ^ 2) / (b - a) ^ 2) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep := hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  set c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hsum_mgf : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Y i ω)
      (∑ _i ∈ Finset.Icc 1 m, c₀) μ :=
    ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hY_indep fun i hi ↦
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbdd i hi)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm; have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsub : {ω | k < |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 m, Y i ω|} ⊆
      {ω | (m : ℝ) * k ≤ |∑ i ∈ Finset.Icc 1 m, Y i ω|} :=
    fun ω (hω : k < |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 m, Y i ω|) ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)] at hω; exact ((lt_inv_mul_iff₀ hm_pos).mp hω).le
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_abs_ge_le hsum_mgf (by positivity)).trans_eq ?_)
  congr 2; have hc_coe : (c₀ : ℝ) = (b - a) ^ 2 / 4 := by simp [c₀, abs_of_pos hba_pos]; ring
  rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, hc_coe]; field_simp [hm_pos.ne', hba_pos.ne']; ring
/-- Common-mean specialization of Bounded Hoeffding's inequality when $\mathbb{E}[X_i] = \mu_0$. -/
theorem bounded_hoeffding_ineq_const_mean {m : ℕ} (hm : 0 < m) {a b μ₀ : ℝ} (hab : a < b)
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ i ∈ Finset.Icc 1 m, AEMeasurable (X i) μ)
    (hbdd : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i ∈ Finset.Icc 1 m, ∫ ω, X i ω ∂μ = μ₀) {k : ℝ} (hk : 0 < k) :
    μ.real {ω | k < |(m : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 m, X i ω) - μ₀|} ≤
      2 * Real.exp (-(2 * (m : ℝ) * k ^ 2) / (b - a) ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hset : {ω | k < |(m : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 m, X i ω) - μ₀|} =
      {ω | k < |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 m, (X i ω - ∫ ω', X i ω' ∂μ)|} := by
    ext ω
    have hsum : ∑ i ∈ Finset.Icc 1 m, (X i ω - ∫ ω', X i ω' ∂μ) =
        (∑ i ∈ Finset.Icc 1 m, X i ω) - (m : ℝ) * μ₀ := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hmean i hi], Finset.sum_sub_distrib,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum, mul_sub, inv_mul_cancel_left₀ hm_ne]
  rw [hset]; exact bounded_hoeffding_ineq hm hab hindep hmeas hbdd hk
end BoundedHoeffding

/-! ### 6. First Borel–Cantelli Theorem -/

section BorelCantelli
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
/-- First Borel–Cantelli theorem for `infinitelyOften` under summability of $\mathbb{P}(A_i)$. -/
theorem borel_cantelli_infinitelyOften (hsum : Summable (fun i : ℕ ↦ μ.real (A i))) :
    μ (infinitelyOften A) = 0 ∧ μ.real (infinitelyOften A) = 0 ∧
      (∀ᵐ ω ∂μ, ∀ᶠ k in Filter.atTop, ω ∉ A k) := by
  have hm : μ (infinitelyOften A) = 0 := by
    rw [infinitelyOften_def]
    exact ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
  have hr : μ.real (infinitelyOften A) = 0 := by
    rw [infinitelyOften_def]; exact ProbabilityTheory.measureReal_limsup_eq_zero_of_summable hsum
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ k in Filter.atTop, ω ∉ A k := by
    filter_upwards [compl_mem_ae_iff.mpr hm] with ω hω
    change ω ∉ infinitelyOften A at hω
    simpa [mem_infinitelyOften_iff, Filter.not_frequently] using hω
  exact ⟨hm, hr, hae⟩
/-- One-indexed Borel–Cantelli theorem under summability of $\sum_{i=1}^\infty \mathbb{P}(A_i)$. -/
theorem borel_cantelli_infinitelyOften_succ (hsum : Summable (fun i : ℕ ↦ μ.real (A (i + 1)))) :
    μ (infinitelyOften A) = 0 ∧ μ.real (infinitelyOften A) = 0 ∧
      (∀ᵐ ω ∂μ, ∀ᶠ k in Filter.atTop, ω ∉ A k) :=
  borel_cantelli_infinitelyOften ((summable_nat_add_iff 1).mp hsum)
end BorelCantelli

end Papers.arxiv_2305_01055

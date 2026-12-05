module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_02908/README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2301_02908.Porosity

/-!
# Non-$\sigma$-Porous Subsets of General Lebesgue Spaces

This module formalizes Theorem 2.3, Remark 2.4, Corollary 2.5, Corollary 2.6 (on counting
measure), and Theorem 2.7 from
Section 2 of Ivković, Öztop, and Tabatabaie, *Dynamical Properties and Some Classes of Non-porous
Subsets of Lebesgue Spaces* (`arXiv:2301.02908v1`).

The sequence-space realization of Corollary 2.6 on Mathlib's `lp` carrier and Remark 2.8 on
$c_0(\Omega) = C_0(\Omega, \mathbb{C})$ are formalized in
`Papers.arxiv_2301_02908.SequenceSpaces`.

## Main declarations

* `Papers.arxiv_2301_02908.gammaSetLp`, `Papers.arxiv_2301_02908.gammaSetLpUniv`: the lower
  envelope sets $\Gamma_g := \{f \in L^p(\Omega, \mu) : |f| \ge |g|\chi_A \text{ a.e.}\}$ and
  $\{f \in L^p(\Omega, \mu) : |f| \ge |g| \text{ a.e.}\}$.
* `Papers.arxiv_2301_02908.HasPointwiseLpBound`: Condition (2.1),
  $|f|\chi_A \le \|f\|_p$ a.e. for all $f \in L^p(\Omega, \mu)$.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_gammaSetLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetLp`: Theorem 2.3.
* `Papers.arxiv_2301_02908.memLp_top_of_hasPointwiseLpBound_univ`,
  `Papers.arxiv_2301_02908.one_le_measure_of_hasPointwiseLpBound_univ`: Remark 2.4.
* `Papers.arxiv_2301_02908.weightedPointMeasure`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetLpUniv_weightedPointMeasure`: Corollary 2.5.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetLpUniv_count`: Corollary 2.6 on
  $L^p(\Omega, \text{count})$.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_gammaSetLinfty`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetLinfty`: Theorem 2.7 on
  $L^\infty(\Omega, \mu)$.

## Source correspondence

* `main.tex`:
  * Theorem 2.3 (`\label{thm1}`, lines 101–199)
  * Remark 2.4 (`\label{alpha}`, lines 201–210)
  * Corollary 2.5 (`\label{corw}`, lines 215–224)
  * Corollary 2.6 (lines 228–232)
  * Theorem 2.7 (`\label{thm2}`, lines 236–252)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02908

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Lower-Envelope Sets $\Gamma_g$ and Condition (2.1) -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The lower-envelope subset
$\Gamma_g := \{f \in L^p(\Omega, \mu) : |f| \ge |g|\chi_A \text{ a.e.}\}$
from Theorem 2.3. -/
def gammaSetLp (p : ℝ≥0∞) (μ : Measure Ω) (A : Set Ω) (g : Ω → ℂ) : Set (Lp ℂ p μ) :=
  {f : Lp ℂ p μ | ∀ᵐ x ∂μ, ‖A.indicator g x‖ ≤ ‖f x‖}

/-- Defining formula for `gammaSetLp`. -/
theorem gammaSetLp_def (p : ℝ≥0∞) (μ : Measure Ω) (A : Set Ω) (g : Ω → ℂ) :
    gammaSetLp p μ A g = {f : Lp ℂ p μ | ∀ᵐ x ∂μ, ‖A.indicator g x‖ ≤ ‖f x‖} :=
  rfl

/-- Membership characterization for `gammaSetLp`. -/
@[simp, grind =]
theorem mem_gammaSetLp_iff {p : ℝ≥0∞} {μ : Measure Ω} {A : Set Ω} {g : Ω → ℂ} {f : Lp ℂ p μ} :
    f ∈ gammaSetLp p μ A g ↔ ∀ᵐ x ∂μ, ‖A.indicator g x‖ ≤ ‖f x‖ :=
  Iff.rfl

/-- The full-space lower-envelope subset
$\Gamma_g := \{f \in L^p(\Omega, \mu) : |f| \ge |g| \text{ a.e.}\}$ from Corollaries 2.5–2.6 and
Theorem 2.7. -/
def gammaSetLpUniv (p : ℝ≥0∞) (μ : Measure Ω) (g : Lp ℂ p μ) : Set (Lp ℂ p μ) :=
  {f : Lp ℂ p μ | ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖}

/-- Defining formula for `gammaSetLpUniv`. -/
theorem gammaSetLpUniv_def (p : ℝ≥0∞) (μ : Measure Ω) (g : Lp ℂ p μ) :
    gammaSetLpUniv p μ g = {f : Lp ℂ p μ | ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖} :=
  rfl

/-- Membership characterization for `gammaSetLpUniv`. -/
@[simp, grind =]
theorem mem_gammaSetLpUniv_iff {p : ℝ≥0∞} {μ : Measure Ω} {g f : Lp ℂ p μ} :
    f ∈ gammaSetLpUniv p μ g ↔ ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖ :=
  Iff.rfl

/-- `gammaSetLpUniv p μ g` coincides with `gammaSetLp p μ Set.univ (⇑g)`. -/
theorem gammaSetLpUniv_eq_gammaSetLp (p : ℝ≥0∞) (μ : Measure Ω) (g : Lp ℂ p μ) :
    gammaSetLpUniv p μ g = gammaSetLp p μ Set.univ (⇑g) := by
  ext f
  simp [gammaSetLpUniv_def, gammaSetLp_def]

/-- **Condition (2.1)**: for every $f \in L^p(\Omega, \mu)$,
$|f|\chi_A \le \|f\|_p$ holds $\mu$-almost everywhere. -/
def HasPointwiseLpBound (p : ℝ≥0∞) (μ : Measure Ω) (A : Set Ω) : Prop :=
  ∀ f : Lp ℂ p μ, ∀ᵐ x ∂μ, ‖A.indicator (⇑f) x‖ ≤ ‖f‖

/-- Defining formula for `HasPointwiseLpBound`. -/
theorem hasPointwiseLpBound_def (p : ℝ≥0∞) (μ : Measure Ω) (A : Set Ω) :
    HasPointwiseLpBound p μ A = (∀ f : Lp ℂ p μ, ∀ᵐ x ∂μ, ‖A.indicator (⇑f) x‖ ≤ ‖f‖) :=
  rfl

/-- Unpacking equivalence for `HasPointwiseLpBound`. -/
@[simp, grind =]
theorem hasPointwiseLpBound_iff {p : ℝ≥0∞} {μ : Measure Ω} {A : Set Ω} :
    HasPointwiseLpBound p μ A ↔ ∀ f : Lp ℂ p μ, ∀ᵐ x ∂μ, ‖A.indicator (⇑f) x‖ ≤ ‖f‖ :=
  Iff.rfl

end Definitions

/-! ### Phase Sign Helper for Complex Functions -/

section PhaseHelper

/-- Unit-modulus phase factor $\eta(z) = z / |z|$ for $z \neq 0$ and $\eta(0) = 1$, used in the
proofs of Theorem 2.3 (line 132), Theorem 2.7 (line 246), and Theorem 2.9 (line 322). -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- `unitPhase z` always has norm $1$. -/
@[simp]
theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  dsimp only [unitPhase]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

/-- Polar identity `‖z‖ * unitPhase z = z`. -/
theorem mul_unitPhase_eq_self (z : ℂ) : (‖z‖ : ℂ) * unitPhase z = z := by
  dsimp only [unitPhase]
  split_ifs with hz
  · simp [hz]
  · have hne : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hz
    exact mul_div_cancel₀ z hne

/-- Shifting the modulus by $\delta$ along `unitPhase z` changes $z$ by
$\delta \cdot \text{unitPhase}(z)$. -/
theorem add_mul_unitPhase_sub_self (z : ℂ) (δ : ℝ) :
    ((‖z‖ + δ : ℝ) : ℂ) * unitPhase z - z = (δ : ℂ) * unitPhase z := by
  push_cast
  rw [add_mul, mul_unitPhase_eq_self, add_sub_cancel_left]

/-- Norm of the radial shift `((‖z‖ + δ) * unitPhase z) - z` for $\delta \ge 0$. -/
theorem norm_add_mul_unitPhase_sub_self (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖((‖z‖ + δ : ℝ) : ℂ) * unitPhase z - z‖ = δ := by
  rw [add_mul_unitPhase_sub_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ,
    norm_unitPhase, mul_one]

/-- Norm of the radially shifted complex number `(‖z‖ + δ) * unitPhase z` for $\delta \ge 0$. -/
theorem norm_add_mul_unitPhase (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖((‖z‖ + δ : ℝ) : ℂ) * unitPhase z‖ = ‖z‖ + δ := by
  have h0 : 0 ≤ ‖z‖ + δ := add_nonneg (norm_nonneg z) hδ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_unitPhase, mul_one]

/-- `unitPhase : ℂ → ℂ` is Borel measurable. -/
theorem measurable_unitPhase : Measurable unitPhase :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

/-- Composition of `unitPhase` with an `AEStronglyMeasurable` complex function is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_unitPhase_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x ↦ unitPhase (f x)) μ :=
  (measurable_unitPhase.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

end PhaseHelper

/-! ### Theorem 2.7: Non-$\sigma$-Porosity in $L^\infty(\Omega, \mu)$ -/

section Theorem27

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

local instance instFactOneLeTop : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private lemma isClosed_gammaSetLpUniv_top (g : Lp ℂ ⊤ μ) :
    IsClosed (gammaSetLpUniv ⊤ μ g) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf
  rw [mem_gammaSetLpUniv_iff]
  have hdiff : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖u n x - f x‖ ≤ ‖u n - f‖ := by
    intro n
    have hcoe : (⇑(u n - f) : Ω → ℂ) =ᵐ[μ] fun x ↦ u n x - f x := Lp.coeFn_sub (u n) f
    have hle : ∀ᵐ x ∂μ, ‖(u n - f) x‖ ≤ (eLpNorm (u n - f) ⊤ μ).toReal := by
      have htop : eLpNorm (u n - f) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top (u n - f)
      filter_upwards [ae_le_eLpNormEssSup (f := ⇑(u n - f)) (μ := μ)] with x hx
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (u n - f))] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (by simpa [ofReal_norm] using hx)
    filter_upwards [hcoe, hle] with x hx1 hx2
    rw [← hx1]
    simpa [Lp.norm_def] using hx2
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖g x‖ ≤ ‖u n x‖ ∧ ‖u n x - f x‖ ≤ ‖u n - f‖ :=
    ae_all_iff.mpr fun n ↦ (mem_gammaSetLpUniv_iff.mp (hu n)).and (hdiff n)
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huf
  filter_upwards [hall] with x hx
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hnorm_tendsto) (Eventually.of_forall fun n ↦ ?_)
  have h1 : ‖g x‖ ≤ ‖u n x‖ := (hx n).1
  have h2 : ‖u n x‖ ≤ ‖f x‖ + ‖u n x - f x‖ := by
    simpa using norm_add_le (f x) (u n x - f x)
  linarith [(hx n).2]

/-- Internal combined non-$\sigma$-$\lambda$-porosity and non-$\sigma$-porosity form of
**Theorem 2.7**. -/
private theorem not_isSigmaPorous_and_lambda_gammaSetLinfty (g : Lp ℂ ⊤ μ) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (gammaSetLpUniv ⊤ μ g)) ∧
      ¬ IsSigmaPorous (gammaSetLpUniv ⊤ μ g) := by
  let ℱ : Set (Set (Lp ℂ ⊤ μ)) := Set.range (gammaSetLpUniv ⊤ μ)
  have hne : ∀ F ∈ ℱ, F.Nonempty := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, mem_gammaSetLpUniv_iff.mpr (Eventually.of_forall fun _ ↦ le_rfl)⟩
  have hcl : ∀ F ∈ ℱ, IsClosed F := by
    rintro _ ⟨h, rfl⟩
    exact isClosed_gammaSetLpUniv_top μ h
  have hstep : ∀ lam' : ℝ, 0 < lam' → lam' ≤ 1 / 2 →
      ∀ F ∈ ℱ, ∀ f : Lp ℂ ⊤ μ, ∀ r > 0, (ball f r ∩ F).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball f r).Nonempty ∧ J ∩ ball f r ⊆ F ∩ ball f r ∧
          ∀ u ∈ J ∩ ball f r, ¬ IsLambdaPorousAt lam' (F ∩ ball f r) u := by
    rintro lam' hlam'0 _ _ ⟨h, rfl⟩ f r hr ⟨k, hk_ball, hk_gamma⟩
    have hkf : ‖k - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hk_ball
    let δ : ℝ := (r - ‖k - f‖) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      linarith
    let h_fn : Ω → ℂ := fun x ↦ ((‖h x‖ + δ : ℝ) : ℂ)
    have hh_mem : MemLp h_fn ⊤ μ := by
      have h1 : MemLp (fun x : Ω ↦ ((‖h x‖ : ℝ) : ℂ)) ⊤ μ :=
        (Lp.memLp h).congr_norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h).norm)
          (Eventually.of_forall fun x ↦ by simp)
      convert h1.add (memLp_top_const (δ : ℂ)) using 1
      ext x
      simp [h_fn]
    let h' : Lp ℂ ⊤ μ := hh_mem.toLp h_fn
    let d_fn : Ω → ℂ := fun x ↦ (δ : ℂ) * unitPhase (k x)
    have hd_meas : AEStronglyMeasurable d_fn μ :=
      aestronglyMeasurable_const.mul
        (aestronglyMeasurable_unitPhase_comp (Lp.aestronglyMeasurable k))
    have hd_mem : MemLp d_fn ⊤ μ := by
      refine memLp_top_of_bound hd_meas ‖δ‖ (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, norm_unitPhase, mul_one]
    let ξ : Lp ℂ ⊤ μ := k + hd_mem.toLp d_fn
    have hξ_coe : (⇑ξ : Ω → ℂ) =ᵐ[μ] fun x ↦ ((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) := by
      filter_upwards [Lp.coeFn_add k (hd_mem.toLp d_fn), hd_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
      dsimp only [d_fn]
      have := add_mul_unitPhase_sub_self (k x) δ
      linear_combination -this
    have hξ_sub_k : ‖ξ - k‖ ≤ δ := by
      have hsub : ξ - k = hd_mem.toLp d_fn := add_sub_cancel_left k (hd_mem.toLp d_fn)
      rw [hsub, Lp.norm_toLp]
      have hle : eLpNorm d_fn ⊤ μ ≤ ENNReal.ofReal δ := by
        rw [eLpNorm_exponent_top hd_meas, eLpNormEssSup]
        refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
        dsimp only [d_fn]
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
          norm_unitPhase, mul_one]
      exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le hle
    have hξ_ball : ξ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖ξ - f‖ ≤ ‖ξ - k‖ + ‖k - f‖ := by
        simpa using norm_add_le (ξ - k) (k - f)
      dsimp only [δ] at hξ_sub_k
      linarith
    have hξ_gamma : ξ ∈ gammaSetLpUniv ⊤ μ h' := by
      rw [mem_gammaSetLpUniv_iff]
      filter_upwards [hξ_coe, hh_mem.coeFn_toLp,
        mem_gammaSetLpUniv_iff.mp hk_gamma] with x hx1 hx2 hx3
      rw [hx1, hx2, norm_add_mul_unitPhase (k x) hδ_pos.le]
      dsimp only [h_fn]
      rw [Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg (h x)) hδ_pos.le)]
      linarith
    have hsub : gammaSetLpUniv ⊤ μ h' ∩ ball f r ⊆ gammaSetLpUniv ⊤ μ h ∩ ball f r := by
      rintro u ⟨hu_gamma, hu_ball⟩
      refine ⟨?_, hu_ball⟩
      rw [mem_gammaSetLpUniv_iff] at hu_gamma ⊢
      filter_upwards [hu_gamma, hh_mem.coeFn_toLp] with x hx1 hx2
      rw [hx2] at hx1
      dsimp only [h_fn] at hx1
      rw [Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg (h x)) hδ_pos.le)] at hx1
      linarith
    refine ⟨gammaSetLpUniv ⊤ μ h', ⟨h', rfl⟩, ⟨ξ, hξ_gamma, hξ_ball⟩, hsub, ?_⟩
    rintro u ⟨hu_gamma, hu_ball⟩
    have huf : ‖u - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu_ball
    let r' : ℝ := min δ (lam' * (r - ‖u - f‖))
    have hr'_pos : 0 < r' := lt_min hδ_pos (mul_pos hlam'0 (sub_pos.mpr huf))
    refine not_isLambdaPorousAt_of_exists_pos ⟨r', hr'_pos, fun v hv_ball hvu ↦ ?_⟩
    have hvu_lt : ‖v - u‖ < r' := by simpa [dist_eq_norm] using mem_ball.mp hv_ball
    have hvu_le_δ : ‖v - u‖ ≤ δ := hvu_lt.le.trans (min_le_left _ _)
    have hvu_lt_r : ‖v - u‖ < r - ‖u - f‖ := by
      have h1 : ‖v - u‖ < lam' * (r - ‖u - f‖) := hvu_lt.trans_le (min_le_right _ _)
      have h2 : r - ‖u - f‖ > 0 := sub_pos.mpr huf
      nlinarith
    have hv_ball_f : v ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖v - f‖ ≤ ‖v - u‖ + ‖u - f‖ := by
        simpa using norm_add_le (v - u) (u - f)
      linarith
    have hv_gamma : v ∈ gammaSetLpUniv ⊤ μ h := by
      rw [mem_gammaSetLpUniv_iff]
      have hae_diff : ∀ᵐ x ∂μ, ‖u x - v x‖ ≤ ‖u - v‖ := by
        have hcoe : (⇑(u - v) : Ω → ℂ) =ᵐ[μ] fun x ↦ u x - v x := Lp.coeFn_sub u v
        have htop : eLpNorm (u - v) ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top (u - v)
        filter_upwards [hcoe, ae_le_eLpNormEssSup (f := ⇑(u - v)) (μ := μ)] with x hx1 hx2
        rw [← hx1]
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (u - v)), ← ofReal_norm] at hx2
        have hx3 : ‖(u - v) x‖ ≤ (eLpNorm (u - v) ⊤ μ).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal htop).mp hx2
        simpa [Lp.norm_def] using hx3
      filter_upwards [mem_gammaSetLpUniv_iff.mp hu_gamma, hh_mem.coeFn_toLp,
        hae_diff] with x hx1 hx2 hx3
      rw [hx2] at hx1
      dsimp only [h_fn] at hx1
      rw [Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg (h x)) hδ_pos.le)] at hx1
      have htri : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
        simpa using norm_add_le (v x) (u x - v x)
      have huv_eq : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
      linarith
    have hdist_uv_pos : 0 < lam' * dist u v :=
      mul_pos hlam'0 (dist_pos.mpr (Ne.symm hvu))
    exact ⟨v, mem_ball_self hdist_uv_pos, hv_gamma, hv_ball_f⟩
  exact not_isSigmaPorous_of_family_le_half hne hcl hstep ⟨g, rfl⟩

/-- **Theorem 2.7**: For any measure space $(\Omega, \mu)$ and any
$g \in L^\infty(\Omega, \mu)$ (generalizing the paper's setting where $\Omega$ is locally compact
Hausdorff and $\mu$ is a nonnegative Radon measure), the set
$\Gamma_g := \{f \in L^\infty(\Omega, \mu) : |f| \ge |g| \text{ a.e.}\}$ is not
$\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetLinfty (g : Lp ℂ ⊤ μ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetLpUniv ⊤ μ g) :=
  (not_isSigmaPorous_and_lambda_gammaSetLinfty μ g).1 lam hlam

/-- **Theorem 2.7**: For any measure space $(\Omega, \mu)$ and any
$g \in L^\infty(\Omega, \mu)$, the set
$\Gamma_g := \{f \in L^\infty(\Omega, \mu) : |f| \ge |g| \text{ a.e.}\}$ is not $\sigma$-porous
in $L^\infty(\Omega, \mu)$. -/
theorem not_isSigmaPorous_gammaSetLinfty (g : Lp ℂ ⊤ μ) :
    ¬ IsSigmaPorous (gammaSetLpUniv ⊤ μ g) :=
  (not_isSigmaPorous_and_lambda_gammaSetLinfty μ g).2

end Theorem27

/-! ### Theorem 2.3 and Remark 2.4 -/

section Theorem23

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isClosed_gammaSetLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω} {A : Set Ω}
    (hcond : HasPointwiseLpBound p μ A) (g : Ω → ℂ) :
    IsClosed (gammaSetLp p μ A g) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf
  rw [mem_gammaSetLp_iff]
  have hdiff : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖A.indicator (⇑(u n)) x - A.indicator (⇑f) x‖ ≤ ‖u n - f‖ := by
    intro n
    have hcoe : (⇑(u n - f) : Ω → ℂ) =ᵐ[μ] fun x ↦ u n x - f x := Lp.coeFn_sub (u n) f
    filter_upwards [hcond (u n - f), hcoe] with x hx1 hx2
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, hx2] at hx1
      simpa [Set.indicator_of_mem hxA] using hx1
    · simp [Set.indicator_of_notMem hxA, norm_nonneg]
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
      ‖A.indicator g x‖ ≤ ‖u n x‖ ∧
        ‖A.indicator (⇑(u n)) x - A.indicator (⇑f) x‖ ≤ ‖u n - f‖ :=
    ae_all_iff.mpr fun n ↦ (mem_gammaSetLp_iff.mp (hu n)).and (hdiff n)
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huf
  filter_upwards [hall] with x hx
  by_cases hxA : x ∈ A
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hnorm_tendsto) (Eventually.of_forall fun n ↦ ?_)
    have h1 : ‖A.indicator g x‖ ≤ ‖u n x‖ := (hx n).1
    have h2 : ‖u n x - f x‖ ≤ ‖u n - f‖ := by
      simpa [Set.indicator_of_mem hxA] using (hx n).2
    have h3 : ‖u n x‖ ≤ ‖f x‖ + ‖u n x - f x‖ := by
      simpa using norm_add_le (f x) (u n x - f x)
    linarith
  · simp [Set.indicator_of_notMem hxA]

/-- **Remark 2.4**: If Condition (2.1) (`HasPointwiseLpBound p μ Set.univ`) holds
with $A = \Omega$, then $L^p(\Omega, \mu) \subseteq L^\infty(\Omega, \mu)$ with
$\|f\|_\infty \le \|f\|_p$ for every $f \in L^p(\Omega, \mu)$. -/
theorem memLp_top_of_hasPointwiseLpBound_univ {p : ℝ≥0∞} {μ : Measure Ω}
    (hcond : HasPointwiseLpBound p μ Set.univ) (f : Lp ℂ p μ) :
    MemLp (⇑f) ⊤ μ ∧ eLpNorm (⇑f) ⊤ μ ≤ ENNReal.ofReal ‖f‖ := by
  have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
    simpa using hcond f
  have hmem : MemLp (⇑f) ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable f) ‖f‖ hae
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f), eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hae] with x hx
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- **Remark 2.4** (`\label{alpha}`, Equation (2.3)): If Condition (2.1) holds with $A = \Omega$ for
$1 \le p < \infty$, then every measurable subset $E \subseteq \Omega$ with $\mu(E) > 0$ satisfies
$\mu(E) \ge 1$ (so $\alpha := \inf\{\mu(E) : \mu(E) > 0\} \ge 1 > 0$). -/
theorem one_le_measure_of_hasPointwiseLpBound_univ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : Measure Ω} (hcond : HasPointwiseLpBound p μ Set.univ)
    {E : Set Ω} (hE : MeasurableSet E) (hμE : 0 < μ E) :
    1 ≤ μ E := by
  by_cases htop : μ E = ⊤
  · simp [htop]
  · have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hmem : MemLp (E.indicator (fun _ : Ω ↦ (1 : ℂ))) p μ :=
      memLp_indicator_const p hE.nullMeasurableSet (1 : ℂ) (Or.inr htop)
    let f : Lp ℂ p μ := hmem.toLp (E.indicator (fun _ : Ω ↦ (1 : ℂ)))
    have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by simpa using hcond f
    have hae_eq : ∀ᵐ x ∂μ, f x = E.indicator (fun _ : Ω ↦ (1 : ℂ)) x := hmem.coeFn_toLp
    have hne : ∃ x ∈ E, ‖f x‖ ≤ ‖f‖ ∧ f x = E.indicator (fun _ : Ω ↦ (1 : ℂ)) x := by
      by_contra hnot
      push Not at hnot
      have hnull : μ E = 0 := by
        rw [ae_iff] at hae hae_eq
        refine measure_mono_null (fun x hxE ↦ ?_) (measure_union_null hae hae_eq)
        by_cases h1 : ‖f x‖ ≤ ‖f‖
        · exact Or.inr (hnot x hxE h1)
        · exact Or.inl h1
      exact hμE.ne' hnull
    rcases hne with ⟨x, hxE, hle, hfx⟩
    rw [hfx, Set.indicator_of_mem hxE, norm_one] at hle
    have hnorm : ‖f‖ = (μ E).toReal ^ (1 / p.toReal) := by
      rw [Lp.norm_toLp, eLpNorm_indicator_const hE.nullMeasurableSet hp0 hp,
        eNorm_one, one_mul, ENNReal.toReal_rpow]
    rw [hnorm] at hle
    have hpow := Real.rpow_le_rpow zero_le_one hle (le_of_lt hp_pos)
    rw [Real.one_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    have hofReal := ENNReal.ofReal_le_ofReal hpow
    simpa [ENNReal.ofReal_toReal htop] using hofReal

variable [TopologicalSpace Ω] [T2Space Ω] [BorelSpace Ω]

/-- Radon tail approximation lemma for Theorem 2.3 (lines 118–124): if $\mu$ is a Radon
measure (`[IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]`) and
$\Psi \in L^p(\Omega, \mu)$ with $1 \le p < \infty$, then for every $\eta > 0$ there exists a
compact measurable set $D \subseteq \Omega$ with $\mu(D) < \infty$ such that
$\|D^c.\text{indicator } \Psi\|_p < \eta$. -/
theorem exists_compact_eLpNorm_compl_lt (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ψ : Ω → ℂ} (hΨ : MemLp Ψ p μ) {η : ℝ} (hη : 0 < η) :
    ∃ D : Set Ω, IsCompact D ∧ MeasurableSet D ∧ μ D < ⊤ ∧
      (eLpNorm (Dᶜ.indicator Ψ) p μ).toReal < η := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hη3 : 0 < η / 3 := by linarith
  have hε_ne : ENNReal.ofReal (η / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hη3).ne'
  obtain ⟨g, hg_sub, hg_mem⟩ := hΨ.exists_simpleFunc_eLpNorm_sub_lt hp hε_ne
  let U : Set Ω := Function.support g
  have hU_meas : MeasurableSet U := g.measurableSet_support
  have hU_fin : μ U < ⊤ := g.measure_support_lt_top_of_memLp hg_mem hp0 hp
  obtain ⟨C₀, hC₀⟩ := g.exists_forall_norm_le
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC : ∀ x, ‖g x‖ ≤ C := fun x ↦ (hC₀ x).trans (le_max_left C₀ 1)
  have h3C_pos : 0 < (3 : ℝ) * C := mul_pos (by norm_num) hC_pos
  have hδ_pos : 0 < (η / (3 * C)) ^ p.toReal :=
    Real.rpow_pos_of_pos (div_pos hη h3C_pos) p.toReal
  have hδ_ne : ENNReal.ofReal ((η / (3 * C)) ^ p.toReal) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨D, _, hD_comp, hUD_lt⟩ :=
    hU_meas.exists_isCompact_sdiff_lt hU_fin.ne hδ_ne
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hD_fin : μ D < ⊤ := hD_comp.measure_lt_top
  refine ⟨D, hD_comp, hD_meas, hD_fin, ?_⟩
  have hDc_eq : Dᶜ.indicator Ψ = Dᶜ.indicator (Ψ - ⇑g) + (U \ D).indicator ⇑g := by
    ext x
    by_cases hxD : x ∈ D
    · have hxDc : x ∉ Dᶜ := by simp [hxD]
      have hxUD : x ∉ U \ D := fun h ↦ h.2 hxD
      simp [Set.indicator_of_notMem hxDc, Set.indicator_of_notMem hxUD]
    · have hxDc : x ∈ Dᶜ := hxD
      by_cases hxU : x ∈ U
      · have hxUD : x ∈ U \ D := ⟨hxU, hxD⟩
        simp [Set.indicator_of_mem hxDc, Set.indicator_of_mem hxUD]
      · have hxUD : x ∉ U \ D := fun h ↦ hxU h.1
        have hg0 : g x = 0 := Function.notMem_support.mp hxU
        simp [Set.indicator_of_mem hxDc, Set.indicator_of_notMem hxUD, hg0]
  have h1_le : eLpNorm (Dᶜ.indicator (Ψ - ⇑g)) p μ ≤ ENNReal.ofReal (η / 3) :=
    (eLpNorm_indicator_le _ hD_meas.compl.nullMeasurableSet).trans hg_sub.le
  have hUD_meas : MeasurableSet (U \ D) := hU_meas.diff hD_meas
  have h2_le : eLpNorm ((U \ D).indicator ⇑g) p μ ≤ ENNReal.ofReal (η / 3) := by
    have hmono : eLpNorm ((U \ D).indicator ⇑g) p μ ≤
        eLpNorm ((U \ D).indicator (fun _ : Ω ↦ (C : ℂ))) p μ := by
      refine eLpNorm_mono (hg_mem.indicator hUD_meas.nullMeasurableSet).aestronglyMeasurable
        fun x ↦ ?_
      by_cases hx : x ∈ U \ D
      · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
        exact hC x
      · simp [Set.indicator_of_notMem hx]
    rw [eLpNorm_indicator_const hUD_meas.nullMeasurableSet hp0 hp] at hmono
    have hC_enorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
    have hpow_le : μ (U \ D) ^ (1 / p.toReal) ≤ ENNReal.ofReal (η / (3 * C)) := by
      have h1 := ENNReal.rpow_le_rpow hUD_lt.le (one_div_nonneg.mpr hp_pos.le)
      have h2 : 0 ≤ η / (3 * C) := (div_pos hη h3C_pos).le
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2 _) (one_div_nonneg.mpr hp_pos.le),
        ← Real.rpow_mul h2, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
      exact h1
    refine hmono.trans ?_
    rw [hC_enorm]
    calc
      ENNReal.ofReal C * μ (U \ D) ^ (1 / p.toReal) ≤
          ENNReal.ofReal C * ENNReal.ofReal (η / (3 * C)) :=
        mul_le_mul_of_nonneg_left hpow_le zero_le
      _ = ENNReal.ofReal (η / 3) := by
        rw [← ENNReal.ofReal_mul hC_pos.le]
        congr 1
        field_simp [hC_pos.ne']
  have hsum_le : eLpNorm (Dᶜ.indicator Ψ) p μ ≤
      ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    rw [hDc_eq]
    exact (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add h1_le h2_le)
  rw [← ENNReal.ofReal_add hη3.le hη3.le] at hsum_le
  have htoReal : (eLpNorm (Dᶜ.indicator Ψ) p μ).toReal ≤ η / 3 + η / 3 :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg hη3.le hη3.le) hsum_le
  linarith

/-- Internal combined non-$\sigma$-$\lambda$-porosity and non-$\sigma$-porosity form of
**Theorem 2.3**. -/
private theorem not_isSigmaPorous_and_lambda_gammaSetLp (μ : Measure Ω)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {A : Set Ω} (hA : MeasurableSet A) (hcond : HasPointwiseLpBound p μ A)
    {g : Ω → ℂ} (hg : MemLp (A.indicator g) p μ) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (gammaSetLp p μ A g)) ∧
      ¬ IsSigmaPorous (gammaSetLp p μ A g) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let ℱ : Set (Set (Lp ℂ p μ)) :=
    {F | ∃ h : Ω → ℂ, MemLp (A.indicator h) p μ ∧ F = gammaSetLp p μ A h}
  have hne : ∀ F ∈ ℱ, F.Nonempty := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨hh.toLp (A.indicator h), ?_⟩
    rw [mem_gammaSetLp_iff]
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx]
  have hcl : ∀ F ∈ ℱ, IsClosed F := by
    rintro _ ⟨h, _, rfl⟩
    exact isClosed_gammaSetLp hcond h
  have hstep : ∀ lam' : ℝ, 0 < lam' → lam' ≤ 1 / 2 →
      ∀ F ∈ ℱ, ∀ f : Lp ℂ p μ, ∀ r > 0, (ball f r ∩ F).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball f r).Nonempty ∧ J ∩ ball f r ⊆ F ∩ ball f r ∧
          ∀ u ∈ J ∩ ball f r, ¬ IsLambdaPorousAt lam' (F ∩ ball f r) u := by
    rintro lam' hlam'0 _ _ ⟨g₀, hg₀, rfl⟩ f r hr ⟨k, hk_ball, hk_gamma⟩
    let β : ℝ := lam' / 2
    have hβ_pos : 0 < β := half_pos hlam'0
    have hβ_lt : β < lam' := half_lt_self hlam'0
    have hkf : ‖k - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hk_ball
    have hkf_pow : ‖k - f‖ ^ p.toReal < r ^ p.toReal :=
      Real.rpow_lt_rpow (norm_nonneg _) hkf hp_pos
    let ε : ℝ := (‖k - f‖ ^ p.toReal / r ^ p.toReal + 1) / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      positivity
    have hε_lt_one : ε < 1 := by
      dsimp only [ε]
      have : ‖k - f‖ ^ p.toReal / r ^ p.toReal < 1 :=
        (div_lt_one (Real.rpow_pos_of_pos hr _)).mpr hkf_pow
      linarith
    have hkf_lt_εr : ‖k - f‖ < ε ^ (1 / p.toReal) * r := by
      have h1 : ‖k - f‖ ^ p.toReal < ε * r ^ p.toReal := by
        dsimp only [ε]
        have hrp : 0 < r ^ p.toReal := Real.rpow_pos_of_pos hr _
        exact (div_lt_iff₀ hrp).mp (by
          have : ‖k - f‖ ^ p.toReal / r ^ p.toReal < 1 := (div_lt_one hrp).mpr hkf_pow
          linarith)
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
        (one_div_pos.mpr hp_pos)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow hε_pos.le (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      exact h2
    let g_abs : Ω → ℂ := fun x ↦ ((‖A.indicator g₀ x‖ : ℝ) : ℂ)
    have hg_abs_mem : MemLp g_abs p μ :=
      hg₀.congr_norm
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hg₀.aestronglyMeasurable.norm)
        (Eventually.of_forall fun x ↦ by simp [g_abs])
    let Ψ : Ω → ℂ := fun x ↦ ((‖f x‖ + β⁻¹ * ‖A.indicator g₀ x‖ : ℝ) : ℂ)
    have hΨ_mem : MemLp Ψ p μ := by
      have h1 : MemLp (fun x : Ω ↦ ((‖f x‖ : ℝ) : ℂ)) p μ :=
        (Lp.memLp f).congr_norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
          (Eventually.of_forall fun x ↦ by simp)
      have h3 := h1.add (hg_abs_mem.const_smul (β⁻¹ : ℂ))
      convert h3 using 1
      ext x
      simp [Ψ, g_abs]
    have hη_pos : 0 < (1 - ε) ^ (1 / p.toReal) * r :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hε_lt_one) _) hr
    obtain ⟨D, hD_comp, hD_meas, hD_fin, hD_tail⟩ :=
      exists_compact_eLpNorm_compl_lt μ hp hΨ_mem hη_pos
    let α : ℝ := (‖k - f‖ + ε ^ (1 / p.toReal) * r) / 2
    have hkf_lt_α : ‖k - f‖ < α := by
      dsimp only [α]
      linarith
    have hα_lt_εr : α < ε ^ (1 / p.toReal) * r := by
      dsimp only [α]
      linarith
    have hμD_rpow_nonneg : 0 ≤ (μ D).toReal ^ (1 / p.toReal) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hdenom_pos : 0 < (μ D).toReal ^ (1 / p.toReal) + 1 := by linarith
    let δ : ℝ := (ε ^ (1 / p.toReal) * r - α) / (2 * ((μ D).toReal ^ (1 / p.toReal) + 1))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hα_lt_εr) (mul_pos two_pos hdenom_pos)
    let h : Ω → ℂ :=
      D.indicator (fun x ↦ g_abs x + (δ : ℂ)) + Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * g_abs x)
    have hh_ind_mem : MemLp (A.indicator h) p μ := by
      have hD_part : MemLp (D.indicator (fun x ↦ g_abs x + (δ : ℂ))) p μ := by
        have h1 : MemLp (D.indicator g_abs) p μ := hg_abs_mem.indicator hD_meas.nullMeasurableSet
        have h2 : MemLp (D.indicator (fun _ : Ω ↦ (δ : ℂ))) p μ :=
          memLp_indicator_const p hD_meas.nullMeasurableSet (δ : ℂ) (Or.inr hD_fin.ne)
        convert h1.add h2 using 1
        ext x
        by_cases hx : x ∈ D <;> simp [hx]
      have hDc_part : MemLp (Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * g_abs x)) p μ :=
        (hg_abs_mem.const_smul (β⁻¹ : ℂ)).indicator hD_meas.compl.nullMeasurableSet
      exact (hD_part.add hDc_part).indicator hA.nullMeasurableSet
    have hconst_D : MemLp (D.indicator (fun _ : Ω ↦ (δ : ℂ))) p μ :=
      memLp_indicator_const p hD_meas.nullMeasurableSet (δ : ℂ) (Or.inr hD_fin.ne)
    let ξ_D : Ω → ℂ := D.indicator (fun x ↦ (δ : ℂ) * unitPhase (k x))
    have hξ_D_meas : AEStronglyMeasurable ξ_D μ :=
      (aestronglyMeasurable_const.mul
        (aestronglyMeasurable_unitPhase_comp
          (Lp.aestronglyMeasurable k))).indicator hD_meas
    have hξ_D_mem : MemLp ξ_D p μ := by
      refine MemLp.mono' hconst_D.norm hξ_D_meas (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ D <;> simp [ξ_D, hx]
    let ξ_fn : Ω → ℂ :=
      D.indicator (fun x ↦ k x + (δ : ℂ) * unitPhase (k x)) +
        Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * (A.indicator g_abs x))
    have hξ_mem : MemLp ξ_fn p μ := by
      have h1 : MemLp (D.indicator (⇑k)) p μ := (Lp.memLp k).indicator hD_meas.nullMeasurableSet
      have h2 : MemLp (D.indicator (fun x ↦ k x + (δ : ℂ) * unitPhase (k x))) p μ := by
        convert h1.add hξ_D_mem using 1
        ext x
        by_cases hx : x ∈ D <;> simp [ξ_D, hx]
      have h3 : MemLp (Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * (A.indicator g_abs x))) p μ :=
        ((hg_abs_mem.indicator hA.nullMeasurableSet).const_smul
          (β⁻¹ : ℂ)).indicator hD_meas.compl.nullMeasurableSet
      exact h2.add h3
    let ξ : Lp ℂ p μ := hξ_mem.toLp ξ_fn
    have heLp_split : ∀ (φ : Ω → ℂ), MemLp φ p μ →
        (eLpNorm φ p μ).toReal ^ p.toReal =
          (eLpNorm (D.indicator φ) p μ).toReal ^ p.toReal +
            (eLpNorm (Dᶜ.indicator φ) p μ).toReal ^ p.toReal := by
      intro φ hφ
      have hφ_D : MemLp (D.indicator φ) p μ := hφ.indicator hD_meas.nullMeasurableSet
      have hφ_Dc : MemLp (Dᶜ.indicator φ) p μ := hφ.indicator hD_meas.compl.nullMeasurableSet
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ_D.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ_Dc.aestronglyMeasurable,
        ENNReal.toReal_rpow, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
      have hlint_D : (∫⁻ x, ‖D.indicator φ x‖ₑ ^ p.toReal ∂μ) =
          ∫⁻ x in D, ‖φ x‖ₑ ^ p.toReal ∂μ := by
        rw [← lintegral_indicator hD_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ D <;> simp [hx, hp_pos]
      have hlint_Dc : (∫⁻ x, ‖Dᶜ.indicator φ x‖ₑ ^ p.toReal ∂μ) =
          ∫⁻ x in Dᶜ, ‖φ x‖ₑ ^ p.toReal ∂μ := by
        rw [← lintegral_indicator hD_meas.compl]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Dᶜ <;> simp [hx, hp_pos]
      rw [hlint_D, hlint_Dc]
      have hadd := lintegral_add_compl (μ := μ) (fun x ↦ ‖φ x‖ₑ ^ p.toReal) hD_meas
      have hfin : (∫⁻ x, ‖φ x‖ₑ ^ p.toReal ∂μ) ≠ ⊤ := by
        have hlt := hφ.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ.aestronglyMeasurable] at hlt
        intro heq
        rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
        exact lt_irrefl ⊤ hlt
      have hfin_D : (∫⁻ x in D, ‖φ x‖ₑ ^ p.toReal ∂μ) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral D _)
      have hfin_Dc : (∫⁻ x in Dᶜ, ‖φ x‖ₑ ^ p.toReal ∂μ) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral Dᶜ _)
      rw [← hadd, ENNReal.toReal_add hfin_D hfin_Dc]
    have hξ_ball : ξ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm, Lp.norm_def]
      have hcoe_sub : (⇑(ξ - f) : Ω → ℂ) =ᵐ[μ] fun x ↦ ξ_fn x - f x :=
        (Lp.coeFn_sub ξ f).trans (hξ_mem.coeFn_toLp.sub (Eventually.of_forall fun _ ↦ rfl))
      rw [eLpNorm_congr_ae hcoe_sub]
      have hmem_sub : MemLp (fun x ↦ ξ_fn x - f x) p μ := hξ_mem.sub (Lp.memLp f)
      have hsplit := heLp_split (fun x ↦ ξ_fn x - f x) hmem_sub
      have hD_eq : D.indicator (fun x ↦ ξ_fn x - f x) =
          ξ_D + D.indicator (fun y ↦ k y - f y) := by
        ext x
        by_cases hx : x ∈ D
        · have hxDc : x ∉ Dᶜ := by simp [hx]
          simp only [Pi.add_apply, Set.indicator_of_mem hx, Set.indicator_of_notMem hxDc,
            ξ_fn, ξ_D, add_zero]
          ring
        · simp [ξ_D, hx]
      have hξD_le : (eLpNorm ξ_D p μ).toReal ≤ (ε ^ (1 / p.toReal) * r - α) / 2 := by
        have hnorm_eq : eLpNorm ξ_D p μ = eLpNorm (D.indicator (fun _ : Ω ↦ (δ : ℂ))) p μ := by
          refine eLpNorm_congr_norm_ae hξ_D_meas hconst_D.aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ D <;> simp [ξ_D, hx]
        rw [hnorm_eq, eLpNorm_indicator_const hD_meas.nullMeasurableSet hp0 hp,
          ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
        have hδ_enorm : (‖(δ : ℂ)‖ₑ).toReal = δ := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
            ENNReal.toReal_ofReal hδ_pos.le]
        rw [hδ_enorm]
        calc
          δ * (μ D).toReal ^ (1 / p.toReal) ≤ δ * ((μ D).toReal ^ (1 / p.toReal) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
          _ = (ε ^ (1 / p.toReal) * r - α) / 2 := by
            dsimp only [δ]
            field_simp [hdenom_pos.ne']
      have hkfD_le : (eLpNorm (D.indicator (fun y ↦ k y - f y)) p μ).toReal ≤ ‖k - f‖ := by
        rw [Lp.norm_def]
        have hcoe_kf : (⇑(k - f) : Ω → ℂ) =ᵐ[μ] fun y ↦ k y - f y := Lp.coeFn_sub k f
        rw [eLpNorm_congr_ae hcoe_kf]
        exact ENNReal.toReal_mono (((Lp.memLp k).sub (Lp.memLp f)).eLpNorm_lt_top.ne)
          (eLpNorm_indicator_le _ hD_meas.nullMeasurableSet)
      have hD_tri : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal ≤
          (eLpNorm ξ_D p μ).toReal +
            (eLpNorm (D.indicator (fun y ↦ k y - f y)) p μ).toReal := by
        rw [hD_eq]
        have hkf_D_mem : MemLp (D.indicator (fun y ↦ k y - f y)) p μ :=
          ((Lp.memLp k).sub (Lp.memLp f)).indicator hD_meas.nullMeasurableSet
        have hle := eLpNorm_add_le (f := ξ_D) (g := D.indicator (fun y ↦ k y - f y))
          (μ := μ) (Fact.out : 1 ≤ p)
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨hξ_D_mem.eLpNorm_lt_top.ne, hkf_D_mem.eLpNorm_lt_top.ne⟩) hle).trans_eq
          (ENNReal.toReal_add hξ_D_mem.eLpNorm_lt_top.ne hkf_D_mem.eLpNorm_lt_top.ne)
      have hD_lt : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal <
          ε ^ (1 / p.toReal) * r := by
        linarith
      have hD_pow_lt : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal ^ p.toReal <
          ε * r ^ p.toReal := by
        have h1 := Real.rpow_lt_rpow ENNReal.toReal_nonneg hD_lt hp_pos
        rwa [Real.mul_rpow (Real.rpow_nonneg hε_pos.le _) hr.le,
          ← Real.rpow_mul hε_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hDc_le : (eLpNorm (Dᶜ.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal ≤
          (eLpNorm (Dᶜ.indicator Ψ) p μ).toReal := by
        refine ENNReal.toReal_mono
          (hΨ_mem.indicator hD_meas.compl.nullMeasurableSet).eLpNorm_lt_top.ne
          (eLpNorm_mono (hmem_sub.indicator hD_meas.compl.nullMeasurableSet).aestronglyMeasurable
            fun x ↦ ?_)
        by_cases hx : x ∈ Dᶜ
        · have hxD : x ∉ D := hx
          simp only [Set.indicator_of_mem hx, ξ_fn, Pi.add_apply, Set.indicator_of_notMem hxD,
            zero_add]
          have htri : ‖(β⁻¹ : ℂ) * A.indicator g_abs x - f x‖ ≤
              ‖f x‖ + β⁻¹ * ‖A.indicator g₀ x‖ := by
            have h1 := norm_sub_le ((β⁻¹ : ℂ) * A.indicator g_abs x) (f x)
            have h2 : ‖(β⁻¹ : ℂ) * A.indicator g_abs x‖ ≤ β⁻¹ * ‖A.indicator g₀ x‖ := by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
              by_cases hxA : x ∈ A <;> simp [g_abs, hxA]
            linarith
          have hnonneg : 0 ≤ ‖f x‖ + β⁻¹ * ‖A.indicator g₀ x‖ := by positivity
          have hΨx : ‖Ψ x‖ = ‖f x‖ + β⁻¹ * ‖A.indicator g₀ x‖ := by
            dsimp only [Ψ]
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
          rwa [hΨx]
        · simp [Set.indicator_of_notMem hx]
      have hDc_pow_lt : (eLpNorm (Dᶜ.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal ^ p.toReal <
          (1 - ε) * r ^ p.toReal := by
        have hlt : (eLpNorm (Dᶜ.indicator (fun x ↦ ξ_fn x - f x)) p μ).toReal <
            (1 - ε) ^ (1 / p.toReal) * r := hDc_le.trans_lt hD_tail
        have h1 := Real.rpow_lt_rpow ENNReal.toReal_nonneg hlt hp_pos
        rwa [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hε_lt_one).le _) hr.le,
          ← Real.rpow_mul (sub_pos.mpr hε_lt_one).le,
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hsum_pow : (eLpNorm (fun x ↦ ξ_fn x - f x) p μ).toReal ^ p.toReal < r ^ p.toReal := by
        linarith
      have hpow_inv := Real.rpow_lt_rpow
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum_pow (one_div_pos.mpr hp_pos)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hr.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hpow_inv
    have hξ_gamma : ξ ∈ gammaSetLp p μ A h := by
      rw [mem_gammaSetLp_iff]
      filter_upwards [hξ_mem.coeFn_toLp, mem_gammaSetLp_iff.mp hk_gamma] with x hx_coe hxk
      rw [hx_coe]
      by_cases hxA : x ∈ A
      · by_cases hxD : x ∈ D
        · have hxDc : x ∉ Dᶜ := by simp [hxD]
          simp only [Set.indicator_of_mem hxA, h, ξ_fn, Pi.add_apply, Set.indicator_of_mem hxD,
            Set.indicator_of_notMem hxDc, add_zero, g_abs]
          have h1 : k x + (δ : ℂ) * unitPhase (k x) =
              ((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) := by
            have := add_mul_unitPhase_sub_self (k x) δ
            linear_combination -this
          rw [h1, norm_add_mul_unitPhase (k x) hδ_pos.le]
          have h2 : ‖((‖g₀ x‖ : ℝ) : ℂ) + (δ : ℂ)‖ = ‖g₀ x‖ + δ := by
            rw [← Complex.ofReal_add, Complex.norm_real,
              Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]
          rw [Set.indicator_of_mem hxA] at hxk
          linarith
        · simp [h, ξ_fn, hxA, hxD]
      · simp [Set.indicator_of_notMem hxA]
    have hsub : gammaSetLp p μ A h ∩ ball f r ⊆ gammaSetLp p μ A g₀ ∩ ball f r := by
      rintro u ⟨hu_gamma, hu_ball⟩
      refine ⟨?_, hu_ball⟩
      rw [mem_gammaSetLp_iff] at hu_gamma ⊢
      filter_upwards [hu_gamma] with x hxu
      by_cases hxA : x ∈ A
      · by_cases hxD : x ∈ D
        · have hxDc : x ∉ Dᶜ := by simp [hxD]
          simp only [Set.indicator_of_mem hxA, h, Pi.add_apply, Set.indicator_of_mem hxD,
            Set.indicator_of_notMem hxDc, add_zero, g_abs] at hxu
          have h2 : ‖((‖g₀ x‖ : ℝ) : ℂ) + (δ : ℂ)‖ = ‖g₀ x‖ + δ := by
            rw [← Complex.ofReal_add, Complex.norm_real,
              Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]
          rw [Set.indicator_of_mem hxA]
          linarith
        · simp only [Set.indicator_of_mem hxA, h, Pi.add_apply, Set.indicator_of_notMem hxD,
            Set.mem_compl_iff, hxD, not_false_eq_true, Set.indicator_of_mem, zero_add,
            g_abs] at hxu
          rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hβ_pos.le,
            Real.norm_of_nonneg (norm_nonneg _)] at hxu
          have hβ_lt_one : β < 1 := by linarith
          have h1_le_inv : 1 ≤ β⁻¹ := one_le_inv₀ hβ_pos |>.mpr hβ_lt_one.le
          have hle : 1 * ‖g₀ x‖ ≤ β⁻¹ * ‖g₀ x‖ :=
            mul_le_mul_of_nonneg_right h1_le_inv (norm_nonneg _)
          rw [Set.indicator_of_mem hxA]
          linarith
      · simp [Set.indicator_of_notMem hxA]
    refine ⟨gammaSetLp p μ A h, ⟨h, hh_ind_mem, rfl⟩, ⟨ξ, hξ_gamma, hξ_ball⟩, hsub, ?_⟩
    rintro u ⟨hu_gamma, hu_ball⟩
    have huf : ‖u - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu_ball
    let r' : ℝ := min δ (lam' * (r - ‖u - f‖))
    have hr'_pos : 0 < r' := lt_min hδ_pos (mul_pos hlam'0 (sub_pos.mpr huf))
    refine not_isLambdaPorousAt_of_exists_pos ⟨r', hr'_pos, fun v hv_ball hvu ↦ ?_⟩
    have hvu_lt : ‖v - u‖ < r' := by simpa [dist_eq_norm] using mem_ball.mp hv_ball
    have hvu_le_δ : ‖v - u‖ ≤ δ := hvu_lt.le.trans (min_le_left _ _)
    have hvu_lt_lam : ‖v - u‖ < lam' * (r - ‖u - f‖) := hvu_lt.trans_le (min_le_right _ _)
    let γ_fn : Ω → ℂ :=
      D.indicator (⇑v) +
        Dᶜ.indicator (fun x ↦ ((‖v x‖ + β * ‖u x - v x‖ : ℝ) : ℂ) * unitPhase (v x))
    have hγ_sub_v_eq : (fun x ↦ γ_fn x - v x) =
        Dᶜ.indicator (fun x ↦ ((β * ‖u x - v x‖ : ℝ) : ℂ) * unitPhase (v x)) := by
      ext x
      by_cases hxD : x ∈ D
      · simp [γ_fn, hxD]
      · simp only [γ_fn, Pi.add_apply, Set.indicator_of_notMem hxD, Set.mem_compl_iff, hxD,
          not_false_eq_true, Set.indicator_of_mem, zero_add,
          add_mul_unitPhase_sub_self (v x) (β * ‖u x - v x‖)]
    have hdiff_mem : MemLp (fun x ↦ u x - v x) p μ := (Lp.memLp u).sub (Lp.memLp v)
    have hγ_diff_meas : AEStronglyMeasurable (fun x ↦ γ_fn x - v x) μ := by
      rw [hγ_sub_v_eq]
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul hdiff_mem.aestronglyMeasurable.norm)).mul
        (aestronglyMeasurable_unitPhase_comp
          (Lp.aestronglyMeasurable v))).indicator hD_meas.compl
    have hγ_diff_mem : MemLp (fun x ↦ γ_fn x - v x) p μ := by
      refine MemLp.mono'
        ((hdiff_mem.const_smul (β : ℂ)).indicator hD_meas.compl.nullMeasurableSet).norm
        hγ_diff_meas (Eventually.of_forall fun x ↦ ?_)
      rw [congr_fun hγ_sub_v_eq x]
      by_cases hxD : x ∈ D
      · simp [hxD]
      · simp [hxD, Real.norm_of_nonneg hβ_pos.le]
    have hγ_mem : MemLp γ_fn p μ := by
      convert hγ_diff_mem.add (Lp.memLp v) using 1
      ext x
      simp
    let γ : Lp ℂ p μ := hγ_mem.toLp γ_fn
    have hγ_v_norm : ‖γ - v‖ < lam' * dist u v := by
      rw [Lp.norm_def, dist_eq_norm]
      have hcoe : (⇑(γ - v) : Ω → ℂ) =ᵐ[μ] fun x ↦ γ_fn x - v x :=
        (Lp.coeFn_sub γ v).trans (hγ_mem.coeFn_toLp.sub (Eventually.of_forall fun _ ↦ rfl))
      rw [eLpNorm_congr_ae hcoe]
      have hle : eLpNorm (fun x ↦ γ_fn x - v x) p μ ≤
          eLpNorm ((β : ℂ) • fun x ↦ u x - v x) p μ := by
        refine eLpNorm_mono hγ_diff_meas fun x ↦ ?_
        rw [congr_fun hγ_sub_v_eq x]
        by_cases hxD : x ∈ D
        · simp [hxD, mul_nonneg hβ_pos.le (norm_nonneg _), Real.norm_of_nonneg hβ_pos.le]
        · simp [hxD, Real.norm_of_nonneg hβ_pos.le]
      have h1 : (eLpNorm ((β : ℂ) • fun x ↦ u x - v x) p μ).toReal = β * ‖u - v‖ := by
        have hcoe_uv : (⇑(u - v) : Ω → ℂ) =ᵐ[μ] fun x ↦ u x - v x := Lp.coeFn_sub u v
        rw [← eLpNorm_congr_ae (hcoe_uv.const_smul (β : ℂ)),
          eLpNorm_const_smul (β : ℂ) (⇑(u - v)), ENNReal.toReal_mul, Lp.norm_def]
        have hβ_enorm : (‖(β : ℂ)‖ₑ).toReal = β := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le,
            ENNReal.toReal_ofReal hβ_pos.le]
        rw [hβ_enorm]
      have h2 : (eLpNorm (fun x ↦ γ_fn x - v x) p μ).toReal ≤ β * ‖u - v‖ := by
        rw [← h1]
        exact ENNReal.toReal_mono (hdiff_mem.const_smul (β : ℂ)).eLpNorm_lt_top.ne hle
      have huv_pos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr (Ne.symm hvu)
      nlinarith
    have hγ_ball_v : γ ∈ ball v (lam' * dist u v) := by
      simpa [mem_ball, dist_eq_norm] using hγ_v_norm
    have hγ_ball_f : γ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖γ - f‖ ≤ ‖γ - v‖ + ‖v - u‖ + ‖u - f‖ := by
        simpa [dist_eq_norm] using dist_triangle4 γ v u f
      have huv_eq : dist u v = ‖v - u‖ := by rw [dist_comm, dist_eq_norm]
      rw [huv_eq] at hγ_v_norm
      have hlam'_le : lam' ≤ 1 / 2 := by assumption
      have hvu_pos : 0 ≤ ‖v - u‖ := norm_nonneg _
      nlinarith
    have hγ_gamma : γ ∈ gammaSetLp p μ A g₀ := by
      rw [mem_gammaSetLp_iff]
      have hae_uv : ∀ᵐ x ∂μ, ‖A.indicator (⇑(u - v)) x‖ ≤ ‖u - v‖ := hcond (u - v)
      have hcoe_uv : (⇑(u - v) : Ω → ℂ) =ᵐ[μ] fun x ↦ u x - v x := Lp.coeFn_sub u v
      filter_upwards [hγ_mem.coeFn_toLp, mem_gammaSetLp_iff.mp hu_gamma, hae_uv,
        hcoe_uv] with x hx_γ hxu hx_cond hx_uv
      rw [hx_γ]
      by_cases hxA : x ∈ A
      · by_cases hxD : x ∈ D
        · have hxDc : x ∉ Dᶜ := by simp [hxD]
          simp only [Set.indicator_of_mem hxA, h, Pi.add_apply, Set.indicator_of_mem hxD,
            Set.indicator_of_notMem hxDc, add_zero, g_abs] at hxu
          have h2 : ‖((‖g₀ x‖ : ℝ) : ℂ) + (δ : ℂ)‖ = ‖g₀ x‖ + δ := by
            rw [← Complex.ofReal_add, Complex.norm_real,
              Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]
          simp only [γ_fn, Pi.add_apply, Set.indicator_of_mem hxD,
            Set.indicator_of_notMem hxDc, add_zero, Set.indicator_of_mem hxA]
          have huv_x : ‖u x - v x‖ ≤ δ := by
            rw [Set.indicator_of_mem hxA, hx_uv] at hx_cond
            have huv_eq : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
            linarith
          have htri : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
            simpa using norm_add_le (v x) (u x - v x)
          linarith
        · simp only [Set.indicator_of_mem hxA, h, Pi.add_apply, Set.indicator_of_notMem hxD,
            Set.mem_compl_iff, hxD, not_false_eq_true, Set.indicator_of_mem, zero_add,
            g_abs] at hxu
          rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hβ_pos.le,
            Real.norm_of_nonneg (norm_nonneg _)] at hxu
          simp only [γ_fn, Pi.add_apply, Set.indicator_of_notMem hxD, Set.mem_compl_iff, hxD,
            not_false_eq_true, Set.indicator_of_mem, zero_add, Set.indicator_of_mem hxA]
          rw [norm_add_mul_unitPhase (v x) (mul_nonneg hβ_pos.le (norm_nonneg _))]
          have htri : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
            simpa using norm_add_le (v x) (u x - v x)
          have hβ_le_one : β ≤ 1 := by linarith
          have h1 : β * ‖u x‖ ≤ ‖v x‖ + β * ‖u x - v x‖ := by
            have : β * ‖v x‖ ≤ 1 * ‖v x‖ :=
              mul_le_mul_of_nonneg_right hβ_le_one (norm_nonneg _)
            nlinarith
          have h2 : ‖g₀ x‖ ≤ β * ‖u x‖ := by
            have := mul_le_mul_of_nonneg_left hxu hβ_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul] at this
          linarith
      · simp [Set.indicator_of_notMem hxA]
    exact ⟨γ, hγ_ball_v, hγ_gamma, hγ_ball_f⟩
  exact not_isSigmaPorous_of_family_le_half hne hcl hstep ⟨g, hg, rfl⟩

/-- **Theorem 2.3**: Let $1 \le p < \infty$, $\Omega$ be a Hausdorff Borel space,
$\mu$ be a nonnegative Radon measure on $\Omega$ (`[IsFiniteMeasureOnCompacts μ]` and
`[μ.InnerRegularCompactLTTop]`), and $A \subseteq \Omega$ be a measurable set satisfying Condition
(2.1) (`HasPointwiseLpBound p μ A`). Then for each function $g : \Omega \to \mathbb{C}$ with
$g\chi_A \in L^p(\Omega, \mu)$, the set
$\Gamma_g := \{f \in L^p(\Omega, \mu) : |f| \ge |g|\chi_A \text{ a.e.}\}$ is not
$\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetLp (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet A) (hcond : HasPointwiseLpBound p μ A)
    {g : Ω → ℂ} (hg : MemLp (A.indicator g) p μ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetLp p μ A g) :=
  (not_isSigmaPorous_and_lambda_gammaSetLp μ p hp hA hcond hg).1 lam hlam

/-- **Theorem 2.3**: Under the hypotheses of Theorem 2.3, $\Gamma_g$ is not
$\sigma$-porous in $L^p(\Omega, \mu)$. -/
theorem not_isSigmaPorous_gammaSetLp (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet A) (hcond : HasPointwiseLpBound p μ A)
    {g : Ω → ℂ} (hg : MemLp (A.indicator g) p μ) :
    ¬ IsSigmaPorous (gammaSetLp p μ A g) :=
  (not_isSigmaPorous_and_lambda_gammaSetLp μ p hp hA hcond hg).2

end Theorem23

/-! ### Corollary 2.5 and Corollary 2.6 ($L^p(\Omega, \text{count})$) -/

section Corollaries25And26

variable {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- **Corollary 2.5**: The weighted point-mass measure
$\mu_\varphi := \sum_{j \in \Omega} \varphi_j \delta_j$ on a discrete space $\Omega$. -/
noncomputable def weightedPointMeasure (φ : Ω → ℝ) : Measure Ω :=
  Measure.count.withDensity (fun j ↦ ENNReal.ofReal (φ j))

omit [TopologicalSpace Ω] [DiscreteTopology Ω] [BorelSpace Ω] in
/-- Defining formula for `weightedPointMeasure`. -/
theorem weightedPointMeasure_def (φ : Ω → ℝ) :
    weightedPointMeasure φ = Measure.count.withDensity (fun j ↦ ENNReal.ofReal (φ j)) :=
  rfl

/-- Evaluation of `weightedPointMeasure φ` on a singleton `{j}`. -/
@[simp]
theorem weightedPointMeasure_singleton (φ : Ω → ℝ) (j : Ω) :
    weightedPointMeasure φ {j} = ENNReal.ofReal (φ j) := by
  rw [weightedPointMeasure_def, withDensity_apply _ (measurableSet_singleton j),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

/-- On a discrete space $\Omega$, `weightedPointMeasure φ` is finite on compacts because every
compact subset of a discrete space is finite. -/
instance isFiniteMeasureOnCompacts_weightedPointMeasure (φ : Ω → ℝ) :
    IsFiniteMeasureOnCompacts (weightedPointMeasure φ) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hfin : K.Finite := hK.finite_of_discrete
  rw [weightedPointMeasure_def, withDensity_apply _ hK.isClosed.measurableSet,
    ← hfin.coe_toFinset, lintegral_finset hfin.toFinset]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ by
    rw [Measure.count_singleton, mul_one]
    exact ENNReal.ofReal_lt_top

/-- On a discrete space $\Omega$, `weightedPointMeasure φ` is inner regular on sets of finite
measure with respect to compact (finite) sets. -/
instance innerRegularCompactLTTop_weightedPointMeasure (φ : Ω → ℝ) :
    (weightedPointMeasure φ).InnerRegularCompactLTTop := by
  classical
  refine ⟨fun s ⟨hs_meas, _⟩ r hr ↦ ?_⟩
  rw [weightedPointMeasure_def, withDensity_apply _ hs_meas, ← lintegral_indicator hs_meas,
    lintegral_count, tsum_eq_iSup_sum] at hr
  rcases lt_iSup_iff.mp hr with ⟨F, hF⟩
  let F' : Finset Ω := F.filter (· ∈ s)
  refine ⟨(F' : Set Ω), fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
    F'.finite_toSet.isCompact, ?_⟩
  rw [weightedPointMeasure_def, withDensity_apply _ F'.finite_toSet.isClosed.measurableSet,
    lintegral_finset F']
  refine hF.trans_le (le_of_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ s)]
  have h0 : ∑ x ∈ F.filter (fun x ↦ x ∉ s), s.indicator (fun j ↦ ENNReal.ofReal (φ j)) x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 _
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Set.indicator_of_mem (Finset.mem_filter.mp hx).2, Measure.count_singleton, mul_one]

/-- Proof of **Corollary 2.5** (`\label{corw}`, lines 221–224): if $\varphi_j \ge 1$ for all
$j \in \Omega$, then `weightedPointMeasure φ` satisfies Condition (2.1) (`HasPointwiseLpBound`)
on $A = \Omega$. -/
theorem hasPointwiseLpBound_weightedPointMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : Ω → ℝ} (hφ : ∀ j : Ω, 1 ≤ φ j) :
    HasPointwiseLpBound p (weightedPointMeasure φ) Set.univ := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  intro f
  refine Eventually.of_forall fun k ↦ ?_
  rw [Set.indicator_univ, Lp.norm_def]
  have hle_enn : (‖f k‖ₑ ^ p.toReal) ≤ ∫⁻ j, ‖f j‖ₑ ^ p.toReal ∂(weightedPointMeasure φ) := by
    have h1 : (‖f k‖ₑ ^ p.toReal) * (weightedPointMeasure φ {k}) ≤
        ∫⁻ j in {k}, ‖f j‖ₑ ^ p.toReal ∂(weightedPointMeasure φ) := by
      rw [lintegral_singleton]
    have h2 : ∫⁻ j in {k}, ‖f j‖ₑ ^ p.toReal ∂(weightedPointMeasure φ) ≤
        ∫⁻ j, ‖f j‖ₑ ^ p.toReal ∂(weightedPointMeasure φ) :=
      setLIntegral_le_lintegral {k} _
    have h3 : 1 ≤ weightedPointMeasure φ {k} := by
      rw [weightedPointMeasure_singleton]
      exact ENNReal.one_le_ofReal.mpr (hφ k)
    calc
      ‖f k‖ₑ ^ p.toReal = (‖f k‖ₑ ^ p.toReal) * 1 := (mul_one _).symm
      _ ≤ (‖f k‖ₑ ^ p.toReal) * (weightedPointMeasure φ {k}) :=
        mul_le_mul_of_nonneg_left h3 zero_le
      _ ≤ ∫⁻ j, ‖f j‖ₑ ^ p.toReal ∂(weightedPointMeasure φ) := h1.trans h2
  have hrpow := ENNReal.rpow_le_rpow hle_enn (one_div_nonneg.mpr hp_pos.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ← ofReal_norm] at hrpow
  exact (ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f)).mp hrpow

/-- **Corollary 2.5**: Let $\Omega$ be a discrete topological space and
$\varphi : \Omega \to [1, \infty)$ satisfy $\varphi_j \ge 1$ for all $j \in \Omega$. Then for each
$g \in L^p(\Omega, \mu_\varphi)$ ($1 \le p < \infty$), the set
$\Gamma_g := \{f \in L^p(\Omega, \mu_\varphi) : |f| \ge |g|\}$ is not $\sigma$-$\lambda$-porous
for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetLpUniv_weightedPointMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {φ : Ω → ℝ} (hφ : ∀ j : Ω, 1 ≤ φ j)
    (g : Lp ℂ p (weightedPointMeasure φ)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetLpUniv p (weightedPointMeasure φ) g) := by
  rw [gammaSetLpUniv_eq_gammaSetLp]
  refine not_isSigmaLambdaPorous_gammaSetLp (weightedPointMeasure φ) p hp MeasurableSet.univ
    (hasPointwiseLpBound_weightedPointMeasure hp hφ) ?_ hlam
  simpa using Lp.memLp g

/-- **Corollary 2.5**: $\Gamma_g$ is not $\sigma$-porous in
$L^p(\Omega, \mu_\varphi)$. -/
theorem not_isSigmaPorous_gammaSetLpUniv_weightedPointMeasure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {φ : Ω → ℝ} (hφ : ∀ j : Ω, 1 ≤ φ j)
    (g : Lp ℂ p (weightedPointMeasure φ)) :
    ¬ IsSigmaPorous (gammaSetLpUniv p (weightedPointMeasure φ) g) := by
  rw [gammaSetLpUniv_eq_gammaSetLp]
  refine not_isSigmaPorous_gammaSetLp (weightedPointMeasure φ) p hp MeasurableSet.univ
    (hasPointwiseLpBound_weightedPointMeasure hp hφ) ?_
  simpa using Lp.memLp g

/-- **Corollary 2.6** (on `Lp ℂ p Measure.count`): For $1 \le p < \infty$ and any discrete type
$\Omega$ endowed with counting measure, for each $g \in L^p(\Omega, \text{count})$, the set
$\Gamma_g := \{f \in L^p(\Omega, \text{count}) : |f| \ge |g|\}$ is not $\sigma$-$\lambda$-porous
for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetLpUniv_count {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : Lp ℂ p (Measure.count : Measure Ω)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetLpUniv p (Measure.count : Measure Ω) g) := by
  have hcount : weightedPointMeasure (fun _ : Ω ↦ (1 : ℝ)) = (Measure.count : Measure Ω) := by
    simp [weightedPointMeasure_def]
  revert g
  rw [← hcount]
  intro g
  exact not_isSigmaLambdaPorous_gammaSetLpUniv_weightedPointMeasure hp (fun _ ↦ le_rfl) g hlam

/-- **Corollary 2.6** (on `Lp ℂ p Measure.count`): $\Gamma_g$ is not $\sigma$-porous in
$L^p(\Omega, \text{count})$. -/
theorem not_isSigmaPorous_gammaSetLpUniv_count {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : Lp ℂ p (Measure.count : Measure Ω)) :
    ¬ IsSigmaPorous (gammaSetLpUniv p (Measure.count : Measure Ω) g) := by
  have hcount : weightedPointMeasure (fun _ : Ω ↦ (1 : ℝ)) = (Measure.count : Measure Ω) := by
    simp [weightedPointMeasure_def]
  revert g
  rw [← hcount]
  intro g
  exact not_isSigmaPorous_gammaSetLpUniv_weightedPointMeasure hp (fun _ ↦ le_rfl) g

end Corollaries25And26

end Papers.arxiv_2301_02908

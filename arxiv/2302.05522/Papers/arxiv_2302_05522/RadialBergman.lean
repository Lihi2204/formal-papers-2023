module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton D. Baranov, Ilgiz R. Kayumov, Diana
   M. Khammatova, Ramis Sh. Khasyanov, "Weissler and Bernoulli type inequalities in Bergman
   spaces", arXiv:2302.05522 (v1), https://arxiv.org/abs/2302.05522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Radial Bergman Weights, Moments, and Weighted Spaces

Develops the radial weighted Bergman spaces $A^p(w)$ ($0 < p < \infty$) on `Metric.ball (0 : ℂ) 1`
for normalized radial weights $w$ (`Papers.arxiv_2302_05522.IsBergmanWeight` and the stronger
$L^1([0,1))$-integrable subclass `Papers.arxiv_2302_05522.IsSummableBergmanWeight`), their
moments $h_m = \int_0^1 \rho^{m+1} w(\rho)\,\mathrm{d}\rho$ (`bergmanMoment`), and polar and
circle-average integration for `radialBergmanMeasure`.

## Main declarations

* `radialDilation`, `differentiableOn_radialDilation`:
  radial dilation $f_r(z) = f(r z)$ and holomorphicity on the unit disc for $0 \le r \le 1$.
* `bergmanMoment`, `IsBergmanWeight`, `IsSummableBergmanWeight`,
  `IsSummableBergmanWeight.isBergmanWeight`, `IsBergmanWeight.bergmanMoment_pos`,
  `IsBergmanWeight.bergmanMoment_strictAnti`, `IsBergmanWeight.bergmanMoment_even_sq_le`,
  `IsBergmanWeight.bergmanMoment_two_pow_le`:
  radial moments $h_m$, normalized weights, strict positivity/monotonicity, and Cauchy/H\"older
  moment inequalities.
* `radialBergmanMeasure`, `MemWeightedBergman`, `weightedBergmanNorm`,
  `IsBergmanWeight.isProbabilityMeasure_radialBergmanMeasure`,
  `IsBergmanWeight.lintegral_radialBergmanMeasure_eq_polar`,
  `MemWeightedBergman.weightedBergmanNorm_rpow_eq_circleAverage`,
  `IsBergmanWeight.memWeightedBergman_of_continuousOn_closedBall`:
  weighted disc probability measure, $A^p(w)$ membership and quasinorm, and polar disintegration.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 1 (`\eqref{ram}`): `radialDilation`, `bergmanMoment`, `IsBergmanWeight`,
    `IsSummableBergmanWeight`, `IsBergmanWeight.bergmanMoment_even_sq_le`, `radialBergmanMeasure`,
    `MemWeightedBergman`, `weightedBergmanNorm`.
  - Section 3 ($h_2^n \le h_{2n}$): `IsBergmanWeight.bergmanMoment_two_pow_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_05522

/-! ### Section 1: Radial Dilations on `ℂ` -/

section RadialDilation

/-- Radial dilation $f_r(z) = f(r z)$ of $f : \mathbb{C} \to \mathbb{C}$ by $r \in \mathbb{R}$. -/
def radialDilation (r : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)

/-- Definitional unfolding of `radialDilation`. -/
theorem radialDilation_def (r : ℝ) (f : ℂ → ℂ) :
    radialDilation r f = fun z ↦ f ((r : ℂ) * z) := by ext z; rw [radialDilation]

@[simp, grind =]
theorem radialDilation_apply (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    radialDilation r f z = f ((r : ℂ) * z) := by rw [radialDilation]

@[simp, grind =]
theorem radialDilation_one (f : ℂ → ℂ) : radialDilation 1 f = f := by ext z; simp

@[simp, grind =]
theorem radialDilation_zero (f : ℂ → ℂ) : radialDilation 0 f = fun _ ↦ f 0 := by ext z; simp

/-- Multiplicative composition law `(f_s)_r = f_{r s}` for `radialDilation`. -/
theorem radialDilation_mul (r s : ℝ) (f : ℂ → ℂ) :
    radialDilation (r * s) f = radialDilation r (radialDilation s f) := by
  ext z; simp only [radialDilation_apply, Complex.ofReal_mul]; congr 1; ring

/-- Radial dilation by `r ∈ [0, 1]` preserves holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_radialDilation {r : ℝ} {f : ℂ → ℂ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (radialDilation r f) (ball (0 : ℂ) 1) := by
  refine hf.comp ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn
    fun z hz ↦ ?_
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_of_nonneg hr0]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [zero_lt_one]
  · exact (mul_lt_mul_of_pos_left hz hr_pos).trans_le (by linarith)

end RadialDilation

/-! ### Section 2: Radial Bergman Moments and Weights -/

section BergmanMomentsAndWeights

/-- The $m$-th radial moment $h_m = \int_0^1 \rho^{m + 1} w(\rho)\,\mathrm{d}\rho$ of
$w : \mathbb{R} \to \mathbb{R}$. -/
def bergmanMoment (w : ℝ → ℝ) (m : ℕ) : ℝ := ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (m + 1) * w ρ

/-- Definitional unfolding of `bergmanMoment`. -/
theorem bergmanMoment_def (w : ℝ → ℝ) (m : ℕ) :
    bergmanMoment w m = ∫ ρ in Ioo (0 : ℝ) 1, ρ ^ (m + 1) * w ρ := by rw [bergmanMoment]

/-- Interval-integral representation of `bergmanMoment`. -/
theorem bergmanMoment_eq_intervalIntegral (w : ℝ → ℝ) (m : ℕ) :
    bergmanMoment w m = ∫ ρ in (0 : ℝ)..1, ρ ^ (m + 1) * w ρ := by
  rw [bergmanMoment_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- A function $w : \mathbb{R} \to \mathbb{R}$ is a normalized radial Bergman weight if $w \ge 0$ on
$[0, 1)$, $\rho \mapsto \rho w(\rho)$ is Lebesgue integrable on $(0, 1)$, and $h_0 = 1$. -/
def IsBergmanWeight (w : ℝ → ℝ) : Prop :=
  (∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
    IntegrableOn (fun ρ ↦ ρ * w ρ) (Ioo (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1

/-- Definitional unfolding of `IsBergmanWeight`. -/
theorem isBergmanWeight_def (w : ℝ → ℝ) :
    IsBergmanWeight w = ((∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
      IntegrableOn (fun ρ ↦ ρ * w ρ) (Ioo (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1) := by
  rw [IsBergmanWeight]

@[simp, grind =]
theorem isBergmanWeight_iff {w : ℝ → ℝ} :
    IsBergmanWeight w ↔ (∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
      IntegrableOn (fun ρ ↦ ρ * w ρ) (Ioo (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1 := Iff.rfl

/-- A normalized radial Bergman weight that is itself Lebesgue integrable on $[0, 1)$ (matching the
standing $L^1([0, 1))$ summability hypothesis in the source paper). -/
def IsSummableBergmanWeight (w : ℝ → ℝ) : Prop :=
  (∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
    IntegrableOn w (Ico (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1

/-- Definitional unfolding of `IsSummableBergmanWeight`. -/
theorem isSummableBergmanWeight_def (w : ℝ → ℝ) :
    IsSummableBergmanWeight w = ((∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
      IntegrableOn w (Ico (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1) := by
  rw [IsSummableBergmanWeight]

@[simp, grind =]
theorem isSummableBergmanWeight_iff {w : ℝ → ℝ} :
    IsSummableBergmanWeight w ↔ (∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ) ∧
      IntegrableOn w (Ico (0 : ℝ) 1) volume ∧ bergmanMoment w 0 = 1 := Iff.rfl

namespace IsBergmanWeight

/-- A radial Bergman weight is nonnegative on `[0, 1)`. -/
theorem nonneg {w : ℝ → ℝ} (hw : IsBergmanWeight w) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    0 ≤ w ρ := hw.1 ρ hρ

/-- For a radial Bergman weight `w`, `ρ ↦ ρ * w ρ` is Lebesgue integrable on `(0, 1)`. -/
theorem integrableOn_mul {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    IntegrableOn (fun ρ ↦ ρ * w ρ) (Ioo (0 : ℝ) 1) volume := hw.2.1

/-- Normalization $h_0 = 1$ for any radial Bergman weight. -/
theorem bergmanMoment_zero {w : ℝ → ℝ} (hw : IsBergmanWeight w) : bergmanMoment w 0 = 1 := hw.2.2

/-- Any nonnegative Lebesgue-integrable function `w` on `[0, 1)` with `bergmanMoment w 0 = 1`
is a radial Bergman weight. -/
theorem of_integrableOn_Ico {w : ℝ → ℝ} (h_nonneg : ∀ ρ ∈ Ico (0 : ℝ) 1, 0 ≤ w ρ)
    (h_int : IntegrableOn w (Ico (0 : ℝ) 1) volume) (h_zero : bergmanMoment w 0 = 1) :
    IsBergmanWeight w := by
  refine ⟨h_nonneg, ?_, h_zero⟩
  have h_ioo : IntegrableOn w (Ioo (0 : ℝ) 1) volume := h_int.mono_set Ioo_subset_Ico_self
  refine Integrable.mono' h_ioo
    (measurable_id.aestronglyMeasurable.mul h_ioo.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  rw [norm_mul, Real.norm_of_nonneg hρ.1.le, Real.norm_of_nonneg (h_nonneg ρ ⟨hρ.1.le, hρ.2⟩)]
  exact mul_le_of_le_one_left (h_nonneg ρ ⟨hρ.1.le, hρ.2⟩) hρ.2.le

/-- Every moment integrand `ρ ↦ ρ ^ (m + 1) * w ρ` of a radial Bergman weight is Lebesgue integrable
on `(0, 1)`. -/
theorem integrableOn_pow_mul {w : ℝ → ℝ} (hw : IsBergmanWeight w) (m : ℕ) :
    IntegrableOn (fun ρ ↦ ρ ^ (m + 1) * w ρ) (Ioo (0 : ℝ) 1) volume := by
  have hw_ae : AEMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (measurable_id.inv.aemeasurable.mul hw.integrableOn_mul.aestronglyMeasurable.aemeasurable).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        inv_mul_cancel_left₀ hρ.1.ne' (w ρ))
  refine Integrable.mono' hw.integrableOn_mul
    (((continuous_pow (m + 1)).measurable.aemeasurable.mul hw_ae).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  have hw_nn : 0 ≤ w ρ := hw.nonneg ⟨hρ.1.le, hρ.2⟩
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hρ.1.le _), Real.norm_of_nonneg hw_nn,
    pow_succ, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg hρ.1.le hw_nn) (pow_le_one₀ hρ.1.le hρ.2.le)

private lemma setIntegral_mul_pos {w f : ℝ → ℝ} (hw : IsBergmanWeight w)
    (hf_pos : ∀ ρ ∈ Ioo (0 : ℝ) 1, 0 < f ρ)
    (hf_int : IntegrableOn (fun ρ ↦ f ρ * w ρ) (Ioo (0 : ℝ) 1) volume) :
    0 < ∫ ρ in Ioo (0 : ℝ) 1, f ρ * w ρ := by
  have hnn : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ f ρ * w ρ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
      mul_nonneg (hf_pos ρ hρ).le (hw.nonneg ⟨hρ.1.le, hρ.2⟩)
  have hge : 0 ≤ ∫ ρ in Ioo (0 : ℝ) 1, f ρ * w ρ := integral_nonneg_of_ae hnn
  rcases lt_or_eq_of_le hge with hpos | hzero
  · exact hpos
  · exfalso
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hzero.symm
    have hae_w0 : (fun ρ ↦ ρ ^ (0 + 1) * w ρ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioo] with ρ hρ0 hρ
      simp [(mul_eq_zero.mp hρ0).resolve_left (hf_pos ρ hρ).ne']
    have h0_eq : bergmanMoment w 0 = 0 := by
      rw [bergmanMoment_def, integral_congr_ae hae_w0, integral_zero]
    linarith [hw.bergmanMoment_zero]

/-- Every radial moment `bergmanMoment w m` (`m : ℕ`) of a Bergman weight is strictly positive. -/
theorem bergmanMoment_pos {w : ℝ → ℝ} (hw : IsBergmanWeight w) (m : ℕ) :
    0 < bergmanMoment w m :=
  setIntegral_mul_pos hw (fun _ hρ ↦ pow_pos hρ.1 _) (hw.integrableOn_pow_mul m)

/-- The moment sequence `m ↦ bergmanMoment w m` of a radial Bergman weight is strictly
decreasing. -/
theorem bergmanMoment_strictAnti {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    StrictAnti (bergmanMoment w) := by
  intro m n hmn
  have hdiff_eq : bergmanMoment w m - bergmanMoment w n =
      ∫ ρ in Ioo (0 : ℝ) 1, (ρ ^ (m + 1) - ρ ^ (n + 1)) * w ρ := by
    rw [bergmanMoment_def, bergmanMoment_def,
      ← integral_sub (hw.integrableOn_pow_mul m) (hw.integrableOn_pow_mul n)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hpos := setIntegral_mul_pos hw
    (fun _ hρ ↦ sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hρ.1 hρ.2 (Nat.add_lt_add_right hmn 1)))
    (((hw.integrableOn_pow_mul m).sub (hw.integrableOn_pow_mul n)).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo)
  linarith

/-- The moment sequence `m ↦ bergmanMoment w m` of a radial Bergman weight is antitone. -/
theorem bergmanMoment_antitone {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    Antitone (bergmanMoment w) := hw.bergmanMoment_strictAnti.antitone

/-- Every radial moment `bergmanMoment w m` of a Bergman weight is bounded above by `1`. -/
theorem bergmanMoment_le_one {w : ℝ → ℝ} (hw : IsBergmanWeight w) (m : ℕ) :
    bergmanMoment w m ≤ 1 := hw.bergmanMoment_zero ▸ hw.bergmanMoment_antitone (Nat.zero_le m)

/-- For every positive index `0 < m`, `bergmanMoment w m < 1`. -/
theorem bergmanMoment_lt_one_of_pos {w : ℝ → ℝ} (hw : IsBergmanWeight w) {m : ℕ} (hm : 0 < m) :
    bergmanMoment w m < 1 := hw.bergmanMoment_zero ▸ hw.bergmanMoment_strictAnti hm

/-- In particular, the second moment $h_2$ lies strictly between $0$ and $1$. -/
theorem bergmanMoment_two_mem_Ioo {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    bergmanMoment w 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨hw.bergmanMoment_pos 2, hw.bergmanMoment_lt_one_of_pos two_pos⟩

/-- **Cauchy--Schwarz inequality for even Bergman moments**: for every `1 ≤ m`,
$h_{2m}^2 \le h_{2(m - 1)} h_{2(m + 1)}$. -/
theorem bergmanMoment_even_sq_le {w : ℝ → ℝ} (hw : IsBergmanWeight w) {m : ℕ} (hm : 1 ≤ m) :
    bergmanMoment w (2 * m) ^ 2 ≤
      bergmanMoment w (2 * (m - 1)) * bergmanMoment w (2 * (m + 1)) := by
  set A := bergmanMoment w (2 * (m - 1))
  set B := bergmanMoment w (2 * m)
  set C := bergmanMoment w (2 * (m + 1))
  have hA_pos : 0 < A := hw.bergmanMoment_pos (2 * (m - 1))
  set t : ℝ := B / A
  let q1 : ℝ → ℝ := fun ρ ↦ t ^ 2 * (ρ ^ (2 * (m - 1) + 1) * w ρ)
  let q2 : ℝ → ℝ := fun ρ ↦ 2 * t * (ρ ^ (2 * m + 1) * w ρ)
  let q3 : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * (m + 1) + 1) * w ρ
  have hq1 : IntegrableOn q1 (Ioo (0 : ℝ) 1) volume :=
    (hw.integrableOn_pow_mul (2 * (m - 1))).const_mul (t ^ 2)
  have hq2 : IntegrableOn q2 (Ioo (0 : ℝ) 1) volume :=
    (hw.integrableOn_pow_mul (2 * m)).const_mul (2 * t)
  have hq3 : IntegrableOn q3 (Ioo (0 : ℝ) 1) volume := hw.integrableOn_pow_mul (2 * (m + 1))
  have hquad_nn : ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ (q1 ρ - q2 ρ) + q3 ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hsq : (q1 ρ - q2 ρ) + q3 ρ = (t * ρ ^ (m - 1) - ρ ^ (m + 1)) ^ 2 * (ρ * w ρ) := by
      dsimp [q1, q2, q3]
      rw [show 2 * (m - 1) + 1 = (m - 1) + (m - 1) + 1 by omega,
        show 2 * m + 1 = (m - 1) + (m + 1) + 1 by omega,
        show 2 * (m + 1) + 1 = (m + 1) + (m + 1) + 1 by omega]
      simp only [pow_add, pow_one]; ring
    rw [hsq]; exact mul_nonneg (sq_nonneg _) (mul_nonneg hρ.1.le (hw.nonneg ⟨hρ.1.le, hρ.2⟩))
  have hint_nn : 0 ≤ ∫ ρ in Ioo (0 : ℝ) 1, ((q1 ρ - q2 ρ) + q3 ρ) := integral_nonneg_of_ae hquad_nn
  rw [integral_add (f := fun ρ ↦ q1 ρ - q2 ρ) (g := q3) (hq1.sub hq2) hq3,
    integral_sub hq1 hq2] at hint_nn
  dsimp only [q1, q2, q3] at hint_nn
  rw [integral_const_mul, integral_const_mul, ← bergmanMoment_def, ← bergmanMoment_def,
    ← bergmanMoment_def] at hint_nn
  have hident : A * (t ^ 2 * A - 2 * t * B + C) = A * C - B ^ 2 := by
    dsimp [t]; field_simp [hA_pos.ne']; ring
  linarith [mul_nonneg hA_pos.le hint_nn]

/-- **H\"older lower bound for even Bergman moments**: $h_2^n \le h_{2n}$ for all
$n \in \mathbb{N}$. -/
theorem bergmanMoment_two_pow_le {w : ℝ → ℝ} (hw : IsBergmanWeight w) (n : ℕ) :
    bergmanMoment w 2 ^ n ≤ bergmanMoment w (2 * n) := by
  have hstep : ∀ k : ℕ,
      bergmanMoment w 2 * bergmanMoment w (2 * k) ≤ bergmanMoment w (2 * (k + 1)) := fun k ↦ by
    induction k with
    | zero => simp [hw.bergmanMoment_zero]
    | succ k ih =>
      have hcs := hw.bergmanMoment_even_sq_le (m := k + 1) (by omega)
      simp only [add_tsub_cancel_right] at hcs
      have hk1_pos := hw.bergmanMoment_pos (2 * (k + 1))
      have hk_pos := hw.bergmanMoment_pos (2 * k)
      have h1 : bergmanMoment w 2 * bergmanMoment w (2 * k) * bergmanMoment w (2 * (k + 1)) ≤
          bergmanMoment w (2 * k) * bergmanMoment w (2 * (k + 2)) :=
        (mul_le_mul_of_nonneg_right ih hk1_pos.le).trans (by rw [← sq]; exact hcs)
      exact le_of_mul_le_mul_left (by linarith) hk_pos
  induction n with
  | zero => simp [hw.bergmanMoment_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (hw.bergmanMoment_pos 2).le).trans (hstep n)

end IsBergmanWeight

namespace IsSummableBergmanWeight

/-- A summable radial Bergman weight is nonnegative on `[0, 1)`. -/
theorem nonneg {w : ℝ → ℝ} (hw : IsSummableBergmanWeight w) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    0 ≤ w ρ := hw.1 ρ hρ

/-- A summable radial Bergman weight is Lebesgue integrable on `[0, 1)`. -/
theorem integrableOn {w : ℝ → ℝ} (hw : IsSummableBergmanWeight w) :
    IntegrableOn w (Ico (0 : ℝ) 1) volume := hw.2.1

/-- Normalization $h_0 = 1$ for any summable radial Bergman weight. -/
theorem bergmanMoment_zero {w : ℝ → ℝ} (hw : IsSummableBergmanWeight w) :
    bergmanMoment w 0 = 1 := hw.2.2

/-- Every summable radial Bergman weight is a radial Bergman weight. -/
theorem isBergmanWeight {w : ℝ → ℝ} (hw : IsSummableBergmanWeight w) : IsBergmanWeight w :=
  IsBergmanWeight.of_integrableOn_Ico hw.1 hw.2.1 hw.2.2

end IsSummableBergmanWeight

end BergmanMomentsAndWeights

/-! ### Section 3: Weighted Bergman Measure `radialBergmanMeasure` and Space $A^p(w)$ -/

section RadialBergmanMeasureAndSpace

/-- The weighted Bergman measure $(2\pi)^{-1} w(|z|)\,\mathrm{d}A(z)$ on `Metric.ball (0 : ℂ) 1`
(where $A$ denotes planar Lebesgue measure `volume`). -/
def radialBergmanMeasure (w : ℝ → ℝ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * w ‖z‖))

/-- Definitional unfolding of `radialBergmanMeasure`. -/
theorem radialBergmanMeasure_def (w : ℝ → ℝ) :
    radialBergmanMeasure w =
      (volume.restrict (ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * w ‖z‖)) := by
  rw [radialBergmanMeasure]

/-- `radialBergmanMeasure w` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_radialBergmanMeasure (w : ℝ → ℝ) :
    ∀ᵐ z ∂radialBergmanMeasure w, z ∈ ball (0 : ℂ) 1 := by
  rw [radialBergmanMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem isOpen_ball.measurableSet)

/-- Every function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`radialBergmanMeasure w`. -/
theorem aestronglyMeasurable_radialBergmanMeasure_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {w : ℝ → ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (radialBergmanMeasure w) := by
  rw [radialBergmanMeasure_def]
  exact (hg.aestronglyMeasurable isOpen_ball.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

private lemma exists_radialBergmanMeasure_eq_diskAreaMeasure_withDensity
    {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    ∃ w₀ : ℝ → ℝ, Measurable w₀ ∧ (∀ ρ : ℝ, 0 ≤ w₀ ρ) ∧
      w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w₀ ∧
      (fun z : ℂ ↦ w ‖z‖) =ᵐ[volume.restrict (ball (0 : ℂ) 1)] (fun z : ℂ ↦ w₀ ‖z‖) ∧
      radialBergmanMeasure w =
        diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (2⁻¹ * w₀ ‖z‖)) := by
  have hw_aemeas : AEMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (measurable_id.inv.aemeasurable.mul hw.integrableOn_mul.aestronglyMeasurable.aemeasurable).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        inv_mul_cancel_left₀ hρ.1.ne' (w ρ))
  let w₀ : ℝ → ℝ := fun ρ ↦ max 0 ((Ioo (0 : ℝ) 1).indicator (hw_aemeas.mk w) ρ)
  have hw₀_meas : Measurable w₀ :=
    measurable_const.max (hw_aemeas.measurable_mk.indicator measurableSet_Ioo)
  have hw₀_nn : ∀ ρ : ℝ, 0 ≤ w₀ ρ := fun _ ↦ le_max_left 0 _
  have hw_ae_Ioo : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w₀ := by
    filter_upwards [hw_aemeas.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with ρ hmk hρ
    dsimp [w₀]; rw [indicator_of_mem hρ, ← hmk, max_eq_right (hw.nonneg ⟨hρ.1.le, hρ.2⟩)]
  have hnull_Ioo : volume ({ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ w ρ ≠ w₀ ρ}) = 0 := by
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp hw_ae_Ioo
    rw [ae_iff] at hae; convert hae using 2; ext ρ; simp only [Set.mem_ofPred_eq, mem_Ioo]; tauto
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_Ioo
  let M : Set ℝ := N ∩ Ioo (0 : ℝ) 1
  have hM_meas : MeasurableSet M := hN_meas.inter measurableSet_Ioo
  have hM_zero : volume M = 0 := measure_mono_null inter_subset_left hN_zero
  let E : Set ℂ := {z : ℂ | ‖z‖ ∈ M}
  have hE_meas : MeasurableSet E := continuous_norm.measurable hM_meas
  have hE_disk_zero : diskAreaMeasure E = 0 := by
    rw [← lintegral_indicator_one hE_meas,
      lintegral_diskAreaMeasure_eq_polar _ (measurable_one.indicator hE_meas)]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, E.indicator 1 (circleMap 0 r θ) =
          M.indicator (fun r ↦ ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi)) r := fun r hr ↦ by
      have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hrM : r ∈ M
      · have hind : ∀ θ : ℝ, E.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r θ) = 1 := fun θ ↦
          indicator_of_mem (by change ‖circleMap 0 r θ‖ ∈ M; rw [hnorm]; exact hrM) _
        simp_rw [hind, indicator_of_mem hrM, setLIntegral_one, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
      · have hind : ∀ θ : ℝ, E.indicator (1 : ℂ → ℝ≥0∞) (circleMap 0 r θ) = 0 := fun θ ↦
          indicator_of_notMem (by change ‖circleMap 0 r θ‖ ∉ M; rw [hnorm]; exact hrM) _
        simp_rw [hind, indicator_of_notMem hrM, lintegral_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_indicator hM_meas,
      inter_eq_left.mpr inter_subset_right, setLIntegral_measure_zero M _ hM_zero, mul_zero]
  have hE_vol_zero : volume E = 0 := by
    have hE_sub : E ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ mem_ball_zero_iff.mpr hz.2.2
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hE_meas,
      inter_eq_left.mpr hE_sub] at hE_disk_zero
    exact (mul_eq_zero.mp hE_disk_zero).resolve_left
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  have hw_ball : (fun z : ℂ ↦ w ‖z‖) =ᵐ[volume.restrict (ball (0 : ℂ) 1)] (fun z : ℂ ↦ w₀ ‖z‖) := by
    refine (ae_restrict_iff' isOpen_ball.measurableSet).mpr (ae_iff.mpr ?_)
    refine measure_mono_null (t := ({0} : Set ℂ) ∪ E) (fun z hz ↦ ?_)
      (measure_union_null_iff.mpr ⟨measure_singleton 0, hE_vol_zero⟩)
    simp only [Set.mem_ofPred_eq, not_imp] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (mem_singleton 0)
    · exact Or.inr ⟨hN_sub ⟨⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz.1⟩, hz.2⟩,
        ⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz.1⟩⟩
  refine ⟨w₀, hw₀_meas, hw₀_nn, hw_ae_Ioo, hw_ball, ?_⟩
  rw [radialBergmanMeasure_def, withDensity_congr_ae
    (hw_ball.mono fun z hz ↦ congrArg (fun x ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * x)) hz)]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, diskAreaMeasure_def, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z ↦ by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]; congr 1; rw [mul_inv_rev]; ring

namespace IsBergmanWeight

/-- Polar-coordinate Tonelli formula for Lebesgue integrals against `radialBergmanMeasure w`. -/
theorem lintegral_radialBergmanMeasure_eq_polar {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂radialBergmanMeasure w =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (ρ * w ρ) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 ρ θ) := by
  obtain ⟨w₀, hw₀_meas, _, hw_Ioo, _, hmeas_eq⟩ :=
    exists_radialBergmanMeasure_eq_diskAreaMeasure_withDensity hw
  have hdens_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (2⁻¹ * w₀ ‖z‖)) :=
    ((hw₀_meas.comp continuous_norm.measurable).const_mul _).ennreal_ofReal
  rw [hmeas_eq, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hg,
    lintegral_diskAreaMeasure_eq_polar _ (hdens_meas.mul hg)]
  have hinner : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ((fun z : ℂ ↦ ENNReal.ofReal (2⁻¹ * w₀ ‖z‖)) * g) (circleMap 0 ρ θ) =
        ENNReal.ofReal 2⁻¹ *
          (ENNReal.ofReal (ρ * w₀ ρ) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 ρ θ)) := by
    intro ρ hρ
    dsimp only [Pi.mul_apply]
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 ρ θ‖ = ρ := fun θ ↦ by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul hρ.1.le, show ρ * (2⁻¹ * w₀ ρ) = 2⁻¹ * (ρ * w₀ ρ) by ring,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
    show Real.pi⁻¹ * 2⁻¹ = (2 * Real.pi)⁻¹ by ring]
  congr 1
  exact lintegral_congr_ae (hw_Ioo.symm.mono fun ρ hρ ↦ by dsimp only at hρ ⊢; rw [hρ])

/-- For every radial Bergman weight `w`, `radialBergmanMeasure w` is a probability measure. -/
theorem isProbabilityMeasure_radialBergmanMeasure {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    IsProbabilityMeasure (radialBergmanMeasure w) := by
  refine ⟨?_⟩
  have h1 := hw.lintegral_radialBergmanMeasure_eq_polar (g := fun _ ↦ 1) measurable_const
  rw [lintegral_const, one_mul] at h1; rw [h1]
  have hθ : ∫⁻ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_one, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  simp_rw [hθ]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hw.integrableOn_mul
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        mul_nonneg hρ.1.le (hw.nonneg ⟨hρ.1.le, hρ.2⟩))]
  have hm0 : ∫ ρ in Ioo (0 : ℝ) 1, ρ * w ρ = 1 := by
    simpa [bergmanMoment_def] using hw.bergmanMoment_zero
  rw [hm0, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- Bochner integration against `radialBergmanMeasure w` equals `(2 * π)⁻¹` times planar Lebesgue
integration of `z ↦ w ‖z‖ • g z` over `Metric.ball (0 : ℂ) 1`. -/
theorem integral_radialBergmanMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : IsBergmanWeight w) (g : ℂ → E) :
    ∫ z, g z ∂radialBergmanMeasure w =
      (2 * Real.pi)⁻¹ • ∫ z in ball (0 : ℂ) 1, w ‖z‖ • g z := by
  obtain ⟨w₀, hw₀_meas, hw₀_nn, _, hw_ball, _⟩ :=
    exists_radialBergmanMeasure_eq_diskAreaMeasure_withDensity hw
  have hdens_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * w₀ ‖z‖)) :=
    ((hw₀_meas.comp continuous_norm.measurable).const_mul _).ennreal_ofReal
  rw [radialBergmanMeasure_def, withDensity_congr_ae
      (hw_ball.mono fun z hz ↦ congrArg (fun x ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * x)) hz),
    integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (hw_ball.symm.mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (hw₀_nn _)), hz,
    mul_smul]

/-- Polar `circleAverage` Fubini formula for Bochner integrals against `radialBergmanMeasure w`. -/
theorem integral_radialBergmanMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ → ℝ} (hw : IsBergmanWeight w) {g : ℂ → E}
    (hg : Integrable g (radialBergmanMeasure w)) :
    ∫ z, g z ∂radialBergmanMeasure w =
      ∫ ρ in Ioo (0 : ℝ) 1, (ρ * w ρ) • Real.circleAverage g 0 ρ := by
  obtain ⟨w₀, hw₀_meas, hw₀_nn, hw_Ioo, _, hmeas_eq⟩ :=
    exists_radialBergmanMeasure_eq_diskAreaMeasure_withDensity hw
  have hdens_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (2⁻¹ * w₀ ‖z‖)) :=
    ((hw₀_meas.comp continuous_norm.measurable).const_mul _).ennreal_ofReal
  rw [hmeas_eq] at hg ⊢
  have htoReal : ∀ z : ℂ, (ENNReal.ofReal (2⁻¹ * w₀ ‖z‖)).toReal • g z = (2⁻¹ * w₀ ‖z‖) • g z :=
    fun _ ↦ by rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hw₀_nn _))]
  have hg_disk : Integrable (fun z ↦ (2⁻¹ * w₀ ‖z‖) • g z) diskAreaMeasure :=
    ((integrable_withDensity_iff_integrable_smul' hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hg).congr
      (Eventually.of_forall htoReal)
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (Eventually.of_forall htoReal),
    integral_diskAreaMeasure_eq_integral_circleAverage hg_disk]
  refine integral_congr_ae ?_
  filter_upwards [hw_Ioo.symm, ae_restrict_mem measurableSet_Ioo] with ρ hρ_eq hρ
  have havg : Real.circleAverage (fun z ↦ (2⁻¹ * w₀ ‖z‖) • g z) 0 ρ =
      (2⁻¹ * w₀ ρ) • Real.circleAverage g 0 ρ := by
    rw [← Real.circleAverage_smul]
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ.1] using hz
    simp [hzn]
  rw [havg, smul_smul, hρ_eq]; congr 1; ring

/-- Polar `circleAverage` Fubini formula for real-valued functions against
`radialBergmanMeasure w`. -/
theorem integral_radialBergmanMeasure_eq_circleAverage_real {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {g : ℂ → ℝ} (hg : Integrable g (radialBergmanMeasure w)) :
    ∫ z, g z ∂radialBergmanMeasure w =
      ∫ ρ in Ioo (0 : ℝ) 1, ρ * w ρ * Real.circleAverage g 0 ρ := by
  simpa [smul_eq_mul] using hw.integral_radialBergmanMeasure_eq_circleAverage hg

end IsBergmanWeight

/-- Membership predicate $f \in A^p(w)$ ($0 < p < \infty$): $f$ is holomorphic on
`Metric.ball (0 : ℂ) 1` and belongs to $L^p(\mathbb{D}, (2\pi)^{-1} w(|z|)\,\mathrm{d}A(z))$. -/
def MemWeightedBergman (p : ℝ) (w : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  0 < p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    MemLp f (ENNReal.ofReal p) (radialBergmanMeasure w)

/-- Definitional unfolding of `MemWeightedBergman`. -/
theorem memWeightedBergman_def (p : ℝ) (w : ℝ → ℝ) (f : ℂ → ℂ) :
    MemWeightedBergman p w f = (0 < p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      MemLp f (ENNReal.ofReal p) (radialBergmanMeasure w)) := by rw [MemWeightedBergman]

@[simp, grind =]
theorem memWeightedBergman_iff {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ} :
    MemWeightedBergman p w f ↔ 0 < p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      MemLp f (ENNReal.ofReal p) (radialBergmanMeasure w) := Iff.rfl

/-- The weighted Bergman quasinorm $\|f\|_{A^p(w)}$ via `eLpNorm` wrt `radialBergmanMeasure w`. -/
def weightedBergmanNorm (p : ℝ) (w : ℝ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) (radialBergmanMeasure w)).toReal

/-- Definitional unfolding of `weightedBergmanNorm`. -/
theorem weightedBergmanNorm_def (p : ℝ) (w : ℝ → ℝ) (f : ℂ → ℂ) :
    weightedBergmanNorm p w f =
      (eLpNorm f (ENNReal.ofReal p) (radialBergmanMeasure w)).toReal := by
  rw [weightedBergmanNorm]

/-- Nonnegativity of `weightedBergmanNorm`. -/
theorem weightedBergmanNorm_nonneg (p : ℝ) (w : ℝ → ℝ) (f : ℂ → ℂ) :
    0 ≤ weightedBergmanNorm p w f := ENNReal.toReal_nonneg

namespace MemWeightedBergman

/-- Positive exponent `0 < p` from `MemWeightedBergman p w f`. -/
theorem pos {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ} (hf : MemWeightedBergman p w f) : 0 < p := hf.1

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1` from `MemWeightedBergman p w f`. -/
theorem differentiableOn {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ} (hf : MemWeightedBergman p w f) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := hf.2.1

/-- `MemLp` membership with respect to `radialBergmanMeasure w` from `MemWeightedBergman p w f`. -/
theorem memLp {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ} (hf : MemWeightedBergman p w f) :
    MemLp f (ENNReal.ofReal p) (radialBergmanMeasure w) := hf.2.2

/-- Integrability of `z ↦ ‖f z‖ ^ p` against `radialBergmanMeasure w` for `f ∈ A^p(w)`. -/
theorem integrable_norm_rpow {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ} (hf : MemWeightedBergman p w f) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (radialBergmanMeasure w) := by
  simpa [ENNReal.toReal_ofReal hf.pos.le] using
    hf.memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hf.pos).ne' ENNReal.ofReal_ne_top

/-- For `f ∈ A^p(w)`, `weightedBergmanNorm p w f ^ p` equals the integral of `‖f z‖ ^ p`. -/
theorem weightedBergmanNorm_rpow_eq_integral {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf : MemWeightedBergman p w f) :
    weightedBergmanNorm p w f ^ p = ∫ z, ‖f z‖ ^ p ∂radialBergmanMeasure w := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hf.pos).ne'
  rw [weightedBergmanNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      hf.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hf.pos.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hf.pos.ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hf.integrable_norm_rpow.aestronglyMeasurable]
  congr 1; exact lintegral_congr fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hf.pos.le]

/-- Explicit planar area integral formula for `weightedBergmanNorm p w f ^ p`. -/
theorem weightedBergmanNorm_rpow_eq_setIntegral_ball {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf : MemWeightedBergman p w f) (hw : IsBergmanWeight w) :
    weightedBergmanNorm p w f ^ p =
      (2 * Real.pi)⁻¹ * ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p * w ‖z‖ := by
  rw [hf.weightedBergmanNorm_rpow_eq_integral, hw.integral_radialBergmanMeasure_eq, smul_eq_mul]
  congr 1; exact setIntegral_congr_fun isOpen_ball.measurableSet fun _ _ ↦ by
    rw [smul_eq_mul, mul_comm]

/-- Polar circle-average formula for `weightedBergmanNorm p w f ^ p`. -/
theorem weightedBergmanNorm_rpow_eq_circleAverage {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ}
    (hf : MemWeightedBergman p w f) (hw : IsBergmanWeight w) :
    weightedBergmanNorm p w f ^ p =
      ∫ ρ in Ioo (0 : ℝ) 1, ρ * w ρ * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
  rw [hf.weightedBergmanNorm_rpow_eq_integral,
    hw.integral_radialBergmanMeasure_eq_circleAverage_real hf.integrable_norm_rpow]

end MemWeightedBergman

/-- Any function holomorphic on `Metric.ball (0 : ℂ) 1` and continuous on
`Metric.closedBall (0 : ℂ) 1` belongs to $A^p(w)$ for every radial Bergman weight `w` (`0 < p`). -/
theorem IsBergmanWeight.memWeightedBergman_of_continuousOn_closedBall {w : ℝ → ℝ}
    (hw : IsBergmanWeight w) {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    MemWeightedBergman p w f := by
  have _ : IsProbabilityMeasure (radialBergmanMeasure w) :=
    hw.isProbabilityMeasure_radialBergmanMeasure
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) (continuous_norm.comp_continuousOn hf_cont)
  refine ⟨hp, hf_diff, MemLp.of_bound (aestronglyMeasurable_radialBergmanMeasure_of_continuousOn
    (hf_cont.mono ball_subset_closedBall)) ‖f z₀‖ ?_⟩
  filter_upwards [ae_mem_ball_radialBergmanMeasure w] with z hz
  exact hmax (ball_subset_closedBall hz)

end RadialBergmanMeasureAndSpace

end Papers.arxiv_2302_05522

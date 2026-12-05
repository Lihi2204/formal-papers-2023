module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangmei Sun, Fangqin Ye, Liuchang Zhou, "A
   Ces\`aro-like operator from Besov spaces to some spaces of analytic functions",
   arXiv:2305.02717, https://arxiv.org/abs/2305.02717v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskBanach.Inclusion
public import PaperLib.Analysis.Complex.MobiusBesov.Space
public import PaperLib.Analysis.Complex.MobiusBesov.Growth
public import PaperLib.Analysis.Complex.MeanLipschitz.Space
public import PaperLib.Analysis.Complex.CesaroOperator.Basic
public import Papers.arxiv_2305_02717.MomentCharacterization
public import Papers.arxiv_2305_02717.KernelCharacterization
public import Papers.arxiv_2305_02717.CesaroRadialEstimates

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Boundedness of $\mathcal{C}_\mu$ from Besov Spaces (`arXiv:2305.02717`, Section 3)

Formalizes the integral representation of $\mathcal{C}_\mu$ and its complete boundedness
characterization from Besov spaces $B_p(\mathbb{D})$ into any analytic Banach space $X$ on
$\mathbb{D}$ sandwiched between $\Lambda^s_{1/s}$ and the Bloch space $\mathcal{B}$, together
with the $p = s = 2$ specialization to the Dirichlet space $\mathcal{D} \simeq B_2(\mathbb{D})$.

## Main declarations

* `lemma_C_integral_rep`: integral and Taylor-series representation of `Complex.cesaroLikeOp μ`.
* `CesaroOpBoundedInto`, `cesaroOpBoundedInto_iff`: boundedness predicate for
  `Complex.cesaroLikeOp μ` from `Complex.DiskBesovSpace p` into an analytic Banach space `X`.
* `CesaroOpBoundedDirichletInto`, `cesaroOpBoundedDirichletInto_iff`,
  `cesaroOpBoundedDirichletInto_iff_besovTwo`: boundedness predicate on
  `Complex.DiskDirichletSpace 2` and equivalence with `Complex.DiskBesovSpace 2`.
* `cesaroMeanLipschitzOp`, `cesaroMeanLipschitzOp_apply_of_mem`: bounded linear realization of
  `Complex.cesaroLikeOp μ` into `Complex.DiskMeanLipschitzSpace s (1 / s)` under the
  $(1/q)$-logarithmic $1$-Carleson hypothesis.
* `unitIntervalLogCarlesonRatio_le_of_bloch_logTest`: lower bound on the logarithmic Carleson
  ratio via normalized logarithmic test functions evaluated through the Bloch space.
* `theorem_3_1`: characterization of boundedness `CesaroOpBoundedInto μ p X` iff
  `Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ`.
* `theorem_A_ggmm_of_theorem_3_1`, `theorem_A_ggmm_part_i`, `theorem_A_ggmm_part_ii`: the
  $p = s = 2$ Dirichlet-space characterization and its two one-sided implications.

## Source correspondence

In `main.tex` (`arXiv:2305.02717v1`):
* Theorem A (`\label{GGMMTh7}`, lines 173–185): `theorem_A_ggmm_of_theorem_3_1`,
  `theorem_A_ggmm_part_i`, `theorem_A_ggmm_part_ii`.
* Lemma C (`\label{inter re}`, lines 437–442): `lemma_C_integral_rep`.
* Theorem 3.1 (`\label{th3.1}`, lines 445–531): `CesaroOpBoundedInto`, `cesaroMeanLipschitzOp`,
  `unitIntervalLogCarlesonRatio_le_of_bloch_logTest`, `theorem_3_1`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

private lemma conj_exponent_pos {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) : 0 < q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1q : 1 / q = (p - 1) / p := by
    have : 1 / q = 1 - 1 / p := by linarith
    rw [this]; field_simp [hp0.ne']
  have h1q_pos : 0 < 1 / q := by rw [h1q]; exact div_pos (sub_pos.mpr hp) hp0
  exact one_div_pos.mp h1q_pos

private lemma one_le_log_exp_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  have hb2 : |Real.exp 1 - ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)| < 1 / 4 :=
    hb.trans_lt (by simp [Nat.succ_eq_add_one]; norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  linarith [(abs_lt.mp hb2).2]

/-! ### Integral Representation and Operator Boundedness Predicates -/

section DefinitionsAndLemmaC

/-- For any holomorphic function $f \in H(\mathbb{D})$, any finite Borel measure $\mu$ on
$[0, 1)$, and any $z \in \mathbb{D}$, the Taylor series defining `Complex.cesaroLikeOp μ f z`
converges to the integral representation $\int_{[0, 1)} \frac{f(tz)}{1 - tz} \, d\mu(t)$. -/
theorem lemma_C_integral_rep {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.cesaroLikeOp μ f z =
      ∫ t in Ico (0 : ℝ) 1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) ∂μ ∧
    HasSum (fun n : ℕ ↦
      ((measureMoment μ n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (Nat.factorial k : ℂ))) * z ^ n)
      (∫ t in Ico (0 : ℝ) 1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) ∂μ) := by
  refine ⟨?_, ?_⟩
  · simp [Complex.cesaroLikeOp_apply_of_mem μ f hz, Complex.cesaroLikeKernel_def]
  · simpa [Complex.cesaroLikeOp_apply_of_mem μ f hz, Complex.cesaroLikeKernel_def] using
      Complex.hasSum_cesaroLikeOp_taylor (μ := μ) hf hz

/-- Boundedness of `Complex.cesaroLikeOp μ` from `Complex.DiskBesovSpace p` into a normed
complex vector space `X` of functions on `ℂ`: there exists a bounded $\mathbb{C}$-linear
operator `T : Complex.DiskBesovSpace p →L[ℂ] X` whose values on `Metric.ball (0 : ℂ) 1` agree
with `Complex.cesaroLikeOp μ`. -/
def CesaroOpBoundedInto (μ : Measure ℝ) (p : ℝ) [Fact (1 < p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] : Prop :=
  ∃ T : Complex.DiskBesovSpace p →L[ℂ] X,
    ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      T f z = Complex.cesaroLikeOp μ f z

/-- Equivalence unfolding `CesaroOpBoundedInto`. -/
theorem cesaroOpBoundedInto_iff (μ : Measure ℝ) (p : ℝ) [Fact (1 < p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] :
    CesaroOpBoundedInto μ p X ↔
      ∃ T : Complex.DiskBesovSpace p →L[ℂ] X,
        ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
          T f z = Complex.cesaroLikeOp μ f z :=
  Iff.rfl

/-- Boundedness of `Complex.cesaroLikeOp μ` from the Dirichlet space
`Complex.DiskDirichletSpace 2` into a normed complex vector space `X` of functions on `ℂ`. -/
def CesaroOpBoundedDirichletInto (μ : Measure ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] : Prop :=
  ∃ T : Complex.DiskDirichletSpace 2 →L[ℂ] X,
    ∀ (f : Complex.DiskDirichletSpace 2) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      T f z = Complex.cesaroLikeOp μ f z

/-- Equivalence unfolding `CesaroOpBoundedDirichletInto`. -/
theorem cesaroOpBoundedDirichletInto_iff (μ : Measure ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] :
    CesaroOpBoundedDirichletInto μ X ↔
      ∃ T : Complex.DiskDirichletSpace 2 →L[ℂ] X,
        ∀ (f : Complex.DiskDirichletSpace 2) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
          T f z = Complex.cesaroLikeOp μ f z :=
  Iff.rfl

end DefinitionsAndLemmaC

/-! ### Bounded Realization into Mean Lipschitz Space and Test-Function Lower Bound -/

section BoundedOperatorAndLowerBound

/-- Continuous linear realization of `Complex.cesaroLikeOp μ` as a bounded operator
`Complex.DiskBesovSpace p →L[ℂ] Complex.DiskMeanLipschitzSpace s (1 / s)` when `1 < s`,
`1 / p + 1 / q = 1`, and `μ` is a `(1 / q)`-logarithmic `1`-Carleson measure on `[0, 1)`. -/
def cesaroMeanLipschitzOp {p q s : ℝ} (hs : 1 < s) (hpq : 1 / p + 1 / q = 1) [Fact (1 < p)]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hμ : Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ) :
    let _ : Fact (1 ≤ s) := ⟨hs.le⟩
    Complex.DiskBesovSpace p →L[ℂ] Complex.DiskMeanLipschitzSpace s (1 / s) :=
  let _ : Fact (1 ≤ s) := ⟨hs.le⟩
  let hp : 1 < p := Fact.out
  let hq0 : 0 < q := conj_exponent_pos hp hpq
  let hs0 : 0 < s := zero_lt_one.trans hs
  let hs_exp_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  let hrad_ex := radialWeight_deriv_cesaroLikeOp_le (p := p) (q := q) hs hpq
  let C : ℝ := Classical.choose hrad_ex
  let hcond2 := ((prop_2_2_i_iff_ii (α := 1 / q) (s := 1) (t := 1 - 1 / s) (r := 0)
    (by positivity) zero_lt_one hs_exp_pos le_rfl zero_lt_one hsupp).mp hμ).2
  let B : ℝ := Classical.choose hcond2
  let B₀ : ℝ := max B 0
  have hrad_spec := Classical.choose_spec hrad_ex
  have hC : 0 < C := hrad_spec.1
  have hB := Classical.choose_spec hcond2
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hbound : ∀ (f : Complex.DiskBesovSpace p) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      (1 - r) ^ (1 - 1 / s) *
        (Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r) ^ (1 / s) ≤
        C * B₀ * ‖f‖ := fun f r hr ↦ by
    have h1 := hrad_spec.2 (μ := μ) f hr
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2
    have h2 := (hB (r : ℂ) hr_ball).trans (le_max_left B 0)
    have hint_eq : ∫ t in Ico (0 : ℝ) 1,
        (1 - ‖(r : ℂ)‖) ^ (1 - 1 / s) *
          (Real.log (Real.exp 1 / (1 - ‖(r : ℂ)‖))) ^ (1 / q) /
            ((1 - t) ^ (0 : ℝ) * (1 - ‖(r : ℂ)‖ * t) ^ (1 + (1 - 1 / s) - 0)) ∂μ =
        ∫ t in Ico (0 : ℝ) 1,
          (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
            (1 - t * r) ^ (2 - 1 / s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
      rw [Complex.norm_of_nonneg hr.1.le, Real.rpow_zero, one_mul, mul_comm r t,
        show (1 : ℝ) + (1 - 1 / s) - 0 = 2 - 1 / s by ring]
    rw [hint_eq] at h2
    calc (1 - r) ^ (1 - 1 / s) *
          (Complex.DiskHardySpace.radialMean s (deriv (Complex.cesaroLikeOp μ f)) r) ^ (1 / s)
        ≤ C * ‖f‖ * ∫ t in Ico (0 : ℝ) 1,
            (1 - r) ^ (1 - 1 / s) * (Real.log (Real.exp 1 / (1 - r))) ^ (1 / q) /
              (1 - t * r) ^ (2 - 1 / s) ∂μ := h1
      _ ≤ C * ‖f‖ * B₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * B₀ * ‖f‖ := by ring
  have hml : ∀ g : Complex.DiskBesovSpace p,
      Complex.SatisfiesMeanLipschitzBound s (1 / s) (Complex.cesaroLikeOp μ g) := fun g ↦
    (Complex.satisfiesMeanLipschitzBound_iff s (1 / s) _).mpr ⟨C * B₀ * ‖g‖, hbound g⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn
        (Complex.cesaroLikeOp μ f) (Complex.differentiableOn_cesaroLikeOp f.differentiableOn)
        (hml f)
      map_add' := fun f g ↦ Complex.DiskMeanLipschitzSpace.ext_on_ball fun z hz ↦ by
        rw [Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          Complex.DiskMeanLipschitzSpace.add_apply,
          Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          ← Complex.cesaroLikeOp_add μ f.differentiableOn g.differentiableOn z]
        exact cesaroLikeOp_congr_ball
          (fun w _ ↦ Complex.DiskBesovSpace.add_apply f g w) hz
      map_smul' := fun c f ↦ Complex.DiskMeanLipschitzSpace.ext_on_ball fun z hz ↦ by
        rw [RingHom.id_apply, Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          Complex.DiskMeanLipschitzSpace.smul_apply,
          Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
          ← Complex.cesaroLikeOp_smul μ c f z]
        exact cesaroLikeOp_congr_ball
          (fun w _ ↦ Complex.DiskBesovSpace.smul_apply c f w) hz }
    (μ.real (Ico (0 : ℝ) 1) + C * B₀) fun f ↦ by
      rw [Complex.DiskMeanLipschitzSpace.norm_eq, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos),
        Complex.cesaroLikeOp_zero_apply, norm_mul, measureMoment_zero, Measure.real_def,
        Complex.norm_of_nonneg ENNReal.toReal_nonneg, ← Measure.real_def]
      have h0_le : μ.real (Ico (0 : ℝ) 1) * ‖f 0‖ ≤ μ.real (Ico (0 : ℝ) 1) * ‖f‖ :=
        mul_le_mul_of_nonneg_left f.norm_apply_zero_le ENNReal.toReal_nonneg
      have hsem_le : (Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn
          (Complex.cesaroLikeOp μ f) (Complex.differentiableOn_cesaroLikeOp f.differentiableOn)
          (hml f)).seminorm ≤ C * B₀ * ‖f‖ := by
        rw [Complex.DiskMeanLipschitzSpace.seminorm_le_iff]
        intro r hr
        rw [Complex.radialMean_congr_ball s (fun _ hw ↦
          Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw, fun _ hw' ↦
              Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hw'⟩)) hr]
        exact hbound f r hr
      linarith

@[simp]
theorem cesaroMeanLipschitzOp_apply_of_mem {p q s : ℝ} (hs : 1 < s) (hpq : 1 / p + 1 / q = 1)
    [Fact (1 < p)] {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hμ : Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ)
    (f : Complex.DiskBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let _ : Fact (1 ≤ s) := ⟨hs.le⟩
    cesaroMeanLipschitzOp hs hpq hsupp hμ f z = Complex.cesaroLikeOp μ f z := by
  let _ : Fact (1 ≤ s) := ⟨hs.le⟩
  dsimp only [cesaroMeanLipschitzOp]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Complex.DiskMeanLipschitzSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Pointwise upper bound on the $(1 / q)$-logarithmic $1$-Carleson ratio of `μ` for
`t ∈ [26/27, 1)` in terms of the Bloch norm of the image of
`Complex.DiskBesovSpace.logTestBesov p` under an operator realizing `Complex.cesaroLikeOp μ` into
`Complex.DiskBlochSpace`. -/
theorem unitIntervalLogCarlesonRatio_le_of_bloch_logTest {p q : ℝ} (hpq : 1 / p + 1 / q = 1)
    [Fact (1 < p)] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T_B : Complex.DiskBesovSpace p →L[ℂ] Complex.DiskBlochSpace)
    (hT_B : ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      T_B f z = Complex.cesaroLikeOp μ f z)
    {t : ℝ} (ht_lo : 26 / 27 ≤ t) (ht_hi : t < 1) :
    Complex.unitIntervalLogCarlesonRatio (1 / q) 1 μ t ≤
      ENNReal.ofReal
        (16 * ‖T_B (Complex.DiskBesovSpace.logTestBesov p ⟨by linarith, ht_hi⟩)‖) := by
  have hp : 1 < p := Fact.out
  have hq0 : 0 < q := conj_exponent_pos hp hpq
  have ht : t ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, ht_hi⟩
  have ht0 : 0 ≤ t := by linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht_hi
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht0]; exact ht_hi
  set f := Complex.DiskBesovSpace.logTestBesov p ht
  have hbl := (T_B f).one_sub_sq_mul_norm_deriv_le ht_ball
  have hderiv_eq : deriv (T_B f) (t : ℂ) = deriv (Complex.cesaroLikeOp μ f) (t : ℂ) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht_ball)
      fun z hz ↦ hT_B f hz)
  have h1t_le_sq : 1 - t ≤ 1 - ‖(t : ℂ)‖ ^ 2 := by
    rw [Complex.norm_of_nonneg ht0]; nlinarith
  have hbloch_le : (1 - t) * ‖deriv (Complex.cesaroLikeOp μ f) (t : ℂ)‖ ≤ ‖T_B f‖ := by
    calc (1 - t) * ‖deriv (Complex.cesaroLikeOp μ f) (t : ℂ)‖
        ≤ (1 - ‖(t : ℂ)‖ ^ 2) * ‖deriv (T_B f) (t : ℂ)‖ := by
          rw [hderiv_eq]; exact mul_le_mul_of_nonneg_right h1t_le_sq (norm_nonneg _)
      _ ≤ ‖T_B f‖ := hbl
  set L : ℝ := Real.log (Real.exp 1 / (1 - t))
  have hL_ge1 : 1 ≤ L := one_le_log_exp_div h1t (by linarith)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  set c_p : ℝ := L ^ (-(1 / p))
  have hc_p : 0 < c_p := Real.rpow_pos_of_pos hL_pos _
  let r₁ : ℝ → ℝ := fun x ↦ (x * (c_p * (t / (1 - t ^ 2 * x)))) / (1 - x * t)
  let r₂ : ℝ → ℝ := fun x ↦ (x * (c_p * (-Real.log (1 - t ^ 2 * x)))) / (1 - x * t) ^ 2
  have h_eq₁ : EqOn (fun x : ℝ ↦ ((x : ℂ) * deriv f ((x : ℂ) * (t : ℂ))) /
        (1 - (x : ℂ) * (t : ℂ))) (fun x : ℝ ↦ ((r₁ x : ℝ) : ℂ)) (Ico (0 : ℝ) 1) := by
    intro x hx
    have hxt_mem : (x : ℂ) * (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hx.1, Complex.norm_of_nonneg ht0]
      nlinarith [hx.2, ht_hi]
    have h1t2x_pos : 0 < 1 - t ^ 2 * x := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have hslit : 1 - (t : ℂ) * ((x : ℂ) * (t : ℂ)) ∈ Complex.slitPlane := Or.inl <| by
      rw [show (1 : ℂ) - (t : ℂ) * ((x : ℂ) * (t : ℂ)) = ((1 - t ^ 2 * x : ℝ) : ℂ)
        by push_cast; ring, Complex.ofReal_re]
      exact h1t2x_pos
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) ((x : ℂ) * (t : ℂ)) := by
      simpa using ((hasDerivAt_id' ((x : ℂ) * (t : ℂ))).const_mul (t : ℂ)).const_sub (1 : ℂ)
    have hclog : HasDerivAt (fun w : ℂ ↦ (c_p : ℂ) * (-Complex.log (1 - (t : ℂ) * w)))
        ((c_p : ℂ) * -(-(t : ℂ) / (1 - (t : ℂ) * ((x : ℂ) * (t : ℂ)))))
        ((x : ℂ) * (t : ℂ)) :=
      (HasDerivAt.clog hlin hslit).neg.const_mul (c_p : ℂ)
    have hfeq : (f : ℂ → ℂ) =ᶠ[𝓝 ((x : ℂ) * (t : ℂ))]
        fun w : ℂ ↦ (c_p : ℂ) * (-Complex.log (1 - (t : ℂ) * w)) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxt_mem) fun w hw ↦ by
        simpa [f, c_p, L] using Complex.DiskBesovSpace.logTestBesov_apply_of_mem (p := p) ht hw
    have hdf : deriv f ((x : ℂ) * (t : ℂ)) = ((c_p * (t / (1 - t ^ 2 * x)) : ℝ) : ℂ) := by
      rw [hfeq.deriv_eq, hclog.deriv,
        show (1 : ℂ) - (t : ℂ) * ((x : ℂ) * (t : ℂ)) = ((1 - t ^ 2 * x : ℝ) : ℂ)
          by push_cast; ring]
      push_cast; ring
    dsimp only
    rw [hdf]
    dsimp [r₁]; push_cast; ring
  have h_eq₂ : EqOn (fun x : ℝ ↦ ((x : ℂ) * f ((x : ℂ) * (t : ℂ))) /
        (1 - (x : ℂ) * (t : ℂ)) ^ 2) (fun x : ℝ ↦ ((r₂ x : ℝ) : ℂ)) (Ico (0 : ℝ) 1) := by
    intro x hx
    have hxt_mem : (x : ℂ) * (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hx.1, Complex.norm_of_nonneg ht0]
      nlinarith [hx.2, ht_hi]
    have h1t2x_pos : 0 < 1 - t ^ 2 * x := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have hf_val : f ((x : ℂ) * (t : ℂ)) = ((c_p * (-Real.log (1 - t ^ 2 * x)) : ℝ) : ℂ) := by
      have h1 := Complex.DiskBesovSpace.logTestBesov_apply_of_mem (p := p) ht hxt_mem
      have hlog : Complex.log (1 - (t : ℂ) * ((x : ℂ) * (t : ℂ))) =
          ((Real.log (1 - t ^ 2 * x) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) - (t : ℂ) * ((x : ℂ) * (t : ℂ)) = ((1 - t ^ 2 * x : ℝ) : ℂ)
          by push_cast; ring, Complex.ofReal_log h1t2x_pos.le]
      change f ((x : ℂ) * (t : ℂ)) = _ at h1
      rw [h1, hlog]
      dsimp [c_p, L]; push_cast; rfl
    dsimp only
    rw [hf_val]
    dsimp [r₂]; push_cast; ring
  have hr₁_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ r₁ x := fun x hx ↦ by
    have h1t2x : 0 < 1 - t ^ 2 * x := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have h1xt : 0 < 1 - x * t := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    dsimp [r₁]
    exact div_nonneg (mul_nonneg hx.1 (mul_nonneg hc_p.le (div_nonneg ht0 h1t2x.le))) h1xt.le
  have hr₂_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ r₂ x := fun x hx ↦ by
    have h1t2x_pos : 0 < 1 - t ^ 2 * x := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have h1t2x_le : 1 - t ^ 2 * x ≤ 1 := by nlinarith [hx.1, ht0]
    have hlog_nn : 0 ≤ -Real.log (1 - t ^ 2 * x) :=
      neg_nonneg.mpr (Real.log_nonpos h1t2x_pos.le h1t2x_le)
    dsimp [r₂]; exact div_nonneg (mul_nonneg hx.1 (mul_nonneg hc_p.le hlog_nn)) (sq_nonneg _)
  have hint_deriv_eq : deriv (Complex.cesaroLikeOp μ f) (t : ℂ) =
      (((∫ x in Ico (0 : ℝ) 1, r₁ x ∂μ) + (∫ x in Ico (0 : ℝ) 1, r₂ x ∂μ) : ℝ) : ℂ) := by
    have hr1_eq : ∫ x in Ico (0 : ℝ) 1, ((r₁ x : ℝ) : ℂ) ∂μ =
        ((∫ x in Ico (0 : ℝ) 1, r₁ x ∂μ : ℝ) : ℂ) := integral_ofReal
    have hr2_eq : ∫ x in Ico (0 : ℝ) 1, ((r₂ x : ℝ) : ℂ) ∂μ =
        ((∫ x in Ico (0 : ℝ) 1, r₂ x ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [Complex.deriv_cesaroLikeOp_eq_integral f.differentiableOn ht_ball,
      setIntegral_congr_fun measurableSet_Ico h_eq₁,
      setIntegral_congr_fun measurableSet_Ico h_eq₂,
      hr1_eq, hr2_eq, ← Complex.ofReal_add]
  have hnorm_ge : ∫ x in Ico (0 : ℝ) 1, r₂ x ∂μ ≤
      ‖deriv (Complex.cesaroLikeOp μ f) (t : ℂ)‖ := by
    have hI₁_nn : 0 ≤ ∫ x in Ico (0 : ℝ) 1, r₁ x ∂μ := setIntegral_nonneg measurableSet_Ico hr₁_nn
    have hI₂_nn : 0 ≤ ∫ x in Ico (0 : ℝ) 1, r₂ x ∂μ := setIntegral_nonneg measurableSet_Ico hr₂_nn
    rw [hint_deriv_eq, Complex.norm_of_nonneg (add_nonneg hI₁_nn hI₂_nn)]
    linarith
  have hr₂_int : IntegrableOn r₂ (Ico (0 : ℝ) 1) μ := by
    have hcont : ContinuousOn r₂ (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.div ?_ ?_ fun x hx ↦ pow_ne_zero 2
        (by nlinarith [hx.1, hx.2, ht0, ht_hi] : 1 - x * t ≠ 0)
      · refine continuousOn_id.mul (continuousOn_const.mul ((Real.continuousOn_log.comp
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun x hx ↦ (by nlinarith [hx.1, hx.2, ht0, ht_hi] : 1 - t ^ 2 * x ≠ 0)).neg))
      · exact ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow 2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hmono_ico : ∫ x in Ico t 1, r₂ x ∂μ ≤ ∫ x in Ico (0 : ℝ) 1, r₂ x ∂μ :=
    setIntegral_mono_set hr₂_int (ae_restrict_of_forall_mem measurableSet_Ico hr₂_nn)
      (Eventually.of_forall (Ico_subset_Ico_left ht0))
  have hpt_low : ∀ x ∈ Ico t 1, (1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2 ≤ r₂ x := fun x hx ↦ by
    have hx_half : 1 / 2 ≤ x := by linarith [hx.1, ht_lo]
    have h1xt_pos : 0 < 1 - x * t := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have h1xt_le : 1 - x * t ≤ 2 * (1 - t) := by nlinarith [hx.1, ht0, ht_hi]
    have hden_le : (1 - x * t) ^ 2 ≤ 4 * (1 - t) ^ 2 := by nlinarith [sq_nonneg (1 - t)]
    have h1t2x_pos : 0 < 1 - t ^ 2 * x := by nlinarith [hx.1, hx.2, ht0, ht_hi]
    have h1t2x_le : 1 - t ^ 2 * x ≤ 3 * (1 - t) := by
      have h1t3 : 1 - t ^ 3 = (1 - t) * (1 + t + t ^ 2) := by ring
      have ht3 : t ^ 3 ≤ t ^ 2 * x := by nlinarith [hx.1, sq_nonneg t]
      nlinarith
    have hexp_arg : Real.exp 1 / (1 - t) ≤ (1 / (1 - t ^ 2 * x)) ^ 2 := by
      have h9e : 9 * Real.exp 1 * (1 - t) ≤ 1 := by
        have h1 : 9 * Real.exp 1 < 27 := by linarith [exp_one_lt_three]
        have h2 : 1 - t ≤ 1 / 27 := by linarith
        nlinarith [Real.exp_pos 1]
      have h9e2 : 9 * Real.exp 1 * (1 - t) ^ 2 ≤ 1 - t := by nlinarith [h1t.le]
      have hsub1 : Real.exp 1 / (1 - t) ≤ (1 / (3 * (1 - t))) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ h1t (by positivity)]
        linarith
      have hsub2 : (1 / (3 * (1 - t))) ^ 2 ≤ (1 / (1 - t ^ 2 * x)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le h1t2x_pos h1t2x_le) 2
      exact hsub1.trans hsub2
    have hL_le : L / 2 ≤ -Real.log (1 - t ^ 2 * x) := by
      have hlog := Real.log_le_log (div_pos (Real.exp_pos 1) h1t) hexp_arg
      rw [Real.log_pow, one_div, Real.log_inv] at hlog
      change L ≤ 2 * (-Real.log (1 - t ^ 2 * x)) at hlog
      linarith
    dsimp [r₂]
    calc (1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2
        = ((1 / 2 : ℝ) * (c_p * (L / 2))) / (4 * (1 - t) ^ 2) := by field_simp; ring
      _ ≤ (x * (c_p * (-Real.log (1 - t ^ 2 * x)))) / (1 - x * t) ^ 2 := by
          have hnum : (1 / 2 : ℝ) * (c_p * (L / 2)) ≤ x * (c_p * (-Real.log (1 - t ^ 2 * x))) :=
            mul_le_mul hx_half (mul_le_mul_of_nonneg_left hL_le hc_p.le)
              (mul_nonneg hc_p.le (div_nonneg hL_pos.le zero_le_two)) (by linarith)
          have hnum_nn : 0 ≤ (1 / 2 : ℝ) * (c_p * (L / 2)) :=
            mul_nonneg (by norm_num) (mul_nonneg hc_p.le (div_nonneg hL_pos.le zero_le_two))
          exact div_le_div₀ (hnum_nn.trans hnum) hnum (sq_pos_of_pos h1xt_pos) hden_le
  have hico_low : ((1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2) * μ.real (Ico t 1) ≤
      ∫ x in Ico t 1, r₂ x ∂μ := by
    calc ((1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2) * μ.real (Ico t 1)
        = ∫ _x in Ico t 1, ((1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ico t 1, r₂ x ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
            (hr₂_int.mono_set (Ico_subset_Ico_left ht0)) measurableSet_Ico hpt_low
  have hcp_L : c_p * L = L ^ (1 / q) := by
    dsimp [c_p]
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]
    congr 1; linarith
  have hfinal_real : μ.real (Ico t 1) * (L ^ (1 / q) / (1 - t) ^ (1 : ℝ)) ≤ 16 * ‖T_B f‖ := by
    rw [Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left (hico_low.trans (hmono_ico.trans hnorm_ge)) h1t.le
    have h16 : (1 - t) * (((1 / 16 : ℝ) * (c_p * L) / (1 - t) ^ 2) * μ.real (Ico t 1)) =
        (1 / 16 : ℝ) * (μ.real (Ico t 1) * (L ^ (1 / q) / (1 - t))) := by
      rw [hcp_L]; field_simp [h1t.ne']
    linarith [hbloch_le]
  rw [Complex.unitIntervalLogCarlesonRatio_def,
    ← ENNReal.ofReal_toReal (measure_ne_top μ (Ico t 1)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hfinal_real

end BoundedOperatorAndLowerBound

/-! ### Main Boundedness Characterization and Dirichlet Specialization -/

section Theorem31AndTheoremA

local instance instFactOneLtTwo : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩

/-- For `1 < p < ∞`, `1 < s < ∞`, `1/p + 1/q = 1`, any analytic Banach space `X` on
`Metric.ball (0 : ℂ) 1` sandwiched between `Complex.DiskMeanLipschitzSpace s (1 / s)` and
`Complex.DiskBlochSpace`, and any finite Borel measure `μ` concentrated on `[0, 1)`, the
Cesàro-like operator `Complex.cesaroLikeOp μ` defines a bounded linear operator
`Complex.DiskBesovSpace p →L[ℂ] X` if and only if `μ` is a `(1 / q)`-logarithmic `1`-Carleson
measure on `[0, 1)`. -/
theorem theorem_3_1 {p q s : ℝ} (hs : 1 < s) (hpq : 1 / p + 1 / q = 1) [Fact (1 < p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace s (1 / s),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    (hXℬ : ∀ x : X, ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0) :
    CesaroOpBoundedInto μ p X ↔ Complex.IsUnitIntervalLogCarleson (1 / q) 1 μ := by
  have hp : 1 < p := Fact.out
  have hq0 : 0 < q := conj_exponent_pos hp hpq
  have _ : Fact (1 ≤ s) := ⟨hs.le⟩
  constructor
  · rintro ⟨T, hT⟩
    let ιB : X →L[ℂ] Complex.DiskBlochSpace :=
      Complex.IsDiskAnalyticBanachSpace.inclusionCLM hXℬ
    let T_B : Complex.DiskBesovSpace p →L[ℂ] Complex.DiskBlochSpace := ιB.comp T
    have hT_B : ∀ (f : Complex.DiskBesovSpace p) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        T_B f z = Complex.cesaroLikeOp μ f z := fun f {z} hz ↦ by
      change ιB (T f) z = Complex.cesaroLikeOp μ f z
      rw [Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply, hT f hz]
    obtain ⟨C_test, hC_test, htest⟩ := Complex.DiskBesovSpace.norm_logTestBesov_le (p := p)
    let B₁ : ℝ := 16 * (‖T_B‖ * C_test)
    let B₂ : ℝ := μ.real univ * ((Real.log (27 * Real.exp 1)) ^ (1 / q) / (1 / 27 : ℝ))
    refine ⟨max B₁ B₂, fun t ht ↦ ?_⟩
    by_cases hhi : 26 / 27 ≤ t
    · have h1 := unitIntervalLogCarlesonRatio_le_of_bloch_logTest hpq T_B hT_B hhi ht.2
      have hnorm_le : ‖T_B (Complex.DiskBesovSpace.logTestBesov p ⟨by linarith, ht.2⟩)‖ ≤
          ‖T_B‖ * C_test :=
        (T_B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (htest t ⟨by linarith, ht.2⟩ _) (norm_nonneg _))
      exact h1.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hnorm_le (by norm_num)).trans (le_max_left B₁ B₂)))
    · push Not at hhi
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t_ge : (1 / 27 : ℝ) ≤ 1 - t := by linarith
      have hlog_ge : 0 ≤ Real.log (Real.exp 1 / (1 - t)) :=
        zero_le_one.trans (one_le_log_exp_div h1t_pos (by linarith [ht.1]))
      have harg_le : Real.exp 1 / (1 - t) ≤ 27 * Real.exp 1 := by
        rw [div_le_iff₀ h1t_pos]; nlinarith [Real.exp_pos 1]
      have hlog_le : (Real.log (Real.exp 1 / (1 - t))) ^ (1 / q) ≤
          (Real.log (27 * Real.exp 1)) ^ (1 / q) :=
        Real.rpow_le_rpow hlog_ge
          (Real.log_le_log (div_pos (Real.exp_pos 1) h1t_pos) harg_le) (by positivity)
      have hw_le : (Real.log (Real.exp 1 / (1 - t))) ^ (1 / q) / (1 - t) ^ (1 : ℝ) ≤
          (Real.log (27 * Real.exp 1)) ^ (1 / q) / (1 / 27 : ℝ) := by
        rw [Real.rpow_one]
        exact div_le_div₀ (Real.rpow_nonneg (Real.log_nonneg
          (by linarith [Real.add_one_le_exp (1 : ℝ)])) _) hlog_le (by norm_num) h1t_ge
      have hmeas_le : μ.real (Ico t 1) ≤ μ.real univ :=
        ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
      rw [Complex.unitIntervalLogCarlesonRatio_def,
        ← ENNReal.ofReal_toReal (measure_ne_top μ (Ico t 1)),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul hmeas_le hw_le (by positivity)
        ENNReal.toReal_nonneg).trans (le_max_right B₁ B₂))
  · intro hμ
    let L := cesaroMeanLipschitzOp (p := p) (q := q) hs hpq hsupp hμ
    let ι : Complex.DiskMeanLipschitzSpace s (1 / s) →L[ℂ] X :=
      Complex.IsDiskAnalyticBanachSpace.inclusionCLM hΛX
    refine ⟨ι.comp L, fun f {z} hz ↦ ?_⟩
    change ι (L f) z = Complex.cesaroLikeOp μ f z
    rw [Complex.IsDiskAnalyticBanachSpace.inclusionCLM_apply,
      cesaroMeanLipschitzOp_apply_of_mem hs hpq hsupp hμ f hz]

/-- Equivalence between boundedness of $\mathcal{C}_\mu$ on the Dirichlet space
$\mathcal{D} = \mathcal{D}_2(\mathbb{D})$ and boundedness on the Besov space $B_2(\mathbb{D})$.
-/
theorem cesaroOpBoundedDirichletInto_iff_besovTwo {μ : Measure ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FunLike X ℂ ℂ] :
    CesaroOpBoundedDirichletInto μ X ↔ CesaroOpBoundedInto μ 2 X := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T.comp Complex.DiskBesovSpace.dirichletEquivTwo.toContinuousLinearMap,
      fun f {z} hz ↦ ?_⟩
    change T (Complex.DiskBesovSpace.dirichletEquivTwo f) z = Complex.cesaroLikeOp μ f z
    rw [hT _ hz]
    exact cesaroLikeOp_congr_ball
      (fun w _ ↦ Complex.DiskBesovSpace.dirichletEquivTwo_apply f w) hz
  · rintro ⟨T, hT⟩
    refine ⟨T.comp Complex.DiskBesovSpace.dirichletEquivTwo.symm.toContinuousLinearMap,
      fun f {z} hz ↦ ?_⟩
    change T (Complex.DiskBesovSpace.dirichletEquivTwo.symm f) z = Complex.cesaroLikeOp μ f z
    rw [hT _ hz]
    exact cesaroLikeOp_congr_ball
      (fun w _ ↦ Complex.DiskBesovSpace.dirichletEquivTwo_symm_apply f w) hz

/-- Sharp $p = s = 2$ characterization on the Dirichlet space: for any analytic Banach space `X`
on `Metric.ball (0 : ℂ) 1` sandwiched between `Complex.DiskMeanLipschitzSpace 2 (1 / 2)` and
`Complex.DiskBlochSpace`, and any finite Borel measure `μ` concentrated on `[0, 1)`,
`Complex.cesaroLikeOp μ` defines a bounded operator `Complex.DiskDirichletSpace 2 →L[ℂ] X` if and
only if `μ` is a `1 / 2`-logarithmic `1`-Carleson measure on `[0, 1)`. -/
theorem theorem_A_ggmm_of_theorem_3_1
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace 2 (1 / 2),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    (hXℬ : ∀ x : X, ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0) :
    CesaroOpBoundedDirichletInto μ X ↔ Complex.IsUnitIntervalLogCarleson (1 / 2) 1 μ := by
  rw [cesaroOpBoundedDirichletInto_iff_besovTwo]
  exact theorem_3_1 (p := 2) (q := 2) (s := 2) (by norm_num) (by norm_num) hΛX hXℬ hsupp

/-- Sufficiency part on the Dirichlet space: if `μ` is a `1 / 2`-logarithmic `1`-Carleson measure
on `[0, 1)`, then `Complex.cesaroLikeOp μ` is bounded from `Complex.DiskDirichletSpace 2` into
any sandwiched analytic Banach space `X`. -/
theorem theorem_A_ggmm_part_i
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace 2 (1 / 2),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    (hXℬ : ∀ x : X, ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hμ : Complex.IsUnitIntervalLogCarleson (1 / 2) 1 μ) :
    CesaroOpBoundedDirichletInto μ X :=
  (theorem_A_ggmm_of_theorem_3_1 hΛX hXℬ hsupp).mpr hμ

/-- Necessity part on the Dirichlet space: if `Complex.cesaroLikeOp μ` is bounded from
`Complex.DiskDirichletSpace 2` into `X` and `0 < β < 1 / 2`, then `μ` is a `β`-logarithmic
`1`-Carleson measure on `[0, 1)`. -/
theorem theorem_A_ggmm_part_ii
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [Complex.IsDiskAnalyticBanachSpace X]
    (hΛX : ∀ g : Complex.DiskMeanLipschitzSpace 2 (1 / 2),
      ∃ x : X, ∀ z ∈ ball (0 : ℂ) 1, x z = g z)
    (hXℬ : ∀ x : X, ∃ b : Complex.DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, b z = x z)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Ico (0 : ℝ) 1)ᶜ = 0)
    (hμ : CesaroOpBoundedDirichletInto μ X) {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    Complex.IsUnitIntervalLogCarleson β 1 μ :=
  ((theorem_A_ggmm_of_theorem_3_1 hΛX hXℬ hsupp).mp hμ).mono_alpha hβ1.le

end Theorem31AndTheoremA

end Papers.arxiv_2305_02717

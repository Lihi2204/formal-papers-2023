module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18634.Defs
public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import PaperLib.Probability.LevyProcess.ConvSemigroup
import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Sato's Stochastic Integral and Convergence in Measure

Formalization of Sato's (2006) finite-interval and improper stochastic integrals
$\int_0^T f(s)\,\mathrm{d}Y_s$ and $\int_0^\infty f(s)\,\mathrm{d}Y_s$ for finite-variation
Lévy processes $Y$, supporting Theorem 1 (`\label{thrm: integ rep}`) of Grabchak and Zhang
(`arXiv:2305.18634`).

## Main declarations

- `Papers.«arxiv-2305.18634».taggedStochRiemannSum`, `stochRiemannSum`, `HasStochIntegralOn`,
  `IsAbsolutelyDefinable`, `HasImproperStochIntegral`: tagged Riemann sums, Sato's absolute
  definability condition, and finite-interval / improper stochastic integrals.
- `Papers.«arxiv-2305.18634».exists_tendstoInMeasure_of_cauchy`,
  `Papers.«arxiv-2305.18634».exists_tendstoInMeasure_atTop_of_cauchy`,
  `Papers.«arxiv-2305.18634».tendstoInMeasure_zero_of_tendsto_charFun_one`: completeness in
  measure and characteristic-function criterion for convergence in probability to zero.
- `Papers.«arxiv-2305.18634».IsLevyProcess.charFun_eval_of_finVar`,
  `Papers.«arxiv-2305.18634».IsLevyProcess.hasLaw_levyKhintchineSemigroup_of_finVar`,
  `Papers.«arxiv-2305.18634».exists_hasStochIntegralOn_of_continuousOn`,
  `Papers.«arxiv-2305.18634».charFun_hasStochIntegralOn`,
  `Papers.«arxiv-2305.18634».exists_hasImproperStochIntegral_of_isAbsolutelyDefinable`,
  `Papers.«arxiv-2305.18634».charFun_hasImproperStochIntegral`: Sato (2006) Proposition 2.2 and
  Corollary 2.3 for finite-variation Lévy processes.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Tagged Stochastic Riemann Sums and Improper Integrals -/

/-- Tagged stochastic Riemann sum $\sum_{i=0}^{m-1} f(\xi_i)\,(Y_{t_{i+1}} - Y_{t_i})$. -/
noncomputable def taggedStochRiemannSum {d m : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (t : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ) (ω : Ω) : Vec d :=
  ∑ i : Fin m, f (ξ i) • (Y (t i.succ) ω - Y (t i.castSucc) ω)

/-- Definitional unfolding of `taggedStochRiemannSum`. -/
theorem taggedStochRiemannSum_def {d m : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (t : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ) :
    taggedStochRiemannSum Y f t ξ = fun ω ↦
      ∑ i : Fin m, f (ξ i) • (Y (t i.succ) ω - Y (t i.castSucc) ω) := (rfl)

/-- Pointwise evaluation of `taggedStochRiemannSum`. -/
@[simp, grind =]
theorem taggedStochRiemannSum_apply {d m : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (t : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ) (ω : Ω) :
    taggedStochRiemannSum Y f t ξ ω =
      ∑ i : Fin m, f (ξ i) • (Y (t i.succ) ω - Y (t i.castSucc) ω) := (rfl)

/-- Uniform $(n + 1)$-step left-endpoint stochastic Riemann sum on $[0, T]$. -/
noncomputable def stochRiemannSum {d : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) : Vec d :=
  ∑ j ∈ Finset.range (n + 1), f (T * (j : ℝ) / (n + 1 : ℝ)) •
    (Y (T * ((j : ℝ) + 1) / (n + 1 : ℝ)) ω - Y (T * (j : ℝ) / (n + 1 : ℝ)) ω)

/-- Definitional unfolding of `stochRiemannSum`. -/
theorem stochRiemannSum_def {d : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    stochRiemannSum Y f T n = fun ω ↦ ∑ j ∈ Finset.range (n + 1),
      f (T * (j : ℝ) / (n + 1 : ℝ)) •
        (Y (T * ((j : ℝ) + 1) / (n + 1 : ℝ)) ω - Y (T * (j : ℝ) / (n + 1 : ℝ)) ω) := (rfl)

/-- Pointwise evaluation of `stochRiemannSum`. -/
@[simp, grind =]
theorem stochRiemannSum_apply {d : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    stochRiemannSum Y f T n ω = ∑ j ∈ Finset.range (n + 1),
      f (T * (j : ℝ) / (n + 1 : ℝ)) •
        (Y (T * ((j : ℝ) + 1) / (n + 1 : ℝ)) ω - Y (T * (j : ℝ) / (n + 1 : ℝ)) ω) := (rfl)

/-- `stochRiemannSum` is a special case of `taggedStochRiemannSum` on the uniform partition. -/
theorem stochRiemannSum_eq_taggedStochRiemannSum {d : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    stochRiemannSum Y f T n ω = taggedStochRiemannSum Y f
      (fun j : Fin (n + 2) ↦ T * (j.1 : ℝ) / (n + 1 : ℝ))
      (fun j : Fin (n + 1) ↦ T * (j.1 : ℝ) / (n + 1 : ℝ)) ω := by
  rw [stochRiemannSum_apply, taggedStochRiemannSum_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castSucc, Fin.val_succ]

/-- Finite-interval stochastic integral $\int_0^T f(s)\,\mathrm{d}Y_s = I_T$ (Sato 2006). -/
def HasStochIntegralOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ → Ω → Vec d) (f : ℝ → ℝ) (T : ℝ) (I_T : Ω → Vec d) : Prop :=
  0 ≤ T ∧ AEMeasurable I_T P ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ), Monotone t → t 0 = 0 → t (Fin.last m) = T →
      (∀ i : Fin m, t i.succ - t i.castSucc ≤ δ) →
      (∀ i : Fin m, ξ i ∈ Set.Icc (t i.castSucc) (t i.succ)) →
      P.real {ω | ε ≤ ‖taggedStochRiemannSum Y f t ξ ω - I_T ω‖} ≤ ε

/-- Characterization of `HasStochIntegralOn`. -/
@[simp, grind =]
theorem hasStochIntegralOn_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → Vec d} {f : ℝ → ℝ} {T : ℝ} {I_T : Ω → Vec d} :
    HasStochIntegralOn P Y f T I_T ↔
      0 ≤ T ∧ AEMeasurable I_T P ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ), Monotone t → t 0 = 0 →
          t (Fin.last m) = T → (∀ i : Fin m, t i.succ - t i.castSucc ≤ δ) →
          (∀ i : Fin m, ξ i ∈ Set.Icc (t i.castSucc) (t i.succ)) →
          P.real {ω | ε ≤ ‖taggedStochRiemannSum Y f t ξ ω - I_T ω‖} ≤ ε := Iff.rfl

private noncomputable def uniformPart (T : ℝ) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  T * (j.1 : ℝ) / (n + 1 : ℝ)

private lemma uniformPart_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (uniformPart T n) :=
  fun _ _ hij ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hT) (by positivity)

private lemma uniformPart_zero (T : ℝ) (n : ℕ) : uniformPart T n 0 = 0 := by simp [uniformPart]

private lemma uniformPart_last (T : ℝ) (n : ℕ) : uniformPart T n (Fin.last (n + 1)) = T := by
  simp [uniformPart, mul_div_cancel_right₀ T (by positivity : (n + 1 : ℝ) ≠ 0)]

private lemma uniformPart_mesh (T : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformPart T n i.succ - uniformPart T n i.castSucc ≤ T / (n + 1 : ℝ) := by
  simp only [uniformPart, Fin.val_succ, Fin.val_castSucc]; push_cast
  exact (by ring : T * ((i.1 : ℝ) + 1) / ((n : ℝ) + 1) - T * (i.1 : ℝ) / ((n : ℝ) + 1) = _).le

private lemma stochRiemannSum_eq_uniform {d : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d) (f : ℝ → ℝ)
    (T : ℝ) (n : ℕ) : stochRiemannSum Y f T n =
      taggedStochRiemannSum Y f (uniformPart T n) (fun j ↦ uniformPart T n j.castSucc) :=
  funext (stochRiemannSum_eq_taggedStochRiemannSum Y f T n)

private lemma HasStochIntegralOn.tendstoInMeasure_of_mesh {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : ℝ → Ω → Vec d}
    {f : ℝ → ℝ} {T : ℝ} {I_T : Ω → Vec d} (h : HasStochIntegralOn P Y f T I_T)
    {m : ℕ → ℕ} {t : ∀ k, Fin (m k + 1) → ℝ} {ξ : ∀ k, Fin (m k) → ℝ} {δ_seq : ℕ → ℝ}
    (ht_mono : ∀ k, Monotone (t k)) (ht0 : ∀ k, t k 0 = 0)
    (ht_last : ∀ k, t k (Fin.last (m k)) = T)
    (ht_mesh : ∀ k (i : Fin (m k)), t k i.succ - t k i.castSucc ≤ δ_seq k)
    (hξ_mem : ∀ k (i : Fin (m k)), ξ k i ∈ Icc (t k i.castSucc) (t k i.succ))
    (hδ_tend : Tendsto δ_seq atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ taggedStochRiemannSum Y f (t k) (ξ k)) atTop I_T := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro η hη; rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨δ, hδ_pos, hδ⟩ := h.2.2 (min η (γ / 2)) (lt_min hη (half_pos hγ))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tend δ hδ_pos; refine ⟨N, fun k hk ↦ ?_⟩
  have hle : δ_seq k ≤ δ := by
    have := hN k hk; rw [Real.dist_eq, sub_zero] at this; exact ((le_abs_self _).trans_lt this).le
  have hbd := hδ (m k) (t k) (ξ k) (ht_mono k) (ht0 k) (ht_last k)
    (fun i ↦ (ht_mesh k i).trans hle) (hξ_mem k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦
    (min_le_left _ _).trans hω)).trans hbd).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hγ))

/-- Uniform Riemann sums converge in measure to any finite-interval stochastic integral. -/
theorem HasStochIntegralOn.tendstoInMeasure_stochRiemannSum {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : ℝ → Ω → Vec d}
    {f : ℝ → ℝ} {T : ℝ} {I_T : Ω → Vec d} (h : HasStochIntegralOn P Y f T I_T) :
    TendstoInMeasure P (stochRiemannSum Y f T) atTop I_T := by
  rw [show stochRiemannSum Y f T = fun n ↦ taggedStochRiemannSum Y f (uniformPart T n)
      (fun j ↦ uniformPart T n j.castSucc) from funext (stochRiemannSum_eq_uniform Y f T)]
  exact h.tendstoInMeasure_of_mesh (uniformPart_mono h.1) (uniformPart_zero T)
    (uniformPart_last T) (uniformPart_mesh T)
    (fun n i ↦ ⟨le_rfl, uniformPart_mono h.1 n (Fin.castSucc_le_succ i)⟩)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- Almost everywhere uniqueness of the finite-interval stochastic integral. -/
theorem HasStochIntegralOn.ae_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ → Ω → Vec d} {f : ℝ → ℝ} {T : ℝ} {I₁ I₂ : Ω → Vec d}
    (h₁ : HasStochIntegralOn P Y f T I₁) (h₂ : HasStochIntegralOn P Y f T I₂) : I₁ =ᵐ[P] I₂ :=
  tendstoInMeasure_ae_unique h₁.tendstoInMeasure_stochRiemannSum h₂.tendstoInMeasure_stochRiemannSum

/-- Sato's (2006) absolute definability condition (`GrabchakZhangArXiv.tex` lines 167, 408–411):
$$\int_0^\infty \bigl(|f(s)|\,\|\gamma'\| + \int \min(1, |f(s)|\,\|x\|)\,\nu'(\mathrm{d}x)\bigr)
\,\mathrm{d}s < \infty.$$ -/
def IsAbsolutelyDefinable {d : ℕ} (f : ℝ → ℝ) (ν' : Measure (Vec d)) (γ' : Vec d) : Prop :=
  (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (|f s| * ‖γ'‖) +
    ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν' ∂volume) < ∞

/-- Characterization of `IsAbsolutelyDefinable`. -/
@[simp, grind =]
theorem isAbsolutelyDefinable_iff {d : ℕ} {f : ℝ → ℝ} {ν' : Measure (Vec d)} {γ' : Vec d} :
    IsAbsolutelyDefinable f ν' γ' ↔
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (|f s| * ‖γ'‖) +
        ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν' ∂volume) < ∞ := Iff.rfl

/-- Integrability of $x \mapsto \min(1, |c|\,\|x\|)$ under any finite-variation Lévy measure. -/
theorem integrable_min_one_mul_norm {d : ℕ} {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') (c : ℝ) :
    Integrable (fun x : Vec d ↦ min 1 (|c| * ‖x‖)) ν' := by
  have hmin1 : Integrable (fun x : Vec d ↦ min ‖x‖ 1) ν' :=
    ⟨(continuous_norm.min continuous_const).aestronglyMeasurable, (lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal (le_min (norm_nonneg _) zero_le_one)]).trans_lt
      (hasFiniteVarLevyMeasure_iff.mp hν').2⟩
  refine (hmin1.const_mul (max 1 |c|)).mono'
    (continuous_const.min (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [min_eq_left hx]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [min_eq_right hx, mul_one]; exact (min_le_left _ _).trans (le_max_left _ _)

/-- Equivalence of `IsAbsolutelyDefinable` with the Bochner inner integral when `ν'` has finite
variation. -/
theorem isAbsolutelyDefinable_iff_integral {d : ℕ} (f : ℝ → ℝ) {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') (γ' : Vec d) :
    IsAbsolutelyDefinable f ν' γ' ↔ (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (|f s| * ‖γ'‖ + ∫ x, min 1 (|f s| * ‖x‖) ∂ν') ∂volume) < ∞ := by
  simp_rw [IsAbsolutelyDefinable, fun s ↦ show ENNReal.ofReal (|f s| * ‖γ'‖) +
      ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν' =
      ENNReal.ofReal (|f s| * ‖γ'‖ + ∫ x, min 1 (|f s| * ‖x‖) ∂ν') by
    have hnn : ∀ x : Vec d, 0 ≤ min 1 (|f s| * ‖x‖) := fun _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_min_one_mul_norm hν' (f s))
      (.of_forall hnn), ENNReal.ofReal_add (by positivity) (integral_nonneg hnn)]]

/-- Improper stochastic integral $\int_0^\infty f(s)\,\mathrm{d}Y_s = I$ as convergence in
probability as $T \to \infty$ of finite-interval stochastic integrals $I_T$ (Sato 2006). -/
def HasImproperStochIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ → Ω → Vec d) (f : ℝ → ℝ) (I : Ω → Vec d) : Prop :=
  AEMeasurable I P ∧ ∃ I_T : ℝ → Ω → Vec d,
    (∀ T : ℝ, 0 ≤ T → HasStochIntegralOn P Y f T (I_T T)) ∧ TendstoInMeasure P I_T atTop I

/-- Characterization of `HasImproperStochIntegral`. -/
@[simp, grind =]
theorem hasImproperStochIntegral_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → Vec d} {f : ℝ → ℝ} {I : Ω → Vec d} :
    HasImproperStochIntegral P Y f I ↔ AEMeasurable I P ∧ ∃ I_T : ℝ → Ω → Vec d,
      (∀ T : ℝ, 0 ≤ T → HasStochIntegralOn P Y f T (I_T T)) ∧ TendstoInMeasure P I_T atTop I :=
  Iff.rfl

/-- Almost everywhere uniqueness of the improper stochastic integral. -/
theorem HasImproperStochIntegral.ae_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ → Ω → Vec d} {f : ℝ → ℝ} {I₁ I₂ : Ω → Vec d}
    (h₁ : HasImproperStochIntegral P Y f I₁) (h₂ : HasImproperStochIntegral P Y f I₂) :
    I₁ =ᵐ[P] I₂ :=
  tendstoInMeasure_ae_unique h₁.2.choose_spec.2 (h₂.2.choose_spec.2.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
      (h₂.2.choose_spec.1 T hT).ae_eq (h₁.2.choose_spec.1 T hT)) EventuallyEq.rfl)

/-! ### 2. Completeness in Measure and Characteristic-Function Criterion -/

private lemma measureReal_norm_sub_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (a b c : Ω → Vec d) (ε : ℝ) :
    P.real {ω | ε ≤ ‖a ω - c ω‖} ≤
      P.real {ω | ε / 2 ≤ ‖a ω - b ω‖} + P.real {ω | ε / 2 ≤ ‖b ω - c ω‖} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot hω
  have hnorm := norm_add_le (a ω - b ω) (b ω - c ω); rw [sub_add_sub_cancel] at hnorm; linarith

private lemma tendstoInMeasure_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g h : ℕ → Ω → Vec d} {I J : Ω → Vec d}
    (hg : TendstoInMeasure P g atTop I) (hh : TendstoInMeasure P h atTop J) :
    TendstoInMeasure P (fun k ω ↦ g k ω - h k ω) atTop (fun ω ↦ I ω - J ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hg hh ⊢; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ by
    simpa only [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, norm_sub_rev (J _) (h k _)] using
      measureReal_norm_sub_le P (fun ω ↦ g k ω - h k ω) (fun ω ↦ I ω - h k ω)
        (fun ω ↦ I ω - J ω) ε)
    (by simpa only [add_zero] using (hg (ε / 2) (half_pos hε)).add (hh (ε / 2) (half_pos hε)))

private lemma tendstoInMeasure_sub_self {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g h : ℕ → Ω → Vec d} {I : Ω → Vec d}
    (hg : TendstoInMeasure P g atTop I) (hh : TendstoInMeasure P h atTop I) :
    TendstoInMeasure P (fun k ω ↦ g k ω - h k ω) atTop 0 :=
  (show (fun ω : Ω ↦ I ω - I ω) = (0 : Ω → Vec d) from funext fun _ ↦ sub_self _) ▸
    tendstoInMeasure_sub hg hh

/-- Completeness of convergence in measure on a finite measure space. -/
theorem exists_tendstoInMeasure_of_cauchy {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {g : ℕ → Ω → Vec d} (hg : ∀ n, AEMeasurable (g n) P)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, P.real {ω | ε ≤ ‖g m ω - g n ω‖} ≤ δ) :
    ∃ I : Ω → Vec d, AEMeasurable I P ∧ TendstoInMeasure P g atTop I := by
  have hspec (k : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      P {ω | ((2 : ℝ)⁻¹ ^ k : ℝ) ≤ ‖g m ω - g n ω‖} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    obtain ⟨N, hN⟩ := hcauchy ((2 : ℝ)⁻¹ ^ k) (by positivity) ((2 : ℝ)⁻¹ ^ k) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; have hle := hN m hm n hn; rw [measureReal_def] at hle
    exact (show ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) = (2 : ℝ≥0∞)⁻¹ ^ k by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]) ▸
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hle
  let ns : ℕ → ℕ := Nat.rec (hspec 0).choose (fun k prev ↦ max (hspec (k + 1)).choose (prev + 1))
  have hns_mono : Monotone ns :=
    monotone_nat_of_le_succ fun k ↦ (Nat.le_succ _).trans (le_max_right _ _)
  have hns_spec (k : ℕ) : (hspec k).choose ≤ ns k := by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_left _ _
  have hE_sum : ∑' k : ℕ, P {ω | ((2 : ℝ)⁻¹ ^ k : ℝ) ≤ ‖g (ns (k + 1)) ω - g (ns k) ω‖} ≠ ∞ :=
    ne_top_of_le_ne_top (by simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using ENNReal.ofNat_ne_top) (tsum_le_tsum fun k ↦ (hspec k).choose_spec (ns (k + 1))
        ((hns_spec k).trans (hns_mono (Nat.le_succ k))) (ns k) (hns_spec k))
  have hae_conv : ∀ᵐ ω ∂P, ∃ x : Vec d, Tendsto (fun k ↦ g (ns k) ω) atTop (𝓝 x) := by
    have hae_not : ∀ᵐ ω ∂P, ω ∉ atTop.limsup
        fun k ↦ {ω | ((2 : ℝ)⁻¹ ^ k : ℝ) ≤ ‖g (ns (k + 1)) ω - g (ns k) ω‖} := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using measure_limsup_atTop_eq_zero hE_sum
    filter_upwards [hae_not] with ω hω; rw [limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hω
    obtain ⟨K, hK⟩ := hω
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
        summable_geometric_two (eventually_atTop.mpr ⟨K, fun k hk ↦ by
          rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, one_div]
          exact (hK k hk).le⟩)))
  let I : Ω → Vec d := fun ω ↦ limUnder atTop (fun k ↦ g (ns k) ω)
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ g (ns k) ω) atTop (𝓝 (I ω)) := by
    filter_upwards [hae_conv] with ω ⟨_, hx⟩; dsimp only [I]; rwa [hx.limUnder_eq]
  have hsub_tend :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hg (ns k)).aestronglyMeasurable) hae_lim
  refine ⟨I, aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ hg (ns k)) hae_lim, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε) (γ / 3) (by positivity)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    ((tendstoInMeasure_iff_measureReal_norm.mp hsub_tend) (ε / 2) (half_pos hε)) (γ / 3) (by
      positivity)
  have hmono_gt (n : ℕ) : n ≤ ns n := Nat.rec (Nat.zero_le _)
    (fun _ ih ↦ (Nat.succ_le_succ ih).trans (le_max_right _ _)) n
  refine ⟨N, fun m hm ↦ ?_⟩; have h2 := hK₀ (max K₀ N) (le_max_left K₀ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2 ⊢
  exact (measureReal_norm_sub_le P (g m) (g (ns (max K₀ N))) I ε).trans_lt
    (by linarith [hN m hm (ns (max K₀ N)) ((le_max_right K₀ N).trans (hmono_gt (max K₀ N)))])

/-- Continuous-parameter (`T : ℝ`) completeness of convergence in measure as `T → ∞`. -/
theorem exists_tendstoInMeasure_atTop_of_cauchy {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → Ω → Vec d}
    (hF : ∀ T : ℝ, 0 ≤ T → AEMeasurable (F T) P)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ S ≥ M, ∀ T ≥ M, P.real {ω | ε ≤ ‖F S ω - F T ω‖} ≤ δ) :
    ∃ I : Ω → Vec d, AEMeasurable I P ∧ TendstoInMeasure P F atTop I := by
  obtain ⟨I, hI_meas, hseq⟩ :=
    exists_tendstoInMeasure_of_cauchy (fun n : ℕ ↦ hF n (Nat.cast_nonneg n)) fun ε hε δ hδ ↦ by
      obtain ⟨M, _, hM⟩ := hcauchy ε hε δ hδ; obtain ⟨N, hN⟩ := exists_nat_ge M
      exact ⟨N, fun m hm n hn ↦
        hM m (hN.trans (by exact_mod_cast hm)) n (hN.trans (by exact_mod_cast hn))⟩
  refine ⟨I, hI_meas, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨M, _, hM⟩ := hcauchy (ε / 2) (half_pos hε) (γ / 3) (by positivity)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    ((tendstoInMeasure_iff_measureReal_norm.mp hseq) (ε / 2) (half_pos hε)) (γ / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M (K₀ : ℝ)); refine ⟨max M (N : ℝ), fun T hT ↦ ?_⟩
  have h2 := hK₀ N (by exact_mod_cast (le_max_right M (K₀ : ℝ)).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2 ⊢
  exact (measureReal_norm_sub_le P (F T) (F (N : ℝ)) I ε).trans_lt
    (by linarith [hM T ((le_max_left _ _).trans hT) (N : ℝ) ((le_max_left _ _).trans hN)])

/-- Characteristic-function convergence to `1` implies convergence in probability to `0`. -/
theorem tendstoInMeasure_zero_of_tendsto_charFun_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → Vec d} (hW : ∀ n, AEMeasurable (W n) P)
    (hchar : ∀ z : Vec d, Tendsto (fun n ↦ charFun (P.map (W n)) z) atTop (𝓝 1)) :
    TendstoInMeasure P W atTop 0 := by
  have hdist : TendstoInDistribution W atTop (0 : Ω → Vec d) (fun _ ↦ P) P :=
    TendstoInDistribution.of_tendsto_charFun hW aemeasurable_const fun z ↦ by
      rw [show charFun (P.map (0 : Ω → Vec d)) z = 1 by
        rw [show (0 : Ω → Vec d) = fun _ ↦ 0 from rfl, Measure.map_const, measure_univ, one_smul,
          charFun_dirac]; simp]
      exact hchar z
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  let g : BoundedContinuousFunction (Vec d) ℝ :=
    { toFun := fun x ↦ min 1 (‖x‖ / ε)
      continuous_toFun := continuous_const.min (continuous_norm.div_const ε)
      map_bounded' := ⟨1, fun x y ↦ by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [min_le_left (1 : ℝ) (‖x‖ / ε),
          min_le_left (1 : ℝ) (‖y‖ / ε), le_min zero_le_one (div_nonneg (norm_nonneg x) hε.le),
          le_min zero_le_one (div_nonneg (norm_nonneg y) hε.le)]⟩ }
  have hg_tend : Tendsto (fun n ↦ ∫ ω, g (W n ω) ∂P) atTop (𝓝 0) := by
    simpa [show g 0 = 0 by change min 1 (‖(0 : Vec d)‖ / ε) = 0; simp] using
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hW aemeasurable_const).mp hdist g
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hg_tend
  have hm_set : NullMeasurableSet {ω | ε ≤ ‖W n ω‖} P :=
    (hW n).nullMeasurable (measurableSet_le measurable_const measurable_norm)
  have hint_g : Integrable (fun ω ↦ g (W n ω)) P := Integrable.of_bound
    (g.continuous.measurable.comp_aemeasurable (hW n)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      change ‖min 1 (‖W n ω‖ / ε)‖ ≤ 1
      rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (norm_nonneg _) hε.le))]
      exact min_le_left _ _)
  calc P.real {ω | ε ≤ ‖W n ω - (0 : Ω → Vec d) ω‖} = P.real {ω | ε ≤ ‖W n ω‖} := by simp
    _ = ∫ ω, {ω | ε ≤ ‖W n ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [integral_indicator₀ hm_set, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    _ ≤ ∫ ω, g (W n ω) ∂P := integral_mono ((integrable_const (1 : ℝ)).indicator₀ hm_set) hint_g
        fun ω ↦ by
          by_cases hω : ε ≤ ‖W n ω‖
          · rw [Set.indicator_of_mem hω]; exact le_min le_rfl ((one_le_div hε).mpr hω)
          · rw [Set.indicator_of_notMem hω]
            exact le_min zero_le_one (div_nonneg (norm_nonneg _) hε.le)

/-! ### 3. Marginal Laws of Finite-Variation Lévy Processes and Riemann Sums -/

private lemma continuous_finVarInfDivCgf {d : ℕ} {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') (γ' : Vec d) : Continuous (finVarInfDivCgf ν' γ') := by
  rw [show finVarInfDivCgf ν' γ' =
      ProbabilityTheory.levyKhintchineExponent (levyTripletOfFinVar ν' hν' γ') from
    funext fun w ↦ (levyKhintchineExponent_levyTripletOfFinVar ν' hν' γ' w).symm]
  exact ProbabilityTheory.continuous_levyKhintchineExponent _

private lemma eq_one_of_pow_eq_one_of_norm_sub_lt {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w ^ q = 1)
    (hclose : ‖w - 1‖ < (2 * (q : ℝ) ^ 2)⁻¹) : w = 1 := by
  have hw_norm : ‖w‖ = 1 := by
    have : ‖w‖ ^ q = 1 := by rw [← norm_pow, hw, norm_one]
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · linarith [pow_lt_one₀ (norm_nonneg w) h hq.ne']
    · linarith [one_lt_pow₀ h hq.ne']
  have hpow_sub (j : ℕ) : ‖w ^ j - 1‖ ≤ (j : ℝ) * ‖w - 1‖ := Nat.rec (by simp) (fun j ih ↦ by
    rw [show w ^ (j + 1) - 1 = w ^ j * (w - 1) + (w ^ j - 1) by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_pow, hw_norm, one_pow, one_mul]; push_cast; linarith)) j
  have hsum_ne : ∑ j ∈ Finset.range q, w ^ j ≠ 0 := fun h0 ↦ by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hlt : ‖(∑ j ∈ Finset.range q, w ^ j) - (q : ℂ)‖ < (q : ℝ) / 2 := by
      rw [show (∑ j ∈ Finset.range q, w ^ j) - (q : ℂ) = ∑ j ∈ Finset.range q, (w ^ j - 1) by
        simp [Finset.sum_sub_distrib]]
      calc ‖∑ j ∈ Finset.range q, (w ^ j - 1)‖
          ≤ ∑ j ∈ Finset.range q, ‖w ^ j - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range q, (q : ℝ) * ‖w - 1‖ := Finset.sum_le_sum fun j hj ↦
            (hpow_sub j).trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_range.mp hj).le) (norm_nonneg _))
        _ = (q : ℝ) ^ 2 * ‖w - 1‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ < (q : ℝ) ^ 2 * (2 * (q : ℝ) ^ 2)⁻¹ := mul_lt_mul_of_pos_left hclose (by positivity)
        _ ≤ (q : ℝ) / 2 := by
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq
            rw [show (q : ℝ) ^ 2 * (2 * (q : ℝ) ^ 2)⁻¹ = 1 / 2 by field_simp [hq0]]; linarith
    rw [h0, zero_sub, norm_neg, Complex.norm_natCast] at hlt
    linarith [(Nat.cast_pos.mpr hq : (0 : ℝ) < q)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [geom_sum_mul, hw, sub_self])).resolve_left hsum_ne)

private lemma fin_telescope_sub {E : Type*} [AddCommGroup E] {K : ℕ} (g : Fin (K + 1) → E)
    {a b : Fin (K + 1)} (hab : a ≤ b) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ a ≤ r.castSucc ∧ r.succ ≤ b),
      (g r.succ - g r.castSucc) = g b - g a := by
  let u (k : ℕ) : E := g ⟨min k K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hu (k : ℕ) (hk : k ≤ K) : u k = g ⟨k, Nat.lt_succ_of_le hk⟩ :=
    congrArg g (Fin.ext (min_eq_left hk))
  have hsum_ico : ∑ r ∈ Finset.Ico a.1 b.1, (u (r + 1) - u r) = g b - g a := by
    have h1 := Finset.sum_range_sub u b.1; have h2 := Finset.sum_range_sub u a.1
    rw [← Finset.sum_range_add_sum_Ico (fun r ↦ u (r + 1) - u r) (Fin.le_def.mp hab),
      hu b.1 (Nat.lt_succ_iff.mp b.2), Fin.eta] at h1
    rw [hu a.1 (Nat.lt_succ_iff.mp a.2), Fin.eta] at h2
    exact eq_sub_of_add_eq' (sub_left_inj.mp (show (g a + ∑ r ∈ Finset.Ico a.1 b.1,
      (u (r + 1) - u r)) - u 0 = g b - u 0 by rw [← h1, h2]; abel))
  refine (Finset.sum_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_).trans hsum_ico
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ] at hr; exact Finset.mem_Ico.mpr ⟨hr.1, hr.2⟩
  · intro r hr; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
    exact ⟨⟨r, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega, rfl⟩
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ] at hr
    rw [hu (r.1 + 1) (by omega), hu r.1 (by omega)]; rfl

/-- Characteristic-function formula for the time-$t$ marginal of any finite-variation Lévy
process (`Y 1 ~ ID_0(ν', γ')`). -/
theorem IsLevyProcess.charFun_eval_of_finVar {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {t : ℝ} (ht : 0 ≤ t) (z : Vec d) :
    charFun (P.map (Y t)) z = Complex.exp ((t : ℂ) * finVarInfDivCgf ν' γ' z) := by
  have hP := hY.isProbabilityMeasure
  have hpow (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : Vec d) :
      charFun (P.map (Y ((n : ℝ) * s))) u = (charFun (P.map (Y s)) u) ^ n := by
    let grid (j : Fin (n + 1)) : ℝ≥0 := (j.1 : ℝ≥0) * s.toNNReal
    have hgrid : Monotone grid := fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      bot_le
    let X (i : Fin n) (ω : Ω) : Vec d := Y (grid i.succ) ω - Y (grid i.castSucc) ω
    have hsum : Y ((n : ℝ) * s) = fun ω ↦ ∑ i : Fin n, X i ω := funext fun ω ↦ by
      dsimp only [X, grid]; simp only [Fin.val_succ, Fin.val_castSucc]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Y ((((k + 1 : ℕ) : ℝ≥0) * s.toNNReal : ℝ≥0) : ℝ) ω -
          Y ((((k : ℕ) : ℝ≥0) * s.toNNReal : ℝ≥0) : ℝ) ω) n,
        Finset.sum_range_sub (fun k ↦ Y ((((k : ℕ) : ℝ≥0) * s.toNNReal : ℝ≥0) : ℝ) ω) n]
      simp [Real.coe_toNNReal s hs, hY.zero_apply]
    have hX_meas (i : Fin n) : AEMeasurable (X i) P :=
      ((hY.measurable_eval (NNReal.coe_nonneg _)).sub
        (hY.measurable_eval (NNReal.coe_nonneg _))).aemeasurable
    have hcf :=
      congrFun ((hY.hasIndepIncrements n grid hgrid).charFun_map_fun_sum_eq_prod hX_meas) u
    rw [← hsum] at hcf; rw [hcf, Finset.prod_apply]
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (by rw [Finset.prod_const, Finset.card_fin])
    change charFun (P.map (fun ω ↦ Y (grid i.succ : ℝ) ω - Y (grid i.castSucc : ℝ) ω)) u = _
    rw [hY.map_sub_eq (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.mpr (hgrid (Fin.castSucc_le_succ i))),
      show (grid i.succ : ℝ) - (grid i.castSucc : ℝ) = s by
        simp [grid, Real.coe_toNNReal s hs]; ring]
  have hunit_div (q : ℕ) (hq : 0 < q) (u : Vec d) : charFun (P.map (Y (1 / (q : ℝ)))) u =
      Complex.exp ((1 / (q : ℝ) : ℂ) * finVarInfDivCgf ν' γ' u) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let g (r : ℝ) : ℂ := charFun (P.map (Y (1 / (q : ℝ)))) (r • u) *
      Complex.exp (-(1 / (q : ℝ) : ℂ) * finVarInfDivCgf ν' γ' (r • u))
    have hcont_g : Continuous g :=
      (continuous_charFun.comp (continuous_id.smul continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          ((continuous_finVarInfDivCgf hν' γ').comp (continuous_id.smul continuous_const))))
    have hg_pow (r : ℝ) : g r ^ q = 1 := by
      dsimp only [g]
      rw [mul_pow, ← Complex.exp_nat_mul, ← hpow q (by positivity) (r • u),
        show (q : ℝ) * (1 / (q : ℝ)) = 1 by field_simp [hq_pos.ne'], hY1.map_eq,
        charFun_finVarInfDivDist, show (q : ℂ) * (-(1 / (q : ℝ) : ℂ) *
          finVarInfDivCgf ν' γ' (r • u)) = -finVarInfDivCgf ν' γ' (r • u) by
            have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'; push_cast; field_simp [hq0],
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hg0 : g 0 = 1 := by
      simp [g, show finVarInfDivCgf ν' γ' 0 = 0 by simp [finVarInfDivCgf_def]]
    have hS_open : IsOpen (g ⁻¹' {1}) := Metric.isOpen_iff.mpr fun r hr ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.nhds_basis_ball.eventually_iff.mp
        ((hcont_g.tendsto r).eventually (Metric.ball_mem_nhds (g r)
          (by positivity : (0 : ℝ) < (2 * (q : ℝ) ^ 2)⁻¹)))
      exact ⟨δ, hδ_pos, fun s hs ↦ eq_one_of_pow_eq_one_of_norm_sub_lt hq (hg_pow s)
        (by rw [← show g r = 1 from hr, ← dist_eq_norm]; exact hδ hs)⟩
    have hg1 : g 1 = 1 := by
      change (1 : ℝ) ∈ g ⁻¹' {1}
      rw [IsClopen.eq_univ ⟨isClosed_singleton.preimage hcont_g, hS_open⟩ ⟨0, hg0⟩]; trivial
    dsimp only [g] at hg1
    rwa [one_smul, neg_mul, Complex.exp_neg, mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _),
      one_mul] at hg1
  have hrat (p q : ℕ) (hq : 0 < q) : charFun (P.map (Y ((p : ℝ) / q))) z =
      Complex.exp ((((p : ℝ) / q : ℝ) : ℂ) * finVarInfDivCgf ν' γ' z) := by
    rw [show (p : ℝ) / q = (p : ℝ) * (1 / (q : ℝ)) by ring, hpow p (by positivity) z,
      hunit_div q hq z, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let qseq (n : ℕ) : ℝ := (⌊t * (n + 1 : ℕ)⌋₊ : ℝ) / (n + 1 : ℕ)
  have hqseq_nn (n : ℕ) : 0 ≤ qseq n := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hqseq_tend : Tendsto qseq atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((tendsto_const_nhds
      (x := t)).sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))))) tendsto_const_nhds (fun n ↦ ?_) fun n ↦ ?_
    · have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hlt : (t * (n + 1 : ℕ) - 1) / (n + 1 : ℕ) < qseq n := by
        dsimp only [qseq]; rw [div_lt_div_iff_of_pos_right hn1]
        linarith [Nat.lt_floor_add_one (t * (n + 1 : ℕ))]
      rw [show (t * (n + 1 : ℕ) - 1) / (n + 1 : ℕ) = t - ((n : ℝ) + 1)⁻¹ by
        push_cast; field_simp [hn1.ne']] at hlt; exact hlt.le
    · have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      dsimp only [qseq]; rw [div_le_iff₀ hn1]; exact Nat.floor_le (by positivity)
  have hmeas_tend : TendstoInMeasure P (fun n ↦ Y (qseq n)) atTop (Y t) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hY.tendsto_measure_norm_sub_gt ht (half_pos hε)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within qseq hqseq_tend
          (.of_forall hqseq_nn))) (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω (hω : ε ≤ _) ↦ by dsimp; linarith
  have hcf_tend := (hmeas_tend.tendstoInDistribution fun n ↦
    (hY.measurable_eval (hqseq_nn n)).aemeasurable).tendsto_charFun z
  have hcf_exp : Tendsto (fun n ↦ charFun (P.map (Y (qseq n))) z) atTop
      (𝓝 (Complex.exp ((t : ℂ) * finVarInfDivCgf ν' γ' z))) := by
    simp_rw [fun n : ℕ ↦ show charFun (P.map (Y (qseq n))) z =
      Complex.exp ((qseq n : ℂ) * finVarInfDivCgf ν' γ' z) by
        simpa only [qseq, Complex.ofReal_div, Complex.ofReal_natCast] using
          hrat ⌊t * (n + 1 : ℕ)⌋₊ (n + 1) (Nat.succ_pos n)]
    exact ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).tendsto t).comp hqseq_tend
  exact tendsto_nhds_unique hcf_tend hcf_exp

/-- Law of the time-$t$ marginal of a finite-variation Lévy process. -/
theorem IsLevyProcess.hasLaw_levyKhintchineSemigroup_of_finVar {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → Vec d}
    (hY : ProbabilityTheory.IsLevyProcess P Y) {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.HasLaw (Y t)
      (ProbabilityTheory.levyKhintchineSemigroup (levyTripletOfFinVar ν' hν' γ') t.toNNReal) P := by
  have hP := hY.isProbabilityMeasure
  refine ⟨(hY.measurable_eval ht).aemeasurable,
    ProbabilityTheory.levyKhintchineSemigroup_eq_of_charFun fun z ↦ ?_⟩
  rw [IsLevyProcess.charFun_eval_of_finVar hY hν' hY1 ht z, Real.coe_toNNReal t ht,
    levyKhintchineExponent_levyTripletOfFinVar]

/-- Characteristic function of an increment `Y t - Y s` (`0 ≤ s ≤ t`). -/
theorem IsLevyProcess.charFun_sub_of_finVar {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : Vec d) :
    charFun (P.map (fun ω ↦ Y t ω - Y s ω)) z =
      Complex.exp (((t - s : ℝ) : ℂ) * finVarInfDivCgf ν' γ' z) := by
  rw [hY.map_sub_eq hs hst, IsLevyProcess.charFun_eval_of_finVar hY hν' hY1 (sub_nonneg.mpr hst) z]

/-- Characteristic function of a tagged stochastic Riemann sum with arbitrary coefficients `c`. -/
theorem charFun_taggedStochRiemannSum_coeffs {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht0 : 0 ≤ t 0) (c : Fin m → ℝ) (z : Vec d) :
    charFun (P.map (fun ω ↦ ∑ i : Fin m, c i • (Y (t i.succ) ω - Y (t i.castSucc) ω))) z =
      Complex.exp (∑ i : Fin m,
        ((t i.succ - t i.castSucc : ℝ) : ℂ) * finVarInfDivCgf ν' γ' (c i • z)) := by
  have hP := hY.isProbabilityMeasure
  let tNN (j : Fin (m + 1)) : ℝ≥0 := (t j).toNNReal
  have ht_nn (j : Fin (m + 1)) : 0 ≤ t j := ht0.trans (ht_mono (Fin.zero_le j))
  let inc (i : Fin m) (ω : Ω) : Vec d := Y (t i.succ) ω - Y (t i.castSucc) ω
  have hind_inc : ProbabilityTheory.iIndepFun inc P := by
    rw [show inc = fun i ω ↦ Y (tNN i.succ : ℝ) ω - Y (tNN i.castSucc : ℝ) ω by
      funext i ω; simp [inc, tNN, Real.coe_toNNReal _ (ht_nn _)]]
    exact hY.hasIndepIncrements m tNN fun _ _ hij ↦ Real.toNNReal_le_toNNReal (ht_mono hij)
  have hm_inc (i : Fin m) : AEMeasurable (inc i) P :=
    ((hY.measurable_eval (ht_nn i.succ)).sub (hY.measurable_eval (ht_nn i.castSucc))).aemeasurable
  have hcf := congrFun ((hind_inc.comp (fun i x ↦ c i • x)
    (fun i ↦ measurable_const_smul (c i))).charFun_map_fun_sum_eq_prod
      fun i ↦ (hm_inc i).const_smul (c i)) z
  rw [show (fun ω ↦ ∑ i : Fin m, c i • (Y (t i.succ) ω - Y (t i.castSucc) ω)) =
      fun ω ↦ ∑ i : Fin m, (c i • inc i) ω from rfl, hcf, Finset.prod_apply, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show (c i • inc i : Ω → Vec d) = fun ω ↦ c i • inc i ω from rfl,
    charFun_map_smul_comp (hm_inc i) (c i) z, IsLevyProcess.charFun_sub_of_finVar hY hν' hY1
      (ht_nn i.castSucc) (ht_mono (Fin.castSucc_le_succ i)) (c i • z)]

/-- Characteristic function of `taggedStochRiemannSum Y f t ξ`. -/
theorem charFun_taggedStochRiemannSum {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht0 : 0 ≤ t 0)
    (ξ : Fin m → ℝ) (z : Vec d) :
    charFun (P.map (taggedStochRiemannSum Y f t ξ)) z = Complex.exp (∑ i : Fin m,
      ((t i.succ - t i.castSucc : ℝ) : ℂ) * finVarInfDivCgf ν' γ' (f (ξ i) • z)) := by
  simpa only [taggedStochRiemannSum_def] using
    charFun_taggedStochRiemannSum_coeffs hY hν' hY1 ht_mono ht0 (fun i ↦ f (ξ i)) z

private lemma exists_unique_fin_interval {m K : ℕ} {φ : Fin (m + 1) → Fin (K + 1)}
    (hφ : Monotone φ) (hφ0 : φ 0 = 0) (hφlast : φ (Fin.last m) = Fin.last K) (r : Fin K) :
    ∃! i : Fin m, φ i.castSucc ≤ r.castSucc ∧ r.succ ≤ φ i.succ := by
  let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ r.castSucc < φ j)
  have hlast : Fin.last m ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hφlast]
    exact (Fin.castSucc_lt_succ (i := r)).trans_le (Fin.le_last r.succ)
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image A Fin.val ⟨Fin.last m, hlast⟩
  have hj₀_pos : 0 < j₀.1 := Nat.pos_of_ne_zero fun h ↦ by
    have : j₀ = 0 := Fin.ext h; subst this; simp [A, hφ0] at hj₀_mem
  let i₀ : Fin m := ⟨j₀.1 - 1, by omega⟩
  have h1 : φ i₀.castSucc ≤ r.castSucc := by
    by_contra hlt; rw [not_le] at hlt
    have hle := hj₀_min i₀.castSucc (by simp [A, hlt]); simp [i₀] at hle; omega
  have h2 : r.succ ≤ φ i₀.succ := by
    rw [show i₀.succ = j₀ from Fin.ext (by simp [i₀]; omega)]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      Fin.val_castSucc] at hj₀_mem
    exact Fin.le_def.mpr (by simpa only [Fin.val_succ] using Nat.succ_le_of_lt hj₀_mem)
  refine ⟨i₀, ⟨h1, h2⟩, fun i ⟨hi1, hi2⟩ ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> exact (Fin.castSucc_lt_succ (i := r)).not_ge
    (by first | exact (hi2.trans (hφ (Fin.succ_le_castSucc_iff.mpr h))).trans h1
              | exact (h2.trans (hφ (Fin.succ_le_castSucc_iff.mpr h))).trans hi1)

private lemma taggedStochRiemannSum_refine {d m K : ℕ} {Ω : Type*} (Y : ℝ → Ω → Vec d)
    (f : ℝ → ℝ) {p : Fin (K + 1) → ℝ} {t : Fin (m + 1) → ℝ} (ξ : Fin m → ℝ)
    {φ : Fin (m + 1) → Fin (K + 1)} (hφ : Monotone φ) (hφ0 : φ 0 = 0)
    (hφlast : φ (Fin.last m) = Fin.last K) (hp_eq : ∀ j, p (φ j) = t j) (ω : Ω) :
    let idx : Fin K → Fin m := fun r ↦ (exists_unique_fin_interval hφ hφ0 hφlast r).choose
    taggedStochRiemannSum Y f t ξ ω =
      ∑ r : Fin K, f (ξ (idx r)) • (Y (p r.succ) ω - Y (p r.castSucc) ω) := by
  intro idx; rw [taggedStochRiemannSum_apply]
  have hterm (i : Fin m) : f (ξ i) • (Y (t i.succ) ω - Y (t i.castSucc) ω) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ idx r = i),
        f (ξ (idx r)) • (Y (p r.succ) ω - Y (p r.castSucc) ω) := by
    have hfilt : Finset.univ.filter (fun r : Fin K ↦ idx r = i) =
        Finset.univ.filter (fun r : Fin K ↦ φ i.castSucc ≤ r.castSucc ∧ r.succ ≤ φ i.succ) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hr ↦ hr ▸ (exists_unique_fin_interval hφ hφ0 hφlast r).choose_spec.1,
        fun hi ↦ ((exists_unique_fin_interval hφ hφ0 hφlast r).choose_spec.2 i hi).symm⟩
    rw [← hp_eq i.succ, ← hp_eq i.castSucc,
      ← fin_telescope_sub (fun j ↦ Y (p j) ω) (hφ (Fin.castSucc_le_succ i)),
      Finset.smul_sum, ← hfilt]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  simp_rw [hterm]; exact Finset.sum_fiberwise Finset.univ idx _

private lemma exists_commonRefinement {m₁ m₂ : ℕ} {T : ℝ}
    {t₁ : Fin (m₁ + 1) → ℝ} (ht₁_mono : Monotone t₁) (ht₁0 : t₁ 0 = 0)
    (ht₁_last : t₁ (Fin.last m₁) = T) {t₂ : Fin (m₂ + 1) → ℝ} (ht₂_mono : Monotone t₂)
    (ht₂0 : t₂ 0 = 0) (ht₂_last : t₂ (Fin.last m₂) = T) :
    ∃ (K : ℕ) (p : Fin (K + 1) → ℝ) (φ₁ : Fin (m₁ + 1) → Fin (K + 1))
      (φ₂ : Fin (m₂ + 1) → Fin (K + 1)),
      Monotone p ∧ p 0 = 0 ∧ p (Fin.last K) = T ∧
      Monotone φ₁ ∧ φ₁ 0 = 0 ∧ φ₁ (Fin.last m₁) = Fin.last K ∧ (∀ j, p (φ₁ j) = t₁ j) ∧
      Monotone φ₂ ∧ φ₂ 0 = 0 ∧ φ₂ (Fin.last m₂) = Fin.last K ∧ (∀ j, p (φ₂ j) = t₂ j) := by
  let S : Finset ℝ := (Finset.univ.image t₁) ∪ (Finset.univ.image t₂)
  have h0S : (0 : ℝ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have hTS : T ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last m₁, Finset.mem_univ _, ht₁_last⟩)
  let K := S.card - 1
  let e := S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0S⟩)).symm
  let p (j : Fin (K + 1)) : ℝ := (e j).1
  have hp_strict : StrictMono p := fun _ _ hij ↦ e.strictMono hij
  have hp_mono : Monotone p := hp_strict.monotone
  have hS_bounds : ∀ x ∈ S, 0 ≤ x ∧ x ≤ T := fun x hx ↦ by
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact ⟨ht₁0 ▸ ht₁_mono (Fin.zero_le j), ht₁_last ▸ ht₁_mono (Fin.le_last j)⟩
    · exact ⟨ht₂0 ▸ ht₂_mono (Fin.zero_le j), ht₂_last ▸ ht₂_mono (Fin.le_last j)⟩
  have hp0 : p 0 = 0 := le_antisymm
    (by simpa [p] using hp_mono (Fin.zero_le (e.symm ⟨0, h0S⟩))) (hS_bounds _ (e 0).2).1
  have hplast : p (Fin.last K) = T := le_antisymm
    (hS_bounds _ (e (Fin.last K)).2).2 (by simpa [p] using hp_mono (Fin.le_last (e.symm ⟨T, hTS⟩)))
  let φ₁ (j : Fin (m₁ + 1)) : Fin (K + 1) :=
    e.symm ⟨t₁ j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let φ₂ (j : Fin (m₂ + 1)) : Fin (K + 1) :=
    e.symm ⟨t₂ j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hp1 (j) : p (φ₁ j) = t₁ j := by simp [p, φ₁]
  have hp2 (j) : p (φ₂ j) = t₂ j := by simp [p, φ₂]
  have hmono_pull {m : ℕ} {t : Fin (m + 1) → ℝ} {φ : Fin (m + 1) → Fin (K + 1)}
      (htm : Monotone t) (hp_eq : ∀ j, p (φ j) = t j) : Monotone φ := fun _ _ hij ↦ by
    by_contra hlt; rw [not_le] at hlt; exact (htm hij).not_gt (by simpa [hp_eq] using hp_strict hlt)
  exact ⟨K, p, φ₁, φ₂, hp_mono, hp0, hplast, hmono_pull ht₁_mono hp1,
    hp_strict.injective (by rw [hp1, ht₁0, hp0]),
    hp_strict.injective (by rw [hp1, ht₁_last, hplast]), hp1, hmono_pull ht₂_mono hp2,
    hp_strict.injective (by rw [hp2, ht₂0, hp0]),
    hp_strict.injective (by rw [hp2, ht₂_last, hplast]), hp2⟩

/-! ### 4. Existence and Characteristic Function of Stochastic Integrals (Sato 2006) -/

private lemma measurable_taggedStochRiemannSum {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    (f : ℝ → ℝ) {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht0 : 0 ≤ t 0)
    (ξ : Fin m → ℝ) : Measurable (taggedStochRiemannSum Y f t ξ) :=
  Finset.measurable_sum _ fun i _ ↦
    ((hY.measurable_eval (ht0.trans (ht_mono (Fin.zero_le i.succ)))).sub
      (hY.measurable_eval (ht0.trans (ht_mono (Fin.zero_le i.castSucc))))).const_smul (f (ξ i))

private lemma measurable_stochRiemannSum {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Measurable (stochRiemannSum Y f T n) := by
  rw [stochRiemannSum_eq_uniform]
  exact measurable_taggedStochRiemannSum hY f (uniformPart_mono hT n) (by simp [uniformPart]) _

private lemma charFun_taggedStochRiemannSum_sub_norm_le {d m₁ m₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → Vec d}
    (hY : ProbabilityTheory.IsLevyProcess P Y) {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {T : ℝ} {t₁ : Fin (m₁ + 1) → ℝ} {ξ₁ : Fin m₁ → ℝ}
    {t₂ : Fin (m₂ + 1) → ℝ} {ξ₂ : Fin m₂ → ℝ} {δ₁ δ₂ δ ρ η : ℝ} (hη : 0 < η)
    (ht₁_mono : Monotone t₁) (ht₁0 : t₁ 0 = 0) (ht₁_last : t₁ (Fin.last m₁) = T)
    (ht₁_mesh : ∀ i : Fin m₁, t₁ i.succ - t₁ i.castSucc ≤ δ₁)
    (hξ₁_mem : ∀ i : Fin m₁, ξ₁ i ∈ Icc (t₁ i.castSucc) (t₁ i.succ))
    (ht₂_mono : Monotone t₂) (ht₂0 : t₂ 0 = 0) (ht₂_last : t₂ (Fin.last m₂) = T)
    (ht₂_mesh : ∀ i : Fin m₂, t₂ i.succ - t₂ i.castSucc ≤ δ₂)
    (hξ₂_mem : ∀ i : Fin m₂, ξ₂ i ∈ Icc (t₂ i.castSucc) (t₂ i.succ))
    (hδ_lt : δ₁ + δ₂ < δ) (z : Vec d)
    (hf_uc : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ → |f x - f y| < ρ)
    (hc_bd : ∀ c : ℝ, |c| < ρ → ‖finVarInfDivCgf ν' γ' (c • z)‖ ≤ η / (T + 1)) :
    ∃ w : ℂ, charFun (P.map (fun ω ↦
      taggedStochRiemannSum Y f t₁ ξ₁ ω - taggedStochRiemannSum Y f t₂ ξ₂ ω)) z =
      Complex.exp w ∧ ‖w‖ < η := by
  obtain ⟨K, p, φ₁, φ₂, hp_mono, hp0, hplast, hφ₁_mono, hφ₁0, hφ₁_last, hp1,
    hφ₂_mono, hφ₂0, hφ₂_last, hp2⟩ :=
    exists_commonRefinement ht₁_mono ht₁0 ht₁_last ht₂_mono ht₂0 ht₂_last
  let idx₁ (r : Fin K) := (exists_unique_fin_interval hφ₁_mono hφ₁0 hφ₁_last r).choose
  let idx₂ (r : Fin K) := (exists_unique_fin_interval hφ₂_mono hφ₂0 hφ₂_last r).choose
  let c (r : Fin K) : ℝ := f (ξ₁ (idx₁ r)) - f (ξ₂ (idx₂ r))
  refine ⟨∑ r : Fin K, ((p r.succ - p r.castSucc : ℝ) : ℂ) * finVarInfDivCgf ν' γ' (c r • z),
    ?_, ?_⟩
  · rw [show (fun ω ↦ taggedStochRiemannSum Y f t₁ ξ₁ ω - taggedStochRiemannSum Y f t₂ ξ₂ ω) =
        fun ω ↦ ∑ r : Fin K, c r • (Y (p r.succ) ω - Y (p r.castSucc) ω) by
      funext ω; rw [taggedStochRiemannSum_refine Y f ξ₁ hφ₁_mono hφ₁0 hφ₁_last hp1 ω,
        taggedStochRiemannSum_refine Y f ξ₂ hφ₂_mono hφ₂0 hφ₂_last hp2 ω, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm]
    exact charFun_taggedStochRiemannSum_coeffs hY hν' hY1 hp_mono (hp0 ▸ le_rfl) c z
  · have hT : 0 ≤ T := hp0 ▸ hplast ▸ hp_mono (Fin.zero_le _)
    have hsum_step : ∑ r : Fin K, (p r.succ - p r.castSucc) = T := by
      rw [← show Finset.univ.filter (fun r : Fin K ↦ (0 : Fin (K + 1)) ≤ r.castSucc ∧
            r.succ ≤ Fin.last K) = Finset.univ by ext r; simp [Fin.le_last],
        fin_telescope_sub p (Fin.zero_le _), hp0, hplast, sub_zero]
    have hterm (r : Fin K) : ‖finVarInfDivCgf ν' γ' (c r • z)‖ ≤ η / (T + 1) := by
      have hs₁ := (exists_unique_fin_interval hφ₁_mono hφ₁0 hφ₁_last r).choose_spec.1
      have hs₂ := (exists_unique_fin_interval hφ₂_mono hφ₂0 hφ₂_last r).choose_spec.1
      have h1a : t₁ (idx₁ r).castSucc ≤ p r.castSucc := (hp1 _).symm.trans_le (hp_mono hs₁.1)
      have h1b : p r.castSucc ≤ t₁ (idx₁ r).succ :=
        (hp_mono ((Fin.castSucc_le_succ r).trans hs₁.2)).trans_eq (hp1 _)
      have h2a : t₂ (idx₂ r).castSucc ≤ p r.castSucc := (hp2 _).symm.trans_le (hp_mono hs₂.1)
      have h2b : p r.castSucc ≤ t₂ (idx₂ r).succ :=
        (hp_mono ((Fin.castSucc_le_succ r).trans hs₂.2)).trans_eq (hp2 _)
      have hm₁ := hξ₁_mem (idx₁ r); have hm₂ := hξ₂_mem (idx₂ r)
      have hd1 : |ξ₁ (idx₁ r) - p r.castSucc| ≤ δ₁ :=
        (abs_sub_le_iff.mpr ⟨by linarith [hm₁.2, h1a], by linarith [hm₁.1, h1b]⟩).trans (ht₁_mesh _)
      have hd2 : |p r.castSucc - ξ₂ (idx₂ r)| ≤ δ₂ :=
        (abs_sub_le_iff.mpr ⟨by linarith [hm₂.1, h2b], by linarith [hm₂.2, h2a]⟩).trans (ht₂_mesh _)
      exact hc_bd (c r) (hf_uc _ ⟨ht₁0.symm.trans_le ((ht₁_mono (Fin.zero_le _)).trans hm₁.1),
        hm₁.2.trans ((ht₁_mono (Fin.le_last _)).trans_eq ht₁_last)⟩ _
        ⟨ht₂0.symm.trans_le ((ht₂_mono (Fin.zero_le _)).trans hm₂.1),
          hm₂.2.trans ((ht₂_mono (Fin.le_last _)).trans_eq ht₂_last)⟩
        (by rw [Real.dist_eq]
            exact (abs_sub_le _ (p r.castSucc) _).trans_lt ((add_le_add hd1 hd2).trans_lt hδ_lt)))
    calc ‖∑ r : Fin K, ((p r.succ - p r.castSucc : ℝ) : ℂ) * finVarInfDivCgf ν' γ' (c r • z)‖
        ≤ ∑ r : Fin K, (p r.succ - p r.castSucc) * ‖finVarInfDivCgf ν' γ' (c r • z)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (hp_mono (Fin.castSucc_le_succ r)))])
      _ ≤ ∑ r : Fin K, (p r.succ - p r.castSucc) * (η / (T + 1)) := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hterm r) (sub_nonneg.mpr (hp_mono (Fin.castSucc_le_succ r)))
      _ = T * (η / (T + 1)) := by rw [← Finset.sum_mul, hsum_step]
      _ < η := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private lemma tendstoInMeasure_taggedStochRiemannSum_sub_zero {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → Vec d}
    (hY : ProbabilityTheory.IsLevyProcess P Y) {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    {m₁ m₂ : ℕ → ℕ} {t₁ : ∀ k, Fin (m₁ k + 1) → ℝ} {ξ₁ : ∀ k, Fin (m₁ k) → ℝ}
    {t₂ : ∀ k, Fin (m₂ k + 1) → ℝ} {ξ₂ : ∀ k, Fin (m₂ k) → ℝ} {δ₁ δ₂ : ℕ → ℝ}
    (ht₁_mono : ∀ k, Monotone (t₁ k)) (ht₁0 : ∀ k, t₁ k 0 = 0)
    (ht₁_last : ∀ k, t₁ k (Fin.last (m₁ k)) = T)
    (ht₁_mesh : ∀ k (i : Fin (m₁ k)), t₁ k i.succ - t₁ k i.castSucc ≤ δ₁ k)
    (hξ₁_mem : ∀ k (i : Fin (m₁ k)), ξ₁ k i ∈ Icc (t₁ k i.castSucc) (t₁ k i.succ))
    (ht₂_mono : ∀ k, Monotone (t₂ k)) (ht₂0 : ∀ k, t₂ k 0 = 0)
    (ht₂_last : ∀ k, t₂ k (Fin.last (m₂ k)) = T)
    (ht₂_mesh : ∀ k (i : Fin (m₂ k)), t₂ k i.succ - t₂ k i.castSucc ≤ δ₂ k)
    (hξ₂_mem : ∀ k (i : Fin (m₂ k)), ξ₂ k i ∈ Icc (t₂ k i.castSucc) (t₂ k i.succ))
    (hδ₁ : Tendsto δ₁ atTop (𝓝 0)) (hδ₂ : Tendsto δ₂ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ taggedStochRiemannSum Y f (t₁ k) (ξ₁ k) ω -
      taggedStochRiemannSum Y f (t₂ k) (ξ₂ k) ω) atTop 0 := by
  have hP := hY.isProbabilityMeasure
  refine tendstoInMeasure_zero_of_tendsto_charFun_one (fun k ↦
    ((measurable_taggedStochRiemannSum hY f (ht₁_mono k) (ht₁0 k).symm.le (ξ₁ k)).sub
      (measurable_taggedStochRiemannSum hY f (ht₂_mono k) (ht₂0 k).symm.le (ξ₂ k))).aemeasurable)
    fun z ↦ ?_
  rw [Metric.tendsto_atTop]; intro γ hγ
  let η : ℝ := min 1 (γ / 3); have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    ((((continuous_finVarInfDivCgf hν' γ').comp ((continuous_id : Continuous (id : ℝ → ℝ)).smul
      (continuous_const : Continuous fun _ : ℝ ↦ z))).tendsto (0 : ℝ)).eventually
        (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < η / (T + 1))))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf) ρ hρ_pos
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (by simpa only [add_zero] using hδ₁.add hδ₂) δ hδ_pos
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hδ_lt : δ₁ k + δ₂ k < δ := by
    have := hK₀ k hk; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans_lt this
  obtain ⟨w, hw_eq, hw_lt⟩ := charFun_taggedStochRiemannSum_sub_norm_le hY hν' hY1 hη_pos
    (ht₁_mono k) (ht₁0 k) (ht₁_last k) (ht₁_mesh k) (hξ₁_mem k) (ht₂_mono k) (ht₂0 k)
    (ht₂_last k) (ht₂_mesh k) (hξ₂_mem k) hδ_lt z
    (fun x hx y hy hxy ↦ by simpa only [Real.dist_eq, sub_zero] using hδ x hx y hy hxy)
    (fun c hc ↦ by
      have hb := hρ (x := c) (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hc)
      rw [dist_eq_norm] at hb
      change ‖finVarInfDivCgf ν' γ' (c • z) - finVarInfDivCgf ν' γ' ((0 : ℝ) • z)‖ < _ at hb
      rw [show finVarInfDivCgf ν' γ' ((0 : ℝ) • z) = 0 by
        rw [zero_smul]; simp [finVarInfDivCgf_def], sub_zero] at hb; exact hb.le)
  rw [dist_eq_norm, hw_eq]; exact (Complex.norm_exp_sub_one_le (hw_lt.le.trans
    (min_le_left _ _))).trans_lt (by linarith [min_le_right (1 : ℝ) (γ / 3)])

/-- Existence of the finite-interval stochastic integral $\int_0^T f(s)\,\mathrm{d}Y_s$
(Sato 2006). -/
theorem exists_hasStochIntegralOn_of_continuousOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ I_T : Ω → Vec d, HasStochIntegralOn P Y f T I_T := by
  have hP := hY.isProbabilityMeasure
  let uTag (n : ℕ) (j : Fin (n + 1)) : ℝ := uniformPart T n j.castSucc
  have heq_s (n : ℕ) : stochRiemannSum Y f T n =
      taggedStochRiemannSum Y f (uniformPart T n) (uTag n) := stochRiemannSum_eq_uniform Y f T n
  have hu_mono : ∀ n : ℕ, Monotone (uniformPart T n) := uniformPart_mono hT
  have hu_mem (n : ℕ) (i : Fin (n + 1)) :
      uTag n i ∈ Icc (uniformPart T n i.castSucc) (uniformPart T n i.succ) :=
    ⟨le_rfl, hu_mono n (Fin.castSucc_le_succ i)⟩
  have hmesh_tend (s : ℕ → ℕ) (hs : ∀ k, k ≤ s k) :
      Tendsto (fun k ↦ T / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono hs tendsto_id)).atTop_add tendsto_const_nhds)
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      P.real {ω | ε ≤ ‖stochRiemannSum Y f T m ω - stochRiemannSum Y f T n ω‖} ≤ δ := by
    intro ε hε δ hδ; by_contra hnot; push Not at hnot
    let a (k : ℕ) : ℕ := (hnot k).choose; let b (k : ℕ) : ℕ := ((hnot k).choose_spec.2).choose
    have htend0 := tendstoInMeasure_taggedStochRiemannSum_sub_zero hY hν' hY1 hT hf
      (fun k ↦ hu_mono (a k)) (fun k ↦ uniformPart_zero T (a k)) (fun k ↦ uniformPart_last T (a k))
      (fun k ↦ uniformPart_mesh T (a k)) (fun k ↦ hu_mem (a k)) (fun k ↦ hu_mono (b k))
      (fun k ↦ uniformPart_zero T (b k)) (fun k ↦ uniformPart_last T (b k))
      (fun k ↦ uniformPart_mesh T (b k)) (fun k ↦ hu_mem (b k))
      (hmesh_tend a fun k ↦ (hnot k).choose_spec.1)
      (hmesh_tend b fun k ↦ ((hnot k).choose_spec.2).choose_spec.1)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((tendstoInMeasure_iff_measureReal_norm.mp htend0) ε hε) δ hδ
    have hlt := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    simp only [Pi.zero_apply, sub_zero] at hlt; simp_rw [← heq_s] at hlt
    linarith [((hnot K).choose_spec.2).choose_spec.2]
  obtain ⟨I_T, hI_meas, hI_tend⟩ := exists_tendstoInMeasure_of_cauchy
    (fun n ↦ (measurable_stochRiemannSum hY f hT n).aemeasurable) hcauchy
  refine ⟨I_T, hT, hI_meas, fun ε hε ↦ ?_⟩; by_contra hnot; push Not at hnot
  have hspec (k : ℕ) := hnot ((k : ℝ) + 1)⁻¹ (by positivity)
  have hprop (k : ℕ) := (hspec k).choose_spec.choose_spec.choose_spec
  have hW_tend := tendstoInMeasure_taggedStochRiemannSum_sub_zero hY hν' hY1 hT hf
    (fun k ↦ (hprop k).1) (fun k ↦ (hprop k).2.1) (fun k ↦ (hprop k).2.2.1)
    (fun k i ↦ (hprop k).2.2.2.1 i) (fun k i ↦ (hprop k).2.2.2.2.1 i)
    hu_mono (uniformPart_zero T) (uniformPart_last T) (uniformPart_mesh T) hu_mem
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (hmesh_tend id fun _ ↦ le_rfl)
  simp_rw [← heq_s] at hW_tend
  have h_diff_tend : TendstoInMeasure P (fun k ω ↦ taggedStochRiemannSum Y f
      (hspec k).choose_spec.choose (hspec k).choose_spec.choose_spec.choose ω - I_T ω) atTop 0 := by
    rw [show (fun k ω ↦ taggedStochRiemannSum Y f _ _ ω - I_T ω) = fun k ω ↦
        (taggedStochRiemannSum Y f _ _ ω - stochRiemannSum Y f T k ω) -
          (I_T ω - stochRiemannSum Y f T k ω) by funext k ω; abel]
    exact tendstoInMeasure_sub_self hW_tend (tendstoInMeasure_sub_self
      (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hI_meas.aestronglyMeasurable)
        (.of_forall fun _ ↦ tendsto_const_nhds)) hI_tend)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    ((tendstoInMeasure_iff_measureReal_norm.mp h_diff_tend) ε hε) ε hε
  have hlt := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  simp only [Pi.zero_apply, sub_zero] at hlt; linarith [(hprop K).2.2.2.2.2]

private lemma tendsto_riemannSum_intervalIntegral {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin (n + 1),
      (((b - a) / (n + 1 : ℝ) : ℝ) : ℂ) * g (a + (b - a) * ((j : ℕ) : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ s in a..b, g s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (b - a + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ); refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hstep : (b - a) / (n + 1 : ℝ) < δ :=
    (div_lt_comm₀ hδ_pos hn1).mp (hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
  let p (k : ℕ) : ℝ := a + (b - a) * (k : ℝ) / (n + 1 : ℝ)
  have hp_mem (k : ℕ) (hk : k ≤ n + 1) : p k ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (by positivity), by
      dsimp only [p]; rw [mul_div_assoc]
      have hk1 : (k : ℝ) ≤ (n : ℝ) + 1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hk
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab) ((div_le_one hn1).mpr hk1)]⟩
  have hp_mono (k : ℕ) : p k ≤ p (k + 1) := by dsimp only [p]; gcongr; exact_mod_cast Nat.le_succ k
  have hp_step (k : ℕ) : p (k + 1) - p k = (b - a) / (n + 1 : ℝ) := by
    dsimp only [p]; push_cast; ring
  have hint_g (k : ℕ) (hk : k < n + 1) : IntervalIntegrable g volume (p k) (p (k + 1)) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le (hp_mono k)]
      exact hg.mono (Icc_subset_Icc (hp_mem k hk.le).1 (hp_mem (k + 1) hk).2))
  have hint_sum :
      ∑ k ∈ Finset.range (n + 1), ∫ s in (p k)..(p (k + 1)), g s = ∫ s in a..b, g s := by
    have h0 : p 0 = a := by simp [p]
    have hlast : p (n + 1) = b := by dsimp only [p]; push_cast; field_simp [hn1.ne']; ring
    rw [intervalIntegral.sum_integral_adjacent_intervals hint_g, h0, hlast]
  have hrew : (∑ j : Fin (n + 1), (((b - a) / (n + 1 : ℝ) : ℝ) : ℂ) * g (p j)) -
      ∫ s in a..b, g s =
      ∑ k ∈ Finset.range (n + 1), ∫ s in (p k)..(p (k + 1)), (g (p k) - g s) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((b - a) / (n + 1 : ℝ) : ℝ) : ℂ) * g (p k)),
      ← hint_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show (((b - a) / (n + 1 : ℝ) : ℝ) : ℂ) * g (p k) = ∫ s in (p k)..(p (k + 1)), g (p k) by
          rw [intervalIntegral.integral_const, hp_step k, Complex.real_smul],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hint_g k (Finset.mem_range.mp hk))]
  rw [dist_eq_norm, hrew]
  calc ‖∑ k ∈ Finset.range (n + 1), ∫ s in (p k)..(p (k + 1)), (g (p k) - g s)‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖∫ s in (p k)..(p (k + 1)), (g (p k) - g s)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / (b - a + 1)) * ((b - a) / (n + 1 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_; have hk_lt := Finset.mem_range.mp hk
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (b - a + 1))
          (a := p k) (b := p (k + 1)) (f := fun s ↦ g (p k) - g s) fun s hs ↦ ?_
        · rwa [abs_of_nonneg (sub_nonneg.mpr (hp_mono k)), hp_step k] at hle
        · rw [uIoc_of_le (hp_mono k)] at hs
          have hd : dist (p k) s < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
            exact (sub_le_sub_right hs.2 (p k)).trans_lt ((hp_step k).symm ▸ hstep)
          rw [← dist_eq_norm]; exact (hδ (p k) (hp_mem k hk_lt.le) s
            ⟨(hp_mem k hk_lt.le).1.trans hs.1.le, hs.2.trans (hp_mem (k + 1) hk_lt).2⟩ hd).le
    _ = (b - a) * ε / (b - a + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp [hn1.ne']
    _ < ε := by rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Characteristic function of the finite-interval stochastic integral (Sato 2006, Prop. 2.2). -/
theorem charFun_hasStochIntegralOn {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) {I_T : Ω → Vec d}
    (hI : HasStochIntegralOn P Y f T I_T) (z : Vec d) :
    charFun (P.map I_T) z = Complex.exp (∫ s in Ioo 0 T, finVarInfDivCgf ν' γ' (f s • z)) := by
  have hP := hY.isProbabilityMeasure
  have hcf_tend := (hI.tendstoInMeasure_stochRiemannSum.tendstoInDistribution
    fun n ↦ (measurable_stochRiemannSum hY f hT n).aemeasurable).tendsto_charFun z
  have hcf_srs (n : ℕ) : charFun (P.map (stochRiemannSum Y f T n)) z =
      Complex.exp (∑ j : Fin (n + 1), (((T - 0) / (n + 1 : ℝ) : ℝ) : ℂ) *
        finVarInfDivCgf ν' γ' (f (0 + (T - 0) * ((j : ℕ) : ℝ) / (n + 1 : ℝ)) • z)) := by
    rw [stochRiemannSum_eq_uniform,
      charFun_taggedStochRiemannSum hY hν' hY1 (uniformPart_mono hT n) (by simp [uniformPart]) _ z]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [uniformPart, Fin.val_succ, Fin.val_castSucc, sub_zero, zero_add]
    congr 2; push_cast; ring
  have hexp_tend : Tendsto (fun n ↦ charFun (P.map (stochRiemannSum Y f T n)) z) atTop
      (𝓝 (Complex.exp (∫ s in (0 : ℝ)..T, finVarInfDivCgf ν' γ' (f s • z)))) := by
    simp_rw [hcf_srs]; exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_riemannSum_intervalIntegral hT
        ((continuous_finVarInfDivCgf hν' γ').comp_continuousOn (hf.smul continuousOn_const)))
  rw [tendsto_nhds_unique hcf_tend hexp_tend, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo]

/-- Characteristic function of the stochastic-integral increment $I_T - I_S$ for `0 ≤ S ≤ T`. -/
theorem charFun_hasStochIntegralOn_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (hf : ContinuousOn f (Icc 0 T))
    {I_S I_T : Ω → Vec d} (hIS : HasStochIntegralOn P Y f S I_S)
    (hIT : HasStochIntegralOn P Y f T I_T) (z : Vec d) :
    charFun (P.map (fun ω ↦ I_T ω - I_S ω)) z =
      Complex.exp (∫ s in S..T, finVarInfDivCgf ν' γ' (f s • z)) := by
  have hP := hY.isProbabilityMeasure
  let t (k : ℕ) (j : Fin ((k + 1) + (k + 1) + 1)) : ℝ :=
    S * ((min j.1 (k + 1) : ℕ) : ℝ) / (k + 1 : ℝ) +
      (T - S) * ((j.1 - (k + 1) : ℕ) : ℝ) / (k + 1 : ℝ)
  let ξ (k : ℕ) (i : Fin ((k + 1) + (k + 1))) : ℝ := t k i.castSucc
  have hTS : 0 ≤ T - S := sub_nonneg.mpr hST
  have ht_mono (k : ℕ) : Monotone (t k) := fun _ _ hij ↦ by
    dsimp only [t]; gcongr <;> exact Fin.le_def.mp hij
  have ht0 (k : ℕ) : t k 0 = 0 := by dsimp only [t]; simp
  have ht_last (k : ℕ) : t k (Fin.last ((k + 1) + (k + 1))) = T := by
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    dsimp only [t]; simp only [Fin.val_last]
    rw [min_eq_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; push_cast; field_simp [hk1]
    ring
  have ht_step (k : ℕ) (i : Fin ((k + 1) + (k + 1))) :
      t k i.succ - t k i.castSucc ≤ max S (T - S) / (k + 1 : ℝ) := by
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    dsimp only [t]; simp only [Fin.val_succ, Fin.val_castSucc]
    rcases Nat.lt_or_ge i.1 (k + 1) with hi | hi
    · rw [min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le,
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hi), Nat.sub_eq_zero_of_le hi.le]
      exact (by push_cast; ring : _ = S / (k + 1 : ℝ)).le.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hk1.le)
    · rw [min_eq_right (hi.trans (Nat.le_succ _)), min_eq_right hi, Nat.succ_sub hi]
      exact (by push_cast; ring : _ = (T - S) / (k + 1 : ℝ)).le.trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hk1.le)
  have hIT_tend := hIT.tendstoInMeasure_of_mesh ht_mono ht0 ht_last ht_step
    (fun k i ↦ ⟨le_rfl, ht_mono k (Fin.castSucc_le_succ i)⟩)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hcf_tend := ((tendstoInMeasure_sub hIT_tend
    hIS.tendstoInMeasure_stochRiemannSum).tendstoInDistribution fun k ↦
      ((measurable_taggedStochRiemannSum hY f (ht_mono k) (ht0 k ▸ le_rfl) (ξ k)).sub
        (measurable_stochRiemannSum hY f hS k)).aemeasurable).tendsto_charFun z
  have hcf_rem (k : ℕ) : charFun (P.map (fun ω ↦
      taggedStochRiemannSum Y f (t k) (ξ k) ω - stochRiemannSum Y f S k ω)) z =
      Complex.exp (∑ j : Fin (k + 1), (((T - S) / (k + 1 : ℝ) : ℝ) : ℂ) *
        finVarInfDivCgf ν' γ' (f (S + (T - S) * ((j : ℕ) : ℝ) / (k + 1 : ℝ)) • z)) := by
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    let grid (j : Fin (k + 2)) : ℝ := S + (T - S) * (j.1 : ℝ) / (k + 1 : ℝ)
    have h_nat (r : ℕ) (_ : r ≤ k + 1) :
        t k ⟨k + 1 + r, by omega⟩ = S + (T - S) * (r : ℝ) / (k + 1 : ℝ) := by
      dsimp only [t]; rw [min_eq_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; push_cast
      rw [mul_div_cancel_right₀ S hk1]
    have hrem : (fun ω ↦ taggedStochRiemannSum Y f (t k) (ξ k) ω - stochRiemannSum Y f S k ω) =
        fun ω ↦ ∑ j : Fin (k + 1), f (S + (T - S) * ((j : ℕ) : ℝ) / (k + 1 : ℝ)) •
          (Y (grid j.succ) ω - Y (grid j.castSucc) ω) := by
      funext ω; rw [taggedStochRiemannSum_apply, Fin.sum_univ_add]
      have hfirst : ∑ j : Fin (k + 1), f (ξ k (j.castAdd (k + 1))) •
          (Y (t k (j.castAdd (k + 1)).succ) ω - Y (t k (j.castAdd (k + 1)).castSucc) ω) =
          stochRiemannSum Y f S k ω := by
        rw [stochRiemannSum_apply, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; have hj := j.isLt
        dsimp only [ξ, t]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd]
        rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le,
          Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hj), Nat.sub_eq_zero_of_le hj.le]
        simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.succ_eq_add_one,
          Nat.cast_add, Nat.cast_one]
      rw [hfirst, add_sub_cancel_left]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [ξ]
      rw [show (j.natAdd (k + 1)).castSucc = ⟨k + 1 + j.1, by omega⟩ from
          Fin.ext (by simp [Fin.val_castSucc]; omega),
        show (j.natAdd (k + 1)).succ = ⟨k + 1 + (j.1 + 1), by omega⟩ from
          Fin.ext (by simp [Fin.val_succ]; omega),
        h_nat j.1 j.isLt.le, h_nat (j.1 + 1) j.isLt]
      simp [grid, Fin.val_castSucc, Fin.val_succ]
    rw [hrem, charFun_taggedStochRiemannSum_coeffs hY hν' hY1
      (fun _ _ hab ↦ by dsimp only [grid]; gcongr; exact_mod_cast hab)
      (by simpa [grid] using hS) _ z]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show grid j.succ - grid j.castSucc = (T - S) / (k + 1 : ℝ) by
        dsimp only [grid]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring]
  have hexp_tend : Tendsto (fun k ↦ charFun (P.map (fun ω ↦
      taggedStochRiemannSum Y f (t k) (ξ k) ω - stochRiemannSum Y f S k ω)) z) atTop
      (𝓝 (Complex.exp (∫ s in S..T, finVarInfDivCgf ν' γ' (f s • z)))) := by
    simp_rw [hcf_rem]; exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_riemannSum_intervalIntegral hST
        ((continuous_finVarInfDivCgf hν' γ').comp_continuousOn
          ((hf.mono (Icc_subset_Icc_left hS)).smul continuousOn_const)))
  exact tendsto_nhds_unique hcf_tend hexp_tend

/-- Standard Lévy–Khintchine integrand bound `‖exp (i⟪z, x⟫) - 1‖ ≤ 2 (1 + ‖z‖) min 1 ‖x‖`. -/
theorem norm_cexp_inner_sub_one_le {d : ℕ} (z x : Vec d) :
    ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (1 + ‖z‖) * min 1 ‖x‖ := by
  have hnorm1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp, show ((⟪z, x⟫ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]
  have h1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hnorm1, norm_one]; norm_num)
  have h2 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖z‖ * ‖x‖) := by
    rcases le_total |⟪z, x⟫| 1 with hle | hge
    · exact (Complex.norm_exp_sub_one_le (by simpa [Complex.norm_real] using hle)).trans
        (by simpa [Complex.norm_real] using
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z x) zero_le_two)
    · exact h1.trans (by linarith [abs_real_inner_le_norm z x])
  rcases le_total 1 ‖x‖ with hx | hx
  · rw [min_eq_left hx]; exact h1.trans (by nlinarith [norm_nonneg z])
  · rw [min_eq_right hx]; exact h2.trans (by nlinarith [norm_nonneg z, norm_nonneg x])

private lemma norm_finVarInfDivCgf_smul_le {d : ℕ} {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') (γ' z : Vec d) (c : ℝ) :
    ‖finVarInfDivCgf ν' γ' (c • z)‖ ≤
      2 * (1 + ‖z‖) * (|c| * ‖γ'‖ + (∫⁻ x, ENNReal.ofReal (min 1 (|c| * ‖x‖)) ∂ν').toReal) := by
  have hpt (x : Vec d) :
      ‖Complex.exp ((⟪c • z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (1 + ‖z‖) * min 1 (|c| * ‖x‖) := by
    have heq : ⟪c • z, x⟫ = ⟪z, c • x⟫ := by rw [real_inner_smul_left, real_inner_smul_right]
    simpa only [heq, norm_smul, Real.norm_eq_abs] using norm_cexp_inner_sub_one_le z (c • x)
  have hmin_int := integrable_min_one_mul_norm hν' c
  have hint_exp : Integrable (fun x : Vec d ↦ Complex.exp ((⟪c • z, x⟫ : ℂ) * Complex.I) - 1) ν' :=
    (hmin_int.const_mul (2 * (1 + ‖z‖))).mono'
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)).mul continuous_const)).sub
          continuous_const).aestronglyMeasurable (.of_forall hpt)
  have hnn : ∀ x : Vec d, 0 ≤ min 1 (|c| * ‖x‖) := fun _ ↦ by positivity
  rw [finVarInfDivCgf_def, ← ofReal_integral_eq_lintegral_ofReal hmin_int (.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]
  have hd : ‖(⟪γ', c • z⟫ : ℂ) * Complex.I‖ ≤ 2 * (1 + ‖z‖) * (|c| * ‖γ'‖) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, real_inner_smul_right,
      Real.norm_eq_abs, abs_mul]
    calc |c| * |⟪γ', z⟫| ≤ |c| * (‖γ'‖ * ‖z‖) := by gcongr; exact abs_real_inner_le_norm γ' z
      _ = ‖z‖ * (|c| * ‖γ'‖) := by ring
      _ ≤ (2 * (1 + ‖z‖)) * (|c| * ‖γ'‖) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg z]) (by positivity)
  have hi : ‖∫ x, (Complex.exp ((⟪c • z, x⟫ : ℂ) * Complex.I) - 1) ∂ν'‖ ≤
      2 * (1 + ‖z‖) * ∫ x, min 1 (|c| * ‖x‖) ∂ν' := (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_exp.norm (hmin_int.const_mul _) hpt).trans_eq (integral_const_mul _ _))
  exact (norm_add_le _ _).trans ((add_le_add hd hi).trans_eq (by ring))

/-- Integrability of $s \mapsto C_{Y_1}(f(s)z)$ on $(0, \infty)$ under `IsAbsolutelyDefinable`. -/
theorem integrableOn_finVarInfDivCgf_of_isAbsolutelyDefinable {d : ℕ} {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') (γ' : Vec d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_abs : IsAbsolutelyDefinable f ν' γ') (z : Vec d) :
    IntegrableOn (fun s ↦ finVarInfDivCgf ν' γ' (f s • z)) (Ioi 0) volume := by
  refine ⟨((continuous_finVarInfDivCgf hν' γ').comp_continuousOn
      ((hf_cont.mono Ioi_subset_Ici_self).smul continuousOn_const)).aestronglyMeasurable
        measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ s in Ioi (0 : ℝ), ‖finVarInfDivCgf ν' γ' (f s • z)‖ₑ ∂volume
      ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * (1 + ‖z‖)) * (ENNReal.ofReal (|f s| * ‖γ'‖) +
          ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν') ∂volume := lintegral_mono fun s ↦ by
        have hfin := (integrable_min_one_mul_norm hν' (f s)).hasFiniteIntegral
        rw [HasFiniteIntegral] at hfin
        have hnn : ∀ x : Vec d, 0 ≤ min 1 (|f s| * ‖x‖) := fun _ ↦ by positivity
        have hlt_inner : ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν' < ∞ := by
          simpa only [Real.eNorm_eq_ofReal (hnn _)] using hfin
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (norm_finVarInfDivCgf_smul_le hν' γ' z (f s))).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hlt_inner.ne]
    _ = ENNReal.ofReal (2 * (1 + ‖z‖)) * ∫⁻ s in Ioi (0 : ℝ), (ENNReal.ofReal (|f s| * ‖γ'‖) +
          ∫⁻ x, ENNReal.ofReal (min 1 (|f s| * ‖x‖)) ∂ν') ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_abs

/-- Existence of Sato's improper stochastic integral (Sato 2006, Corollary 2.3). -/
theorem exists_hasImproperStochIntegral_of_isAbsolutelyDefinable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → Vec d}
    (hY : ProbabilityTheory.IsLevyProcess P Y) {ν' : Measure (Vec d)}
    (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_abs : IsAbsolutelyDefinable f ν' γ') :
    ∃ I : Ω → Vec d, HasImproperStochIntegral P Y f I := by
  have hP := hY.isProbabilityMeasure
  have hI_spec (T : ℝ) (hT : 0 ≤ T) : ∃ I_T : Ω → Vec d, HasStochIntegralOn P Y f T I_T :=
    exists_hasStochIntegralOn_of_continuousOn hY hν' hY1 hT (hf_cont.mono Icc_subset_Ici_self)
  let I_T (T : ℝ) : Ω → Vec d := if hT : 0 ≤ T then (hI_spec T hT).choose else 0
  have hI_T (T : ℝ) (hT : 0 ≤ T) : HasStochIntegralOn P Y f T (I_T T) := by
    dsimp only [I_T]; split_ifs; exact (hI_spec T hT).choose_spec
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ S ≥ M, ∀ T ≥ M, P.real {ω | ε ≤ ‖I_T S ω - I_T T ω‖} ≤ δ := by
    intro ε hε δ hδ; by_contra hnot; push Not at hnot
    let S (k : ℕ) := (hnot k (Nat.cast_nonneg k)).choose
    let T (k : ℕ) := ((hnot k (Nat.cast_nonneg k)).choose_spec.2).choose
    have hS_ge (k : ℕ) : (k : ℝ) ≤ S k := (hnot k (Nat.cast_nonneg k)).choose_spec.1
    have hT_ge (k : ℕ) : (k : ℝ) ≤ T k := ((hnot k (Nat.cast_nonneg k)).choose_spec.2).choose_spec.1
    let a (k : ℕ) := min (S k) (T k); let b (k : ℕ) := max (S k) (T k)
    have ha0 (k : ℕ) : 0 ≤ a k :=
      le_min ((Nat.cast_nonneg k).trans (hS_ge k)) ((Nat.cast_nonneg k).trans (hT_ge k))
    have hb0 (k : ℕ) : 0 ≤ b k := (ha0 k).trans (inf_le_sup (a := S k) (b := T k))
    have hW_tend := tendstoInMeasure_zero_of_tendsto_charFun_one
      (W := fun k ω ↦ I_T (b k) ω - I_T (a k) ω)
      (fun k ↦ (hI_T (b k) (hb0 k)).2.1.sub (hI_T (a k) (ha0 k)).2.1) fun z ↦ by
      have hint_z := integrableOn_finVarInfDivCgf_of_isAbsolutelyDefinable hν' γ' hf_cont hf_abs z
      have hcf_eq (k : ℕ) : charFun (P.map (fun ω ↦ I_T (b k) ω - I_T (a k) ω)) z =
          Complex.exp ((∫ s in (0 : ℝ)..(b k), finVarInfDivCgf ν' γ' (f s • z)) -
            ∫ s in (0 : ℝ)..(a k), finVarInfDivCgf ν' γ' (f s • z)) := by
        have hcont_c : ContinuousOn (fun s ↦ finVarInfDivCgf ν' γ' (f s • z)) (Icc 0 (b k)) :=
          (continuous_finVarInfDivCgf hν' γ').comp_continuousOn
            ((hf_cont.mono Icc_subset_Ici_self).smul continuousOn_const)
        rw [charFun_hasStochIntegralOn_sub hY hν' hY1 (ha0 k) (inf_le_sup (a := S k) (b := T k))
          (hf_cont.mono Icc_subset_Ici_self) (hI_T (a k) (ha0 k)) (hI_T (b k) (hb0 k)) z,
          ← eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
            ((hcont_c.mono (Icc_subset_Icc_right
              (inf_le_sup (a := S k) (b := T k)))).intervalIntegrable_of_Icc (ha0 k))
            ((hcont_c.mono (Icc_subset_Icc_left (ha0 k))).intervalIntegrable_of_Icc
              (inf_le_sup (a := S k) (b := T k))))]
      simp_rw [hcf_eq]; rw [← Complex.exp_zero]; refine (Complex.continuous_exp.tendsto 0).comp ?_
      have hia := intervalIntegral_tendsto_integral_Ioi 0 hint_z
        (tendsto_atTop_mono (fun k ↦ le_min (hS_ge k) (hT_ge k)) tendsto_natCast_atTop_atTop)
      have hib := intervalIntegral_tendsto_integral_Ioi 0 hint_z (tendsto_atTop_mono
        (fun k ↦ (hS_ge k).trans (le_max_left _ (T k))) tendsto_natCast_atTop_atTop)
      simpa only [sub_self] using hib.sub hia
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((tendstoInMeasure_iff_measureReal_norm.mp hW_tend) ε hε) δ hδ
    have hlt := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    have heq_norm : {ω | ε ≤ ‖I_T (b K) ω - I_T (a K) ω - (0 : Ω → Vec d) ω‖} =
        {ω | ε ≤ ‖I_T (S K) ω - I_T (T K) ω‖} := by
      ext ω; simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, a, b]
      rcases le_total (S K) (T K) with hst | hts
      · rw [min_eq_left hst, max_eq_right hst, norm_sub_rev]
      · rw [min_eq_right hts, max_eq_left hts]
    change P.real {ω | ε ≤ ‖I_T (b K) ω - I_T (a K) ω - (0 : Ω → Vec d) ω‖} < δ at hlt
    rw [heq_norm] at hlt; linarith [((hnot K (Nat.cast_nonneg K)).choose_spec.2).choose_spec.2]
  obtain ⟨I, hI_meas, htend⟩ :=
    exists_tendstoInMeasure_atTop_of_cauchy (fun T hT ↦ (hI_T T hT).2.1) hcauchy
  exact ⟨I, hI_meas, I_T, hI_T, htend⟩

/-- Characteristic function of Sato's improper stochastic integral
(Sato 2006, Prop. 2.2 & Cor. 2.3). -/
theorem charFun_hasImproperStochIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → Vec d} (hY : ProbabilityTheory.IsLevyProcess P Y)
    {ν' : Measure (Vec d)} (hν' : HasFiniteVarLevyMeasure ν') {γ' : Vec d}
    (hY1 : ProbabilityTheory.HasLaw (Y 1) (finVarInfDivDist ν' hν' γ') P)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_abs : IsAbsolutelyDefinable f ν' γ')
    {I : Ω → Vec d} (hI : HasImproperStochIntegral P Y f I) (z : Vec d) :
    charFun (P.map I) z = Complex.exp (∫ s in Ioi 0, finVarInfDivCgf ν' γ' (f s • z)) := by
  have hP := hY.isProbabilityMeasure
  obtain ⟨_, I_T, hI_T, htend⟩ := hasImproperStochIntegral_iff.mp hI
  have htend_nat : TendstoInMeasure P (fun n : ℕ ↦ I_T n) atTop I := by
    rw [tendstoInMeasure_iff_measureReal_norm] at htend ⊢
    exact fun ε hε ↦ (htend ε hε).comp tendsto_natCast_atTop_atTop
  have hcf_tend := (htend_nat.tendstoInDistribution
    (fun n ↦ (hI_T n (Nat.cast_nonneg n)).2.1)).tendsto_charFun z
  have hcf_eq (n : ℕ) : charFun (P.map (I_T (n : ℝ))) z =
      Complex.exp (∫ s in (0 : ℝ)..(n : ℝ), finVarInfDivCgf ν' γ' (f s • z)) := by
    rw [charFun_hasStochIntegralOn hY hν' hY1 (Nat.cast_nonneg n)
      (hf_cont.mono Icc_subset_Ici_self) (hI_T n (Nat.cast_nonneg n)) z,
      intervalIntegral.integral_of_le (Nat.cast_nonneg n), integral_Ioc_eq_integral_Ioo]
  have hexp_tend : Tendsto (fun n : ℕ ↦ charFun (P.map (I_T (n : ℝ))) z) atTop
      (𝓝 (Complex.exp (∫ s in Ioi 0, finVarInfDivCgf ν' γ' (f s • z)))) := by
    simp_rw [hcf_eq]
    exact (Complex.continuous_exp.tendsto _).comp (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_finVarInfDivCgf_of_isAbsolutelyDefinable hν' γ' hf_cont hf_abs z)
      tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique hcf_tend hexp_tend

end

end Papers.arxiv_2305_18634

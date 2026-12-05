module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.ConicalDiscontinuous

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Left-Cell Profile and Piecewise Regularity for $\sigma = 0$ Conical Counterexamples

Develops the left-cell stream-function profile
$$y_-(\xi) = -(\phi(\xi) - \phi(-1)\xi^2)$$
on $(-1, 0)$ together with piecewise $BV \cap L^\infty$, local integrability, energy-bracket, and
one-sided limit lemmas shared by the $\sigma = 0$ counterexamples to the unexcluded equatorial
case of Theorem 2 in `ConicalZeroJumpCounterexample.lean`.

## Main declarations

* `conicalZeroLeftProfile`: $y_-(\xi) = -(\phi(\xi) - \phi(-1)\xi^2)$, strictly concave on
  $\mathbb{R}$ and strictly positive on $(-1, 0)$ with $y_-(-1) = y_-(0) = 0$ and $y_-'(0) = -1$.
* `integrableOn_deriv_sqrt_two_conicalZeroLeftProfile`: global $L^1((-1, 0))$ integrability of
  $(\sqrt{2 y_-})'$.
* `stepSwirl_props`, `piecewisePressure_bv_memLp`: $BV \cap L^\infty$ regularity and one-sided
  limits for piecewise swirl and pressure profiles across $\sigma = 0$.
* `isSelfSimilarEulerODEAt_leftCell`, `exists_limits_piecewise_deriv_half_sq`: ODE verification on
  $(-1, 0)$ and existence of one-sided derivative limits across $\sigma = 0$.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 4.2,
  Theorem 2 (lines 333–339).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2: necessity of $\sigma \neq 0$ in Theorem 2
when $\xi_0 < 0$).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Piecewise-at-zero continuity and integrability utilities -/

/-- Evaluation of a piecewise expression `if x < 0 then a else b` for `x < 0`. -/
theorem ite_lt_zero_of_neg {a b x : ℝ} (hx : x < 0) :
    (if x < 0 then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of a piecewise expression `if x < 0 then a else b` for `0 ≤ x`. -/
theorem ite_lt_zero_of_nonneg {a b x : ℝ} (hx : 0 ≤ x) :
    (if x < 0 then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hx h).elim

/-- Continuity of a piecewise function glued continuously at `0`. -/
theorem continuous_if_lt_zero {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h0 : f 0 = g 0) :
    Continuous (fun x : ℝ ↦ if x < 0 then f x else g x) := by
  have hL : ContinuousOn (fun x : ℝ ↦ if x < 0 then f x else g x) (Iic 0) :=
    hf.continuousOn.congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · rw [ite_lt_zero_of_nonneg le_rfl, h0]
      · exact ite_lt_zero_of_neg hlt
  have hR : ContinuousOn (fun x : ℝ ↦ if x < 0 then f x else g x) (Ici 0) :=
    hg.continuousOn.congr fun x hx ↦ ite_lt_zero_of_nonneg hx
  have hunion : ContinuousOn (fun x : ℝ ↦ if x < 0 then f x else g x) (Iic 0 ∪ Ici 0) :=
    hL.union_of_isClosed hR isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at hunion

/-- Local integrability on `(a, ∞)` from integrability on every bounded open interval `(a, b)`. -/
theorem locallyIntegrableOn_Ioi_of_integrableOn_Ioo {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ b : ℝ, a < b → IntegrableOn f (Ioo a b) volume) :
    LocallyIntegrableOn f (Ioi a) volume := fun x hx ↦
  ⟨Ioo a (x + 1), mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hx, by linarith⟩),
    h (x + 1) (by linarith [mem_Ioi.1 hx])⟩

/-- Splitting integrability on `(-1, b)` (`b > 0`) across the single point `0`. -/
theorem integrableOn_Ioo_split_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hL : IntegrableOn f (Ioo (-1) 0) volume) (hR : IntegrableOn f (Ioo 0 b) volume) :
    IntegrableOn f (Ioo (-1) b) volume := by
  have hsub : Ioo (-1 : ℝ) b =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 b := by
    have hdiff : Ioo (-1 : ℝ) b \ (Ioo (-1 : ℝ) 0 ∪ Ioo 0 b) = {0} := by
      ext s; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Or.inl ⟨h1, hlt⟩)
        · exact hnot (Or.inr ⟨hgt, h2⟩)
      · rintro rfl; exact ⟨⟨by norm_num, hb⟩, by simp⟩
    have hinc : Ioo (-1 : ℝ) 0 ∪ Ioo 0 b ⊆ Ioo (-1 : ℝ) b := by
      rintro s (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hb⟩
      · exact ⟨by linarith, h2⟩
    exact (ae_eq_set.2 ⟨by rw [hdiff]; simp, by rw [Set.sdiff_eq_empty.2 hinc]; simp⟩)
  exact (hL.union hR).congr_set_ae hsub

/-! ### 2. Left-cell stream-function profile $y_-(\xi) = -(\phi(\xi) - \phi(-1)\xi^2)$ -/

/-- The left-cell profile $y_-(\xi) = -(\phi(\xi) - \phi(-1)\xi^2) = -J_{\mathrm{con}}(-1, 0; \xi)$
used to construct sharp single-point discontinuous weak solutions at $\sigma = 0$ on
$(-1, \infty)$. -/
def conicalZeroLeftProfile (ξ : ℝ) : ℝ := -(eulerPhi ξ - eulerPhi (-1) * ξ ^ 2)

@[simp, grind =]
theorem conicalZeroLeftProfile_apply (ξ : ℝ) :
    conicalZeroLeftProfile ξ = -(eulerPhi ξ - eulerPhi (-1) * ξ ^ 2) := by rfl

/-- Exact value $\phi(-1) = -\sqrt{2} - 1$. -/
theorem eulerPhi_neg_one : eulerPhi (-1) = -Real.sqrt 2 - 1 := by
  rw [eulerPhi_apply]
  have h : (1 : ℝ) + (-1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h]; ring

theorem conicalZeroLeftProfile_neg_one : conicalZeroLeftProfile (-1) = 0 := by
  simp [conicalZeroLeftProfile_apply]

theorem conicalZeroLeftProfile_zero : conicalZeroLeftProfile 0 = 0 := by
  simp [conicalZeroLeftProfile_apply]

theorem conicalZeroLeftProfile_eq_neg_conicalAuxJ (ξ : ℝ) :
    conicalZeroLeftProfile ξ = -conicalAuxJ (-1) 0 ξ := by
  rw [conicalZeroLeftProfile_apply, conicalAuxJ_apply, eulerPhi_zero]
  have h : (-1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 1 := by norm_num
  rw [h]; ring

theorem hasDerivAt_conicalZeroLeftProfile (ξ : ℝ) :
    HasDerivAt conicalZeroLeftProfile (-(deriv eulerPhi ξ - 2 * eulerPhi (-1) * ξ)) ξ := by
  have hsq : HasDerivAt (fun s : ℝ ↦ eulerPhi (-1) * s ^ 2) (2 * eulerPhi (-1) * ξ) ξ := by
    have h1 := ((hasDerivAt_id ξ).pow 2).const_mul (eulerPhi (-1))
    refine h1.congr_deriv ?_; simp; ring
  have heq : conicalZeroLeftProfile = fun s ↦ -(eulerPhi s - eulerPhi (-1) * s ^ 2) :=
    funext conicalZeroLeftProfile_apply
  rw [heq]
  exact ((differentiable_eulerPhi ξ).hasDerivAt.fun_sub hsq).neg

theorem differentiable_conicalZeroLeftProfile : Differentiable ℝ conicalZeroLeftProfile :=
  fun ξ ↦ (hasDerivAt_conicalZeroLeftProfile ξ).differentiableAt

theorem deriv_conicalZeroLeftProfile (ξ : ℝ) :
    deriv conicalZeroLeftProfile ξ = -(deriv eulerPhi ξ - 2 * eulerPhi (-1) * ξ) :=
  (hasDerivAt_conicalZeroLeftProfile ξ).deriv

theorem deriv_conicalZeroLeftProfile_zero : deriv conicalZeroLeftProfile 0 = -1 := by
  simp [deriv_conicalZeroLeftProfile]

private theorem deriv_conicalZeroLeftProfile_neg_one_pos :
    0 < deriv conicalZeroLeftProfile (-1) := by
  rw [deriv_conicalZeroLeftProfile, deriv_eulerPhi_eq_sq_div, eulerPhi_neg_one]
  have h1 : (1 : ℝ) + (-1 : ℝ) ^ 2 = 2 := by norm_num
  rw [h1]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have heq : -((Real.sqrt 2 - -1) ^ 2 / Real.sqrt 2 - 2 * (-Real.sqrt 2 - 1) * -1) =
      1 / Real.sqrt 2 := by field_simp [hspos.ne']; nlinarith [hsq]
  rw [heq]; positivity

theorem hasDerivAt_deriv_conicalZeroLeftProfile (ξ : ℝ) :
    HasDerivAt (deriv conicalZeroLeftProfile)
      (-(deriv (deriv eulerPhi) ξ - 2 * eulerPhi (-1))) ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * eulerPhi (-1) * s) (2 * eulerPhi (-1)) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (2 * eulerPhi (-1))
  exact ((differentiable_deriv_eulerPhi ξ).hasDerivAt.fun_sub h1).neg.congr_of_eventuallyEq
    (Eventually.of_forall deriv_conicalZeroLeftProfile)

theorem continuous_deriv_conicalZeroLeftProfile : Continuous (deriv conicalZeroLeftProfile) :=
  continuous_iff_continuousAt.2 fun ξ ↦ (hasDerivAt_deriv_conicalZeroLeftProfile ξ).continuousAt

theorem deriv2_conicalZeroLeftProfile (ξ : ℝ) :
    deriv (deriv conicalZeroLeftProfile) ξ =
      -(deriv (deriv eulerPhi) ξ - 2 * eulerPhi (-1)) :=
  (hasDerivAt_deriv_conicalZeroLeftProfile ξ).deriv

/-- Strict global concavity $y_-''(\xi) < 0$ for all $\xi \in \mathbb{R}$. -/
theorem deriv2_conicalZeroLeftProfile_neg (ξ : ℝ) :
    deriv (deriv conicalZeroLeftProfile) ξ < 0 := by
  rw [deriv2_conicalZeroLeftProfile, deriv2_eulerPhi, eulerPhi_neg_one]
  have hr_pos : 0 < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr3_pos : 0 < Real.sqrt (1 + ξ ^ 2) ^ 3 := pow_pos hr_pos 3
  have hr2 : Real.sqrt (1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbd_sq : (3 * ξ + 2 * ξ ^ 3) ^ 2 < (2 * Real.sqrt 2 * Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2 := by
    have hr6 : (Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2 = (1 + ξ ^ 2) ^ 3 := by
      calc (Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 + ξ ^ 2) ^ 2) ^ 3 := by ring
        _ = (1 + ξ ^ 2) ^ 3 := by rw [hr2]
    have hlhs : (2 * Real.sqrt 2 * Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2 = 8 * (1 + ξ ^ 2) ^ 3 := by
      calc (2 * Real.sqrt 2 * Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2
          = 4 * Real.sqrt 2 ^ 2 * (Real.sqrt (1 + ξ ^ 2) ^ 3) ^ 2 := by ring
        _ = 8 * (1 + ξ ^ 2) ^ 3 := by rw [hsq2, hr6]; ring
    rw [hlhs]
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hlt : -(2 * Real.sqrt 2 * Real.sqrt (1 + ξ ^ 2) ^ 3) < 3 * ξ + 2 * ξ ^ 3 :=
    (abs_lt_of_sq_lt_sq' (by nlinarith) (by positivity)).1
  have hdiv : -(2 * Real.sqrt 2) < (3 * ξ + 2 * ξ ^ 3) / Real.sqrt (1 + ξ ^ 2) ^ 3 := by
    rw [lt_div_iff₀ hr3_pos]; linarith
  linarith

/-- Strict positivity $y_-(\xi) > 0$ on $(-1, 0)$. -/
theorem conicalZeroLeftProfile_pos {ξ : ℝ} (hξ : ξ ∈ Ioo (-1) 0) :
    0 < conicalZeroLeftProfile ξ :=
  pos_of_eq_zero_of_strictAnti_deriv differentiable_conicalZeroLeftProfile
    (strictAnti_of_deriv_neg deriv2_conicalZeroLeftProfile_neg)
    conicalZeroLeftProfile_neg_one conicalZeroLeftProfile_zero hξ

private theorem exists_critical_conicalZeroLeftProfile :
    ∃ c ∈ Ioo (-1) 0, (∀ ξ ∈ Ioo (-1) c, 0 < deriv conicalZeroLeftProfile ξ) ∧
      (∀ ξ ∈ Ioo c 0, deriv conicalZeroLeftProfile ξ < 0) := by
  have hanti : StrictAnti (deriv conicalZeroLeftProfile) :=
    strictAnti_of_deriv_neg deriv2_conicalZeroLeftProfile_neg
  have h0_mem :
      (0 : ℝ) ∈ Ioo (deriv conicalZeroLeftProfile 0) (deriv conicalZeroLeftProfile (-1)) :=
    ⟨by rw [deriv_conicalZeroLeftProfile_zero]; norm_num,
      deriv_conicalZeroLeftProfile_neg_one_pos⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    continuous_deriv_conicalZeroLeftProfile.continuousOn h0_mem
  exact ⟨c, hc, fun ξ hξ ↦ by rw [← hc0]; exact hanti hξ.2,
    fun ξ hξ ↦ by rw [← hc0]; exact hanti hξ.1⟩

/-- Energy identity for $y_-(\xi)$ and its associated pressure
$P_-(\xi) = C_1 - 2 y_-(\xi) + \xi y_-'(\xi)$. -/
theorem conicalZeroLeftProfile_energy_identity (C₁ ξ : ℝ) :
    conicalZeroLeftProfile ξ +
        (1 + ξ ^ 2) * (C₁ - 2 * conicalZeroLeftProfile ξ + ξ * deriv conicalZeroLeftProfile ξ) =
      C₁ + (C₁ - Real.sqrt 2) * ξ ^ 2 := by
  rw [conicalZeroLeftProfile_apply, deriv_conicalZeroLeftProfile]
  linear_combination -eulerPhi_ode_identity ξ + ξ ^ 2 * eulerPhi_neg_one

/-- Pointwise derivative of $\sqrt{2 y_-(\xi)}$ on $(-1, 0)$. -/
theorem hasDerivAt_sqrt_two_conicalZeroLeftProfile {ξ : ℝ} (hξ : ξ ∈ Ioo (-1) 0) :
    HasDerivAt (fun s ↦ Real.sqrt (2 * conicalZeroLeftProfile s))
      (deriv conicalZeroLeftProfile ξ / Real.sqrt (2 * conicalZeroLeftProfile ξ)) ξ := by
  have hpos : 2 * conicalZeroLeftProfile ξ ≠ 0 :=
    (mul_pos zero_lt_two (conicalZeroLeftProfile_pos hξ)).ne'
  have hsq : Real.sqrt (2 * conicalZeroLeftProfile ξ) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos zero_lt_two (conicalZeroLeftProfile_pos hξ))).ne'
  refine (HasDerivAt.sqrt ((hasDerivAt_conicalZeroLeftProfile ξ).const_mul 2) hpos).congr_deriv ?_
  rw [deriv_conicalZeroLeftProfile]; field_simp [hsq]

/-- Global $L^1((-1, 0))$ integrability of $(\sqrt{2 y_-})'$, proved by splitting at the unique
critical point of $y_-$ in $(-1, 0)$. -/
theorem integrableOn_deriv_sqrt_two_conicalZeroLeftProfile :
    IntegrableOn (deriv (fun s ↦ Real.sqrt (2 * conicalZeroLeftProfile s)))
      (Ioo (-1) 0) volume := by
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (2 * conicalZeroLeftProfile s)
  have hg_cont : Continuous g :=
    (continuous_const.mul differentiable_conicalZeroLeftProfile.continuous).sqrt
  obtain ⟨c, hc, hpos, hneg⟩ := exists_critical_conicalZeroLeftProfile
  have hL : IntegrableOn (deriv g) (Ioc (-1) c) volume := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg hg_cont.continuousOn
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h := hasDerivAt_sqrt_two_conicalZeroLeftProfile ⟨hx.1, hx.2.trans hc.2⟩
      rwa [← h.deriv] at h
    · rw [(hasDerivAt_sqrt_two_conicalZeroLeftProfile ⟨hx.1, hx.2.trans hc.2⟩).deriv]
      exact div_nonneg (hpos x hx).le (Real.sqrt_nonneg _)
  have hR : IntegrableOn (deriv g) (Ioc c 0) volume := by
    have hRneg : IntegrableOn (fun x ↦ -deriv g x) (Ioc c 0) volume := by
      refine intervalIntegral.integrableOn_deriv_of_nonneg hg_cont.neg.continuousOn
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have h := (hasDerivAt_sqrt_two_conicalZeroLeftProfile ⟨hc.1.trans hx.1, hx.2⟩).neg
        rwa [← (hasDerivAt_sqrt_two_conicalZeroLeftProfile ⟨hc.1.trans hx.1, hx.2⟩).deriv] at h
      · rw [(hasDerivAt_sqrt_two_conicalZeroLeftProfile ⟨hc.1.trans hx.1, hx.2⟩).deriv]
        exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (hneg x hx).le (Real.sqrt_nonneg _))
    simpa using hRneg.neg
  have hunion : IntegrableOn (deriv g) (Ioc (-1) 0) volume := by
    rw [← Ioc_union_Ioc_eq_Ioc hc.1.le hc.2.le]
    exact hL.union hR
  exact hunion.mono_set Ioo_subset_Ioc_self

private theorem continuous_deriv2_conicalZeroLeftProfile :
    Continuous (deriv (deriv conicalZeroLeftProfile)) := by
  have h1 : Continuous (deriv (deriv eulerPhi)) := by
    rw [show deriv (deriv eulerPhi) =
        fun s ↦ (3 * s + 2 * s ^ 3) / (Real.sqrt (1 + s ^ 2)) ^ 3 - 2 from
      funext deriv2_eulerPhi]
    exact (((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_pow 3))).div
      (((continuous_const.add (continuous_pow 2)).sqrt).pow 3)
      (fun s ↦ (pow_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + s ^ 2)) 3).ne')).sub
      continuous_const
  rw [show deriv (deriv conicalZeroLeftProfile) =
      fun s ↦ -(deriv (deriv eulerPhi) s - 2 * eulerPhi (-1)) from
    funext deriv2_conicalZeroLeftProfile]
  exact (h1.sub continuous_const).neg

/-! ### 3. Shared piecewise swirl, pressure, ODE, and one-sided limit lemmas -/

/-- $BV \cap L^\infty$ regularity, energy-source local integrability, and one-sided limits for a
piecewise-constant swirl $V(\xi) = v_-$ ($\xi < 0$), $v_+$ ($\xi \ge 0$). -/
theorem stepSwirl_props (vL vR : ℝ) :
    let V : ℝ → ℝ := fun ξ ↦ if ξ < 0 then vL else vR
    BoundedVariationOn V (Ioi (-1)) ∧
    MemLp V ⊤ (volume.restrict (Ioi (-1))) ∧
    LocallyIntegrableOn (fun ξ ↦ -ξ * (V ξ) ^ 2) (Ioi (-1)) volume ∧
    Function.rightLim V (-1) = vL ∧
    Function.leftLim V 0 = vL ∧
    Function.rightLim V 0 = vR := by
  intro V
  have hV_meas : Measurable V := measurable_const.ite measurableSet_Iio measurable_const
  have hV_bd : ∀ ξ : ℝ, |V ξ| ≤ max |vL| |vR| := fun ξ ↦ by
    dsimp [V]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hbv : BoundedVariationOn V (Ioi (-1)) := by
    rcases le_total vL vR with hle | hle
    · have hmono : MonotoneOn V (Ioi (-1)) := fun x _ y _ hxy ↦ by
        dsimp [V]; split_ifs <;> linarith
      exact hmono.boundedVariationOn (C := max |vL| |vR|) fun ξ _ ↦ hV_bd ξ
    · have hmono : MonotoneOn (-V) (Ioi (-1)) := fun x _ y _ hxy ↦ by
        simp only [Pi.neg_apply, neg_le_neg_iff]; dsimp [V]; split_ifs <;> linarith
      have hneg : BoundedVariationOn (-V) (Ioi (-1)) :=
        hmono.boundedVariationOn (C := max |vL| |vR|) fun ξ _ ↦ by
          simp only [Pi.neg_apply, abs_neg]; exact hV_bd ξ
      simpa [Function.comp_def] using (isometry_neg.lipschitzWith.lipschitzOnWith
        (s := univ)).comp_boundedVariationOn (mapsTo_univ _ _) hneg
  have hmem : MemLp V ⊤ (volume.restrict (Ioi (-1))) :=
    memLp_top_of_bound hV_meas.aestronglyMeasurable (max |vL| |vR|)
      (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hV_bd ξ)
  have hloc : LocallyIntegrableOn (fun ξ ↦ -ξ * (V ξ) ^ 2) (Ioi (-1)) volume := by
    refine locallyIntegrableOn_Ioi_of_integrableOn_Ioo fun b hb ↦ ?_
    have hm : AEStronglyMeasurable (fun ξ ↦ -ξ * (V ξ) ^ 2) (volume.restrict (Ioo (-1) b)) :=
      (continuous_id.neg.measurable.mul (hV_meas.pow_const 2)).aestronglyMeasurable
    let M : ℝ := max 1 |b| * (max |vL| |vR|) ^ 2
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (V ξ))]
    have hξbd : |ξ| ≤ max 1 |b| := by
      rw [abs_le]; exact ⟨by linarith [hξ.1, le_max_left (1 : ℝ) |b|],
        by linarith [hξ.2, le_abs_self b, le_max_right (1 : ℝ) |b|]⟩
    have hVsq : (V ξ) ^ 2 ≤ (max |vL| |vR|) ^ 2 := by
      have h := hV_bd ξ; rw [← sq_abs (V ξ)]; nlinarith [abs_nonneg (V ξ)]
    exact mul_le_mul hξbd hVsq (sq_nonneg _) (by positivity)
  have hR_neg1 : Function.rightLim V (-1) = vL := rightLim_eq_of_tendsto (tendsto_const_nhds.congr'
    (by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs _
      exact (ite_lt_zero_of_neg hs).symm))
  have hL_0 : Function.leftLim V 0 = vL := leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun s hs ↦ (ite_lt_zero_of_neg hs).symm))
  have hR_0 : Function.rightLim V 0 = vR := rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun s hs ↦ (ite_lt_zero_of_nonneg (le_of_lt hs)).symm))
  exact ⟨hbv, hmem, hloc, hR_neg1, hL_0, hR_0⟩

/-- $BV \cap L^\infty$ regularity on $(-1, \infty)$ for a pressure glued continuously at $0$ from
the left-cell profile $P_-(\xi) = C_1 - 2 y_-(\xi) + \xi y_-'(\xi)$ and a right profile $P_+$. -/
theorem piecewisePressure_bv_memLp (C₁ C_R : ℝ) {P_R : ℝ → ℝ}
    (hPR_0 : P_R 0 = C₁) (hPR_cont : Continuous P_R) (hPR_bv : BoundedVariationOn P_R (Ici 0))
    (hPR_bd : ∀ ξ ∈ Ici (0 : ℝ), |P_R ξ| ≤ C_R) :
    let P : ℝ → ℝ := fun ξ ↦ if ξ < 0 then
      C₁ - 2 * conicalZeroLeftProfile ξ + ξ * deriv conicalZeroLeftProfile ξ else P_R ξ
    BoundedVariationOn P (Ioi (-1)) ∧ MemLp P ⊤ (volume.restrict (Ioi (-1))) := by
  intro P
  let P_L : ℝ → ℝ := fun ξ ↦
    C₁ - 2 * conicalZeroLeftProfile ξ + ξ * deriv conicalZeroLeftProfile ξ
  have hPL_hasDeriv : ∀ ξ : ℝ,
      HasDerivAt P_L (-deriv conicalZeroLeftProfile ξ +
        ξ * deriv (deriv conicalZeroLeftProfile) ξ) ξ := fun ξ ↦ by
    have h1 := ((hasDerivAt_const ξ C₁).fun_sub
      ((hasDerivAt_conicalZeroLeftProfile ξ).const_mul 2)).fun_add
      ((hasDerivAt_id ξ).mul (hasDerivAt_deriv_conicalZeroLeftProfile ξ))
    refine h1.congr_deriv ?_
    dsimp; rw [deriv_conicalZeroLeftProfile, deriv2_conicalZeroLeftProfile]; ring
  have hPL_cont : Continuous P_L :=
    continuous_iff_continuousAt.2 fun ξ ↦ (hPL_hasDeriv ξ).continuousAt
  have hPL_bv : BoundedVariationOn P_L (Icc (-1) 0) := by
    have hd_cont : Continuous (fun ξ ↦
        -deriv conicalZeroLeftProfile ξ + ξ * deriv (deriv conicalZeroLeftProfile) ξ) :=
      continuous_deriv_conicalZeroLeftProfile.neg.add
        (continuous_id.mul continuous_deriv2_conicalZeroLeftProfile)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd_cont.continuousOn (s := Icc (-1) 0))
    have hLip : LipschitzOnWith ⟨max K 0, le_max_right K 0⟩ P_L (Icc (-1) 0) :=
      (convex_Icc (-1) 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun ξ _ ↦ (hPL_hasDeriv ξ).hasDerivWithinAt) fun ξ hξ ↦ (hK ξ hξ).trans (le_max_left K 0)
    simpa using hLip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc (-1) 0)
  have hP_eq_L : EqOn P P_L (Icc (-1) 0) := fun ξ hξ ↦ by
    dsimp [P, P_L]
    rcases eq_or_lt_of_le hξ.2 with rfl | hlt
    · rw [ite_lt_zero_of_nonneg le_rfl, hPR_0, conicalZeroLeftProfile_zero]; ring
    · exact ite_lt_zero_of_neg hlt
  have hP_eq_R : EqOn P P_R (Ici 0) := fun ξ hξ ↦ ite_lt_zero_of_nonneg hξ
  have hbv : BoundedVariationOn P (Ioi (-1)) := by
    have hL : BoundedVariationOn P (Icc (-1) 0) := by
      rw [BoundedVariationOn, eVariationOn.congr hP_eq_L]; exact hPL_bv
    have hR : BoundedVariationOn P (Ici 0) := by
      rw [BoundedVariationOn, eVariationOn.congr hP_eq_R]; exact hPR_bv
    have hunion : BoundedVariationOn P (Icc (-1) 0 ∪ Ici 0) := by
      rw [BoundedVariationOn, eVariationOn.union P (isGreatest_Icc (by norm_num)) isLeast_Ici]
      exact (ENNReal.add_lt_top.2 ⟨hL.lt_top, hR.lt_top⟩).ne
    refine hunion.mono fun ξ hξ ↦ ?_
    rcases le_or_gt ξ 0 with hle | hgt
    · exact Or.inl ⟨hξ.le, hle⟩
    · exact Or.inr hgt.le
  have hmem : MemLp P ⊤ (volume.restrict (Ioi (-1))) := by
    obtain ⟨C_L, hC_L⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hPL_cont.continuousOn (s := Icc (-1) 0))
    have hmeas : AEStronglyMeasurable P (volume.restrict (Ioi (-1))) :=
      (hPL_cont.measurable.ite measurableSet_Iio hPR_cont.measurable).aestronglyMeasurable
    refine memLp_top_of_bound hmeas (max C_L C_R) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rcases lt_or_ge ξ 0 with hlt | hge
    · rw [show P ξ = P_L ξ from ite_lt_zero_of_neg hlt]
      exact (hC_L ξ ⟨hξ.le, hlt.le⟩).trans (le_max_left C_L C_R)
    · rw [show P ξ = P_R ξ from ite_lt_zero_of_nonneg hge, Real.norm_eq_abs]
      exact (hPR_bd ξ hge).trans (le_max_right C_L C_R)
  exact ⟨hbv, hmem⟩

/-- Inverse identity between `conicalBoundaryPressure` and `conicalConstE0`. -/
theorem conicalBoundaryPressure_conicalConstE0 (ξ₀ V₀ P₀ : ℝ) :
    conicalBoundaryPressure ξ₀ (conicalConstE0 ξ₀ V₀ P₀) V₀ = P₀ := by
  have hr : Real.sqrt (1 + ξ₀ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have ha : Real.sqrt (1 + ξ₀ ^ 2) + ξ₀ ≠ 0 := (sqrt_one_add_sq_add_pos ξ₀).ne'
  rw [conicalBoundaryPressure_apply, conicalConstE0_apply]
  field_simp [hr, ha]
  ring

/-- The left-cell profile satisfies the stationary self-similar Euler ODE system
`\eqref{theta-eq}`–`\eqref{p-eq}` on $(-1, 0)$ whenever $C_1 = \sqrt{2} - V_-^2 / 2$. -/
theorem isSelfSimilarEulerODEAt_leftCell {θ V P : ℝ → ℝ} {V_minus C₁ ξ : ℝ}
    (hξ : ξ ∈ Ioo (-1) 0) (hC₁ : C₁ = Real.sqrt 2 - V_minus ^ 2 / 2)
    (hV : ∀ s ∈ Ioo (-1) 0, V s = V_minus)
    (hP : ∀ s ∈ Ioo (-1) 0,
      P s = C₁ - 2 * conicalZeroLeftProfile s + s * deriv conicalZeroLeftProfile s)
    (hsq : ∀ s ∈ Ioo (-1) 0, (θ s) ^ 2 / 2 = conicalZeroLeftProfile s) :
    IsSelfSimilarEulerODEAt θ V P ξ := by
  rw [isSelfSimilarEulerODEAt_iff]
  have hV_loc : V =ᶠ[𝓝 ξ] fun _ ↦ V_minus := Eventually.mono (isOpen_Ioo.mem_nhds hξ) hV
  have hM_loc : selfSimilarMomentumFlux θ P =ᶠ[𝓝 ξ] fun _ ↦ C₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with s hs
    have hloc : (fun r ↦ (θ r) ^ 2 / 2) =ᶠ[𝓝 s] conicalZeroLeftProfile :=
      Eventually.mono (isOpen_Ioo.mem_nhds hs) hsq
    have h2 : (θ s) ^ 2 = 2 * conicalZeroLeftProfile s := by linarith [hsq s hs]
    rw [selfSimilarMomentumFlux_apply, hP s hs, h2, hloc.deriv_eq]; ring
  have hE_loc : selfSimilarEnergyBracket θ P =ᶠ[𝓝 ξ] fun s ↦ C₁ - V_minus ^ 2 / 2 * s ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with s hs
    rw [selfSimilarEnergyBracket_apply, hsq s hs, hP s hs,
      conicalZeroLeftProfile_energy_identity C₁ s, hC₁]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ C₁ - V_minus ^ 2 / 2 * s ^ 2) (-ξ * V_minus ^ 2) ξ :=
    ((hasDerivAt_const ξ C₁).fun_sub (((hasDerivAt_id ξ).pow 2).const_mul (V_minus ^ 2 / 2)))
      |>.congr_deriv (by dsimp; ring)
  refine ⟨?_, by rw [hV_loc.deriv_eq]; simp, by rw [hM_loc.deriv_eq]; simp⟩
  rw [hE_loc.deriv_eq, hd.deriv, hV ξ hξ]

/-- Existence of one-sided limits of $(\theta^2/2)'$ everywhere on $(-1, \infty)$ for a profile
whose derivative agrees with continuous functions $f_-$ on $(-1, 0)$ and $f_+$ on $(0, \infty)$. -/
theorem exists_limits_piecewise_deriv_half_sq {θ fL fR : ℝ → ℝ}
    (hfL : Continuous fL) (hfR : Continuous fR)
    (hL : ∀ ξ ∈ Ioo (-1) 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = fL ξ)
    (hR : ∀ ξ ∈ Ioi 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = fR ξ)
    {x : ℝ} (hx : x ∈ Ioi (-1 : ℝ)) :
    (∃ L, Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[<] x) (𝓝 L)) ∧
    (∃ R, Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] x) (𝓝 R)) := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hloc : deriv (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 x] fL :=
      Eventually.mono (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) hL
    have hlim := hfL.continuousAt.tendsto.congr' hloc.symm
    exact ⟨⟨_, hlim.mono_left nhdsWithin_le_nhds⟩, ⟨_, hlim.mono_left nhdsWithin_le_nhds⟩⟩
  · refine ⟨⟨fL 0, (hfL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩,
      ⟨fR 0, (hfR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩⟩
    · rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs1 hs2
      exact (hL s ⟨hs1, hs2⟩).symm
    · rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun s hs ↦ (hR s hs).symm
  · have hloc : deriv (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 x] fR :=
      Eventually.mono (isOpen_Ioi.mem_nhds hgt) hR
    have hlim := hfR.continuousAt.tendsto.congr' hloc.symm
    exact ⟨⟨_, hlim.mono_left nhdsWithin_le_nhds⟩, ⟨_, hlim.mono_left nhdsWithin_le_nhds⟩⟩

/-- Left limit $(\theta^2/2)'(0-) = y_-'(0) = -1$ for any profile matching $y_-$ on $(-1, 0)$. -/
theorem leftLim_deriv_half_sq_leftCell_zero {θ : ℝ → ℝ}
    (hL : ∀ ξ ∈ Ioo (-1) 0, deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = deriv conicalZeroLeftProfile ξ) :
    Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) 0 = -1 := by
  refine leftLim_eq_of_tendsto ?_
  rw [← deriv_conicalZeroLeftProfile_zero]
  refine (continuous_deriv_conicalZeroLeftProfile.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs1 hs2
  exact (hL s ⟨hs1, hs2⟩).symm

end Papers.arxiv_2301_11090
end

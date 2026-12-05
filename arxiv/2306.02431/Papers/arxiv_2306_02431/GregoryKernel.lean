module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sercan Kazımoğlu, Erhan Deniz, Hari Mohan
   Srivastava, "Sharp coefficients bounds for Starlike functions associated with Gregory
   coefficients", arXiv:2306.02431, https://arxiv.org/abs/2306.02431. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02431/README.md.
-/

public import PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Gregory Kernel, Gregory Coefficients, Gregory-Starlike Functions, and Extremal Maps

Formalizes the Gregory generating function $\Psi(z) = z / \ln(1 + z)$ on `Metric.ball (0 : ℂ) 1`,
its Carathéodory positivity, the Gregory coefficients $G_0, \dots, G_6$, the Ma–Minda starlike
class $\mathcal{S}_G^*$ associated with $\Psi$, and the extremal functions
$f_k(z) = z \exp\left(\int_0^z (\Psi(t^k) - 1)/t \, dt\right)$ (`k ≥ 1`).

All results are proved under standard Lean axioms.

## Source correspondence

In `Gregory1.tex`:
- Section 1 (`Gregory1.tex:180-193`): generating function $\Psi(z) = z / \ln(1 + z)$, Taylor
  series $\sum_{n=0}^{\infty} G_n z^n$, explicit values $G_0, \dots, G_6$, and class
  $\mathcal{S}_G^*$.
- Section 3 (`Gregory1.tex:474-487`, (3.10)–(3.14)): extremal maps
  $f_1, \dots, f_5 \in \mathcal{S}_G^*$, their Taylor, logarithmic, and inverse coefficients.
- Auxiliary Cayley-kernel fourth-power Taylor coefficient lemmas for $p(z) = (1+z^4)/(1-z^4)$:
  `taylorCoeffZero_cayleyKernel_four_one`, `taylorCoeffZero_cayleyKernel_four_two`,
  `taylorCoeffZero_cayleyKernel_four_three`, and `taylorCoeffZero_cayleyKernel_four_four`.
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2306_02431

/-! ### 1. The Gregory kernel $\Psi(z) = z / \ln(1 + z)$ -/

section GregoryKernel

/-- The Gregory kernel $\Psi(z) = z / \ln(1 + z)$ on `Metric.ball (0 : ℂ) 1`, defined cleanly
everywhere via `dslope (fun w ↦ Complex.log (1 + w)) 0 z`. -/
noncomputable def gregoryKernel (z : ℂ) : ℂ :=
  (dslope (fun w ↦ Complex.log (1 + w)) 0 z)⁻¹

/-- Unapplied definitional formula for `gregoryKernel`. -/
theorem gregoryKernel_def :
    gregoryKernel = fun z ↦ (dslope (fun w ↦ Complex.log (1 + w)) 0 z)⁻¹ := by
  ext z; rw [gregoryKernel]

/-- Pointwise definitional formula for `gregoryKernel`. -/
@[simp, grind =]
theorem gregoryKernel_apply (z : ℂ) :
    gregoryKernel z = (dslope (fun w ↦ Complex.log (1 + w)) 0 z)⁻¹ := by
  rw [gregoryKernel]

private lemma dslope_log_one_add_eq (z : ℂ) :
    dslope (fun w ↦ Complex.log (1 + w)) 0 z = negLogOneSubDivZ (-z) := by
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + w) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_add (1 : ℂ)
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) 1 0 := by
      simpa using h1.clog (by simp [one_mem_slitPlane] : (1 : ℂ) + 0 ∈ slitPlane)
    rw [dslope_same, hd.deriv, neg_zero, negLogOneSubDivZ_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field, add_zero, Complex.log_one, sub_zero, sub_zero,
      negLogOneSubDivZ_of_ne_zero (neg_ne_zero.mpr hz0), sub_neg_eq_add, neg_div_neg_eq]

/-- Value of the Gregory kernel at the origin: `gregoryKernel 0 = 1`. -/
theorem gregoryKernel_zero : gregoryKernel 0 = 1 := by
  rw [gregoryKernel_apply, dslope_log_one_add_eq, neg_zero, negLogOneSubDivZ_zero, inv_one]

/-- Away from `0`, `gregoryKernel z = z / Complex.log (1 + z)`. -/
theorem gregoryKernel_apply_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    gregoryKernel z = z / Complex.log (1 + z) := by
  rw [gregoryKernel_apply, dslope_of_ne _ hz, slope_def_field, add_zero, Complex.log_one,
    sub_zero, sub_zero, inv_div]

private lemma neg_mem_ball_zero_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : -z ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff] using hz

/-- Strict positivity of `(dslope (fun w ↦ Complex.log (1 + w)) 0 z).re` on `ball 0 1`. -/
theorem re_pos_dslope_log_one_add {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (dslope (fun w ↦ Complex.log (1 + w)) 0 z).re := by
  rw [dslope_log_one_add_eq]
  exact isNormalizedCaratheodory_negLogOneSubDivZ.re_pos (neg_mem_ball_zero_one hz)

/-- Nonvanishing of `dslope (fun w ↦ Complex.log (1 + w)) 0` on `ball (0 : ℂ) 1`. -/
theorem dslope_log_one_add_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dslope (fun w ↦ Complex.log (1 + w)) 0 z ≠ 0 := by
  intro h0; have hp := re_pos_dslope_log_one_add hz; rw [h0, zero_re] at hp; exact lt_irrefl 0 hp

/-- `gregoryKernel` belongs to `Complex.IsNormalizedCaratheodory` on `ball (0 : ℂ) 1`. -/
theorem isNormalizedCaratheodory_gregoryKernel : IsNormalizedCaratheodory gregoryKernel := by
  have hcar : IsCaratheodoryOnDisc negLogOneSubDivZ :=
    (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_negLogOneSubDivZ).1
  have hnorm : IsNormalizedCaratheodory (fun z : ℂ ↦ negLogOneSubDivZ (-z)) :=
    isNormalizedCaratheodory_iff.mpr ⟨hcar.comp_mapsTo differentiableOn_id.neg
      fun _ hz ↦ neg_mem_ball_zero_one hz, by simp [negLogOneSubDivZ_zero]⟩
  have heq : (fun z : ℂ ↦ (negLogOneSubDivZ (-z))⁻¹) = gregoryKernel := by
    ext z; rw [gregoryKernel_apply, dslope_log_one_add_eq]
  simpa [heq] using hnorm.inv

/-- `gregoryKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_gregoryKernel : DifferentiableOn ℂ gregoryKernel (ball 0 1) :=
  (isCaratheodoryOnDisc_iff.mp
    (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_gregoryKernel).1).1

/-- `gregoryKernel` has strictly positive real part on `Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_gregoryKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (gregoryKernel z).re :=
  isNormalizedCaratheodory_gregoryKernel.re_pos hz

/-- `gregoryKernel` is nowhere vanishing on `Metric.ball (0 : ℂ) 1`. -/
theorem gregoryKernel_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : gregoryKernel z ≠ 0 :=
  isNormalizedCaratheodory_gregoryKernel.ne_zero hz

/-- `gregoryKernel` is complex analytic at `0`. -/
theorem analyticAt_gregoryKernel : AnalyticAt ℂ gregoryKernel 0 :=
  differentiableOn_gregoryKernel.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

end GregoryKernel

/-! ### 2. Gregory coefficients $G_n$ -/

section GregoryCoefficients

/-- The `n`-th Gregory coefficient $G_n$, defined as `taylorCoeffZero gregoryKernel n`. -/
noncomputable def gregoryCoeff (n : ℕ) : ℂ := taylorCoeffZero gregoryKernel n

/-- Unapplied definitional formula for `gregoryCoeff`. -/
theorem gregoryCoeff_def : gregoryCoeff = fun n ↦ taylorCoeffZero gregoryKernel n := by
  ext n; rw [gregoryCoeff]

/-- Pointwise definitional formula for `gregoryCoeff`. -/
theorem gregoryCoeff_apply (n : ℕ) : gregoryCoeff n = taylorCoeffZero gregoryKernel n := by
  rw [gregoryCoeff]

/-- Convergent generating power series `∑' n, gregoryCoeff n * z ^ n = gregoryKernel z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_gregoryKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ gregoryCoeff n * z ^ n) (gregoryKernel z) := by
  refine (hasSum_taylorSeries_on_ball differentiableOn_gregoryKernel hz).congr_fun fun n ↦ ?_
  simp only [gregoryCoeff_apply, taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring

/-- Taylor coefficients of `dslope (fun w ↦ Complex.log (1 + w)) 0` at `0`. -/
theorem taylorCoeffZero_dslope_log_one_add (k : ℕ) :
    taylorCoeffZero (dslope (fun w ↦ Complex.log (1 + w)) 0) k =
      (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * z ^ n)
        (dslope (fun w ↦ Complex.log (1 + w)) 0 z) := fun z hz ↦ by
    rw [dslope_log_one_add_eq]
    refine (hasSum_negLogOneSubDivZ (neg_mem_ball_zero_one hz)).congr_fun fun n ↦ ?_
    rw [neg_pow]; simp only [Nat.cast_add, Nat.cast_one]; ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma analyticAt_dslope_log_one_add :
    AnalyticAt ℂ (dslope (fun w ↦ Complex.log (1 + w)) 0) 0 := by
  have heq : dslope (fun w ↦ Complex.log (1 + w)) 0 = fun z ↦ negLogOneSubDivZ (-z) :=
    funext dslope_log_one_add_eq
  have hdiff : DifferentiableOn ℂ (dslope (fun w ↦ Complex.log (1 + w)) 0) (ball 0 1) := by
    rw [heq]
    exact differentiableOn_negLogOneSubDivZ_ball.comp differentiableOn_id.neg
      fun _ hz ↦ neg_mem_ball_zero_one hz
  exact hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

/-- Recurrence relation for `gregoryCoeff n` (`n ≥ 1`):
`G_n = -∑ k ∈ Finset.Ico 1 (n + 1), ((-1) ^ k / (k + 1)) * G_{n - k}`. -/
theorem gregoryCoeff_recurrence {n : ℕ} (hn : 1 ≤ n) :
    gregoryCoeff n =
      -∑ k ∈ Finset.Ico 1 (n + 1), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * gregoryCoeff (n - k) := by
  have hD0 : dslope (fun w ↦ Complex.log (1 + w)) 0 0 = 1 := by
    rw [dslope_log_one_add_eq, neg_zero, negLogOneSubDivZ_zero]
  have hev : (fun z : ℂ ↦ dslope (fun w ↦ Complex.log (1 + w)) 0 z * gregoryKernel z) =ᶠ[𝓝 0]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [gregoryKernel_apply, mul_inv_cancel₀ (dslope_log_one_add_ne_zero hz)]
  have hrec := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq
    analyticAt_dslope_log_one_add analyticAt_gregoryKernel hD0 hev n
  have hconst : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp [taylorCoeffZero_def, iteratedDeriv_const]
  rw [gregoryCoeff_apply, hrec, hconst, zero_sub]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by
    rw [taylorCoeffZero_dslope_log_one_add, gregoryCoeff_apply])

/-- Zeroth Gregory coefficient: `G_0 = 1`. -/
@[simp] theorem gregoryCoeff_zero : gregoryCoeff 0 = 1 := by
  rw [gregoryCoeff_apply, taylorCoeffZero_zero, gregoryKernel_zero]

/-- First Gregory coefficient: `G_1 = 1 / 2`. -/
@[simp] theorem gregoryCoeff_one : gregoryCoeff 1 = 1 / 2 := by
  rw [gregoryCoeff_recurrence (by decide)]; norm_num

/-- Second Gregory coefficient: `G_2 = -1 / 12`. -/
@[simp] theorem gregoryCoeff_two : gregoryCoeff 2 = -1 / 12 := by
  rw [gregoryCoeff_recurrence (by decide), show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [gregoryCoeff_one, gregoryCoeff_zero]

/-- Third Gregory coefficient: `G_3 = 1 / 24`. -/
@[simp] theorem gregoryCoeff_three : gregoryCoeff 3 = 1 / 24 := by
  rw [gregoryCoeff_recurrence (by decide), show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [gregoryCoeff_two, gregoryCoeff_one, gregoryCoeff_zero]

/-- Fourth Gregory coefficient: `G_4 = -19 / 720`. -/
@[simp] theorem gregoryCoeff_four : gregoryCoeff 4 = -19 / 720 := by
  rw [gregoryCoeff_recurrence (by decide), show Finset.Ico 1 5 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [gregoryCoeff_three, gregoryCoeff_two, gregoryCoeff_one, gregoryCoeff_zero]

/-- Fifth Gregory coefficient: `G_5 = 3 / 160`. -/
@[simp] theorem gregoryCoeff_five : gregoryCoeff 5 = 3 / 160 := by
  rw [gregoryCoeff_recurrence (by decide), show Finset.Ico 1 6 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [gregoryCoeff_four, gregoryCoeff_three, gregoryCoeff_two, gregoryCoeff_one,
    gregoryCoeff_zero]

/-- Sixth Gregory coefficient: `G_6 = -863 / 60480`. -/
@[simp] theorem gregoryCoeff_six : gregoryCoeff 6 = -863 / 60480 := by
  rw [gregoryCoeff_recurrence (by decide), show Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [gregoryCoeff_five, gregoryCoeff_four, gregoryCoeff_three, gregoryCoeff_two,
    gregoryCoeff_one, gregoryCoeff_zero]

/-- Zeroth Taylor coefficient of `gregoryKernel` at `0`. -/
theorem taylorCoeffZero_gregoryKernel_zero : taylorCoeffZero gregoryKernel 0 = 1 :=
  gregoryCoeff_zero

/-- First Taylor coefficient of `gregoryKernel` at `0`. -/
theorem taylorCoeffZero_gregoryKernel_one : taylorCoeffZero gregoryKernel 1 = 1 / 2 :=
  gregoryCoeff_one

/-- Second Taylor coefficient of `gregoryKernel` at `0`. -/
@[simp] theorem taylorCoeffZero_gregoryKernel_two : taylorCoeffZero gregoryKernel 2 = -1 / 12 :=
  gregoryCoeff_two

/-- Third Taylor coefficient of `gregoryKernel` at `0`. -/
@[simp] theorem taylorCoeffZero_gregoryKernel_three : taylorCoeffZero gregoryKernel 3 = 1 / 24 :=
  gregoryCoeff_three

/-- Fourth Taylor coefficient of `gregoryKernel` at `0`. -/
@[simp] theorem taylorCoeffZero_gregoryKernel_four : taylorCoeffZero gregoryKernel 4 = -19 / 720 :=
  gregoryCoeff_four

/-- Fifth Taylor coefficient of `gregoryKernel` at `0`. -/
@[simp] theorem taylorCoeffZero_gregoryKernel_five : taylorCoeffZero gregoryKernel 5 = 3 / 160 :=
  gregoryCoeff_five

/-- Sixth Taylor coefficient of `gregoryKernel` at `0`. -/
@[simp]
theorem taylorCoeffZero_gregoryKernel_six : taylorCoeffZero gregoryKernel 6 = -863 / 60480 :=
  gregoryCoeff_six

/-- First derivative of `gregoryKernel` at `0`: `deriv gregoryKernel 0 = 1 / 2`. -/
theorem deriv_gregoryKernel_zero : deriv gregoryKernel 0 = 1 / 2 := by
  simpa [taylorCoeffZero_one] using taylorCoeffZero_gregoryKernel_one

end GregoryCoefficients

/-! ### 3. Gregory-starlike class $\mathcal{S}_G^*$ -/

section GregoryStarlike

/-- The Gregory-starlike class $\mathcal{S}_G^*$: `IsMaMindaStarlike gregoryKernel f`. -/
def IsGregoryStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike gregoryKernel f

/-- Unapplied definitional characterization of `IsGregoryStarlike`. -/
theorem isGregoryStarlike_def (f : ℂ → ℂ) :
    IsGregoryStarlike f ↔ IsMaMindaStarlike gregoryKernel f := Iff.rfl

/-- Definitional characterization of `IsGregoryStarlike`. -/
@[simp, grind =]
theorem isGregoryStarlike_iff (f : ℂ → ℂ) :
    IsGregoryStarlike f ↔ IsMaMindaStarlike gregoryKernel f := Iff.rfl

/-- Every function in `IsGregoryStarlike` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsGregoryStarlike.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    IsNormalizedAnalytic f := IsMaMindaStarlike.isNormalizedAnalytic hf

/-- Every function in `IsGregoryStarlike` has nonvanishing `dslope f 0` on `ball (0 : ℂ) 1`. -/
theorem IsGregoryStarlike.dslope_ne_zero {f : ℂ → ℂ} (hf : IsGregoryStarlike f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := IsMaMindaStarlike.dslope_ne_zero hf hz

/-- Every function in `IsGregoryStarlike` satisfies
`IsSubordinate (logDerivNormalized f) gregoryKernel`. -/
theorem IsGregoryStarlike.isSubordinate {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    IsSubordinate (logDerivNormalized f) gregoryKernel := IsMaMindaStarlike.isSubordinate hf

/-- Every Gregory-starlike function is normalized univalent (`Complex.IsSchlicht`). -/
theorem IsGregoryStarlike.isSchlicht {f : ℂ → ℂ} (hf : IsGregoryStarlike f) : IsSchlicht f :=
  IsMaMindaStarlike.isSchlicht isNormalizedCaratheodory_gregoryKernel hf

/-- Every Gregory-starlike function has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsGregoryStarlike.deriv_ne_zero {f : ℂ → ℂ} (hf : IsGregoryStarlike f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  IsMaMindaStarlike.deriv_ne_zero isNormalizedCaratheodory_gregoryKernel hf hz

/-- Membership in `IsGregoryStarlike` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsGregoryStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsGregoryStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (ball 0 1)) : IsGregoryStarlike f₂ := IsMaMindaStarlike.congr hf heq

/-- Equivalent characterization of `IsGregoryStarlike`: `f ∈ IsSchlicht` and
`IsSubordinate (logDerivNormalized f) gregoryKernel`. -/
theorem isGregoryStarlike_iff_isSchlicht_and_isSubordinate {f : ℂ → ℂ} :
    IsGregoryStarlike f ↔ IsSchlicht f ∧ IsSubordinate (logDerivNormalized f) gregoryKernel :=
  ⟨fun hf ↦ ⟨hf.isSchlicht, hf.isSubordinate⟩, fun ⟨hfS, hsub⟩ ↦
    isMaMindaStarlike_iff.mpr ⟨hfS.isNormalizedAnalytic, fun _ hz ↦ hfS.dslope_ne_zero hz, hsub⟩⟩

/-- Rotational invariance of `IsGregoryStarlike`: for `‖u‖ = 1` and `f ∈ IsGregoryStarlike`,
`z ↦ u⁻¹ * f (u * z)` also belongs to `IsGregoryStarlike`. -/
theorem IsGregoryStarlike.conj_unit {f : ℂ → ℂ} (hf : IsGregoryStarlike f) {u : ℂ}
    (hu : ‖u‖ = 1) : IsGregoryStarlike (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have humaps : MapsTo (fun z : ℂ ↦ u * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hgA : IsNormalizedAnalytic g := hf.isNormalizedAnalytic.conj_unit hu
  have hds : ∀ z : ℂ, dslope g 0 z = dslope f 0 (u * z) := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [mul_zero, dslope_same, dslope_same, hgA.deriv_zero,
        hf.isNormalizedAnalytic.deriv_zero]
    · rw [hgA.dslope_eq_div hz0, hf.isNormalizedAnalytic.dslope_eq_div (mul_ne_zero hu0 hz0)]
      dsimp only [g]; field_simp [hu0, hz0]
  have hdne : ∀ z ∈ ball (0 : ℂ) 1, dslope g 0 z ≠ 0 :=
    fun z hz ↦ by rw [hds z]; exact hf.dslope_ne_zero (humaps hz)
  have hlog : ∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized g z = logDerivNormalized f (u * z) :=
    fun z hz ↦ by
      have hfd : HasDerivAt (dslope f 0) (deriv (dslope f 0) (u * z)) (u * z) :=
        (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
          (isOpen_ball.mem_nhds (humaps hz))).hasDerivAt
      have hgd : HasDerivAt (dslope g 0) (deriv (dslope f 0) (u * z) * u) z := by
        rw [show dslope g 0 = fun w ↦ dslope f 0 (u * w) from funext hds]
        exact hfd.comp z (by simpa using (hasDerivAt_id' z).const_mul u)
      rw [logDerivNormalized_def, logDerivNormalized_def, hgd.deriv, hds z]; ring
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  refine isMaMindaStarlike_iff.mpr ⟨hgA, hdne, isSubordinate_iff.mpr
    ⟨fun z ↦ ω (u * z), isSchwarzMap_iff.mpr
      ⟨hω.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) humaps,
        fun _ hz ↦ hω.mapsTo (humaps hz), by rw [mul_zero, hω.map_zero]⟩,
      fun z hz ↦ by rw [hlog z hz, hsub (humaps hz), Function.comp_apply, Function.comp_apply]⟩⟩

/-- The identity map belongs to `IsGregoryStarlike`. -/
theorem isGregoryStarlike_id : IsGregoryStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one gregoryKernel_zero

/-- Positive non-vacuity witness for `IsGregoryStarlike`. -/
theorem exists_isGregoryStarlike : ∃ f : ℂ → ℂ, IsGregoryStarlike f := ⟨id, isGregoryStarlike_id⟩

/-- Negative non-tautology witness for `IsGregoryStarlike`. -/
theorem exists_not_isGregoryStarlike : ∃ f : ℂ → ℂ, ¬ IsGregoryStarlike f :=
  ⟨fun _ ↦ 0, fun h ↦ by
    have h1 := h.isNormalizedAnalytic.deriv_zero
    rw [deriv_const] at h1
    norm_num at h1⟩

end GregoryStarlike

/-! ### 4. Extremal functions $f_k$ and Cayley-power witnesses -/

section GregoryExtremal

private lemma pow_mapsTo_ball_zero_one {k : ℕ} (hk : 1 ≤ k) :
    MapsTo (fun w : ℂ ↦ w ^ k) (ball 0 1) (ball 0 1) := fun w hw ↦ by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (by omega)

private lemma differentiableOn_gregoryKernel_pow (k : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ gregoryKernel (w ^ k)) (ball 0 1) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa only [pow_zero] using differentiableOn_const (gregoryKernel 1)
  · exact differentiableOn_gregoryKernel.comp (differentiableOn_id.pow k)
      (pow_mapsTo_ball_zero_one (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)))

/-- Complex differentiability of `dslope (fun w ↦ gregoryKernel (w ^ k)) 0` on `ball (0 : ℂ) 1`.
-/
theorem differentiableOn_dslope_gregoryKernel_pow (k : ℕ) :
    DifferentiableOn ℂ (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) (ball 0 1) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (differentiableOn_gregoryKernel_pow k)

/-- Holomorphic primitive `∫_0^z (Ψ(t^k) - 1)/t dt` on `ball (0 : ℂ) 1` vanishing at `0`. -/
noncomputable def gregoryExtremalLog (k : ℕ) (z : ℂ) : ℂ :=
  Classical.choose (differentiableOn_dslope_gregoryKernel_pow k).isExactOn_ball z -
    Classical.choose (differentiableOn_dslope_gregoryKernel_pow k).isExactOn_ball 0

/-- At `z = 0`, `gregoryExtremalLog k 0 = 0`. -/
theorem gregoryExtremalLog_zero (k : ℕ) : gregoryExtremalLog k 0 = 0 := by
  rw [gregoryExtremalLog]; exact sub_self _

/-- Derivative of `gregoryExtremalLog k` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_gregoryExtremalLog (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (gregoryExtremalLog k) (dslope (fun w ↦ gregoryKernel (w ^ k)) 0 z) z := by
  have hH := Classical.choose_spec (differentiableOn_dslope_gregoryKernel_pow k).isExactOn_ball
  have heq : gregoryExtremalLog k = fun w ↦
      Classical.choose (differentiableOn_dslope_gregoryKernel_pow k).isExactOn_ball w -
        Classical.choose (differentiableOn_dslope_gregoryKernel_pow k).isExactOn_ball 0 := by
    ext w; rw [gregoryExtremalLog]
  rw [heq]; exact (hH z hz).sub_const _

/-- `gregoryExtremalLog k` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_gregoryExtremalLog (k : ℕ) :
    DifferentiableOn ℂ (gregoryExtremalLog k) (ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_gregoryExtremalLog k hz).differentiableAt.differentiableWithinAt

/-- The `k`-th extremal Gregory-starlike function
$f_k(z) = z \exp\left(\int_0^z \frac{\Psi(t^k) - 1}{t} \, dt\right)$. -/
noncomputable def gregoryExtremal (k : ℕ) (z : ℂ) : ℂ :=
  z * Complex.exp (gregoryExtremalLog k z)

/-- Unapplied definitional formula for `gregoryExtremal`. -/
theorem gregoryExtremal_def (k : ℕ) :
    gregoryExtremal k = fun z ↦ z * Complex.exp (gregoryExtremalLog k z) := by
  ext z; rw [gregoryExtremal]

/-- Pointwise definitional formula for `gregoryExtremal`. -/
@[simp, grind =]
theorem gregoryExtremal_apply (k : ℕ) (z : ℂ) :
    gregoryExtremal k z = z * Complex.exp (gregoryExtremalLog k z) := by
  rw [gregoryExtremal]

/-- At `z = 0`, `gregoryExtremal k 0 = 0`. -/
theorem gregoryExtremal_zero (k : ℕ) : gregoryExtremal k 0 = 0 := by
  rw [gregoryExtremal_apply, zero_mul]

private lemma hasDerivAt_gregoryExtremal (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (gregoryExtremal k)
      (Complex.exp (gregoryExtremalLog k z) *
        (1 + z * dslope (fun w ↦ gregoryKernel (w ^ k)) 0 z)) z := by
  have hprod := (hasDerivAt_id' z).fun_mul (hasDerivAt_gregoryExtremalLog k hz).cexp
  rw [show (fun w : ℂ ↦ w * Complex.exp (gregoryExtremalLog k w)) = gregoryExtremal k from
    (gregoryExtremal_def k).symm] at hprod
  exact hprod.congr_deriv (by ring)

/-- `gregoryExtremal k` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_gregoryExtremal (k : ℕ) :
    IsNormalizedAnalytic (gregoryExtremal k) :=
  isNormalizedAnalytic_iff.mpr
    ⟨fun _ hz ↦ (hasDerivAt_gregoryExtremal k hz).differentiableAt.differentiableWithinAt,
      gregoryExtremal_zero k, by rw [(hasDerivAt_gregoryExtremal k (mem_ball_self one_pos)).deriv,
        gregoryExtremalLog_zero, Complex.exp_zero, zero_mul, add_zero, mul_one]⟩

/-- Difference quotient identity `dslope (gregoryExtremal k) 0 z = exp (gregoryExtremalLog k z)`
valid for all `z : ℂ`. -/
theorem dslope_gregoryExtremal (k : ℕ) (z : ℂ) :
    dslope (gregoryExtremal k) 0 z = Complex.exp (gregoryExtremalLog k z) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, (isNormalizedAnalytic_gregoryExtremal k).deriv_zero,
      gregoryExtremalLog_zero, Complex.exp_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field, gregoryExtremal_zero, sub_zero, sub_zero,
      gregoryExtremal_apply, mul_div_cancel_left₀ _ hz0]

/-- For `k ≥ 1` and `z ∈ ball (0 : ℂ) 1`,
`logDerivNormalized (gregoryExtremal k) z = gregoryKernel (z ^ k)`. -/
theorem logDerivNormalized_gregoryExtremal {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    logDerivNormalized (gregoryExtremal k) z = gregoryKernel (z ^ k) := by
  have hds_deriv : HasDerivAt (dslope (gregoryExtremal k) 0)
      (Complex.exp (gregoryExtremalLog k z) * dslope (fun w ↦ gregoryKernel (w ^ k)) 0 z) z := by
    rw [show dslope (gregoryExtremal k) 0 = fun w ↦ Complex.exp (gregoryExtremalLog k w) from
      funext (dslope_gregoryExtremal k)]
    exact (hasDerivAt_gregoryExtremalLog k hz).cexp
  have hmul : z * dslope (fun w ↦ gregoryKernel (w ^ k)) 0 z = gregoryKernel (z ^ k) - 1 := by
    have h1 := sub_smul_dslope (fun w : ℂ ↦ gregoryKernel (w ^ k)) 0 z
    rw [sub_zero, smul_eq_mul, zero_pow (by omega), gregoryKernel_zero] at h1; exact h1
  rw [logDerivNormalized_def, hds_deriv.deriv, dslope_gregoryExtremal k z, ← mul_assoc,
    mul_comm z _, mul_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), hmul]; ring

/-- For every `k ≥ 1`, `gregoryExtremal k` belongs to `IsGregoryStarlike`. -/
theorem isGregoryStarlike_gregoryExtremal {k : ℕ} (hk : 1 ≤ k) :
    IsGregoryStarlike (gregoryExtremal k) :=
  isMaMindaStarlike_iff.mpr ⟨isNormalizedAnalytic_gregoryExtremal k,
    fun z _ ↦ by rw [dslope_gregoryExtremal k z]; exact Complex.exp_ne_zero _,
    isSubordinate_iff.mpr ⟨fun z : ℂ ↦ z ^ k, isSchwarzMap_iff.mpr
      ⟨differentiableOn_id.pow k, pow_mapsTo_ball_zero_one hk, zero_pow (by omega)⟩,
      fun _ hz ↦ logDerivNormalized_gregoryExtremal hk hz⟩⟩

private lemma hasSum_comp_pow_on_ball {F : ℂ → ℂ} {c : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ c j * w ^ j) (F w))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦ (if k ∣ m then c (m / k) else 0) * z ^ m) (F (z ^ k)) := by
  have hbase : HasSum (fun j : ℕ ↦ c j * z ^ (k * j)) (F (z ^ k)) :=
    (hsum (z ^ k) (pow_mapsTo_ball_zero_one hk hz)).congr_fun fun j ↦ by
      rw [← pow_mul, mul_comm k j]
  let g : ℕ → ℕ := fun j ↦ k * j
  let f : ℕ → ℂ := fun m ↦ (if k ∣ m then c (m / k) else 0) * z ^ m
  have hginj : Function.Injective g := fun a b hab ↦ Nat.mul_left_cancel (by omega) hab
  have hf0 : ∀ m ∉ Set.range g, f m = 0 := fun m hm ↦ by
    have hnd : ¬ k ∣ m := fun ⟨q, hq⟩ ↦ hm ⟨q, hq.symm⟩
    simp [f, hnd]
  have hfc : f ∘ g = fun j ↦ c j * z ^ (k * j) := funext fun j ↦ by
    dsimp only [Function.comp_apply, f, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨j, rfl⟩ h, Nat.mul_div_cancel_left j (by omega)]
  exact (hginj.hasSum_iff hf0).mp (hfc ▸ hbase)

private lemma taylorCoeffZero_dslope_gregoryKernel_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    taylorCoeffZero (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) r =
      if k ∣ (r + 1) then gregoryCoeff ((r + 1) / k) else 0 := by
  have hψ_an : AnalyticAt ℂ (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) 0 :=
    (differentiableOn_dslope_gregoryKernel_pow k).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hmul : (fun w : ℂ ↦ w * dslope (fun u ↦ gregoryKernel (u ^ k)) 0 w) =
      fun w ↦ gregoryKernel (w ^ k) - 1 := funext fun w ↦ by
    have h1 := sub_smul_dslope (fun u : ℂ ↦ gregoryKernel (u ^ k)) 0 w
    rw [sub_zero, smul_eq_mul, zero_pow (by omega), gregoryKernel_zero] at h1; exact h1
  have hsub : taylorCoeffZero (fun w : ℂ ↦ gregoryKernel (w ^ k) - 1) (r + 1) =
      taylorCoeffZero (fun w : ℂ ↦ gregoryKernel (w ^ k)) (r + 1) := by
    simp only [taylorCoeffZero_def, iteratedDeriv_succ']
    rw [show deriv (fun w : ℂ ↦ gregoryKernel (w ^ k) - 1) =
      deriv (fun w : ℂ ↦ gregoryKernel (w ^ k)) from funext fun _ ↦ deriv_sub_const 1]
  have hpow : taylorCoeffZero (fun w : ℂ ↦ gregoryKernel (w ^ k)) (r + 1) =
      if k ∣ (r + 1) then gregoryCoeff ((r + 1) / k) else 0 :=
    taylorCoeffZero_eq_of_hasSum_on_ball
      (fun _ hz ↦ hasSum_comp_pow_on_ball hk (fun _ hw ↦ hasSum_gregoryKernel hw) hz) (r + 1)
  rw [← taylorCoeffZero_id_mul hψ_an r, hmul, hsub, hpow]

private lemma taylorCoeffZero_exp_gregoryExtremalLog_rec {k : ℕ} (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z))
        (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) j *
          taylorCoeffZero (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) (n - j) := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (gregoryExtremalLog k z)
  let ψ : ℂ → ℂ := dslope (fun w ↦ gregoryKernel (w ^ k)) 0
  have hE_an : AnalyticAt ℂ E 0 :=
    (differentiableOn_gregoryExtremalLog k).cexp.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    (differentiableOn_dslope_gregoryKernel_pow k).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hderiv : deriv E =ᶠ[𝓝 (0 : ℂ)] fun z ↦ E z * ψ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact ((hasDerivAt_gregoryExtremalLog k hz).cexp).deriv
  have hlhs : ((n + 1 : ℕ) : ℂ) * taylorCoeffZero E (n + 1) = taylorCoeffZero (deriv E) n := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  rw [hlhs, show taylorCoeffZero (deriv E) n = taylorCoeffZero (fun z ↦ E z * ψ z) n by
    simp only [taylorCoeffZero_def, hderiv.iteratedDeriv_eq n],
    taylorCoeffZero_mul_of_analyticAt hE_an hψ_an n]

private lemma taylorCoeffZero_exp_gregoryExtremalLog_zero (k : ℕ) :
    taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) 0 = 1 := by
  rw [taylorCoeffZero_zero, gregoryExtremalLog_zero, Complex.exp_zero]

private lemma taylorCoeffZero_exp_gregoryExtremalLog_lt {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hnk : n < k) :
    taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) n = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨r, rfl⟩
  have hrec := taylorCoeffZero_exp_gregoryExtremalLog_rec (k := k) r
  have hsum : ∑ j ∈ Finset.range (r + 1),
      taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) j *
        taylorCoeffZero (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) (r - j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnd : ¬ k ∣ (r - j + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [taylorCoeffZero_dslope_gregoryKernel_pow hk (r - j),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnd, mul_zero]
  rw [hsum] at hrec
  exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))

/-- Vanishing of intermediate Taylor coefficients of `gregoryExtremal k`: for `k ≥ 1` and
`2 ≤ m ≤ k`, `taylorCoeffZero (gregoryExtremal k) m = 0`. -/
theorem taylorCoeffZero_gregoryExtremal_eq_zero {k m : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ m)
    (hmk : m ≤ k) : taylorCoeffZero (gregoryExtremal k) m = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  have hE_an : AnalyticAt ℂ (fun z ↦ Complex.exp (gregoryExtremalLog k z)) 0 :=
    (differentiableOn_gregoryExtremalLog k).cexp.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [gregoryExtremal_def, taylorCoeffZero_id_mul hE_an n]
  exact taylorCoeffZero_exp_gregoryExtremalLog_lt hk (by omega) (by omega)

/-- Leading nontrivial Taylor coefficient of `gregoryExtremal k`: for `k ≥ 1`,
`taylorCoeffZero (gregoryExtremal k) (k + 1) = 1 / (2 * k)`. -/
theorem taylorCoeffZero_gregoryExtremal_succ {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (gregoryExtremal k) (k + 1) = 1 / (2 * (k : ℂ)) := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (gregoryExtremalLog k z)
  have hE_an : AnalyticAt ℂ E 0 :=
    (differentiableOn_gregoryExtremalLog k).cexp.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [gregoryExtremal_def, taylorCoeffZero_id_mul hE_an k]
  have hrec := taylorCoeffZero_exp_gregoryExtremalLog_rec (k := k) (k - 1)
  have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hksub] at hrec
  have hsum : ∑ j ∈ Finset.range k,
      taylorCoeffZero E j * taylorCoeffZero (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) (k - 1 - j) =
      1 / 2 := by
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, taylorCoeffZero_exp_gregoryExtremalLog_zero k,
        taylorCoeffZero_dslope_gregoryKernel_pow hk (k - 1), hksub,
        ite_eq_left_iff.mpr fun h ↦ absurd dvd_rfl h, Nat.div_self hk, gregoryCoeff_one, one_mul]
    · intro j hj hj0
      rw [taylorCoeffZero_exp_gregoryExtremalLog_lt hk (Nat.pos_of_ne_zero hj0)
        (Finset.mem_range.mp hj), zero_mul]
    · intro hk0; exact absurd (Finset.mem_range.mpr hk) hk0
  rw [hsum] at hrec
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [E]; rw [eq_div_iff (mul_ne_zero two_ne_zero hkC)]
  calc taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) k * (2 * (k : ℂ))
      = 2 * ((k : ℂ) *
          taylorCoeffZero (fun z ↦ Complex.exp (gregoryExtremalLog k z)) k) := by ring
    _ = 2 * (1 / 2) := by rw [hrec]
    _ = 1 := by norm_num

/-- Third Taylor coefficient of `gregoryExtremal 1`:
`taylorCoeffZero (gregoryExtremal 1) 3 = 1 / 12`. -/
theorem taylorCoeffZero_gregoryExtremal_one_three :
    taylorCoeffZero (gregoryExtremal 1) 3 = 1 / 12 := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (gregoryExtremalLog 1 z)
  have hE_an : AnalyticAt ℂ E 0 :=
    (differentiableOn_gregoryExtremalLog 1).cexp.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hE1 : taylorCoeffZero E 1 = 1 / 2 := by
    have hs := taylorCoeffZero_gregoryExtremal_succ (k := 1) le_rfl
    rw [gregoryExtremal_def, taylorCoeffZero_id_mul hE_an 1] at hs; simpa using hs
  have hrec := taylorCoeffZero_exp_gregoryExtremalLog_rec (k := 1) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hrec
  simp only [Nat.sub_zero, Nat.sub_self] at hrec
  rw [taylorCoeffZero_exp_gregoryExtremalLog_zero 1, hE1,
    taylorCoeffZero_dslope_gregoryKernel_pow (k := 1) le_rfl 1,
    taylorCoeffZero_dslope_gregoryKernel_pow (k := 1) le_rfl 0] at hrec
  simp only [one_dvd, ↓reduceIte, Nat.div_one] at hrec
  norm_num [gregoryCoeff_two, gregoryCoeff_one] at hrec
  rw [gregoryExtremal_def, taylorCoeffZero_id_mul hE_an 2]
  linear_combination hrec / 2

/-- Logarithmic coefficient of `gregoryExtremal k` at index `k`: for `k ≥ 1`,
`logCoeff (gregoryExtremal k) k = 1 / (4 * k)`. -/
theorem logCoeff_gregoryExtremal_self {k : ℕ} (hk : 1 ≤ k) :
    logCoeff (gregoryExtremal k) k = 1 / (4 * (k : ℂ)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have him : ∀ᶠ z in 𝓝 (0 : ℂ), (gregoryExtremalLog k z).im ∈ Ioo (-Real.pi) Real.pi :=
    (continuous_im.continuousAt.comp (hasDerivAt_gregoryExtremalLog k h0).continuousAt).eventually
      (isOpen_Ioo.mem_nhds ⟨by simp [gregoryExtremalLog_zero, Real.pi_pos],
        by simp [gregoryExtremalLog_zero, Real.pi_pos]⟩)
  have hev : (fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log (dslope (gregoryExtremal k) 0 z)) =ᶠ[𝓝 0]
      fun z ↦ (1 / 2 : ℂ) * gregoryExtremalLog k z := by
    filter_upwards [him] with z hI
    rw [dslope_gregoryExtremal k z, Complex.log_exp hI.1 hI.2.le]
  have hlog : logCoeff (gregoryExtremal k) k =
      (1 / 2 : ℂ) * taylorCoeffZero (gregoryExtremalLog k) k := by
    rw [logCoeff_def, hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, taylorCoeffZero_def]
    ring
  have hderiv : deriv (gregoryExtremalLog k) =ᶠ[𝓝 (0 : ℂ)]
      dslope (fun w ↦ gregoryKernel (w ^ k)) 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact (hasDerivAt_gregoryExtremalLog k hz).deriv
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hit : iteratedDeriv k (gregoryExtremalLog k) 0 =
      iteratedDeriv (k - 1) (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) 0 := by
    nth_rw 1 [hk_eq]; rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq (k - 1)]
  have hpsi := taylorCoeffZero_dslope_gregoryKernel_pow hk (k - 1)
  rw [← hk_eq, ite_eq_left_iff.mpr fun h ↦ absurd dvd_rfl h, Nat.div_self hk, gregoryCoeff_one,
    taylorCoeffZero_def] at hpsi
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_eq : (k.factorial : ℂ) = (k : ℂ) * (((k - 1).factorial : ℕ) : ℂ) := by
    conv_lhs => rw [hk_eq]; rw [Nat.factorial_succ, Nat.cast_mul, ← hk_eq]
  have hLcoeff : taylorCoeffZero (gregoryExtremalLog k) k = 1 / (2 * (k : ℂ)) := by
    rw [taylorCoeffZero_def, hit, hfac_eq,
      show iteratedDeriv (k - 1) (dslope (fun w ↦ gregoryKernel (w ^ k)) 0) 0 =
        ((k - 1).factorial : ℂ) * (1 / 2) from by rw [← hpsi]; field_simp [hfac]]
    field_simp [hkC, hfac]
  rw [hlog, hLcoeff]; field_simp [hkC]; norm_num

/-- Second inverse Taylor coefficient of `gregoryExtremal 1`. -/
theorem invTaylorCoeff_gregoryExtremal_one_two :
    invTaylorCoeff (gregoryExtremal 1) 2 = -1 / 2 := by
  rw [(isNormalizedAnalytic_gregoryExtremal 1).invTaylorCoeff_two,
    taylorCoeffZero_gregoryExtremal_succ (k := 1) le_rfl]
  norm_num

/-- Third inverse Taylor coefficient of `gregoryExtremal 1`. -/
theorem invTaylorCoeff_gregoryExtremal_one_three :
    invTaylorCoeff (gregoryExtremal 1) 3 = 5 / 12 := by
  rw [(isNormalizedAnalytic_gregoryExtremal 1).invTaylorCoeff_three,
    taylorCoeffZero_gregoryExtremal_succ (k := 1) le_rfl,
    taylorCoeffZero_gregoryExtremal_one_three]
  norm_num

/-- For `k ≥ 1`, `z ↦ (1 + z ^ k) / (1 - z ^ k)` belongs to `IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cayleyKernel_pow {k : ℕ} (hk : 1 ≤ k) :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ k) / (1 - z ^ k)) := by
  have hfun : (fun z : ℂ ↦ (1 + z ^ k) / (1 - z ^ k)) =
      fun z ↦ cayleyCaratheodoryKernel (z ^ k) := by
    ext z; simp [cayleyCaratheodoryKernel_apply]
  rw [hfun]
  exact isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo (differentiableOn_id.pow k)
      (pow_mapsTo_ball_zero_one hk), by simp [zero_pow (by omega : k ≠ 0)]⟩

/-- On `ball (0 : ℂ) 1`, `cayleySchwarzMap (fun w ↦ (1 + w ^ k) / (1 - w ^ k)) z = z ^ k`. -/
theorem cayleySchwarzMap_cayleyKernel_pow {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleySchwarzMap (fun w : ℂ ↦ (1 + w ^ k) / (1 - w ^ k)) z = z ^ k := by
  have hsub : (1 : ℂ) - z ^ k ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (pow_mapsTo_ball_zero_one hk hz))).ne_zero
  have hadd : (1 + z ^ k) / (1 - z ^ k) + 1 ≠ 0 := by
    rw [show (1 + z ^ k) / (1 - z ^ k) + 1 = 2 / (1 - z ^ k) by field_simp [hsub]; ring]
    exact div_ne_zero two_ne_zero hsub
  rw [cayleySchwarzMap_apply]; field_simp [hsub, hadd]; ring

/-- Taylor coefficients of `z ↦ (1 + z ^ k) / (1 - z ^ k)` at `0` for `k ≥ 1`. -/
theorem taylorCoeffZero_cayleyKernel_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ k) / (1 - z ^ k)) m =
      if k ∣ m then (if m = 0 then 1 else 2) else 0 := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if k ∣ n then (if n = 0 then (1 : ℂ) else 2) else 0) * z ^ n)
        ((1 + z ^ k) / (1 - z ^ k)) := fun z hz ↦ by
    have h0 := hasSum_comp_pow_on_ball hk (fun _ hw ↦ hasSum_cayleyCaratheodoryKernel hw) hz
    rw [cayleyCaratheodoryKernel_apply] at h0
    refine h0.congr_fun fun n ↦ ?_
    by_cases hkn : k ∣ n
    · have h0iff : n / k = 0 ↔ n = 0 :=
        ⟨fun hq ↦ by
          rcases hkn with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q (by omega)] at hq
          simp [hq],
         fun hn0 ↦ by simp [hn0]⟩
      simp [hkn, h0iff]
    · simp [hkn]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m

/-- Realization of `logDerivNormalized (gregoryExtremal k)` as
`gregoryKernel (cayleySchwarzMap p z)` for `p z = (1 + z ^ k) / (1 - z ^ k)`. -/
theorem gregoryExtremal_logDeriv_eq_caratheodory {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    logDerivNormalized (gregoryExtremal k) z =
      gregoryKernel (cayleySchwarzMap (fun w : ℂ ↦ (1 + w ^ k) / (1 - w ^ k)) z) := by
  rw [logDerivNormalized_gregoryExtremal hk hz, cayleySchwarzMap_cayleyKernel_pow hk hz]

/-- `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cayleyKernel_four :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) :=
  isNormalizedCaratheodory_cayleyKernel_pow (by decide)

/-- On `ball (0 : ℂ) 1`, `cayleySchwarzMap (fun w ↦ (1 + w ^ 4) / (1 - w ^ 4)) z = z ^ 4`. -/
theorem cayleySchwarzMap_cayleyKernel_four {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleySchwarzMap (fun w : ℂ ↦ (1 + w ^ 4) / (1 - w ^ 4)) z = z ^ 4 :=
  cayleySchwarzMap_cayleyKernel_pow (by decide) hz

/-- First Taylor coefficient of `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` at `0` vanishes. -/
theorem taylorCoeffZero_cayleyKernel_four_one :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 = 0 := by
  rw [taylorCoeffZero_cayleyKernel_pow (by decide)]; norm_num

/-- Second Taylor coefficient of `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` at `0` vanishes. -/
theorem taylorCoeffZero_cayleyKernel_four_two :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 = 0 := by
  rw [taylorCoeffZero_cayleyKernel_pow (by decide)]; norm_num

/-- Third Taylor coefficient of `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` at `0` vanishes. -/
theorem taylorCoeffZero_cayleyKernel_four_three :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 3 = 0 := by
  rw [taylorCoeffZero_cayleyKernel_pow (by decide)]; norm_num

/-- Fourth Taylor coefficient of `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` at `0` equals `2`. -/
theorem taylorCoeffZero_cayleyKernel_four_four :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 4 = 2 := by
  rw [taylorCoeffZero_cayleyKernel_pow (by decide)]; norm_num

/-- Fourth logarithmic coefficient of `gregoryExtremal 4` equals `1 / 16`. -/
theorem logCoeff_gregoryExtremal_four_four :
    logCoeff (gregoryExtremal 4) 4 = 1 / 16 := by
  rw [logCoeff_gregoryExtremal_self (by decide)]; norm_num

end GregoryExtremal

end Papers.arxiv_2306_02431

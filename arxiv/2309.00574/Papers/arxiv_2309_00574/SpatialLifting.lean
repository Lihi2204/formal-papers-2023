module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2309_00574.Nonlinearities

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Spatial ODE-to-PDE Lifting, Sharpness Witnesses, and Canonical Function-Space Bridges

Canonical `LocallyIntegrable` and Bochner `IntegrableOn` equivalence bridges, the stationary
spatial ODE shift reduction, the sign-power Carathéodory differential operator, time-independent
spatial ODE-to-PDE weak-solution lifting, and an explicit exponential-remainder sharpness witness
for the spatial Kiguradze–Kvinikadze integral condition under standard Lean axioms for
A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution
inequalities* (`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations & source correspondence (`sn-konkov-shishkov.tex`)
- **Section 1 & Section 2 canonical bridges** (`\label{sec1}`, lines 212–227; `\label{main}`,
  lines 470–520):
  `memLocLpSpace_one_iff_locallyIntegrable`, `isAdmissibleNonlinearity_one_iff`,
  `hasFiniteUpperTimeIntegral_iff_integrableOn`, `hasFiniteUpperSpaceIntegral_iff_integrableOn`,
  `hasInfiniteLowerIntegral_iff_not_integrableOn`.
- **Section 2, Remark 1 spatial lifting & sharpness** (`\label{R2.1}`,
  lines 573–606): `ode_shift_sub_initial`, `spatialSignPowerCoeff`,
  `isAdmissibleOperator_spatialSignPowerCoeff`, `sum_multiIndexFinset_spatialSignPowerCoeff`,
  `memLocLpSpace_const_time_init`, `const_time_init_last_nonneg`,
  `isGlobalWeakSolution_const_time_of_ode`, `not_isTrivialOnHalfSpace_const_time_of_pos`,
  `not_hasFiniteUpperSpaceIntegral_rpow_of_le`, `not_hasFiniteUpperSpaceIntegral_rpow_self`,
  `hasFiniteUpperSpaceIntegral_rpow_iff`, `hasFiniteUpperTimeIntegral_rpow_iff`,
  `expTaylorRemainder`, `isGlobalWeakSolution_spatial_rpow_self`,
  `not_isTrivialOnHalfSpace_spatial_rpow_self`, `exists_nontrivial_globalWeakSolution_rpow_self`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff
namespace Papers.arxiv_2309_00574

/-! ### 1. Canonical Local Lebesgue and Bochner Integral Equivalence Bridges -/
section CanonicalBridges

/-- Membership in $L_{1,\mathrm{loc}}(\mathbb{R}^n)$ via open balls centered at the origin is
equivalent to Mathlib's `LocallyIntegrable` with respect to Lebesgue volume. -/
lemma memLocLpSpace_one_iff_locallyIntegrable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLocLpSpace n 1 v ↔ LocallyIntegrable v volume := by
  rw [memLocLpSpace_one_iff_integrableOn, locallyIntegrable_iff]
  refine ⟨fun hv K hK ↦ ?_, fun hv r _ ↦
    (hv _ (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact (hv (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right r 1))).mono_set
    (hr.trans (Metric.ball_subset_ball (le_max_left r 1)))

/-- For $p = 1$, `IsAdmissibleNonlinearity 1 f` simplifies to monotonicity, convexity on
$[0, \infty)$, and strict positivity on $(0, \infty)$. -/
lemma isAdmissibleNonlinearity_one_iff {f : ℝ → ℝ} :
    IsAdmissibleNonlinearity 1 f ↔
      MonotoneOn f (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) f ∧ ∀ ζ : ℝ, 0 < ζ → 0 < f ζ := by
  have heq : (fun ζ : ℝ ↦ f (ζ ^ (1 / (1 : ℝ)))) = f :=
    funext fun ζ ↦ by rw [div_self one_ne_zero, Real.rpow_one]
  rw [isAdmissibleNonlinearity_iff, heq]; tauto

private lemma lintegral_ofReal_lt_top_iff_integrableOn {s : Set ℝ} {g : ℝ → ℝ}
    (hs : MeasurableSet s) (hg_cont : ContinuousOn g s) (hnn : ∀ x ∈ s, 0 ≤ g x) :
    (∫⁻ x in s, ENNReal.ofReal (g x)) < ⊤ ↔ IntegrableOn g s volume := by
  have hfin := hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem (μ := volume) hs hnn)
  exact ⟨fun hlt ↦ ⟨hg_cont.aestronglyMeasurable hs, hfin.mpr hlt⟩, fun hg ↦ hfin.mp hg.2⟩
private lemma continuousOn_upperQuotient {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (a b : ℝ) :
    ContinuousOn (fun ζ : ℝ ↦ ζ ^ a / (f ζ) ^ b) (Set.Ioi (1 : ℝ)) :=
  (continuousOn_id.rpow_const fun _ hζ ↦ Or.inl (zero_lt_one.trans hζ).ne').div
    ((hf.continuousOn.mono fun _ hζ ↦ (zero_lt_one.trans hζ).le).rpow_const fun _ hζ ↦
      Or.inl (hf.pos (zero_lt_one.trans hζ)).ne')
    fun _ hζ ↦ (Real.rpow_pos_of_pos (hf.pos (zero_lt_one.trans hζ)) b).ne'

/-- Bochner `IntegrableOn` characterization of `HasFiniteUpperTimeIntegral` for admissible $f$. -/
lemma hasFiniteUpperTimeIntegral_iff_integrableOn {k : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    HasFiniteUpperTimeIntegral k f ↔
      IntegrableOn (fun ζ : ℝ ↦ ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k))
        (Set.Ioi (1 : ℝ)) volume := by
  rw [hasFiniteUpperTimeIntegral_iff]
  exact lintegral_ofReal_lt_top_iff_integrableOn measurableSet_Ioi
    (continuousOn_upperQuotient hf _ _) fun _ hζ ↦
      div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hζ).le _)
        (Real.rpow_nonneg (hf.pos (zero_lt_one.trans hζ)).le _)

/-- Bochner `IntegrableOn` characterization of `HasFiniteUpperSpaceIntegral` (admissible $f$). -/
lemma hasFiniteUpperSpaceIntegral_iff_integrableOn {m : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    HasFiniteUpperSpaceIntegral m p f ↔
      IntegrableOn (fun ζ : ℝ ↦ ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))
        (Set.Ioi (1 : ℝ)) volume := by
  rw [hasFiniteUpperSpaceIntegral_iff]
  exact lintegral_ofReal_lt_top_iff_integrableOn measurableSet_Ioi
    (continuousOn_upperQuotient hf _ _) fun _ hζ ↦
      div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hζ).le _)
        (Real.rpow_nonneg (hf.pos (zero_lt_one.trans hζ)).le _)

/-- Bochner non-integrability characterization of `HasInfiniteLowerIntegral` (admissible $f$). -/
lemma hasInfiniteLowerIntegral_iff_not_integrableOn {p γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    HasInfiniteLowerIntegral γ f ↔
      ¬ IntegrableOn (fun r : ℝ ↦ f r / r ^ (1 + γ)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun r : ℝ ↦ f r / r ^ (1 + γ)) (Set.Ioo (0 : ℝ) 1) :=
    (hf.continuousOn.mono fun _ hr ↦ (Set.mem_Ioo.mp hr).1.le).div
      (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (Set.mem_Ioo.mp hr).1.ne')
      fun _ hr ↦ (Real.rpow_pos_of_pos (Set.mem_Ioo.mp hr).1 (1 + γ)).ne'
  have hlt := lintegral_ofReal_lt_top_iff_integrableOn measurableSet_Ioo hcont fun _ hr ↦
    div_nonneg (hf.nonneg (Set.mem_Ioo.mp hr).1.le)
      (Real.rpow_nonneg (Set.mem_Ioo.mp hr).1.le (1 + γ))
  rw [hasInfiniteLowerIntegral_iff, ← hlt, lt_top_iff_ne_top, not_not]
end CanonicalBridges

/-! ### 2. Spatial ODE Shift Lemma and Sign-Power Carathéodory Operator -/
section SignPowerOperator

private lemma iteratedDeriv_const_eq :
    ∀ (i : ℕ) (c r : ℝ), iteratedDeriv i (fun _ : ℝ ↦ c) r = if i = 0 then c else 0
  | 0, _, _ => by simp
  | i + 1, c, r => by
    rw [iteratedDeriv_succ',
      show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun x ↦ deriv_const x c,
      iteratedDeriv_const_eq i 0 r, ite_self]; simp
private lemma iteratedDeriv_sub_const_of_pos {i : ℕ} (hi : 1 ≤ i) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (c r : ℝ) :
    iteratedDeriv i (fun s ↦ w s - c) r = iteratedDeriv i w r := by
  have hcd_w : ContDiffAt ℝ i w r :=
    (hw.of_le (mod_cast le_top : (i : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffAt
  change iteratedDeriv i (w - fun _ ↦ c) r = _
  rw [iteratedDeriv_sub hcd_w contDiff_const.contDiffAt, iteratedDeriv_const_eq i c r,
    ite_eq_right_iff.mpr (by omega), sub_zero]

/-- Shifting $w$ satisfying $w^{(m)}(r) \ge f(w(r)^{1/p})$, $w(0) > 0$, $w \ge w(0)$ on
$[0,\infty)$, and $w^{(i)}(0) = 0$ ($1 \le i < m$) by $v(r) = w(r) - w(0)$ yields
$v^{(i)}(0) = 0$ ($i < m$), $v \ge 0$ on $[0,\infty)$, and $v^{(m)}(r) \ge f(v(r)^{1/p})$. -/
lemma ode_shift_sub_initial {m : ℕ} {p : ℝ} {f w : ℝ → ℝ} (hm : 1 ≤ m)
    (hf_mono : MonotoneOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0))
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hw0 : 0 < w 0) (hw_ge : ∀ r : ℝ, 0 ≤ r → w 0 ≤ w r)
    (hw_init : ∀ i : ℕ, 1 ≤ i → i < m → iteratedDeriv i w 0 = 0)
    (hw_ode : ∀ r : ℝ, 0 < r → f (w r ^ (1 / p)) ≤ iteratedDeriv m w r) :
    (∀ i : ℕ, i < m → iteratedDeriv i (fun r ↦ w r - w 0) 0 = 0) ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ w r - w 0) ∧
      (∀ r : ℝ, 0 < r → f ((w r - w 0) ^ (1 / p)) ≤ iteratedDeriv m (fun s ↦ w s - w 0) r) := by
  refine ⟨fun i hi ↦ ?_, fun r hr ↦ sub_nonneg.mpr (hw_ge r hr), fun r hr ↦ ?_⟩
  · cases i with
    | zero => simp
    | succ j =>
      rw [iteratedDeriv_sub_const_of_pos (Nat.succ_pos j) hw]
      exact hw_init (j + 1) (Nat.succ_pos j) hi
  · rw [iteratedDeriv_sub_const_of_pos hm hw]
    exact (hf_mono (sub_nonneg.mpr (hw_ge r hr.le)) (hw0.le.trans (hw_ge r hr.le))
      (sub_le_self (w r) hw0.le)).trans (hw_ode r hr)

/-- Carathéodory coefficient family for the directional sign-power operator
$\mathcal{L} u = - \partial_{x_{j_0}}^m (|u|^p (\mathrm{sign}\, x_{j_0})^m)$ of order $m$. -/
noncomputable def spatialSignPowerCoeff (n m : ℕ) (j₀ : Fin n) (p : ℝ) (α : Fin n → ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ → ℝ → ℝ :=
  fun z ζ ↦ if α = Pi.single j₀ m then -(if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m * |ζ| ^ p else 0

lemma spatialSignPowerCoeff_def (n m : ℕ) (j₀ : Fin n) (p : ℝ) (α : Fin n → ℕ) :
    spatialSignPowerCoeff n m j₀ p α = fun z ζ ↦
      if α = Pi.single j₀ m then -(if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m * |ζ| ^ p else 0 :=
  by rfl
@[grind =] lemma spatialSignPowerCoeff_apply (n m : ℕ) (j₀ : Fin n) (p : ℝ) (α : Fin n → ℕ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    spatialSignPowerCoeff n m j₀ p α z ζ =
      if α = Pi.single j₀ m then -(if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m * |ζ| ^ p else 0 :=
  by rfl
@[simp, grind =] lemma spatialSignPowerCoeff_single {n : ℕ} (m : ℕ) (j₀ : Fin n) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    spatialSignPowerCoeff n m j₀ p (Pi.single j₀ m) z ζ =
      -(if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m * |ζ| ^ p := by simp [spatialSignPowerCoeff_apply]
@[simp] lemma spatialSignPowerCoeff_of_ne {n m : ℕ} {j₀ : Fin n} {p : ℝ} {α : Fin n → ℕ}
    (hα : α ≠ Pi.single j₀ m) (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    spatialSignPowerCoeff n m j₀ p α z ζ = 0 := by simp [spatialSignPowerCoeff_apply, hα]

private lemma continuous_euclideanCoord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (continuous_apply j).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- `spatialSignPowerCoeff n m j₀ p` is an admissible $m$-th order Carathéodory operator with
growth constant $A = 1$ and exponent $p > 0$. -/
lemma isAdmissibleOperator_spatialSignPowerCoeff {n m : ℕ} (j₀ : Fin n) {p : ℝ} (hp : 0 < p) :
    IsAdmissibleOperator n m 1 p (spatialSignPowerCoeff n m j₀ p) := by
  rw [isAdmissibleOperator_iff]; intro α _; by_cases hα : α = Pi.single j₀ m
  · subst hα; refine ⟨fun ζ ↦ ?_, Eventually.of_forall fun z ↦ ?_,
      Eventually.of_forall fun z ζ ↦ ?_⟩
    · simp only [spatialSignPowerCoeff_single]
      exact (((Measurable.ite (measurableSet_Ici.preimage
        (((continuous_euclideanCoord j₀).comp continuous_fst).measurable))
          measurable_const measurable_const).pow_const m).neg.mul_const (|ζ| ^ p)
            ).aestronglyMeasurable
    · simpa only [spatialSignPowerCoeff_def, ↓reduceIte] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).const_mul _
    · have habs1 : |(if 0 ≤ z.1 j₀ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [one_mul, spatialSignPowerCoeff_single, abs_mul, abs_neg, abs_pow, habs1, one_pow,
        one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ζ) p)]
  · refine ⟨fun _ ↦ by simp [hα, aestronglyMeasurable_const],
      Eventually.of_forall fun _ ↦ by simp [spatialSignPowerCoeff_def, hα, continuous_const],
      Eventually.of_forall fun z ζ ↦ by
        rw [spatialSignPowerCoeff_of_ne hα, abs_zero, one_mul]
        exact Real.rpow_nonneg (abs_nonneg ζ) p⟩

/-- Summing `spatialSignPowerCoeff` over $|\alpha| = m$ isolates the pure directional derivative
along coordinate $j_0$. -/
lemma sum_multiIndexFinset_spatialSignPowerCoeff {n m : ℕ} (j₀ : Fin n) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * spatialSignPowerCoeff n m j₀ p α z ζ * spatialMultiDeriv α φ z =
      -((-1 : ℝ) ^ m * (if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m * |ζ| ^ p *
        spatialMultiDeriv (Pi.single j₀ m) φ z) := by
  rw [Finset.sum_eq_single (Pi.single j₀ m)]
  · rw [spatialSignPowerCoeff_single]; ring
  · intro α _ hne; simp [hne]
  · intro hnot; exact absurd (single_mem_multiIndexFinset j₀ m) hnot
end SignPowerOperator

/-! ### 3. Time-Independent Spatial ODE-to-PDE Weak-Solution Lifting -/
section SpatialLifting

private lemma restrict_upperHalfSpace_eq_prod (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (upperHalfSpace n) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [upperHalfSpace_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
private lemma memLocLpHalfSpace_of_continuous (n : ℕ) (q : ℝ≥0∞)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : Continuous u) : MemLocLpHalfSpace n q u := by
  rw [memLocLpHalfSpace_iff]; intro r _
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) r).exists_bound_of_continuousOn
      hu.continuousOn
  have hsub : scaledCylinder n r 1 ⊆ Metric.closedBall 0 r := fun z hz ↦ by
    rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩; rw [Real.rpow_one] at hz2_lt
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hz1.le ((abs_of_pos hz2_pos).trans_le hz2_lt.le)
  have : IsFiniteMeasure (volume.restrict (scaledCylinder n r 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_scaledCylinder_lt_top n r 1⟩
  exact (memLp_top_of_bound hu.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (measurableSet_scaledCylinder n r 1) fun z hz ↦ hC z (hsub hz))).mono_exponent le_top
private lemma contDiff_iteratedDeriv_top (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [show iteratedDeriv m (iteratedDeriv k g) = iteratedDeriv (m + k) g from
      funext fun _ ↦ by simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
    exact hg.differentiable_iteratedDeriv (m + k) (mod_cast ENat.natCast_lt_top (m + k))
private lemma hasCompactSupport_iteratedDeriv :
    ∀ (k : ℕ) {g : ℝ → ℝ}, HasCompactSupport g → HasCompactSupport (iteratedDeriv k g)
  | 0, _, hg => by simpa only [iteratedDeriv_zero] using hg
  | k + 1, _, hg => by rw [iteratedDeriv_succ]; exact (hasCompactSupport_iteratedDeriv k hg).deriv
private lemma ibp_Ioi_one {w g : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    (∫ t in Set.Ioi (0 : ℝ), -(w t * deriv g t)) =
      w 0 * g 0 + ∫ t in Set.Ioi (0 : ℝ), deriv w t * g t := by
  let P : ℝ → ℝ := fun t ↦ w t * g t
  have hP_cd : ContDiff ℝ 1 P :=
    (hw.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).mul (hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
  have hftc := (hg_supp.mul_left : HasCompactSupport P).integral_Ioi_deriv_eq hP_cd 0
  have hdw : Continuous (deriv w) := by
    simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top 1 hw).continuous
  have hdg : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top 1 hg_cd).continuous
  have hderiv_eq : ∀ t : ℝ, deriv P t = deriv w t * g t + w t * deriv g t := fun t ↦
    deriv_mul (hw.differentiable (by simp) t) (hg_cd.differentiable (by simp) t)
  have hsum : (∫ t in Set.Ioi (0 : ℝ), deriv P t) =
      (∫ t in Set.Ioi (0 : ℝ), deriv w t * g t) + ∫ t in Set.Ioi (0 : ℝ), w t * deriv g t := by
    simp_rw [hderiv_eq]
    exact integral_add
      (((hdw.mul hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left).integrableOn)
      (((hw.continuous.mul hdg).integrable_of_hasCompactSupport
        hg_supp.deriv.mul_left).integrableOn)
  dsimp [P] at hftc
  linarith [integral_neg (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fun t ↦ w t * deriv g t)]
private lemma ibp_Ioi :
    ∀ (k : ℕ) {w g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) w → ContDiff ℝ (⊤ : ℕ∞) g →
      HasCompactSupport g → (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * w t * iteratedDeriv k g t) =
        (∑ i : Fin k,
          (-1 : ℝ) ^ (i : ℕ) * iteratedDeriv (k - 1 - (i : ℕ)) w 0 * iteratedDeriv (i : ℕ) g 0) +
        ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k w t * g t
  | 0, _, _, _, _, _ => by simp
  | k + 1, w, g, hw, hg_cd, hg_supp => by
    have h1 := ibp_Ioi_one hw (contDiff_iteratedDeriv_top k hg_cd)
      (hasCompactSupport_iteratedDeriv k hg_supp)
    have hlhs : (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (k + 1) * w t * iteratedDeriv (k + 1) g t) =
        (-1 : ℝ) ^ k * ∫ t in Set.Ioi (0 : ℝ), -(w t * deriv (iteratedDeriv k g) t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [iteratedDeriv_succ, pow_succ]; ring
    have hmul : (-1 : ℝ) ^ k * (∫ t in Set.Ioi (0 : ℝ), deriv w t * iteratedDeriv k g t) =
        ∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * deriv w t * iteratedDeriv k g t := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hdw : ContDiff ℝ (⊤ : ℕ∞) (deriv w) := by
      simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv_top 1 hw
    rw [hlhs, h1, mul_add, hmul, ibp_Ioi k hdw hg_cd hg_supp, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self,
      iteratedDeriv_zero, ← iteratedDeriv_succ']
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by
      rw [show k - 1 - (i : ℕ) + 1 = k - (i : ℕ) by omega]]; ring
private lemma integrable_sign_pow_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : ℕ)
    {c : α → ℝ} (hc : Measurable c) {g₁ g₂ : α → ℝ} (hg : Integrable (fun x ↦ g₁ x * g₂ x) μ) :
    Integrable
      (fun x ↦ (-1 : ℝ) ^ m * (if 0 ≤ c x then (1 : ℝ) else -1) ^ m * g₁ x * g₂ x) μ := by
  have hsign : Measurable (fun x ↦ if 0 ≤ c x then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_Ici.preimage hc) measurable_const measurable_const
  refine (hg.mono (((hsign.pow_const m).const_mul ((-1 : ℝ) ^ m)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have habs : |(if 0 ≤ c x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
    habs, one_pow, one_mul, one_mul]
private lemma integral_eq_Iio_add_Ioi {F : ℝ → ℝ} (hF : Integrable F volume) :
    (∫ s, F s) = (∫ s in Set.Iio (0 : ℝ), F s) + ∫ s in Set.Ioi (0 : ℝ), F s := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hF.integrableOn hF.integrableOn,
    setIntegral_congr_set Iio_ae_eq_Iic]
private lemma ibp_sign_abs_real {m : ℕ} {v g : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_init : ∀ i : ℕ, i < m → iteratedDeriv i v 0 = 0)
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    (∫ s : ℝ, (-1 : ℝ) ^ m * (if 0 ≤ s then (1 : ℝ) else -1) ^ m * v |s| *
      iteratedDeriv m g s) = ∫ s : ℝ, iteratedDeriv m v |s| * g s := by
  let L : ℝ → ℝ := fun s ↦
    (-1 : ℝ) ^ m * (if 0 ≤ s then (1 : ℝ) else -1) ^ m * v |s| * iteratedDeriv m g s
  let R : ℝ → ℝ := fun s ↦ iteratedDeriv m v |s| * g s
  have hL_int : Integrable L volume := integrable_sign_pow_mul m measurable_id
    (((hv.continuous.comp continuous_abs).mul
      (contDiff_iteratedDeriv_top m hg_cd).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv m hg_supp).mul_left)
  have hR_int : Integrable R volume :=
    (((contDiff_iteratedDeriv_top m hv).continuous.comp continuous_abs).mul
      hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left
  have hpos : (∫ s in Set.Ioi (0 : ℝ), L s) = ∫ s in Set.Ioi (0 : ℝ), R s := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ show L s =
          (-1 : ℝ) ^ m * v s * iteratedDeriv m g s by
          dsimp [L]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.le h, one_pow, mul_one, abs_of_pos hs],
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ show R s = iteratedDeriv m v s * g s by
        dsimp [R]; rw [abs_of_pos hs], ibp_Ioi m hv hg_cd hg_supp,
      Finset.sum_eq_zero fun i _ ↦ by rw [hv_init _ (by omega), mul_zero, zero_mul], zero_add]
  have hneg : (∫ s in Set.Iio (0 : ℝ), L s) = ∫ s in Set.Iio (0 : ℝ), R s := by
    let h : ℝ → ℝ := fun r ↦ g (-r)
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := hg_cd.comp contDiff_neg
    have hh_supp : HasCompactSupport h := hg_supp.comp_homeomorph (Homeomorph.neg ℝ)
    have hic (F : ℝ → ℝ) : (∫ s in Set.Iic (0 : ℝ), F s) = ∫ r in Set.Ioi (0 : ℝ), F (-r) := by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) F).symm
    have hneg_L : (∫ s in Set.Iio (0 : ℝ), L s) =
        ∫ r in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ m * v r * iteratedDeriv m h r := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic, hic L]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_neg : -r < 0 := neg_lt_zero.mpr hr
      have hm_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hcomp := iteratedDeriv_comp_neg m g r; simp only [smul_eq_mul] at hcomp
      dsimp [L]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hr_neg), hm_sq, one_mul,
        abs_of_neg hr_neg, neg_neg, show iteratedDeriv m g (-r) =
          (-1 : ℝ) ^ m * iteratedDeriv m h r by rw [hcomp, ← mul_assoc, hm_sq, one_mul]]; ring
    have hneg_R : (∫ s in Set.Iio (0 : ℝ), R s) =
        ∫ r in Set.Ioi (0 : ℝ), iteratedDeriv m v r * h r := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic, hic R]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        dsimp [R, h]; rw [abs_neg, abs_of_pos hr]
    rw [hneg_L, hneg_R, ibp_Ioi m hv hh_cd hh_supp,
      Finset.sum_eq_zero fun i _ ↦ by rw [hv_init _ (by omega), mul_zero, zero_mul], zero_add]
  rw [integral_eq_Iio_add_Ioi hL_int, integral_eq_Iio_add_Ioi hR_int, hneg, hpos]
private lemma iteratedDeriv_comp_const_add :
    ∀ (k : ℕ) (F : ℝ → ℝ) (a x : ℝ),
      iteratedDeriv k (fun t ↦ F (a + t)) x = iteratedDeriv k F (a + x)
  | 0, _, _, _ => by simp
  | k + 1, F, a, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun t ↦ F (a + t)) = fun y ↦ iteratedDeriv k F (a + y) from
        funext fun y ↦ iteratedDeriv_comp_const_add k F a y, deriv_comp_const_add]
private lemma integral_spatialSignPower_ibp {n m : ℕ} (j₀ : Fin n) {v : ℝ → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv_init : ∀ i : ℕ, i < m → iteratedDeriv i v 0 = 0)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      (-1 : ℝ) ^ m * (if 0 ≤ x j₀ then (1 : ℝ) else -1) ^ m * v |x j₀| *
        spatialPartialDeriv (Pi.single j₀ m) ψ x) =
    ∫ x : EuclideanSpace ℝ (Fin n), iteratedDeriv m v |x j₀| * ψ x := by
  cases n with
  | zero => exact Fin.elim0 j₀
  | succ n' =>
    let e : ℝ × (Fin n' → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n' + 1)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) j₀).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ))
    have he_mp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) j₀).symm.trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n' + 1))).symm
    have he_decomp : ∀ (s : ℝ) (y : Fin n' → ℝ),
        e (s, y) = e (0, y) + s • EuclideanSpace.single j₀ (1 : ℝ) := fun s y ↦ by
      ext i; revert i; rw [j₀.forall_iff_succAbove]
      exact ⟨by simp [e], fun k ↦ by simp [e, j₀.succAbove_ne k]⟩
    have he_coord : ∀ (s : ℝ) (y : Fin n' → ℝ), (e (s, y)) j₀ = s := fun s y ↦ by simp [e]
    let FL : EuclideanSpace ℝ (Fin (n' + 1)) → ℝ := fun x ↦
      (-1 : ℝ) ^ m * (if 0 ≤ x j₀ then (1 : ℝ) else -1) ^ m * v |x j₀| *
        spatialPartialDeriv (Pi.single j₀ m) ψ x
    let FR : EuclideanSpace ℝ (Fin (n' + 1)) → ℝ := fun x ↦ iteratedDeriv m v |x j₀| * ψ x
    have hFL_int : Integrable FL volume :=
      integrable_sign_pow_mul m (continuous_euclideanCoord j₀).measurable
        (((hv.continuous.comp (continuous_euclideanCoord j₀).abs).mul
          (contDiff_spatialPartialDeriv (Pi.single j₀ m) hψ_cd).continuous
            ).integrable_of_hasCompactSupport
          (hasCompactSupport_spatialPartialDeriv (Pi.single j₀ m) hψ_supp).mul_left)
    have hFR_int : Integrable FR volume :=
      (((contDiff_iteratedDeriv_top m hv).continuous.comp
        (continuous_euclideanCoord j₀).abs).mul hψ_cd.continuous).integrable_of_hasCompactSupport
          hψ_supp.mul_left
    have hFL_comp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hFL_int
    have hFR_comp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hFR_int
    rw [← he_mp.integral_comp e.measurableEmbedding FL,
      ← he_mp.integral_comp e.measurableEmbedding FR, Measure.volume_eq_prod,
      integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
      integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    let gy : ℝ → ℝ := fun s ↦ ψ (e (0, y) + s • EuclideanSpace.single j₀ (1 : ℝ))
    have hgy_eq : ∀ s : ℝ, gy s = ψ (e (s, y)) := fun s ↦ by dsimp [gy]; rw [← he_decomp]
    have hgy_cd : ContDiff ℝ (⊤ : ℕ∞) gy :=
      hψ_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n' + 1)))
    have hgy_supp : HasCompactSupport gy :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun s hs ↦ by
          have habs : |s| < R := (Real.norm_eq_abs s).symm.trans_lt <| (he_coord s y ▸
            PiLp.norm_apply_le (e (s, y)) j₀).trans_lt <| mem_ball_zero_iff.mp <|
              hR (subset_tsupport ψ (by simpa only [Function.mem_support, hgy_eq] using hs))
          exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
    have hderiv_eq : ∀ s : ℝ, spatialPartialDeriv (Pi.single j₀ m) ψ (e (s, y)) =
        iteratedDeriv m gy s := fun s ↦ by
      rw [spatialPartialDeriv_single, show (fun r : ℝ ↦
          ψ (e (s, y) + r • EuclideanSpace.single j₀ (1 : ℝ))) = fun r : ℝ ↦ gy (s + r) from
        funext fun r ↦ by dsimp [gy]; rw [he_decomp s y, add_assoc, ← add_smul],
        iteratedDeriv_comp_const_add m gy s 0, add_zero]
    calc (∫ s : ℝ, FL (e (s, y)))
      _ = ∫ s : ℝ, (-1 : ℝ) ^ m * (if 0 ≤ s then (1 : ℝ) else -1) ^ m * v |s| *
            iteratedDeriv m gy s :=
          integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp [FL]; rw [he_coord, hderiv_eq])
      _ = ∫ s : ℝ, iteratedDeriv m v |s| * gy s := ibp_sign_abs_real hv hv_init hgy_cd hgy_supp
      _ = ∫ s : ℝ, FR (e (s, y)) :=
          integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp [FR]; rw [he_coord, hgy_eq])
private lemma weak_form_const_time_identity {n k m : ℕ} (hk : 1 ≤ k) (j₀ : Fin n) {p : ℝ}
    (hp : 0 < p) {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ v r)
    (hv_init : ∀ i : ℕ, i < m → iteratedDeriv i v 0 = 0)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) :
    (∫ z in upperHalfSpace n,
      (-1 : ℝ) ^ k * ((v |z.1 j₀|) ^ (1 / p)) * timeIteratedDeriv k φ z) -
      (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * spatialSignPowerCoeff n m j₀ p α z ((v |z.1 j₀|) ^ (1 / p)) *
          spatialMultiDeriv α φ z) =
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
      (if k - 1 - (i : ℕ) = 0 then (v |x j₀|) ^ (1 / p) else 0) *
        timeIteratedDeriv (i : ℕ) φ (x, 0)) +
      (∫ z in upperHalfSpace n, iteratedDeriv m v |z.1 j₀| * φ z) := by
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ (v |z.1 j₀|) ^ (1 / p)
  have hu_cont : Continuous u :=
    (Real.continuous_rpow_const (one_div_pos.mpr hp).le).comp
      (hv.continuous.comp ((continuous_euclideanCoord j₀).comp continuous_fst).abs)
  have hu1 := memLocLpHalfSpace_of_continuous n 1 hu_cont
  have hup := memLocLpHalfSpace_of_continuous n (ENNReal.ofReal p) hu_cont
  have hrpow_p : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, |u z| ^ p = v |z.1 j₀| := fun z ↦ by
    have hvz : 0 ≤ v |z.1 j₀| := hv_nn |z.1 j₀| (abs_nonneg _)
    dsimp [u]
    rw [abs_of_nonneg (Real.rpow_nonneg hvz (1 / p)), ← Real.rpow_mul hvz,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have htemp : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) =
      ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
        (if k - 1 - (i : ℕ) = 0 then (v |x j₀|) ^ (1 / p) else 0) *
          timeIteratedDeriv (i : ℕ) φ (x, 0) := by
    have hint_t : IntegrableOn (fun z ↦ (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z)
        (upperHalfSpace n) volume :=
      ((hu1.integrableOn_mul_of_hasCompactSupport (continuous_timeIteratedDeriv k hφ_cd)
        (hasCompactSupport_timeIteratedDeriv k hφ_supp)).const_mul ((-1 : ℝ) ^ k)).congr
          (Eventually.of_forall fun _ ↦ by ring)
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    have htslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ φ (x, s)) :=
      hφ_cd.comp (contDiff_const.prodMk contDiff_id)
    have htslice_supp : HasCompactSupport (fun s : ℝ ↦ φ (x, s)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_snd) fun t ht ↦
        ⟨(x, t), subset_tsupport _ ht, rfl⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ show
        (-1 : ℝ) ^ k * u (x, t) * timeIteratedDeriv k φ (x, t) =
          (-1 : ℝ) ^ k * (fun _ : ℝ ↦ (v |x j₀|) ^ (1 / p)) t *
            iteratedDeriv k (fun s ↦ φ (x, s)) t by dsimp [u]; rw [timeIteratedDeriv_def],
      ibp_Ioi k contDiff_const htslice_cd htslice_supp,
      setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ by
        rw [iteratedDeriv_const_eq k _ t, ite_eq_right_iff.mpr (by omega), zero_mul], add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [iteratedDeriv_const_eq (k - 1 - (i : ℕ)) _ 0, timeIteratedDeriv_def]
  have hspat : -(∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * spatialSignPowerCoeff n m j₀ p α z (u z) * spatialMultiDeriv α φ z) =
      ∫ z in upperHalfSpace n, iteratedDeriv m v |z.1 j₀| * φ z := by
    have ha := isAdmissibleOperator_spatialSignPowerCoeff (n := n) (m := m) j₀ hp
    have hint_s : IntegrableOn (fun z ↦ (-1 : ℝ) ^ m * (if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m *
        v |z.1 j₀| * spatialMultiDeriv (Pi.single j₀ m) φ z) (upperHalfSpace n) volume :=
      (((ha.integrableOn_mul_of_hasCompactSupport hp (single_mem_multiIndexFinset j₀ m) hup
        (continuous_spatialMultiDeriv (Pi.single j₀ m) hφ_cd)
        (hasCompactSupport_spatialMultiDeriv (Pi.single j₀ m) hφ_supp)).const_mul
          ((-1 : ℝ) ^ m)).neg).congr (Eventually.of_forall fun z ↦ by
            simp only [Pi.neg_apply, spatialSignPowerCoeff_single, hrpow_p z]; ring)
    have hsum_eq : (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * spatialSignPowerCoeff n m j₀ p α z (u z) * spatialMultiDeriv α φ z) =
        -(∫ z in upperHalfSpace n, (-1 : ℝ) ^ m * (if 0 ≤ z.1 j₀ then (1 : ℝ) else -1) ^ m *
          v |z.1 j₀| * spatialMultiDeriv (Pi.single j₀ m) φ z) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun (measurableSet_upperHalfSpace n) fun z _ ↦ by
        rw [sum_multiIndexFinset_spatialSignPowerCoeff, hrpow_p z]
    have hvm_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        iteratedDeriv m v |z.1 j₀|) :=
      (contDiff_iteratedDeriv_top m hv).continuous.comp
        ((continuous_euclideanCoord j₀).comp continuous_fst).abs
    have hint_rhs := (memLocLpHalfSpace_of_continuous n 1
      hvm_cont).integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp
    rw [hsum_eq, neg_neg, restrict_upperHalfSpace_eq_prod n,
      integral_prod_symm _ (by rwa [← restrict_upperHalfSpace_eq_prod n]),
      integral_prod_symm _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (x, t)) :=
      hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hslice_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (x, t)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst) fun x hx ↦
        ⟨(x, t), subset_tsupport _ hx, rfl⟩
    simpa only [spatialMultiDeriv_def] using
      integral_spatialSignPower_ibp j₀ hv hv_init hslice_cd hslice_supp
  dsimp [u] at htemp hspat; linarith

/-- Initial traces $u_0(x) = v(|x_{j_0}|)^{1/p}$ and $u_i(x) = 0$ ($i \ge 1$) of a continuous
stationary profile belong to $L_{1,\mathrm{loc}}(\mathbb{R}^n)$ for $p > 0$. -/
lemma memLocLpSpace_const_time_init {n k : ℕ} (j₀ : Fin n) {p : ℝ} {v : ℝ → ℝ}
    (hp : 0 < p) (hv : Continuous v) (i : Fin k) :
    MemLocLpSpace n 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ if (i : ℕ) = 0 then (v |x j₀|) ^ (1 / p) else 0) := by
  rw [memLocLpSpace_one_iff_locallyIntegrable]; by_cases hi : (i : ℕ) = 0
  · simp only [hi, ↓reduceIte]
    exact ((Real.continuous_rpow_const (one_div_pos.mpr hp).le).comp
      (hv.comp (continuous_euclideanCoord j₀).abs)).locallyIntegrable
  · simp only [hi, ↓reduceIte]; exact continuous_const.locallyIntegrable

/-- The highest-order initial trace $u_{k-1}$ of the stationary profile is nonnegative on
$\mathbb{R}^n$ whenever $v \ge 0$ on $[0, \infty)$. -/
lemma const_time_init_last_nonneg {n k : ℕ} (hk : 1 ≤ k) (j₀ : Fin n) {p : ℝ} {v : ℝ → ℝ}
    (hv_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ v r) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (fun (i : Fin k) (y : EuclideanSpace ℝ (Fin n)) ↦
      if (i : ℕ) = 0 then (v |y j₀|) ^ (1 / p) else 0)
      ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x := by
  dsimp only; split_ifs
  · exact Real.rpow_nonneg (hv_nn |x j₀| (abs_nonneg _)) (1 / p)
  · exact le_rfl

/-- Time-independent spatial ODE-to-PDE weak-solution lifting: if $k \ge 1$, $p > 0$,
$v \in C^\infty(\mathbb{R})$ satisfies $v \ge 0$ on $[0, \infty)$, $v^{(i)}(0) = 0$ for $i < m$,
and $v^{(m)}(r) \ge f(v(r)^{1/p})$ for $r > 0$ with $f$ continuous on $[0, \infty)$, then
$u(x, t) = v(|x_{j_0}|)^{1/p}$ is a global weak solution for `spatialSignPowerCoeff n m j₀ p`. -/
lemma isGlobalWeakSolution_const_time_of_ode {n k m : ℕ} (hk : 1 ≤ k) (j₀ : Fin n) {p : ℝ}
    (hp : 0 < p) {v f : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ v r) (hv_init : ∀ i : ℕ, i < m → iteratedDeriv i v 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hode : ∀ r : ℝ, 0 < r → f (v r ^ (1 / p)) ≤ iteratedDeriv m v r) :
    IsGlobalWeakSolution n k m p (spatialSignPowerCoeff n m j₀ p)
      (fun i x ↦ if (i : ℕ) = 0 then (v |x j₀|) ^ (1 / p) else 0) f
      (fun z ↦ (v |z.1 j₀|) ^ (1 / p)) := by
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ (v |z.1 j₀|) ^ (1 / p)
  have hu_cont : Continuous u := (Real.continuous_rpow_const (one_div_pos.mpr hp).le).comp
    (hv.continuous.comp ((continuous_euclideanCoord j₀).comp continuous_fst).abs)
  have huf := memLocLpHalfSpace_of_continuous n 1
    (hf_cont.comp_continuous hu_cont.abs fun z ↦ abs_nonneg (u z))
  have hode_nn : ∀ r : ℝ, 0 ≤ r → f (v r ^ (1 / p)) ≤ iteratedDeriv m v r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hc_lhs : ContinuousOn (fun s : ℝ ↦ f (v s ^ (1 / p))) (Set.Ici 0) :=
        hf_cont.comp ((Real.continuous_rpow_const (one_div_pos.mpr hp).le).comp
          hv.continuous).continuousOn fun s hs ↦ Real.rpow_nonneg (hv_nn s hs) (1 / p)
      have hc_rhs := (contDiff_iteratedDeriv_top m hv).continuous.continuousOn (s := Set.Ici 0)
      exact le_of_tendsto_of_tendsto
        ((hc_lhs 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self)
        ((hc_rhs 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self)
        (eventually_nhdsWithin_of_forall fun s hs ↦ hode s hs)
    · exact hode r hr_pos
  refine isGlobalWeakSolution_iff.mpr ⟨memLocLpHalfSpace_of_continuous n 1 hu_cont,
    memLocLpHalfSpace_of_continuous n (ENNReal.ofReal p) hu_cont, huf,
    fun φ hφ_cd hφ_supp hφ_nn ↦ ?_⟩
  rw [weak_form_const_time_identity hk j₀ hp hv hv_nn hv_init hφ_cd hφ_supp]
  have hvm_cont := (contDiff_iteratedDeriv_top m hv).continuous.comp
    ((continuous_euclideanCoord j₀).comp (continuous_fst (Y := ℝ))).abs
  have hmono : (∫ z in upperHalfSpace n, f |u z| * φ z) ≤
      ∫ z in upperHalfSpace n, iteratedDeriv m v |z.1 j₀| * φ z :=
    setIntegral_mono_on (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
      ((memLocLpHalfSpace_of_continuous n 1 hvm_cont).integrableOn_mul_of_hasCompactSupport
        hφ_cd.continuous hφ_supp) (measurableSet_upperHalfSpace n) fun z _ ↦ by
        rw [show |u z| = v |z.1 j₀| ^ (1 / p) from
          abs_of_nonneg (Real.rpow_nonneg (hv_nn |z.1 j₀| (abs_nonneg _)) (1 / p))]
        exact mul_le_mul_of_nonneg_right (hode_nn |z.1 j₀| (abs_nonneg _)) (hφ_nn z)
  linarith

/-- Any continuous profile $v$ taking a strictly positive value on $(0, \infty)$ lifts to a
non-trivial stationary function $(x, t) \mapsto v(|x_{j_0}|)^{1/p}$ on $\mathbb{R}_+^{n+1}$. -/
lemma not_isTrivialOnHalfSpace_const_time_of_pos {n : ℕ} (j₀ : Fin n) {p : ℝ}
    {v : ℝ → ℝ} (hv : Continuous v) (hne : ∃ r : ℝ, 0 < r ∧ 0 < v r) :
    ¬ IsTrivialOnHalfSpace n (fun z ↦ (v |z.1 j₀|) ^ (1 / p)) := by
  rcases hne with ⟨r₀, hr₀, hvr₀⟩; intro htriv
  rw [isTrivialOnHalfSpace_iff, Filter.EventuallyEq,
    ae_restrict_iff' (measurableSet_upperHalfSpace n)] at htriv
  let x₀ : EuclideanSpace ℝ (Fin n) := r₀ • EuclideanSpace.single j₀ (1 : ℝ)
  have hx₀_pos : 0 < v |x₀ j₀| := (show |x₀ j₀| = r₀ by simp [x₀, abs_of_pos hr₀]) ▸ hvr₀
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioi.preimage (hv.comp (continuous_euclideanCoord j₀).abs)) x₀ hx₀_pos
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.ball x₀ ε ×ˢ Set.Ioo (0 : ℝ) 1
  let N : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    {z | ¬(z ∈ upperHalfSpace n → (v |z.1 j₀|) ^ (1 / p) = 0)}
  have hS_zero : volume S = 0 := measure_mono_null (show S ⊆ N from fun z hz h ↦
    (Real.rpow_pos_of_pos (hε_sub hz.1) (1 / p)).ne' (h (mem_upperHalfSpace.mpr hz.2.1)))
      (ae_iff.mp htriv)
  have hS_pos : 0 < volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (measure_ball_pos volume x₀ hε_pos).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact hS_pos.ne' hS_zero
end SpatialLifting

/-! ### 4. Borderline $q = p$ Sharpness Witness for the Spatial Integral Condition -/
section SpatialSharpnessWitness

private lemma lintegral_Ioi_rpow_eq_top_of_ge {a c : ℝ} (ha : -1 ≤ a) (hc : 0 < c) :
    (∫⁻ x in Set.Ioi c, ENNReal.ofReal (x ^ a)) = ⊤ := by
  by_contra hlt
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ a) (Set.Ioi c) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hc.trans hx).ne'
  exact not_integrableOn_Ioi_rpow_of_neg_one_le ha ⟨hcont.aestronglyMeasurable measurableSet_Ioi,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi
      fun _ hx ↦ Real.rpow_nonneg (hc.trans hx).le a)).mpr (lt_top_iff_ne_top.mpr hlt)⟩
private lemma not_lintegral_upper_rpow_lt_top {d : ℕ} {r q : ℝ} (hqr : q ≤ r) :
    ¬ (∫⁻ ζ in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (ζ ^ (r / d - 1) / (ζ ^ q) ^ ((1 : ℝ) / d))) < ⊤ := by
  have heq : (∫⁻ ζ in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ζ ^ (r / d - 1) / (ζ ^ q) ^ ((1 : ℝ) / d))) =
      ∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ ((r - q) / (d : ℝ) - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      have hζ0 : 0 < ζ := zero_lt_one.trans hζ
      rw [← Real.rpow_mul hζ0.le, ← Real.rpow_sub hζ0]; congr 2; ring
  have hexp : -1 ≤ (r - q) / (d : ℝ) - 1 := by
    linarith [div_nonneg (sub_nonneg.mpr hqr) (Nat.cast_nonneg (α := ℝ) d)]
  rw [heq, lintegral_Ioi_rpow_eq_top_of_ge hexp zero_lt_one]; exact lt_irrefl ⊤

/-- For $q \le p$, $\zeta \mapsto \zeta^q$ fails `HasFiniteUpperSpaceIntegral m p`. -/
lemma not_hasFiniteUpperSpaceIntegral_rpow_of_le {m : ℕ} {p q : ℝ} (hqp : q ≤ p) :
    ¬ HasFiniteUpperSpaceIntegral m p (fun ζ : ℝ ↦ ζ ^ q) :=
  hasFiniteUpperSpaceIntegral_iff.not.mpr (not_lintegral_upper_rpow_lt_top hqp)

/-- At the borderline $q = p$, $\zeta \mapsto \zeta^p$ fails `HasFiniteUpperSpaceIntegral m p`. -/
lemma not_hasFiniteUpperSpaceIntegral_rpow_self {m : ℕ} {p : ℝ} :
    ¬ HasFiniteUpperSpaceIntegral m p (fun ζ : ℝ ↦ ζ ^ p) :=
  not_hasFiniteUpperSpaceIntegral_rpow_of_le le_rfl

/-- For $m \ge 1$, $\zeta \mapsto \zeta^q$ satisfies `HasFiniteUpperSpaceIntegral m p` iff
$p < q$. -/
lemma hasFiniteUpperSpaceIntegral_rpow_iff {m : ℕ} {p q : ℝ} (hm : 1 ≤ m) :
    HasFiniteUpperSpaceIntegral m p (fun ζ : ℝ ↦ ζ ^ q) ↔ p < q :=
  ⟨fun h ↦ lt_of_not_ge fun hqp ↦ not_hasFiniteUpperSpaceIntegral_rpow_of_le hqp h,
    hasFiniteUpperSpaceIntegral_rpow hm⟩

/-- For $k \ge 1$, `HasFiniteUpperTimeIntegral k (fun ζ ↦ ζ ^ q)` holds iff $1 < q$. -/
lemma hasFiniteUpperTimeIntegral_rpow_iff {k : ℕ} {q : ℝ} (hk : 1 ≤ k) :
    HasFiniteUpperTimeIntegral k (fun ζ : ℝ ↦ ζ ^ q) ↔ 1 < q :=
  ⟨fun h ↦ lt_of_not_ge fun hq1 ↦
    not_lintegral_upper_rpow_lt_top hq1 (hasFiniteUpperTimeIntegral_iff.mp h),
    hasFiniteUpperTimeIntegral_rpow hk⟩

/-- Order-$m$ exponential Taylor remainder $v_m(r) = e^r - \sum_{j=0}^{m-1} r^j / j!$. -/
noncomputable def expTaylorRemainder (m : ℕ) (r : ℝ) : ℝ :=
  Real.exp r - ∑ j ∈ Finset.range m, r ^ j / (Nat.factorial j : ℝ)
lemma expTaylorRemainder_def (m : ℕ) : expTaylorRemainder m = fun r ↦
    Real.exp r - ∑ j ∈ Finset.range m, r ^ j / (Nat.factorial j : ℝ) := by rfl
@[simp, grind =] lemma expTaylorRemainder_apply (m : ℕ) (r : ℝ) : expTaylorRemainder m r =
    Real.exp r - ∑ j ∈ Finset.range m, r ^ j / (Nat.factorial j : ℝ) := by rfl

private lemma contDiff_expTaylorRemainder (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (expTaylorRemainder m) := by
  rw [expTaylorRemainder_def]
  exact Real.contDiff_exp.sub (ContDiff.sum fun j _ ↦ (contDiff_id.pow j).div_const _)
private lemma deriv_expTaylorRemainder_succ (m : ℕ) :
    deriv (expTaylorRemainder (m + 1)) = expTaylorRemainder m := by
  ext r
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ ∑ j ∈ Finset.range (m + 1), s ^ j / (Nat.factorial j : ℝ)) :=
    ContDiff.sum fun j _ ↦ (contDiff_id.pow j).div_const _
  have hd_sum : deriv (fun s : ℝ ↦ ∑ j ∈ Finset.range (m + 1), s ^ j / (Nat.factorial j : ℝ)) r =
      ∑ j ∈ Finset.range m, r ^ j / (Nat.factorial j : ℝ) := by
    rw [show (fun s : ℝ ↦ ∑ j ∈ Finset.range (m + 1), s ^ j / (Nat.factorial j : ℝ)) =
        fun s : ℝ ↦ (∑ j ∈ Finset.range m, s ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) + 1 from
      funext fun s ↦ by rw [Finset.sum_range_succ']; simp,
      deriv_add_const, deriv_fun_sum fun j _ ↦ (differentiableAt_id.pow (j + 1)).div_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_div_const, deriv_pow_field, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    push_cast; exact mul_div_mul_left (r ^ j) (Nat.factorial j : ℝ) (by positivity)
  rw [expTaylorRemainder_def,
    deriv_fun_sub Real.differentiableAt_exp (hsum_cd.differentiable (by simp) r), Real.deriv_exp,
    hd_sum, expTaylorRemainder_apply]
private lemma iteratedDeriv_expTaylorRemainder {i m : ℕ} (hi : i ≤ m) :
    iteratedDeriv i (expTaylorRemainder m) = expTaylorRemainder (m - i) := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [iteratedDeriv_succ', deriv_expTaylorRemainder_succ m', ih (by omega),
        Nat.succ_sub_succ_eq_sub]
private lemma expTaylorRemainder_zero_of_pos {d : ℕ} (hd : 1 ≤ d) :
    expTaylorRemainder d 0 = 0 := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [expTaylorRemainder_apply, Real.exp_zero, Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ ↦ by simp]; simp
private lemma expTaylorRemainder_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ expTaylorRemainder m r := sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hr m)
private lemma expTaylorRemainder_pos (m : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < expTaylorRemainder m r := by
  have hle := Real.sum_le_exp_of_nonneg hr.le (m + 1); rw [Finset.sum_range_succ] at hle
  have hterm : 0 < r ^ m / (Nat.factorial m : ℝ) :=
    div_pos (pow_pos hr m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  rw [expTaylorRemainder_apply]; linarith
private lemma expTaylorRemainder_le_exp (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    expTaylorRemainder m r ≤ Real.exp r := by
  rw [expTaylorRemainder_apply, sub_le_self_iff]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hr j) (Nat.cast_nonneg _)

/-- For $k \ge 1$ and $p > 0$, $u(x, t) = v_m(|x_{j_0}|)^{1/p}$ built from `expTaylorRemainder m`
is a global weak solution for `spatialSignPowerCoeff n m j₀ p` and $\zeta \mapsto \zeta^p$. -/
lemma isGlobalWeakSolution_spatial_rpow_self {n k m : ℕ} (hk : 1 ≤ k) (j₀ : Fin n) {p : ℝ}
    (hp : 0 < p) :
    IsGlobalWeakSolution n k m p (spatialSignPowerCoeff n m j₀ p)
      (fun i x ↦ if (i : ℕ) = 0 then (expTaylorRemainder m |x j₀|) ^ (1 / p) else 0)
      (fun ζ : ℝ ↦ ζ ^ p) (fun z ↦ (expTaylorRemainder m |z.1 j₀|) ^ (1 / p)) := by
  refine isGlobalWeakSolution_const_time_of_ode hk j₀ hp (contDiff_expTaylorRemainder m)
    (fun _ hr ↦ expTaylorRemainder_nonneg m hr) (fun i hi ↦ ?_)
    (Real.continuous_rpow_const hp.le).continuousOn (fun r hr ↦ ?_)
  · rw [iteratedDeriv_expTaylorRemainder hi.le]; exact expTaylorRemainder_zero_of_pos (by omega)
  · rw [iteratedDeriv_expTaylorRemainder le_rfl, Nat.sub_self, expTaylorRemainder_apply 0 r,
      Finset.range_zero, Finset.sum_empty, sub_zero,
      ← Real.rpow_mul (expTaylorRemainder_nonneg m hr.le), one_div_mul_cancel hp.ne',
      Real.rpow_one]
    exact expTaylorRemainder_le_exp m hr.le

/-- The stationary `expTaylorRemainder` profile $(x, t) \mapsto v_m(|x_{j_0}|)^{1/p}$ is
non-trivial on $\mathbb{R}_+^{n+1}$. -/
lemma not_isTrivialOnHalfSpace_spatial_rpow_self {n m : ℕ} (j₀ : Fin n) {p : ℝ} :
    ¬ IsTrivialOnHalfSpace n (fun z ↦ (expTaylorRemainder m |z.1 j₀|) ^ (1 / p)) :=
  not_isTrivialOnHalfSpace_const_time_of_pos j₀ (contDiff_expTaylorRemainder m).continuous
    ⟨1, zero_lt_one, expTaylorRemainder_pos m zero_lt_one⟩

/-- Spatial upper-integral sharpness witness at $q = p$ ($n, k \ge 1$, $p \ge 1$):
$\zeta \mapsto \zeta^p$ is admissible and fails `HasFiniteUpperSpaceIntegral m p`, yet admits a
non-trivial global weak solution for an admissible $m$-th order operator and $L_{1,\mathrm{loc}}$
initial data with $u_{k-1} \ge 0$. -/
theorem exists_nontrivial_globalWeakSolution_rpow_self {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (m : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    IsAdmissibleNonlinearity p (fun ζ : ℝ ↦ ζ ^ p) ∧
      ¬ HasFiniteUpperSpaceIntegral m p (fun ζ : ℝ ↦ ζ ^ p) ∧
      ∃ (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
        (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsAdmissibleOperator n m 1 p a ∧ (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) ∧
        (∀ x, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) ∧
        IsGlobalWeakSolution n k m p a uInit (fun ζ : ℝ ↦ ζ ^ p) u ∧
          ¬ IsTrivialOnHalfSpace n u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; let j₀ : Fin n := ⟨0, hn⟩
  exact ⟨isAdmissibleNonlinearity_rpow hp0 hp le_rfl, not_hasFiniteUpperSpaceIntegral_rpow_self,
    spatialSignPowerCoeff n m j₀ p,
    fun i x ↦ if (i : ℕ) = 0 then (expTaylorRemainder m |x j₀|) ^ (1 / p) else 0,
    fun z ↦ (expTaylorRemainder m |z.1 j₀|) ^ (1 / p),
    isAdmissibleOperator_spatialSignPowerCoeff j₀ hp0,
    memLocLpSpace_const_time_init j₀ hp0 (contDiff_expTaylorRemainder m).continuous,
    const_time_init_last_nonneg hk j₀ (fun _ hr ↦ expTaylorRemainder_nonneg m hr),
    isGlobalWeakSolution_spatial_rpow_self hk j₀ hp0,
    not_isTrivialOnHalfSpace_spatial_rpow_self j₀⟩
end SpatialSharpnessWitness
end Papers.arxiv_2309_00574

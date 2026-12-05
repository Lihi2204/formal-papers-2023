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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Spacetime Domains, Local Lebesgue Spaces, and Partial Differential Operators

Ambient Euclidean half-space geometry, scaled spacetime cylinders, local Lebesgue function spaces,
and multivariate spatial and temporal differential operators under standard Lean axioms for
A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution
inequalities* (`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations

- **Ambient Euclidean half-space and scaled cylinders**: `upperHalfSpace`, `scaledCylinder`,
  `iUnion_nat_scaledCylinder`, `toReal_volume_scaledCylinder`,
  `toReal_volume_scaledCylinder_sdiff_half`.
- **Local Lebesgue spaces**: `MemLocLpSpace`, `MemLocLpHalfSpace`,
  `MemLocLpSpace.integrable_mul_of_hasCompactSupport`,
  `MemLocLpHalfSpace.integrableOn_mul_of_hasCompactSupport`.
- **Multi-indices and partial differential operators**: `multiIndexFinset`, `spatialPartialDeriv`,
  `spatialMultiDeriv`, `timeIteratedDeriv`, `abs_spatialPartialDeriv_le_norm_iteratedFDeriv`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 1 (`\label{sec1}`, lines 166–272): `upperHalfSpace`, `scaledCylinder`,
    `MemLocLpSpace`, `MemLocLpHalfSpace`, `multiIndexFinset`, `spatialPartialDeriv`,
    `spatialMultiDeriv`, `timeIteratedDeriv`, `abs_spatialPartialDeriv_le_norm_iteratedFDeriv`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Ambient Euclidean Spacetime and Scaled Cylinders -/

section Cylinders

/-- The open upper half-space $\mathbb{R}_+^{n+1} = \mathbb{R}^n \times (0, \infty)$ modeled on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
def upperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Set.univ ×ˢ Set.Ioi (0 : ℝ)

lemma upperHalfSpace_def (n : ℕ) : upperHalfSpace n = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by rfl
@[simp, grind =] lemma mem_upperHalfSpace {n : ℕ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ upperHalfSpace n ↔ 0 < z.2 := by simp [upperHalfSpace]

/-- `upperHalfSpace` is measurable. -/
lemma measurableSet_upperHalfSpace (n : ℕ) : MeasurableSet (upperHalfSpace n) :=
  MeasurableSet.univ.prod measurableSet_Ioi

/-- `upperHalfSpace` is open. -/
lemma isOpen_upperHalfSpace (n : ℕ) : IsOpen (upperHalfSpace n) := isOpen_univ.prod isOpen_Ioi

/-- The scaled open spacetime cylinder $Q_r^\varkappa = B_r(0) \times (0, r^\varkappa)$ in
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
noncomputable def scaledCylinder (n : ℕ) (r κ : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Set.Ioo 0 (r ^ κ)

lemma scaledCylinder_def (n : ℕ) (r κ : ℝ) :
    scaledCylinder n r κ = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Set.Ioo 0 (r ^ κ) :=
  by rfl
@[simp, grind =] lemma mem_scaledCylinder {n : ℕ} {r κ : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ scaledCylinder n r κ ↔ ‖z.1‖ < r ∧ 0 < z.2 ∧ z.2 < r ^ κ := by simp [scaledCylinder]

/-- Every scaled cylinder $Q_r^\varkappa$ is measurable. -/
lemma measurableSet_scaledCylinder (n : ℕ) (r κ : ℝ) : MeasurableSet (scaledCylinder n r κ) :=
  measurableSet_ball.prod measurableSet_Ioo

/-- Every scaled cylinder $Q_r^\varkappa$ is open. -/
lemma isOpen_scaledCylinder (n : ℕ) (r κ : ℝ) : IsOpen (scaledCylinder n r κ) :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- Every scaled cylinder $Q_r^\varkappa$ is contained in $\mathbb{R}_+^{n+1}$. -/
lemma scaledCylinder_subset_upperHalfSpace (n : ℕ) (r κ : ℝ) :
    scaledCylinder n r κ ⊆ upperHalfSpace n :=
  fun _ hz ↦ mem_upperHalfSpace.mpr (mem_scaledCylinder.mp hz).2.1

/-- Monotonicity of `scaledCylinder` in $r$ for $0 < r_1 \le r_2$ and
$0 < \varkappa$. -/
lemma scaledCylinder_subset_scaledCylinder {n : ℕ} {r₁ r₂ κ : ℝ}
    (hr : r₁ ≤ r₂) (hr₁ : 0 < r₁) (hκ : 0 < κ) :
    scaledCylinder n r₁ κ ⊆ scaledCylinder n r₂ κ := fun _ hz ↦ by
  rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
  exact mem_scaledCylinder.mpr
    ⟨hz1.trans_le hr, hz2_pos, hz2_lt.trans_le (Real.rpow_le_rpow hr₁.le hr hκ.le)⟩

/-- Every scaled cylinder $Q_r^\varkappa$ is contained in $Q_{\max(r, r^\varkappa)}^1$. -/
lemma scaledCylinder_subset_unit (n : ℕ) (r κ : ℝ) :
    scaledCylinder n r κ ⊆ scaledCylinder n (max r (r ^ κ)) 1 := fun _ hz ↦ by
  rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
  refine mem_scaledCylinder.mpr ⟨hz1.trans_le (le_max_left _ _), hz2_pos, ?_⟩
  rw [Real.rpow_one]; exact hz2_lt.trans_le (le_max_right _ _)

/-- Exhaustion of $\mathbb{R}_+^{n+1}$ by cylinders $Q_{j+1}^1$ over $j \in \mathbb{N}$. -/
lemma iUnion_nat_scaledCylinder (n : ℕ) :
    upperHalfSpace n = ⋃ j : ℕ, scaledCylinder n ((j : ℝ) + 1) 1 := by
  ext z; simp only [mem_upperHalfSpace, Set.mem_iUnion, mem_scaledCylinder, Real.rpow_one]
  refine ⟨fun hz2 ↦ ?_, fun ⟨_, _, hz2, _⟩ ↦ hz2⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (max ‖z.1‖ z.2)
  have hj1 : max ‖z.1‖ z.2 < (j : ℝ) + 1 := hj.trans (by linarith)
  exact ⟨j, (le_max_left _ _).trans_lt hj1, hz2, (le_max_right _ _).trans_lt hj1⟩

/-- Every scaled cylinder $Q_r^\varkappa$ has strictly finite Lebesgue measure. -/
lemma volume_scaledCylinder_lt_top (n : ℕ) (r κ : ℝ) : volume (scaledCylinder n r κ) < ⊤ := by
  rw [scaledCylinder_def, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top (by simp [Real.volume_Ioo])

/-- The Lebesgue measure of $Q_r^\varkappa$ is never $\top$. -/
lemma volume_scaledCylinder_ne_top (n : ℕ) (r κ : ℝ) : volume (scaledCylinder n r κ) ≠ ⊤ :=
  (volume_scaledCylinder_lt_top n r κ).ne

/-- Exact `ENNReal` Lebesgue volume formula for $Q_r^\varkappa$ when $r > 0$. -/
lemma volume_scaledCylinder {n : ℕ} {r : ℝ} (hr : 0 < r) (κ : ℝ) :
    volume (scaledCylinder n r κ) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal (r ^ ((n : ℝ) + κ)) := by
  rw [scaledCylinder_def, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr,
    finrank_euclideanSpace_fin, Real.volume_Ioo, sub_zero,
    mul_comm (ENNReal.ofReal (r ^ n)), mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n), ← Real.rpow_natCast r n, ← Real.rpow_add hr]

/-- Exact real-valued Lebesgue volume scaling $|Q_r^\varkappa| = |B_1(0)| \, r^{n + \varkappa}$ for
$r > 0$. -/
lemma toReal_volume_scaledCylinder {n : ℕ} {r : ℝ} (hr : 0 < r) (κ : ℝ) :
    (volume (scaledCylinder n r κ)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * r ^ ((n : ℝ) + κ) := by
  rw [volume_scaledCylinder hr κ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- Positivity of the real Lebesgue volume of $Q_r^\varkappa$ for $r > 0$. -/
lemma toReal_volume_scaledCylinder_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (κ : ℝ) :
    0 < (volume (scaledCylinder n r κ)).toReal := by
  rw [toReal_volume_scaledCylinder hr κ]
  exact mul_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
    (Real.rpow_pos_of_pos hr _)

/-- Exact real-valued Lebesgue volume of $Q_R^\varkappa \setminus Q_{R/2}^\varkappa$ for $R > 0$
and $\varkappa > 0$. -/
lemma toReal_volume_scaledCylinder_sdiff_half {n : ℕ} {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        (1 - (2 : ℝ) ^ (-((n : ℝ) + κ))) * R ^ ((n : ℝ) + κ) := by
  have hsub := scaledCylinder_subset_scaledCylinder (n := n) (half_le_self hR.le) (half_pos hR) hκ
  rw [measure_sdiff hsub (measurableSet_scaledCylinder n (R / 2) κ).nullMeasurableSet
      (volume_scaledCylinder_ne_top n (R / 2) κ),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_scaledCylinder_ne_top n R κ),
    toReal_volume_scaledCylinder hR κ, toReal_volume_scaledCylinder (half_pos hR) κ,
    div_eq_mul_inv, Real.mul_rpow hR.le (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  ring

/-- Positivity of the real Lebesgue volume of $Q_R^\varkappa \setminus Q_{R/2}^\varkappa$ for
$R > 0$ and $\varkappa > 0$. -/
lemma toReal_volume_scaledCylinder_sdiff_half_pos {n : ℕ} {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    0 < (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal := by
  have hexp_neg : -((n : ℝ) + κ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htwo_lt : (2 : ℝ) ^ (-((n : ℝ) + κ)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_neg
  rw [toReal_volume_scaledCylinder_sdiff_half hR hκ]
  exact mul_pos (mul_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
    (sub_pos.mpr htwo_lt)) (Real.rpow_pos_of_pos hR _)

end Cylinders

/-! ### 2. Local Lebesgue Spaces on $\mathbb{R}^n$ and $\mathbb{R}_+^{n+1}$ -/

section LocalLp

/-- Local Lebesgue membership $v \in L_{q,\mathrm{loc}}(\mathbb{R}^n)$: $v \in L_q(B_r(0))$ for
every $r > 0$. -/
def MemLocLpSpace (n : ℕ) (q : ℝ≥0∞) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → MemLp v q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))

lemma memLocLpSpace_def (n : ℕ) (q : ℝ≥0∞) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLocLpSpace n q v = (∀ r : ℝ, 0 < r →
      MemLp v q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) := by rfl
@[simp, grind =] lemma memLocLpSpace_iff {n : ℕ} {q : ℝ≥0∞} {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLocLpSpace n q v ↔ ∀ r : ℝ, 0 < r →
      MemLp v q (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by rfl

/-- Membership in $L_{1,\mathrm{loc}}(\mathbb{R}^n)$ is equivalent to `IntegrableOn` on every open
ball $B_r(0)$ ($r > 0$). -/
lemma memLocLpSpace_one_iff_integrableOn {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemLocLpSpace n 1 v ↔
      ∀ r : ℝ, 0 < r → IntegrableOn v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
  simp only [memLocLpSpace_iff, memLp_one_iff_integrable, IntegrableOn]

/-- Every $v \in L_{q,\mathrm{loc}}(\mathbb{R}^n)$ is a.e. strongly measurable on $\mathbb{R}^n$. -/
lemma MemLocLpSpace.aestronglyMeasurable {n : ℕ} {q : ℝ≥0∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemLocLpSpace n q v) : AEStronglyMeasurable v volume := by
  have hcover : (⋃ j : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, mem_ball_zero_iff, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖; exact ⟨j, hj.trans (by linarith)⟩
  rw [← Measure.restrict_univ (μ := volume), ← hcover, aestronglyMeasurable_iUnion_iff]
  exact fun j ↦ (memLocLpSpace_iff.mp hv ((j : ℝ) + 1) (by positivity)).aestronglyMeasurable

/-- Pairing $v \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ against any continuous compactly supported
$\psi$ yields a globally integrable product on $\mathbb{R}^n$. -/
lemma MemLocLpSpace.integrable_mul_of_hasCompactSupport {n : ℕ}
    {v ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun x ↦ v x * ψ x) volume := by
  obtain ⟨r, hr_sub⟩ := hψ_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max r 1
  have hsub : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    hr_sub.trans (Metric.ball_subset_ball (le_max_left r 1))
  obtain ⟨C, hC⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
  have hvR := memLocLpSpace_one_iff_integrableOn.mp hv R
    (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
  have hprod_on :
      IntegrableOn (fun x ↦ v x * ψ x) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
    simpa only [IntegrableOn, mul_comm] using
      hvR.bdd_mul hψ_cont.aestronglyMeasurable (Eventually.of_forall hC)
  have hmeas_ball : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    measurableSet_ball
  rw [← integrable_indicator_iff hmeas_ball] at hprod_on
  refine hprod_on.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
  · simp [hx]
  · simp [hx, image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hsub hxt)]

/-- Local Lebesgue membership $u \in L_{q,\mathrm{loc}}(\mathbb{R}_+^{n+1})$: $u \in L_q(Q_r^1)$
for every $r > 0$. -/
def MemLocLpHalfSpace (n : ℕ) (q : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → MemLp u q (volume.restrict (scaledCylinder n r 1))

lemma memLocLpHalfSpace_def (n : ℕ) (q : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    MemLocLpHalfSpace n q u =
      (∀ r : ℝ, 0 < r → MemLp u q (volume.restrict (scaledCylinder n r 1))) := by rfl
@[simp, grind =] lemma memLocLpHalfSpace_iff {n : ℕ} {q : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} : MemLocLpHalfSpace n q u ↔
      ∀ r : ℝ, 0 < r → MemLp u q (volume.restrict (scaledCylinder n r 1)) := by rfl

/-- Membership in $L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ is equivalent to `IntegrableOn` on every
cylinder $Q_r^1$ ($r > 0$). -/
lemma memLocLpHalfSpace_one_iff_integrableOn {n : ℕ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    MemLocLpHalfSpace n 1 u ↔ ∀ r : ℝ, 0 < r → IntegrableOn u (scaledCylinder n r 1) volume := by
  simp only [memLocLpHalfSpace_iff, memLp_one_iff_integrable, IntegrableOn]

/-- Every $u \in L_{q,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ is a.e. strongly measurable on
$\mathbb{R}_+^{n+1}$. -/
lemma MemLocLpHalfSpace.aestronglyMeasurable {n : ℕ} {q : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : MemLocLpHalfSpace n q u) :
    AEStronglyMeasurable u (volume.restrict (upperHalfSpace n)) := by
  rw [iUnion_nat_scaledCylinder n, aestronglyMeasurable_iUnion_iff]
  exact fun j ↦ (memLocLpHalfSpace_iff.mp hu ((j : ℝ) + 1) (by positivity)).aestronglyMeasurable

/-- Any $u \in L_{q,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ belongs to $L_q(Q_r^\varkappa)$ for all
$r, \varkappa \in \mathbb{R}$. -/
lemma MemLocLpHalfSpace.memLp_scaledCylinder {n : ℕ} {q : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : MemLocLpHalfSpace n q u) (r κ : ℝ) :
    MemLp u q (volume.restrict (scaledCylinder n r κ)) := by
  by_cases hr : 0 < r
  · exact (memLocLpHalfSpace_iff.mp hu (max r (r ^ κ))
      (hr.trans_le (le_max_left _ _))).mono_measure
        (Measure.restrict_mono (scaledCylinder_subset_unit n r κ) le_rfl)
  · have hempty : scaledCylinder n r κ = ∅ := by
      rw [scaledCylinder_def, Metric.ball_eq_empty.mpr (not_lt.mp hr), Set.empty_prod]
    simp [hempty, MemLp]

/-- Any $u \in L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ is integrable on every $Q_r^\varkappa$. -/
lemma MemLocLpHalfSpace.integrableOn_scaledCylinder {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : MemLocLpHalfSpace n 1 u) (r κ : ℝ) :
    IntegrableOn u (scaledCylinder n r κ) volume :=
  memLp_one_iff_integrable.mp (hu.memLp_scaledCylinder r κ)

/-- Any $u \in L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ is integrable on any subset of
$Q_r^\varkappa$. -/
lemma MemLocLpHalfSpace.integrableOn_of_subset_scaledCylinder {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : MemLocLpHalfSpace n 1 u)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {r κ : ℝ} (hs : s ⊆ scaledCylinder n r κ) :
    IntegrableOn u s volume :=
  (hu.integrableOn_scaledCylinder r κ).mono_set hs

/-- For $p > 0$ and $u \in L_{p,\mathrm{loc}}(\mathbb{R}_+^{n+1})$, $|u|^p$ is integrable on every
$Q_r^\varkappa$. -/
lemma MemLocLpHalfSpace.integrableOn_abs_rpow_scaledCylinder {n : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hp : 0 < p)
    (hu : MemLocLpHalfSpace n (ENNReal.ofReal p) u) (r κ : ℝ) :
    IntegrableOn (fun z ↦ |u z| ^ p) (scaledCylinder n r κ) volume := by
  have hint := (hu.memLp_scaledCylinder r κ).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simpa only [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hint

/-- For $p > 0$ and $u \in L_{p,\mathrm{loc}}(\mathbb{R}_+^{n+1})$, $|u|^p$ is integrable on any
subset of $Q_r^\varkappa$. -/
lemma MemLocLpHalfSpace.integrableOn_abs_rpow_of_subset_scaledCylinder {n : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hp : 0 < p)
    (hu : MemLocLpHalfSpace n (ENNReal.ofReal p) u)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {r κ : ℝ} (hs : s ⊆ scaledCylinder n r κ) :
    IntegrableOn (fun z ↦ |u z| ^ p) s volume :=
  (hu.integrableOn_abs_rpow_scaledCylinder hp r κ).mono_set hs

/-- For $p > 0$, $u \in L_{p,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ implies
$|u|^p \in L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$. -/
lemma MemLocLpHalfSpace.memLocLpHalfSpace_one_abs_rpow {n : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hp : 0 < p)
    (hu : MemLocLpHalfSpace n (ENNReal.ofReal p) u) :
    MemLocLpHalfSpace n 1 (fun z ↦ |u z| ^ p) :=
  memLocLpHalfSpace_one_iff_integrableOn.mpr fun r _ ↦
    hu.integrableOn_abs_rpow_scaledCylinder hp r 1

/-- Pairing any $w \in L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ against a continuous compactly
supported $\varphi$ yields a product integrable over $\mathbb{R}_+^{n+1}$. -/
lemma MemLocLpHalfSpace.integrableOn_mul_of_hasCompactSupport {n : ℕ}
    {w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hw : MemLocLpHalfSpace n 1 w)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun z ↦ w z * φ z) (upperHalfSpace n) volume := by
  obtain ⟨r, hr_sub⟩ := hφ_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  let R : ℝ := max r 1
  have hsub : upperHalfSpace n ∩ tsupport φ ⊆ scaledCylinder n R 1 := by
    rintro z ⟨hz_half, hz_supp⟩
    have hz_ball := Metric.ball_subset_ball (le_max_left r 1) (hr_sub hz_supp)
    rw [mem_ball_zero_iff, Prod.norm_def] at hz_ball
    rw [mem_scaledCylinder, Real.rpow_one]
    exact ⟨(le_max_left _ _).trans_lt hz_ball, mem_upperHalfSpace.mp hz_half,
      (le_abs_self z.2).trans_lt ((le_max_right _ _).trans_lt hz_ball)⟩
  obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hwR := memLocLpHalfSpace_one_iff_integrableOn.mp hw R
    (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
  have hprod_cyl : IntegrableOn (fun z ↦ w z * φ z) (scaledCylinder n R 1) volume := by
    simpa only [IntegrableOn, mul_comm] using
      hwR.bdd_mul hφ_cont.aestronglyMeasurable (Eventually.of_forall hC)
  rw [← integrable_indicator_iff (measurableSet_scaledCylinder n R 1)] at hprod_cyl
  rw [← integrable_indicator_iff (measurableSet_upperHalfSpace n)]
  refine hprod_cyl.congr (Eventually.of_forall fun z ↦ ?_)
  by_cases hz_cyl : z ∈ scaledCylinder n R 1
  · simp [hz_cyl, scaledCylinder_subset_upperHalfSpace n R 1 hz_cyl]
  · by_cases hz_half : z ∈ upperHalfSpace n
    · have hz_zero := image_eq_zero_of_notMem_tsupport fun hzt ↦ hz_cyl (hsub ⟨hz_half, hzt⟩)
      simp [hz_cyl, hz_half, hz_zero]
    · simp [hz_cyl, hz_half]

end LocalLp

/-! ### 3. Multi-Indices, Spatial Partial Derivatives, and Temporal Derivatives -/

section Derivatives

/-- The finite set $\{\alpha \in \mathbb{N}_0^n : |\alpha| = m\}$ of homogeneous multi-indices of
order $m$. -/
def multiIndexFinset (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j = m

lemma multiIndexFinset_def (n m : ℕ) :
    multiIndexFinset n m =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j = m := by rfl

@[simp, grind =]
lemma mem_multiIndexFinset {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexFinset n m ↔ ∑ j, α j = m := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun h j ↦ h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

lemma single_mem_multiIndexFinset {n : ℕ} (j : Fin n) (m : ℕ) :
    Pi.single j m ∈ multiIndexFinset n m := by simp

/-- Iterated spatial coordinate partial derivative $\partial^\alpha g$ on
`EuclideanSpace ℝ (Fin n)` along basis vectors `EuclideanSpace.single j (1 : ℝ)`. -/
noncomputable def spatialPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  ((List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten).foldr
    (fun j h x ↦ lineDeriv ℝ h x (EuclideanSpace.single j (1 : ℝ))) g

lemma spatialPartialDeriv_def {n : ℕ} (α : Fin n → ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialPartialDeriv α g =
      ((List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten).foldr
        (fun j h x ↦ lineDeriv ℝ h x (EuclideanSpace.single j (1 : ℝ))) g := by rfl

/-- Spatial multi-index derivative $\partial_x^\alpha \varphi(x, t)$ at $z = (x, t)$. -/
noncomputable def spatialMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  spatialPartialDeriv α (fun x ↦ φ (x, z.2)) z.1

lemma spatialMultiDeriv_def {n : ℕ} (α : Fin n → ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    spatialMultiDeriv α φ z = spatialPartialDeriv α (fun x ↦ φ (x, z.2)) z.1 := by rfl

/-- Iterated temporal derivative $\partial_t^i \varphi(x, t)$ at $z = (x, t)$. -/
noncomputable def timeIteratedDeriv {n : ℕ} (i : ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  iteratedDeriv i (fun t ↦ φ (z.1, t)) z.2

lemma timeIteratedDeriv_def {n : ℕ} (i : ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    timeIteratedDeriv i φ z = iteratedDeriv i (fun t ↦ φ (z.1, t)) z.2 := by rfl

@[simp, grind =]
lemma spatialPartialDeriv_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialPartialDeriv (0 : Fin n → ℕ) g = g := by
  have hnil : ((List.ofFn fun j : Fin n ↦ List.replicate ((0 : Fin n → ℕ) j) j).flatten) = [] := by
    simp
  rw [spatialPartialDeriv_def, hnil]; rfl

@[simp, grind =]
lemma spatialMultiDeriv_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    spatialMultiDeriv (0 : Fin n → ℕ) φ = φ := by ext z; simp [spatialMultiDeriv_def]

@[simp, grind =]
lemma timeIteratedDeriv_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    timeIteratedDeriv 0 φ = φ := by ext z; simp [timeIteratedDeriv_def]

private lemma flatten_ofFn_eq_single {n : ℕ} {β : Type*} (f : Fin n → List β) (j : Fin n)
    (h : ∀ i : Fin n, i ≠ j → f i = []) :
    (List.ofFn f).flatten = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      have htail : (List.ofFn fun i : Fin n ↦ f i.succ).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
        exact fun i ↦ h i.succ (Fin.succ_ne_zero i)
      rw [htail, List.append_nil]
    | succ j' =>
      rw [h 0 (Fin.succ_ne_zero j').symm, List.nil_append]
      exact ih (fun i ↦ f i.succ) j' fun i hi ↦ h i.succ (Fin.succ_inj.not.mpr hi)

private lemma iteratedDeriv_comp_const_add :
    ∀ (k : ℕ) (F : ℝ → ℝ) (a x : ℝ),
      iteratedDeriv k (fun t ↦ F (a + t)) x = iteratedDeriv k F (a + x)
  | 0, _, _, _ => by simp
  | k + 1, F, a, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun t ↦ F (a + t)) = fun y ↦ iteratedDeriv k F (a + y) :=
      funext fun y ↦ iteratedDeriv_comp_const_add k F a y
    rw [heq, deriv_comp_const_add]

private lemma foldr_replicate_lineDeriv {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) :
    ∀ (k : ℕ) (g : E → ℝ) (x : E),
      (List.replicate k v).foldr (fun w h y ↦ lineDeriv ℝ h y w) g x =
        iteratedDeriv k (fun s : ℝ ↦ g (x + s • v)) 0
  | 0, _, _ => by simp
  | k + 1, g, x => by
    rw [List.replicate_succ, List.foldr_cons]
    change deriv (fun s : ℝ ↦
      (List.replicate k v).foldr (fun w h y ↦ lineDeriv ℝ h y w) g (x + s • v)) 0 = _
    have heq : (fun s : ℝ ↦ (List.replicate k v).foldr (fun w h y ↦ lineDeriv ℝ h y w) g
        (x + s • v)) = fun s : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ g (x + t • v)) s := by
      ext s
      rw [foldr_replicate_lineDeriv v k g (x + s • v)]
      have hlin : (fun t : ℝ ↦ g (x + s • v + t • v)) =
          fun t : ℝ ↦ g (x + (s + t) • v) := funext fun _ ↦ by rw [add_assoc, ← add_smul]
      rw [hlin]
      exact (iteratedDeriv_comp_const_add k (fun u : ℝ ↦ g (x + u • v)) s 0).trans (by simp)
    rw [heq, ← iteratedDeriv_succ]

/-- For $\alpha = k e_j$, `spatialPartialDeriv` equals the $k$-th directional
derivative along `EuclideanSpace.single j (1 : ℝ)`. -/
lemma spatialPartialDeriv_single {n : ℕ} (j : Fin n) (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv (Pi.single j k) g x =
      iteratedDeriv k (fun s : ℝ ↦ g (x + s • EuclideanSpace.single j (1 : ℝ))) 0 := by
  have hlist :
      (List.ofFn fun i : Fin n ↦ List.replicate ((Pi.single j k : Fin n → ℕ) i) i).flatten =
        List.replicate k j := by
    rw [flatten_ofFn_eq_single _ j (fun i hi ↦ by simp [hi]), Pi.single_eq_same]
  have hmap : ∀ (l : List (Fin n)) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      l.foldr (fun i f y ↦ lineDeriv ℝ f y (EuclideanSpace.single i (1 : ℝ))) h =
        (l.map fun i ↦ EuclideanSpace.single i (1 : ℝ)).foldr
          (fun w f y ↦ lineDeriv ℝ f y w) h := by
    intro l h; induction l with | nil => rfl | cons _ _ ih => simp [ih]
  rw [spatialPartialDeriv_def, hlist, hmap, List.map_replicate]
  exact foldr_replicate_lineDeriv (EuclideanSpace.single j (1 : ℝ)) k g x

/-- Pure second partial derivative $\partial_{x_j}^2 g(x)$ along the $j$-th coordinate axis. -/
lemma spatialPartialDeriv_single_two {n : ℕ} (j : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv (Pi.single j 2) g x =
      iteratedDeriv 2 (fun s : ℝ ↦ g (x + s • EuclideanSpace.single j (1 : ℝ))) 0 :=
  spatialPartialDeriv_single j 2 g x

private lemma foldr_lineDeriv_mul_const {n : ℕ} (c : ℝ) :
    ∀ (l : List (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      l.foldr (fun j h y ↦ lineDeriv ℝ h y (EuclideanSpace.single j (1 : ℝ)))
          (fun y ↦ g y * c) x =
        l.foldr (fun j h y ↦ lineDeriv ℝ h y (EuclideanSpace.single j (1 : ℝ))) g x * c
  | [], _, _ => rfl
  | j :: l, g, x => by
    rw [List.foldr_cons, List.foldr_cons]
    change deriv (fun t : ℝ ↦
      l.foldr (fun i h y ↦ lineDeriv ℝ h y (EuclideanSpace.single i (1 : ℝ)))
        (fun y ↦ g y * c) (x + t • EuclideanSpace.single j (1 : ℝ))) 0 = _
    have heq : (fun t : ℝ ↦ l.foldr (fun i h y ↦ lineDeriv ℝ h y (EuclideanSpace.single i (1 : ℝ)))
        (fun y ↦ g y * c) (x + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t : ℝ ↦ l.foldr (fun i h y ↦ lineDeriv ℝ h y (EuclideanSpace.single i (1 : ℝ))) g
        (x + t • EuclideanSpace.single j (1 : ℝ)) * c :=
      funext fun _ ↦ foldr_lineDeriv_mul_const c l g _
    rw [heq, deriv_mul_const_field]; rfl

/-- Right scalar homogeneity of `spatialPartialDeriv`. -/
lemma spatialPartialDeriv_mul_const {n : ℕ} (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv α (fun y ↦ g y * c) x = spatialPartialDeriv α g x * c :=
  foldr_lineDeriv_mul_const c _ g x

/-- Separation of variables for `spatialMultiDeriv`. -/
@[simp]
lemma spatialMultiDeriv_mul_sep {n : ℕ} (α : Fin n → ℕ)
    (ψs : EuclideanSpace ℝ (Fin n) → ℝ) (ψt : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    spatialMultiDeriv α (fun w ↦ ψs w.1 * ψt w.2) z = spatialPartialDeriv α ψs z.1 * ψt z.2 :=
  spatialPartialDeriv_mul_const α ψs (ψt z.2) z.1

/-- Separation of variables for `timeIteratedDeriv`. -/
@[simp]
lemma timeIteratedDeriv_mul_sep {n : ℕ} (i : ℕ)
    (ψs : EuclideanSpace ℝ (Fin n) → ℝ) (ψt : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    timeIteratedDeriv i (fun w ↦ ψs w.1 * ψt w.2) z = ψs z.1 * iteratedDeriv i ψt z.2 := by
  simp only [timeIteratedDeriv_def, iteratedDeriv_const_mul_field]

private lemma contDiff_lineDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  have heq : (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v :=
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private lemma tsupport_lineDeriv_const_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) :
    tsupport (fun x ↦ lineDeriv ℝ f x v) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hx_not
  rw [notMem_tsupport_iff_eventuallyEq] at hx_not
  have hcomp : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ ↦ x + t • v) 0 by fun_prop).tendsto
  have hev : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0] (fun _ : ℝ ↦ (0 : ℝ)) :=
    hx_not.comp_tendsto hcomp
  exact mem_support.mp hx (by
    change deriv (fun t : ℝ ↦ f (x + t • v)) 0 = 0
    rw [hev.deriv_eq, deriv_const])

private lemma foldr_spatialMultiDeriv_eq {n : ℕ} :
    ∀ (l : List (Fin n)) (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (z : EuclideanSpace ℝ (Fin n) × ℝ),
      l.foldr (fun j h x ↦ lineDeriv ℝ h x (EuclideanSpace.single j (1 : ℝ)))
          (fun x ↦ φ (x, z.2)) z.1 =
        (l.foldr (fun j ψ w ↦ lineDeriv ℝ ψ w (EuclideanSpace.single j (1 : ℝ), 0)) φ) z
  | [], _, _ => rfl
  | j :: l, φ, z => by
    rw [List.foldr_cons, List.foldr_cons]
    change deriv (fun s : ℝ ↦
      l.foldr (fun i h x ↦ lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)))
        (fun x ↦ φ (x, z.2)) (z.1 + s • EuclideanSpace.single j (1 : ℝ))) 0 = _
    have heq : (fun s : ℝ ↦ l.foldr (fun i h x ↦ lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)))
        (fun x ↦ φ (x, z.2)) (z.1 + s • EuclideanSpace.single j (1 : ℝ))) =
      fun s : ℝ ↦ (l.foldr (fun i ψ w ↦ lineDeriv ℝ ψ w (EuclideanSpace.single i (1 : ℝ), 0)) φ)
        (z + s • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))) := by
      ext s
      have hprod2 : (z + s • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))).2 = z.2 := by simp
      have hprod1 : (z + s • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))).1 =
          z.1 + s • EuclideanSpace.single j (1 : ℝ) := by rfl
      rw [← foldr_spatialMultiDeriv_eq l φ (z + s • (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))),
        hprod2, hprod1]
    rw [heq]; rfl

private lemma timeIteratedDeriv_eq_iterate {n : ℕ} :
    ∀ (i : ℕ) (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ),
      timeIteratedDeriv i φ z =
        ((fun ψ w ↦ lineDeriv ℝ ψ w ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))^[i] φ) z
  | 0, _, _ => by simp [timeIteratedDeriv_def]
  | i + 1, φ, z => by
    rw [timeIteratedDeriv_def, iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : iteratedDeriv i (fun t ↦ φ (z.1, t)) =
        fun t ↦ ((fun ψ w ↦ lineDeriv ℝ ψ w ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))^[i] φ)
          (z.1, t) := funext fun t ↦ timeIteratedDeriv_eq_iterate i φ (z.1, t)
    rw [heq, lineDeriv]
    have hshift : (fun s : ℝ ↦
        ((fun ψ w ↦ lineDeriv ℝ ψ w ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))^[i] φ)
          (z + s • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))) =
        fun s : ℝ ↦
          ((fun ψ w ↦ lineDeriv ℝ ψ w ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))^[i] φ)
            (z.1, z.2 + s) := funext fun _ ↦ congrArg _ (Prod.ext (by simp) (by simp))
    rw [hshift, deriv_comp_const_add (fun t ↦
      ((fun ψ w ↦ lineDeriv ℝ ψ w ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))^[i] φ) (z.1, t)) z.2 0,
      add_zero]

/-- Smoothness of `spatialPartialDeriv` for $C^\infty$ functions on $\mathbb{R}^n$. -/
lemma contDiff_spatialPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (spatialPartialDeriv α g) := by
  rw [spatialPartialDeriv_def]
  generalize (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten = l
  induction l with | nil => exact hg | cons _ _ ih => exact contDiff_lineDeriv_const _ ih

/-- Support containment for `spatialPartialDeriv`. -/
lemma tsupport_spatialPartialDeriv_subset {n : ℕ} (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : tsupport (spatialPartialDeriv α g) ⊆ tsupport g := by
  rw [spatialPartialDeriv_def]
  generalize (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten = l
  induction l with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact (tsupport_lineDeriv_const_subset _ _).trans ih

/-- Compact support preservation under `spatialPartialDeriv`. -/
lemma hasCompactSupport_spatialPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (spatialPartialDeriv α g) :=
  HasCompactSupport.of_support_subset_isCompact hg
    ((subset_tsupport _).trans (tsupport_spatialPartialDeriv_subset α g))

/-- Smoothness of `spatialMultiDeriv` for $C^\infty$ spacetime test functions. -/
lemma contDiff_spatialMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (spatialMultiDeriv α φ) := by
  rw [show spatialMultiDeriv α φ =
    ((List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten).foldr
      (fun j ψ w ↦ lineDeriv ℝ ψ w (EuclideanSpace.single j (1 : ℝ), 0)) φ from
    funext (foldr_spatialMultiDeriv_eq _ φ)]
  generalize (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten = l
  induction l with | nil => exact hφ | cons _ _ ih => exact contDiff_lineDeriv_const _ ih

/-- Continuity of `spatialMultiDeriv` for $C^\infty$ spacetime test functions. -/
lemma continuous_spatialMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (spatialMultiDeriv α φ) := (contDiff_spatialMultiDeriv α hφ).continuous

/-- Support containment for `spatialMultiDeriv`. -/
lemma tsupport_spatialMultiDeriv_subset {n : ℕ} (α : Fin n → ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : tsupport (spatialMultiDeriv α φ) ⊆ tsupport φ := by
  rw [show spatialMultiDeriv α φ =
    ((List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten).foldr
      (fun j ψ w ↦ lineDeriv ℝ ψ w (EuclideanSpace.single j (1 : ℝ), 0)) φ from
    funext (foldr_spatialMultiDeriv_eq _ φ)]
  generalize (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten = l
  induction l with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact (tsupport_lineDeriv_const_subset _ _).trans ih

/-- Compact support preservation under `spatialMultiDeriv`. -/
lemma hasCompactSupport_spatialMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (spatialMultiDeriv α φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ
    ((subset_tsupport _).trans (tsupport_spatialMultiDeriv_subset α φ))

/-- Smoothness of `timeIteratedDeriv` for $C^\infty$ spacetime test functions. -/
lemma contDiff_timeIteratedDeriv {n : ℕ} (i : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (timeIteratedDeriv i φ) := by
  rw [funext (timeIteratedDeriv_eq_iterate i φ)]
  induction i generalizing φ with
  | zero => exact hφ
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_lineDeriv_const _ hφ)

/-- Continuity of `timeIteratedDeriv` for $C^\infty$ spacetime test functions. -/
lemma continuous_timeIteratedDeriv {n : ℕ} (i : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (timeIteratedDeriv i φ) := (contDiff_timeIteratedDeriv i hφ).continuous

/-- Support containment for `timeIteratedDeriv`. -/
lemma tsupport_timeIteratedDeriv_subset {n : ℕ} (i : ℕ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : tsupport (timeIteratedDeriv i φ) ⊆ tsupport φ := by
  rw [funext (timeIteratedDeriv_eq_iterate i φ)]
  induction i generalizing φ with
  | zero => exact Subset.rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (tsupport_lineDeriv_const_subset _ _)

/-- Compact support preservation under `timeIteratedDeriv`. -/
lemma hasCompactSupport_timeIteratedDeriv {n : ℕ} (i : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (timeIteratedDeriv i φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ
    ((subset_tsupport _).trans (tsupport_timeIteratedDeriv_subset i φ))

/-- Continuity of the initial-slice temporal derivative $x \mapsto \partial_t^i \varphi(x, 0)$. -/
lemma continuous_timeIteratedDeriv_zero_slice {n : ℕ} (i : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ timeIteratedDeriv i φ (x, 0)) :=
  (continuous_timeIteratedDeriv i hφ).comp (continuous_id.prodMk continuous_const)

/-- Compact support of $x \mapsto \partial_t^i \varphi(x, 0)$. -/
lemma hasCompactSupport_timeIteratedDeriv_zero_slice {n : ℕ} (i : ℕ)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ timeIteratedDeriv i φ (x, 0)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((hasCompactSupport_timeIteratedDeriv i hφ).image continuous_fst) fun x hx ↦
      ⟨(x, 0), subset_tsupport _ hx, rfl⟩

private lemma foldr_lineDeriv_eq_iteratedFDeriv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ (l : List (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
      l.foldr (fun j h y ↦ lineDeriv ℝ h y (EuclideanSpace.single j (1 : ℝ))) g x =
        iteratedFDeriv ℝ l.length g x
          (fun k : Fin l.length ↦ EuclideanSpace.single l[k.1] (1 : ℝ))
  | [], _ => by simp
  | j :: l, x => by
    simp only [List.foldr_cons, List.length_cons]
    let m : Fin (l.length + 1) → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ EuclideanSpace.single (j :: l)[k.1] (1 : ℝ)
    have h0 : m 0 = EuclideanSpace.single j (1 : ℝ) := by rfl
    have hfn : l.foldr (fun i h y ↦ lineDeriv ℝ h y (EuclideanSpace.single i (1 : ℝ))) g =
        fun y ↦ iteratedFDeriv ℝ l.length g y (Fin.tail m) :=
      funext fun y ↦ foldr_lineDeriv_eq_iteratedFDeriv hg l y
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length g) x :=
      (hg.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top l.length)) x
    have hdiff_eval : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ l.length g y (Fin.tail m)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length ↦ EuclideanSpace ℝ (Fin n)) ℝ
        (Fin.tail m)).differentiableAt.comp x hdiff_iter
    rw [hfn, ← h0, hdiff_eval.lineDeriv_eq_fderiv, ← hdiff_iter.iteratedFDeriv_succ_apply_left']

private lemma length_coordDirList {n : ℕ} (α : Fin n → ℕ) :
    ((List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten).length = ∑ j, α j := by
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Pointwise operator-norm bound $|\partial^\alpha g(x)| \le \|D^{|\alpha|} g(x)\|$ for smooth
$g : \mathbb{R}^n \to \mathbb{R}$. -/
lemma abs_spatialPartialDeriv_le_norm_iteratedFDeriv {n : ℕ} (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin n)) :
    |spatialPartialDeriv α g x| ≤ ‖iteratedFDeriv ℝ (∑ j, α j) g x‖ := by
  let l := (List.ofFn fun j : Fin n ↦ List.replicate (α j) j).flatten
  have hlen : l.length = ∑ j, α j := length_coordDirList α
  rw [spatialPartialDeriv_def, foldr_lineDeriv_eq_iteratedFDeriv hg l x, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  have hunit : ∀ k : Fin l.length, ‖EuclideanSpace.single (l[k.1]) (1 : ℝ)‖ = 1 := fun _ ↦ by
    rw [PiLp.norm_single, norm_one]
  simp only [hunit, Finset.prod_const_one, mul_one]; rw [hlen]

end Derivatives

end Papers.arxiv_2309_00574

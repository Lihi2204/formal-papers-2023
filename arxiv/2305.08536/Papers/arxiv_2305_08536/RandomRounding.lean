module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2305_08536.RankTwoPolar

/-!
# Circular Geodesic Distance, Haar Measure, and Random Hyperplane Rounding on the Torus

Formalization of circle geodesic distance properties, the normalized Haar probability measure on
`Real.Angle`, random hyperplane rounding in polar coordinates, and the expected cut-size identity
from Section 3.3 (`\label{bistability-rounding}`, Eq. `\eqref{eq:random-rounding expectation}`,
lines 410–433) of Tong Guanchun and Michael Muehlebach, *A Dynamical Systems Perspective on Discrete
Optimization* (`arXiv:2305.08536v1`).

Given a phase configuration $\theta = (\theta_i)_{i \in V} \in \mathbb{T}^V$ on a finite simple
graph $G = (V, E)$, choosing a uniformly distributed hyperplane normal $\gamma \in \mathbb{S}^1$
with respect to the normalized Haar probability measure
`Papers.arxiv_2305_08536.angleUniformMeasure` induces the half-space vertex cut
`Papers.arxiv_2305_08536.halfSpaceCut θ γ`. The expected cut size
$$\mathbb{E}[W_\theta]
  = \int_{\mathbb{S}^1} W_\theta(\gamma)\,d\mu(\gamma)
  = \frac{1}{2} \sum_{i \in V} \sum_{j \in V} A_{ij} \frac{\|\theta_i - \theta_j\|}{\pi}$$
satisfies $0 \le \mathbb{E}[W_\theta] \le W_{\mathrm{mc}}$, is invariant under global constant phase
shifts $\theta \mapsto \theta + c\mathbf{1}$, and evaluates to $G.\mathrm{cutEdgeCount}$ on
discrete $\{0, \pi\}$ cut configurations.

## Main declarations

- **Circle geodesic distance and uniform Haar probability measure on `Real.Angle`**:
  `Papers.arxiv_2305_08536.norm_angle_eq_abs_toReal`,
  `Papers.arxiv_2305_08536.norm_angle_le_pi`,
  `Papers.arxiv_2305_08536.norm_angle_coe_pi`,
  `Papers.arxiv_2305_08536.norm_angle_coe_of_mem_Icc`,
  `Papers.arxiv_2305_08536.norm_angle_eq_pi_iff`,
  `Papers.arxiv_2305_08536.norm_angle_eq_zero_or_pi_iff`,
  `Papers.arxiv_2305_08536.cos_eq_cos_norm_angle`,
  `Papers.arxiv_2305_08536.instMeasurableSpaceAngle`,
  `Papers.arxiv_2305_08536.instBorelSpaceAngle`,
  `Papers.arxiv_2305_08536.angleUniformMeasure`,
  `Papers.arxiv_2305_08536.angleUniformMeasure_def`,
  `Papers.arxiv_2305_08536.instIsProbabilityMeasureAngleUniformMeasure`,
  `Papers.arxiv_2305_08536.instIsAddHaarMeasureAngleUniformMeasure`.
- **Random hyperplane rounding and expected cut value**:
  `Papers.arxiv_2305_08536.halfSpaceCut`,
  `Papers.arxiv_2305_08536.halfSpaceCut_def`,
  `Papers.arxiv_2305_08536.mem_halfSpaceCut`,
  `Papers.arxiv_2305_08536.mem_halfSpaceCut_iff_inner`,
  `Papers.arxiv_2305_08536.randomCutCount`,
  `Papers.arxiv_2305_08536.randomCutCount_def`,
  `Papers.arxiv_2305_08536.randomCutCount_le_maxCutSize`,
  `Papers.arxiv_2305_08536.expectedRandomCut`,
  `Papers.arxiv_2305_08536.expectedRandomCut_def`,
  `Papers.arxiv_2305_08536.AreHalfSpaceSeparated`,
  `Papers.arxiv_2305_08536.areHalfSpaceSeparated_def`,
  `Papers.arxiv_2305_08536.areHalfSpaceSeparated_iff`,
  `Papers.arxiv_2305_08536.areHalfSpaceSeparated_symm`,
  `Papers.arxiv_2305_08536.angleUniformMeasure_real_separated`,
  `Papers.arxiv_2305_08536.expectedRandomCut_eq_half_sum`,
  `Papers.arxiv_2305_08536.expectedRandomCut_fin_eq`,
  `Papers.arxiv_2305_08536.expectedRandomCut_nonneg`,
  `Papers.arxiv_2305_08536.expectedRandomCut_le_maxCutSize`,
  `Papers.arxiv_2305_08536.expectedRandomCut_add_const`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ite_zero_pi`,
  `Papers.arxiv_2305_08536.expectedRandomCut_spinToAngle_cutSpinVec`.

## Source correspondence

Anchored to `l4dc2023-dsco.tex` (`arXiv:2305.08536v1`):
- Section 3.3, Eq. (9) (`\label{eq:random-rounding expectation}`,
  lines 410–433): `halfSpaceCut`, `randomCutCount`, `expectedRandomCut`,
  `AreHalfSpaceSeparated`, `angleUniformMeasure_real_separated`, `expectedRandomCut_eq_half_sum`,
  `expectedRandomCut_fin_eq`, `expectedRandomCut_nonneg`, `expectedRandomCut_le_maxCutSize`,
  `expectedRandomCut_add_const`, `expectedRandomCut_ite_zero_pi`,
  `expectedRandomCut_spinToAngle_cutSpinVec`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2305_08536

/-! ### 1. Circle Distance Properties and Uniform Probability Measure on `Real.Angle` -/

/-- The quotient norm on `Real.Angle` (`= AddCircle (2 * π)`) equals `|θ.toReal|`, the shortest
geodesic distance to `0` on the unit circle $\mathbb{S}^1$. -/
theorem norm_angle_eq_abs_toReal (θ : Real.Angle) : ‖θ‖ = |θ.toReal| := by
  nth_rw 1 [← θ.coe_toReal]
  refine (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne' (x := θ.toReal)).mpr ?_
  rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
  exact θ.abs_toReal_le_pi

/-- Every angle in `Real.Angle` has norm at most `π`. -/
theorem norm_angle_le_pi (θ : Real.Angle) : ‖θ‖ ≤ Real.pi := by
  rw [norm_angle_eq_abs_toReal]
  exact θ.abs_toReal_le_pi

/-- The antipodal angle `(π : Real.Angle)` has norm `π`. -/
theorem norm_angle_coe_pi : ‖(Real.pi : Real.Angle)‖ = Real.pi := by
  rw [norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]

/-- For any real `x ∈ [0, π]`, the quotient norm of `(x : Real.Angle)` equals `x`. -/
theorem norm_angle_coe_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    ‖(x : Real.Angle)‖ = x := by
  rw [norm_angle_eq_abs_toReal, Real.Angle.abs_toReal_coe_eq_self_iff.mpr hx]

/-- An angle `θ : Real.Angle` has norm `π` if and only if `θ = (π : Real.Angle)`. -/
theorem norm_angle_eq_pi_iff {θ : Real.Angle} :
    ‖θ‖ = Real.pi ↔ θ = (Real.pi : Real.Angle) := by
  rw [norm_angle_eq_abs_toReal, abs_eq Real.pi_pos.le, Real.Angle.toReal_eq_pi_iff]
  refine ⟨fun h ↦ h.resolve_right fun hneg ↦ ?_, Or.inl⟩
  linarith [θ.neg_pi_lt_toReal]

/-- An angle `θ : Real.Angle` has geodesic norm `0` or `π` if and only if `θ = 0` or `θ = π`. -/
theorem norm_angle_eq_zero_or_pi_iff {θ : Real.Angle} :
    (‖θ‖ = 0 ∨ ‖θ‖ = Real.pi) ↔ (θ = 0 ∨ θ = (Real.pi : Real.Angle)) := by
  rw [norm_eq_zero, norm_angle_eq_pi_iff]

/-- The cosine of `θ : Real.Angle` equals the real cosine of its circle norm `‖θ‖ ∈ [0, π]`. -/
theorem cos_eq_cos_norm_angle (θ : Real.Angle) :
    Real.Angle.cos θ = Real.cos ‖θ‖ := by
  rw [norm_angle_eq_abs_toReal, Real.cos_abs, Real.Angle.cos_toReal]

/-- Borel measurable-space structure on `Real.Angle` inherited from `AddCircle (2 * Real.pi)`. -/
noncomputable scoped instance instMeasurableSpaceAngle : MeasurableSpace Real.Angle :=
  QuotientAddGroup.measurableSpace _

/-- Borel-space compatibility on `Real.Angle` inherited from `AddCircle (2 * Real.pi)`. -/
noncomputable scoped instance instBorelSpaceAngle : BorelSpace Real.Angle :=
  inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))

/-- Normalized Haar uniform probability measure on `Real.Angle` (`= AddCircle (2 * Real.pi)`). -/
noncomputable def angleUniformMeasure : MeasureTheory.Measure Real.Angle :=
  @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩

/-- Definitional unfolding of `angleUniformMeasure`. -/
theorem angleUniformMeasure_def :
    angleUniformMeasure = @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by
  rw [angleUniformMeasure]

/-- `angleUniformMeasure` is a probability measure on `Real.Angle`. -/
instance instIsProbabilityMeasureAngleUniformMeasure :
    MeasureTheory.IsProbabilityMeasure angleUniformMeasure := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact inferInstanceAs (MeasureTheory.IsProbabilityMeasure
    (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (2 * Real.pi))))

/-- `angleUniformMeasure` is an additive Haar measure on `Real.Angle`. -/
instance instIsAddHaarMeasureAngleUniformMeasure :
    MeasureTheory.Measure.IsAddHaarMeasure angleUniformMeasure := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact inferInstanceAs (MeasureTheory.Measure.IsAddHaarMeasure
    (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (2 * Real.pi))))

/-! ### 2. Random Hyperplane Rounding on the Torus and Expected Cut Size -/

/-- The positive half-space vertex subset induced by phase configuration `θ : V → Real.Angle` and
hyperplane normal angle `γ : Real.Angle`, consisting of vertices `i` with
`0 ≤ ⟪polarUnitVec (θ i), polarUnitVec γ⟫_ℝ`. -/
noncomputable def halfSpaceCut {V : Type*} [Fintype V] (θ : V → Real.Angle) (γ : Real.Angle) :
    Finset V :=
  @Finset.filter V (fun i ↦ 0 ≤ ⟪polarUnitVec (θ i), polarUnitVec γ⟫_ℝ)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `halfSpaceCut`. -/
theorem halfSpaceCut_def {V : Type*} [Fintype V] (θ : V → Real.Angle) (γ : Real.Angle)
    [DecidablePred fun i ↦ 0 ≤ ⟪polarUnitVec (θ i), polarUnitVec γ⟫_ℝ] :
    halfSpaceCut θ γ = Finset.univ.filter fun i ↦ 0 ≤ ⟪polarUnitVec (θ i), polarUnitVec γ⟫_ℝ := by
  simp only [halfSpaceCut]; congr

/-- Membership in `halfSpaceCut θ γ` in terms of Euclidean inner products of polar unit vectors. -/
theorem mem_halfSpaceCut_iff_inner {V : Type*} [Fintype V] {θ : V → Real.Angle} {γ : Real.Angle}
    {i : V} :
    i ∈ halfSpaceCut θ γ ↔ 0 ≤ ⟪polarUnitVec (θ i), polarUnitVec γ⟫_ℝ := by
  simp only [halfSpaceCut, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_halfSpaceCut {V : Type*} [Fintype V] {θ : V → Real.Angle} {γ : Real.Angle} {i : V} :
    i ∈ halfSpaceCut θ γ ↔ 0 ≤ Real.Angle.cos (θ i - γ) := by
  rw [mem_halfSpaceCut_iff_inner, inner_polarUnitVec]

section RandomCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of edges of `G` cut by the hyperplane normal `γ` applied to phase configuration `θ`. -/
noncomputable def randomCutCount (θ : V → Real.Angle) (γ : Real.Angle) : ℕ :=
  G.cutEdgeCount (halfSpaceCut θ γ) (halfSpaceCut θ γ)ᶜ

/-- Definitional unfolding of `randomCutCount`. -/
theorem randomCutCount_def (θ : V → Real.Angle) (γ : Real.Angle) :
    randomCutCount G θ γ = G.cutEdgeCount (halfSpaceCut θ γ) (halfSpaceCut θ γ)ᶜ := by
  rw [randomCutCount]

/-- Every hyperplane cut induced by `γ` cuts at most `G.maxCutSize` edges. -/
theorem randomCutCount_le_maxCutSize (θ : V → Real.Angle) (γ : Real.Angle) :
    randomCutCount G θ γ ≤ G.maxCutSize :=
  G.cutEdgeCount_compl_le_maxCutSize (halfSpaceCut θ γ)

/-- Expected number of cut edges under uniform random hyperplane rounding on `Real.Angle`:
$$\mathbb{E}[W_\theta] = \int_{\mathbb{S}^1} W_\theta(\gamma)\,d\mu(\gamma).$$ -/
noncomputable def expectedRandomCut (θ : V → Real.Angle) : ℝ :=
  ∫ γ : Real.Angle, (randomCutCount G θ γ : ℝ) ∂angleUniformMeasure

/-- Definitional unfolding of `expectedRandomCut`. -/
theorem expectedRandomCut_def (θ : V → Real.Angle) :
    expectedRandomCut G θ =
      ∫ γ : Real.Angle, (randomCutCount G θ γ : ℝ) ∂angleUniformMeasure := by
  rw [expectedRandomCut]

end RandomCut

/-- Separation predicate recording that a hyperplane with normal angle `γ` places `α` and `β` into
opposite half-spaces. -/
def AreHalfSpaceSeparated (α β γ : Real.Angle) : Prop :=
  (0 ≤ Real.Angle.cos (α - γ)) ↔ ¬ (0 ≤ Real.Angle.cos (β - γ))

/-- Definitional unfolding of `AreHalfSpaceSeparated`. -/
theorem areHalfSpaceSeparated_def (α β γ : Real.Angle) :
    AreHalfSpaceSeparated α β γ ↔
      ((0 ≤ Real.Angle.cos (α - γ)) ↔ ¬ (0 ≤ Real.Angle.cos (β - γ))) :=
  Iff.rfl

@[simp, grind =]
theorem areHalfSpaceSeparated_iff {α β γ : Real.Angle} :
    AreHalfSpaceSeparated α β γ ↔
      ((0 ≤ Real.Angle.cos (α - γ)) ↔ ¬ (0 ≤ Real.Angle.cos (β - γ))) :=
  Iff.rfl

/-- Symmetry of half-space separation in the pair of angles `(α, β)`. -/
theorem areHalfSpaceSeparated_symm {α β γ : Real.Angle} :
    AreHalfSpaceSeparated α β γ ↔ AreHalfSpaceSeparated β α γ := by
  rw [areHalfSpaceSeparated_iff, areHalfSpaceSeparated_iff]; tauto

private lemma measurableSet_separated (α β : Real.Angle) :
    MeasurableSet {γ : Real.Angle | AreHalfSpaceSeparated α β γ} := by
  have hA : ∀ θ : Real.Angle, MeasurableSet {γ : Real.Angle | 0 ≤ Real.Angle.cos (θ - γ)} :=
    fun θ ↦ measurableSet_Ici.preimage
      (Real.Angle.continuous_cos.comp (continuous_const.sub continuous_id)).measurable
  have heq : {γ : Real.Angle | AreHalfSpaceSeparated α β γ} =
      ({γ : Real.Angle | 0 ≤ Real.Angle.cos (α - γ)} \
          {γ : Real.Angle | 0 ≤ Real.Angle.cos (β - γ)}) ∪
        ({γ : Real.Angle | 0 ≤ Real.Angle.cos (β - γ)} \
          {γ : Real.Angle | 0 ≤ Real.Angle.cos (α - γ)}) := by
    ext γ; simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [heq]
  exact ((hA α).diff (hA β)).union ((hA β).diff (hA α))

private lemma cos_neg_of_mem_Ioo_pi_div_two {y : ℝ} (hy1 : Real.pi / 2 < y)
    (hy2 : y < 3 * Real.pi / 2) : Real.cos y < 0 := by
  have hpos := Real.cos_pos_of_mem_Ioo (x := y - Real.pi) ⟨by linarith, by linarith⟩
  have hcos : Real.cos y = -Real.cos (y - Real.pi) := by
    nth_rw 1 [show y = (y - Real.pi) + Real.pi by ring]
    exact Real.cos_add_pi (y - Real.pi)
  linarith

private lemma angleUniformMeasure_real_separated_coe_zero {a : ℝ} (ha0 : 0 ≤ a)
    (hapi : a ≤ Real.pi) :
    angleUniformMeasure.real {γ : Real.Angle | AreHalfSpaceSeparated (a : Real.Angle) 0 γ} =
      a / Real.pi := by
  let S : Set Real.Angle := {γ : Real.Angle | AreHalfSpaceSeparated (a : Real.Angle) 0 γ}
  have hS : MeasurableSet S := measurableSet_separated (a : Real.Angle) 0
  rw [← MeasureTheory.integral_indicator_one hS]
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : AddCircle (2 * Real.pi) → ℝ := fun γ ↦ S.indicator (1 : Real.Angle → ℝ) γ
  change ∫ γ : AddCircle (2 * Real.pi), f γ ∂AddCircle.haarAddCircle = a / Real.pi
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi / 2)]
  let E : Set ℝ := {x : ℝ | (0 ≤ Real.cos (a - x)) ↔ ¬ (0 ≤ Real.cos x)}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {x : ℝ | 0 ≤ Real.cos (a - x)} :=
      measurableSet_Ici.preimage
        (Real.continuous_cos.comp (continuous_const.sub continuous_id)).measurable
    have h2 : MeasurableSet {x : ℝ | 0 ≤ Real.cos x} :=
      measurableSet_Ici.preimage Real.continuous_cos.measurable
    have heq : E = ({x : ℝ | 0 ≤ Real.cos (a - x)} \ {x : ℝ | 0 ≤ Real.cos x}) ∪
        ({x : ℝ | 0 ≤ Real.cos x} \ {x : ℝ | 0 ≤ Real.cos (a - x)}) := by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]; tauto
    rw [heq]
    exact (h1.diff h2).union (h2.diff h1)
  let g : ℝ → ℝ := E.indicator fun _ ↦ 1
  have hg_eq : ∀ x : ℝ, f (x : AddCircle (2 * Real.pi)) = g x := by
    intro x
    have hmem : ((x : Real.Angle) ∈ S) ↔ x ∈ E := by
      simp only [S, E, Set.mem_ofPred_eq, areHalfSpaceSeparated_iff, zero_sub,
        Real.Angle.cos_neg, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
    change S.indicator (1 : Real.Angle → ℝ) (x : Real.Angle) = E.indicator (fun _ ↦ 1) x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  simp_rw [hg_eq]
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v := fun u v ↦ by
    have hfin : MeasureTheory.volume (Set.uIoc u v) ≠ ⊤ := by
      rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact intervalIntegrable_iff.mpr
      ((MeasureTheory.integrableOn_const (C := (1 : ℝ)) (hs := hfin) (hC := by simp)).indicator hE)
  rw [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-Real.pi / 2) (a - Real.pi / 2)) (hg_int (a - Real.pi / 2) (3 * Real.pi / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (a - Real.pi / 2) (Real.pi / 2)) (hg_int (Real.pi / 2) (3 * Real.pi / 2))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (Real.pi / 2) (a + Real.pi / 2)) (hg_int (a + Real.pi / 2) (3 * Real.pi / 2))
  rw [← hsplit1, ← hsplit2, ← hsplit3]
  have hae_Ioo : ∀ {u v : ℝ} (huv : u ≤ v) {c : ℝ},
      (∀ x ∈ Set.Ioo u v, g x = c) → ∫ x in u..v, g x = (v - u) * c := by
    intro u v huv c hc
    have hcongr : ∫ x in u..v, g x = ∫ _ in u..v, c := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x : ℝ, x ≠ v := by
        rw [MeasureTheory.ae_iff]
        simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
          MeasureTheory.measure_singleton v
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le huv] at hmem
      exact hc x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hI1 : ∫ x in (-Real.pi / 2)..(a - Real.pi / 2), g x = a := by
    rw [hae_Ioo (by linarith) (c := 1)]; · ring
    intro x hx
    have hcos_x : 0 ≤ Real.cos x :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
    have hcos_ax : ¬ (0 ≤ Real.cos (a - x)) :=
      not_le.mpr (cos_neg_of_mem_Ioo_pi_div_two (by linarith [hx.2]) (by linarith [hx.1]))
    have hxE : x ∈ E := by simp only [E, Set.mem_ofPred_eq]; tauto
    simp only [g, Set.indicator_of_mem hxE]
  have hI2 : ∫ x in (a - Real.pi / 2)..(Real.pi / 2), g x = 0 := by
    rw [hae_Ioo (by linarith) (c := 0)]; · ring
    intro x hx
    have hcos_x : 0 ≤ Real.cos x :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
    have hcos_ax : 0 ≤ Real.cos (a - x) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.2], by linarith [hx.1]⟩).le
    have hxE : x ∉ E := by simp only [E, Set.mem_ofPred_eq]; tauto
    simp only [g, Set.indicator_of_notMem hxE]
  have hI3 : ∫ x in (Real.pi / 2)..(a + Real.pi / 2), g x = a := by
    rw [hae_Ioo (by linarith) (c := 1)]; · ring
    intro x hx
    have hcos_x : ¬ (0 ≤ Real.cos x) :=
      not_le.mpr (cos_neg_of_mem_Ioo_pi_div_two hx.1 (by linarith [hx.2]))
    have hcos_ax : 0 ≤ Real.cos (a - x) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.2], by linarith [hx.1]⟩).le
    have hxE : x ∈ E := by simp only [E, Set.mem_ofPred_eq]; tauto
    simp only [g, Set.indicator_of_mem hxE]
  have hI4 : ∫ x in (a + Real.pi / 2)..(3 * Real.pi / 2), g x = 0 := by
    rw [hae_Ioo (by linarith) (c := 0)]; · ring
    intro x hx
    have hcos_x : ¬ (0 ≤ Real.cos x) :=
      not_le.mpr (cos_neg_of_mem_Ioo_pi_div_two (by linarith [hx.1]) hx.2)
    have hcos_ax : ¬ (0 ≤ Real.cos (a - x)) := by
      rw [← Real.cos_neg, neg_sub]
      exact not_le.mpr (cos_neg_of_mem_Ioo_pi_div_two (by linarith [hx.1]) (by linarith [hx.2]))
    have hxE : x ∉ E := by simp only [E, Set.mem_ofPred_eq]; tauto
    simp only [g, Set.indicator_of_notMem hxE]
  rw [hI1, hI2, hI3, hI4]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Under the uniform probability measure on `Real.Angle`, the probability that a random hyperplane
separates `α` and `β` equals `‖α - β‖ / π`. -/
theorem angleUniformMeasure_real_separated (α β : Real.Angle) :
    angleUniformMeasure.real {γ : Real.Angle | AreHalfSpaceSeparated α β γ} =
      ‖α - β‖ / Real.pi := by
  have hshift : ∀ ξ η : Real.Angle,
      angleUniformMeasure.real {γ : Real.Angle | AreHalfSpaceSeparated ξ η γ} =
        angleUniformMeasure.real {γ : Real.Angle | AreHalfSpaceSeparated (ξ - η) 0 γ} := by
    intro ξ η
    have hpre : ((· + η) ⁻¹' {γ : Real.Angle | AreHalfSpaceSeparated ξ η γ}) =
        {γ : Real.Angle | AreHalfSpaceSeparated (ξ - η) 0 γ} := by
      ext γ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, areHalfSpaceSeparated_iff, zero_sub]
      rw [show ξ - (γ + η) = ξ - η - γ by abel, show η - (γ + η) = -γ by abel]
    rw [← hpre]
    simp only [MeasureTheory.Measure.real, MeasureTheory.measure_preimage_add_right]
  by_cases hnonneg : 0 ≤ (α - β).toReal
  · rw [hshift α β]
    nth_rw 1 [← (α - β).coe_toReal]
    rw [angleUniformMeasure_real_separated_coe_zero hnonneg (α - β).toReal_le_pi,
      norm_angle_eq_abs_toReal, abs_of_nonneg hnonneg]
  · push Not at hnonneg
    have hsymm : {γ : Real.Angle | AreHalfSpaceSeparated α β γ} =
        {γ : Real.Angle | AreHalfSpaceSeparated β α γ} := by
      ext γ; exact areHalfSpaceSeparated_symm
    have hba_ne_pi : α - β ≠ (Real.pi : Real.Angle) := by
      intro hpi; rw [hpi, Real.Angle.toReal_pi] at hnonneg; linarith [Real.pi_pos]
    have hba_toReal : (β - α).toReal = -(α - β).toReal := by
      rw [show β - α = -(α - β) by abel]
      exact Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr hba_ne_pi
    have hba_nonneg : 0 ≤ (β - α).toReal := by linarith
    rw [hsymm, hshift β α]
    nth_rw 1 [← (β - α).coe_toReal]
    rw [angleUniformMeasure_real_separated_coe_zero hba_nonneg (β - α).toReal_le_pi,
      ← abs_of_nonneg hba_nonneg, ← norm_angle_eq_abs_toReal, norm_sub_rev]

private lemma sum_adjMatrix_eq_cutEdgeCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    ∑ i ∈ X, ∑ j ∈ Y, G.adjMatrix ℝ i j = (G.cutEdgeCount X Y : ℝ) := by
  have hdeg : ∀ i : V, ∑ j ∈ Y, G.adjMatrix ℝ i j = (G.degreeIn Y i : ℝ) := fun i ↦ by
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, SimpleGraph.degreeIn_def,
      SimpleGraph.neighborFinsetIn_def]
  simp_rw [hdeg]
  exact_mod_cast (G.cutEdgeCount_eq_sum_degreeIn_left X Y).symm

private lemma bipartition_double_sum_split {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (h : SimpleGraph.IsBipartition V₁ V₂) (F : V → V → ℝ) :
    (∑ i : V, ∑ j : V, F i j) =
      (∑ i ∈ V₁, ∑ j ∈ V₁, F i j) + (∑ i ∈ V₁, ∑ j ∈ V₂, F i j) +
        (∑ i ∈ V₂, ∑ j ∈ V₁, F i j) + (∑ i ∈ V₂, ∑ j ∈ V₂, F i j) := by
  obtain ⟨hdisj, hunion⟩ := SimpleGraph.isBipartition_iff.mp h
  rw [← hunion, Finset.sum_union hdisj]
  have hinner : ∀ S : Finset V,
      (∑ i ∈ S, ∑ j ∈ V₁ ∪ V₂, F i j) =
        (∑ i ∈ S, ∑ j ∈ V₁, F i j) + ∑ i ∈ S, ∑ j ∈ V₂, F i j := fun S ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hdisj
  rw [hinner V₁, hinner V₂]; ring

section ExpectedRandomCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma randomCutCount_cast_eq_half_sum_indicator (θ : V → Real.Angle) (γ : Real.Angle) :
    (randomCutCount G θ γ : ℝ) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        G.adjMatrix ℝ i j *
          {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'}.indicator 1 γ := by
  let X := halfSpaceCut θ γ
  let F : V → V → ℝ := fun i j ↦
    G.adjMatrix ℝ i j * {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'}.indicator 1 γ
  have hXX : ∑ i ∈ X, ∑ j ∈ X, F i j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hi' := mem_halfSpaceCut.mp hi
    have hj' := mem_halfSpaceCut.mp hj
    have hnot : γ ∉ {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'} := by
      simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff]; tauto
    simp only [F, Set.indicator_of_notMem hnot, mul_zero]
  have hXcXc : ∑ i ∈ Xᶜ, ∑ j ∈ Xᶜ, F i j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hi' : ¬ (0 ≤ Real.Angle.cos (θ i - γ)) := by
      simpa only [X, Finset.mem_compl, mem_halfSpaceCut] using hi
    have hj' : ¬ (0 ≤ Real.Angle.cos (θ j - γ)) := by
      simpa only [X, Finset.mem_compl, mem_halfSpaceCut] using hj
    have hnot : γ ∉ {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'} := by
      simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff]; tauto
    simp only [F, Set.indicator_of_notMem hnot, mul_zero]
  have hXXc : ∑ i ∈ X, ∑ j ∈ Xᶜ, F i j = (G.cutEdgeCount X Xᶜ : ℝ) := by
    rw [← sum_adjMatrix_eq_cutEdgeCount G X Xᶜ]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' := mem_halfSpaceCut.mp hi
    have hj' : ¬ (0 ≤ Real.Angle.cos (θ j - γ)) := by
      simpa only [X, Finset.mem_compl, mem_halfSpaceCut] using hj
    have hmem : γ ∈ {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'} := by
      simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff]; tauto
    simp only [F, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hXcX : ∑ i ∈ Xᶜ, ∑ j ∈ X, F i j = (G.cutEdgeCount X Xᶜ : ℝ) := by
    rw [G.cutEdgeCount_comm X Xᶜ, ← sum_adjMatrix_eq_cutEdgeCount G Xᶜ X]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : ¬ (0 ≤ Real.Angle.cos (θ i - γ)) := by
      simpa only [X, Finset.mem_compl, mem_halfSpaceCut] using hi
    have hj' := mem_halfSpaceCut.mp hj
    have hmem : γ ∈ {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'} := by
      simp only [Set.mem_ofPred_eq, areHalfSpaceSeparated_iff]; tauto
    simp only [F, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  change (G.cutEdgeCount X Xᶜ : ℝ) = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, F i j
  rw [bipartition_double_sum_split (SimpleGraph.isBipartition_compl X) F, hXX, hXXc, hXcX, hXcXc]
  ring

private lemma integrable_randomCutCount (θ : V → Real.Angle) :
    MeasureTheory.Integrable (fun γ : Real.Angle ↦ (randomCutCount G θ γ : ℝ))
      angleUniformMeasure := by
  rw [funext (randomCutCount_cast_eq_half_sum_indicator G θ)]
  refine (MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
  refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  exact ((MeasureTheory.integrable_const (1 : ℝ)).indicator
    (measurableSet_separated (θ i) (θ j))).const_mul (G.adjMatrix ℝ i j)

/-- Exact formula for the expected cut size under uniform random hyperplane rounding on the torus:
$$\mathbb{E}[W_\theta] = \frac{1}{2} \sum_{i \in V} \sum_{j \in V} A_{ij}
  \frac{\|\theta_i - \theta_j\|}{\pi}.$$ -/
theorem expectedRandomCut_eq_half_sum (θ : V → Real.Angle) :
    expectedRandomCut G θ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * (‖θ i - θ j‖ / Real.pi) := by
  let term : V → V → Real.Angle → ℝ := fun i j γ ↦
    G.adjMatrix ℝ i j * {γ' : Real.Angle | AreHalfSpaceSeparated (θ i) (θ j) γ'}.indicator 1 γ
  have hterm_int : ∀ i j : V, MeasureTheory.Integrable (term i j) angleUniformMeasure := fun i j ↦
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator
      (measurableSet_separated (θ i) (θ j))).const_mul (G.adjMatrix ℝ i j)
  have heq : (fun γ : Real.Angle ↦ (randomCutCount G θ γ : ℝ)) =
      fun γ ↦ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, term i j γ :=
    funext (randomCutCount_cast_eq_half_sum_indicator G θ)
  rw [expectedRandomCut_def, heq, MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ (f := fun i γ ↦ ∑ j : V, term i j γ)
    (fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (f := term i) (fun j _ ↦ hterm_int i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_indicator_one (measurableSet_separated (θ i) (θ j)),
    angleUniformMeasure_real_separated]

/-- Nonnegativity of the expected random-rounding cut value. -/
theorem expectedRandomCut_nonneg (θ : V → Real.Angle) :
    0 ≤ expectedRandomCut G θ := by
  rw [expectedRandomCut_eq_half_sum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  have hadj : 0 ≤ G.adjMatrix ℝ i j := by by_cases h : G.Adj i j <;> simp [h]
  exact mul_nonneg hadj (div_nonneg (norm_nonneg _) Real.pi_pos.le)

/-- Universal upper bound: for every phase configuration `θ`, the expected random-rounding cut
value is at most `G.maxCutSize`. -/
theorem expectedRandomCut_le_maxCutSize (θ : V → Real.Angle) :
    expectedRandomCut G θ ≤ (G.maxCutSize : ℝ) := by
  rw [expectedRandomCut_def]
  calc
    (∫ γ : Real.Angle, (randomCutCount G θ γ : ℝ) ∂angleUniformMeasure)
      ≤ ∫ _ : Real.Angle, (G.maxCutSize : ℝ) ∂angleUniformMeasure :=
      MeasureTheory.integral_mono (integrable_randomCutCount G θ)
        (MeasureTheory.integrable_const _) fun γ ↦ by
          exact_mod_cast randomCutCount_le_maxCutSize G θ γ
    _ = (G.maxCutSize : ℝ) := by
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Global rotational invariance of `expectedRandomCut`: shifting every phase by a constant angle
`c` preserves the expected cut value. -/
@[simp]
theorem expectedRandomCut_add_const (θ : V → Real.Angle) (c : Real.Angle) :
    expectedRandomCut G (fun i ↦ θ i + c) = expectedRandomCut G θ := by
  rw [expectedRandomCut_eq_half_sum, expectedRandomCut_eq_half_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [add_sub_add_right_eq_sub]

/-- For any vertex bipartition `(V₁, V₂)`, the bi-stable phase configuration assigning `0` to `V₁`
and `π` outside `V₁` achieves expected cut value equal to `G.cutEdgeCount V₁ V₂`. -/
theorem expectedRandomCut_ite_zero_pi {V₁ V₂ : Finset V} (h : SimpleGraph.IsBipartition V₁ V₂) :
    expectedRandomCut G (fun i ↦ if i ∈ V₁ then (0 : Real.Angle) else (Real.pi : Real.Angle)) =
      (G.cutEdgeCount V₁ V₂ : ℝ) := by
  have hdisj := (SimpleGraph.isBipartition_iff.mp h).1
  let θ_star : V → Real.Angle := fun i ↦
    if i ∈ V₁ then (0 : Real.Angle) else (Real.pi : Real.Angle)
  change expectedRandomCut G θ_star = (G.cutEdgeCount V₁ V₂ : ℝ)
  rw [expectedRandomCut_eq_half_sum]
  let F : V → V → ℝ := fun i j ↦ G.adjMatrix ℝ i j * (‖θ_star i - θ_star j‖ / Real.pi)
  have h11 : ∑ i ∈ V₁, ∑ j ∈ V₁, F i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp only [F, θ_star, hi, hj, ↓reduceIte, sub_self, norm_zero, zero_div, mul_zero]
  have h22 : ∑ i ∈ V₂, ∑ j ∈ V₂, F i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hi' : i ∉ V₁ := Finset.disjoint_right.mp hdisj hi
      have hj' : j ∉ V₁ := Finset.disjoint_right.mp hdisj hj
      simp only [F, θ_star, hi', hj', ↓reduceIte, sub_self, norm_zero, zero_div, mul_zero]
  have h12 : ∑ i ∈ V₁, ∑ j ∈ V₂, F i j = (G.cutEdgeCount V₁ V₂ : ℝ) := by
    rw [← sum_adjMatrix_eq_cutEdgeCount G V₁ V₂]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ V₁ := Finset.disjoint_right.mp hdisj hj
    simp only [F, θ_star, hi, hj', ↓reduceIte, zero_sub, norm_neg, norm_angle_coe_pi,
      div_self Real.pi_ne_zero, mul_one]
  have h21 : ∑ i ∈ V₂, ∑ j ∈ V₁, F i j = (G.cutEdgeCount V₁ V₂ : ℝ) := by
    rw [G.cutEdgeCount_comm V₁ V₂, ← sum_adjMatrix_eq_cutEdgeCount G V₂ V₁]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ∉ V₁ := Finset.disjoint_right.mp hdisj hi
    simp only [F, θ_star, hi', hj, ↓reduceIte, sub_zero, norm_angle_coe_pi,
      div_self Real.pi_ne_zero, mul_one]
  change (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, F i j) = (G.cutEdgeCount V₁ V₂ : ℝ)
  rw [bipartition_double_sum_split h F, h11, h12, h21, h22]; ring

/-- Evaluating `expectedRandomCut` on the polar encoding `spinToAngle ∘ cutSpinVec V₁` of any
bipartition `(V₁, V₂)` yields `G.cutEdgeCount V₁ V₂`. -/
theorem expectedRandomCut_spinToAngle_cutSpinVec {V₁ V₂ : Finset V}
    (h : SimpleGraph.IsBipartition V₁ V₂) :
    expectedRandomCut G (fun i ↦ spinToAngle (cutSpinVec V₁ i)) =
      (G.cutEdgeCount V₁ V₂ : ℝ) := by
  have heq : (fun i ↦ spinToAngle (cutSpinVec V₁ i)) =
      fun i ↦ if i ∈ V₁ then (0 : Real.Angle) else (Real.pi : Real.Angle) := by
    ext i
    by_cases hi : i ∈ V₁
    · simp only [hi, ↓reduceIte, cutSpinVec_apply_of_mem hi, spinToAngle_one]
    · simp only [hi, ↓reduceIte, cutSpinVec_apply_of_notMem hi, spinToAngle_neg_one]
  rw [heq, expectedRandomCut_ite_zero_pi G h]

end ExpectedRandomCut

private lemma sum_eq_two_mul_sum_Ioi_of_symm_diag_zero {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j : Fin n, F j i = F i j) (hdiag : ∀ i : Fin n, F i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  have herase : ∀ i : Fin n,
      ∑ j : Fin n, F i j = ∑ j ∈ Finset.univ.erase i, F i j := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ (F i) (Finset.mem_univ i), hdiag i, zero_add]
  simp_rw [herase]
  have hsplit : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hpart : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i, Finset.sum_union (hdisj i)]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    have h1 : ∀ i : Fin n, ∑ j ∈ Finset.Iio i, F i j = ∑ j : Fin n, if j < i then F i j else 0 :=
      fun i ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h2 : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j = ∑ j : Fin n, if i < j then F i j else 0 :=
      fun i ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [h1, h2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hF i j]
  rw [hpart, hswap, two_mul]

/-- Upper-triangular formula for `expectedRandomCut` on `Fin n`:
$$\mathbb{E}[W_\theta] = \sum_{1 \le i < j \le n} A_{ij} \frac{\|\theta_i - \theta_j\|}{\pi}.$$ -/
theorem expectedRandomCut_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → Real.Angle) :
    expectedRandomCut G θ =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, G.adjMatrix ℝ i j * (‖θ i - θ j‖ / Real.pi) := by
  rw [expectedRandomCut_eq_half_sum, sum_eq_two_mul_sum_Ioi_of_symm_diag_zero
    (fun i j ↦ G.adjMatrix ℝ i j * (‖θ i - θ j‖ / Real.pi))
    (fun i j ↦ by rw [(G.isSymm_adjMatrix (α := ℝ)).apply i j, norm_sub_rev])
    (fun i ↦ by simp)]
  ring

end Papers.arxiv_2305_08536

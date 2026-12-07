module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_08431.RolloutTail

/-!
# Canonical Joint Sampling Measure, Retraction Measurability, and Step Contraction

Defines the canonical joint product probability space `ZOSampleSpace` / `zoSampleMeasure` for
Algorithm 1, proves mutual independence and marginal
laws across outer iterations and inner batches, defines `radialRetract` for global measurability of
localized gradients, and establishes deterministic one-step noisy policy-gradient contraction for
Theorem 4.8 of `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.ZOSampleSpace`, `zoSampleMeasure`, `zoSampleMeasure_def`,
  `isProbabilityMeasure_zoSampleMeasure`, `zoSampleU`, `zoSampleU_def`, `zoSampleX0`,
  `zoSampleX0_def`, `hasLaw_zoSampleMeasure`, `iIndepFun_zoSampleMeasure`: canonical joint
  sampling space, projections, marginal laws, and mutual independence.
* `Papers.arxiv_2303_08431.radialRetract`, `radialRetract_mem_lambda`, `radialRetract_eq_self`,
  `measurable_frobNorm`, `measurable_gradC_radialRetract`, `measurable_truncRolloutCost_pair`:
  radial retraction onto `Lambda` and Borel measurability lemmas.
* `Papers.arxiv_2303_08431.exact_pg_contraction`, `noisy_pg_step_bound`, `geom_sum_le_inv`:
  deterministic one-step policy-gradient contraction and finite geometric series bound.

## Source correspondence

* `arxiv.tex`, Section 3
  and Section 4.2 (`\label{thm: conv of algo}`, lines 678--730), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_08431

/-! ### 1. Canonical Joint Sample Space and Independence Measure (`zoSampleMeasure`) -/

/-- Canonical joint sample space `(U_m^{(j)}, x_{0,m}^{(j)})_{m < M, j < J}` for Algorithm 1. -/
abbrev ZOSampleSpace (p n d J M : ℕ) :=
  Fin M → Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n)

/-- Product probability measure `∏_{m < M} ∏_{j < J} (policySphereMeasure p n d r × μ₀)` on
`ZOSampleSpace p n d J M`. -/
def zoSampleMeasure {n : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (p d J M : ℕ) (r : ℝ) :
    Measure (ZOSampleSpace p n d J M) :=
  Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin J ↦ (policySphereMeasure p n d r).prod μ₀

/-- Definitional expansion of `zoSampleMeasure`. -/
theorem zoSampleMeasure_def {n : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (p d J M : ℕ)
    (r : ℝ) :
    zoSampleMeasure μ₀ p d J M r =
      Measure.pi fun _ : Fin M ↦
        Measure.pi fun _ : Fin J ↦ (policySphereMeasure p n d r).prod μ₀ := by
  rfl

/-- `zoSampleMeasure` is a probability measure whenever `μ₀` is a probability measure and
`1 ≤ policyDim p n d`. -/
theorem isProbabilityMeasure_zoSampleMeasure {n p d : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ₀]
    (hD : 1 ≤ policyDim p n d) (J M : ℕ) (r : ℝ) :
    IsProbabilityMeasure (zoSampleMeasure μ₀ p d J M r) := by
  have : IsProbabilityMeasure (policySphereMeasure p n d r) :=
    isProbabilityMeasure_policySphereMeasure hD r
  rw [zoSampleMeasure_def]
  infer_instance

/-- Per-iteration sphere perturbation batch `U_m` extracted from `ZOSampleSpace`. -/
def zoSampleU {n p d J M : ℕ} (ω : ZOSampleSpace p n d J M) (m : ℕ) :
    Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  if hm : m < M then fun j ↦ (ω ⟨m, hm⟩ j).1 else 0

/-- Definitional expansion of `zoSampleU`. -/
theorem zoSampleU_def {n p d J M : ℕ} (ω : ZOSampleSpace p n d J M) (m : ℕ) :
    zoSampleU ω m = if hm : m < M then fun j ↦ (ω ⟨m, hm⟩ j).1 else 0 := by
  rfl

/-- Per-iteration initial-state batch `x₀_m` extracted from `ZOSampleSpace`. -/
def zoSampleX0 {n p d J M : ℕ} (ω : ZOSampleSpace p n d J M) (m : ℕ) :
    Fin J → EuclideanSpace ℝ (Fin n) :=
  if hm : m < M then fun j ↦ (ω ⟨m, hm⟩ j).2 else 0

/-- Definitional expansion of `zoSampleX0`. -/
theorem zoSampleX0_def {n p d J M : ℕ} (ω : ZOSampleSpace p n d J M) (m : ℕ) :
    zoSampleX0 ω m = if hm : m < M then fun j ↦ (ω ⟨m, hm⟩ j).2 else 0 := by
  rfl

private lemma zoSample_pair_eq {n p d J M : ℕ} (ω : ZOSampleSpace p n d J M)
    (m : Fin M) (j : Fin J) :
    (zoSampleU ω m.val j, zoSampleX0 ω m.val j) = ω m j := by
  rw [zoSampleU_def, zoSampleX0_def]
  split_ifs with hm
  · simp [Fin.eta]
  · exact (hm m.isLt).elim

/-- Each `(zoSampleU ω m j, zoSampleX0 ω m j)` has law `(policySphereMeasure p n d r).prod μ₀`
under `zoSampleMeasure μ₀ p d J M r`. -/
theorem hasLaw_zoSampleMeasure {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₀] (hD : 1 ≤ policyDim p n d) (J M : ℕ) (r : ℝ)
    (m : Fin M) (j : Fin J) :
    HasLaw (fun ω : ZOSampleSpace p n d J M ↦ (zoSampleU ω m.val j, zoSampleX0 ω m.val j))
      ((policySphereMeasure p n d r).prod μ₀) (zoSampleMeasure μ₀ p d J M r) := by
  have : IsProbabilityMeasure (policySphereMeasure p n d r) :=
    isProbabilityMeasure_policySphereMeasure hD r
  let ν := (policySphereMeasure p n d r).prod μ₀
  have h1 : MeasurePreserving (Function.eval m)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin J ↦ ν)
      (Measure.pi fun _ : Fin J ↦ ν) :=
    measurePreserving_eval (μ := fun _ : Fin M ↦ Measure.pi fun _ : Fin J ↦ ν) m
  have h2 : MeasurePreserving (Function.eval j) (Measure.pi fun _ : Fin J ↦ ν) ν :=
    measurePreserving_eval (μ := fun _ : Fin J ↦ ν) j
  have hmp : MeasurePreserving (fun ω : ZOSampleSpace p n d J M ↦ ω m j)
      (zoSampleMeasure μ₀ p d J M r) ν := by
    rw [zoSampleMeasure_def]
    exact h2.comp h1
  have heq : (fun ω : ZOSampleSpace p n d J M ↦ (zoSampleU ω m.val j, zoSampleX0 ω m.val j)) =
      fun ω ↦ ω m j := funext fun ω ↦ zoSample_pair_eq ω m j
  rw [heq]
  exact hmp.hasLaw

/-- The family `((zoSampleU ω m j, zoSampleX0 ω m j))_{m, j}` is mutually independent under
`zoSampleMeasure μ₀ p d J M r`. -/
theorem iIndepFun_zoSampleMeasure {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₀] (hD : 1 ≤ policyDim p n d) (J M : ℕ) (r : ℝ) :
    iIndepFun (fun q : Fin M × Fin J ↦
      fun ω : ZOSampleSpace p n d J M ↦ (zoSampleU ω q.1.val q.2, zoSampleX0 ω q.1.val q.2))
      (zoSampleMeasure μ₀ p d J M r) := by
  classical
  have : IsProbabilityMeasure (policySphereMeasure p n d r) :=
    isProbabilityMeasure_policySphereMeasure hD r
  have : IsProbabilityMeasure (zoSampleMeasure μ₀ p d J M r) :=
    isProbabilityMeasure_zoSampleMeasure μ₀ hD J M r
  let ν := (policySphereMeasure p n d r).prod μ₀
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let box : Fin M → Fin J → Set (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun m j ↦ if (m, j) ∈ S then sets (m, j) else Set.univ
  have hinter : (⋂ q ∈ S, (fun ω : ZOSampleSpace p n d J M ↦
        (zoSampleU ω q.1.val q.2, zoSampleX0 ω q.1.val q.2)) ⁻¹' sets q) =
      Set.univ.pi fun m : Fin M ↦ Set.univ.pi fun j : Fin J ↦ box m j := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, zoSample_pair_eq, Set.mem_univ_pi, box]
    exact ⟨fun h m j ↦ by split_ifs with hmem; exacts [h (m, j) hmem, trivial],
      fun h ⟨m, j⟩ hmem ↦ by simpa [hmem] using h m j⟩
  rw [hinter]
  nth_rw 1 [zoSampleMeasure_def]
  rw [Measure.pi_pi]
  have hinner : (∏ m : Fin M, (Measure.pi fun _ : Fin J ↦ ν)
        (Set.univ.pi fun j : Fin J ↦ box m j)) = ∏ m : Fin M, ∏ j : Fin J, ν (box m j) :=
    Finset.prod_congr rfl fun m _ ↦ Measure.pi_pi _ _
  rw [hinner, ← Fintype.prod_prod_type',
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin M × Fin J)) (· ∈ S)]
  have hrest : (∏ q ∈ Finset.univ.filter (· ∉ S), ν (box q.1 q.2)) = 1 :=
    Finset.prod_eq_one fun q hq ↦ by simp [box, (Finset.mem_filter.mp hq).2, measure_univ]
  rw [hrest, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hlaw := hasLaw_zoSampleMeasure μ₀ hD J M r q.1 q.2
  have hbox_eq : box q.1 q.2 = sets q := by
    dsimp [box]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hq).elim
  dsimp only [ν]
  rw [hbox_eq, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hsets q hq)]

/-! ### 2. Radial Retraction and Global Measurability Helpers -/

private lemma measurable_policyMatToEuclid {p n d : ℕ} :
    Measurable (policyMatToEuclid (p := p) (n := n) (d := d)) := by
  rw [show (policyMatToEuclid (p := p) (n := n) (d := d)) =
      fun M ↦ WithLp.toLp 2 fun ij : Fin p × (Fin n ⊕ Fin d) ↦ M ij.1 ij.2 by
    ext M ij; exact policyMatToEuclid_apply M ij]
  exact (PiLp.continuous_toLp 2 _).measurable.comp <|
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

private lemma measurable_euclidToPolicyMat {p n d : ℕ} :
    Measurable (euclidToPolicyMat (p := p) (n := n) (d := d)) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    rw [show (fun x : PolicyEuclid p n d ↦ euclidToPolicyMat x i j) = fun x ↦ x (i, j) from
      funext fun x ↦ euclidToPolicyMat_apply x i j]
    exact (PiLp.continuous_apply 2 _ (i, j)).measurable

/-- Measurability of the Frobenius norm on policy matrices. -/
theorem measurable_frobNorm {p n d : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ ‖M‖) := by
  rw [show (fun M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ ‖M‖) = fun M ↦ ‖policyMatToEuclid M‖ from
    funext fun M ↦ (norm_policyMatToEuclid M).symm]
  exact continuous_norm.measurable.comp measurable_policyMatToEuclid

/-- Radial retraction onto the closed Frobenius ball `Lambda Klin δ`. -/
def radialRetract {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (δ : ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  Klin + (δ / max δ ‖K - Klin‖) • (K - Klin)

/-- Definitional expansion of `radialRetract`. -/
theorem radialRetract_def {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (δ : ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    radialRetract Klin δ K = Klin + (δ / max δ ‖K - Klin‖) • (K - Klin) := by rfl

/-- The image of `radialRetract Klin δ` always lies inside `Lambda Klin δ` when `δ > 0`. -/
theorem radialRetract_mem_lambda {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    radialRetract Klin δ K ∈ Lambda Klin δ := by
  rw [mem_lambda_iff, radialRetract, add_sub_cancel_left, norm_smul]
  have hmax : 0 < max δ ‖K - Klin‖ := lt_max_of_lt_left hδ
  rw [Real.norm_of_nonneg (div_nonneg hδ.le hmax.le), div_mul_eq_mul_div, div_le_iff₀ hmax]
  exact mul_le_mul_of_nonneg_left (le_max_right δ _) hδ.le

/-- `radialRetract Klin δ` acts as the identity on `Lambda Klin δ`. -/
theorem radialRetract_eq_self {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    {δ : ℝ} (hδ : 0 < δ) {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK : K ∈ Lambda Klin δ) :
    radialRetract Klin δ K = K := by
  rw [mem_lambda_iff] at hK
  rw [radialRetract, max_eq_left hK, div_self hδ.ne', one_smul, add_sub_cancel]

private lemma continuous_euclid_radialRetract {p n d : ℕ}
    (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun x : PolicyEuclid p n d ↦
      policyMatToEuclid (radialRetract Klin δ (euclidToPolicyMat x))) := by
  let xlin : PolicyEuclid p n d := policyMatToEuclid Klin
  have heq : (fun x : PolicyEuclid p n d ↦
      policyMatToEuclid (radialRetract Klin δ (euclidToPolicyMat x))) =
      fun x ↦ xlin + (δ / max δ ‖x - xlin‖) • (x - xlin) := by
    ext x ij
    have hnorm : ‖euclidToPolicyMat x - Klin‖ = ‖x - xlin‖ := by
      rw [← norm_policyMatToEuclid, policyMatToEuclid_sub, policyMatToEuclid_euclidToPolicyMat]
    rw [radialRetract, policyMatToEuclid_add, policyMatToEuclid_smul, policyMatToEuclid_sub,
      policyMatToEuclid_euclidToPolicyMat, hnorm]
  rw [heq]
  have hsub : Continuous (fun x : PolicyEuclid p n d ↦ x - xlin) :=
    continuous_id.sub continuous_const
  exact continuous_const.add
    ((continuous_const.div (continuous_const.max (continuous_norm.comp hsub))
      fun x ↦ (lt_max_of_lt_left hδ).ne').smul hsub)

/-- Measurability of `K ↦ gradC (radialRetract Klin δ K)` when `gradC` is `h`-Lipschitz on
`Lambda Klin δ`. -/
theorem measurable_gradC_radialRetract {p n d : ℕ}
    {Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ h : ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hδ : 0 < δ) (hh : 0 < h)
    (hLip : ∀ K₁ ∈ Lambda Klin δ, ∀ K₂ ∈ Lambda Klin δ, ‖gradC K₁ - gradC K₂‖ ≤ h * ‖K₁ - K₂‖) :
    Measurable (fun K ↦ gradC (radialRetract Klin δ K)) := by
  let rE : PolicyEuclid p n d → PolicyEuclid p n d := fun y ↦
    policyMatToEuclid (radialRetract Klin δ (euclidToPolicyMat y))
  let gE : PolicyEuclid p n d → PolicyEuclid p n d := fun y ↦
    policyMatToEuclid (gradC (radialRetract Klin δ (euclidToPolicyMat y)))
  have hgE_cont : Continuous gE := by
    refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.1 (continuous_euclid_radialRetract Klin hδ)
      x (ε / h) (div_pos hε hh)
    refine ⟨η, hη, fun y hy ↦ ?_⟩
    have hdist_r : ‖rE y - rE x‖ < ε / h := by simpa [rE, dist_eq_norm] using hball y hy
    have h1 := hLip _ (radialRetract_mem_lambda Klin hδ (euclidToPolicyMat y))
      _ (radialRetract_mem_lambda Klin hδ (euclidToPolicyMat x))
    rw [show ‖radialRetract Klin δ (euclidToPolicyMat y) -
        radialRetract Klin δ (euclidToPolicyMat x)‖ = ‖rE y - rE x‖ by
      rw [← norm_policyMatToEuclid, policyMatToEuclid_sub]] at h1
    rw [dist_eq_norm, show gE y - gE x = policyMatToEuclid (gradC (radialRetract Klin δ
        (euclidToPolicyMat y)) - gradC (radialRetract Klin δ (euclidToPolicyMat x))) from
      (policyMatToEuclid_sub _ _).symm, norm_policyMatToEuclid]
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hdist_r hh).trans_eq (mul_div_cancel₀ _ hh.ne'))
  rw [show (fun K ↦ gradC (radialRetract Klin δ K)) =
      fun K ↦ euclidToPolicyMat (gE (policyMatToEuclid K)) by
    ext K i j; simp [gE, euclidToPolicyMat_policyMatToEuclid]]
  exact measurable_euclidToPolicyMat.comp (hgE_cont.measurable.comp measurable_policyMatToEuclid)

/-- Joint measurability of `truncRolloutCost` in `(K, x₀)` when `φ` is continuous. -/
theorem measurable_truncRolloutCost_pair {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ) (T : ℕ) :
    Measurable fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      truncRolloutCost A B C Q R φ q.1 q.2 T := by
  simpa only [zero_add] using (continuous_truncRolloutCost_pair A B C Q R hφ 0 T).measurable

/-! ### 3. Deterministic Policy-Gradient Contraction and Geometric Sum Bound -/

private lemma one_sub_sqrt_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp ?_
  rw [Real.sq_sqrt (by linarith)]; nlinarith

/-- One-step squared-distance contraction of exact gradient descent under local strong convexity
and smoothness around `Kstar`. -/
theorem exact_pg_contraction {n p d : ℕ}
    {Klin Kstar K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ μ h η : ℝ}
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hh : 0 < h) (hη_pos : 0 < η) (hη_lt : η < 1 / h)
    (hKstar : Kstar ∈ Lambda Klin (δ / 3)) (hgrad_star : gradC Kstar = 0)
    (hquad : ∀ u ∈ Lambda Klin (3 * δ), ∀ v ∈ Lambda Klin (3 * δ),
      (μ / 2) * ‖v - u‖ ^ 2 ≤ f v - f u - policyInnerCLM (gradC u) (v - u) ∧
        f v - f u - policyInnerCLM (gradC u) (v - u) ≤ (h / 2) * ‖v - u‖ ^ 2)
    (hLip : ∀ K₁ ∈ Lambda Klin δ, ∀ K₂ ∈ Lambda Klin δ, ‖gradC K₁ - gradC K₂‖ ≤ h * ‖K₁ - K₂‖)
    (hKKstar : ‖K - Kstar‖ ≤ δ / 3) :
    ‖(K - η • gradC K) - Kstar‖ ^ 2 ≤ (1 - η * μ) * ‖K - Kstar‖ ^ 2 := by
  have hKstar_mem1 : Kstar ∈ Lambda Klin δ := by rw [mem_lambda_iff] at hKstar ⊢; linarith
  have hKstar_mem3 : Kstar ∈ Lambda Klin (3 * δ) := by rw [mem_lambda_iff] at hKstar ⊢; linarith
  have hK_mem23 : K ∈ Lambda Klin (2 * δ / 3) := by
    rw [mem_lambda_iff] at hKstar ⊢
    calc ‖K - Klin‖ = ‖(K - Kstar) + (Kstar - Klin)‖ := by abel_nf
      _ ≤ ‖K - Kstar‖ + ‖Kstar - Klin‖ := norm_add_le _ _
      _ ≤ δ / 3 + δ / 3 := add_le_add hKKstar hKstar
      _ = 2 * δ / 3 := by ring
  have hK_mem1 : K ∈ Lambda Klin δ := by rw [mem_lambda_iff] at hK_mem23 ⊢; linarith
  have hK_mem3 : K ∈ Lambda Klin (3 * δ) := by rw [mem_lambda_iff] at hK_mem23 ⊢; linarith
  have hgrad_norm : ‖gradC K‖ ≤ h * (δ / 3) := by
    have h1 := hLip K hK_mem1 Kstar hKstar_mem1
    rw [hgrad_star, sub_zero] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hKKstar hh.le)
  let K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ := K - (1 / h) • gradC K
  have hK'_mem3 : K' ∈ Lambda Klin (3 * δ) := by
    rw [mem_lambda_iff] at hK_mem23 ⊢
    have hstep : ‖(1 / h) • gradC K‖ ≤ δ / 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hgrad_norm (by positivity)).trans_eq (by field_simp [hh.ne'])
    calc ‖K' - Klin‖ = ‖(K - Klin) - (1 / h) • gradC K‖ := by dsimp [K']; abel_nf
      _ ≤ ‖K - Klin‖ + ‖(1 / h) • gradC K‖ := norm_sub_le _ _
      _ ≤ 3 * δ := by linarith
  have hsmooth := (hquad K hK_mem3 K' hK'_mem3).2
  have hK'_sub : K' - K = -((1 / h) • gradC K) := by dsimp [K']; abel
  have hinner_grad : policyInnerCLM (gradC K) (K' - K) = -(1 / h) * ‖gradC K‖ ^ 2 := by
    rw [hK'_sub, map_neg, map_smul, smul_eq_mul, policyInnerCLM_apply,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]; ring
  have hnorm_K'_K : (h / 2) * ‖K' - K‖ ^ 2 = (1 / (2 * h)) * ‖gradC K‖ ^ 2 := by
    rw [hK'_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hh.ne']
  have hgrad_star_zero : ∀ v, policyInnerCLM (gradC Kstar) (v - Kstar) = 0 := fun v ↦ by
    rw [hgrad_star, policyInnerCLM_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hmin_le : f Kstar ≤ f K' := by
    have h1 := (hquad Kstar hKstar_mem3 K' hK'_mem3).1
    rw [hgrad_star_zero, sub_zero] at h1; nlinarith [sq_nonneg ‖K' - Kstar‖]
  have hgrad_sq_le : ‖gradC K‖ ^ 2 ≤ 2 * h * (f K - f Kstar) := by
    rw [hinner_grad, hnorm_K'_K] at hsmooth
    have h2 : (1 / (2 * h)) * ‖gradC K‖ ^ 2 ≤ f K - f Kstar := by
      have h2h : (1 / h) * ‖gradC K‖ ^ 2 = 2 * ((1 / (2 * h)) * ‖gradC K‖ ^ 2) := by
        field_simp [hh.ne']
      linarith
    exact ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * h))).trans_eq'
      (by field_simp [hh.ne'])
  have hsc := (hquad K hK_mem3 Kstar hKstar_mem3).1
  have hinner_id : ⟪gradC K, K - Kstar⟫_ℝ = -policyInnerCLM (gradC K) (Kstar - K) := by
    rw [policyInnerCLM_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← inner_neg_right, neg_sub]
  have hinner_ge : (μ / 2) * ‖K - Kstar‖ ^ 2 + (f K - f Kstar) ≤ ⟪gradC K, K - Kstar⟫_ℝ := by
    rw [norm_sub_rev] at hsc; linarith [hsc, hinner_id]
  have hexp : ‖(K - η • gradC K) - Kstar‖ ^ 2 =
      ‖K - Kstar‖ ^ 2 - 2 * η * ⟪gradC K, K - Kstar⟫_ℝ + η ^ 2 * ‖gradC K‖ ^ 2 := by
    have hsm : ⟪K - Kstar, η • gradC K⟫_ℝ = η * ⟪gradC K, K - Kstar⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [show (K - η • gradC K) - Kstar = (K - Kstar) - η • gradC K by abel, norm_sub_sq_real,
      hsm, norm_smul, Real.norm_of_nonneg hη_pos.le]; ring
  have hfk_ge : 0 ≤ f K - f Kstar := by
    have h1 := (hquad Kstar hKstar_mem3 K hK_mem3).1
    rw [hgrad_star_zero, sub_zero] at h1; nlinarith [sq_nonneg ‖K - Kstar‖]
  have h1m_pos : 0 < 1 - η * h := by linarith [(lt_div_iff₀ hh).mp hη_lt]
  have h1 := mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 2 * η)
  have h2 := mul_le_mul_of_nonneg_left hgrad_sq_le (sq_nonneg η)
  have hdrop : 0 ≤ 2 * η * (1 - η * h) * (f K - f Kstar) := by positivity
  linarith [hexp]

/-- One-step noisy policy-gradient contraction and invariance inside `closedBall Kstar (δ / 3)`. -/
theorem noisy_pg_step_bound {n p d : ℕ}
    {Klin Kstar K gHat : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ μ h η e_grad : ℝ}
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hh : 0 < h) (hμh : μ ≤ h) (hη_pos : 0 < η) (hη_lt : η < 1 / h)
    (hKstar : Kstar ∈ Lambda Klin (δ / 3)) (hgrad_star : gradC Kstar = 0)
    (hquad : ∀ u ∈ Lambda Klin (3 * δ), ∀ v ∈ Lambda Klin (3 * δ),
      (μ / 2) * ‖v - u‖ ^ 2 ≤ f v - f u - policyInnerCLM (gradC u) (v - u) ∧
        f v - f u - policyInnerCLM (gradC u) (v - u) ≤ (h / 2) * ‖v - u‖ ^ 2)
    (hLip : ∀ K₁ ∈ Lambda Klin δ, ∀ K₂ ∈ Lambda Klin δ, ‖gradC K₁ - gradC K₂‖ ≤ h * ‖K₁ - K₂‖)
    (hKKstar : ‖K - Kstar‖ ≤ δ / 3) (he_le : e_grad ≤ δ * μ / 6)
    (hgHat : ‖gHat - gradC K‖ ≤ e_grad) :
    ‖pgStep η K gHat - Kstar‖ ≤ Real.sqrt (1 - η * μ) * ‖K - Kstar‖ + η * e_grad ∧
      ‖pgStep η K gHat - Kstar‖ ≤ δ / 3 := by
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ
  have hημ_le1 : η * μ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hμh hη_pos.le).trans ((lt_div_iff₀ hh).mp hη_lt).le
  have hsqrt : ‖(K - η • gradC K) - Kstar‖ ≤ Real.sqrt (1 - η * μ) * ‖K - Kstar‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact exact_pg_contraction hδ hμ hh hη_pos hη_lt hKstar hgrad_star hquad hLip hKKstar
  have htri : ‖pgStep η K gHat - Kstar‖ ≤ Real.sqrt (1 - η * μ) * ‖K - Kstar‖ + η * e_grad := by
    rw [pgStep_def, show (K - η • gHat) - Kstar =
      ((K - η • gradC K) - Kstar) - η • (gHat - gradC K) by rw [smul_sub]; abel]
    have hnoise : ‖η • (gHat - gradC K)‖ ≤ η * e_grad := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; exact mul_le_mul_of_nonneg_left hgHat hη_pos.le
    exact (norm_sub_le _ _).trans (add_le_add hsqrt hnoise)
  have hδ3 : ‖pgStep η K gHat - Kstar‖ ≤ δ / 3 := by
    calc ‖pgStep η K gHat - Kstar‖
        ≤ Real.sqrt (1 - η * μ) * ‖K - Kstar‖ + η * e_grad := htri
      _ ≤ (1 - η * μ / 2) * (δ / 3) + η * (δ * μ / 6) :=
          add_le_add (mul_le_mul (one_sub_sqrt_bound hημ_pos.le hημ_le1) hKKstar (norm_nonneg _)
            (by linarith)) (mul_le_mul_of_nonneg_left he_le hη_pos.le)
      _ = δ / 3 := by ring
  exact ⟨htri, hδ3⟩

/-- Finite geometric partial-sum bound `∑_{k < M} r^k ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, r ^ k ≤ 1 / (1 - r) := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_div_iff_of_pos_right hsub]
  linarith [pow_nonneg hr0 M]

end Papers.arxiv_2303_08431

end
end

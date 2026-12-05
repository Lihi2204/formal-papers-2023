module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Definitions and Doubling Measure Preliminaries

Core definitions and metric measure space preliminaries for *Characterization of the upper Assouad
codimension*: the lower and upper Assouad codimensions, the lower and upper Aikawa conditions,
uniform porosity equivalence, fractional Gagliardo-type energy on balls, quantitative doubling
bounds, and closure invariance of the upper Assouad codimension and upper Aikawa condition.

## Main declarations

- `Papers.arxiv_2311_12748.scaleBound`: Upper radius bound $\mathrm{diam}(E)$ (or
  $\mathrm{diam}(X)$ when $\mathrm{diam}(E) = 0$) in `ℝ≥0∞`.
- `Papers.arxiv_2311_12748.lowerAssouadCodim`: Lower Assouad codimension
  $\underline{\mathrm{co\,dim}}_A(E)$.
- `Papers.arxiv_2311_12748.aikawaWeight`: Inverse-distance weight
  $\mathrm{dist}(\cdot, E)^{-\alpha}$.
- `Papers.arxiv_2311_12748.SatisfiesLowerAikawa`: Lower Aikawa condition with exponent $\alpha$.
- `Papers.arxiv_2311_12748.isUniformlyPorous_iff_forall_ball`: Equivalence between
  `Metric.IsUniformlyPorous` and the ball-in-ball porosity condition of Section 2.1.
- `Papers.arxiv_2311_12748.upperAssouadCodim`: Upper Assouad codimension
  $\overline{\mathrm{co\,dim}}_A(E)$.
- `Papers.arxiv_2311_12748.SatisfiesUpperAikawa`: Upper Aikawa condition with exponent $\alpha$.
- `Papers.arxiv_2311_12748.fracEnergy`: Fractional double-integral energy on a set.
- `Papers.arxiv_2311_12748.secondCountableTopology_of_openBall_doubling`: Second countability
  from open-ball doubling and ball nondegeneracy/finiteness.
- `Papers.arxiv_2311_12748.measurable_fracEnergy_kernel`: Product measurability of the
  fractional energy kernel.
- `Papers.arxiv_2311_12748.upperAssouadCodim_le_log2`: Upper bound
  $\overline{\mathrm{co\,dim}}_A(E) \le \log_2 c_\mu$.
- `Papers.arxiv_2311_12748.satisfiesUpperAikawa_closure`: Persistence of the upper Aikawa
  condition under topological closure.

## Source correspondence

- Section 2 (`\label{s.notation}`): standing doubling Borel measure setup and
  \eqref{eq:QDoublingDim}.
- Definition 2.1 (`\label{d.lowerassouad}`, `\label{e.lascd}`): `lowerAssouadCodim`.
- Definition 2.2 (`\label{d.loweraikawa}`, `\label{e.aikawa}`): `SatisfiesLowerAikawa`.
- Section 2.1 (`\label{t.self_aikawa}` preamble): `Metric.IsUniformlyPorous` and
  `isUniformlyPorous_iff_forall_ball`.
- Definition 2.5 (`\label{d.upperassouad}`, `\label{e.uascd}`): `upperAssouadCodim`.
- Definition 2.6 (`\label{d.upperaikawa}`): `SatisfiesUpperAikawa`.
- Section 5 (`\label{t.difficult_converse}` first paragraph): `satisfiesUpperAikawa_closure`.
-/

@[expose] public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- Upper radius scale bound for a subset `E` of a pseudometric space `X`: equals
`Metric.ediam E` when `0 < Metric.ediam E`, and `Metric.ediam Set.univ` otherwise. -/
noncomputable def scaleBound (E : Set X) : ℝ≥0∞ :=
  if 0 < Metric.ediam E then Metric.ediam E else Metric.ediam (Set.univ : Set X)

/-- Definitional unfolding of `scaleBound`. -/
theorem scaleBound_def (E : Set X) :
    scaleBound E = if 0 < Metric.ediam E then Metric.ediam E else Metric.ediam (Set.univ : Set X) :=
  rfl

/-- `scaleBound (closure E)` equals `scaleBound E`. -/
@[simp]
theorem scaleBound_closure (E : Set X) : scaleBound (closure E) = scaleBound E := by
  simp [scaleBound_def, Metric.ediam_closure]

/-- In a nontrivial metric space, `scaleBound E` is strictly positive for every set `E`. -/
theorem scaleBound_pos {Y : Type*} [MetricSpace Y] [Nontrivial Y] (E : Set Y) :
    0 < scaleBound E := by
  rw [scaleBound_def]
  split_ifs with h
  · exact h
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
    exact lt_of_lt_of_le (edist_pos.mpr hxy)
      (Metric.edist_le_ediam_of_mem (mem_univ x) (mem_univ y))

/-- The lower Assouad codimension $\underline{\mathrm{co\,dim}}_A(E)$ of a subset `E` with respect
to a measure `μ`, defined as the supremum of all exponents `Q ≥ 0` admitting `C > 0` such that
`μ (thickening r E ∩ ball z R) ≤ C * (r / R) ^ Q * μ (ball z R)` for all `z ∈ E` and
`0 < r < R < scaleBound E`. -/
noncomputable def lowerAssouadCodim [MeasurableSpace X] (μ : Measure X) (E : Set X) : ℝ :=
  sSup {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
      μ (Metric.thickening r E ∩ Metric.ball z R) ≤
        ENNReal.ofReal (C * (r / R) ^ Q) * μ (Metric.ball z R)}

/-- Definitional unfolding of `lowerAssouadCodim`. -/
theorem lowerAssouadCodim_def [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    lowerAssouadCodim μ E =
      sSup {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
        ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
          μ (Metric.thickening r E ∩ Metric.ball z R) ≤
            ENNReal.ofReal (C * (r / R) ^ Q) * μ (Metric.ball z R)} :=
  rfl

/-- Inverse-distance Aikawa weight $\mathrm{dist}(y, E)^{-\alpha}$ in `ℝ≥0∞`. -/
noncomputable def aikawaWeight (E : Set X) (α : ℝ) (y : X) : ℝ≥0∞ :=
  (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α

/-- Definitional unfolding of `aikawaWeight`. -/
theorem aikawaWeight_def (E : Set X) (α : ℝ) :
    aikawaWeight E α = fun y : X ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α :=
  rfl

/-- Pointwise evaluation of `aikawaWeight`. -/
@[simp]
theorem aikawaWeight_apply (E : Set X) (α : ℝ) (y : X) :
    aikawaWeight E α y = (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α :=
  rfl

/-- Lower Aikawa condition with exponent `α`: there exists `C > 0` such that
`⨍⁻ y in ball z R, (ENNReal.ofReal (infDist y E))⁻¹ ^ α ∂μ ≤ ENNReal.ofReal (C * R ^ (-α))`
for all `z ∈ E` and `0 < R < scaleBound E`. -/
def SatisfiesLowerAikawa [MeasurableSpace X] (μ : Measure X) (E : Set X) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R < scaleBound E →
      (⨍⁻ y in Metric.ball z R, (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α ∂μ) ≤
        ENNReal.ofReal (C * R ^ (-α))

/-- Definitional unfolding of `SatisfiesLowerAikawa`. -/
theorem satisfiesLowerAikawa_def [MeasurableSpace X] (μ : Measure X) (E : Set X) (α : ℝ) :
    SatisfiesLowerAikawa μ E α =
      (∃ C : ℝ, 0 < C ∧
        ∀ z ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R < scaleBound E →
          (⨍⁻ y in Metric.ball z R, (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α ∂μ) ≤
            ENNReal.ofReal (C * R ^ (-α))) :=
  rfl

/-- Equivalence between the canonical uniform porosity predicate `Metric.IsUniformlyPorous E`
and the open-ball porosity condition (`∃ C > 0, ∀ x r > 0, ∃ y,
ball y (C * r) ⊆ ball x r \ E`). -/
theorem isUniformlyPorous_iff_forall_ball (E : Set X) :
    Metric.IsUniformlyPorous E ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (x : X) {r : ℝ}, 0 < r → ∃ y : X, Metric.ball y (C * r) ⊆ Metric.ball x r \ E := by
  constructor
  · intro hE
    obtain ⟨α, ⟨hα0, hα1⟩, hα⟩ := Metric.isUniformlyPorous_iff.mp hE
    refine ⟨α / 2, half_pos hα0, fun x r hr ↦ ?_⟩
    by_cases hdisj : Disjoint (Metric.ball x (r / 4)) E
    · refine ⟨x, fun w hw ↦ ?_⟩
      rw [Metric.mem_ball] at hw
      have hwx : dist w x < r / 4 := lt_of_lt_of_le hw (by nlinarith)
      exact ⟨Metric.mem_ball.mpr (by linarith),
        Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr hwx)⟩
    · obtain ⟨e, heB, heE⟩ := Set.not_disjoint_iff.mp hdisj
      obtain ⟨y, hyB, hy_disj⟩ := hα e heE (r / 2) (half_pos hr)
      refine ⟨y, fun w hw ↦ ⟨?_, fun hwE ↦ ?_⟩⟩
      · rw [Metric.mem_ball] at hw hyB heB ⊢
        have hwy : dist w y < α * (r / 2) := by linarith
        have h1 : α * (r / 2) < r / 4 := by nlinarith
        linarith [dist_triangle w y x, dist_triangle y e x]
      · rw [show α / 2 * r = α * (r / 2) by ring] at hw
        exact Set.disjoint_left.mp hy_disj hw hwE
  · rintro ⟨C, hC, hball⟩
    rw [Metric.isUniformlyPorous_iff_exists_pos]
    refine ⟨C, hC, fun x _ r hr ↦ ?_⟩
    obtain ⟨y, hy⟩ := hball x hr
    have hy_mem : y ∈ Metric.ball y (C * r) := Metric.mem_ball_self (mul_pos hC hr)
    exact ⟨y, (hy hy_mem).1, Set.disjoint_left.mpr fun z hz ↦ (hy hz).2⟩

/-- The upper Assouad codimension $\overline{\mathrm{co\,dim}}_A(E)$ of a subset `E` with respect
to a measure `μ`, defined as the infimum of all exponents `Q ≥ 0` admitting `c > 0` such that
`c * (r / R) ^ Q * μ (ball z R) ≤ μ (thickening r E ∩ ball z R)` for all `z ∈ E` and
`0 < r < R < scaleBound E`. -/
noncomputable def upperAssouadCodim [MeasurableSpace X] (μ : Measure X) (E : Set X) : ℝ :=
  sInf {Q : ℝ | 0 ≤ Q ∧ ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
      ENNReal.ofReal (c * (r / R) ^ Q) * μ (Metric.ball z R) ≤
        μ (Metric.thickening r E ∩ Metric.ball z R)}

/-- Definitional unfolding of `upperAssouadCodim`. -/
theorem upperAssouadCodim_def [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    upperAssouadCodim μ E =
      sInf {Q : ℝ | 0 ≤ Q ∧ ∃ c : ℝ, 0 < c ∧
        ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
          ENNReal.ofReal (c * (r / R) ^ Q) * μ (Metric.ball z R) ≤
            μ (Metric.thickening r E ∩ Metric.ball z R)} :=
  rfl

/-- Upper Aikawa condition with exponent `α`: for every `ε > 0`, there exists `δ > 0` such that
whenever `z ∈ E`, `0 < R < scaleBound E`, and `K` is a Borel set with
`μ (ball z R \ K) ≤ δ * μ (ball z R)`, the set average of `1_K(y) / dist(y, E)^α` on `ball z R`
is at least `R ^ (-α) / ε`. -/
def SatisfiesUpperAikawa [MeasurableSpace X] (μ : Measure X) (E : Set X) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R < scaleBound E →
      ∀ K : Set X, MeasurableSet[borel X] K →
        μ (Metric.ball z R \ K) ≤ ENNReal.ofReal δ * μ (Metric.ball z R) →
          ENNReal.ofReal (R ^ (-α) / ε) ≤
            ⨍⁻ y in Metric.ball z R,
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ

/-- Definitional unfolding of `SatisfiesUpperAikawa`. -/
theorem satisfiesUpperAikawa_def [MeasurableSpace X] (μ : Measure X) (E : Set X) (α : ℝ) :
    SatisfiesUpperAikawa μ E α =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R < scaleBound E →
          ∀ K : Set X, MeasurableSet[borel X] K →
            μ (Metric.ball z R \ K) ≤ ENNReal.ofReal δ * μ (Metric.ball z R) →
              ENNReal.ofReal (R ^ (-α) / ε) ≤
                ⨍⁻ y in Metric.ball z R,
                  K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ) :=
  rfl

/-- Fractional double-integral energy $\int_B \int_B \frac{|u(x)-u(y)|^p}{d(x,y)^{sp}
\mu(B(x,d(x,y)))}\,dy\,dx$ in `ℝ≥0∞`. -/
noncomputable def fracEnergy [MeasurableSpace X]
    (μ : Measure X) (s p : ℝ) (B : Set X) (u : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in B, ∫⁻ y in B,
    ENNReal.ofReal (|u x - u y| ^ p) /
      (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y))) ∂μ ∂μ

/-- Definitional unfolding of `fracEnergy`. -/
theorem fracEnergy_def [MeasurableSpace X]
    (μ : Measure X) (s p : ℝ) (B : Set X) (u : X → ℝ) :
    fracEnergy μ s p B u =
      ∫⁻ x in B, ∫⁻ y in B,
        ENNReal.ofReal (|u x - u y| ^ p) /
          (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y))) ∂μ ∂μ :=
  rfl

end Definitions

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X]

/-- When `0 < infDist y E`, `aikawaWeight E α y` equals `ENNReal.ofReal (infDist y E ^ (-α))`. -/
theorem aikawaWeight_eq_ofReal {E : Set X} {α : ℝ} {y : X} (hy : 0 < Metric.infDist y E) :
    aikawaWeight E α y = ENNReal.ofReal (Metric.infDist y E ^ (-α)) := by
  rw [aikawaWeight_apply, Real.rpow_neg hy.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hy α),
    ← ENNReal.ofReal_rpow_of_pos hy, ENNReal.inv_rpow]

/-- If `0 < a ≤ infDist y E` and `0 ≤ α`, then `aikawaWeight E α y ≤ ENNReal.ofReal (a ^ (-α))`.
-/
theorem aikawaWeight_le_ofReal {E : Set X} {a α : ℝ} {y : X} (ha : 0 < a)
    (hay : a ≤ Metric.infDist y E) (hα : 0 ≤ α) :
    aikawaWeight E α y ≤ ENNReal.ofReal (a ^ (-α)) := by
  refine (ENNReal.rpow_le_rpow
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hay)) hα).trans_eq ?_
  rw [Real.rpow_neg ha.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ha α),
    ← ENNReal.ofReal_rpow_of_pos ha, ENNReal.inv_rpow]

/-- Measurability of the Aikawa weight `aikawaWeight E α`. -/
theorem aikawaWeight_measurable [MeasurableSpace X] [OpensMeasurableSpace X]
    (E : Set X) (α : ℝ) : Measurable (aikawaWeight E α) :=
  ((ENNReal.measurable_ofReal.comp (Metric.continuous_infDist_pt E).measurable).inv).pow_const α

/-- Away from a `μ`-null `closure E`, `aikawaWeight E α` is `μ`-a.e. positive and finite when
`E` is nonempty and `0 ≤ α`. -/
theorem aikawaWeight_ae_pos_lt_top [MeasurableSpace X] {μ : Measure X} {α : ℝ} (hα : 0 ≤ α)
    {E : Set X} (hE : E.Nonempty) (hcl : μ (closure E) = 0) :
    ∀ᵐ y ∂μ, 0 < aikawaWeight E α y ∧ aikawaWeight E α y < ∞ := by
  filter_upwards [compl_mem_ae_iff.mpr hcl] with y hy
  have hd : (ENNReal.ofReal (Metric.infDist y E))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr ((Metric.infDist_pos_iff_notMem_closure hE).mp hy)).ne'
  exact ⟨ENNReal.rpow_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) hd,
    ENNReal.rpow_lt_top_of_nonneg hα hd⟩

/-- Every set `E` satisfies the lower Aikawa condition with exponent `0`. -/
theorem satisfiesLowerAikawa_zero [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    SatisfiesLowerAikawa μ E 0 := by
  refine ⟨1, zero_lt_one, fun z _ R _ _ ↦ ?_⟩
  simp [ENNReal.rpow_zero, setLAverage_eq, lintegral_const]

/-- Open-ball doubling implies `MeasureTheory.IsDoublingMeasureWith (Real.toNNReal (c_μ ^ 2)) μ`. -/
theorem isDoublingMeasureWith_of_openBall [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 0 ≤ c_μ)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r)) :
    IsDoublingMeasureWith (Real.toNNReal (c_μ ^ 2)) μ := by
  have h1 := isDoublingMeasureWith_of_ball_two_mul_le (K := Real.toNNReal c_μ) (fun x r hr ↦ by
    simpa [ENNReal.ofReal, hcμ] using hdoub x hr)
  convert h1 using 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg c_μ), NNReal.coe_pow, Real.coe_toNNReal _ hcμ, sq]

/-- A metric space admitting a doubling measure with finite, positive open-ball measures is second
countable. -/
theorem secondCountableTopology_of_openBall_doubling {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : Y) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : Y) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : Y) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    (z : Y) :
    SecondCountableTopology Y := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hDoubWith := isDoublingMeasureWith_of_openBall hc0.le hdoub
  have hDoubMetric : Metric.IsDoubling Y :=
    hDoubWith.isDoubling
      (fun x ρ hρ ↦
        ((measure_mono (Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ))).trans_lt
          (hball_fin x (by positivity : 0 < 2 * ρ))).ne)
      (Or.inr ⟨z, 1, zero_lt_one,
        (hball_pos z zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall)⟩)
  have hcov_ball : ∀ n m : ℕ, ∃ t : Set Y, t.Finite ∧
      Metric.ball z ((n : ℝ) + 1) ⊆ ⋃ y ∈ t, Metric.ball y (1 / ((m : ℝ) + 1)) := by
    intro n m
    have htb : TotallyBounded (Metric.ball z ((n : ℝ) + 1)) :=
      @Metric.IsBounded.totallyBounded_of_isDoubling Y _ hDoubMetric _ Metric.isBounded_ball
    exact Metric.totallyBounded_iff.mp htb (1 / ((m : ℝ) + 1)) (by positivity)
  choose t ht_fin ht_cov using hcov_ball
  have hsep : TopologicalSpace.SeparableSpace Y := by
    refine ⟨⋃ p : ℕ × ℕ, t p.1 p.2, Set.countable_iUnion fun p ↦ (ht_fin p.1 p.2).countable, ?_⟩
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨n, _⟩ := exists_nat_gt (dist z x)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hx_ball : x ∈ Metric.ball z ((n : ℝ) + 1) :=
      Metric.mem_ball.mpr (by rw [dist_comm]; linarith)
    rcases mem_iUnion₂.mp (ht_cov n m hx_ball) with ⟨y, hy_mem, hxy⟩
    refine ⟨y, ?_, mem_iUnion.mpr ⟨(n, m), hy_mem⟩⟩
    exact Metric.mem_ball.mpr (by rw [dist_comm]; exact (Metric.mem_ball.mp hxy).trans hm)
  exact UniformSpace.secondCountable_of_separable Y

/-- Joint measurability of the fractional energy kernel in `fracEnergy` on `X × X`. -/
theorem measurable_fracEnergy_kernel [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ] {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    {v : X → ℝ} (hv : Measurable v) :
    Measurable fun q : X × X ↦
      ENNReal.ofReal (|v q.1 - v q.2| ^ p) /
        (ENNReal.ofReal (dist q.1 q.2 ^ (s * p)) * μ (Metric.ball q.1 (dist q.1 q.2))) := by
  have hdiff : Measurable fun q : X × X ↦ |v q.1 - v q.2| :=
    ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).norm
  have hnum : Measurable fun q : X × X ↦ ENNReal.ofReal (|v q.1 - v q.2| ^ p) := by
    have heq : (fun q : X × X ↦ ENNReal.ofReal (|v q.1 - v q.2| ^ p)) =
        fun q : X × X ↦ (ENNReal.ofReal |v q.1 - v q.2|) ^ p :=
      funext fun q ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp).symm
    rw [heq]
    exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (ENNReal.measurable_ofReal.comp hdiff)
  have hden1 : Measurable fun q : X × X ↦ ENNReal.ofReal (dist q.1 q.2 ^ (s * p)) := by
    have heq : (fun q : X × X ↦ ENNReal.ofReal (dist q.1 q.2 ^ (s * p))) =
        fun q : X × X ↦ (ENNReal.ofReal (dist q.1 q.2)) ^ (s * p) :=
      funext fun q ↦ (ENNReal.ofReal_rpow_of_nonneg dist_nonneg (mul_nonneg hs hp)).symm
    rw [heq]
    exact (ENNReal.continuous_rpow_const (y := s * p)).measurable.comp
      (ENNReal.measurable_ofReal.comp continuous_dist.measurable)
  have hden2 : Measurable fun q : X × X ↦ μ (Metric.ball q.1 (dist q.1 q.2)) := by
    let S : Set ((X × X) × X) := {t | dist t.1.1 t.2 < dist t.1.1 t.1.2}
    have h_ind : (fun q : X × X ↦ μ (Metric.ball q.1 (dist q.1 q.2))) =
        fun q : X × X ↦ ∫⁻ w : X, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, w) ∂μ := by
      ext ⟨x, y⟩
      have hset : {w : X | dist x w < dist x y} = Metric.ball x (dist x y) := by
        ext w; simp [dist_comm]
      have hmeas_w : MeasurableSet {w : X | dist x w < dist x y} :=
        (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
      rw [← hset, ← lintegral_indicator_one hmeas_w]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : dist x w < dist x y <;> simp [S, hw]
    rw [h_ind]
    have hset_meas : MeasurableSet S :=
      (isOpen_lt (continuous_fst.fst.dist continuous_snd)
        (continuous_fst.fst.dist continuous_fst.snd)).measurableSet
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hset_meas)
  exact hnum.div (hden1.mul hden2)

/-- Dyadic iteration of open-ball doubling: `μ (ball x (2 ^ k * r)) ≤ c_μ ^ k * μ (ball x r)`. -/
theorem measure_ball_two_pow_mul_le [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 0 ≤ c_μ)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x ((2 : ℝ) ^ k * r)) ≤ ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (Metric.ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (Metric.ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ((2 : ℝ) ^ k * r)) := hdoub x (by positivity)
      _ ≤ ENNReal.ofReal c_μ * (ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r)) :=
        mul_le_mul_right ih _
      _ = ENNReal.ofReal (c_μ ^ (k + 1)) * μ (Metric.ball x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hcμ, pow_succ']

/-- Quantitative doubling bound on open balls: for `1 < c_μ`, `0 < r ≤ R`, and
`s = Real.log c_μ / Real.log 2`, we have
`c_μ⁻¹ * (r / R) ^ s * μ (ball x R) ≤ μ (ball x r)`. -/
theorem measure_ball_ge_rpow_of_le [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 1 < c_μ)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ENNReal.ofReal (c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2)) * μ (Metric.ball x R) ≤
      μ (Metric.ball x r) := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 < Real.log c_μ := Real.log_pos hcμ
  have hratio : 1 ≤ R / r := (one_le_div hr).mpr hrR
  let k : ℕ := Nat.floor (Real.log (R / r) / Real.log 2) + 1
  have hk_gt : Real.log (R / r) / Real.log 2 < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ Real.log (R / r) / Real.log 2 + 1 := by
    dsimp [k]
    push_cast
    linarith [Nat.floor_le (div_nonneg (Real.log_nonneg hratio) hlog2.le)]
  have hR_le : R ≤ (2 : ℝ) ^ k * r := by
    have h1 : R / r ≤ (2 : ℝ) ^ k := by
      have h2 : Real.log (R / r) ≤ (k : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hlog2).mp hk_gt
        linarith
      calc R / r = Real.exp (Real.log (R / r)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
        _ = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    exact (div_le_iff₀ hr).mp h1
  have hck_le : c_μ ^ k ≤ c_μ * (R / r) ^ (Real.log c_μ / Real.log 2) := by
    have h1 : (k : ℝ) * Real.log c_μ ≤
        Real.log c_μ + Real.log (R / r) * (Real.log c_μ / Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_right hk_le hlogc.le
      linarith [show (Real.log (R / r) / Real.log 2 + 1) * Real.log c_μ =
        Real.log c_μ + Real.log (R / r) * (Real.log c_μ / Real.log 2) by ring]
    calc c_μ ^ k = (c_μ : ℝ) ^ (k : ℝ) := (Real.rpow_natCast c_μ k).symm
      _ = Real.exp ((k : ℝ) * Real.log c_μ) := by
        rw [Real.rpow_def_of_pos hc0, mul_comm]
      _ ≤ Real.exp (Real.log c_μ + Real.log (R / r) * (Real.log c_μ / Real.log 2)) :=
        Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log c_μ) * Real.exp (Real.log (R / r) * (Real.log c_μ / Real.log 2)) :=
        Real.exp_add _ _
      _ = c_μ * (R / r) ^ (Real.log c_μ / Real.log 2) := by
        rw [Real.exp_log hc0, Real.rpow_def_of_pos (by positivity : 0 < R / r)]
  have hinv_eq : (r / R) ^ (Real.log c_μ / Real.log 2) =
      ((R / r) ^ (Real.log c_μ / Real.log 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity : 0 ≤ R / r), inv_div]
  have hnonneg : 0 ≤ c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2) :=
    mul_nonneg (inv_nonneg.mpr hc0.le)
      (Real.rpow_nonneg (div_nonneg hr.le (hr.trans_le hrR).le) _)
  have hmul_le : c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2) * c_μ ^ k ≤ 1 := by
    rw [hinv_eq]
    have hpos_pow : 0 < (R / r) ^ (Real.log c_μ / Real.log 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    calc c_μ⁻¹ * ((R / r) ^ (Real.log c_μ / Real.log 2))⁻¹ * c_μ ^ k
      _ ≤ c_μ⁻¹ * ((R / r) ^ (Real.log c_μ / Real.log 2))⁻¹ *
            (c_μ * (R / r) ^ (Real.log c_μ / Real.log 2)) := by
        gcongr
      _ = (c_μ⁻¹ * c_μ) *
            (((R / r) ^ (Real.log c_μ / Real.log 2))⁻¹ *
              (R / r) ^ (Real.log c_μ / Real.log 2)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hc0.ne', inv_mul_cancel₀ hpos_pow.ne', mul_one]
  have hstep1 : μ (Metric.ball x R) ≤ ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r) :=
    (measure_mono (Metric.ball_subset_ball hR_le)).trans
      (measure_ball_two_pow_mul_le hc0.le hdoub k x hr)
  calc ENNReal.ofReal (c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2)) * μ (Metric.ball x R)
    _ ≤ ENNReal.ofReal (c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2)) *
          (ENNReal.ofReal (c_μ ^ k) * μ (Metric.ball x r)) := mul_le_mul_right hstep1 _
    _ = ENNReal.ofReal (c_μ⁻¹ * (r / R) ^ (Real.log c_μ / Real.log 2) * c_μ ^ k) *
          μ (Metric.ball x r) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnonneg]
    _ ≤ ENNReal.ofReal 1 * μ (Metric.ball x r) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hmul_le) _
    _ = μ (Metric.ball x r) := by simp

/-- The upper Assouad codimension of any set is bounded above by `Real.log c_μ / Real.log 2`. -/
theorem upperAssouadCodim_le_log2 [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 1 < c_μ)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    (E : Set X) :
    upperAssouadCodim μ E ≤ Real.log c_μ / Real.log 2 := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hlog_nonneg : 0 ≤ Real.log c_μ / Real.log 2 :=
    div_nonneg (Real.log_nonneg hcμ.le) (Real.log_nonneg one_le_two)
  apply csInf_le
  · refine ⟨0, fun Q hQ ↦ hQ.1⟩
  · refine ⟨hlog_nonneg, c_μ⁻¹, inv_pos.mpr hc0, fun z hz r R hr hrR _ ↦ ?_⟩
    have hball_sub : Metric.ball z r ⊆ Metric.thickening r E ∩ Metric.ball z R := by
      intro y hy
      refine ⟨?_, Metric.ball_subset_ball hrR.le hy⟩
      rw [Metric.mem_thickening_iff]
      exact ⟨z, hz, by simpa [dist_comm] using Metric.mem_ball.mp hy⟩
    exact (measure_ball_ge_rpow_of_le hcμ hdoub z hr hrR.le).trans (measure_mono hball_sub)

/-- `upperAssouadCodim` is nonnegative and bounded above by `Real.log c_μ / Real.log 2`. -/
theorem upperAssouadCodim_bounds [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 1 < c_μ)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    (E : Set X) :
    0 ≤ upperAssouadCodim μ E ∧ upperAssouadCodim μ E ≤ Real.log c_μ / Real.log 2 := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hlog_nonneg : 0 ≤ Real.log c_μ / Real.log 2 :=
    div_nonneg (Real.log_nonneg hcμ.le) (Real.log_nonneg one_le_two)
  refine ⟨?_, upperAssouadCodim_le_log2 hcμ hdoub E⟩
  apply le_csInf
  · refine ⟨Real.log c_μ / Real.log 2, hlog_nonneg, c_μ⁻¹, inv_pos.mpr hc0,
      fun z hz r R hr hrR _ ↦ ?_⟩
    have hball_sub : Metric.ball z r ⊆ Metric.thickening r E ∩ Metric.ball z R := by
      intro y hy
      refine ⟨?_, Metric.ball_subset_ball hrR.le hy⟩
      rw [Metric.mem_thickening_iff]
      exact ⟨z, hz, by simpa [dist_comm] using Metric.mem_ball.mp hy⟩
    exact (measure_ball_ge_rpow_of_le hcμ hdoub z hr hrR.le).trans (measure_mono hball_sub)
  · exact fun Q hQ ↦ hQ.1

/-- `lowerAssouadCodim` is nonnegative and bounded above by `Real.log c_μ / Real.log 2` whenever
`scaleBound E` admits a positive scale (e.g. in a nontrivial metric space). -/
theorem lowerAssouadCodim_bounds [MeasurableSpace X] {μ : Measure X} {c_μ : ℝ}
    (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {E : Set X} (hE : E.Nonempty) (hscale : 0 < scaleBound E) :
    0 ≤ lowerAssouadCodim μ E ∧ lowerAssouadCodim μ E ≤ Real.log c_μ / Real.log 2 := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  set s₀ : ℝ := Real.log c_μ / Real.log 2
  have hne : {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
        μ (Metric.thickening r E ∩ Metric.ball z R) ≤
          ENNReal.ofReal (C * (r / R) ^ Q) * μ (Metric.ball z R)}.Nonempty := by
    refine ⟨0, le_rfl, 1, zero_lt_one, fun z _ r R _ _ _ ↦ ?_⟩
    simp only [Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    exact measure_mono inter_subset_right
  have hupper : ∀ Q ∈ {Q : ℝ | 0 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
        μ (Metric.thickening r E ∩ Metric.ball z R) ≤
          ENNReal.ofReal (C * (r / R) ^ Q) * μ (Metric.ball z R)}, Q ≤ s₀ := by
    intro Q hQ
    rcases hQ with ⟨_, C, hC, hQ_est⟩
    by_contra! hQs₀
    obtain ⟨z, hz⟩ := hE
    obtain ⟨R, hR0, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < scaleBound E := by
      cases hsb : scaleBound E with
      | top => exact ⟨1, zero_lt_one, by simp⟩
      | coe a =>
        have ha : (0 : ℝ≥0∞) < (a : ℝ≥0∞) := hsb ▸ hscale
        have ha' : (0 : ℝ) < a := ENNReal.coe_pos.mp ha
        refine ⟨(a : ℝ) / 2, half_pos ha', ?_⟩
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff ha').mpr (half_lt_self ha')
    have hμR_pos : 0 < μ (Metric.ball z R) := hball_pos z hR0
    have hμR_top : μ (Metric.ball z R) < ⊤ := hball_fin z hR0
    have h_all : ∀ r : ℝ, 0 < r → r < R →
        c_μ⁻¹ * (r / R) ^ s₀ ≤ C * (r / R) ^ Q := by
      intro r hr hrR
      have h1 := measure_ball_ge_rpow_of_le hcμ hdoub z hr hrR.le
      have hsub : Metric.ball z r ⊆ Metric.thickening r E ∩ Metric.ball z R := by
        refine fun y hy ↦ ⟨?_, Metric.ball_subset_ball hrR.le hy⟩
        rw [Metric.mem_thickening_iff]
        exact ⟨z, hz, by simpa [dist_comm] using Metric.mem_ball.mp hy⟩
      have h2 := (h1.trans (measure_mono hsub)).trans (hQ_est z hz r R hr hrR hR_lt)
      have h3 : ENNReal.ofReal (c_μ⁻¹ * (r / R) ^ s₀) ≤ ENNReal.ofReal (C * (r / R) ^ Q) :=
        (ENNReal.mul_le_mul_iff_left hμR_pos.ne' hμR_top.ne).mp h2
      have hnonneg : 0 ≤ C * (r / R) ^ Q :=
        mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
      exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp h3
    have hdiff_pos : 0 < Q - s₀ := sub_pos.mpr hQs₀
    let t : ℝ := min (1 / 2) ((2 * C * c_μ)⁻¹ ^ (1 / (Q - s₀)))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hcontra := h_all (t * R) (mul_pos ht_pos hR0) (mul_lt_of_lt_one_left hR0 ht_lt_one)
    rw [mul_div_cancel_right₀ t hR0.ne'] at hcontra
    have ht_pow : t ^ (Q - s₀) ≤ (2 * C * c_μ)⁻¹ := by
      calc t ^ (Q - s₀) ≤ ((2 * C * c_μ)⁻¹ ^ (1 / (Q - s₀))) ^ (Q - s₀) :=
            Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hdiff_pos.le
        _ = (2 * C * c_μ)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
    have hstrict : C * t ^ Q < c_μ⁻¹ * t ^ s₀ := by
      have hQ_split : t ^ Q = t ^ s₀ * t ^ (Q - s₀) := by
        rw [← Real.rpow_add ht_pos, add_sub_cancel]
      rw [hQ_split]
      have hts_pos : 0 < t ^ s₀ := Real.rpow_pos_of_pos ht_pos s₀
      have hstep : C * t ^ (Q - s₀) < c_μ⁻¹ := by
        calc C * t ^ (Q - s₀) ≤ C * (2 * C * c_μ)⁻¹ := mul_le_mul_of_nonneg_left ht_pow hC.le
          _ = (2 * c_μ)⁻¹ := by field_simp [hC.ne', hc0.ne']
          _ < c_μ⁻¹ := inv_strictAnti₀ hc0 (by linarith)
      nlinarith
    linarith
  exact ⟨le_trans hne.some_mem.1 (le_csSup ⟨s₀, hupper⟩ hne.some_mem), csSup_le hne hupper⟩

/-- Persistence of the upper Aikawa condition under topological closure: if `E` satisfies the
upper Aikawa condition with exponent `α > 0`, then so does `closure E`. -/
theorem satisfiesUpperAikawa_closure [MeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {E : Set X} {α : ℝ} (hα : 0 < α) (hE : SatisfiesUpperAikawa μ E α) :
    SatisfiesUpperAikawa μ (closure E) α := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  intro ε hε
  obtain ⟨δ', hδ', hE_δ⟩ := hE (ε / c_μ ^ 2) (by positivity)
  refine ⟨δ' / c_μ ^ 2, by positivity, fun z hz R hR hR_bound K hK hK_meas ↦ ?_⟩
  rw [scaleBound_closure] at hR_bound
  obtain ⟨w, hwE, hwz⟩ := Metric.mem_closure_iff.mp hz (R / 2) (half_pos hR)
  have hwz' : dist w z < R / 2 := by simpa [dist_comm] using hwz
  have hsub_ball : Metric.ball w (R / 2) ⊆ Metric.ball z R := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y z ≤ dist y w + dist w z := dist_triangle y w z
      _ < R / 2 + R / 2 := add_lt_add hy hwz'
      _ = R := add_halves R
  have hsub_ball2 : Metric.ball z R ⊆ Metric.ball w (2 * R) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y w ≤ dist y z + dist z w := dist_triangle y z w
      _ < R + R / 2 := add_lt_add hy hwz
      _ < 2 * R := by linarith
  have hμz_le_w : μ (Metric.ball z R) ≤ ENNReal.ofReal (c_μ ^ 2) * μ (Metric.ball w (R / 2)) := by
    calc μ (Metric.ball z R) ≤ μ (Metric.ball w (2 * R)) := measure_mono hsub_ball2
      _ = μ (Metric.ball w ((2 : ℝ) ^ 2 * (R / 2))) := by ring_nf
      _ ≤ ENNReal.ofReal (c_μ ^ 2) * μ (Metric.ball w (R / 2)) :=
        measure_ball_two_pow_mul_le hc0.le hdoub 2 w (half_pos hR)
  have hK_w : μ (Metric.ball w (R / 2) \ K) ≤ ENNReal.ofReal δ' * μ (Metric.ball w (R / 2)) := by
    calc μ (Metric.ball w (R / 2) \ K)
      _ ≤ μ (Metric.ball z R \ K) := measure_mono (sdiff_subset_sdiff_left hsub_ball)
      _ ≤ ENNReal.ofReal (δ' / c_μ ^ 2) * μ (Metric.ball z R) := hK_meas
      _ ≤ ENNReal.ofReal (δ' / c_μ ^ 2) *
            (ENNReal.ofReal (c_μ ^ 2) * μ (Metric.ball w (R / 2))) :=
        mul_le_mul_right hμz_le_w _
      _ = ENNReal.ofReal (δ' / c_μ ^ 2 * c_μ ^ 2) * μ (Metric.ball w (R / 2)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal δ' * μ (Metric.ball w (R / 2)) := by
        rw [div_mul_cancel₀ _ (by positivity)]
  have hR2_bound : ENNReal.ofReal (R / 2) < scaleBound E :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (half_le_self hR.le)) hR_bound
  have hE_app := hE_δ w hwE (R / 2) (half_pos hR) hR2_bound K hK hK_w
  have h_rpow_le : R ^ (-α) ≤ (R / 2) ^ (-α) := by
    rw [Real.rpow_neg hR.le, Real.rpow_neg (half_pos hR).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hR) α)
      (Real.rpow_le_rpow (half_pos hR).le (half_le_self hR.le) hα.le)
  have h_lhs : ENNReal.ofReal (R ^ (-α) / ε) ≤
      (ENNReal.ofReal (c_μ ^ 2))⁻¹ * ENNReal.ofReal ((R / 2) ^ (-α) / (ε / c_μ ^ 2)) := by
    have hpos_c2 : 0 < c_μ ^ 2 := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hpos_c2, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc R ^ (-α) / ε ≤ (R / 2) ^ (-α) / ε := div_le_div_of_nonneg_right h_rpow_le hε.le
      _ = (c_μ ^ 2)⁻¹ * ((R / 2) ^ (-α) / (ε / c_μ ^ 2)) := by field_simp [hc0.ne', hε.ne']
  have hμw_ne0 : μ (Metric.ball w (R / 2)) ≠ 0 := (hball_pos w (half_pos hR)).ne'
  have hμw_top : μ (Metric.ball w (R / 2)) ≠ ⊤ := (hball_fin w (half_pos hR)).ne
  have hμz_ne0 : μ (Metric.ball z R) ≠ 0 := (hball_pos z hR).ne'
  have hμz_ne_top : μ (Metric.ball z R) ≠ ⊤ := (hball_fin z hR).ne
  have havg_comp : (⨍⁻ y in Metric.ball w (R / 2),
      K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ) ≤
      ENNReal.ofReal (c_μ ^ 2) *
        (⨍⁻ y in Metric.ball z R,
          K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ) := by
    rw [setLAverage_eq, setLAverage_eq]
    have hint_le : (∫⁻ y in Metric.ball w (R / 2),
        K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ) ≤
        ∫⁻ y in Metric.ball z R,
          K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ := by
      simp_rw [Metric.infDist_closure]
      exact lintegral_mono_set hsub_ball
    have hinv2 : (μ (Metric.ball w (R / 2)))⁻¹ ≤
        ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball z R))⁻¹ := by
      calc (μ (Metric.ball w (R / 2)))⁻¹
        _ = (μ (Metric.ball w (R / 2)))⁻¹ *
              (μ (Metric.ball z R) * (μ (Metric.ball z R))⁻¹) := by
          rw [ENNReal.mul_inv_cancel hμz_ne0 hμz_ne_top, mul_one]
        _ ≤ (μ (Metric.ball w (R / 2)))⁻¹ *
              ((ENNReal.ofReal (c_μ ^ 2) * μ (Metric.ball w (R / 2))) *
                (μ (Metric.ball z R))⁻¹) := by
          gcongr
        _ = ((μ (Metric.ball w (R / 2)))⁻¹ * μ (Metric.ball w (R / 2))) *
              (ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball z R))⁻¹) := by ring
        _ = ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball z R))⁻¹ := by
          rw [ENNReal.inv_mul_cancel hμw_ne0 hμw_top, one_mul]
    calc (∫⁻ y in Metric.ball w (R / 2),
          K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ) /
          μ (Metric.ball w (R / 2))
      _ = (μ (Metric.ball w (R / 2)))⁻¹ *
            ∫⁻ y in Metric.ball w (R / 2),
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ := by
        rw [div_eq_mul_inv, mul_comm]
      _ ≤ (μ (Metric.ball w (R / 2)))⁻¹ *
            ∫⁻ y in Metric.ball z R,
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ :=
        mul_le_mul_right hint_le _
      _ ≤ (ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball z R))⁻¹) *
            ∫⁻ y in Metric.ball z R,
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ :=
        mul_le_mul_left hinv2 _
      _ = ENNReal.ofReal (c_μ ^ 2) *
            ((∫⁻ y in Metric.ball z R,
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ) /
              μ (Metric.ball z R)) := by
        rw [div_eq_mul_inv]; ring
  have hc2_ne0 : ENNReal.ofReal (c_μ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc2_top : ENNReal.ofReal (c_μ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (R ^ (-α) / ε)
    _ ≤ (ENNReal.ofReal (c_μ ^ 2))⁻¹ * ENNReal.ofReal ((R / 2) ^ (-α) / (ε / c_μ ^ 2)) := h_lhs
    _ ≤ (ENNReal.ofReal (c_μ ^ 2))⁻¹ *
          (⨍⁻ y in Metric.ball w (R / 2),
            K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y E))⁻¹ ^ α) y ∂μ) :=
      mul_le_mul_right hE_app _
    _ ≤ (ENNReal.ofReal (c_μ ^ 2))⁻¹ *
          (ENNReal.ofReal (c_μ ^ 2) *
            (⨍⁻ y in Metric.ball z R,
              K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ)) :=
      mul_le_mul_right havg_comp _
    _ = ⨍⁻ y in Metric.ball z R,
          K.indicator (fun y ↦ (ENNReal.ofReal (Metric.infDist y (closure E)))⁻¹ ^ α) y ∂μ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc2_ne0 hc2_top, one_mul]

end BasicProperties

end Papers.arxiv_2311_12748

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Statistics.Robust.Contamination
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Cell-Wise Contamination Indistinguishability Lower Bound

This module formalizes Appendix G.3 (`\label{sec:proof_lower_bound_contamination}`) of Lounici and
Pacreau (arXiv:2306.00752v1), establishing the Le Cam two-point Huber/cell-wise contamination
indistinguishability minimax lower bound — the contamination term of `\label{th:lower_contaminated}`
under the cell-wise contamination observation model `\label{eqn:contaminated}`.

## Mathematical overview

1. **Cell-wise contaminated coordinate, vector, and sample laws**:
   For observation probability $\delta \in [0, 1]$, contamination probability
   $\varepsilon \in [0, 1]$, coordinate signal law $P$, and coordinate outlier law $Q$, the
   contaminated coordinate law is
   $$\tilde{P} = \delta P + (1 - \delta)\varepsilon Q + (1 - \delta)(1 - \varepsilon)\delta_0,$$
   which we prove equals the exact pushforward law of
   $Y = d X + (1 - d) e \xi$ under `Ber(1, 0, δ) ⊗ Ber(1, 0, ε) ⊗ P ⊗ Q`. Independent coordinate
   products give the vector law on `EuclideanSpace ℝ (Fin p)` and the $n$-sample i.i.d. law.
2. **Univariate Gaussian KL and Pinsker bounds**:
   For every $\eta \ge 0$, using the closed-form univariate Gaussian KL divergence from
   `PaperLib.InformationTheory.KullbackLeibler.Gaussian`, we prove
   $\mathrm{KL}(\mathcal{N}(0, 1) \Vert \mathcal{N}(0, 1 + \eta)) \le \eta^2 / 4$, and via
   Pinsker's inequality (`TauCeti.etvDist_sq_le_two_mul_klDiv`),
   `etvDist (gaussianReal 0 1) (gaussianReal 0 (1 + η)) ≤ ENNReal.ofReal (η / √2)` (under Mathlib's
   signed-measure normalization `tvDist = 2 * d_TV`).
3. **Exact contamination indistinguishability**:
   Applying `ProbabilityTheory.tvDist_le_iff_exists_mem_contaminationNeighborhood` at Huber level
   $\tau = \mathrm{tvDist}(P_1, P_2) / 2$ whenever `tvDist P₁ P₂ ≤ 2 * ((1 - δ) * ε / δ)` yields
   genuine probability measures $Q_1, Q_2$ satisfying
   `cellwiseContaminatedCoordLaw δ ε P₁ Q₁ = cellwiseContaminatedCoordLaw δ ε P₂ Q₂`. Combining
   this criterion with the Gaussian Pinsker bound makes the contaminated $n$-sample laws of the
   rank-1 Gaussian covariance pair $\Sigma_1 = E_{00}$ and $\Sigma_2 = (1 + \eta) E_{00}$ (with
   $\eta = (1 - \delta)\varepsilon / \delta$) completely identical.
4. **Le Cam two-point minimax lower bound**:
   Because $\Sigma_1, \Sigma_2 \succeq 0$ both have intrinsic dimension $1 \le \bar{r}$, satisfy
   $\|\Sigma_1 - \Sigma_2\| = (1 - \delta)\varepsilon / \delta$, and generate identical
   contaminated $n$-sample laws, every estimator suffers operator-norm error at least
   $\frac{1}{2}\frac{\varepsilon(1 - \delta)}{\delta}$ with probability at least $1 / 2$ under at
   least one of $(\Sigma_1, Q_1)$ or $(\Sigma_2, Q_2)$.

## Proof notes relative to arXiv:2306.00752v1 Appendix G.3

- Appendix G.3 sets $\Sigma_1 = I_p$ and $\Sigma_2 = I_p + \eta E_{11}$, which has effective rank
  $\mathrm{r}(\Sigma_1) = p > \bar{r}$ whenever $p \ge 2\bar{r}$. Replacing $I_p$ by the rank-1
  diagonal matrix $\Sigma_1 = E_{00}$ (and $\Sigma_2 = (1 + \eta) E_{00}$) gives
  $\mathrm{r}(\Sigma_1) = \mathrm{r}(\Sigma_2) = 1 \le \bar{r}$ for every $p \ge 1$ and
  $\bar{r} \ge 1$ while keeping the exact same separation $\|\Sigma_1 - \Sigma_2\| = \eta$ and
  the same univariate Gaussian comparison on coordinate $0$.
- Appendix G.3 passes from $\varepsilon' < \varepsilon$ to $\varepsilon$ via
  $Q' = (\varepsilon / \varepsilon') Q$, which does not have unit mass. Mixing the Huber overlap
  contaminants with a common probability measure constructs genuine probability measures $Q_1, Q_2$
  directly at contamination level $\varepsilon$.

## Main declarations

- `Papers.«arxiv-2306.00752».cellwiseContaminatedCoordLaw`,
  `Papers.«arxiv-2306.00752».isProbabilityMeasure_cellwiseContaminatedCoordLaw`,
  `Papers.«arxiv-2306.00752».map_cellwiseContaminatedModel_eq`: coordinate-level cell-wise
  contaminated mixture law and equivalence with `\label{eqn:contaminated}`.
- `Papers.«arxiv-2306.00752».cellwiseContaminatedLaw`,
  `Papers.«arxiv-2306.00752».cellwiseContaminatedSampleLaw`: vector-level and $n$-sample i.i.d.
  contaminated laws.
- `Papers.«arxiv-2306.00752».klDiv_gaussianReal_one_add_le`,
  `Papers.«arxiv-2306.00752».etvDist_gaussianReal_one_add_le`,
  `Papers.«arxiv-2306.00752».tvDist_gaussianReal_one_add_le`: univariate Gaussian KL and Pinsker
  total-variation bounds.
- `Papers.«arxiv-2306.00752».exists_indistinguishable_contamination_of_tvDist_le`,
  `Papers.«arxiv-2306.00752».exists_indistinguishable_rankOne_gaussians`: exact contamination
  indistinguishability for TV-close distributions and rank-1 Gaussian pairs.
- `Papers.«arxiv-2306.00752».contaminated_minimax_lower_bound_leCam`: Le Cam two-point minimax
  lower bound for the cell-wise contamination term of `\label{th:lower_contaminated}`.

## Source correspondence

From `main.tex`:
- `\label{eqn:contaminated}`: `Papers.«arxiv-2306.00752».cellwiseContaminatedCoordLaw`,
  `Papers.«arxiv-2306.00752».map_cellwiseContaminatedModel_eq`,
  `Papers.«arxiv-2306.00752».cellwiseContaminatedLaw`,
  `Papers.«arxiv-2306.00752».cellwiseContaminatedSampleLaw`.
- `\label{sec:proof_lower_bound_contamination}` and the contamination term of
  `\label{th:lower_contaminated}`:
  `Papers.«arxiv-2306.00752».klDiv_gaussianReal_one_add_le`,
  `Papers.«arxiv-2306.00752».etvDist_gaussianReal_one_add_le`,
  `Papers.«arxiv-2306.00752».tvDist_gaussianReal_one_add_le`,
  `Papers.«arxiv-2306.00752».exists_indistinguishable_contamination_of_tvDist_le`,
  `Papers.«arxiv-2306.00752».exists_indistinguishable_rankOne_gaussians`,
  `Papers.«arxiv-2306.00752».contaminated_minimax_lower_bound_leCam`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2306_00752

/-! ### 1. Cell-wise contaminated coordinate, vector, and sample laws -/

section ContaminationModel

/-- Coordinate-level law under the cell-wise contamination model: with probability `δ` an
uncontaminated observation is drawn from `P`, with probability `(1 - δ) * ε` an outlier is drawn
from `Q`, and with probability `(1 - δ) * (1 - ε)` the entry is missing and observed as `0`. -/
def cellwiseContaminatedCoordLaw (δ ε : ℝ) (P Q : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal δ • P + ENNReal.ofReal ((1 - δ) * ε) • Q +
    ENNReal.ofReal ((1 - δ) * (1 - ε)) • Measure.dirac (0 : ℝ)

/-- Definitional unfolding of `cellwiseContaminatedCoordLaw`. -/
theorem cellwiseContaminatedCoordLaw_def (δ ε : ℝ) (P Q : Measure ℝ) :
    cellwiseContaminatedCoordLaw δ ε P Q =
      ENNReal.ofReal δ • P + ENNReal.ofReal ((1 - δ) * ε) • Q +
        ENNReal.ofReal ((1 - δ) * (1 - ε)) • Measure.dirac (0 : ℝ) := by
  rfl

/-- Evaluation of `cellwiseContaminatedCoordLaw` on a set `s : Set ℝ`. -/
@[simp, grind =]
theorem cellwiseContaminatedCoordLaw_apply (δ ε : ℝ) (P Q : Measure ℝ) (s : Set ℝ) :
    cellwiseContaminatedCoordLaw δ ε P Q s =
      ENNReal.ofReal δ * P s + ENNReal.ofReal ((1 - δ) * ε) * Q s +
        ENNReal.ofReal ((1 - δ) * (1 - ε)) * Measure.dirac (0 : ℝ) s := by
  simp [cellwiseContaminatedCoordLaw]

/-- For `δ, ε ∈ [0, 1]` and probability measures `P, Q` on `ℝ`, the coordinate-level cell-wise
contaminated mixture `cellwiseContaminatedCoordLaw δ ε P Q` is a probability measure. -/
theorem isProbabilityMeasure_cellwiseContaminatedCoordLaw {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (cellwiseContaminatedCoordLaw δ ε P Q) := by
  refine ⟨?_⟩
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  simp only [cellwiseContaminatedCoordLaw_apply, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hδ.1 (mul_nonneg h1δ hε.1),
    ← ENNReal.ofReal_add (add_nonneg hδ.1 (mul_nonneg h1δ hε.1)) (mul_nonneg h1δ h1ε)]
  have hsum : δ + (1 - δ) * ε + (1 - δ) * (1 - ε) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Exact equivalence between `cellwiseContaminatedCoordLaw` and the cell-wise contamination
observation equation `Y = d * X + (1 - d) * e * ξ` with independent `d ~ Ber(1, 0, δ)`,
`e ~ Ber(1, 0, ε)`, `X ~ P`, and `ξ ~ Q`. -/
theorem map_cellwiseContaminatedModel_eq (δ ε : I) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ((bernoulliMeasure (1 : ℝ) 0 δ).prod
        ((bernoulliMeasure (1 : ℝ) 0 ε).prod (P.prod Q))).map
        (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.1 * w.2.2.1 + (1 - w.1) * w.2.1 * w.2.2.2) =
      cellwiseContaminatedCoordLaw (δ : ℝ) (ε : ℝ) P Q := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun w ↦ w.1 * w.2.2.1 + (1 - w.1) * w.2.1 * w.2.2.2
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  have hε0 : (0 : ℝ) ≤ ε := ε.2.1
  have hε1 : (ε : ℝ) ≤ 1 := ε.2.2
  have htoNN_δ : ((unitInterval.toNNReal δ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (δ : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hδ0]; rfl
  have htoNN_sδ : ((unitInterval.toNNReal (σ δ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (δ : ℝ)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hδ1)]; rfl
  have htoNN_ε : ((unitInterval.toNNReal ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hε0]; rfl
  have htoNN_sε : ((unitInterval.toNNReal (σ ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (ε : ℝ)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hε1)]; rfl
  have hmap_dirac_one :
      ((Measure.dirac (1 : ℝ)).prod
        ((bernoulliMeasure (1 : ℝ) 0 ε).prod (P.prod Q))).map f = P := by
    rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    have hcomp : f ∘ Prod.mk (1 : ℝ) = Prod.fst ∘ Prod.snd := by
      ext ⟨e, x, ξ⟩; simp [f]
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_dirac_zero_one :
      ((Measure.dirac (0 : ℝ)).prod ((Measure.dirac (1 : ℝ)).prod (P.prod Q))).map f = Q := by
    rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left,
      Measure.dirac_prod,
      Measure.map_map (hf.comp measurable_prodMk_left) measurable_prodMk_left]
    have hcomp : (f ∘ Prod.mk (0 : ℝ)) ∘ Prod.mk (1 : ℝ) = Prod.snd := by
      ext ⟨x, ξ⟩; simp [f]
    rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_dirac_zero_zero :
      ((Measure.dirac (0 : ℝ)).prod ((Measure.dirac (0 : ℝ)).prod (P.prod Q))).map f =
        Measure.dirac (0 : ℝ) := by
    rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left,
      Measure.dirac_prod, Measure.map_map (hf.comp measurable_prodMk_left) measurable_prodMk_left]
    have hcomp : (f ∘ Prod.mk (0 : ℝ)) ∘ Prod.mk (0 : ℝ) = fun _ ↦ (0 : ℝ) := by
      ext ⟨x, ξ⟩; simp [f]
    rw [hcomp, Measure.map_const, measure_univ, one_smul]
  have hber_expand :
      (bernoulliMeasure (1 : ℝ) 0 δ).prod ((bernoulliMeasure (1 : ℝ) 0 ε).prod (P.prod Q)) =
        ENNReal.ofReal (δ : ℝ) •
          ((Measure.dirac (1 : ℝ)).prod ((bernoulliMeasure (1 : ℝ) 0 ε).prod (P.prod Q))) +
        ENNReal.ofReal ((1 - (δ : ℝ)) * (ε : ℝ)) •
          ((Measure.dirac (0 : ℝ)).prod ((Measure.dirac (1 : ℝ)).prod (P.prod Q))) +
        ENNReal.ofReal ((1 - (δ : ℝ)) * (1 - (ε : ℝ))) •
          ((Measure.dirac (0 : ℝ)).prod ((Measure.dirac (0 : ℝ)).prod (P.prod Q))) := by
    rw [bernoulliMeasure_def (1 : ℝ) 0 δ, Measure.add_prod, Measure.prod_smul_left,
      Measure.prod_smul_left, ENNReal.smul_def, ENNReal.smul_def, htoNN_δ, htoNN_sδ]
    conv_lhs =>
      arg 2; arg 2; arg 2
      rw [bernoulliMeasure_def (1 : ℝ) 0 ε]
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
      Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      smul_add, ENNReal.smul_def, ENNReal.smul_def, htoNN_ε, htoNN_sε,
      smul_smul, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), add_assoc]
  change ((bernoulliMeasure (1 : ℝ) 0 δ).prod
      ((bernoulliMeasure (1 : ℝ) 0 ε).prod (P.prod Q))).map f = _
  rw [hber_expand, Measure.map_add _ _ hf, Measure.map_add _ _ hf,
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    hmap_dirac_one, hmap_dirac_zero_one, hmap_dirac_zero_zero,
    cellwiseContaminatedCoordLaw_def]
  all_goals exact hf.aemeasurable

/-- Vector-level law on `EuclideanSpace ℝ (Fin p)` for independent coordinate signal laws `P` and
independent coordinate contamination laws `Q` under cell-wise contamination `(δ, ε)`. -/
def cellwiseContaminatedLaw {p : ℕ} (δ ε : ℝ) (P Q : Fin p → Measure ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  (Measure.pi fun j ↦ cellwiseContaminatedCoordLaw δ ε (P j) (Q j)).map (WithLp.toLp 2)

/-- Definitional unfolding of `cellwiseContaminatedLaw`. -/
theorem cellwiseContaminatedLaw_def {p : ℕ} (δ ε : ℝ) (P Q : Fin p → Measure ℝ) :
    cellwiseContaminatedLaw δ ε P Q =
      (Measure.pi fun j ↦ cellwiseContaminatedCoordLaw δ ε (P j) (Q j)).map (WithLp.toLp 2) := by
  rfl

/-- For `δ, ε ∈ [0, 1]` and coordinate probability measures `P j, Q j`, the vector-level cell-wise
contaminated law `cellwiseContaminatedLaw δ ε P Q` is a probability measure. -/
theorem isProbabilityMeasure_cellwiseContaminatedLaw {p : ℕ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)] :
    IsProbabilityMeasure (cellwiseContaminatedLaw δ ε P Q) := by
  have : ∀ j, IsProbabilityMeasure (cellwiseContaminatedCoordLaw δ ε (P j) (Q j)) := fun j ↦
    isProbabilityMeasure_cellwiseContaminatedCoordLaw hδ hε (P j) (Q j)
  rw [cellwiseContaminatedLaw_def]
  exact ⟨by
    rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin p → ℝ)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The `n`-sample i.i.d. product law on `Fin n → EuclideanSpace ℝ (Fin p)` induced by the
cell-wise contaminated vector law `cellwiseContaminatedLaw δ ε P Q`. -/
def cellwiseContaminatedSampleLaw {p : ℕ} (n : ℕ) (δ ε : ℝ) (P Q : Fin p → Measure ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ : Fin n ↦ cellwiseContaminatedLaw δ ε P Q

/-- Definitional unfolding of `cellwiseContaminatedSampleLaw`. -/
theorem cellwiseContaminatedSampleLaw_def {p : ℕ} (n : ℕ) (δ ε : ℝ) (P Q : Fin p → Measure ℝ) :
    cellwiseContaminatedSampleLaw n δ ε P Q =
      Measure.pi fun _ : Fin n ↦ cellwiseContaminatedLaw δ ε P Q := by
  rfl

/-- For `δ, ε ∈ [0, 1]` and coordinate probability measures `P j, Q j`, the `n`-sample cell-wise
contaminated law `cellwiseContaminatedSampleLaw n δ ε P Q` is a probability measure. -/
theorem isProbabilityMeasure_cellwiseContaminatedSampleLaw {p : ℕ} (n : ℕ) {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)] :
    IsProbabilityMeasure (cellwiseContaminatedSampleLaw n δ ε P Q) := by
  have : IsProbabilityMeasure (cellwiseContaminatedLaw δ ε P Q) :=
    isProbabilityMeasure_cellwiseContaminatedLaw hδ hε P Q
  rw [cellwiseContaminatedSampleLaw_def]
  infer_instance

end ContaminationModel

/-! ### 2. Univariate Gaussian KL and Pinsker total-variation bounds -/

section GaussianKLPinsker

private lemma log_one_add_sub_div_le_half_sq {η : ℝ} (hη : 0 ≤ η) :
    Real.log (1 + η) - η / (1 + η) ≤ η ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - Real.log (1 + x) + x / (1 + x)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (x - (1 + x)⁻¹ + (1 + x)⁻¹ ^ 2) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) ((1 + x)⁻¹ ^ 2) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ t / (1 + t))
          ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
        (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hx_pos.ne'
      have hval : (1 * (1 + x) - x * 1) / (1 + x) ^ 2 = (1 + x)⁻¹ ^ 2 := by
        field_simp [hx_pos.ne']
        ring
      rwa [hval] at hq
    exact (h1.sub h2).add h3
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      have hx_pos : (0 : ℝ) < 1 + x := by linarith
      rw [(hderiv x hx0).deriv]
      have hrewrite : x - (1 + x)⁻¹ + (1 + x)⁻¹ ^ 2 = x ^ 2 * (2 + x) / (1 + x) ^ 2 := by
        field_simp [hx_pos.ne']
        ring
      rw [hrewrite]
      positivity
  have hle : f 0 ≤ f η := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hη hη
  dsimp [f] at hf0 hle
  linarith

/-- For every `η ≥ 0`, the Kullback–Leibler divergence between `N(0, 1)` and `N(0, 1 + η)` is
finite and bounded above by `η ^ 2 / 4`. -/
theorem klDiv_gaussianReal_one_add_le {η : ℝ} (hη : 0 ≤ η) :
    klDiv (gaussianReal 0 1) (gaussianReal 0 (⟨1 + η, by positivity⟩ : ℝ≥0)) ≠ ⊤ ∧
      (klDiv (gaussianReal 0 1) (gaussianReal 0 (⟨1 + η, by positivity⟩ : ℝ≥0))).toReal ≤
        η ^ 2 / 4 := by
  let v₂ : ℝ≥0 := ⟨1 + η, by positivity⟩
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hv2 : v₂ ≠ 0 := by
    intro h
    have hval : (1 + η : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  refine ⟨klDiv_gaussianReal_ne_top hv1 hv2, ?_⟩
  change (klDiv (gaussianReal 0 1) (gaussianReal 0 v₂)).toReal ≤ η ^ 2 / 4
  rw [toReal_klDiv_gaussianReal 0 0 hv1 hv2]
  have h1η_pos : (0 : ℝ) < 1 + η := by linarith
  have hrewrite :
      (2 : ℝ)⁻¹ * (Real.log ((v₂ : ℝ) / ((1 : ℝ≥0) : ℝ)) +
          (((1 : ℝ≥0) : ℝ) + (0 - 0) ^ 2) / (v₂ : ℝ) - 1) =
        2⁻¹ * (Real.log (1 + η) - η / (1 + η)) := by
    have hv2_coe : (v₂ : ℝ) = 1 + η := rfl
    rw [hv2_coe]
    simp only [NNReal.coe_one, div_one, sub_self, zero_pow two_ne_zero, add_zero]
    field_simp [h1η_pos.ne']
    ring
  rw [hrewrite]
  linarith [log_one_add_sub_div_le_half_sq hη]

/-- Pinsker bound on Mathlib's extended total variation distance `etvDist` (signed-measure norm,
twice the event-supremum TV distance) between `N(0, 1)` and `N(0, 1 + η)` for `η ≥ 0`. -/
theorem etvDist_gaussianReal_one_add_le {η : ℝ} (hη : 0 ≤ η) :
    etvDist (gaussianReal 0 1) (gaussianReal 0 (⟨1 + η, by positivity⟩ : ℝ≥0)) ≤
      ENNReal.ofReal (η / Real.sqrt 2) := by
  let v₂ : ℝ≥0 := ⟨1 + η, by positivity⟩
  have ⟨hkl_ne_top, hkl_le⟩ := klDiv_gaussianReal_one_add_le hη
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 v₂)
  have hkl_enn :
      klDiv (gaussianReal 0 1) (gaussianReal 0 v₂) ≤ ENNReal.ofReal (η ^ 2 / 4) := by
    rw [← ENNReal.ofReal_toReal hkl_ne_top]
    exact ENNReal.ofReal_le_ofReal hkl_le
  have hsq :
      etvDist (gaussianReal 0 1) (gaussianReal 0 v₂) ^ 2 ≤
        (ENNReal.ofReal (η / Real.sqrt 2)) ^ 2 := by
    calc etvDist (gaussianReal 0 1) (gaussianReal 0 v₂) ^ 2
        ≤ 2 * klDiv (gaussianReal 0 1) (gaussianReal 0 v₂) := hpin
      _ ≤ 2 * ENNReal.ofReal (η ^ 2 / 4) := by gcongr
      _ = ENNReal.ofReal ((η / Real.sqrt 2) ^ 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          rw [div_pow, Real.sq_sqrt zero_le_two]
          ring
      _ = (ENNReal.ofReal (η / Real.sqrt 2)) ^ 2 := by
          rw [ENNReal.ofReal_pow (by positivity)]
  have hpow := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by positivity)
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow

/-- Real-valued Pinsker bound on Mathlib's `tvDist` between `N(0, 1)` and `N(0, 1 + η)` for
`η ≥ 0`: `tvDist (N(0, 1)) (N(0, 1 + η)) ≤ η / √2`, which is strictly smaller than `2 * η`
whenever `η > 0`. -/
theorem tvDist_gaussianReal_one_add_le {η : ℝ} (hη : 0 ≤ η) :
    tvDist (gaussianReal 0 1) (gaussianReal 0 (⟨1 + η, by positivity⟩ : ℝ≥0)) ≤
      η / Real.sqrt 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (etvDist_gaussianReal_one_add_le hη)
  simpa only [tvDist, ENNReal.toReal_ofReal (by positivity : 0 ≤ η / Real.sqrt 2)] using h

end GaussianKLPinsker

/-! ### 3. Exact contamination indistinguishability -/

section Indistinguishability

/-- Exact coordinate-level indistinguishability under cell-wise contamination: if `δ ∈ (0, 1]`,
`ε ∈ [0, 1]`, and probability measures `P₁, P₂` on `ℝ` satisfy
`tvDist P₁ P₂ ≤ 2 * ((1 - δ) * ε / δ)` (under Mathlib's normalization
`tvDist = 2 * sup_A |P₁ A - P₂ A|`), then there exist probability measures `Q₁, Q₂` on `ℝ` whose
cell-wise contaminated laws coincide:
`cellwiseContaminatedCoordLaw δ ε P₁ Q₁ = cellwiseContaminatedCoordLaw δ ε P₂ Q₂`. -/
theorem exists_indistinguishable_contamination_of_tvDist_le {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (htv : tvDist P₁ P₂ ≤ 2 * ((1 - δ) * ε / δ)) :
    ∃ Q₁ Q₂ : Measure ℝ, IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      cellwiseContaminatedCoordLaw δ ε P₁ Q₁ = cellwiseContaminatedCoordLaw δ ε P₂ Q₂ := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hc_nn : 0 ≤ (1 - δ) * ε := mul_nonneg h1δ hε.1
  rcases eq_or_lt_of_le (tvDist_nonneg (μ := P₁) (ν := P₂)) with htv0 | htv_pos
  · have hPeq : P₁ = P₂ := (tvDist_eq_zero_iff (μ := P₁) (ν := P₂)).mp htv0.symm
    exact ⟨P₁, P₁, inferInstance, inferInstance, by rw [hPeq]⟩
  · have hη_pos : 0 < (1 - δ) * ε / δ := by linarith
    have hc_pos : 0 < (1 - δ) * ε := by
      by_contra h
      push Not at h
      have hc0 : (1 - δ) * ε = 0 := le_antisymm h hc_nn
      rw [hc0, zero_div] at hη_pos
      exact lt_irrefl 0 hη_pos
    set τ : ℝ := tvDist P₁ P₂ / 2
    have hτ_pos : 0 < τ := half_pos htv_pos
    have hτ_le : δ * τ ≤ (1 - δ) * ε :=
      (le_div_iff₀' hδ.1).mp (show τ ≤ (1 - δ) * ε / δ by dsimp [τ]; linarith)
    have htv_le_two : tvDist P₁ P₂ ≤ 2 := by
      have h := tvDist_le_add (μ := P₁) (ν := P₂)
      rw [probReal_univ, probReal_univ] at h
      linarith
    have hτ_le_one : τ ≤ 1 := by dsimp [τ]; linarith
    obtain ⟨Q₁', Q₂', hQ₁'_prob, hQ₂'_prob, hbal⟩ :
        ∃ Q₁' Q₂' : Measure ℝ, IsProbabilityMeasure Q₁' ∧ IsProbabilityMeasure Q₂' ∧
          P₁ + ENNReal.ofReal τ • Q₁' = P₂ + ENNReal.ofReal τ • Q₂' := by
      rcases lt_or_eq_of_le hτ_le_one with hτ_lt | hτ_eq
      · have hτ_ico : τ ∈ Set.Ico (0 : ℝ) 1 := ⟨hτ_pos.le, hτ_lt⟩
        have htv_eq : tvDist P₁ P₂ ≤ 2 * τ := by dsimp [τ]; linarith
        obtain ⟨P₀, _, hP₁_mem, hP₂_mem⟩ :=
          (ProbabilityTheory.tvDist_le_iff_exists_mem_contaminationNeighborhood
            hτ_ico P₁ P₂).mp htv_eq
        rcases ProbabilityTheory.mem_contaminationNeighborhood_iff.mp hP₁_mem with
          ⟨_, R₁, hR₁_prob, hP₁_eq⟩
        rcases ProbabilityTheory.mem_contaminationNeighborhood_iff.mp hP₂_mem with
          ⟨_, R₂, hR₂_prob, hP₂_eq⟩
        refine ⟨R₂, R₁, hR₂_prob, hR₁_prob, ?_⟩
        rw [hP₁_eq, hP₂_eq]
        ext A _
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      · refine ⟨P₂, P₁, inferInstance, inferInstance, ?_⟩
        rw [hτ_eq, ENNReal.ofReal_one, one_smul, one_smul, add_comm]
    set lam : ℝ := (δ * τ) / ((1 - δ) * ε)
    have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg hδ.1.le hτ_pos.le) hc_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hc_pos).mpr hτ_le
    let Q₁ : Measure ℝ := ENNReal.ofReal lam • Q₁' + ENNReal.ofReal (1 - lam) • P₁
    let Q₂ : Measure ℝ := ENNReal.ofReal lam • Q₂' + ENNReal.ofReal (1 - lam) • P₁
    have hQ₁_prob : IsProbabilityMeasure Q₁ := ⟨by
      simp only [Q₁, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        hQ₁'_prob.measure_univ, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hlam0 (sub_nonneg.mpr hlam1), add_sub_cancel, ENNReal.ofReal_one]⟩
    have hQ₂_prob : IsProbabilityMeasure Q₂ := ⟨by
      simp only [Q₂, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        hQ₂'_prob.measure_univ, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hlam0 (sub_nonneg.mpr hlam1), add_sub_cancel, ENNReal.ofReal_one]⟩
    have hcoeff : ENNReal.ofReal ((1 - δ) * ε) * ENNReal.ofReal lam =
        ENNReal.ofReal δ * ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul hδ.1.le]
      congr 1
      dsimp [lam]
      exact mul_div_cancel₀ (δ * τ) hc_pos.ne'
    refine ⟨Q₁, Q₂, hQ₁_prob, hQ₂_prob, ?_⟩
    rw [cellwiseContaminatedCoordLaw_def, cellwiseContaminatedCoordLaw_def]
    congr 1
    ext A _
    have hbalA := congrArg (fun μ : Measure ℝ ↦ ENNReal.ofReal δ * μ A) hbal
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mul_add] at hbalA
    simp only [Q₁, Q₂, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    calc ENNReal.ofReal δ * P₁ A +
            ENNReal.ofReal ((1 - δ) * ε) *
              (ENNReal.ofReal lam * Q₁' A + ENNReal.ofReal (1 - lam) * P₁ A)
        = (ENNReal.ofReal δ * P₁ A +
            (ENNReal.ofReal ((1 - δ) * ε) * ENNReal.ofReal lam) * Q₁' A) +
            ENNReal.ofReal ((1 - δ) * ε) * (ENNReal.ofReal (1 - lam) * P₁ A) := by ring
      _ = (ENNReal.ofReal δ * P₁ A + ENNReal.ofReal δ * (ENNReal.ofReal τ * Q₁' A)) +
            ENNReal.ofReal ((1 - δ) * ε) * (ENNReal.ofReal (1 - lam) * P₁ A) := by
          rw [hcoeff, mul_assoc]
      _ = (ENNReal.ofReal δ * P₂ A + ENNReal.ofReal δ * (ENNReal.ofReal τ * Q₂' A)) +
            ENNReal.ofReal ((1 - δ) * ε) * (ENNReal.ofReal (1 - lam) * P₁ A) := by
          rw [hbalA]
      _ = (ENNReal.ofReal δ * P₂ A +
            (ENNReal.ofReal ((1 - δ) * ε) * ENNReal.ofReal lam) * Q₂' A) +
            ENNReal.ofReal ((1 - δ) * ε) * (ENNReal.ofReal (1 - lam) * P₁ A) := by
          rw [hcoeff, mul_assoc]
      _ = ENNReal.ofReal δ * P₂ A +
            ENNReal.ofReal ((1 - δ) * ε) *
              (ENNReal.ofReal lam * Q₂' A + ENNReal.ofReal (1 - lam) * P₁ A) := by ring

/-! ### 4. Rank-1 Gaussian pair: spectral properties, covariance, and indistinguishability -/

section RankOneMatrices

private def rankOneDiag {p : ℕ} (hp : 0 < p) (s : ℝ) : Fin p → ℝ :=
  fun i ↦ if i = ⟨0, hp⟩ then s else 0

private lemma matrix_single_zero_eq_diagonal {p : ℕ} (hp : 0 < p) (s : ℝ) :
    Matrix.single (⟨0, hp⟩ : Fin p) ⟨0, hp⟩ s = Matrix.diagonal (rankOneDiag hp s) := by
  ext i j
  by_cases hi : i = ⟨0, hp⟩ <;> by_cases hj : j = ⟨0, hp⟩ <;>
    simp [Matrix.single, Matrix.diagonal, rankOneDiag, hi, hj, eq_comm]

private lemma posSemidef_single_zero {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s) :
    (Matrix.single (⟨0, hp⟩ : Fin p) ⟨0, hp⟩ s).PosSemidef := by
  rw [matrix_single_zero_eq_diagonal hp s]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  dsimp [rankOneDiag]
  split_ifs <;> linarith

private lemma l2_opNorm_single_zero {p : ℕ} (hp : 0 < p) (s : ℝ) :
    ‖Matrix.single (⟨0, hp⟩ : Fin p) (⟨0, hp⟩ : Fin p) s‖ = |s| := by
  rw [matrix_single_zero_eq_diagonal hp s, Matrix.l2_opNorm_diagonal]
  have h0 : ‖rankOneDiag hp s (⟨0, hp⟩ : Fin p)‖ = |s| := by simp [rankOneDiag]
  refine le_antisymm ?_ (h0 ▸ norm_le_pi_norm (rankOneDiag hp s) (⟨0, hp⟩ : Fin p))
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr fun i ↦ ?_
  dsimp [rankOneDiag]
  split_ifs <;> simp

private lemma trace_single_zero {p : ℕ} (hp : 0 < p) (s : ℝ) :
    (Matrix.single (⟨0, hp⟩ : Fin p) (⟨0, hp⟩ : Fin p) s).trace = s := by
  rw [matrix_single_zero_eq_diagonal hp s, Matrix.trace_diagonal]
  simp [rankOneDiag]

private lemma intrinsicDim_single_zero {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    (Matrix.single (⟨0, hp⟩ : Fin p) (⟨0, hp⟩ : Fin p) s).intrinsicDim = 1 := by
  rw [Matrix.intrinsicDim_def, trace_single_zero hp s, l2_opNorm_single_zero hp s,
    abs_of_pos hs, div_self hs.ne']

/-- Coordinate-product centered Gaussian measure on `Fin p → Measure ℝ` with variance `s` on
coordinate `0` and degenerate variance `0` (`Measure.dirac 0`) on all other coordinates. -/
def rankOneGaussianCoords {p : ℕ} (hp : 0 < p) (s : ℝ≥0) : Fin p → Measure ℝ :=
  fun j ↦ if j = ⟨0, hp⟩ then gaussianReal 0 s else gaussianReal 0 0

/-- Definitional unfolding of `rankOneGaussianCoords`. -/
theorem rankOneGaussianCoords_def {p : ℕ} (hp : 0 < p) (s : ℝ≥0) :
    rankOneGaussianCoords hp s =
      fun j ↦ if j = ⟨0, hp⟩ then gaussianReal 0 s else gaussianReal 0 0 := by
  rfl

/-- Evaluation of `rankOneGaussianCoords` at coordinate `j`. -/
@[simp, grind =]
theorem rankOneGaussianCoords_apply {p : ℕ} (hp : 0 < p) (s : ℝ≥0) (j : Fin p) :
    rankOneGaussianCoords hp s j = if j = ⟨0, hp⟩ then gaussianReal 0 s else gaussianReal 0 0 := by
  rfl

instance isProbabilityMeasure_rankOneGaussianCoords {p : ℕ} (hp : 0 < p) (s : ℝ≥0) (j : Fin p) :
    IsProbabilityMeasure (rankOneGaussianCoords hp s j) := by
  dsimp [rankOneGaussianCoords]
  split_ifs <;> infer_instance

/-- The Euclidean-space product law associated with `rankOneGaussianCoords hp s` has covariance
matrix `Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ (s : ℝ)`. -/
theorem covMatrix_map_pi_rankOneGaussianCoords {p : ℕ} (hp : 0 < p) (s : ℝ≥0) :
    TauCeti.covMatrix ((Measure.pi (rankOneGaussianCoords hp s)).map (WithLp.toLp 2)) =
      Matrix.single (⟨0, hp⟩ : Fin p) ⟨0, hp⟩ (s : ℝ) := by
  let μ : Measure (Fin p → ℝ) := Measure.pi (rankOneGaussianCoords hp s)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    WithLp.measurable_toLp 2 (Fin p → ℝ)
  have hmemCoord : ∀ i : Fin p, MemLp (fun x : Fin p → ℝ ↦ x i) 2 μ := fun i ↦ by
    have hmp := measurePreserving_eval (rankOneGaussianCoords hp s) i
    have hid : MemLp (id : ℝ → ℝ) 2 (rankOneGaussianCoords hp s i) := by
      dsimp [rankOneGaussianCoords]
      split_ifs <;> exact memLp_id_gaussianReal 2
    exact hid.comp_measurePreserving hmp
  ext i j
  rw [TauCeti.covMatrix_apply]
  have hcov_map :
      cov[fun z : EuclideanSpace ℝ (Fin p) ↦ z i, fun z ↦ z j; μ.map (WithLp.toLp 2)] =
        cov[fun x : Fin p → ℝ ↦ x i, fun x ↦ x j; μ] := by
    have hcont : ∀ k : Fin p, Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ z k) := fun k ↦
      EuclideanSpace.proj k |>.continuous
    rw [covariance_map (hcont i).aestronglyMeasurable (hcont j).aestronglyMeasurable
      htoLp.aemeasurable]
    rfl
  rw [hcov_map]
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (hmemCoord i).aestronglyMeasurable.aemeasurable]
    have hmp := measurePreserving_eval (rankOneGaussianCoords hp s) i
    have hvar : Var[fun x : Fin p → ℝ ↦ x i; μ] = Var[id; rankOneGaussianCoords hp s i] := by
      rw [← hmp.map_eq, variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable]
      rfl
    rw [hvar]
    by_cases hi0 : i = ⟨0, hp⟩
    · subst hi0
      simp [rankOneGaussianCoords, Matrix.single]
    · simp [rankOneGaussianCoords, hi0, Matrix.single, Ne.symm hi0]
  · have hindep : (fun x : Fin p → ℝ ↦ x i) ⟂ᵢ[μ] (fun x : Fin p → ℝ ↦ x j) :=
      (iIndepFun_pi (μ := rankOneGaussianCoords hp s) (X := fun _ ↦ id)
        fun _ ↦ aemeasurable_id).indepFun hij
    rw [hindep.covariance_eq_zero (hmemCoord i) (hmemCoord j)]
    have hsingle : Matrix.single (⟨0, hp⟩ : Fin p) ⟨0, hp⟩ (s : ℝ) i j = 0 := by
      rw [Matrix.single]
      simp only [Matrix.of_apply, ite_eq_right_iff, and_imp]
      intro h1 h2
      exact False.elim (hij (h1.symm.trans h2))
    rw [hsingle]

/-- Exact rank-1 Gaussian indistinguishability construction for cell-wise contamination:
for any `p ≥ 1`, `δ ∈ (0, 1]`, and `ε ∈ [0, 1]`, letting `η = (1 - δ) * ε / δ`,
`S₁ = Matrix.single 0 0 1`, and `S₂ = Matrix.single 0 0 (1 + η)`:
- both `S₁` and `S₂` are positive semidefinite with intrinsic dimension `1`,
- `‖S₁ - S₂‖ = η`,
- the coordinate-product Gaussian laws `P₁ = rankOneGaussianCoords hp 1` and
  `P₂ = rankOneGaussianCoords hp ⟨1 + η, _⟩` have covariance matrices `S₁` and `S₂`, and
- there exist coordinate contamination probability laws `Q₁, Q₂` such that for every sample size
  `n : ℕ`, `cellwiseContaminatedSampleLaw n δ ε P₁ Q₁ = cellwiseContaminatedSampleLaw n δ ε P₂ Q₂`.
-/
theorem exists_indistinguishable_rankOne_gaussians {p : ℕ} (hp : 0 < p) {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let η : ℝ := (1 - δ) * ε / δ
    let S₁ : Matrix (Fin p) (Fin p) ℝ := Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ 1
    let S₂ : Matrix (Fin p) (Fin p) ℝ := Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ (1 + η)
    let P₁ : Fin p → Measure ℝ := rankOneGaussianCoords hp 1
    let P₂ : Fin p → Measure ℝ :=
      rankOneGaussianCoords hp ⟨1 + η, by
        have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
        have hη : 0 ≤ η := div_nonneg (mul_nonneg h1δ hε.1) hδ.1.le
        linarith⟩
    S₁.PosSemidef ∧ S₂.PosSemidef ∧ S₁.intrinsicDim = 1 ∧ S₂.intrinsicDim = 1 ∧
      ‖S₁ - S₂‖ = η ∧
      TauCeti.covMatrix ((Measure.pi P₁).map (WithLp.toLp 2)) = S₁ ∧
      TauCeti.covMatrix ((Measure.pi P₂).map (WithLp.toLp 2)) = S₂ ∧
      ∃ Q₁ Q₂ : Fin p → Measure ℝ,
        (∀ j, IsProbabilityMeasure (Q₁ j)) ∧ (∀ j, IsProbabilityMeasure (Q₂ j)) ∧
        ∀ n : ℕ,
          cellwiseContaminatedSampleLaw n δ ε P₁ Q₁ =
            cellwiseContaminatedSampleLaw n δ ε P₂ Q₂ := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hη : 0 ≤ (1 - δ) * ε / δ := div_nonneg (mul_nonneg h1δ hε.1) hδ.1.le
  set η : ℝ := (1 - δ) * ε / δ
  let v₂ : ℝ≥0 := ⟨1 + η, by linarith⟩
  have htv_le : tvDist (gaussianReal 0 1) (gaussianReal 0 v₂) ≤ 2 * η := by
    have hpin := tvDist_gaussianReal_one_add_le hη
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hdiv_le : η / Real.sqrt 2 ≤ η := div_le_self hη hsqrt_ge
    linarith
  obtain ⟨q₁, q₂, hq₁_prob, hq₂_prob, hcoord_eq⟩ :=
    exists_indistinguishable_contamination_of_tvDist_le hδ hε
      (gaussianReal 0 1) (gaussianReal 0 v₂) htv_le
  let Q₁ : Fin p → Measure ℝ := fun j ↦ if j = ⟨0, hp⟩ then q₁ else Measure.dirac 0
  let Q₂ : Fin p → Measure ℝ := fun j ↦ if j = ⟨0, hp⟩ then q₂ else Measure.dirac 0
  have hQ₁_prob : ∀ j, IsProbabilityMeasure (Q₁ j) := fun j ↦ by
    by_cases hj : j = ⟨0, hp⟩
    · simp only [Q₁, hj, ↓reduceIte]; exact hq₁_prob
    · simp only [Q₁, hj, ↓reduceIte]; infer_instance
  have hQ₂_prob : ∀ j, IsProbabilityMeasure (Q₂ j) := fun j ↦ by
    by_cases hj : j = ⟨0, hp⟩
    · simp only [Q₂, hj, ↓reduceIte]; exact hq₂_prob
    · simp only [Q₂, hj, ↓reduceIte]; infer_instance
  let i₀ : Fin p := ⟨0, hp⟩
  have hdiff :
      Matrix.single i₀ i₀ (1 : ℝ) - Matrix.single i₀ i₀ (1 + η) =
        Matrix.single i₀ i₀ (-η) := by
    ext i j
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
      simp [Matrix.single, hi, hj, eq_comm]
  refine ⟨posSemidef_single_zero hp zero_le_one, posSemidef_single_zero hp (by linarith),
    intrinsicDim_single_zero hp zero_lt_one, intrinsicDim_single_zero hp (by linarith), ?_,
    covMatrix_map_pi_rankOneGaussianCoords hp 1,
    covMatrix_map_pi_rankOneGaussianCoords hp v₂, Q₁, Q₂, hQ₁_prob, hQ₂_prob, fun n ↦ ?_⟩
  · rw [hdiff, l2_opNorm_single_zero hp (-η), abs_neg, abs_of_nonneg hη]
  · have hcoord_all : ∀ j : Fin p,
        cellwiseContaminatedCoordLaw δ ε (rankOneGaussianCoords hp 1 j) (Q₁ j) =
          cellwiseContaminatedCoordLaw δ ε (rankOneGaussianCoords hp v₂ j) (Q₂ j) := fun j ↦ by
      by_cases hj : j = ⟨0, hp⟩
      · subst hj
        simpa [rankOneGaussianCoords, Q₁, Q₂] using hcoord_eq
      · simp [rankOneGaussianCoords, Q₁, Q₂, hj]
    simp only [cellwiseContaminatedSampleLaw_def, cellwiseContaminatedLaw_def, hcoord_all]
    rfl

end RankOneMatrices

end Indistinguishability

/-! ### 5. Le Cam two-point minimax lower bound under cell-wise contamination -/

section MinimaxLowerBound

/-- **Cell-wise contamination minimax lower bound**:
for every dimension `p ≥ 1`, sample size `n : ℕ`, effective-rank bound `rBar ≥ 1`, observation
probability `δ ∈ (0, 1]`, contamination probability `ε ∈ [0, 1]`, and arbitrary covariance
estimator `Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ`, there exist
a positive-semidefinite matrix `S` with `S.intrinsicDim ≤ rBar`, a coordinate-product centered
Gaussian law `P` with covariance matrix `S`, and a coordinate contamination probability law `Q`
such that
`(1 / 2 : ℝ) ≤ (cellwiseContaminatedSampleLaw n δ ε P Q).real {Y | (1 / 2) * (ε * (1 - δ) / δ) ≤
‖Shat Y - S‖}`. -/
theorem contaminated_minimax_lower_bound_leCam {p : ℕ} (hp : 0 < p) (n : ℕ) {rBar : ℝ}
    (hrBar : 1 ≤ rBar) {δ ε : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (Shat : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ) :
    ∃ (S : Matrix (Fin p) (Fin p) ℝ) (P Q : Fin p → Measure ℝ),
      S.PosSemidef ∧ S.intrinsicDim ≤ rBar ∧
      (∀ j, IsProbabilityMeasure (P j)) ∧ (∀ j, IsProbabilityMeasure (Q j)) ∧
      TauCeti.covMatrix ((Measure.pi P).map (WithLp.toLp 2)) = S ∧
      (1 / 2 : ℝ) ≤
        (cellwiseContaminatedSampleLaw n δ ε P Q).real
          {Y | (1 / 2) * (ε * (1 - δ) / δ) ≤ ‖Shat Y - S‖} := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hη : 0 ≤ (1 - δ) * ε / δ := div_nonneg (mul_nonneg h1δ hε.1) hδ.1.le
  set η : ℝ := (1 - δ) * ε / δ
  have hη_comm : ε * (1 - δ) / δ = η := by dsimp [η]; ring
  set S₁ : Matrix (Fin p) (Fin p) ℝ := Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ 1
  set S₂ : Matrix (Fin p) (Fin p) ℝ := Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ (1 + η)
  let v₂ : ℝ≥0 := ⟨1 + η, by linarith⟩
  set P₁ : Fin p → Measure ℝ := rankOneGaussianCoords hp 1
  set P₂ : Fin p → Measure ℝ := rankOneGaussianCoords hp v₂
  obtain ⟨hpsd₁, hpsd₂, hid₁, hid₂, hnorm, hcov₁, hcov₂, Q₁, Q₂, hQ₁_prob, hQ₂_prob, hlaw⟩ :=
    exists_indistinguishable_rankOne_gaussians hp hδ hε
  have hP₁_prob : ∀ j, IsProbabilityMeasure (P₁ j) :=
    fun j ↦ isProbabilityMeasure_rankOneGaussianCoords hp 1 j
  have hP₂_prob : ∀ j, IsProbabilityMeasure (P₂ j) :=
    fun j ↦ isProbabilityMeasure_rankOneGaussianCoords hp v₂ j
  let μ₁ := cellwiseContaminatedSampleLaw n δ ε P₁ Q₁
  let μ₂ := cellwiseContaminatedSampleLaw n δ ε P₂ Q₂
  have hμ_eq : μ₁ = μ₂ := hlaw n
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_cellwiseContaminatedSampleLaw n ⟨hδ.1.le, hδ.2⟩ hε P₁ Q₁
  let E₁ : Set (Fin n → EuclideanSpace ℝ (Fin p)) := {Y | (1 / 2) * η ≤ ‖Shat Y - S₁‖}
  let E₂ : Set (Fin n → EuclideanSpace ℝ (Fin p)) := {Y | (1 / 2) * η ≤ ‖Shat Y - S₂‖}
  have hunion : E₁ ∪ E₂ = Set.univ := by
    ext Y
    simp only [Set.mem_union, Set.mem_univ, iff_true, E₁, E₂, Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    have htri : ‖S₁ - S₂‖ ≤ ‖Shat Y - S₁‖ + ‖Shat Y - S₂‖ := by
      have hsub : S₁ - S₂ = -(Shat Y - S₁) + (Shat Y - S₂) := by abel
      rw [hsub]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [h.1, h.2, htri, hnorm]
  have hsum_ge : (1 : ℝ) ≤ μ₁.real E₁ + μ₁.real E₂ := by
    calc (1 : ℝ) = μ₁.real Set.univ := probReal_univ.symm
      _ = μ₁.real (E₁ ∪ E₂) := by rw [hunion]
      _ ≤ μ₁.real E₁ + μ₁.real E₂ := measureReal_union_le E₁ E₂
  rcases le_or_gt (1 / 2 : ℝ) (μ₁.real E₁) with h₁ | h₁
  · refine ⟨S₁, P₁, Q₁, hpsd₁, by linarith, hP₁_prob, hQ₁_prob, hcov₁, ?_⟩
    rw [hη_comm]
    exact h₁
  · refine ⟨S₂, P₂, Q₂, hpsd₂, by linarith, hP₂_prob, hQ₂_prob, hcov₂, ?_⟩
    rw [hη_comm]
    change (1 / 2 : ℝ) ≤ μ₂.real E₂
    rw [← hμ_eq]
    linarith

end MinimaxLowerBound

end Papers.arxiv_2306_00752

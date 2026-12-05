module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Wenfeng Liu, Xiang Li, Dunyan
   Yan, "Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
   Heisenberg group", arXiv:2305.08679, https://arxiv.org/abs/2305.08679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
  Heisenberg group
- Authors: Zhongci Hang, Wenfeng Liu, Xiang Li, and Dunyan Yan
- Source: https://arxiv.org/abs/2305.08679 (arXiv:2305.08679v1)
- Copyright: Copyright (c) 2023 Zhongci Hang, Wenfeng Liu, Xiang Li, and Dunyan Yan
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer / warranty: Licensed under CC BY 4.0 Section 5 (disclaimer of warranties and
  limitation of liability).
- Adaptation notice: AI-generated Lean 4 formalization and mathematical documentation
  adapted from the arXiv preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.HeisenbergHeat.KoranyiPolar
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Definitions of Hardy-Type and Weighted Cesàro Operators on Product Heisenberg Spaces

This module formalizes Section 1 (Introduction) of Zhongci Hang, Wenfeng
Liu, Xiang Li, and Dunyan Yan, *"Sharp bounds on higher-dimensional product spaces for Hardy-type
operators on Heisenberg group"* (`arXiv:2305.08679v1`).

We define the Euclidean product Hardy operator $\mathcal{H}_m$ (Definition 1), the product
Heisenberg space $\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m}$ equipped with its product
Haar measure, coordinatewise Korányi balls, and coordinatewise anisotropic dilations, the product
Heisenberg Hardy-type operator $\mathcal{P}_m$ (Definition 2), the single-factor weighted Hardy and
Cesàro operators $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ on $\mathbb{H}^n$ together with their
duality identity (Definitions 3 and 4), and the product weighted Hardy and Cesàro operators
$\mathcal{P}_{\varphi,m}$ and $\mathcal{P}^*_{\varphi,m}$ on
$\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m}$ (Definitions 5 and 6).

## Main declarations

- `Papers.arxiv_2305_08679.EuclideanProduct`, `Papers.arxiv_2305_08679.euclideanProductBall`,
  `Papers.arxiv_2305_08679.eEuclideanProductHardyOp`,
  `Papers.arxiv_2305_08679.euclideanProductHardyOp`: Definition 1 ($\mathcal{H}_m$).
- `Papers.arxiv_2305_08679.HeisenbergProduct`, `Papers.arxiv_2305_08679.homDimNatAt`,
  `Papers.arxiv_2305_08679.homDimAt`, `Papers.arxiv_2305_08679.heisenbergProductBall`,
  `Papers.arxiv_2305_08679.heisenbergUnitProductBall`,
  `Papers.arxiv_2305_08679.productDilation`: product Heisenberg carrier, balls, and dilations.
- `Papers.arxiv_2305_08679.volume_ball_heisenbergGroupN`,
  `Papers.arxiv_2305_08679.volume_heisenbergProductBall`,
  `Papers.arxiv_2305_08679.map_productDilation_volume`,
  `Papers.arxiv_2305_08679.lintegral_comp_productDilation`,
  `Papers.arxiv_2305_08679.eLpNorm_comp_productDilation`: volume scaling and change of variables.
- `Papers.arxiv_2305_08679.eHeisenbergProductHardyOp`,
  `Papers.arxiv_2305_08679.heisenbergProductHardyOp`,
  `Papers.arxiv_2305_08679.eHeisenbergProductHardyOp_eq_unitBall`,
  `Papers.arxiv_2305_08679.heisenbergProductHardyOp_eq_unitBall`: Definition 2 ($\mathcal{P}_m$,
  Eq. (2)).
- `Papers.arxiv_2305_08679.eWeightedHardyHeisenbergOp`,
  `Papers.arxiv_2305_08679.weightedHardyHeisenbergOp`: Definition 3 ($\mathcal{H}_{hw}$).
- `Papers.arxiv_2305_08679.eWeightedCesaroHeisenbergOp`,
  `Papers.arxiv_2305_08679.weightedCesaroHeisenbergOp`,
  `Papers.arxiv_2305_08679.weightedCesaroHeisenbergComplexOp`,
  `Papers.arxiv_2305_08679.lintegral_mul_eWeightedHardyHeisenbergOp_eq`: Definition 4
  ($\mathcal{H}^*_{hw}$ and $L^p$–$L^q$ duality).
- `Papers.arxiv_2305_08679.unitCube`, `Papers.arxiv_2305_08679.openUnitCube`,
  `Papers.arxiv_2305_08679.eWeightedProductHardyOp`,
  `Papers.arxiv_2305_08679.weightedProductHardyOp`: Definition 5 ($\mathcal{P}_{\varphi,m}$).
- `Papers.arxiv_2305_08679.eWeightedProductCesaroOp`,
  `Papers.arxiv_2305_08679.weightedProductCesaroOp`,
  `Papers.arxiv_2305_08679.lintegral_mul_eWeightedProductHardyOp_eq`: Definition 6
  ($\mathcal{P}^*_{\varphi,m}$ and product duality).

## Source correspondence

- `main.tex` (`arXiv:2305.08679v1`, Section 1):
  - Definition 1 (`main.tex:72-78`): `EuclideanProduct`, `euclideanProductBall`,
    `eEuclideanProductHardyOp`, `euclideanProductHardyOp`.
  - Section 1 Heisenberg preliminaries (`main.tex:81-143`):
    `leftFieldY_leftFieldX_sub_leftFieldX_leftFieldY`, `volume_ball_heisenbergGroupN`,
    `HeisenbergProduct`, `productDilation`, `volume_heisenbergProductBall`,
    `lintegral_comp_productDilation`, `eLpNorm_comp_productDilation`.
  - Definition 2 (`main.tex:147-153`, Eq. (2)): `eHeisenbergProductHardyOp`,
    `heisenbergProductHardyOp`, `eHeisenbergProductHardyOp_eq_unitBall`,
    `heisenbergProductHardyOp_eq_unitBall`.
  - Definition 3 (`main.tex:156-161`): `eWeightedHardyHeisenbergOp`, `weightedHardyHeisenbergOp`.
  - Definition 4 (`main.tex:162-172`): `eWeightedCesaroHeisenbergOp`, `weightedCesaroHeisenbergOp`,
    `weightedCesaroHeisenbergComplexOp`, `lintegral_mul_eWeightedHardyHeisenbergOp_eq`.
  - Definition 5 (`main.tex:174-180`): `eWeightedProductHardyOp`, `weightedProductHardyOp`.
  - Definition 6 (`main.tex:181-187`): `eWeightedProductCesaroOp`, `weightedProductCesaroOp`,
    `lintegral_mul_eWeightedProductHardyOp_eq`.
-/

public section

namespace Papers.arxiv_2305_08679

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-- Sigma-finiteness of the Lebesgue Haar measure `volume` on `HeisenbergGroupN d`. -/
local instance instSigmaFiniteVolumeHeisenbergGroupN (d : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN d)) :=
  HeisenbergGroupN.haarMeasure_eq_volume (n := d) ▸ HomogeneousGroup.instSigmaFiniteHaarMeasure

/-! ### 1. Definition 1: The Hardy Operator on Higher-Dimensional Euclidean Product Spaces -/

section EuclideanProductHardy

/-- The higher-dimensional Euclidean product space
$\mathbb{R}^{n_1} \times \mathbb{R}^{n_2} \times \cdots \times \mathbb{R}^{n_m}$ represented as
`(i : Fin m) → EuclideanSpace ℝ (Fin (n i))`. -/
abbrev EuclideanProduct {m : ℕ} (n : Fin m → ℕ) : Type :=
  ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i))

/-- The product of open Euclidean balls $\prod_{i=1}^m B(0, |x_i|) \subseteq
\mathbb{R}^{n_1} \times \cdots \times \mathbb{R}^{n_m}$ centered at the origin with radii $|x_i|$.
-/
noncomputable def euclideanProductBall {m : ℕ} (n : Fin m → ℕ) (x : EuclideanProduct n) :
    Set (EuclideanProduct n) :=
  Set.pi Set.univ fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖

theorem euclideanProductBall_def {m : ℕ} (n : Fin m → ℕ) (x : EuclideanProduct n) :
    euclideanProductBall n x =
      Set.pi Set.univ fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖ := by rfl

@[simp, grind =]
theorem mem_euclideanProductBall_iff {m : ℕ} {n : Fin m → ℕ} {x y : EuclideanProduct n} :
    y ∈ euclideanProductBall n x ↔ ∀ i : Fin m, ‖y i‖ < ‖x i‖ := by
  simp [euclideanProductBall_def]

theorem measurableSet_euclideanProductBall {m : ℕ} (n : Fin m → ℕ) (x : EuclideanProduct n) :
    MeasurableSet (euclideanProductBall n x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_ball

/-- **Definition 1 (`main.tex:72-78`, extended-nonnegative form)**: The Hardy operator
$\mathcal{H}_m(f)(x)$ on the higher-dimensional Euclidean product space
$\mathbb{R}^{n_1} \times \cdots \times \mathbb{R}^{n_m}$ for $f : \prod_{i=1}^m \mathbb{R}^{n_i}
\to [0, \infty]$:
$$\mathcal{H}_m(f)(x) = \left(\prod_{i=1}^m \frac{1}{|B(0, |x_i|)|}\right)
  \int_{|y_1| < |x_1|} \cdots \int_{|y_m| < |x_m|} f(y_1, \dots, y_m)\,dy_1\cdots dy_m.$$ -/
noncomputable def eEuclideanProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (f : EuclideanProduct n → ℝ≥0∞) (x : EuclideanProduct n) : ℝ≥0∞ :=
  (∏ i : Fin m, (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖))⁻¹) *
    ∫⁻ y in euclideanProductBall n x, f y

theorem eEuclideanProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (f : EuclideanProduct n → ℝ≥0∞) (x : EuclideanProduct n) :
    eEuclideanProductHardyOp f x =
      (∏ i : Fin m, (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖))⁻¹) *
        ∫⁻ y in euclideanProductBall n x, f y := by rfl

@[simp, grind =]
theorem eEuclideanProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ} (x : EuclideanProduct n) :
    eEuclideanProductHardyOp (0 : EuclideanProduct n → ℝ≥0∞) x = 0 := by
  simp [eEuclideanProductHardyOp_def]

theorem eEuclideanProductHardyOp_mono {m : ℕ} {n : Fin m → ℕ}
    {f g : EuclideanProduct n → ℝ≥0∞} (hfg : f ≤ g) (x : EuclideanProduct n) :
    eEuclideanProductHardyOp f x ≤ eEuclideanProductHardyOp g x := by
  rw [eEuclideanProductHardyOp_def, eEuclideanProductHardyOp_def]
  exact mul_le_mul' le_rfl (lintegral_mono hfg)

/-- **Definition 1 (`main.tex:72-78`, real-valued Bochner form)**: The Hardy operator
$\mathcal{H}_m(f)(x)$ on the higher-dimensional Euclidean product space
$\mathbb{R}^{n_1} \times \cdots \times \mathbb{R}^{n_m}$ for $f : \prod_{i=1}^m \mathbb{R}^{n_i}
\to \mathbb{R}$. -/
noncomputable def euclideanProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (f : EuclideanProduct n → ℝ) (x : EuclideanProduct n) : ℝ :=
  (∏ i : Fin m, (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖))⁻¹) *
    ∫ y in euclideanProductBall n x, f y

theorem euclideanProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (f : EuclideanProduct n → ℝ) (x : EuclideanProduct n) :
    euclideanProductHardyOp f x =
      (∏ i : Fin m, (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n i))) ‖x i‖))⁻¹) *
        ∫ y in euclideanProductBall n x, f y := by rfl

@[simp, grind =]
theorem euclideanProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ} (x : EuclideanProduct n) :
    euclideanProductHardyOp (0 : EuclideanProduct n → ℝ) x = 0 := by
  simp [euclideanProductHardyOp_def]

theorem euclideanProductHardyOp_nonneg {m : ℕ} {n : Fin m → ℕ}
    {f : EuclideanProduct n → ℝ} (hf : ∀ y, 0 ≤ f y) (x : EuclideanProduct n) :
    0 ≤ euclideanProductHardyOp f x := by
  rw [euclideanProductHardyOp_def]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg (measurableSet_euclideanProductBall n x) fun y _ ↦ hf y)

end EuclideanProductHardy

/-! ### 2. Heisenberg Group Preliminaries and Higher-Dimensional Heisenberg Product Spaces -/

section HeisenbergPreliminaries

/-- Under the paper's opposite symplectic sign convention
$(x \circ y)_{2n+1} = x_{2n+1} + y_{2n+1} + 2 \sum_{j=1}^n (y_j x_{n+j} - x_j y_{n+j})$
(`main.tex:89`), obtained by conjugating `HeisenbergGroupN d` via `HeisenbergGroupN.swapXY`,
the left-invariant vector fields $X_j = \partial_{x_j} + 2 x_{n+j} \partial_{x_{2n+1}}$ and
$X_{n+j} = \partial_{x_{n+j}} - 2 x_j \partial_{x_{2n+1}}$ (`main.tex:94-96`) correspond to
`HeisenbergGroupN.leftFieldY` and `HeisenbergGroupN.leftFieldX`, whose commutator is
$[X_j, X_{n+j}] = -4 X_{2n+1}$ (`main.tex:101`). -/
theorem leftFieldY_leftFieldX_sub_leftFieldX_leftFieldY {d : ℕ} (j k : Fin d)
    {f : HeisenbergGroupN d → ℝ} {η : HeisenbergGroupN d}
    (hf : ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η)) :
    HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldX k f) η -
      HeisenbergGroupN.leftFieldX k (HeisenbergGroupN.leftFieldY j f) η =
      if j = k then -4 * HeisenbergGroupN.centralDeriv f η else 0 := by
  have h := HeisenbergGroupN.leftFieldX_leftFieldY_sub_leftFieldY_leftFieldX k j hf
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte] at h ⊢
    linarith
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte] at h ⊢
    linarith

/-- **Open Korányi ball volume scaling on $\mathbb{H}^d$ (`main.tex:136`)**:
for every $x \in \mathbb{H}^d$ and $r \ge 0$,
$|B(x, r)| = |B(0, r)| = \Omega_Q r^Q$ where $Q = 2d + 2$ and $\Omega_Q = |B(0, 1)|$. -/
theorem volume_ball_heisenbergGroupN (d : ℕ) (x : HeisenbergGroupN d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      HeisenbergGroupN.unitKoranyiBallVol d * ENNReal.ofReal (r ^ (2 * d + 2)) := by
  rw [HeisenbergGroupN.volume_ball_eq_closedBall x hr, HeisenbergGroupN.volume_closedBall_eq x hr]

/-- Real-valued open Korányi ball volume scaling on $\mathbb{H}^d$ (`main.tex:136`). -/
theorem volume_real_ball_heisenbergGroupN (d : ℕ) (x : HeisenbergGroupN d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      (HeisenbergGroupN.unitKoranyiBallVol d).toReal * r ^ (2 * d + 2) := by
  rw [Measure.real, volume_ball_heisenbergGroupN d x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

/-- **Product of Heisenberg groups** $\mathbb{H}^{n_1} \times \mathbb{H}^{n_2} \times \cdots \times
\mathbb{H}^{n_m}$, represented as the dependent Pi type
`(i : Fin m) → HeisenbergGroupN (n i)` equipped with the product Haar measure `volume`. -/
abbrev HeisenbergProduct {m : ℕ} (n : Fin m → ℕ) : Type :=
  ∀ i : Fin m, HeisenbergGroupN (n i)

/-- Sigma-finiteness of the product Haar measure `volume` on `HeisenbergProduct n`. -/
local instance instSigmaFiniteVolumeHeisenbergProduct {m : ℕ} (n : Fin m → ℕ) :
    SigmaFinite (volume : Measure (HeisenbergProduct n)) :=
  Measure.pi.sigmaFinite _

/-- The homogeneous dimension $Q_i = 2 n_i + 2$ of the $i$-th Heisenberg factor $\mathbb{H}^{n_i}$
as a natural number. -/
abbrev homDimNatAt {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : ℕ :=
  2 * n i + 2

/-- The homogeneous dimension $Q_i = 2 n_i + 2$ of the $i$-th Heisenberg factor $\mathbb{H}^{n_i}$
as a real number. -/
def homDimAt {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : ℝ :=
  2 * (n i : ℝ) + 2

theorem homDimAt_def {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    homDimAt n i = 2 * (n i : ℝ) + 2 := by rfl

@[simp, grind =]
theorem homDimAt_eq_natCast {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    homDimAt n i = (homDimNatAt n i : ℝ) := by
  simp [homDimAt_def, homDimNatAt]

theorem homDimAt_pos {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : 0 < homDimAt n i := by
  rw [homDimAt_def]; positivity

/-- The product of open Korányi balls $\prod_{i=1}^m B(1, |x_i|_h) \subseteq
\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m}$. -/
noncomputable def heisenbergProductBall {m : ℕ} (n : Fin m → ℕ) (x : HeisenbergProduct n) :
    Set (HeisenbergProduct n) :=
  Set.pi Set.univ fun i ↦
    Metric.ball (1 : HeisenbergGroupN (n i)) (HeisenbergGroupN.koranyiNorm (x i))

theorem heisenbergProductBall_def {m : ℕ} (n : Fin m → ℕ) (x : HeisenbergProduct n) :
    heisenbergProductBall n x =
      Set.pi Set.univ fun i ↦
        Metric.ball (1 : HeisenbergGroupN (n i)) (HeisenbergGroupN.koranyiNorm (x i)) := by rfl

@[simp, grind =]
theorem mem_heisenbergProductBall_iff {m : ℕ} {n : Fin m → ℕ} {x y : HeisenbergProduct n} :
    y ∈ heisenbergProductBall n x ↔
      ∀ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) < HeisenbergGroupN.koranyiNorm (x i) := by
  simp [heisenbergProductBall_def]

theorem measurableSet_heisenbergProductBall {m : ℕ} (n : Fin m → ℕ) (x : HeisenbergProduct n) :
    MeasurableSet (heisenbergProductBall n x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_ball

/-- The product of open unit Korányi balls $\prod_{i=1}^m B(1, 1) \subseteq
\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m}$. -/
noncomputable def heisenbergUnitProductBall {m : ℕ} (n : Fin m → ℕ) :
    Set (HeisenbergProduct n) :=
  Set.pi Set.univ fun i ↦ Metric.ball (1 : HeisenbergGroupN (n i)) 1

theorem heisenbergUnitProductBall_def {m : ℕ} (n : Fin m → ℕ) :
    heisenbergUnitProductBall n =
      Set.pi Set.univ fun i ↦ Metric.ball (1 : HeisenbergGroupN (n i)) 1 := by rfl

@[simp, grind =]
theorem mem_heisenbergUnitProductBall_iff {m : ℕ} {n : Fin m → ℕ} {z : HeisenbergProduct n} :
    z ∈ heisenbergUnitProductBall n ↔ ∀ i : Fin m, HeisenbergGroupN.koranyiNorm (z i) < 1 := by
  simp [heisenbergUnitProductBall_def]

theorem measurableSet_heisenbergUnitProductBall {m : ℕ} (n : Fin m → ℕ) :
    MeasurableSet (heisenbergUnitProductBall n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_ball

/-- Volume of `heisenbergProductBall n x` in the product Haar measure on `HeisenbergProduct n`. -/
theorem volume_heisenbergProductBall {m : ℕ} (n : Fin m → ℕ) (x : HeisenbergProduct n) :
    volume (heisenbergProductBall n x) =
      ∏ i : Fin m, (HeisenbergGroupN.unitKoranyiBallVol (n i) *
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (x i) ^ (2 * n i + 2))) := by
  rw [heisenbergProductBall_def, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact volume_ball_heisenbergGroupN (n i) 1 (HeisenbergGroupN.koranyiNorm_nonneg (x i))

/-- Volume of `heisenbergUnitProductBall n` in the product Haar measure on `HeisenbergProduct n`. -/
theorem volume_heisenbergUnitProductBall {m : ℕ} (n : Fin m → ℕ) :
    volume (heisenbergUnitProductBall n) =
      ∏ i : Fin m, HeisenbergGroupN.unitKoranyiBallVol (n i) := by
  rw [heisenbergUnitProductBall_def, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa using volume_ball_heisenbergGroupN (n i) 1 zero_le_one

theorem volume_heisenbergProductBall_lt_top {m : ℕ} (n : Fin m → ℕ) (x : HeisenbergProduct n) :
    volume (heisenbergProductBall n x) < ∞ := by
  rw [volume_heisenbergProductBall]
  exact ENNReal.prod_lt_top fun i _ ↦
    ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i)) ENNReal.ofReal_lt_top

/-- Coordinatewise parabolic dilation $(\delta_{t_1} x_1, \dots, \delta_{t_m} x_m)$ on
`HeisenbergProduct n`. -/
def productDilation {m : ℕ} {n : Fin m → ℕ} (t : Fin m → ℝ) (x : HeisenbergProduct n) :
    HeisenbergProduct n :=
  fun i ↦ HeisenbergGroupN.dilation (t i) (x i)

theorem productDilation_def {m : ℕ} {n : Fin m → ℕ} (t : Fin m → ℝ) (x : HeisenbergProduct n) :
    productDilation t x = fun i ↦ HeisenbergGroupN.dilation (t i) (x i) := by rfl

@[simp, grind =]
theorem productDilation_apply {m : ℕ} {n : Fin m → ℕ} (t : Fin m → ℝ)
    (x : HeisenbergProduct n) (i : Fin m) :
    productDilation t x i = HeisenbergGroupN.dilation (t i) (x i) := by rfl

@[simp, grind =]
theorem productDilation_one {m : ℕ} {n : Fin m → ℕ} (x : HeisenbergProduct n) :
    productDilation (fun _ ↦ 1) x = x := by
  ext i <;> simp [productDilation_apply]

theorem productDilation_productDilation {m : ℕ} {n : Fin m → ℕ}
    (t s : Fin m → ℝ) (x : HeisenbergProduct n) :
    productDilation t (productDilation s x) = productDilation (fun i ↦ t i * s i) x := by
  ext i <;> simp [productDilation_apply, HeisenbergGroupN.dilation_dilation]

theorem continuous_productDilation {m : ℕ} {n : Fin m → ℕ} (t : Fin m → ℝ) :
    Continuous (productDilation t : HeisenbergProduct n → HeisenbergProduct n) := by
  rw [show (productDilation t : HeisenbergProduct n → HeisenbergProduct n) =
      fun x i ↦ HeisenbergGroupN.dilation (t i) (x i) from rfl]
  refine continuous_pi fun i ↦ ?_
  exact HeisenbergGroupN.continuous_dilation_prod.comp
    (continuous_const.prodMk (continuous_apply i))

theorem measurable_productDilation {m : ℕ} {n : Fin m → ℕ} (t : Fin m → ℝ) :
    Measurable (productDilation t : HeisenbergProduct n → HeisenbergProduct n) :=
  (continuous_productDilation t).measurable

theorem continuous_productDilation_uncurry {m : ℕ} {n : Fin m → ℕ} :
    Continuous (fun p : (Fin m → ℝ) × HeisenbergProduct n ↦ productDilation p.1 p.2) := by
  rw [show (fun p : (Fin m → ℝ) × HeisenbergProduct n ↦ productDilation p.1 p.2) =
      fun p i ↦ HeisenbergGroupN.dilation (p.1 i) (p.2 i) from rfl]
  refine continuous_pi fun i ↦ ?_
  have hpair : Continuous (fun p : (Fin m → ℝ) × HeisenbergProduct n ↦ (p.1 i, p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact HeisenbergGroupN.continuous_dilation_prod.comp hpair

theorem measurable_productDilation_uncurry {m : ℕ} {n : Fin m → ℕ} :
    Measurable (fun p : (Fin m → ℝ) × HeisenbergProduct n ↦ productDilation p.1 p.2) :=
  continuous_productDilation_uncurry.measurable

/-- Coordinatewise dilation as a homeomorphism of `HeisenbergProduct n` when `∀ i, 0 < t i`. -/
noncomputable def productDilationHomeomorph {m : ℕ} {n : Fin m → ℕ}
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) : HeisenbergProduct n ≃ₜ HeisenbergProduct n where
  toFun := productDilation t
  invFun := productDilation (fun i ↦ (t i)⁻¹)
  left_inv x := by
    rw [productDilation_productDilation]
    have h1 : (fun i : Fin m ↦ (t i)⁻¹ * t i) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (ht i).ne'
    rw [h1, productDilation_one]
  right_inv x := by
    rw [productDilation_productDilation]
    have h1 : (fun i : Fin m ↦ t i * (t i)⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (ht i).ne'
    rw [h1, productDilation_one]
  continuous_toFun := continuous_productDilation t
  continuous_invFun := continuous_productDilation (fun i ↦ (t i)⁻¹)

@[simp, grind =]
theorem productDilationHomeomorph_apply {m : ℕ} {n : Fin m → ℕ}
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (x : HeisenbergProduct n) :
    productDilationHomeomorph t ht x = productDilation t x := by rfl

@[simp, grind =]
theorem productDilationHomeomorph_symm_apply {m : ℕ} {n : Fin m → ℕ}
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (x : HeisenbergProduct n) :
    (productDilationHomeomorph t ht).symm x = productDilation (fun i ↦ (t i)⁻¹) x := by rfl

/-- **Pushforward of product Haar measure under coordinatewise dilation**:
for $t_i > 0$, $\mathrm{map}(\delta_{t_1, \dots, t_m})(\mathrm{volume}) =
\left(\prod_{i=1}^m t_i^{-Q_i}\right) \mathrm{volume}$. -/
theorem map_productDilation_volume {m : ℕ} {n : Fin m → ℕ}
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    Measure.map (productDilation t) (volume : Measure (HeisenbergProduct n)) =
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) •
        (volume : Measure (HeisenbergProduct n)) := by
  let C : ℝ≥0∞ := ∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ht i) _)).ne'
  have hCtop : C ≠ ∞ := (ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top).ne
  have hpi : (volume : Measure (HeisenbergProduct n)) =
      C⁻¹ • Measure.map (productDilation t) (volume : Measure (HeisenbergProduct n)) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_productDilation t) (MeasurableSet.univ_pi hs),
      show productDilation t ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i ↦ HeisenbergGroupN.dilation (t i) ⁻¹' s i) by
        ext x; simp [productDilation_apply],
      MeasureTheory.volume_pi_pi]
    have hfac : ∀ i : Fin m,
        volume (HeisenbergGroupN.dilation (t i) ⁻¹' s i) =
          ENNReal.ofReal ((t i) ^ (-homDimAt n i)) * volume (s i) := fun i ↦ by
      have hm : Measurable (HeisenbergGroupN.dilation (t i) :
          HeisenbergGroupN (n i) → HeisenbergGroupN (n i)) :=
        HeisenbergGroupN.continuous_dilation_prod.measurable.comp
          (measurable_const.prodMk measurable_id)
      rw [← Measure.map_apply hm (hs i), HeisenbergGroupN.map_dilation_volume (ht i),
        smul_apply, smul_eq_mul, homDimAt_def]
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, ← mul_assoc,
      ENNReal.inv_mul_cancel hC0 hCtop, one_mul]
  calc Measure.map (productDilation t) (volume : Measure (HeisenbergProduct n))
      = (C * C⁻¹) • Measure.map (productDilation t) (volume : Measure (HeisenbergProduct n)) := by
        rw [ENNReal.mul_inv_cancel hC0 hCtop, one_smul]
    _ = C • (volume : Measure (HeisenbergProduct n)) := by
        rw [mul_smul, ← hpi]

/-- **Change of variables in the lower integral on `HeisenbergProduct n` under `productDilation`**:
$$\int_{\prod \mathbb{H}^{n_i}}^- f(\delta_{t_1} x_1, \dots, \delta_{t_m} x_m)\,dx =
  \left(\prod_{i=1}^m t_i^{-Q_i}\right) \int_{\prod \mathbb{H}^{n_i}}^- f(x)\,dx.$$ -/
theorem lintegral_comp_productDilation {m : ℕ} {n : Fin m → ℕ}
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (f : HeisenbergProduct n → ℝ≥0∞) :
    ∫⁻ x : HeisenbergProduct n, f (productDilation t x) =
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) *
        ∫⁻ x : HeisenbergProduct n, f x := by
  let e : HeisenbergProduct n ≃ᵐ HeisenbergProduct n :=
    (productDilationHomeomorph t ht).toMeasurableEquiv
  calc ∫⁻ x : HeisenbergProduct n, f (productDilation t x)
      = ∫⁻ x : HeisenbergProduct n, f x ∂Measure.map e volume := (lintegral_map_equiv f e).symm
    _ = ∫⁻ x : HeisenbergProduct n, f x
          ∂((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) • volume) := by
        rw [show (e : HeisenbergProduct n → HeisenbergProduct n) = productDilation t from rfl,
          map_productDilation_volume ht]
    _ = (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) *
          ∫⁻ x : HeisenbergProduct n, f x := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- **Change of variables in the Bochner integral on `HeisenbergProduct n` under
`productDilation`**. -/
theorem integral_comp_productDilation {m : ℕ} {n : Fin m → ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (f : HeisenbergProduct n → E) :
    ∫ x : HeisenbergProduct n, f (productDilation t x) =
      (∏ i : Fin m, (t i) ^ (-homDimAt n i)) • ∫ x : HeisenbergProduct n, f x := by
  let e : HeisenbergProduct n ≃ᵐ HeisenbergProduct n :=
    (productDilationHomeomorph t ht).toMeasurableEquiv
  have hprod : (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))).toReal =
      ∏ i : Fin m, (t i) ^ (-homDimAt n i) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (ht i).le _)
  calc ∫ x : HeisenbergProduct n, f (productDilation t x)
      = ∫ x : HeisenbergProduct n, f x ∂Measure.map e volume := (integral_map_equiv e f).symm
    _ = ∫ x : HeisenbergProduct n, f x
          ∂((∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) • volume) := by
        rw [show (e : HeisenbergProduct n → HeisenbergProduct n) = productDilation t from rfl,
          map_productDilation_volume ht]
    _ = (∏ i : Fin m, (t i) ^ (-homDimAt n i)) • ∫ x : HeisenbergProduct n, f x := by
        rw [integral_smul_measure, hprod]

/-- **Dilation scaling of `eLpNorm` on `HeisenbergProduct n`**:
for $t_i > 0$ and $p \in [0, \infty]$,
$$\|f \circ \delta_{t_1, \dots, t_m}\|_{L^p} =
  \left(\prod_{i=1}^m t_i^{-Q_i / p}\right) \|f\|_{L^p}.$$ -/
theorem eLpNorm_comp_productDilation {m : ℕ} {n : Fin m → ℕ}
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (f : HeisenbergProduct n → ε) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ f (productDilation t x)) p (volume : Measure (HeisenbergProduct n)) =
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) *
        eLpNorm f p (volume : Measure (HeisenbergProduct n)) := by
  let e : HeisenbergProduct n ≃ᵐ HeisenbergProduct n :=
    (productDilationHomeomorph t ht).toMeasurableEquiv
  have hmap := (e.measurableEmbedding.eLpNorm_map_measure (g := f)
    (μ := (volume : Measure (HeisenbergProduct n))) (p := p)).symm
  have hc0 : (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (ht i) _)).ne'
  calc eLpNorm (fun x ↦ f (productDilation t x)) p (volume : Measure (HeisenbergProduct n))
      = eLpNorm f p (Measure.map e (volume : Measure (HeisenbergProduct n))) := hmap
    _ = (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) ^ (1 / p).toReal *
          eLpNorm f p (volume : Measure (HeisenbergProduct n)) := by
        rw [show Measure.map e (volume : Measure (HeisenbergProduct n)) =
            Measure.map (productDilation t) volume from rfl,
          map_productDilation_volume ht, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
    _ = (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i * p⁻¹.toReal))) *
          eLpNorm f p (volume : Measure (HeisenbergProduct n)) := by
        congr 1
        rw [one_div, ← ENNReal.prod_rpow_of_nonneg ENNReal.toReal_nonneg]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (ht i) _),
          ← Real.rpow_mul (ht i).le]

end HeisenbergPreliminaries

/-! ### 3. Definition 2: The Hardy-Type Operator $\mathcal{P}_m$ on Product Heisenberg Spaces -/

section HeisenbergProductHardy

/-- **Definition 2 (`main.tex:147-153`, Eq. (2), extended-nonnegative form)**:
The Hardy-type operator $\mathcal{P}_m(f)(x)$ on the product Heisenberg group
$\mathbb{H}^{n_1} \times \mathbb{H}^{n_2} \times \cdots \times \mathbb{H}^{n_m}$ for
$f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$:
$$\mathcal{P}_m(f)(x) = \left(\prod_{i=1}^m \frac{1}{|B(0, |x_i|_h)|}\right)
  \int_{|y_1|_h < |x_1|_h} \cdots \int_{|y_m|_h < |x_m|_h} f(y_1, \dots, y_m)\,dy_1\cdots dy_m.$$ -/
noncomputable def eHeisenbergProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  (∏ i : Fin m,
      (volume (Metric.ball (1 : HeisenbergGroupN (n i))
        (HeisenbergGroupN.koranyiNorm (x i))))⁻¹) *
    ∫⁻ y in heisenbergProductBall n x, f y

theorem eHeisenbergProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eHeisenbergProductHardyOp f x =
      (∏ i : Fin m,
          (volume (Metric.ball (1 : HeisenbergGroupN (n i))
            (HeisenbergGroupN.koranyiNorm (x i))))⁻¹) *
        ∫⁻ y in heisenbergProductBall n x, f y := by rfl

@[simp, grind =]
theorem eHeisenbergProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ} (x : HeisenbergProduct n) :
    eHeisenbergProductHardyOp (0 : HeisenbergProduct n → ℝ≥0∞) x = 0 := by
  simp [eHeisenbergProductHardyOp_def]

theorem eHeisenbergProductHardyOp_mono {m : ℕ} {n : Fin m → ℕ}
    {f g : HeisenbergProduct n → ℝ≥0∞} (hfg : f ≤ g) (x : HeisenbergProduct n) :
    eHeisenbergProductHardyOp f x ≤ eHeisenbergProductHardyOp g x := by
  rw [eHeisenbergProductHardyOp_def, eHeisenbergProductHardyOp_def]
  exact mul_le_mul' le_rfl (lintegral_mono hfg)

/-- **Definition 2 (`main.tex:147-153`, Eq. (2), real-valued Bochner form)**:
The Hardy-type operator $\mathcal{P}_m(f)(x)$ on the product Heisenberg group
$\mathbb{H}^{n_1} \times \mathbb{H}^{n_2} \times \cdots \times \mathbb{H}^{n_m}$ for
$f : \prod_{i=1}^m \mathbb{H}^{n_i} \to \mathbb{R}$. -/
noncomputable def heisenbergProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) : ℝ :=
  (∏ i : Fin m,
      (volume.real (Metric.ball (1 : HeisenbergGroupN (n i))
        (HeisenbergGroupN.koranyiNorm (x i))))⁻¹) *
    ∫ y in heisenbergProductBall n x, f y

theorem heisenbergProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    heisenbergProductHardyOp f x =
      (∏ i : Fin m,
          (volume.real (Metric.ball (1 : HeisenbergGroupN (n i))
            (HeisenbergGroupN.koranyiNorm (x i))))⁻¹) *
        ∫ y in heisenbergProductBall n x, f y := by rfl

@[simp, grind =]
theorem heisenbergProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ} (x : HeisenbergProduct n) :
    heisenbergProductHardyOp (0 : HeisenbergProduct n → ℝ) x = 0 := by
  simp [heisenbergProductHardyOp_def]

theorem heisenbergProductHardyOp_nonneg {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ} (hf : ∀ y, 0 ≤ f y) (x : HeisenbergProduct n) :
    0 ≤ heisenbergProductHardyOp f x := by
  rw [heisenbergProductHardyOp_def]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg (measurableSet_heisenbergProductBall n x) fun y _ ↦ hf y)

/-- Compatibility between `heisenbergProductHardyOp` and `eHeisenbergProductHardyOp` on
nonnegative functions integrable on `heisenbergProductBall n x`. -/
theorem ofReal_heisenbergProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (x : HeisenbergProduct n)
    (hf_int : IntegrableOn f (heisenbergProductBall n x) volume) :
    ENNReal.ofReal (heisenbergProductHardyOp f x) =
      eHeisenbergProductHardyOp (fun y ↦ ENNReal.ofReal (f y)) x := by
  by_cases hx : ∀ i, x i ≠ 1
  · have hfac_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (volume.real (Metric.ball (1 : HeisenbergGroupN (n i))
          (HeisenbergGroupN.koranyiNorm (x i))))⁻¹ :=
      fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg
    rw [heisenbergProductHardyOp_def, eHeisenbergProductHardyOp_def,
      ENNReal.ofReal_mul (Finset.prod_nonneg hfac_nn),
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun y ↦ hf_nn y)]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg hfac_nn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 < HeisenbergGroupN.koranyiNorm (x i) :=
      HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i)
    have hvol_pos : 0 < volume (Metric.ball (1 : HeisenbergGroupN (n i))
        (HeisenbergGroupN.koranyiNorm (x i))) := by
      rw [volume_ball_heisenbergGroupN (n i) 1 hpos.le]
      exact ENNReal.mul_pos (HeisenbergGroupN.unitKoranyiBallVol_pos (n i)).ne'
        (ENNReal.ofReal_pos.mpr (pow_pos hpos _)).ne'
    have hvol_lt : volume (Metric.ball (1 : HeisenbergGroupN (n i))
        (HeisenbergGroupN.koranyiNorm (x i))) < ∞ := by
      rw [volume_ball_heisenbergGroupN (n i) 1 hpos.le]
      exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i))
        ENNReal.ofReal_lt_top
    rw [Measure.real, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne),
      ENNReal.ofReal_toReal hvol_lt.ne]
  · push Not at hx
    rcases hx with ⟨i, hxi⟩
    have hempty : heisenbergProductBall n x = ∅ := by
      ext y
      simp only [mem_heisenbergProductBall_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i, ?_⟩
      rw [hxi, HeisenbergGroupN.koranyiNorm_one, not_lt]
      exact HeisenbergGroupN.koranyiNorm_nonneg (y i)
    simp [heisenbergProductHardyOp_def, eHeisenbergProductHardyOp_def, hempty]

/-- **Unit-ball change of variables for $\mathcal{P}_m$ (`main.tex:236-238`, extended-nonnegative
form)**: when $|x_i|_h \neq 0$ for all $1 \le i \le m$,
$$\mathcal{P}_m(f)(x) = \left(\prod_{i=1}^m \frac{1}{\Omega_{Q_i}}\right)
  \int_{|z_1|_h < 1} \cdots \int_{|z_m|_h < 1}
    f(\delta_{|x_1|_h} z_1, \dots, \delta_{|x_m|_h} z_m)\,dz_1\cdots dz_m.$$ -/
theorem eHeisenbergProductHardyOp_eq_unitBall {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) {x : HeisenbergProduct n}
    (hx : ∀ i, x i ≠ 1) :
    eHeisenbergProductHardyOp f x =
      (∏ i : Fin m, (HeisenbergGroupN.unitKoranyiBallVol (n i))⁻¹) *
        ∫⁻ z in heisenbergUnitProductBall n,
          f (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (x i)) z) := by
  have hpos : ∀ i, 0 < HeisenbergGroupN.koranyiNorm (x i) :=
    fun i ↦ HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i)
  let t : Fin m → ℝ := fun i ↦ HeisenbergGroupN.koranyiNorm (x i)
  have hpre : productDilation t ⁻¹' heisenbergProductBall n x =
      heisenbergUnitProductBall n := by
    ext z
    simp only [mem_preimage, mem_heisenbergProductBall_iff, mem_heisenbergUnitProductBall_iff]
    refine forall_congr' fun i ↦ ?_
    change HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation (t i) (z i)) < t i ↔
      HeisenbergGroupN.koranyiNorm (z i) < 1
    rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos (hpos i),
      mul_lt_iff_lt_one_right (hpos i)]
  have hset : ∫⁻ z in heisenbergUnitProductBall n, f (productDilation t z) =
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) *
        ∫⁻ y in heisenbergProductBall n x, f y := by
    rw [← lintegral_indicator (measurableSet_heisenbergUnitProductBall n), ← hpre]
    have hind : (productDilation t ⁻¹' heisenbergProductBall n x).indicator
        (fun z ↦ f (productDilation t z)) =
        fun z ↦ (heisenbergProductBall n x).indicator f (productDilation t z) := by
      ext z
      by_cases hz : productDilation t z ∈ heisenbergProductBall n x <;>
        simp [Set.indicator, hz]
    rw [hind, lintegral_comp_productDilation hpos,
      lintegral_indicator (measurableSet_heisenbergProductBall n x)]
  rw [hset, ← mul_assoc, eHeisenbergProductHardyOp_def]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow_pos : 0 < (t i) ^ (2 * n i + 2) := pow_pos (hpos i) _
  have hpow_eq : ENNReal.ofReal ((t i) ^ (-homDimAt n i)) =
      (ENNReal.ofReal ((t i) ^ (2 * n i + 2)))⁻¹ := by
    rw [homDimAt_eq_natCast, homDimNatAt, Real.rpow_neg (hpos i).le, Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos hpow_pos]
  rw [volume_ball_heisenbergGroupN (n i) 1 (hpos i).le,
    ENNReal.mul_inv (Or.inl (HeisenbergGroupN.unitKoranyiBallVol_pos (n i)).ne')
      (Or.inl (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i)).ne),
    hpow_eq]

/-- **Unit-ball change of variables for $\mathcal{P}_m$ (`main.tex:236-238`, real-valued Bochner
form)**. -/
theorem heisenbergProductHardyOp_eq_unitBall {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) {x : HeisenbergProduct n}
    (hx : ∀ i, x i ≠ 1) :
    heisenbergProductHardyOp f x =
      (∏ i : Fin m, ((HeisenbergGroupN.unitKoranyiBallVol (n i)).toReal)⁻¹) *
        ∫ z in heisenbergUnitProductBall n,
          f (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (x i)) z) := by
  have hpos : ∀ i, 0 < HeisenbergGroupN.koranyiNorm (x i) :=
    fun i ↦ HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i)
  let t : Fin m → ℝ := fun i ↦ HeisenbergGroupN.koranyiNorm (x i)
  have hpre : productDilation t ⁻¹' heisenbergProductBall n x =
      heisenbergUnitProductBall n := by
    ext z
    simp only [mem_preimage, mem_heisenbergProductBall_iff, mem_heisenbergUnitProductBall_iff]
    refine forall_congr' fun i ↦ ?_
    change HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation (t i) (z i)) < t i ↔
      HeisenbergGroupN.koranyiNorm (z i) < 1
    rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos (hpos i),
      mul_lt_iff_lt_one_right (hpos i)]
  have hprod : (∏ i : Fin m, (t i) ^ (-homDimAt n i)) =
      ∏ i : Fin m, ((t i) ^ (2 * n i + 2))⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [homDimAt_eq_natCast, homDimNatAt, Real.rpow_neg (hpos i).le, Real.rpow_natCast]
  have hset : ∫ z in heisenbergUnitProductBall n, f (productDilation t z) =
      (∏ i : Fin m, ((t i) ^ (2 * n i + 2))⁻¹) *
        ∫ y in heisenbergProductBall n x, f y := by
    rw [← integral_indicator (measurableSet_heisenbergUnitProductBall n), ← hpre]
    have hind : (productDilation t ⁻¹' heisenbergProductBall n x).indicator
        (fun z ↦ f (productDilation t z)) =
        fun z ↦ (heisenbergProductBall n x).indicator f (productDilation t z) := by
      ext z
      by_cases hz : productDilation t z ∈ heisenbergProductBall n x <;>
        simp [Set.indicator, hz]
    rw [hind, integral_comp_productDilation hpos, hprod, smul_eq_mul,
      integral_indicator (measurableSet_heisenbergProductBall n x)]
  rw [hset, ← mul_assoc, heisenbergProductHardyOp_def]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [volume_real_ball_heisenbergGroupN (n i) 1 (hpos i).le, mul_inv]

end HeisenbergProductHardy

/-! ### 4. Definitions 3 & 4: Weighted Hardy and Weighted Cesàro Operators on $\mathbb{H}^n$ -/

section SingleHeisenbergWeightedOperators

/-- **Definition 3 (`main.tex:156-161`, extended-nonnegative form)**:
The $n$-dimensional weighted Hardy operator $\mathcal{H}_{hw}$ on $\mathbb{H}^n$ with weight
$w : [0, 1] \to [0, \infty]$:
$$\mathcal{H}_{hw}(f)(x) := \int_0^1 f(\delta_t x)\,w(t)\,dt, \quad x \in \mathbb{H}^n.$$ -/
noncomputable def eWeightedHardyHeisenbergOp {d : ℕ}
    (w : ℝ → ℝ≥0∞) (f : HeisenbergGroupN d → ℝ≥0∞) (x : HeisenbergGroupN d) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, f (HeisenbergGroupN.dilation t x) * w t

theorem eWeightedHardyHeisenbergOp_def {d : ℕ}
    (w : ℝ → ℝ≥0∞) (f : HeisenbergGroupN d → ℝ≥0∞) (x : HeisenbergGroupN d) :
    eWeightedHardyHeisenbergOp w f x =
      ∫⁻ t in Set.Icc (0 : ℝ) 1, f (HeisenbergGroupN.dilation t x) * w t := by rfl

@[simp, grind =]
theorem eWeightedHardyHeisenbergOp_zero {d : ℕ} (w : ℝ → ℝ≥0∞) (x : HeisenbergGroupN d) :
    eWeightedHardyHeisenbergOp w (0 : HeisenbergGroupN d → ℝ≥0∞) x = 0 := by
  simp [eWeightedHardyHeisenbergOp_def]

/-- **Definition 3 (`main.tex:156-161`, real-valued Bochner form)**:
The $n$-dimensional weighted Hardy operator $\mathcal{H}_{hw}$ on $\mathbb{H}^n$. -/
noncomputable def weightedHardyHeisenbergOp {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℝ) (x : HeisenbergGroupN d) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, f (HeisenbergGroupN.dilation t x) * w t

theorem weightedHardyHeisenbergOp_def {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℝ) (x : HeisenbergGroupN d) :
    weightedHardyHeisenbergOp w f x =
      ∫ t in Set.Icc (0 : ℝ) 1, f (HeisenbergGroupN.dilation t x) * w t := by rfl

@[simp, grind =]
theorem weightedHardyHeisenbergOp_zero {d : ℕ} (w : ℝ → ℝ) (x : HeisenbergGroupN d) :
    weightedHardyHeisenbergOp w (0 : HeisenbergGroupN d → ℝ) x = 0 := by
  simp [weightedHardyHeisenbergOp_def]

/-- **Definition 4 (`main.tex:162-172`, extended-nonnegative form)**:
The $n$-dimensional weighted Cesàro operator $\mathcal{H}^*_{hw}$ on $\mathbb{H}^n$:
$$\mathcal{H}^*_{hw}(f)(x) := \int_0^1 \frac{f(\delta_{1/t} x)}{t^Q}\,w(t)\,dt,
  \quad x \in \mathbb{H}^n,$$
where $Q = 2n + 2$ is the homogeneous dimension of $\mathbb{H}^n$. -/
noncomputable def eWeightedCesaroHeisenbergOp {d : ℕ}
    (w : ℝ → ℝ≥0∞) (f : HeisenbergGroupN d → ℝ≥0∞) (x : HeisenbergGroupN d) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1,
    f (HeisenbergGroupN.dilation t⁻¹ x) * ENNReal.ofReal (t ^ (-(2 * (d : ℝ) + 2))) * w t

theorem eWeightedCesaroHeisenbergOp_def {d : ℕ}
    (w : ℝ → ℝ≥0∞) (f : HeisenbergGroupN d → ℝ≥0∞) (x : HeisenbergGroupN d) :
    eWeightedCesaroHeisenbergOp w f x =
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        f (HeisenbergGroupN.dilation t⁻¹ x) *
          ENNReal.ofReal (t ^ (-(2 * (d : ℝ) + 2))) * w t := by rfl

@[simp, grind =]
theorem eWeightedCesaroHeisenbergOp_zero {d : ℕ} (w : ℝ → ℝ≥0∞) (x : HeisenbergGroupN d) :
    eWeightedCesaroHeisenbergOp w (0 : HeisenbergGroupN d → ℝ≥0∞) x = 0 := by
  simp [eWeightedCesaroHeisenbergOp_def]

/-- **Definition 4 (`main.tex:162-172`, real-valued Bochner form)**:
The $n$-dimensional weighted Cesàro operator $\mathcal{H}^*_{hw}$ on $\mathbb{H}^n$. -/
noncomputable def weightedCesaroHeisenbergOp {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℝ) (x : HeisenbergGroupN d) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    (f (HeisenbergGroupN.dilation t⁻¹ x) / t ^ (2 * d + 2)) * w t

theorem weightedCesaroHeisenbergOp_def {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℝ) (x : HeisenbergGroupN d) :
    weightedCesaroHeisenbergOp w f x =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (f (HeisenbergGroupN.dilation t⁻¹ x) / t ^ (2 * d + 2)) * w t := by rfl

@[simp, grind =]
theorem weightedCesaroHeisenbergOp_zero {d : ℕ} (w : ℝ → ℝ) (x : HeisenbergGroupN d) :
    weightedCesaroHeisenbergOp w (0 : HeisenbergGroupN d → ℝ) x = 0 := by
  simp [weightedCesaroHeisenbergOp_def]

/-- **Definition 4 (`main.tex:162-166`, complex-valued Bochner form)**:
The $n$-dimensional weighted Cesàro operator $\mathcal{H}^*_{hw}$ for a measurable complex-valued
function $f : \mathbb{H}^n \to \mathbb{C}$. -/
noncomputable def weightedCesaroHeisenbergComplexOp {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℂ) (x : HeisenbergGroupN d) : ℂ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    (f (HeisenbergGroupN.dilation t⁻¹ x) / (t : ℂ) ^ (2 * d + 2)) * (w t : ℂ)

theorem weightedCesaroHeisenbergComplexOp_def {d : ℕ}
    (w : ℝ → ℝ) (f : HeisenbergGroupN d → ℂ) (x : HeisenbergGroupN d) :
    weightedCesaroHeisenbergComplexOp w f x =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (f (HeisenbergGroupN.dilation t⁻¹ x) / (t : ℂ) ^ (2 * d + 2)) * (w t : ℂ) := by rfl

/-- **Duality identity between $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ (`main.tex:168-171`,
lower-integral form)**:
$$\int_{\mathbb{H}^d} f(x)\,(\mathcal{H}_{hw} g)(x)\,dx =
  \int_{\mathbb{H}^d} g(x)\,(\mathcal{H}^*_{hw} f)(x)\,dx.$$ -/
theorem lintegral_mul_eWeightedHardyHeisenbergOp_eq {d : ℕ}
    {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {f g : HeisenbergGroupN d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : HeisenbergGroupN d, f x * eWeightedHardyHeisenbergOp w g x =
      ∫⁻ x : HeisenbergGroupN d, g x * eWeightedCesaroHeisenbergOp w f x := by
  have h1 : ∀ x : HeisenbergGroupN d,
      f x * eWeightedHardyHeisenbergOp w g x =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, f x * (g (HeisenbergGroupN.dilation t x) * w t) := fun x ↦ by
    have hm : Measurable (fun t : ℝ ↦ g (HeisenbergGroupN.dilation t x) * w t) :=
      (hg.comp (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
        (measurable_id.prodMk measurable_const))).mul hw
    rw [eWeightedHardyHeisenbergOp_def, ← setLIntegral_congr Ioo_ae_eq_Icc,
      ← lintegral_const_mul (f x) hm]
  have h2 : ∀ x : HeisenbergGroupN d,
      g x * eWeightedCesaroHeisenbergOp w f x =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          g x * (f (HeisenbergGroupN.dilation t⁻¹ x) *
            ENNReal.ofReal (t ^ (-(2 * (d : ℝ) + 2))) * w t) := fun x ↦ by
    have hm : Measurable (fun t : ℝ ↦
        f (HeisenbergGroupN.dilation t⁻¹ x) *
          ENNReal.ofReal (t ^ (-(2 * (d : ℝ) + 2))) * w t) :=
      ((hf.comp (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
        (measurable_inv.prodMk measurable_const))).mul
        ((measurable_id.pow_const _).ennreal_ofReal)).mul hw
    rw [eWeightedCesaroHeisenbergOp_def, ← setLIntegral_congr Ioo_ae_eq_Icc,
      ← lintegral_const_mul (g x) hm]
  simp_rw [h1, h2]
  have hmL : Measurable (fun p : HeisenbergGroupN d × ℝ ↦
      f p.1 * (g (HeisenbergGroupN.dilation p.2 p.1) * w p.2)) :=
    (hf.comp measurable_fst).mul
      ((hg.comp (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
        (measurable_snd.prodMk measurable_fst))).mul (hw.comp measurable_snd))
  have hmR : Measurable (fun p : HeisenbergGroupN d × ℝ ↦
      g p.1 * (f (HeisenbergGroupN.dilation p.2⁻¹ p.1) *
        ENNReal.ofReal (p.2 ^ (-(2 * (d : ℝ) + 2))) * w p.2)) :=
    (hg.comp measurable_fst).mul
      (((hf.comp (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
        (measurable_snd.inv.prodMk measurable_fst))).mul
        ((measurable_snd.pow_const _).ennreal_ofReal)).mul (hw.comp measurable_snd))
  conv_lhs => rw [lintegral_lintegral_swap hmL.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hmR.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have hsub := HeisenbergGroupN.lintegral_comp_dilation ht0
    (fun y : HeisenbergGroupN d ↦ f (HeisenbergGroupN.dilation t⁻¹ y) * (g y * w t))
  have hcongr : (fun x : HeisenbergGroupN d ↦
      f (HeisenbergGroupN.dilation t⁻¹ (HeisenbergGroupN.dilation t x)) *
        (g (HeisenbergGroupN.dilation t x) * w t)) =
      fun x ↦ f x * (g (HeisenbergGroupN.dilation t x) * w t) := by
    ext x
    rw [HeisenbergGroupN.dilation_dilation, inv_mul_cancel₀ ht0.ne',
      HeisenbergGroupN.dilation_one]
  rw [hcongr] at hsub
  have hm_x : Measurable (fun x : HeisenbergGroupN d ↦
      f (HeisenbergGroupN.dilation t⁻¹ x) * (g x * w t)) :=
    (hf.comp (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
      (measurable_const.prodMk measurable_id))).mul (hg.mul measurable_const)
  rw [hsub, ← lintegral_const_mul (ENNReal.ofReal (t ^ (-(2 * (d : ℝ) + 2)))) hm_x]
  refine lintegral_congr fun x ↦ ?_
  ring

end SingleHeisenbergWeightedOperators

/-! ### 5. Definitions 5 & 6: Product Weighted Hardy and Cesàro Operators -/

section ProductHeisenbergWeightedOperators

/-- The closed $m$-dimensional unit cube $[0, 1]^m \subseteq \mathbb{R}^m$. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

theorem unitCube_def (m : ℕ) :
    unitCube m = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {m : ℕ} {t : Fin m → ℝ} :
    t ∈ unitCube m ↔ ∀ i : Fin m, 0 ≤ t i ∧ t i ≤ 1 := by
  rw [unitCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The open $m$-dimensional unit cube $(0, 1)^m \subseteq \mathbb{R}^m$. -/
def openUnitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1

theorem openUnitCube_def (m : ℕ) :
    openUnitCube m = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_openUnitCube_iff {m : ℕ} {t : Fin m → ℝ} :
    t ∈ openUnitCube m ↔ ∀ i : Fin m, 0 < t i ∧ t i < 1 := by
  rw [openUnitCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Ioo]

theorem measurableSet_openUnitCube (m : ℕ) : MeasurableSet (openUnitCube m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- `openUnitCube m` and `unitCube m` are almost-everywhere equal under Lebesgue measure on
`Fin m → ℝ`. -/
theorem openUnitCube_ae_eq_unitCube (m : ℕ) :
    openUnitCube m =ᵐ[volume] unitCube m :=
  Measure.pi_Ioo_ae_eq_pi_Icc

/-- **Definition 5 (`main.tex:174-180`, extended-nonnegative form)**:
The weighted Hardy operator $\mathcal{P}_{\varphi,m}$ in product space on Heisenberg groups:
$$\mathcal{P}_{\varphi,m}(f)(x) = \int_0^1 \cdots \int_0^1
  f(\delta_{t_1} x_1, \dots, \delta_{t_m} x_m)\,\varphi(t_1, \dots, t_m)\,dt_1\cdots dt_m.$$ -/
noncomputable def eWeightedProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  ∫⁻ t in unitCube m, f (productDilation t x) * φ t

theorem eWeightedProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductHardyOp φ f x =
      ∫⁻ t in unitCube m, f (productDilation t x) * φ t := by rfl

@[simp, grind =]
theorem eWeightedProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductHardyOp φ (0 : HeisenbergProduct n → ℝ≥0∞) x = 0 := by
  simp [eWeightedProductHardyOp_def]

theorem eWeightedProductHardyOp_mono {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) {f g : HeisenbergProduct n → ℝ≥0∞} (hfg : f ≤ g)
    (x : HeisenbergProduct n) :
    eWeightedProductHardyOp φ f x ≤ eWeightedProductHardyOp φ g x := by
  rw [eWeightedProductHardyOp_def, eWeightedProductHardyOp_def]
  exact lintegral_mono fun t ↦ mul_le_mul' (hfg _) le_rfl

theorem eWeightedProductHardyOp_eq_openUnitCube {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductHardyOp φ f x =
      ∫⁻ t in openUnitCube m, f (productDilation t x) * φ t := by
  rw [eWeightedProductHardyOp_def, ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m)]

/-- **Definition 5 (`main.tex:174-180`, real-valued Bochner form)**:
The weighted Hardy operator $\mathcal{P}_{\varphi,m}$ in product space on Heisenberg groups. -/
noncomputable def weightedProductHardyOp {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) : ℝ :=
  ∫ t in unitCube m, f (productDilation t x) * φ t

theorem weightedProductHardyOp_def {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    weightedProductHardyOp φ f x =
      ∫ t in unitCube m, f (productDilation t x) * φ t := by rfl

@[simp, grind =]
theorem weightedProductHardyOp_zero {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (x : HeisenbergProduct n) :
    weightedProductHardyOp φ (0 : HeisenbergProduct n → ℝ) x = 0 := by
  simp [weightedProductHardyOp_def]

theorem weightedProductHardyOp_eq_openUnitCube {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    weightedProductHardyOp φ f x =
      ∫ t in openUnitCube m, f (productDilation t x) * φ t := by
  rw [weightedProductHardyOp_def, ← setIntegral_congr_set (openUnitCube_ae_eq_unitCube m)]

/-- **Definition 6 (`main.tex:181-187`, extended-nonnegative form)**:
The weighted Cesàro operator $\mathcal{P}^*_{\varphi,m}$ in product space on Heisenberg groups:
$$\mathcal{P}^*_{\varphi,m}(f)(x) = \int_0^1 \cdots \int_0^1
  \frac{f(\delta_{t_1^{-1}} x_1, \dots, \delta_{t_m^{-1}} x_m)\,\varphi(t_1, \dots, t_m)}
    {t_1^{Q_1} \cdots t_m^{Q_m}}\,dt_1\cdots dt_m.$$ -/
noncomputable def eWeightedProductCesaroOp {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  ∫⁻ t in unitCube m,
    f (productDilation (fun i ↦ (t i)⁻¹) x) *
      (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t

theorem eWeightedProductCesaroOp_def {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductCesaroOp φ f x =
      ∫⁻ t in unitCube m,
        f (productDilation (fun i ↦ (t i)⁻¹) x) *
          (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t := by rfl

@[simp, grind =]
theorem eWeightedProductCesaroOp_zero {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductCesaroOp φ (0 : HeisenbergProduct n → ℝ≥0∞) x = 0 := by
  simp [eWeightedProductCesaroOp_def]

theorem eWeightedProductCesaroOp_mono {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) {f g : HeisenbergProduct n → ℝ≥0∞} (hfg : f ≤ g)
    (x : HeisenbergProduct n) :
    eWeightedProductCesaroOp φ f x ≤ eWeightedProductCesaroOp φ g x := by
  rw [eWeightedProductCesaroOp_def, eWeightedProductCesaroOp_def]
  exact lintegral_mono fun t ↦ mul_le_mul' (mul_le_mul' (hfg _) le_rfl) le_rfl

theorem eWeightedProductCesaroOp_eq_openUnitCube {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ≥0∞) (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eWeightedProductCesaroOp φ f x =
      ∫⁻ t in openUnitCube m,
        f (productDilation (fun i ↦ (t i)⁻¹) x) *
          (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t := by
  rw [eWeightedProductCesaroOp_def, ← setLIntegral_congr (openUnitCube_ae_eq_unitCube m)]

/-- **Definition 6 (`main.tex:181-187`, real-valued Bochner form)**:
The weighted Cesàro operator $\mathcal{P}^*_{\varphi,m}$ in product space on Heisenberg groups. -/
noncomputable def weightedProductCesaroOp {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) : ℝ :=
  ∫ t in unitCube m,
    (f (productDilation (fun i ↦ (t i)⁻¹) x) / ∏ i : Fin m, (t i) ^ (2 * n i + 2)) * φ t

theorem weightedProductCesaroOp_def {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    weightedProductCesaroOp φ f x =
      ∫ t in unitCube m,
        (f (productDilation (fun i ↦ (t i)⁻¹) x) / ∏ i : Fin m, (t i) ^ (2 * n i + 2)) * φ t := by
  rfl

@[simp, grind =]
theorem weightedProductCesaroOp_zero {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (x : HeisenbergProduct n) :
    weightedProductCesaroOp φ (0 : HeisenbergProduct n → ℝ) x = 0 := by
  simp [weightedProductCesaroOp_def]

theorem weightedProductCesaroOp_eq_openUnitCube {m : ℕ} {n : Fin m → ℕ}
    (φ : (Fin m → ℝ) → ℝ) (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    weightedProductCesaroOp φ f x =
      ∫ t in openUnitCube m,
        (f (productDilation (fun i ↦ (t i)⁻¹) x) / ∏ i : Fin m, (t i) ^ (2 * n i + 2)) * φ t := by
  rw [weightedProductCesaroOp_def, ← setIntegral_congr_set (openUnitCube_ae_eq_unitCube m)]

/-- **Product duality identity between $\mathcal{P}_{\varphi,m}$ and $\mathcal{P}^*_{\varphi,m}$**:
$$\int_{\prod \mathbb{H}^{n_i}} f(x)\,(\mathcal{P}_{\varphi,m} g)(x)\,dx =
  \int_{\prod \mathbb{H}^{n_i}} g(x)\,(\mathcal{P}^*_{\varphi,m} f)(x)\,dx.$$ -/
theorem lintegral_mul_eWeightedProductHardyOp_eq {m : ℕ} {n : Fin m → ℕ}
    {φ : (Fin m → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {f g : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : HeisenbergProduct n, f x * eWeightedProductHardyOp φ g x =
      ∫⁻ x : HeisenbergProduct n, g x * eWeightedProductCesaroOp φ f x := by
  have hinv_meas : Measurable (fun t : Fin m → ℝ ↦ fun i : Fin m ↦ (t i)⁻¹) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).inv
  have hjac_meas : Measurable (fun t : Fin m → ℝ ↦
      ∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) :=
    Finset.measurable_prod _ fun i _ ↦
      ((measurable_pi_apply i).pow_const _).ennreal_ofReal
  have h1 : ∀ x : HeisenbergProduct n,
      f x * eWeightedProductHardyOp φ g x =
        ∫⁻ t in openUnitCube m, f x * (g (productDilation t x) * φ t) := fun x ↦ by
    have hm : Measurable (fun t : Fin m → ℝ ↦ g (productDilation t x) * φ t) :=
      (hg.comp (measurable_productDilation_uncurry.comp
        (measurable_id.prodMk measurable_const))).mul hφ
    rw [eWeightedProductHardyOp_eq_openUnitCube, ← lintegral_const_mul (f x) hm]
  have h2 : ∀ x : HeisenbergProduct n,
      g x * eWeightedProductCesaroOp φ f x =
        ∫⁻ t in openUnitCube m,
          g x * (f (productDilation (fun i ↦ (t i)⁻¹) x) *
            (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) := fun x ↦ by
    have hm : Measurable (fun t : Fin m → ℝ ↦
        f (productDilation (fun i ↦ (t i)⁻¹) x) *
          (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) * φ t) :=
      ((hf.comp (measurable_productDilation_uncurry.comp
        (hinv_meas.prodMk measurable_const))).mul hjac_meas).mul hφ
    rw [eWeightedProductCesaroOp_eq_openUnitCube, ← lintegral_const_mul (g x) hm]
  simp_rw [h1, h2]
  have hmL : Measurable (fun p : HeisenbergProduct n × (Fin m → ℝ) ↦
      f p.1 * (g (productDilation p.2 p.1) * φ p.2)) :=
    (hf.comp measurable_fst).mul
      ((hg.comp (measurable_productDilation_uncurry.comp
        (measurable_snd.prodMk measurable_fst))).mul (hφ.comp measurable_snd))
  have hmR : Measurable (fun p : HeisenbergProduct n × (Fin m → ℝ) ↦
      g p.1 * (f (productDilation (fun i ↦ (p.2 i)⁻¹) p.1) *
        (∏ i : Fin m, ENNReal.ofReal ((p.2 i) ^ (-homDimAt n i))) * φ p.2)) :=
    (hg.comp measurable_fst).mul
      (((hf.comp (measurable_productDilation_uncurry.comp
        ((hinv_meas.comp measurable_snd).prodMk measurable_fst))).mul
        (hjac_meas.comp measurable_snd)).mul (hφ.comp measurable_snd))
  conv_lhs => rw [lintegral_lintegral_swap hmL.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hmR.aemeasurable]
  refine setLIntegral_congr_fun (measurableSet_openUnitCube m) fun t ht ↦ ?_
  have ht_pos : ∀ i : Fin m, 0 < t i := fun i ↦ (mem_openUnitCube_iff.mp ht i).1
  have hsub := lintegral_comp_productDilation ht_pos
    (fun y : HeisenbergProduct n ↦
      f (productDilation (fun i ↦ (t i)⁻¹) y) * (g y * φ t))
  have hcongr : (fun x : HeisenbergProduct n ↦
      f (productDilation (fun i ↦ (t i)⁻¹) (productDilation t x)) *
        (g (productDilation t x) * φ t)) =
      fun x ↦ f x * (g (productDilation t x) * φ t) := by
    ext x
    rw [productDilation_productDilation]
    have h1 : (fun i : Fin m ↦ (t i)⁻¹ * t i) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (ht_pos i).ne'
    rw [h1, productDilation_one]
  rw [hcongr] at hsub
  have hm_x : Measurable (fun x : HeisenbergProduct n ↦
      f (productDilation (fun i ↦ (t i)⁻¹) x) * (g x * φ t)) :=
    (hf.comp (measurable_productDilation _)).mul (hg.mul measurable_const)
  rw [hsub, ← lintegral_const_mul
    (∏ i : Fin m, ENNReal.ofReal ((t i) ^ (-homDimAt n i))) hm_x]
  refine lintegral_congr fun x ↦ ?_
  ring

end ProductHeisenbergWeightedOperators

end Papers.arxiv_2305_08679

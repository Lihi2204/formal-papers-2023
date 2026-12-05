module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevhen Zolotavkin, Yurii Baryshev, Vitalii
   Lukichov, Jannik Mähn, Stefan Köpsell, "Improving unlinkability in C-ITS: a methodology for
   optimal obfuscation", arXiv:2301.04130 (v1), https://arxiv.org/abs/2301.04130, DOI:
   https://doi.org/10.6084/m9.figshare.21830418. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2301_04130.OptimalAllocation

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Operational C-ITS Obfuscation Algorithm (`Algorithm 1`)

Formalizes Section 5 (`Algorithm 1`) of Zolotavkin, Baryshev, Lukichov,
Mähn, and Köpsell (`arXiv:2301.04130v1`), establishing:
- exact operational formalization of `Algorithm 1` (`\label{algo_obfsc}`: `signPM`,
  `obfuscateStepLambdaRose`, `obfuscateStepLambdaBlue`, `obfuscateStepSample`,
  `obfuscateTrajectory`) together with the repaired $\mathcal{B}$-branch variant
  (`obfuscateStepSampleRepaired`, `obfuscateTrajectoryRepaired`);
- exact geometric correspondence to the two-point optimal observable states
  (`obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed`, `optObsPoint1_ne_optObsPoint2`);
- probabilistic soundness under independent uniform draws on $[0, 1]^2$ with respect to the
  canonical `ProbabilityTheory.unitUniformMeasure` (`obfuscateStepSample_law_eq`,
  `obfuscateStepSampleRepaired_map_eq`, `obfuscateStepSampleRepaired_law_eq`,
  `obfuscateStepSampleRepaired_achieves_optimal`) and full $N - 1$-step trajectory independence,
  expected squared-error distortion of the repaired CAM output, and multi-step unlinkability
  optimality (`obfuscateTrajectoryRepaired_achieves_optimal`, `algo1_repaired_end_to_end_optimal`).

## Main declarations

- `signPM`, `obfuscateStepLambdaRose`, `obfuscateStepLambdaBlue`,
  `obfuscateStepSample`, `obfuscateStepSampleRepaired`,
  `obfuscateTrajectory`, `obfuscateTrajectoryRepaired`,
  `obfuscateStepIndex`, `obfuscateStepLabel`
- `algo1Literal_blue_branch_swap_counterexample`,
  `obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed`, `optObsPoint1_ne_optObsPoint2`,
  `obfuscateStepSample_law_eq`, `obfuscateStepSampleRepaired_map_eq`,
  `obfuscateStepSampleRepaired_law_eq`, `obfuscateStepSampleRepaired_achieves_optimal`,
  `obfuscateTrajectoryRepaired_achieves_optimal`, `algo1_repaired_end_to_end_optimal`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`, Section 5):
- `Algorithm 1` (`\label{algo_obfsc}`, lines 604–621): `signPM`, `obfuscateStepLambdaRose`,
  `obfuscateStepLambdaBlue`, `obfuscateStepSample`, `obfuscateStepSampleRepaired`,
  `obfuscateTrajectory`, `obfuscateTrajectoryRepaired`,
  `algo1Literal_blue_branch_swap_counterexample`,
  `obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed`, `optObsPoint1_ne_optObsPoint2`,
  `obfuscateStepSample_law_eq`, `obfuscateStepSampleRepaired_map_eq`,
  `obfuscateStepSampleRepaired_law_eq`, `obfuscateStepSampleRepaired_achieves_optimal`,
  `obfuscateTrajectoryRepaired_achieves_optimal`, `algo1_repaired_end_to_end_optimal`.

## Formalization notes

- Section 5 (`Algorithm 1`, lines 613–616): in the `else` ($r_1 > \varphi$,
  $\mathcal{B}$) branch, concatenating $(\check{y}^{(i)}, \hat{y}^{(i)})$ with
  $\Lambda_{\mathcal{B}} = 0.5 + (0.5 - \nu_i)\,\mathrm{sign}_{\pm}(P_{1,\mathcal{B}} - r_2)$
  swaps $\mathbf{y}_1^{(i)}$ and $\mathbf{y}_2^{(i)}$, emitting $\mathbf{y}_1^{(i)}$ with
  conditional probability $1 - P_{1,\mathcal{B}}$ rather than $P_{1,\mathcal{B}}$ as required by
  Eq. `eqn:cor_concl` (`algo1Literal_blue_branch_swap_counterexample`, repaired in
  `obfuscateStepSampleRepaired` by using $1 - \Lambda_{\mathcal{B}}$ in
  $\mathrm{concat}(\check{y}^{(i)}, \hat{y}^{(i)})$).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### Operational Obfuscation Algorithm (`Algorithm 1`) -/

section ObfuscationAlgorithm

/-- Symmetric sign function $\mathrm{sign}_{\pm}(x) \in \{+1, -1\}$ appearing in
Algorithm 1 (`\label{algo_obfsc}`, `Main.tex:613`). -/
def signPM (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

lemma signPM_def (x : ℝ) : signPM x = if 0 ≤ x then 1 else -1 := by
  unfold signPM; rfl

/-- Interpolation parameter $\Lambda_{\mathcal{R}} = 0.5 + (0.5 - \nu_i)\,\mathrm{sign}_{\pm}
(P_{1,\mathcal{R}} - r_2)$ for the $\mathcal{R}$ (`rose`) arrival order in Algorithm 1. -/
def obfuscateStepLambdaRose (φ ν r₂ : ℝ) : ℝ :=
  1 / 2 + (1 / 2 - ν) * signPM (optTransRose φ ν - r₂)

lemma obfuscateStepLambdaRose_def (φ ν r₂ : ℝ) :
    obfuscateStepLambdaRose φ ν r₂ =
      1 / 2 + (1 / 2 - ν) * signPM (optTransRose φ ν - r₂) := by
  unfold obfuscateStepLambdaRose; rfl

/-- Interpolation parameter $\Lambda_{\mathcal{B}} = 0.5 + (0.5 - \nu_i)\,\mathrm{sign}_{\pm}
(P_{1,\mathcal{B}} - r_2)$ for the $\mathcal{B}$ (`blue`) arrival order in Algorithm 1. -/
def obfuscateStepLambdaBlue (φ ν r₂ : ℝ) : ℝ :=
  1 / 2 + (1 / 2 - ν) * signPM (optTransBlue φ ν - r₂)

lemma obfuscateStepLambdaBlue_def (φ ν r₂ : ℝ) :
    obfuscateStepLambdaBlue φ ν r₂ =
      1 / 2 + (1 / 2 - ν) * signPM (optTransBlue φ ν - r₂) := by
  unfold obfuscateStepLambdaBlue; rfl

/-- Literal single time-step body of Algorithm 1 (`\label{algo_obfsc}`, `Main.tex:613-617`) as
written in the source preprint. Note that in the `else` ($r_1 > \varphi$) branch, concatenating
$(\check{y}^{(i)}, \hat{y}^{(i)})$ with $\Lambda_{\mathcal{B}}$ swaps $\mathbf{y}_1^{(i)}$ and
$\mathbf{y}_2^{(i)}$ (see `algo1Literal_blue_branch_swap_counterexample` and
`obfuscateStepSampleRepaired`). -/
def obfuscateStepSample {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) : (E × E) × ℝ :=
  let ν := stepNuOfKappa φ κ
  let hStep := binEntropyBits ν
  let lam := if r₁ ≤ φ then obfuscateStepLambdaRose φ ν r₂ else obfuscateStepLambdaBlue φ ν r₂
  let yhat := xA + lam • (xB - xA)
  let ycheck := xB + lam • (xA - xB)
  let yStep := if r₁ ≤ φ then (yhat, ycheck) else (ycheck, yhat)
  (yStep, hStep)

lemma obfuscateStepSample_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) :
    obfuscateStepSample xA xB φ κ r₁ r₂ =
      let ν := stepNuOfKappa φ κ
      let hStep := binEntropyBits ν
      let lam := if r₁ ≤ φ then obfuscateStepLambdaRose φ ν r₂ else obfuscateStepLambdaBlue φ ν r₂
      let yhat := xA + lam • (xB - xA)
      let ycheck := xB + lam • (xA - xB)
      let yStep := if r₁ ≤ φ then (yhat, ycheck) else (ycheck, yhat)
      (yStep, hStep) := by
  unfold obfuscateStepSample; rfl

/-- Repaired single time-step body of Algorithm 1, replacing
$\Lambda_{\mathcal{B}}$ by $1 - \Lambda_{\mathcal{B}}$ in $\mathrm{concat}(\check{y}^{(i)},
\hat{y}^{(i)})$ so that $r_2 \le P_{1,\mathcal{B}}$ emits $\mathbf{y}_1^{(i)}$ in agreement
with Eq. `(eqn:cor_concl)`. -/
def obfuscateStepSampleRepaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) : (E × E) × ℝ :=
  let ν := stepNuOfKappa φ κ
  let hStep := binEntropyBits ν
  let lam :=
    if r₁ ≤ φ then obfuscateStepLambdaRose φ ν r₂ else 1 - obfuscateStepLambdaBlue φ ν r₂
  let yhat := xA + lam • (xB - xA)
  let ycheck := xB + lam • (xA - xB)
  let yStep := if r₁ ≤ φ then (yhat, ycheck) else (ycheck, yhat)
  (yStep, hStep)

lemma obfuscateStepSampleRepaired_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) :
    obfuscateStepSampleRepaired xA xB φ κ r₁ r₂ =
      let ν := stepNuOfKappa φ κ
      let hStep := binEntropyBits ν
      let lam :=
        if r₁ ≤ φ then obfuscateStepLambdaRose φ ν r₂ else 1 - obfuscateStepLambdaBlue φ ν r₂
      let yhat := xA + lam • (xB - xA)
      let ycheck := xB + lam • (xA - xB)
      let yStep := if r₁ ≤ φ then (yhat, ycheck) else (ycheck, yhat)
      (yStep, hStep) := by
  unfold obfuscateStepSampleRepaired; rfl

/-- Full trajectory execution of Algorithm 1 (`\label{algo_obfsc}`, `Main.tex:604-621`) over
$N - 1$ steps, returning the sequence of obfuscated CAM pairs
$(\mathbf{Y}_i)_{i \in \mathrm{Fin}(N-1)}$ and the cumulative unlinkability indicator
$\mathcal{H}_{\mathrm{r}} = \sum_i \mathcal{H}_{\mathrm{r}, i}$ in bits. -/
def obfuscateTrajectory {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ) :
    (Fin (N - 1) → E × E) × ℝ :=
  let steps := fun i : Fin (N - 1) ↦
    obfuscateStepSample
      (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
      (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
      φ (κ i) (r₁ i) (r₂ i)
  (fun i ↦ (steps i).1, ∑ i : Fin (N - 1), (steps i).2)

lemma obfuscateTrajectory_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ) :
    obfuscateTrajectory xA xB φ κ r₁ r₂ =
      let steps := fun i : Fin (N - 1) ↦
        obfuscateStepSample
          (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
          (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
          φ (κ i) (r₁ i) (r₂ i)
      (fun i ↦ (steps i).1, ∑ i : Fin (N - 1), (steps i).2) := by
  unfold obfuscateTrajectory; rfl

/-- Repaired full trajectory execution of Algorithm 1 (`\label{algo_obfsc}`, `Main.tex:604-621`)
over $N - 1$ steps using `obfuscateStepSampleRepaired`, returning the sequence of obfuscated CAM
pairs $(\mathbf{Y}_i)_{i \in \mathrm{Fin}(N-1)}$ and the cumulative unlinkability indicator
$\mathcal{H}_{\mathrm{r}} = \sum_i \mathcal{H}_{\mathrm{r}, i}$ in bits. -/
def obfuscateTrajectoryRepaired {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ) :
    (Fin (N - 1) → E × E) × ℝ :=
  let steps := fun i : Fin (N - 1) ↦
    obfuscateStepSampleRepaired
      (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
      (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
      φ (κ i) (r₁ i) (r₂ i)
  (fun i ↦ (steps i).1, ∑ i : Fin (N - 1), (steps i).2)

lemma obfuscateTrajectoryRepaired_def {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ)
    (r₁ r₂ : Fin (N - 1) → ℝ) :
    obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂ =
      let steps := fun i : Fin (N - 1) ↦
        obfuscateStepSampleRepaired
          (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
          (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
          φ (κ i) (r₁ i) (r₂ i)
      (fun i ↦ (steps i).1, ∑ i : Fin (N - 1), (steps i).2) := by
  unfold obfuscateTrajectoryRepaired; rfl

lemma obfuscateStepSample_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) :
    (obfuscateStepSample xA xB φ κ r₁ r₂).2 = stepMaxminEntropyBitsOfKappa φ κ := by
  rw [stepMaxminEntropyBitsOfKappa_def]
  unfold obfuscateStepSample
  rfl

lemma obfuscateStepSampleRepaired_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : E) (φ κ r₁ r₂ : ℝ) :
    (obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).2 = stepMaxminEntropyBitsOfKappa φ κ := by
  rw [stepMaxminEntropyBitsOfKappa_def]
  unfold obfuscateStepSampleRepaired
  rfl

lemma obfuscateTrajectory_fst {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    (obfuscateTrajectory xA xB φ κ r₁ r₂).1 i =
      (obfuscateStepSample
        (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
        (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
        φ (κ i) (r₁ i) (r₂ i)).1 := by
  unfold obfuscateTrajectory; rfl

lemma obfuscateTrajectory_snd {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ) :
    (obfuscateTrajectory xA xB φ κ r₁ r₂).2 =
      ∑ i : Fin (N - 1), stepMaxminEntropyBitsOfKappa φ (κ i) := by
  unfold obfuscateTrajectory; simp [obfuscateStepSample_snd]

lemma obfuscateTrajectoryRepaired_fst {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ)
    (r₁ r₂ : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).1 i =
      (obfuscateStepSampleRepaired
        (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
        (xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
        φ (κ i) (r₁ i) (r₂ i)).1 := by
  unfold obfuscateTrajectoryRepaired; rfl

lemma obfuscateTrajectoryRepaired_snd {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (xA xB : Fin N → E) (φ : ℝ) (κ : Fin (N - 1) → ℝ)
    (r₁ r₂ : Fin (N - 1) → ℝ) :
    (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 =
      ∑ i : Fin (N - 1), stepMaxminEntropyBitsOfKappa φ (κ i) := by
  unfold obfuscateTrajectoryRepaired; simp [obfuscateStepSampleRepaired_snd]

/-- Discrete indicator index $j(r_1, r_2) \in \mathrm{Fin}\, 2$ selecting $\mathbf{y}_1^{(i)}$
($0$) vs $\mathbf{y}_2^{(i)}$ ($1$) in Algorithm 1. -/
def obfuscateStepIndex (φ ν r₁ r₂ : ℝ) : Fin 2 :=
  if r₁ ≤ φ then (if r₂ ≤ optTransRose φ ν then 0 else 1)
  else (if r₂ ≤ optTransBlue φ ν then 0 else 1)

lemma obfuscateStepIndex_def (φ ν r₁ r₂ : ℝ) :
    obfuscateStepIndex φ ν r₁ r₂ =
      if r₁ ≤ φ then (if r₂ ≤ optTransRose φ ν then 0 else 1)
      else (if r₂ ≤ optTransBlue φ ν then 0 else 1) := by
  unfold obfuscateStepIndex; rfl

/-- Discrete origin label $\ell(r_1) \in \mathbb{L}$ (`rose` iff $r_1 \le \varphi$) sampled in
Algorithm 1. -/
def obfuscateStepLabel (φ r₁ : ℝ) : OriginLabel :=
  if r₁ ≤ φ then .rose else .blue

lemma obfuscateStepLabel_def (φ r₁ : ℝ) :
    obfuscateStepLabel φ r₁ = if r₁ ≤ φ then .rose else .blue := by
  unfold obfuscateStepLabel; rfl

/-- **Counterexample to literal $\mathcal{B}$-branch concatenation in Algorithm 1 (`algo_obfsc`)**:
for $x^A = 0, x^B = 1 \in \mathbb{R}$, $\varphi = 1/4$, $\kappa = 7/16$ ($\nu = 1/8$,
$P_{1,\mathcal{B}} = 35/36$), and $(r_1, r_2) = (1/2, 1/2)$ (so $r_1 > \varphi$ and
$r_2 \le P_{1,\mathcal{B}}$), the literal pseudocode `obfuscateStepSample` emits
$(1/8, 7/8) = \mathbf{y}_2^{(i)}$ instead of $(7/8, 1/8) = \mathbf{y}_1^{(i)}$. -/
theorem algo1Literal_blue_branch_swap_counterexample :
    let ν := stepNuOfKappa (1 / 4) (7 / 16)
    (1 / 4 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) ≤ optTransBlue (1 / 4) ν ∧
    (obfuscateStepSample (0 : ℝ) 1 (1 / 4) (7 / 16) (1 / 2) (1 / 2)).1 ≠
      optTwoPointEmbed ((0 : ℝ), 1) ν 0 := by
  have hsq : Real.sqrt (1 / 4 - 7 / 16 / 4) = 3 / 8 := by
    rw [show (1 / 4 - 7 / 16 / 4 : ℝ) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hν : stepNuOfKappa (1 / 4) (7 / 16) = 1 / 8 := by
    rw [stepNuOfKappa_def, hsq]
    norm_num
  have hpb : optTransBlue (1 / 4) (1 / 8) = 35 / 36 := by
    rw [optTransBlue_def, optMixingAlpha_def]
    norm_num
  refine ⟨by norm_num, by rw [hν, hpb]; norm_num, ?_⟩
  simp only [hν, obfuscateStepSample, obfuscateStepLambdaBlue, signPM, hpb]
  norm_num [optObsPoint1_def, segmentObsState_def, labelledState_rose, labelledState_blue]

/-- Distinctness of the two canonical observable states $\mathbf{y}_1^{(i)} \neq
\mathbf{y}_2^{(i)}$ whenever $x^A \neq x^B$ and $\nu \neq 1/2$. -/
lemma optObsPoint1_ne_optObsPoint2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xA xB : E} (hne : xA ≠ xB) {ν : ℝ} (hν : ν ≠ 1 / 2) :
    optObsPoint1 (xA, xB) ν ≠ optObsPoint2 (xA, xB) ν := by
  intro heq
  have hfst : (optObsPoint1 (xA, xB) ν).1 = (optObsPoint2 (xA, xB) ν).1 := congrArg Prod.fst heq
  rw [optObsPoint1_def, optObsPoint2_def, segmentObsState_fst, segmentObsState_fst] at hfst
  have hzero : (2 * ν - 1) • (xA - xB) = 0 := by
    calc (2 * ν - 1) • (xA - xB)
        = ((1 - (1 - ν)) • xA + (1 - ν) • xB) - ((1 - ν) • xA + ν • xB) := by module
      _ = 0 := sub_eq_zero.mpr hfst
  rcases smul_eq_zero.mp hzero with hcoeff | hvec
  · exact hν (by linarith)
  · exact hne (sub_eq_zero.mp hvec)

/-- **Exact geometric correspondence between repaired Algorithm 1 (`algo_obfsc`) and Corollary
`cor:lmbd_02`**: for every realization $(r_1, r_2) \in \mathbb{R}^2$, the output vector
$\mathbf{Y}_i$ produced by `obfuscateStepSampleRepaired` coincides with
`optTwoPointEmbed (xA, xB) ν (obfuscateStepIndex φ ν r₁ r₂)`. -/
theorem obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (xA xB : E) (φ κ r₁ r₂ : ℝ) :
    let ν := stepNuOfKappa φ κ
    (obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).1 =
      optTwoPointEmbed (xA, xB) ν (obfuscateStepIndex φ ν r₁ r₂) := by
  intro ν
  dsimp only [obfuscateStepSampleRepaired, obfuscateStepIndex, obfuscateStepLambdaRose,
    obfuscateStepLambdaBlue, signPM]
  by_cases hr1 : r₁ ≤ φ
  · simp only [hr1, ↓reduceIte]
    by_cases hr2 : r₂ ≤ optTransRose φ ν
    · have hsub : 0 ≤ optTransRose φ (stepNuOfKappa φ κ) - r₂ := sub_nonneg.mpr hr2
      simp only [hr2, hsub, ↓reduceIte]
      change (xA + (1 / 2 + (1 / 2 - ν) * 1) • (xB - xA),
        xB + (1 / 2 + (1 / 2 - ν) * 1) • (xA - xB)) = optTwoPointEmbed (xA, xB) ν 0
      have hlam : 1 / 2 + (1 / 2 - ν) * 1 = 1 - ν := by ring
      rw [hlam]
      ext <;> simp [optObsPoint1_def, segmentObsState_fst, segmentObsState_snd] <;> module
    · have hsub : ¬0 ≤ optTransRose φ (stepNuOfKappa φ κ) - r₂ :=
        not_le.mpr (sub_neg.mpr (lt_of_not_ge hr2))
      simp only [hr2, hsub, ↓reduceIte]
      change (xA + (1 / 2 + (1 / 2 - ν) * (-1)) • (xB - xA),
        xB + (1 / 2 + (1 / 2 - ν) * (-1)) • (xA - xB)) = optTwoPointEmbed (xA, xB) ν 1
      have hlam : 1 / 2 + (1 / 2 - ν) * (-1) = ν := by ring
      rw [hlam]
      ext <;> simp [optObsPoint2_def, segmentObsState_fst, segmentObsState_snd] <;> module
  · simp only [hr1, ↓reduceIte]
    by_cases hr2 : r₂ ≤ optTransBlue φ ν
    · have hsub : 0 ≤ optTransBlue φ (stepNuOfKappa φ κ) - r₂ := sub_nonneg.mpr hr2
      simp only [hr2, hsub, ↓reduceIte]
      change (xB + (1 - (1 / 2 + (1 / 2 - ν) * 1)) • (xA - xB),
        xA + (1 - (1 / 2 + (1 / 2 - ν) * 1)) • (xB - xA)) = optTwoPointEmbed (xA, xB) ν 0
      have hlam : 1 - (1 / 2 + (1 / 2 - ν) * 1) = ν := by ring
      rw [hlam]
      ext <;> simp [optObsPoint1_def, segmentObsState_fst, segmentObsState_snd] <;> module
    · have hsub : ¬0 ≤ optTransBlue φ (stepNuOfKappa φ κ) - r₂ :=
        not_le.mpr (sub_neg.mpr (lt_of_not_ge hr2))
      simp only [hr2, hsub, ↓reduceIte]
      change (xB + (1 - (1 / 2 + (1 / 2 - ν) * (-1))) • (xA - xB),
        xA + (1 - (1 / 2 + (1 / 2 - ν) * (-1))) • (xB - xA)) = optTwoPointEmbed (xA, xB) ν 1
      have hlam : 1 - (1 / 2 + (1 / 2 - ν) * (-1)) = 1 - ν := by ring
      rw [hlam]
      ext <;> simp [optObsPoint2_def, segmentObsState_fst, segmentObsState_snd] <;> module

private lemma unitUniformMeasure_real_Ioi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniformMeasure.real (Ioi p) = 1 - p := by
  have hcompl : Ioi p = (Iic p)ᶜ := compl_Iic.symm
  have huniv : unitUniformMeasure.real univ = 1 := by simp [Measure.real]
  rw [hcompl, measureReal_compl (measurableSet_Iic : MeasurableSet (Iic p)),
    huniv, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hp0, hp1⟩]

private lemma measurable_obfuscateStepLabel (φ : ℝ) :
    Measurable (obfuscateStepLabel φ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma measurable_obfuscateStepIndex (φ ν : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ obfuscateStepIndex φ ν p.1 p.2 :=
  Measurable.ite (measurableSet_Iic.preimage measurable_fst)
    (Measurable.ite (measurableSet_Iic.preimage measurable_snd) measurable_const measurable_const)
    (Measurable.ite (measurableSet_Iic.preimage measurable_snd) measurable_const measurable_const)

private lemma measurable_obfuscateStepLabel_index (φ ν : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2) :=
  ((measurable_obfuscateStepLabel φ).comp measurable_fst).prodMk
    (measurable_obfuscateStepIndex φ ν)

/-- **Discrete sampling law of Algorithm 1 (`algo_obfsc`)**: under independent uniform draws
$(r_1, r_2) \sim \mathrm{Uniform}([0, 1]) \otimes \mathrm{Uniform}([0, 1])$ given by
`ProbabilityTheory.unitUniformMeasure`, the joint distribution of the discrete sampling rule
`(obfuscateStepLabel φ r₁, obfuscateStepIndex φ ν r₁ r₂)` matches the optimal two-point HMM
distribution from Corollary `cor:lmbd_02` (`optTwoPointEmit`). This lifts directly to the actual
repaired CAM output `(obfuscateStepSampleRepaired ...).1` in `obfuscateStepSampleRepaired_map_eq`
and `obfuscateStepSampleRepaired_law_eq` (whereas literal `obfuscateStepSample` swaps the two
points on the $\mathcal{B}$-branch; see `algo1Literal_blue_branch_swap_counterexample`). -/
theorem obfuscateStepSample_law_eq {E : Type*} [DecidableEq E] {x : E × E} (hne : x.1 ≠ x.2)
    {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ)
    (ℓ : OriginLabel) (j : Fin 2) :
    let P := unitUniformMeasure.prod unitUniformMeasure
    (P.map fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)).real
      {(ℓ, j)} =
      jointLabelObsReal (fun _ : Unit ↦ x) φ (PMF.pure ()) (optTwoPointEmit x φ ν) ℓ j := by
  intro P
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hmeas : Measurable
      (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) :=
    measurable_obfuscateStepLabel_index φ ν
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton (ℓ, j))]
  cases ℓ <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hpre : (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) ⁻¹'
        {(.rose, 0)} = Iic φ ×ˢ Iic (optTransRose φ ν) := by
      ext ⟨r1, r2⟩
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, obfuscateStepLabel,
        obfuscateStepIndex, mem_prod, mem_Iic]
      split_ifs <;> simp_all
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hφ0.le, hφ1⟩,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc
        ⟨optTransRose_nonneg hφ0 hφ_half hν0 hνφ, optTransRose_le_one hφ0 hφ_half hν0 hνφ⟩,
      ← pureObsRoseReal_eq_jointLabelObsReal, pureObsRoseReal_def,
      optTwoPointEmit_rose_zero x hφ0 hφ_half hν0 hνφ]
    ring
  · have hpre : (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) ⁻¹'
        {(.rose, 1)} = Iic φ ×ˢ Ioi (optTransRose φ ν) := by
      ext ⟨r1, r2⟩
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, obfuscateStepLabel,
        obfuscateStepIndex, mem_prod, mem_Iic, mem_Ioi]
      split_ifs <;> simp_all
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hφ0.le, hφ1⟩,
      unitUniformMeasure_real_Ioi (optTransRose_nonneg hφ0 hφ_half hν0 hνφ)
        (optTransRose_le_one hφ0 hφ_half hν0 hνφ),
      ← pureObsRoseReal_eq_jointLabelObsReal, pureObsRoseReal_def,
      optTwoPointEmit_rose_one x hφ0 hφ_half hν0 hνφ]
    ring
  · have hpre : (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) ⁻¹'
        {(.blue, 0)} = Ioi φ ×ˢ Iic (optTransBlue φ ν) := by
      ext ⟨r1, r2⟩
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, obfuscateStepLabel,
        obfuscateStepIndex, mem_prod, mem_Iic, mem_Ioi]
      split_ifs <;> simp_all
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      unitUniformMeasure_real_Ioi hφ0.le hφ1,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc
        ⟨optTransBlue_nonneg hφ_half hνφ, optTransBlue_le_one hφ_half hν0 hνφ⟩,
      ← pureObsBlueReal_eq_jointLabelObsReal, pureObsBlueReal_def,
      optTwoPointEmit_blue_zero hne hφ_half hν0 hνφ]
    ring
  · have hpre : (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) ⁻¹'
        {(.blue, 1)} = Ioi φ ×ˢ Ioi (optTransBlue φ ν) := by
      ext ⟨r1, r2⟩
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, obfuscateStepLabel,
        obfuscateStepIndex, mem_prod, mem_Ioi]
      split_ifs <;> simp_all
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      unitUniformMeasure_real_Ioi hφ0.le hφ1,
      unitUniformMeasure_real_Ioi (optTransBlue_nonneg hφ_half hνφ)
        (optTransBlue_le_one hφ_half hν0 hνφ),
      ← pureObsBlueReal_eq_jointLabelObsReal, pureObsBlueReal_def,
      optTwoPointEmit_blue_one hne hφ_half hν0 hνφ]
    ring

private lemma obfuscateStepLabel_index_map_eq {E : Type*} [DecidableEq E] {x : E × E}
    (hne : x.1 ≠ x.2) {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2)
    (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    let P := unitUniformMeasure.prod unitUniformMeasure
    P.map (fun p : ℝ × ℝ ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)) =
      (jointStepPMF (fun _ : Unit ↦ x) hφ0.le (hφ_half.trans (by norm_num))
        (PMF.pure ()) (optTwoPointEmit x φ ν)).toMeasure.map
        (fun z ↦ (z.2.1, z.2.2)) := by
  intro P
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  let f : ℝ × ℝ → OriginLabel × Fin 2 :=
    fun p ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)
  let proj : Unit × OriginLabel × Fin 2 → OriginLabel × Fin 2 := fun z ↦ (z.2.1, z.2.2)
  have hf_meas : Measurable f := measurable_obfuscateStepLabel_index φ ν
  have hproj_meas : Measurable proj := measurable_snd.fst.prodMk measurable_snd.snd
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure
      ((jointStepPMF (fun _ : Unit ↦ x) hφ0.le hφ1 (PMF.pure ())
        (optTwoPointEmit x φ ν)).toMeasure.map proj) :=
    ⟨by rw [Measure.map_apply hproj_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine MeasureTheory.Measure.ext_of_singleton fun q ↦ ?_
  rcases q with ⟨ℓ, j⟩
  have hreal :
      (P.map f).real {(ℓ, j)} =
        ((jointStepPMF (fun _ : Unit ↦ x) hφ0.le hφ1 (PMF.pure ())
          (optTwoPointEmit x φ ν)).toMeasure.map proj).real {(ℓ, j)} := by
    rw [obfuscateStepSample_law_eq hne hφ0 hφ_half hν0 hνφ ℓ j,
      ← jointStepPMF_labelObs_real (fun _ : Unit ↦ x) hφ0.le hφ1 (PMF.pure ())
        (optTwoPointEmit x φ ν) ℓ j]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- **Unconditional pushforward output law of repaired Algorithm 1 (`algo_obfsc`)**: for all
$\kappa \in [0, 1]$ (including the midpoint case $\nu = 1/2$), the joint pushforward distribution
of `(obfuscateStepLabel φ r₁, (obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).1)` under
`unitUniformMeasure.prod unitUniformMeasure` equals the `optTwoPointEmbed` pushforward of the
optimal two-point HMM distribution `jointStepPMF ... (optTwoPointEmit ...)`. -/
theorem obfuscateStepSampleRepaired_map_eq {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {xA xB : E} (hne : xA ≠ xB) {φ κ : ℝ} (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (_hκ1 : κ ≤ 1) :
    let ν := stepNuOfKappa φ κ
    let P := unitUniformMeasure.prod unitUniformMeasure
    P.map (fun p : ℝ × ℝ ↦
        (obfuscateStepLabel φ p.1, (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1)) =
      (jointStepPMF (fun _ : Unit ↦ (xA, xB)) hφ0.le (hφ_half.trans (by norm_num))
        (PMF.pure ()) (optTwoPointEmit (xA, xB) φ ν)).toMeasure.map
        (fun z ↦ (z.2.1, optTwoPointEmbed (xA, xB) ν z.2.2)) := by
  intro ν P
  let f : ℝ × ℝ → OriginLabel × Fin 2 :=
    fun p ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)
  let g : OriginLabel × Fin 2 → OriginLabel × (E × E) :=
    fun q ↦ (q.1, optTwoPointEmbed (xA, xB) ν q.2)
  let proj : Unit × OriginLabel × Fin 2 → OriginLabel × Fin 2 := fun z ↦ (z.2.1, z.2.2)
  have hcomp :
      (fun p : ℝ × ℝ ↦
        (obfuscateStepLabel φ p.1, (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1)) =
      g ∘ f := by
    ext p : 1
    simp only [Function.comp_apply, f, g,
      obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed xA xB φ κ p.1 p.2]
    rfl
  have hf_meas : Measurable f := measurable_obfuscateStepLabel_index φ ν
  have hg_meas : Measurable g := measurable_of_countable g
  have hproj_meas : Measurable proj := measurable_snd.fst.prodMk measurable_snd.snd
  rw [hcomp, ← Measure.map_map hg_meas hf_meas,
    obfuscateStepLabel_index_map_eq (x := (xA, xB)) hne hφ0 hφ_half
      (stepNuOfKappa_nonneg hφ0.le hκ0) (stepNuOfKappa_le_phi φ κ),
    Measure.map_map hg_meas hproj_meas]
  rfl

/-- **Continuous singleton output law of repaired Algorithm 1 (`algo_obfsc`)**: when the two
canonical observable points $\mathbf{y}_1^{(i)} \neq \mathbf{y}_2^{(i)}$ are distinct (e.g.,
whenever $x^A \neq x^B$ and $\nu_i \neq 1/2$, see `optObsPoint1_ne_optObsPoint2`), the joint
distribution of the origin label $\ell_i$ and repaired continuous CAM output vector $\mathbf{Y}_i$
under independent uniform draws on $[0, 1]^2$ coincides with `optTwoPointEmit` on
`optTwoPointEmbed`. -/
theorem obfuscateStepSampleRepaired_law_eq {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {xA xB : E} (hne : xA ≠ xB) {φ κ : ℝ} (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (_hκ1 : κ ≤ 1)
    (hpts : optObsPoint1 (xA, xB) (stepNuOfKappa φ κ) ≠
      optObsPoint2 (xA, xB) (stepNuOfKappa φ κ))
    (ℓ : OriginLabel) (j : Fin 2) :
    let ν := stepNuOfKappa φ κ
    let P := unitUniformMeasure.prod unitUniformMeasure
    (P.map fun p : ℝ × ℝ ↦
        (obfuscateStepLabel φ p.1, (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1)).real
      {(ℓ, optTwoPointEmbed (xA, xB) ν j)} =
      jointLabelObsReal (fun _ : Unit ↦ (xA, xB)) φ (PMF.pure ())
        (optTwoPointEmit (xA, xB) φ ν) ℓ j := by
  intro ν P
  let f : ℝ × ℝ → OriginLabel × Fin 2 :=
    fun p ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)
  let g : OriginLabel × Fin 2 → OriginLabel × (E × E) :=
    fun q ↦ (q.1, optTwoPointEmbed (xA, xB) ν q.2)
  have hcomp :
      (fun p : ℝ × ℝ ↦
        (obfuscateStepLabel φ p.1, (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1)) =
      g ∘ f := by
    ext p : 1
    simp only [Function.comp_apply, f, g,
      obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed xA xB φ κ p.1 p.2]
    rfl
  have hginj : Function.Injective g := by
    rintro ⟨ℓ₁, j₁⟩ ⟨ℓ₂, j₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hj⟩
    congr 1
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, optTwoPointEmbed_zero, optTwoPointEmbed_one] at hj
      exact absurd hj hpts
    · simp only [Fin.zero_eta, Fin.mk_one, optTwoPointEmbed_zero, optTwoPointEmbed_one] at hj
      exact absurd hj.symm hpts
    · rfl
  have hf_meas : Measurable f := measurable_obfuscateStepLabel_index φ ν
  have hg_meas : Measurable g := measurable_of_countable g
  rw [hcomp, Measure.real, Measure.map_apply (hg_meas.comp hf_meas)
    (measurableSet_singleton (g (ℓ, j)))]
  have hpre : (g ∘ f) ⁻¹' {g (ℓ, j)} = f ⁻¹' {(ℓ, j)} := by
    ext p
    simp [Function.comp_apply, hginj.eq_iff]
  rw [hpre, ← Measure.map_apply hf_meas (measurableSet_singleton (ℓ, j)), ← Measure.real_def]
  exact obfuscateStepSample_law_eq hne hφ0 hφ_half (stepNuOfKappa_nonneg hφ0.le hκ0)
    (stepNuOfKappa_le_phi φ κ) ℓ j

private lemma obfuscateStepSampleRepaired_integral_sqErrorDist {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {xA xB : E} (hne : xA ≠ xB)
    {φ κ : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (_hκ1 : κ ≤ 1) :
    let ν := stepNuOfKappa φ κ
    let P := unitUniformMeasure.prod unitUniformMeasure
    (∫ p : ℝ × ℝ,
      sqErrorDist (labelledState (obfuscateStepLabel φ p.1) (xA, xB))
        (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1 ∂P) =
      sqErrorDist (labelledState .rose (xA, xB)) (labelledState .blue (xA, xB)) *
        (ν * (1 - ν)) := by
  classical
  intro ν P
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hν0 : 0 ≤ ν := stepNuOfKappa_nonneg hφ0.le hκ0
  have hνφ : ν ≤ φ := stepNuOfKappa_le_phi φ κ
  let f : ℝ × ℝ → OriginLabel × Fin 2 :=
    fun p ↦ (obfuscateStepLabel φ p.1, obfuscateStepIndex φ ν p.1 p.2)
  let c : OriginLabel × Fin 2 → ℝ :=
    fun q ↦ sqErrorDist (labelledState q.1 (xA, xB)) (optTwoPointEmbed (xA, xB) ν q.2)
  have hfun :
      (fun p : ℝ × ℝ ↦
        sqErrorDist (labelledState (obfuscateStepLabel φ p.1) (xA, xB))
          (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1) =
      fun p ↦ c (f p) := by
    ext p
    simp only [c, f, obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed xA xB φ κ p.1 p.2]
    rfl
  have hf_meas : Measurable f := measurable_obfuscateStepLabel_index φ ν
  have hc_meas : Measurable c := measurable_of_countable c
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [hfun, ← MeasureTheory.integral_map hf_meas.aemeasurable hc_meas.aestronglyMeasurable,
    MeasureTheory.integral_fintype (f := c) (μ := P.map f) (Integrable.of_finite)]
  rw [Fintype.sum_prod_type_right]
  have hsum :
      (∑ j : Fin 2, ∑ ℓ : OriginLabel, (P.map f).real {(ℓ, j)} • c (ℓ, j)) =
        expectedStepDistortion (fun u j ↦ sqErrorDist u (optTwoPointEmbed (xA, xB) ν j))
          (xA, xB) φ (optTwoPointEmit (xA, xB) φ ν) := by
    rw [expectedStepDistortion_eq_joint _ (xA, xB) hφ0.le hφ1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_eq_add .rose .blue (by decide) (fun ℓ ↦ by cases ℓ <;> simp)]
    simp only [smul_eq_mul, c]
    rw [obfuscateStepSample_law_eq (x := (xA, xB)) hne hφ0 hφ_half hν0 hνφ .rose j,
      obfuscateStepSample_law_eq (x := (xA, xB)) hne hφ0 hφ_half hν0 hνφ .blue j,
      ← pureObsRoseReal_eq_jointLabelObsReal, ← pureObsBlueReal_eq_jointLabelObsReal]
  rw [hsum]
  exact optTwoPoint_expectedDistortion hne hφ0 hφ_half hν0 hνφ

/-- **End-to-end single-step optimality of repaired Algorithm 1 (`algo_obfsc`)**: when
$x^A \neq x^B$, $\varphi \in (0, 1/2]$, and $\kappa \in [0, 1]$ sets
$\nu = \mathrm{stepNuOfKappa}(\varphi, \kappa)$, under independent uniform draws
$(r_1, r_2) \sim \mathrm{Uniform}([0, 1]) \otimes \mathrm{Uniform}([0, 1])$:
1. the repaired CAM vector `(obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).1` coincides pointwise
   with `optTwoPointEmbed (xA, xB) ν (obfuscateStepIndex φ ν r₁ r₂)`;
2. the expected squared-error distortion of the actual repaired output
   `(obfuscateStepSampleRepaired ...).1` equals $\Delta^2 \nu(1 - \nu)$;
3. the single-step conditional unlinkability entropy in bits of the sampled `(label, index)` pair
   coincides with `(obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).2` for every $(r_1, r_2)$. -/
theorem obfuscateStepSampleRepaired_achieves_optimal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {xA xB : E} (hne : xA ≠ xB) {φ κ : ℝ} (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let ν := stepNuOfKappa φ κ
    let P := unitUniformMeasure.prod unitUniformMeasure
    (∀ r₁ r₂ : ℝ,
      (obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).1 =
        optTwoPointEmbed (xA, xB) ν (obfuscateStepIndex φ ν r₁ r₂)) ∧
    (∫ p : ℝ × ℝ,
      sqErrorDist (labelledState (obfuscateStepLabel φ p.1) (xA, xB))
        (obfuscateStepSampleRepaired xA xB φ κ p.1 p.2).1 ∂P) =
      sqErrorDist (labelledState .rose (xA, xB)) (labelledState .blue (xA, xB)) *
        (ν * (1 - ν)) ∧
    (∀ r₁ r₂ : ℝ,
      natToBits (InformationTheory.condEntropyRVReal
        (fun p : ℝ × ℝ ↦ obfuscateStepLabel φ p.1)
        (fun p : ℝ × ℝ ↦ obfuscateStepIndex φ ν p.1 p.2) P) =
        (obfuscateStepSampleRepaired xA xB φ κ r₁ r₂).2) := by
  classical
  intro ν P
  have hν0 : 0 ≤ ν := stepNuOfKappa_nonneg hφ0.le hκ0
  have hνφ : ν ≤ φ := stepNuOfKappa_le_phi φ κ
  refine ⟨fun r₁ r₂ ↦ obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed xA xB φ κ r₁ r₂,
    obfuscateStepSampleRepaired_integral_sqErrorDist hne hφ0 hφ_half hκ0 hκ1, ?_⟩
  intro r₁ r₂
  rw [natToBits_def, InformationTheory.condEntropyRVReal_def,
    obfuscateStepLabel_index_map_eq (x := (xA, xB)) hne hφ0 hφ_half hν0 hνφ,
    ← InformationTheory.condEntropyRVReal_def, ← stepUnlinkabilityEntropy_def,
    optTwoPoint_stepUnlinkabilityEntropy hne hφ0 hφ_half hν0 hνφ,
    obfuscateStepSampleRepaired_snd, stepMaxminEntropyBitsOfKappa_def, binEntropyBits_def]

/-- **Multi-step trajectory independence, distortion, and unlinkability optimality of repaired
Algorithm 1 (`algo_obfsc`)**: over the product probability space
$P = \bigotimes_{i \in \mathrm{Fin}(N-1)} (\mathrm{Uniform}([0, 1]) \otimes \mathrm{Uniform}([0,
1]))$, for any normalized allocation $\kappa_i \in [0, 1]$:
1. each repaired trajectory CAM output `Y_out ω i` equals
   `optTwoPointEmbed (x i) ν_i (obfuscateStepIndex φ ν_i (ω i).1 (ω i).2)`;
2. both the continuous step pairs `(ℓ_i, Y_out_i)` and discrete step pairs `(ℓ_i, j_i)` are
   mutually independent across $i \in \mathrm{Fin}(N - 1)$;
3. the total expected squared-error distortion of `Y_out` under $P$ equals
   $\sum_i \Delta_i^2 \nu_i(1 - \nu_i)$;
4. the multi-step unlinkability entropy in bits equals the cumulative entropy indicator
   `(obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2` for every $(r_1, r_2)$. -/
theorem obfuscateTrajectoryRepaired_achieves_optimal {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (xA xB : Fin N → E)
    (hne : ∀ i : Fin (N - 1),
      xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ ≠
        xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2)
    (κ : Fin (N - 1) → ℝ) (hκ0 : ∀ i, 0 ≤ κ i) (hκ1 : ∀ i, κ i ≤ 1) :
    let x : Fin (N - 1) → E × E := fun i ↦
      (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩,
        xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
    let P : Measure (Fin (N - 1) → ℝ × ℝ) :=
      Measure.pi (fun _ : Fin (N - 1) ↦ unitUniformMeasure.prod unitUniformMeasure)
    let Y_out : (Fin (N - 1) → ℝ × ℝ) → Fin (N - 1) → E × E := fun ω ↦
      (obfuscateTrajectoryRepaired xA xB φ κ (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)).1
    (∀ ω i, Y_out ω i =
      optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i))
        (obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2)) ∧
    iIndepFun
      (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦
        (obfuscateStepLabel φ (ω i).1, Y_out ω i)) P ∧
    iIndepFun
      (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦
        (obfuscateStepLabel φ (ω i).1,
          obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2)) P ∧
    (∑ i : Fin (N - 1),
      ∫ ω, sqErrorDist (labelledState (obfuscateStepLabel φ (ω i).1) (x i)) (Y_out ω i) ∂P) =
      ∑ i : Fin (N - 1),
        sqErrorDist (labelledState .rose (x i)) (labelledState .blue (x i)) *
          (stepNuOfKappa φ (κ i) * (1 - stepNuOfKappa φ (κ i))) ∧
    (∀ r₁ r₂ : Fin (N - 1) → ℝ,
      natToBits
        (multiStepUnlinkability
          (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦ obfuscateStepLabel φ (ω i).1)
          (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦
            obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2) P) =
        (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 ∧
      (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 =
        ∑ i : Fin (N - 1), stepMaxminEntropyBitsOfKappa φ (κ i)) := by
  classical
  intro x P Y_out
  let μ₀ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  let stepPair : Fin (N - 1) → ℝ × ℝ → OriginLabel × Fin 2 := fun i p ↦
    (obfuscateStepLabel φ p.1, obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) p.1 p.2)
  have hpair_meas : ∀ i : Fin (N - 1), Measurable (stepPair i) :=
    fun i ↦ measurable_obfuscateStepLabel_index φ (stepNuOfKappa φ (κ i))
  have hY_out_eq : ∀ ω i, Y_out ω i =
      optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i))
        (obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2) := fun ω i ↦ by
    dsimp only [Y_out, x]
    rw [obfuscateTrajectoryRepaired_fst]
    exact obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed _ _ φ (κ i) (ω i).1 (ω i).2
  let stepContPair : Fin (N - 1) → ℝ × ℝ → OriginLabel × (E × E) := fun i p ↦
    (obfuscateStepLabel φ p.1, (obfuscateStepSampleRepaired (x i).1 (x i).2 φ (κ i) p.1 p.2).1)
  have hcont_meas : ∀ i : Fin (N - 1), Measurable (stepContPair i) := fun i ↦ by
    let g : OriginLabel × Fin 2 → OriginLabel × (E × E) :=
      fun q ↦ (q.1, optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i)) q.2)
    have hcomp : stepContPair i = g ∘ stepPair i := by
      ext p : 1
      simp only [Function.comp_apply, stepContPair, stepPair, g,
        obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed (x i).1 (x i).2 φ (κ i) p.1 p.2]
    rw [hcomp]
    exact (measurable_of_countable g).comp (hpair_meas i)
  have hindep_cont :
      iIndepFun (fun i (ω : Fin (N - 1) →
        ℝ × ℝ) ↦ (obfuscateStepLabel φ (ω i).1, Y_out ω i)) P := by
    have hfun :
        (fun i (ω : Fin (N - 1) → ℝ × ℝ) ↦ (obfuscateStepLabel φ (ω i).1, Y_out ω i)) =
        fun i (ω : Fin (N - 1) → ℝ × ℝ) ↦ stepContPair i (ω i) := by
      ext i ω : 2
      dsimp only [Y_out, stepContPair, x]
      rw [obfuscateTrajectoryRepaired_fst]
    rw [hfun]
    exact ProbabilityTheory.iIndepFun_pi (fun i ↦ (hcont_meas i).aemeasurable)
  have hindep : iIndepFun (fun i (ω : Fin (N - 1) → ℝ × ℝ) ↦ stepPair i (ω i)) P :=
    ProbabilityTheory.iIndepFun_pi (fun i ↦ (hpair_meas i).aemeasurable)
  have hdist_eq :
      (∑ i : Fin (N - 1),
        ∫ ω, sqErrorDist (labelledState (obfuscateStepLabel φ (ω i).1) (x i)) (Y_out ω i) ∂P) =
        ∑ i : Fin (N - 1),
          sqErrorDist (labelledState .rose (x i)) (labelledState .blue (x i)) *
            (stepNuOfKappa φ (κ i) * (1 - stepNuOfKappa φ (κ i))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let fi : ℝ × ℝ → ℝ := fun p ↦
      sqErrorDist (labelledState (obfuscateStepLabel φ p.1) (x i))
        (obfuscateStepSampleRepaired (x i).1 (x i).2 φ (κ i) p.1 p.2).1
    have hfi_eq :
        (fun ω : Fin (N - 1) → ℝ × ℝ ↦
          sqErrorDist (labelledState (obfuscateStepLabel φ (ω i).1) (x i)) (Y_out ω i)) =
        fun ω ↦ fi (Function.eval i ω) := by
      ext ω
      dsimp only [fi, Y_out, x, Function.eval]
      rw [obfuscateTrajectoryRepaired_fst]
    have hfi_meas : Measurable fi := by
      let c : OriginLabel × Fin 2 → ℝ := fun q ↦
        sqErrorDist (labelledState q.1 (x i)) (optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i)) q.2)
      have hcomp : fi = c ∘ stepPair i := by
        ext p
        simp only [Function.comp_apply, fi, c, stepPair,
          obfuscateStepSampleRepaired_fst_eq_optTwoPointEmbed (x i).1 (x i).2 φ (κ i) p.1 p.2]
      rw [hcomp]
      exact (measurable_of_countable c).comp (hpair_meas i)
    rw [hfi_eq,
      ← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hfi_meas.aestronglyMeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (N - 1) ↦ μ₀) i).map_eq]
    exact obfuscateStepSampleRepaired_integral_sqErrorDist (hne i) hφ0 hφ_half (hκ0 i) (hκ1 i)
  let L : Fin (N - 1) → (Fin (N - 1) → ℝ × ℝ) → OriginLabel :=
    fun i ω ↦ obfuscateStepLabel φ (ω i).1
  let Y : Fin (N - 1) → (Fin (N - 1) → ℝ × ℝ) → Fin 2 :=
    fun i ω ↦ obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2
  have hL_meas : ∀ i : Fin (N - 1), Measurable (L i) := fun i ↦
    (measurable_obfuscateStepLabel φ).comp (measurable_fst.comp (measurable_pi_apply i))
  have hY_meas : ∀ i : Fin (N - 1), Measurable (Y i) := fun i ↦
    (measurable_obfuscateStepIndex φ (stepNuOfKappa φ (κ i))).comp (measurable_pi_apply i)
  have hstep_ent : ∀ i : Fin (N - 1),
      InformationTheory.condEntropyRVReal (L i) (Y i) P =
        stepMaxminEntropyOfKappa φ (κ i) := by
    intro i
    let νi : ℝ := stepNuOfKappa φ (κ i)
    have hν0 : 0 ≤ νi := stepNuOfKappa_nonneg hφ0.le (hκ0 i)
    have hνφ : νi ≤ φ := stepNuOfKappa_le_phi φ (κ i)
    have hmap_eval : P.map (fun ω : Fin (N - 1) → ℝ × ℝ ↦ (L i ω, Y i ω)) =
        μ₀.map (stepPair i) := by
      have hcomp : (fun ω : Fin (N - 1) → ℝ × ℝ ↦ (L i ω, Y i ω)) =
          stepPair i ∘ Function.eval i := rfl
      rw [hcomp, ← Measure.map_map (hpair_meas i) (measurable_pi_apply i),
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (N - 1) ↦ μ₀) i).map_eq]
    rw [InformationTheory.condEntropyRVReal_def, hmap_eval,
      obfuscateStepLabel_index_map_eq (x := x i) (hne i) hφ0 hφ_half hν0 hνφ,
      ← InformationTheory.condEntropyRVReal_def, ← stepUnlinkabilityEntropy_def,
      optTwoPoint_stepUnlinkabilityEntropy (x := x i) (hne i) hφ0 hφ_half hν0 hνφ,
      stepMaxminEntropyOfKappa_def]
  refine ⟨hY_out_eq, hindep_cont, hindep, hdist_eq, ?_⟩
  intro r₁ r₂
  have htraj_snd :
      (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 =
        ∑ i : Fin (N - 1), stepMaxminEntropyBitsOfKappa φ (κ i) :=
    obfuscateTrajectoryRepaired_snd xA xB φ κ r₁ r₂
  refine ⟨?_, htraj_snd⟩
  rw [multiStepUnlinkability_eq_sum_of_indep hL_meas hY_meas hindep]
  simp_rw [hstep_ent]
  rw [natToBits_def, Finset.sum_div, htraj_snd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stepMaxminEntropyOfKappa_def, stepMaxminEntropyBitsOfKappa_def, binEntropyBits_def]

/-- **End-to-end optimality of repaired Algorithm 1 (`algo_obfsc`)**: given vehicle trajectories
$X^A, X^B : \mathrm{Fin}\, N \to E$ in an inner product space with $X^A_i \neq X^B_i$ at each step,
order-mixing probability $\varphi \in (0, 1/2]$, and total distortion budget $\tilde{D} > 0$, there
exists a normalized allocation $\pmb{\kappa} = \mathtt{solve}(\tilde{D}, \mathbf{X}^A,
\mathbf{X}^B)$ with $\kappa_i \in [0, 1]$ such that, for the actual repaired CAM trajectory output
`Y_out ω := (obfuscateTrajectoryRepaired xA xB φ κ (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)).1` over
independent uniform draws on $[0, 1]^2$ per step:
1. `Y_out ω i = optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i)) (obfuscateStepIndex ...)` at every
   step, and the step pairs `(ℓ_i, Y_out_i)` are mutually independent;
2. the actual total expected squared-error distortion of `Y_out` satisfies
   $\sum_i \mathbb{E}[D_i(\ell_i, \mathbf{Y}_i)] \le \tilde{D}$;
3. for every $(r_1, r_2)$, the multi-step unlinkability entropy (in bits) equals the cumulative
   indicator $\mathcal{H}_{\mathrm{r}} = (\text{obfuscateTrajectoryRepaired } \dots).2$, which
   globally maximizes total maxmin unlinkability entropy in bits over every feasible nonnegative
   step-distortion allocation $(d_i)$ satisfying $\sum_i d_i \le \tilde{D}$. -/
theorem algo1_repaired_end_to_end_optimal {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (xA xB : Fin N → E)
    (hne : ∀ i : Fin (N - 1),
      xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ ≠
        xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
    {φ D_tilde : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hD0 : 0 < D_tilde) :
    let x : Fin (N - 1) → E × E := fun i ↦
      (xA ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩,
        xB ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩)
    let Δ : Fin (N - 1) → ℝ := fun i ↦
      Real.sqrt (sqErrorDist (labelledState .rose (x i)) (labelledState .blue (x i)))
    let P : Measure (Fin (N - 1) → ℝ × ℝ) :=
      Measure.pi (fun _ : Fin (N - 1) ↦ unitUniformMeasure.prod unitUniformMeasure)
    ∃ κ : Fin (N - 1) → ℝ,
      let Y_out : (Fin (N - 1) → ℝ × ℝ) → Fin (N - 1) → E × E := fun ω ↦
        (obfuscateTrajectoryRepaired xA xB φ κ (fun k ↦ (ω k).1) (fun k ↦ (ω k).2)).1
      (∀ i, 0 ≤ κ i ∧ κ i ≤ 1) ∧
      (∀ ω i, Y_out ω i =
        optTwoPointEmbed (x i) (stepNuOfKappa φ (κ i))
          (obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2)) ∧
      iIndepFun
        (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦
          (obfuscateStepLabel φ (ω i).1, Y_out ω i)) P ∧
      (∑ i : Fin (N - 1),
        ∫ ω, sqErrorDist (labelledState (obfuscateStepLabel φ (ω i).1) (x i)) (Y_out ω i) ∂P) ≤
        D_tilde ∧
      (∀ r₁ r₂ : Fin (N - 1) → ℝ,
        natToBits
          (multiStepUnlinkability
            (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦ obfuscateStepLabel φ (ω i).1)
            (fun (i : Fin (N - 1)) (ω : Fin (N - 1) → ℝ × ℝ) ↦
              obfuscateStepIndex φ (stepNuOfKappa φ (κ i)) (ω i).1 (ω i).2) P) =
          (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 ∧
        ∀ (d : Fin (N - 1) → ℝ), (∀ i, 0 ≤ d i) → (∑ i : Fin (N - 1), d i ≤ D_tilde) →
          ∑ i : Fin (N - 1), binEntropyBits (min φ (optimalMinorPosterior (Δ i) (d i))) ≤
            (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2) := by
  classical
  intro x Δ P
  have hΔ_pos : ∀ i : Fin (N - 1), 0 < Δ i := fun i ↦ by
    dsimp only [Δ]
    refine Real.sqrt_pos.mpr ?_
    rw [sqErrorDist_labelledState]
    have hnorm : 0 < ‖(x i).1 - (x i).2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))
    positivity
  obtain ⟨d_opt, C, hC0, hopt_nonneg, hopt_cap, hopt_sum, hKKT_zero, hKKT_pos⟩ :=
    exists_kkt_optimal_allocation Δ (fun i ↦ (hΔ_pos i).le) hφ0 hφ_half (Or.inr hD0)
  let κ : Fin (N - 1) → ℝ := fun i ↦ 4 * d_opt i / (Δ i) ^ 2
  have hκ_bounds : ∀ i : Fin (N - 1), 0 ≤ κ i ∧ κ i ≤ 1 := fun i ↦ by
    have hq : d_opt i ≤ (Δ i) ^ 2 / 4 :=
      (hopt_cap i).trans (minCondDistortion_le_quarter (sq_nonneg _) φ)
    refine ⟨div_nonneg (by linarith [hopt_nonneg i]) (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos (hΔ_pos i))]
    linarith
  have hν_eq : ∀ i : Fin (N - 1),
      stepNuOfKappa φ (κ i) = min φ (optimalMinorPosterior (Δ i) (d_opt i)) := fun i ↦
    stepNuOfKappa_eq_optimalMinorPosterior (hΔ_pos i) (hopt_nonneg i)
      ((hopt_cap i).trans (minCondDistortion_le_quarter (sq_nonneg _) φ))
  have hstep_dist_le : ∀ i : Fin (N - 1),
      sqErrorDist (labelledState .rose (x i)) (labelledState .blue (x i)) *
        (stepNuOfKappa φ (κ i) * (1 - stepNuOfKappa φ (κ i))) ≤ d_opt i := fun i ↦ by
    have hν0 : 0 ≤ stepNuOfKappa φ (κ i) := stepNuOfKappa_nonneg hφ0.le (hκ_bounds i).1
    have hνφ : stepNuOfKappa φ (κ i) ≤ φ := stepNuOfKappa_le_phi φ (κ i)
    rw [← optTwoPoint_expectedDistortion (hne i) hφ0 hφ_half hν0 hνφ, hν_eq i]
    exact ((cor_lmbd_02_maxmin_bits.{_, 0} (x i) hφ0 hφ_half (hopt_nonneg i)).2.1 (hne i)).1
  obtain ⟨hY_out_eq, hindep_cont, _, hdist_eq, htraj_ent_sum⟩ :=
    obfuscateTrajectoryRepaired_achieves_optimal xA xB hne hφ0 hφ_half κ
      (fun i ↦ (hκ_bounds i).1) (fun i ↦ (hκ_bounds i).2)
  refine ⟨κ, hκ_bounds, hY_out_eq, hindep_cont, ?_, ?_⟩
  · rw [hdist_eq]
    exact (Finset.sum_le_sum fun i _ ↦ hstep_dist_le i).trans hopt_sum
  · intro r₁ r₂
    obtain ⟨htraj_ent, htraj_sum⟩ := htraj_ent_sum r₁ r₂
    refine ⟨htraj_ent, ?_⟩
    intro d hd_nonneg hd_sum
    have hopt_bits :
        (obfuscateTrajectoryRepaired xA xB φ κ r₁ r₂).2 =
          ∑ i : Fin (N - 1), binEntropyBits (min φ (optimalMinorPosterior (Δ i) (d_opt i))) := by
      rw [htraj_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stepMaxminEntropyBitsOfKappa_def, hν_eq i]
    rw [hopt_bits]
    simp only [binEntropyBits_def, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (kkt_global_optimal_allocation Δ (fun i ↦ (hΔ_pos i).le) hφ0 hφ_half hC0 d_opt
        hopt_nonneg hopt_cap hopt_sum hKKT_zero hKKT_pos d hd_nonneg hd_sum)
      (Real.log_pos (by norm_num)).le

end ObfuscationAlgorithm

end Papers.arxiv_2301_04130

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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# C-ITS Two-Player Hidden Markov Model and Unlinkability Entropy

Formalizes the Cooperative Intelligent Transport Systems (C-ITS) vehicle-to-everything (V2X)
two-player unlinkability model of Zolotavkin, Baryshev, Lukichov, Mähn, and Köpsell
(`arXiv:2301.04130v1`, Sections 2–4.1), including:
- the origin label space $\mathbb{L} = \{\mathcal{R}, \mathcal{B}\}$ (`OriginLabel`), labelled
  joint hidden states $\mathbf{X}_{i,\mathcal{R}} = (x^A, x^B)$ and
  $\mathbf{X}_{i,\mathcal{B}} = (x^B, x^A)$, and Euclidean squared-error distortion on
  $\mathbb{R}^z \times \mathbb{R}^z$;
- the single-step joint distribution `jointStepPMF`, joint label-observation probabilities,
  observation marginal, and Bayes posterior label probabilities;
- conditional Shannon entropy as the quantitative measure of unlinkability (both in nats and in
  bits via base-2 logarithm);
- the multi-step conditional entropy chain-rule decomposition and the exact additive sum formula
  under independent step pairs, together with a 2-state, 2-step correlated HMM counterexample
  showing why step independence is necessary.

## Main declarations

- `OriginLabel`, `OriginLabel.equivBool`, `labelledState`, `card_union_labelledStates_bounds`,
  `sqErrorDist`, `sqErrorDist_labelledState`, `euclidean_cam_sqErrorDist_labelledState`
- `natToBits`, `binEntropyBits`, `binEntropyBits_eq_logb`
- `jointStepPMF`, `jointLabelObsReal`, `obsMarginalReal`, `posteriorRoseReal`, `posteriorBlueReal`
- `stepUnlinkabilityEntropy`, `stepUnlinkabilityEntropy_eq_sum_binEntropy`
- `multiStepUnlinkability`, `multiStepUnlinkability_le_sum`,
  `multiStepUnlinkability_eq_sum_of_indep`, `twoStepUnlinkability_eq_sum_of_indep`
- `markovChainPMF`, `hmmJointPMF`, `hmmJointPMF_pure_indep`,
  `hmmJointPMF_pure_multiStepUnlinkability`
- `correlatedHMMCounterexample_strict_lt`, `correlatedHMM_eq_hmmJointPMF`,
  `correlatedHMM_hmmJointPMF_strict_lt`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`):
- Definition 2 (`Section 2.1`): `stepUnlinkabilityEntropy`, `multiStepUnlinkability`.
- Section 2.2 & Section 3.2: `OriginLabel`, `labelledState`,
  `card_union_labelledStates_bounds`, `sqErrorDist`, `sqErrorDist_labelledState`,
  `euclidean_cam_sqErrorDist_labelledState`, `jointStepPMF`, `markovChainPMF`, `hmmJointPMF`.
- Eqs. (9)–(13) (`Section 4.2`): `jointLabelObsReal_rose`,
  `jointLabelObsReal_blue`, `obsMarginalReal_eq_add`, `posteriorRoseReal_eq_div`,
  `posteriorBlueReal_eq_div`.
- Lemma 1, Eqs. (1)–(6) (`Section 4.1`):
  `multiStepUnlinkability_eq_sub`, `multiStepUnlinkability_le_sum`,
  `multiStepUnlinkability_eq_sum_of_indep`, `twoStepUnlinkability_eq_sum_of_indep`.

## Formalization notes

In `Main.tex` (`arXiv:2301.04130v1`), Lemma 1 (Eq. (1))
asserts $H(\ell_1, \dots, \ell_{N-1} \mid \mathbf{Y}_1, \dots, \mathbf{Y}_{N-1}, \pmb{\rho}) =
\sum_{i=0}^{N-2} H(\ell_{i+1} \mid \mathbf{Y}_{i+1}, \{\rho_{i+1} \mid \rho_i\})$ for a general
HMM by claiming $(\ell_i, \mathbf{Y}_i)$ does not affect $(\ell_{i+1}, \mathbf{Y}_{i+1})$. In an
HMM, $(\ell_i, \mathbf{Y}_i)$ and $(\ell_{i+1}, \mathbf{Y}_{i+1})$ are conditionally independent
given the hidden states $(\mathbf{X}_i, \mathbf{X}_{i+1})$, not unconditionally. We formalize both
the general inequality `multiStepUnlinkability_le_sum`, the exact equality
`multiStepUnlinkability_eq_sum_of_indep` when the step pairs $(\ell_k, \mathbf{Y}_k)$ are
mutually independent (in particular when hidden states are deterministic/independent as in
`hmmJointPMF_pure_multiStepUnlinkability` and Corollary 1), and a concrete
2-state, 2-step correlated HMM counterexample `correlatedHMMCounterexample_strict_lt` (realized
as an explicit `hmmJointPMF` instance via `correlatedHMM_eq_hmmJointPMF` and
`correlatedHMM_hmmJointPMF_strict_lt`) where $H(\ell_1, \ell_2 \mid \mathbf{Y}_1, \mathbf{Y}_2) =
\log 2 < 2 \log 2 = H(\ell_1 \mid \mathbf{Y}_1) + H(\ell_2 \mid \mathbf{Y}_2)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### 1. Origin Labels, Labelled Joint States, and Squared-Error Distortion -/

/-- The binary origin label set $\mathbb{L} = \{\mathcal{R}, \mathcal{B}\}$ indicating whether a
pair of Cooperative Awareness Messages (CAMs) is ordered as $(\text{Alice}, \text{Bob})$
(`rose`, $\mathcal{R}$) or $(\text{Bob}, \text{Alice})$ (`blue`, $\mathcal{B}$). -/
inductive OriginLabel : Type
  | rose : OriginLabel
  | blue : OriginLabel
  deriving DecidableEq, Repr

namespace OriginLabel

/-- Canonical equivalence between `OriginLabel` and `Bool` (`rose ↦ true`, `blue ↦ false`). -/
def equivBool : OriginLabel ≃ Bool where
  toFun
    | .rose => true
    | .blue => false
  invFun
    | true => .rose
    | false => .blue
  left_inv
    | .rose => rfl
    | .blue => rfl
  right_inv
    | true => rfl
    | false => rfl

@[simp] lemma equivBool_rose : equivBool .rose = true := by unfold equivBool; rfl
@[simp] lemma equivBool_blue : equivBool .blue = false := by unfold equivBool; rfl
@[simp] lemma equivBool_symm_true : equivBool.symm true = .rose := by unfold equivBool; rfl
@[simp] lemma equivBool_symm_false : equivBool.symm false = .blue := by unfold equivBool; rfl

instance instFintype : Fintype OriginLabel := Fintype.ofEquiv Bool equivBool.symm

instance instMeasurableSpace : MeasurableSpace OriginLabel := ⊤

instance instMeasurableSingletonClass : MeasurableSingletonClass OriginLabel := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_eq_two : Fintype.card OriginLabel = 2 := by
  rw [Fintype.card_congr equivBool, Fintype.card_bool]

@[simp] lemma univ_eq : (Finset.univ : Finset OriginLabel) = {.rose, .blue} := by
  ext x; cases x <;> simp

@[simp] lemma rose_ne_blue : (OriginLabel.rose : OriginLabel) ≠ .blue := by decide

@[simp] lemma blue_ne_rose : (OriginLabel.blue : OriginLabel) ≠ .rose := by decide

/-- Sum over `OriginLabel` expands to the `rose` and `blue` summands. -/
lemma sum_eq_add {M : Type*} [AddCommMonoid M] (f : OriginLabel → M) :
    ∑ ℓ : OriginLabel, f ℓ = f .rose + f .blue := by
  rw [univ_eq, Finset.sum_pair rose_ne_blue]

end OriginLabel

/-- Permutes a joint hidden state $(x^A, x^B)$ according to the origin label $\ell \in
\{\mathcal{R}, \mathcal{B}\}$: $\mathbf{X}_{\mathcal{R}} = (x^A, x^B)$ and
$\mathbf{X}_{\mathcal{B}} = (x^B, x^A)$. -/
def labelledState {E : Type*} (ℓ : OriginLabel) (x : E × E) : E × E :=
  match ℓ with
  | .rose => (x.1, x.2)
  | .blue => (x.2, x.1)

@[simp] lemma labelledState_rose {E : Type*} (x : E × E) :
    labelledState .rose x = (x.1, x.2) := by unfold labelledState; rfl

@[simp] lemma labelledState_blue {E : Type*} (x : E × E) :
    labelledState .blue x = (x.2, x.1) := by unfold labelledState; rfl

lemma labelledState_blue_labelledState_blue {E : Type*} (x : E × E) :
    labelledState .blue (labelledState .blue x) = x := by
  rcases x with ⟨a, b⟩; rfl

/-- Squared-error (SE) distortion $d((x_1, x_2), (y_1, y_2)) = \|x_1 - y_1\|^2 + \|x_2 - y_2\|^2$
on a product normed space $E \times E$ (in particular `EuclideanSpace ℝ (Fin z) × EuclideanSpace ℝ
(Fin z)`). -/
def sqErrorDist {E : Type*} [NormedAddCommGroup E] (x y : E × E) : ℝ :=
  ‖x.1 - y.1‖ ^ 2 + ‖x.2 - y.2‖ ^ 2

lemma sqErrorDist_def {E : Type*} [NormedAddCommGroup E] (x y : E × E) :
    sqErrorDist x y = ‖x.1 - y.1‖ ^ 2 + ‖x.2 - y.2‖ ^ 2 := by unfold sqErrorDist; rfl

lemma sqErrorDist_nonneg {E : Type*} [NormedAddCommGroup E] (x y : E × E) :
    0 ≤ sqErrorDist x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sqErrorDist_symm {E : Type*} [NormedAddCommGroup E] (x y : E × E) :
    sqErrorDist x y = sqErrorDist y x := by
  simp only [sqErrorDist_def, norm_sub_rev]

@[simp] lemma sqErrorDist_self {E : Type*} [NormedAddCommGroup E] (x : E × E) :
    sqErrorDist x x = 0 := by
  simp [sqErrorDist_def]

/-- The squared distance $\Delta^2 = d(\mathbf{X}_{\mathcal{R}}, \mathbf{X}_{\mathcal{B}})$
between the two labelled versions $(x^A, x^B)$ and $(x^B, x^A)$ equals $2 \|x^A - x^B\|^2$. -/
theorem sqErrorDist_labelledState {E : Type*} [NormedAddCommGroup E] (x : E × E) :
    sqErrorDist (labelledState .rose x) (labelledState .blue x) = 2 * ‖x.1 - x.2‖ ^ 2 := by
  simp only [sqErrorDist_def, labelledState_rose, labelledState_blue, norm_sub_rev x.2 x.1]
  ring

/-- Cardinality bounds on the union of rose and blue labelled state sets
$\mathbb{X}_{\{\mathcal{R}, \mathcal{B}\}} = \mathbb{X}_{\mathcal{R}} \cup
\mathbb{X}_{\mathcal{B}}$ (with $\mathbb{X}_{\mathcal{B}} =
\mathrm{swap}(\mathbb{X}_{\mathcal{R}})$):
$|\mathbb{X}_{\mathcal{R}}| \le |\mathbb{X}_{\{\mathcal{R}, \mathcal{B}\}}| \le
2|\mathbb{X}_{\mathcal{R}}|$. -/
theorem card_union_labelledStates_bounds {E : Type*} [DecidableEq E] (S : Finset (E × E)) :
    S.card ≤ (S ∪ S.image Prod.swap).card ∧ (S ∪ S.image Prod.swap).card ≤ 2 * S.card := by
  refine ⟨Finset.card_le_card Finset.subset_union_left, ?_⟩
  calc (S ∪ S.image Prod.swap).card
      ≤ S.card + (S.image Prod.swap).card := Finset.card_union_le S (S.image Prod.swap)
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le S.card
    _ = 2 * S.card := (Nat.two_mul S.card).symm

/-- Specialization of `sqErrorDist_labelledState` to the canonical Euclidean CAM state space
$\mathbb{R}^z \times \mathbb{R}^z$ (`EuclideanSpace ℝ (Fin z)`). -/
theorem euclidean_cam_sqErrorDist_labelledState {z : ℕ}
    (x : EuclideanSpace ℝ (Fin z) × EuclideanSpace ℝ (Fin z)) :
    sqErrorDist (labelledState .rose x) (labelledState .blue x) = 2 * ‖x.1 - x.2‖ ^ 2 :=
  sqErrorDist_labelledState x

/-! ### 2. Base-2 Entropy Conversion (Nats to Bits) -/

/-- Converts natural-logarithm Shannon entropy (nats) to base-2 Shannon entropy (bits) via
division by $\ln 2$. -/
def natToBits (h : ℝ) : ℝ := h / Real.log 2

lemma natToBits_def (h : ℝ) : natToBits h = h / Real.log 2 := by unfold natToBits; rfl

/-- Binary Shannon entropy in bits: $H_2(p) = \mathrm{binEntropy}(p) / \ln 2$. -/
def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

lemma binEntropyBits_def (p : ℝ) : binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  unfold binEntropyBits; rfl

@[simp] lemma binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

@[simp] lemma binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

@[simp] lemma binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  simp [binEntropyBits_def, Real.binEntropy_one_sub]

/-- Expresses `binEntropyBits p` explicitly in terms of $\log_2$ as
$-p \log_2 p - (1 - p) \log_2 (1 - p)$, matching Eq. `(eqn:maxmin_entr)`. -/
theorem binEntropyBits_eq_logb (p : ℝ) :
    binEntropyBits p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-! ### 3. Single-Step C-ITS Emission Model and Bayes Posteriors -/

section SingleStepBasic

variable {X Y E : Type*} [Fintype X]

/-- Label prior weight on `OriginLabel`: $\varphi$ for `rose` ($\mathcal{R}$) and $1 - \varphi$ for
`blue` ($\mathcal{B}$). -/
def labelWeight (φ : ℝ) : OriginLabel → ℝ≥0∞
  | .rose => ENNReal.ofReal φ
  | .blue => ENNReal.ofReal (1 - φ)

lemma sum_labelWeight {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∑ ℓ : OriginLabel, labelWeight φ ℓ = 1 := by
  rw [OriginLabel.sum_eq_add, labelWeight, labelWeight,
    ← ENNReal.ofReal_add hφ0 (sub_nonneg.mpr hφ1), add_sub_cancel, ENNReal.ofReal_one]

/-- Single-step joint probability mass function of $(X_i, \ell_i, \mathbf{Y}_i)$ in the C-ITS
HMM: hidden state $X_i \sim \rho$, independent origin label
$\ell_i \sim \mathrm{Bernoulli}(\varphi)$, and observation
$\mathbf{Y}_i \sim \mathrm{emit}(\mathbf{X}_{i,\ell_i})$. -/
def jointStepPMF [Fintype Y] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) : PMF (X × OriginLabel × Y) :=
  PMF.ofFintype (fun z ↦ ρ z.1 * labelWeight φ z.2.1 * emit (labelledState z.2.1 (embed z.1)) z.2.2)
    (by
      have hemit : ∀ (ℓ : OriginLabel) (x : X),
          ∑ y : Y, emit (labelledState ℓ (embed x)) y = 1 := fun ℓ x ↦ by
        have h1 : (∑' y : Y, emit (labelledState ℓ (embed x)) y) = 1 := (emit _).tsum_coe
        rwa [tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy)] at h1
      have hρ : ∑ x : X, ρ x = 1 := by
        have h1 : (∑' x : X, ρ x) = 1 := ρ.tsum_coe
        rwa [tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hemit, mul_one,
        sum_labelWeight hφ0 hφ1]
      exact hρ)

@[simp] lemma jointStepPMF_apply [Fintype Y] (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (ρ : PMF X) (emit : E × E → PMF Y) (x : X) (ℓ : OriginLabel) (y : Y) :
    jointStepPMF embed hφ0 hφ1 ρ emit (x, ℓ, y) =
      ρ x * labelWeight φ ℓ * emit (labelledState ℓ (embed x)) y := by
  simp [jointStepPMF]

/-- Joint probability $\Pr(\ell_i = \ell, \mathbf{Y}_i = y)$ in the single-step C-ITS HMM. -/
def jointLabelObsReal (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (ℓ : OriginLabel) (y : Y) : ℝ :=
  match ℓ with
  | .rose => ∑ x : X, (emit (labelledState .rose (embed x)) y).toReal * (φ * (ρ x).toReal)
  | .blue => ∑ x : X, (emit (labelledState .blue (embed x)) y).toReal * ((1 - φ) * (ρ x).toReal)

/-- Expansion of $\Pr(\ell_{i+1} = \mathcal{R}, \mathbf{Y}_{i+1} = y)$, matching
Eq. `(eqn:PR_cond_01)`. -/
theorem jointLabelObsReal_rose (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (y : Y) :
    jointLabelObsReal embed φ ρ emit .rose y =
      ∑ x : X, (emit (labelledState .rose (embed x)) y).toReal * (φ * (ρ x).toReal) := by
  unfold jointLabelObsReal; rfl

/-- Expansion of $\Pr(\ell_{i+1} = \mathcal{B}, \mathbf{Y}_{i+1} = y)$, matching
Eq. `(eqn:PR_cond_02)`. -/
theorem jointLabelObsReal_blue (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (y : Y) :
    jointLabelObsReal embed φ ρ emit .blue y =
      ∑ x : X, (emit (labelledState .blue (embed x)) y).toReal * ((1 - φ) * (ρ x).toReal) := by
  unfold jointLabelObsReal; rfl

lemma jointLabelObsReal_nonneg (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) (ℓ : OriginLabel) (y : Y) :
    0 ≤ jointLabelObsReal embed φ ρ emit ℓ y := by
  cases ℓ <;> refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  · exact mul_nonneg hφ0 ENNReal.toReal_nonneg
  · exact mul_nonneg (sub_nonneg.mpr hφ1) ENNReal.toReal_nonneg

/-- Marginal observation probability $\Pr(\mathbf{Y}_i = y) = \Pr(\ell_i = \mathcal{R},
\mathbf{Y}_i = y) + \Pr(\ell_i = \mathcal{B}, \mathbf{Y}_i = y)$, matching
Eq. `(eqn:PR_cond_05)`. -/
def obsMarginalReal (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  jointLabelObsReal embed φ ρ emit .rose y + jointLabelObsReal embed φ ρ emit .blue y

theorem obsMarginalReal_eq_add (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (y : Y) :
    obsMarginalReal embed φ ρ emit y =
      jointLabelObsReal embed φ ρ emit .rose y + jointLabelObsReal embed φ ρ emit .blue y := by
  unfold obsMarginalReal; rfl

lemma obsMarginalReal_nonneg (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) :
    0 ≤ obsMarginalReal embed φ ρ emit y :=
  add_nonneg (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .rose y)
    (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .blue y)

/-- Bayes posterior probability $\Pr(\ell_i = \mathcal{R} \mid \mathbf{Y}_i = y)$, matching
Eq. `(eqn:PR_cond_03)`. -/
def posteriorRoseReal (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  jointLabelObsReal embed φ ρ emit .rose y / obsMarginalReal embed φ ρ emit y

/-- Bayes posterior probability $\Pr(\ell_i = \mathcal{B} \mid \mathbf{Y}_i = y)$, matching
Eq. `(eqn:PR_cond_04)`. -/
def posteriorBlueReal (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  jointLabelObsReal embed φ ρ emit .blue y / obsMarginalReal embed φ ρ emit y

theorem posteriorRoseReal_eq_div (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (y : Y) :
    posteriorRoseReal embed φ ρ emit y =
      jointLabelObsReal embed φ ρ emit .rose y / obsMarginalReal embed φ ρ emit y := by
  unfold posteriorRoseReal; rfl

theorem posteriorBlueReal_eq_div (embed : X → E × E) (φ : ℝ) (ρ : PMF X) (emit : E × E → PMF Y)
    (y : Y) :
    posteriorBlueReal embed φ ρ emit y =
      jointLabelObsReal embed φ ρ emit .blue y / obsMarginalReal embed φ ρ emit y := by
  unfold posteriorBlueReal; rfl

/-- When $\Pr(\mathbf{Y}_i = y) > 0$, the Bayes posterior probabilities of $\mathcal{R}$ and
$\mathcal{B}$ sum to $1$. -/
theorem posteriorRoseReal_add_posteriorBlueReal (embed : X → E × E) (φ : ℝ) (ρ : PMF X)
    (emit : E × E → PMF Y) {y : Y} (hy : obsMarginalReal embed φ ρ emit y ≠ 0) :
    posteriorRoseReal embed φ ρ emit y + posteriorBlueReal embed φ ρ emit y = 1 := by
  rw [posteriorRoseReal_eq_div, posteriorBlueReal_eq_div, ← add_div, ← obsMarginalReal_eq_add,
    div_self hy]

lemma posteriorRoseReal_nonneg (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) :
    0 ≤ posteriorRoseReal embed φ ρ emit y :=
  div_nonneg (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .rose y)
    (obsMarginalReal_nonneg embed hφ0 hφ1 ρ emit y)

lemma posteriorRoseReal_le_one (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) (y : Y) :
    posteriorRoseReal embed φ ρ emit y ≤ 1 := by
  rw [posteriorRoseReal_eq_div]
  exact div_le_one_of_le₀
    (le_add_of_nonneg_right (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .blue y))
    (obsMarginalReal_nonneg embed hφ0 hφ1 ρ emit y)

end SingleStepBasic

section SingleStepEntropy

variable {X Y E : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Connects the induced joint measure of $(\ell_i, \mathbf{Y}_i)$ under `jointStepPMF` to
`jointLabelObsReal`. -/
lemma jointStepPMF_labelObs_real (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) (ℓ : OriginLabel) (y : Y) :
    ((jointStepPMF embed hφ0 hφ1 ρ emit).toMeasure.map (fun z ↦ (z.2.1, z.2.2))).real {(ℓ, y)} =
      jointLabelObsReal embed φ ρ emit ℓ y := by
  classical
  have hm : Measurable (fun z : X × OriginLabel × Y ↦ (z.2.1, z.2.2)) :=
    measurable_snd.fst.prodMk measurable_snd.snd
  rw [Measure.real, Measure.map_apply hm (measurableSet_singleton (ℓ, y)),
    PMF.toMeasure_apply_fintype]
  have hpre : (fun z : X × OriginLabel × Y ↦ (z.2.1, z.2.2)) ⁻¹' {(ℓ, y)} =
      ((Finset.univ.image (fun x : X ↦ (x, ℓ, y)) : Finset (X × OriginLabel × Y)) : Set _) := by
    ext ⟨x', ℓ', y'⟩
    simp [eq_comm]
  rw [hpre, Finset.sum_indicator_subset _ (Finset.subset_univ _),
    Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
    ENNReal.toReal_sum (fun x _ ↦ (jointStepPMF embed hφ0 hφ1 ρ emit).apply_ne_top _)]
  cases ℓ <;>
    · simp only [jointStepPMF_apply, labelWeight, jointLabelObsReal, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hφ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hφ1)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring

/-- Single-step unlinkability criterion $H(\ell_i \mid \mathbf{Y}_i, \rho_i)$ in nats, defined via
canonical `InformationTheory.condEntropyRVReal`. -/
def stepUnlinkabilityEntropy (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) : ℝ :=
  InformationTheory.condEntropyRVReal (fun z : X × OriginLabel × Y ↦ z.2.1) (fun z ↦ z.2.2)
    (jointStepPMF embed hφ0 hφ1 ρ emit).toMeasure

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
lemma stepUnlinkabilityEntropy_def (embed : X → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (ρ : PMF X) (emit : E × E → PMF Y) :
    stepUnlinkabilityEntropy embed hφ0 hφ1 ρ emit =
      InformationTheory.condEntropyRVReal (fun z : X × OriginLabel × Y ↦ z.2.1) (fun z ↦ z.2.2)
        (jointStepPMF embed hφ0 hφ1 ρ emit).toMeasure := by
  unfold stepUnlinkabilityEntropy; rfl

/-- Closed-form expression for single-step unlinkability entropy as the observation-weighted
average of binary entropies of the Bayes posteriors:
$$H(\ell_i \mid \mathbf{Y}_i, \rho_i) = \sum_{y \in \mathbb{Y}} \Pr(\mathbf{Y}_i = y)\,
\mathrm{binEntropy}\!\bigl(\Pr(\ell_i = \mathcal{R} \mid \mathbf{Y}_i = y)\bigr).$$ -/
theorem stepUnlinkabilityEntropy_eq_sum_binEntropy (embed : X → E × E) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (ρ : PMF X) (emit : E × E → PMF Y) :
    stepUnlinkabilityEntropy embed hφ0 hφ1 ρ emit =
      ∑ y : Y, obsMarginalReal embed φ ρ emit y *
        Real.binEntropy (posteriorRoseReal embed φ ρ emit y) := by
  classical
  let P := (jointStepPMF embed hφ0 hφ1 ρ emit).toMeasure
  let μ := P.map (fun z : X × OriginLabel × Y ↦ (z.2.1, z.2.2))
  have hm : Measurable (fun z : X × OriginLabel × Y ↦ (z.2.1, z.2.2)) :=
    measurable_snd.fst.prodMk measurable_snd.snd
  have hμ_sing : ∀ (ℓ : OriginLabel) (y : Y),
      μ.real {(ℓ, y)} = jointLabelObsReal embed φ ρ emit ℓ y :=
    jointStepPMF_labelObs_real embed hφ0 hφ1 ρ emit
  have hsnd : ∀ y : Y, μ.snd.real {y} = obsMarginalReal embed φ ρ emit y := by
    intro y
    have hpre : Prod.snd ⁻¹' ({y} : Set Y) =
        ⋃ ℓ ∈ (Finset.univ : Finset OriginLabel), ({(ℓ, y)} : Set (OriginLabel × Y)) := by
      ext ⟨ℓ', y'⟩
      cases ℓ' <;> simp [eq_comm]
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
      MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), OriginLabel.sum_eq_add]
    simp only [← Measure.real_def, hμ_sing, obsMarginalReal_eq_add]
  rw [stepUnlinkabilityEntropy, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [OriginLabel.sum_eq_add, hμ_sing .rose y, hμ_sing .blue y, hsnd y]
  set a := jointLabelObsReal embed φ ρ emit .rose y
  set b := jointLabelObsReal embed φ ρ emit .blue y
  set s := obsMarginalReal embed φ ρ emit y
  have hs : s = a + b := rfl
  by_cases hs0 : s = 0
  · have ha0 : a = 0 := le_antisymm
      (hs0 ▸ le_add_of_nonneg_right (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .blue y))
      (jointLabelObsReal_nonneg embed hφ0 hφ1 ρ emit .rose y)
    have hb0 : b = 0 := by linarith
    simp [hs0, ha0, hb0]
  · have hp : posteriorRoseReal embed φ ρ emit y = a / s := rfl
    have h1p : 1 - a / s = b / s := by rw [one_sub_div hs0, hs]; ring
    rw [hp, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1p, Real.negMulLog, Real.negMulLog]
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · exact absurd (hs.trans (by simp [ha0, hb0])) hs0
    · simp only [ha0, zero_div, zero_mul, Real.log_zero, mul_zero, zero_add]
      rw [Real.log_div hs0 hb0, Real.log_div hb0 hs0]
      field_simp [hs0]
      ring
    · simp only [hb0, zero_div, zero_mul, Real.log_zero, mul_zero, add_zero]
      rw [Real.log_div hs0 ha0, Real.log_div ha0 hs0]
      field_simp [hs0]
      ring
    · rw [Real.log_div hs0 ha0, Real.log_div ha0 hs0, Real.log_div hs0 hb0, Real.log_div hb0 hs0]
      field_simp [hs0]
      ring

end SingleStepEntropy

/-! ### 4. Multi-Step Unlinkability Chain Rule and Step-Independence Decomposition -/

section MultiStep

variable {Ω Y₀ : Type*} [MeasurableSpace Ω] [Fintype Y₀] [MeasurableSpace Y₀]
  [MeasurableSingletonClass Y₀]

private def piProdMeasurableEquiv (m : ℕ) :
    (∀ _ : Fin m, OriginLabel × Y₀) ≃ᵐ
      (∀ _ : Fin m, OriginLabel) × (∀ _ : Fin m, Y₀) where
  toFun f := (fun k ↦ (f k).1, fun k ↦ (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- Multi-step unlinkability criterion $H(\ell_1, \dots, \ell_m \mid \mathbf{Y}_1, \dots,
\mathbf{Y}_m)$ (with $m = N - 1$ steps) in nats, matching Section 4.1 (`dft:unlink_g1`). -/
def multiStepUnlinkability {m : ℕ} (L : Fin m → Ω → OriginLabel) (Y : Fin m → Ω → Y₀)
    (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal (fun ω (k : Fin m) ↦ L k ω) (fun ω (k : Fin m) ↦ Y k ω) P

omit [MeasurableSingletonClass Y₀] in
lemma multiStepUnlinkability_def {m : ℕ} (L : Fin m → Ω → OriginLabel) (Y : Fin m → Ω → Y₀)
    (P : Measure Ω) :
    multiStepUnlinkability L Y P =
      InformationTheory.condEntropyRVReal (fun ω (k : Fin m) ↦ L k ω)
        (fun ω (k : Fin m) ↦ Y k ω) P := by
  unfold multiStepUnlinkability; rfl

/-- Chain-rule difference identity matching Eq. `(eqn:HMM_cond_02)`:
$$H(\ell_1, \dots, \ell_m \mid \mathbf{Y}_1, \dots, \mathbf{Y}_m) =
H(\ell_1, \dots, \ell_m, \mathbf{Y}_1, \dots, \mathbf{Y}_m) -
H(\mathbf{Y}_1, \dots, \mathbf{Y}_m).$$ -/
theorem multiStepUnlinkability_eq_sub {m : ℕ} {L : Fin m → Ω → OriginLabel} {Y : Fin m → Ω → Y₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hL : ∀ k, Measurable (L k))
    (hY : ∀ k, Measurable (Y k)) :
    multiStepUnlinkability L Y P =
      InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (fun k : Fin m ↦ L k ω, fun k : Fin m ↦ Y k ω)) P -
      InformationTheory.shannonEntropyRVReal (fun ω (k : Fin m) ↦ Y k ω) P := by
  have hLm : AEMeasurable (fun ω (k : Fin m) ↦ L k ω) P :=
    (Measurable.of_eval hL).aemeasurable
  have hYm : AEMeasurable (fun ω (k : Fin m) ↦ Y k ω) P :=
    (Measurable.of_eval hY).aemeasurable
  have hchain := InformationTheory.shannonEntropyRVReal_prod_eq_right hLm hYm
  rw [multiStepUnlinkability]
  linarith

/-- General upper bound for arbitrary (possibly correlated) hidden Markov chains:
$$H(\ell_1, \dots, \ell_m \mid \mathbf{Y}_1, \dots, \mathbf{Y}_m) \le
\sum_{k : \mathrm{Fin}\, m} H(\ell_k \mid \mathbf{Y}_k).$$ -/
theorem multiStepUnlinkability_le_sum {m : ℕ} {L : Fin m → Ω → OriginLabel} {Y : Fin m → Ω → Y₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hL : ∀ k, Measurable (L k))
    (hY : ∀ k, Measurable (Y k)) :
    multiStepUnlinkability L Y P ≤
      ∑ k : Fin m, InformationTheory.condEntropyRVReal (L k) (Y k) P := by
  have hjoint : InformationTheory.shannonEntropyRVReal
      (fun ω (k : Fin m) ↦ (L k ω, Y k ω)) P =
      InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (fun k : Fin m ↦ L k ω, fun k : Fin m ↦ Y k ω)) P :=
    (InformationTheory.shannonEntropyRVReal_comp_equiv (piProdMeasurableEquiv m)
      (Measurable.of_eval fun k ↦ (hL k).prodMk (hY k)).aemeasurable).symm
  have hpi_LY := InformationTheory.shannonEntropyRVReal_pi_fin
    (P := P) (U := fun k ω ↦ (L k ω, Y k ω)) (fun k ↦ ((hL k).prodMk (hY k)).aemeasurable)
  have hpi_Y := InformationTheory.shannonEntropyRVReal_pi_fin
    (P := P) (U := Y) (fun k ↦ (hY k).aemeasurable)
  have hstep : ∀ k : Fin m,
      InformationTheory.condEntropyRVReal (fun ω ↦ (L k ω, Y k ω))
        (fun ω (j : Fin k.val) ↦ (L ⟨j.val, j.isLt.trans k.isLt⟩ ω,
          Y ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P ≤
      InformationTheory.condEntropyRVReal (Y k)
        (fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) P +
      InformationTheory.condEntropyRVReal (L k) (Y k) P := by
    intro k
    let histLY := fun ω (j : Fin k.val) ↦
      (L ⟨j.val, j.isLt.trans k.isLt⟩ ω, Y ⟨j.val, j.isLt.trans k.isLt⟩ ω)
    let histY := fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω
    have hhistLY : AEMeasurable histLY P :=
      (Measurable.of_eval fun j ↦ (hL _).prodMk (hY _)).aemeasurable
    have hhistY : AEMeasurable histY P :=
      (Measurable.of_eval fun j ↦ hY _).aemeasurable
    rw [InformationTheory.condEntropyRVReal_prod_left
      (hL k).aemeasurable (hY k).aemeasurable hhistLY]
    have h1 : InformationTheory.condEntropyRVReal (Y k) histLY P ≤
        InformationTheory.condEntropyRVReal (Y k) histY P := by
      have hproj : histY = (fun f (j : Fin k.val) ↦ (f j).2) ∘ histLY := rfl
      rw [hproj]
      exact InformationTheory.condEntropyRVReal_le_comp_right (hY k).aemeasurable hhistLY
        Measurable.of_discrete
    have h2 : InformationTheory.condEntropyRVReal (L k) (fun ω ↦ (Y k ω, histLY ω)) P ≤
        InformationTheory.condEntropyRVReal (L k) (Y k) P := by
      have hproj : Y k = Prod.fst ∘ (fun ω ↦ (Y k ω, histLY ω)) := rfl
      rw [hproj]
      exact InformationTheory.condEntropyRVReal_le_comp_right (hL k).aemeasurable
        ((hY k).aemeasurable.prodMk hhistLY) measurable_fst
    linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ hstep k)
  rw [Finset.sum_add_distrib, ← hpi_Y, ← hpi_LY, hjoint] at hsum
  rw [multiStepUnlinkability_eq_sub hL hY]
  linarith

/-- **Lemma `lmm:unlk_entr` (independent-step exact decomposition, Eq. `(eqn:HMM_cond_01)`)**:
When the step pairs $(\ell_k, \mathbf{Y}_k)_{k \in \mathrm{Fin}\, m}$ are mutually independent
(in particular, when the hidden states $\mathbf{X}_k$ are independent or deterministic as in
Corollary `cor:dist_dg_01`), multi-step unlinkability equals the sum of single-step conditional
entropies:
$$H(\ell_1, \dots, \ell_m \mid \mathbf{Y}_1, \dots, \mathbf{Y}_m) =
\sum_{k : \mathrm{Fin}\, m} H(\ell_k \mid \mathbf{Y}_k).$$ -/
theorem multiStepUnlinkability_eq_sum_of_indep {m : ℕ} {L : Fin m → Ω → OriginLabel}
    {Y : Fin m → Ω → Y₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hL : ∀ k, Measurable (L k)) (hY : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (L k ω, Y k ω)) P) :
    multiStepUnlinkability L Y P =
      ∑ k : Fin m, InformationTheory.condEntropyRVReal (L k) (Y k) P := by
  have hindepY : iIndepFun Y P := hindep.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hpi_LY := InformationTheory.shannonEntropyRVReal_pi_fin
    (P := P) (U := fun k ω ↦ (L k ω, Y k ω)) (fun k ↦ ((hL k).prodMk (hY k)).aemeasurable)
  have hpi_Y := InformationTheory.shannonEntropyRVReal_pi_fin
    (P := P) (U := Y) (fun k ↦ (hY k).aemeasurable)
  have hjoint : InformationTheory.shannonEntropyRVReal
      (fun ω (k : Fin m) ↦ (L k ω, Y k ω)) P =
      InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (fun k : Fin m ↦ L k ω, fun k : Fin m ↦ Y k ω)) P :=
    (InformationTheory.shannonEntropyRVReal_comp_equiv (piProdMeasurableEquiv m)
      (Measurable.of_eval fun k ↦ (hL k).prodMk (hY k)).aemeasurable).symm
  have hdisj : ∀ k : Fin m,
      Disjoint ({k} : Finset (Fin m))
        (Finset.univ.image fun j : Fin k.val ↦ (⟨j.val, j.isLt.trans k.isLt⟩ : Fin m)) := by
    intro k
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨j, _, hj⟩
    have hval : j.val = k.val := congrArg Fin.val hj
    omega
  have hterm_LY : ∀ k : Fin m,
      InformationTheory.condEntropyRVReal (fun ω ↦ (L k ω, Y k ω))
        (fun ω (j : Fin k.val) ↦ (L ⟨j.val, j.isLt.trans k.isLt⟩ ω,
          Y ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ (L k ω, Y k ω)) P := by
    intro k
    rw [InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff
      ((hL k).prodMk (hY k)).aemeasurable
      (Measurable.of_eval fun j ↦ (hL _).prodMk (hY _)).aemeasurable]
    let S : Finset (Fin m) := {k}
    let T : Finset (Fin m) :=
      Finset.univ.image fun j : Fin k.val ↦ (⟨j.val, j.isLt.trans k.isLt⟩ : Fin m)
    exact (ProbabilityTheory.iIndepFun.indepFun_finset S T (hdisj k) hindep
      fun i ↦ (hL i).prodMk (hY i)).comp
      (Measurable.of_discrete :
        Measurable fun (g : S → OriginLabel × Y₀) ↦ g ⟨k, Finset.mem_singleton_self k⟩)
      (Measurable.of_discrete :
        Measurable fun (g : T → OriginLabel × Y₀) (j : Fin k.val) ↦
          g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hterm_Y : ∀ k : Fin m,
      InformationTheory.condEntropyRVReal (Y k)
        (fun ω (j : Fin k.val) ↦ Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) P =
      InformationTheory.shannonEntropyRVReal (Y k) P := by
    intro k
    rw [InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff (hY k).aemeasurable
      (Measurable.of_eval fun j ↦ hY _).aemeasurable]
    let S : Finset (Fin m) := {k}
    let T : Finset (Fin m) :=
      Finset.univ.image fun j : Fin k.val ↦ (⟨j.val, j.isLt.trans k.isLt⟩ : Fin m)
    exact (ProbabilityTheory.iIndepFun.indepFun_finset S T (hdisj k) hindepY hY).comp
      (Measurable.of_discrete :
        Measurable fun (g : S → Y₀) ↦ g ⟨k, Finset.mem_singleton_self k⟩)
      (Measurable.of_discrete :
        Measurable fun (g : T → Y₀) (j : Fin k.val) ↦
          g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hchain_step : ∀ k : Fin m,
      InformationTheory.shannonEntropyRVReal (fun ω ↦ (L k ω, Y k ω)) P =
      InformationTheory.shannonEntropyRVReal (Y k) P +
        InformationTheory.condEntropyRVReal (L k) (Y k) P :=
    fun k ↦ InformationTheory.shannonEntropyRVReal_prod_eq_right
      (hL k).aemeasurable (hY k).aemeasurable
  rw [multiStepUnlinkability_eq_sub hL hY, ← hjoint, hpi_LY, hpi_Y]
  simp_rw [hterm_LY, hterm_Y, hchain_step, Finset.sum_add_distrib]
  ring

/-- Two-step ($N = 3$, $m = 2$) specialization of `multiStepUnlinkability_eq_sum_of_indep`,
matching Eq. `(eqn:HMM_cond_06)`. -/
theorem twoStepUnlinkability_eq_sum_of_indep {L : Fin 2 → Ω → OriginLabel} {Y : Fin 2 → Ω → Y₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hL : ∀ k, Measurable (L k))
    (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun (fun k ω ↦ (L k ω, Y k ω)) P) :
    multiStepUnlinkability L Y P =
      InformationTheory.condEntropyRVReal (L 0) (Y 0) P +
        InformationTheory.condEntropyRVReal (L 1) (Y 1) P := by
  rw [multiStepUnlinkability_eq_sum_of_indep hL hY hindep, Fin.sum_univ_two]

end MultiStep

/-! ### 4b. Multi-Step HMM Joint Distribution (`fig:markov`, Sections 3.2 & 4.1) -/

section HMMJoint

lemma sum_markovChainWeight {X₀ : Type*} [Fintype X₀] (ρ₀ : PMF X₀)
    (T : X₀ → PMF X₀) :
    ∀ n : ℕ, ∑ x : Fin (n + 1) → X₀,
      ρ₀ (x 0) * ∏ k : Fin n, T (x k.castSucc) (x k.succ) = 1 := by
  intro n
  induction n with
  | zero =>
    have heq : ∑ x : Fin 1 → X₀,
        ρ₀ (x 0) * ∏ k : Fin 0, T (x k.castSucc) (x k.succ) = ∑ a : X₀, ρ₀ a := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact (Equiv.funUnique (Fin 1) X₀).sum_comp ρ₀
    rw [heq]
    have h1 : (∑' a : X₀, ρ₀ a) = 1 := ρ₀.tsum_coe
    rwa [tsum_eq_sum (fun a ha ↦ absurd (Finset.mem_univ a) ha)] at h1
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ X₀)).sum_comp, Fintype.sum_prod_type_right]
    have hterm : ∀ y : Fin (n + 1) → X₀,
        (∑ a : X₀, ρ₀ (Fin.snocEquiv (fun _ ↦ X₀) (a, y) 0) *
          ∏ k : Fin (n + 1),
            T (Fin.snocEquiv (fun _ ↦ X₀) (a, y) k.castSucc)
              (Fin.snocEquiv (fun _ ↦ X₀) (a, y) k.succ)) =
          ρ₀ (y 0) * ∏ k : Fin n, T (y k.castSucc) (y k.succ) := by
      intro y
      have hsnoc0 : ∀ a : X₀, Fin.snocEquiv (fun _ ↦ X₀) (a, y) 0 = y 0 := fun a ↦ by
        simp only [Fin.snocEquiv_apply]
        exact Fin.snoc_castSucc (α := fun _ ↦ X₀) a y 0
      have hprod : ∀ a : X₀,
          (∏ k : Fin (n + 1),
            T (Fin.snocEquiv (fun _ ↦ X₀) (a, y) k.castSucc)
              (Fin.snocEquiv (fun _ ↦ X₀) (a, y) k.succ)) =
          (∏ k : Fin n, T (y k.castSucc) (y k.succ)) * T (y (Fin.last n)) a := fun a ↦ by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snocEquiv_apply]
        congr 1
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          have h1 : Fin.snoc (α := fun _ ↦ X₀) y a k.castSucc.castSucc = y k.castSucc :=
            Fin.snoc_castSucc (α := fun _ ↦ X₀) a y k.castSucc
          have h2 : Fin.snoc (α := fun _ ↦ X₀) y a k.castSucc.succ = y k.succ := by
            change Fin.snoc (α := fun _ ↦ X₀) y a k.succ.castSucc = y k.succ
            exact Fin.snoc_castSucc (α := fun _ ↦ X₀) a y k.succ
          change T (Fin.snoc (α := fun _ ↦ X₀) y a k.castSucc.castSucc)
              (Fin.snoc (α := fun _ ↦ X₀) y a k.castSucc.succ) = _
          rw [h1, h2]
        · have h1 : Fin.snoc (α := fun _ ↦ X₀) y a (Fin.last n).castSucc = y (Fin.last n) :=
            Fin.snoc_castSucc (α := fun _ ↦ X₀) a y (Fin.last n)
          have h2 : Fin.snoc (α := fun _ ↦ X₀) y a (Fin.last n).succ = a := by
            change Fin.snoc (α := fun _ ↦ X₀) y a (Fin.last (n + 1)) = a
            exact Fin.snoc_last (α := fun _ ↦ X₀) a y
          change T (Fin.snoc (α := fun _ ↦ X₀) y a (Fin.last n).castSucc)
              (Fin.snoc (α := fun _ ↦ X₀) y a (Fin.last n).succ) = _
          rw [h1, h2]
      simp_rw [hsnoc0, hprod, ← mul_assoc, ← Finset.mul_sum]
      have hT : ∑ a : X₀, T (y (Fin.last n)) a = 1 := by
        have h1 : (∑' a : X₀, T (y (Fin.last n)) a) = 1 := (T _).tsum_coe
        rwa [tsum_eq_sum (fun a ha ↦ absurd (Finset.mem_univ a) ha)] at h1
      rw [hT, mul_one]
    simp_rw [hterm]
    exact ih

/-- Joint distribution of a time-homogeneous finite-state Markov trajectory
$\mathbf{X}_0, \dots, \mathbf{X}_{m-1}$ with initial prior $\rho_0$ and transition kernel
$T(\mathbf{x}_i \to \mathbf{x}_{i+1}) = \Pr(\mathbf{X}_{i+1} \mid \mathbf{X}_i)$, matching
Section 3.2 (`fig:markov`) and Section 4.1. -/
def markovChainPMF : (m : ℕ) → {X₀ : Type*} → [Fintype X₀] → PMF X₀ → (X₀ → PMF X₀) →
    PMF (Fin m → X₀)
  | 0, _, _, _, _ => PMF.ofFintype (fun _ ↦ 1) (by simp)
  | n + 1, _, _, ρ₀, T =>
    PMF.ofFintype (fun x ↦ ρ₀ (x 0) * ∏ k : Fin n, T (x k.castSucc) (x k.succ))
      (sum_markovChainWeight ρ₀ T n)

@[simp] lemma markovChainPMF_succ_apply {n : ℕ} {X₀ : Type*} [Fintype X₀] (ρ₀ : PMF X₀)
    (T : X₀ → PMF X₀) (x : Fin (n + 1) → X₀) :
    markovChainPMF (n + 1) ρ₀ T x = ρ₀ (x 0) * ∏ k : Fin n, T (x k.castSucc) (x k.succ) := by
  simp [markovChainPMF]

/-- Full multi-step HMM joint distribution over hidden trajectory $\mathbf{X}$, origin labels
$\ell$, and observable CAM pairs $\mathbf{Y}$:
$$\Pr(\mathbf{X} = \mathbf{x}, \ell = \boldsymbol{\ell}, \mathbf{Y} = \mathbf{y}) =
P_X(\mathbf{x}) \prod_{k \in \mathrm{Fin}\, m} \Pr(\ell_k)\,
\Pr(\mathbf{Y}_k = \mathbf{y}_k \mid \mathbf{X}_{k,\ell_k}).$$ -/
def hmmJointPMF {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)] {Y E : Type*} [Fintype Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (P_X : PMF (∀ k : Fin m, X k)) (emit : Fin m → E × E → PMF Y) :
    PMF ((∀ k : Fin m, X k) × (Fin m → OriginLabel) × (Fin m → Y)) :=
  PMF.ofFintype (fun z ↦
    P_X z.1 * ∏ k : Fin m, labelWeight φ (z.2.1 k) *
      emit k (labelledState (z.2.1 k) (embed k (z.1 k))) (z.2.2 k))
    (by
      have hstep : ∀ (x : ∀ k, X k),
          (∑ p : (Fin m → OriginLabel) × (Fin m → Y),
            ∏ k : Fin m, labelWeight φ (p.1 k) *
              emit k (labelledState (p.1 k) (embed k (x k))) (p.2 k)) = 1 := by
        intro x
        let e : (Fin m → OriginLabel × Y) ≃ (Fin m → OriginLabel) × (Fin m → Y) :=
          ⟨fun f ↦ (fun k ↦ (f k).1, fun k ↦ (f k).2), fun p k ↦ (p.1 k, p.2 k),
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← e.sum_comp]
        change ∑ f : Fin m → OriginLabel × Y,
            ∏ k : Fin m, (fun k (q : OriginLabel × Y) ↦
              labelWeight φ q.1 * emit k (labelledState q.1 (embed k (x k))) q.2) k (f k) = 1
        rw [← Fintype.prod_sum
          (fun k (q : OriginLabel × Y) ↦
            labelWeight φ q.1 * emit k (labelledState q.1 (embed k (x k))) q.2)]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        have hemit : ∀ ℓ : OriginLabel,
            ∑ y : Y, emit k (labelledState ℓ (embed k (x k))) y = 1 := fun ℓ ↦ by
          have h1 : (∑' y : Y, emit k (labelledState ℓ (embed k (x k))) y) = 1 :=
            (emit _ _).tsum_coe
          rwa [tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy)] at h1
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hemit, mul_one]
        exact sum_labelWeight hφ0 hφ1
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hstep, mul_one]
      have h1 : (∑' x : ∀ k, X k, P_X x) = 1 := P_X.tsum_coe
      rwa [tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)] at h1)

@[simp] lemma hmmJointPMF_apply {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)] {Y E : Type*}
    [Fintype Y] (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (P_X : PMF (∀ k : Fin m, X k)) (emit : Fin m → E × E → PMF Y)
    (x : ∀ k : Fin m, X k) (ℓ : Fin m → OriginLabel) (y : Fin m → Y) :
    hmmJointPMF embed hφ0 hφ1 P_X emit (x, ℓ, y) =
      P_X x * ∏ k : Fin m, labelWeight φ (ℓ k) *
        emit k (labelledState (ℓ k) (embed k (x k))) (y k) := by
  simp [hmmJointPMF]

/-- Single-step `(ℓ_k, Y_k)` PMF induced by conditioning `hmmJointPMF` on a deterministic
trajectory `x₀`. -/
def hmmStepPairPMF {m : ℕ} {X : Fin m → Type*} {Y E : Type*} [Fintype Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) (k : Fin m) :
    PMF (OriginLabel × Y) :=
  PMF.ofFintype
    (fun q ↦ labelWeight φ q.1 * emit k (labelledState q.1 (embed k (x₀ k))) q.2)
    (by
      have hemit : ∀ ℓ : OriginLabel,
          ∑ y : Y, emit k (labelledState ℓ (embed k (x₀ k))) y = 1 := fun ℓ ↦ by
        have h1 : (∑' y : Y, emit k (labelledState ℓ (embed k (x₀ k))) y) = 1 := (emit _ _).tsum_coe
        rwa [tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy)] at h1
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hemit, mul_one]
      exact sum_labelWeight hφ0 hφ1)

@[simp] lemma hmmStepPairPMF_apply {m : ℕ} {X : Fin m → Type*} {Y E : Type*} [Fintype Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) (k : Fin m)
    (ℓ : OriginLabel) (y : Y) :
    hmmStepPairPMF embed hφ0 hφ1 x₀ emit k (ℓ, y) =
      labelWeight φ ℓ * emit k (labelledState ℓ (embed k (x₀ k))) y := by
  simp [hmmStepPairPMF]

lemma hmmJointPMF_pure_map_pi {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    {Y E : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) :
    (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure.map
        (fun z k ↦ (z.2.1 k, z.2.2 k)) =
      Measure.pi (fun k ↦ (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure) := by
  classical
  refine Measure.ext_of_singleton fun g ↦ ?_
  have hm : Measurable
      (fun (z : (∀ k, X k) × (Fin m → OriginLabel) × (Fin m → Y)) k ↦ (z.2.1 k, z.2.2 k)) :=
    Measurable.of_discrete
  rw [Measure.map_apply hm (measurableSet_singleton g), PMF.toMeasure_apply_fintype,
    Measure.pi_singleton]
  have hpre : (fun (z : (∀ k, X k) × (Fin m → OriginLabel) × (Fin m → Y)) k ↦
      (z.2.1 k, z.2.2 k)) ⁻¹' {g} =
      ((Finset.univ.image
        (fun x : ∀ k, X k ↦ (x, (fun k ↦ (g k).1, fun k ↦ (g k).2))) :
        Finset ((∀ k, X k) × (Fin m → OriginLabel) × (Fin m → Y))) : Set _) := by
    ext ⟨x, ℓ, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro hg
      exact ⟨x, rfl, funext fun k ↦ (congrArg Prod.fst (congrFun hg k)).symm,
        funext fun k ↦ (congrArg Prod.snd (congrFun hg k)).symm⟩
    · rintro ⟨x', rfl, hℓ, hy⟩
      funext k
      exact Prod.ext (congrFun hℓ k).symm (congrFun hy k).symm
  rw [hpre, Finset.sum_indicator_subset _ (Finset.subset_univ _),
    Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
  simp only [hmmJointPMF_apply, PMF.pure_apply]
  rw [Finset.sum_eq_single x₀]
  · simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [(hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure_apply_singleton _
      (measurableSet_singleton _), hmmStepPairPMF_apply]
  · intro x _ hx
    simp [hx]
  · intro hx
    exact absurd (Finset.mem_univ x₀) hx

/-- Under a deterministic hidden trajectory `PMF.pure x₀`, the step pairs `(ℓ_k, Y_k)` of
`hmmJointPMF` are mutually independent (`cor:dist_dg_01`). -/
theorem hmmJointPMF_pure_indep {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    {Y E : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) :
    iIndepFun (fun (k : Fin m)
        (z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) ↦ (z.2.1 k, z.2.2 k))
      (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure := by
  let P := (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure
  let π : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) → Fin m → OriginLabel × Y :=
    fun z k ↦ (z.2.1 k, z.2.2 k)
  have hpi : P.map π = Measure.pi (fun k ↦ (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure) :=
    hmmJointPMF_pure_map_pi embed hφ0 hφ1 x₀ emit
  have hmeas_eval : ∀ k : Fin m, Measurable (fun g : Fin m → OriginLabel × Y ↦ g k) :=
    measurable_pi_apply
  have hindep_pi : iIndepFun (fun (k : Fin m) (g : Fin m → OriginLabel × Y) ↦ g k) (P.map π) := by
    rw [hpi]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun k ↦ (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure)
      (fun _ ↦ measurable_id.aemeasurable)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep_pi ⊢
  intro S sets hsets
  have hmπ : Measurable π := Measurable.of_discrete
  have h_eq : ∀ i ∈ S,
      P ((fun z ↦ (z.2.1 i, z.2.2 i)) ⁻¹' sets i) =
        (P.map π) ((fun g : Fin m → OriginLabel × Y ↦ g i) ⁻¹' sets i) := fun i hi ↦ by
    symm
    rw [Measure.map_apply hmπ (hmeas_eval i (hsets i hi))]
    rfl
  have hmS : MeasurableSet (⋂ i ∈ S, (fun g : Fin m → OriginLabel × Y ↦ g i) ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ hmeas_eval i (hsets i hi)
  have h_inter :
      P (⋂ i ∈ S, (fun z ↦ (z.2.1 i, z.2.2 i)) ⁻¹' sets i) =
        (P.map π) (⋂ i ∈ S, (fun g : Fin m → OriginLabel × Y ↦ g i) ⁻¹' sets i) := by
    symm
    rw [Measure.map_apply hmπ hmS]
    congr 1
    ext z
    simp [π]
  rw [h_inter, Finset.prod_congr rfl h_eq]
  exact hindep_pi S hsets

/-- Single-step conditional entropy of `(ℓ_k, Y_k)` in `hmmJointPMF` with deterministic trajectory
`PMF.pure x₀` equals `stepUnlinkabilityEntropy` at `PMF.pure (x₀ k)`. -/
theorem hmmJointPMF_pure_step_condEntropy {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    {Y E : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) (k : Fin m) :
    InformationTheory.condEntropyRVReal
        (fun z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) ↦ z.2.1 k)
        (fun z ↦ z.2.2 k)
        (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure =
      stepUnlinkabilityEntropy (embed k) hφ0 hφ1 (PMF.pure (x₀ k)) (emit k) := by
  classical
  let P := (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure
  let π : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) → Fin m → OriginLabel × Y :=
    fun z j ↦ (z.2.1 j, z.2.2 j)
  have hmπ : Measurable π := Measurable.of_discrete
  have hmap_k : P.map (fun z ↦ (z.2.1 k, z.2.2 k)) =
      (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure := by
    have hcomp : (fun z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y) ↦
        (z.2.1 k, z.2.2 k)) = Function.eval k ∘ π := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k) hmπ,
      hmmJointPMF_pure_map_pi embed hφ0 hφ1 x₀ emit,
      (MeasureTheory.measurePreserving_eval
        (fun j ↦ (hmmStepPairPMF embed hφ0 hφ1 x₀ emit j).toMeasure) k).map_eq]
  have hsingle_k :
      (jointStepPMF (embed k) hφ0 hφ1 (PMF.pure (x₀ k)) (emit k)).toMeasure.map
          (fun z ↦ (z.2.1, z.2.2)) =
        (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure := by
    refine Measure.ext_of_singleton fun ⟨ℓ, y⟩ ↦ ?_
    have hreal :
        ((jointStepPMF (embed k) hφ0 hφ1 (PMF.pure (x₀ k)) (emit k)).toMeasure.map
          (fun z ↦ (z.2.1, z.2.2))).real {(ℓ, y)} =
          (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure.real {(ℓ, y)} := by
      rw [jointStepPMF_labelObs_real (embed k) hφ0 hφ1 (PMF.pure (x₀ k)) (emit k) ℓ y,
        Measure.real, (hmmStepPairPMF embed hφ0 hφ1 x₀ emit k).toMeasure_apply_singleton _
          (measurableSet_singleton _),
        hmmStepPairPMF_apply]
      cases ℓ <;>
        · simp only [jointLabelObsReal, PMF.pure_apply, labelWeight, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hφ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hφ1)]
          rw [Finset.sum_eq_single (x₀ k)]
          · simp; ring
          · intro x _ hx; simp [hx]
          · intro hx; exact absurd (Finset.mem_univ (x₀ k)) hx
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  rw [InformationTheory.condEntropyRVReal_def, hmap_k, ← hsingle_k,
    ← InformationTheory.condEntropyRVReal_def, ← stepUnlinkabilityEntropy_def]

/-- Multi-step unlinkability of `hmmJointPMF` under a deterministic hidden trajectory
`PMF.pure x₀` decomposes additively as the sum of single-step unlinkability entropies
(`cor:dist_dg_01`). -/
theorem hmmJointPMF_pure_multiStepUnlinkability {m : ℕ} {X : Fin m → Type*} [∀ k, Fintype (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSingletonClass (X k)]
    {Y E : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (embed : ∀ k, X k → E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (x₀ : ∀ k : Fin m, X k) (emit : Fin m → E × E → PMF Y) :
    multiStepUnlinkability
        (fun k (z : (∀ j, X j) × (Fin m → OriginLabel) × (Fin m → Y)) ↦ z.2.1 k)
        (fun k z ↦ z.2.2 k)
        (hmmJointPMF embed hφ0 hφ1 (PMF.pure x₀) emit).toMeasure =
      ∑ k : Fin m, stepUnlinkabilityEntropy (embed k) hφ0 hφ1 (PMF.pure (x₀ k)) (emit k) := by
  rw [multiStepUnlinkability_eq_sum_of_indep (fun _ ↦ Measurable.of_discrete)
    (fun _ ↦ Measurable.of_discrete) (hmmJointPMF_pure_indep embed hφ0 hφ1 x₀ emit)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hmmJointPMF_pure_step_condEntropy embed hφ0 hφ1 x₀ emit k

end HMMJoint

/-! ### 5. Counterexample to Unconditional Additivity in Correlated HMMs (`lmm:unlk_entr`) -/

section Counterexample

/-- Sample space $\Omega = \mathrm{Bool} \times \mathrm{OriginLabel} \times \mathrm{OriginLabel}$
encoding $(X_1, \ell_1, \ell_2)$ for a 2-state, 2-step correlated HMM where $X_2 = X_1$,
$X_1 \sim \mathrm{Bernoulli}(1/2)$, $\ell_1, \ell_2 \stackrel{\text{i.i.d.}}{\sim}
\mathrm{Bernoulli}(1/2)$, and $Y_k = X_k \oplus \mathbf{1}_{\ell_k = \mathcal{B}}$. -/
abbrev CorrelatedHMMOmega := Bool × OriginLabel × OriginLabel

/-- Observation process $Y_k = X_k \oplus \mathbf{1}_{\ell_k = \mathcal{B}}$ ($k \in \{0, 1\}$)
for the 2-state, 2-step correlated HMM counterexample. -/
def correlatedHMMObs (k : Fin 2) (ω : CorrelatedHMMOmega) : Bool :=
  let ℓ := if k = 0 then ω.2.1 else ω.2.2
  xor ω.1 (ℓ == .blue)

/-- Label process $\ell_k$ ($k \in \{0, 1\}$) for the 2-state, 2-step correlated HMM
counterexample. -/
def correlatedHMMLabel (k : Fin 2) (ω : CorrelatedHMMOmega) : OriginLabel :=
  if k = 0 then ω.2.1 else ω.2.2

/-- Uniform probability mass function on the $8$-element sample space `CorrelatedHMMOmega`. -/
def correlatedHMMPMF : PMF CorrelatedHMMOmega :=
  PMF.ofFintype (fun _ ↦ (8 : ℝ≥0∞)⁻¹) (by
    have hcard : Fintype.card CorrelatedHMMOmega = 8 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma correlatedHMM_pair_real (k : Fin 2) (ℓ : OriginLabel) (y : Bool) :
    ((correlatedHMMPMF.toMeasure.map fun ω ↦ (correlatedHMMLabel k ω, correlatedHMMObs k ω)).real
      {(ℓ, y)}) = 1 / 4 := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_apply_fintype]
  have hsum : ∑ x : CorrelatedHMMOmega,
      ((fun ω ↦ (correlatedHMMLabel k ω, correlatedHMMObs k ω)) ⁻¹' {(ℓ, y)}).indicator
        (fun _ ↦ (8 : ℝ≥0∞)⁻¹) x = (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ := by
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    fin_cases k <;> cases ℓ <;> cases y <;> decide
  have hcoe : (⇑correlatedHMMPMF : CorrelatedHMMOmega → ℝ≥0∞) = fun _ ↦ (8 : ℝ≥0∞)⁻¹ := rfl
  rw [hcoe, hsum]
  norm_num

private lemma correlatedHMM_single_step_entropy (k : Fin 2) :
    InformationTheory.condEntropyRVReal (correlatedHMMLabel k) (correlatedHMMObs k)
      correlatedHMMPMF.toMeasure = Real.log 2 := by
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  have hsnd : ∀ y : Bool,
      ((correlatedHMMPMF.toMeasure.map
        fun ω ↦ (correlatedHMMLabel k ω, correlatedHMMObs k ω)).snd.real {y}) = 1 / 2 := by
    intro y
    have hpre : Prod.snd ⁻¹' ({y} : Set Bool) =
        ⋃ ℓ ∈ (Finset.univ : Finset OriginLabel), ({(ℓ, y)} : Set (OriginLabel × Bool)) := by
      ext ⟨ℓ', y'⟩
      cases ℓ' <;> simp [eq_comm]
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton y), hpre,
      MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), OriginLabel.sum_eq_add]
    simp only [← Measure.real_def, correlatedHMM_pair_real]
    norm_num
  have hdiv : ((1 / 2 : ℝ) / (1 / 4 : ℝ)) = 2 := by norm_num
  simp only [Fintype.sum_bool, OriginLabel.sum_eq_add, correlatedHMM_pair_real, hsnd, hdiv]
  ring

private lemma correlatedHMM_joint_pair_real (ℓ : Fin 2 → OriginLabel) (y : Fin 2 → Bool) :
    ((correlatedHMMPMF.toMeasure.map fun ω ↦
      (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)).real {(ℓ, y)}) =
    if (xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue)) then 1 / 8 else 0 := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_apply_fintype]
  have hsum : ∑ x : CorrelatedHMMOmega,
      ((fun ω ↦ (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)) ⁻¹'
        {(ℓ, y)}).indicator (fun _ ↦ (8 : ℝ≥0∞)⁻¹) x =
      if (xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue)) then (8 : ℝ≥0∞)⁻¹ else 0 := by
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · have hcard : (Finset.univ.filter fun ω : CorrelatedHMMOmega ↦
          (fun k ↦ correlatedHMMLabel k ω) = ℓ ∧ (fun k ↦ correlatedHMMObs k ω) = y).card = 1 := by
        revert ℓ y h; decide
      simp only [Prod.mk.injEq]; rw [hcard]; simp
    · have hcard : (Finset.univ.filter fun ω : CorrelatedHMMOmega ↦
          (fun k ↦ correlatedHMMLabel k ω) = ℓ ∧ (fun k ↦ correlatedHMMObs k ω) = y).card = 0 := by
        revert ℓ y h; decide
      simp only [Prod.mk.injEq]; rw [hcard]; simp
  have hcoe : (⇑correlatedHMMPMF : CorrelatedHMMOmega → ℝ≥0∞) = fun _ ↦ (8 : ℝ≥0∞)⁻¹ := rfl
  rw [hcoe, hsum]
  split_ifs <;> norm_num

private lemma correlatedHMM_joint_snd_real (y : Fin 2 → Bool) :
    ((correlatedHMMPMF.toMeasure.map fun ω ↦
      (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)).snd.real {y}) = 1 / 4 := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton y),
    Measure.map_apply Measurable.of_discrete
      (measurableSet_preimage measurable_snd (measurableSet_singleton y)),
    PMF.toMeasure_apply_fintype]
  have hsum : ∑ x : CorrelatedHMMOmega,
      ((fun ω ↦ (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)) ⁻¹'
        (Prod.snd ⁻¹' {y})).indicator (fun _ ↦ (8 : ℝ≥0∞)⁻¹) x =
      (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ := by
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    revert y; decide
  have hcoe : (⇑correlatedHMMPMF : CorrelatedHMMOmega → ℝ≥0∞) = fun _ ↦ (8 : ℝ≥0∞)⁻¹ := rfl
  rw [hcoe, hsum]
  norm_num

private lemma correlatedHMM_joint_entropy :
    multiStepUnlinkability correlatedHMMLabel correlatedHMMObs correlatedHMMPMF.toMeasure =
      Real.log 2 := by
  rw [multiStepUnlinkability, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyReal_def]
  have hinner : ∀ y : Fin 2 → Bool,
      (∑ ℓ : Fin 2 → OriginLabel,
        ((correlatedHMMPMF.toMeasure.map fun ω ↦
          (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)).real {(ℓ, y)}) *
          Real.log (((correlatedHMMPMF.toMeasure.map fun ω ↦
            (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)).snd.real {y}) /
            ((correlatedHMMPMF.toMeasure.map fun ω ↦
              (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)).real {(ℓ, y)}))) =
      Real.log 2 / 4 := by
    intro y
    simp only [correlatedHMM_joint_pair_real, correlatedHMM_joint_snd_real]
    have hdiv : ((1 / 4 : ℝ) / (1 / 8 : ℝ)) = 2 := by norm_num
    have hcard : (Finset.univ.filter fun ℓ : Fin 2 → OriginLabel ↦
        xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue)).card = 2 := by
      revert y; decide
    have hsum : (∑ ℓ : Fin 2 → OriginLabel,
        (if xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue) then (1 / 8 : ℝ) else 0) *
          Real.log ((1 / 4 : ℝ) /
            if xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue) then (1 / 8 : ℝ) else 0)) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 2 → OriginLabel ↦
          xor (y 0) (ℓ 0 == .blue) = xor (y 1) (ℓ 1 == .blue)), (1 / 8 : ℝ) * Real.log 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs with h
      · rw [hdiv]
      · simp
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ]
  have hcardY : Fintype.card (Fin 2 → Bool) = 4 := by decide
  rw [hcardY, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Counterexample to Lemma `lmm:unlk_entr` without step independence**: in a 2-state, 2-step
HMM with persistent hidden state $X_2 = X_1 \sim \mathrm{Bernoulli}(1/2)$, uniform labels
$\ell_1, \ell_2 \sim \mathrm{Bernoulli}(1/2)$, and deterministic emissions $Y_k = X_k \oplus
\mathbf{1}_{\ell_k = \mathcal{B}}$, each single-step conditional entropy is $\log 2$ ($1$ bit),
so their sum is $2 \log 2$, whereas the joint conditional entropy is only $\log 2$ ($1$ bit)
because $\ell_1 \oplus \ell_2 = Y_1 \oplus Y_2$. -/
theorem correlatedHMMCounterexample_strict_lt :
    multiStepUnlinkability correlatedHMMLabel correlatedHMMObs correlatedHMMPMF.toMeasure <
      InformationTheory.condEntropyRVReal (correlatedHMMLabel 0) (correlatedHMMObs 0)
        correlatedHMMPMF.toMeasure +
      InformationTheory.condEntropyRVReal (correlatedHMMLabel 1) (correlatedHMMObs 1)
        correlatedHMMPMF.toMeasure := by
  rw [correlatedHMM_joint_entropy, correlatedHMM_single_step_entropy 0,
    correlatedHMM_single_step_entropy 1]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Stationary 2-state Markov hidden-trajectory prior $X_0 \sim \mathrm{Bernoulli}(1/2)$,
$X_1 = X_0$ (`markovChainPMF` with identity transition kernel), realizing the correlated HMM
counterexample inside `hmmJointPMF`. -/
def correlatedHMMHiddenPMF : PMF (Fin 2 → Bool) :=
  markovChainPMF 2
    (PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      rw [Fintype.sum_bool, ← two_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)))
    (fun b ↦ PMF.pure b)

/-- Hidden-state embedding for the 2-state correlated HMM counterexample (`X^A ∩ X^B = {0, 1}`):
`false ↦ (0, 1)` and `true ↦ (1, 0)` in `ℤ × ℤ`. -/
def correlatedHMMEmbed (_ : Fin 2) (b : Bool) : ℤ × ℤ :=
  if b then (1, 0) else (0, 1)

/-- Deterministic emission kernel $\mathbf{Y}_k = \mathbf{1}_{\mathbf{X}_{k,\ell_k}.1 = 1}$ for
the 2-state correlated HMM counterexample. -/
def correlatedHMMEmit (_ : Fin 2) (u : ℤ × ℤ) : PMF Bool :=
  PMF.pure (u.1 == 1)

private lemma correlatedHMMEmit_labelled (k : Fin 2) (b : Bool) (ℓ : OriginLabel) (y : Bool) :
    correlatedHMMEmit k (labelledState ℓ (correlatedHMMEmbed k b)) y =
      if xor b (ℓ == .blue) = y then 1 else 0 := by
  cases b <;> cases ℓ <;> cases y <;>
    simp [correlatedHMMEmit, correlatedHMMEmbed, labelledState, PMF.pure_apply]

/-- The ad-hoc counterexample `(correlatedHMMLabel, correlatedHMMObs)` under `correlatedHMMPMF` has
the exact same joint distribution on `(Fin 2 → OriginLabel) × (Fin 2 → Bool)` as the genuine
2-state stationary Markov HMM `hmmJointPMF` with `correlatedHMMHiddenPMF`, `φ = 1/2`,
`correlatedHMMEmbed`, and `correlatedHMMEmit`. -/
theorem correlatedHMM_eq_hmmJointPMF :
    correlatedHMMPMF.toMeasure.map
        (fun ω ↦ (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω)) =
      (hmmJointPMF correlatedHMMEmbed (φ := 1 / 2) (by norm_num) (by norm_num)
        correlatedHMMHiddenPMF correlatedHMMEmit).toMeasure.map (fun z ↦ (z.2.1, z.2.2)) := by
  refine Measure.ext_of_singleton fun ⟨ℓ, y⟩ ↦ ?_
  have hreal :
      (correlatedHMMPMF.toMeasure.map
          (fun ω ↦ (fun k ↦ correlatedHMMLabel k ω, fun k ↦ correlatedHMMObs k ω))).real
          {(ℓ, y)} =
        ((hmmJointPMF correlatedHMMEmbed (φ := 1 / 2) (by norm_num) (by norm_num)
          correlatedHMMHiddenPMF correlatedHMMEmit).toMeasure.map
          (fun z ↦ (z.2.1, z.2.2))).real {(ℓ, y)} := by
    rw [correlatedHMM_joint_pair_real ℓ y, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (ℓ, y)),
      PMF.toMeasure_apply_fintype]
    have hpre :
        (fun z : (Fin 2 → Bool) × (Fin 2 → OriginLabel) × (Fin 2 → Bool) ↦ (z.2.1, z.2.2)) ⁻¹'
          {(ℓ, y)} =
          ((Finset.univ.image (fun x : Fin 2 → Bool ↦ (x, ℓ, y)) :
            Finset ((Fin 2 → Bool) × (Fin 2 → OriginLabel) × (Fin 2 → Bool))) : Set _) := by
      ext ⟨x, ℓ', y'⟩
      simp [eq_comm]
    rw [hpre, Finset.sum_indicator_subset _ (Finset.subset_univ _),
      Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1),
      ENNReal.toReal_sum (fun x _ ↦ (hmmJointPMF _ _ _ _ _).apply_ne_top _)]
    have hhalf : labelWeight (1 / 2 : ℝ) (ℓ 0) = (2 : ℝ≥0∞)⁻¹ ∧
        labelWeight (1 / 2 : ℝ) (ℓ 1) = (2 : ℝ≥0∞)⁻¹ := by
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have h1sub : ENNReal.ofReal (1 - 1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h12]
      refine ⟨?_, ?_⟩
      · cases ℓ 0
        · exact h12
        · exact h1sub
      · cases ℓ 1
        · exact h12
        · exact h1sub
    let eBool : Bool × Bool ≃ (Fin 2 → Bool) :=
      ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
        fun f ↦ funext fun k ↦ by fin_cases k <;> rfl⟩
    rw [← eBool.sum_comp, Fintype.sum_prod_type]
    have heval : ∀ b₁ b₂ : Bool,
        (hmmJointPMF correlatedHMMEmbed (φ := 1 / 2) (by norm_num) (by norm_num)
          correlatedHMMHiddenPMF correlatedHMMEmit (eBool (b₁, b₂), ℓ, y)).toReal =
          if b₁ = b₂ ∧ xor b₁ (ℓ 0 == .blue) = y 0 ∧ xor b₂ (ℓ 1 == .blue) = y 1 then
            (1 / 8 : ℝ)
          else 0 := by
      intro b₁ b₂
      simp only [hmmJointPMF_apply, Fin.prod_univ_two, correlatedHMMHiddenPMF,
        markovChainPMF_succ_apply, Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        PMF.ofFintype_apply, PMF.pure_apply, hhalf.1, hhalf.2, correlatedHMMEmit_labelled, eBool,
        Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h12 : b₁ = b₂
      · subst h12
        by_cases h0 : xor b₁ (ℓ 0 == .blue) = y 0 <;>
          by_cases h1 : xor b₁ (ℓ 1 == .blue) = y 1 <;>
          simp [h0, h1]
        norm_num
      · simp [h12, Ne.symm h12]
    simp_rw [heval, Fintype.sum_bool]
    cases hℓ0 : ℓ 0 <;> cases hℓ1 : ℓ 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- The genuine 2-state stationary Markov HMM realization of `correlatedHMMPMF` strictly violates
unconditional step-entropy additivity:
$H(\ell_0, \ell_1 \mid \mathbf{Y}_0, \mathbf{Y}_1) < H(\ell_0 \mid \mathbf{Y}_0) +
H(\ell_1 \mid \mathbf{Y}_1)$. -/
theorem correlatedHMM_hmmJointPMF_strict_lt :
    let P := (hmmJointPMF correlatedHMMEmbed (φ := 1 / 2) (by norm_num) (by norm_num)
      correlatedHMMHiddenPMF correlatedHMMEmit).toMeasure
    multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k) P <
      InformationTheory.condEntropyRVReal (fun z ↦ z.2.1 0) (fun z ↦ z.2.2 0) P +
      InformationTheory.condEntropyRVReal (fun z ↦ z.2.1 1) (fun z ↦ z.2.2 1) P := by
  intro P
  have hlaw := correlatedHMM_eq_hmmJointPMF
  have hjoint : multiStepUnlinkability (fun k z ↦ z.2.1 k) (fun k z ↦ z.2.2 k) P =
      multiStepUnlinkability correlatedHMMLabel correlatedHMMObs correlatedHMMPMF.toMeasure := by
    rw [multiStepUnlinkability, multiStepUnlinkability,
      InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyRVReal_def]
    congr 1
    exact hlaw.symm
  have hstep : ∀ k : Fin 2,
      InformationTheory.condEntropyRVReal (fun z ↦ z.2.1 k) (fun z ↦ z.2.2 k) P =
        InformationTheory.condEntropyRVReal (correlatedHMMLabel k) (correlatedHMMObs k)
          correlatedHMMPMF.toMeasure := by
    intro k
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyRVReal_def]
    congr 1
    have hcomp1 : (fun z : (Fin 2 → Bool) × (Fin 2 → OriginLabel) × (Fin 2 → Bool) ↦
        (z.2.1 k, z.2.2 k)) =
        (fun p : (Fin 2 → OriginLabel) × (Fin 2 → Bool) ↦ (p.1 k, p.2 k)) ∘
          (fun z ↦ (z.2.1, z.2.2)) := rfl
    have hcomp2 : (fun ω : CorrelatedHMMOmega ↦
        (correlatedHMMLabel k ω, correlatedHMMObs k ω)) =
        (fun p : (Fin 2 → OriginLabel) × (Fin 2 → Bool) ↦ (p.1 k, p.2 k)) ∘
          (fun ω ↦ (fun j ↦ correlatedHMMLabel j ω, fun j ↦ correlatedHMMObs j ω)) := rfl
    rw [hcomp1, hcomp2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hlaw]
  rw [hjoint, hstep 0, hstep 1]
  exact correlatedHMMCounterexample_strict_lt

end Counterexample

end Papers.arxiv_2301_04130

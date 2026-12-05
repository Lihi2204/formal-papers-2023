module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Bayesian Learning for Dynamic Inference: Posterior Loss and Offline Definitions

This module formalizes the posterior-averaged single-round loss $\tilde{\ell}$ and the offline
learning primitives, estimation strategy types, posterior belief map $\pi_m$, joint trajectory
laws, and offline inference loss functionals for `arXiv:2301.00032v1` (*Bayesian Learning for
Dynamic Inference*, Aolin Xu and Peng Guan).

## Main declarations

* `Papers.«arxiv-2301.00032».posteriorExpectedLoss`: posterior-averaged single-round loss
  $\tilde{\ell}(\pi, x, \hat y) = \int_{\mathsf{W}} \int_{\mathsf{Y}} \pi(\mathrm{d}w)\,
  P_{Y|X,W}(\mathrm{d}y \mid x, w)\, \ell(x, y, \hat y)$.
* `Papers.«arxiv-2301.00032».OfflineStrategy` and
  `Papers.«arxiv-2301.00032».MarkovOfflineStrategy`: general history-dependent and belief-Markov
  offline-learned estimation strategies for $n$-round dynamic inference with an $m$-sample dataset.
* `Papers.«arxiv-2301.00032».offlinePosterior`, `Papers.«arxiv-2301.00032».offlineMeasure`,
  `Papers.«arxiv-2301.00032».offlineInferenceLoss`, and
  `Papers.«arxiv-2301.00032».offlineReducedLoss`: posterior parameter belief given $Z^m$, joint law
  of $(W, Z^m, X^n, Y^n, \widehat{Y}^n)$, original inference loss, and posterior-reduced loss $J$.

## Source correspondence

* `BL_DI_v1.tex`, Section 3 (`sec:offline`), Definition 1 (lines 256–258), Eq. `eq:problem_LDI`
  (line 277), Eq. `eq:def_tilde_ell` (line 292), Eq. `eq:def_inf_loss` (line 315).

## Formalization notes

None in this module; see `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`) for
attainment conditions on non-compact estimate spaces in downstream optimization results.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Posterior-averaged single-round loss $\tilde{\ell}$ -/

section PosteriorExpectedLossBasic

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]

/-- The posterior-averaged single-round loss
$\tilde{\ell}(\pi, x, \hat y) = \int_{\mathsf{W}} \int_{\mathsf{Y}} \pi(\mathrm{d}w)\,
P_{Y|X,W}(\mathrm{d}y \mid x, w)\, \ell(x, y, \hat y)$ from Eq. (8) (`eq:def_tilde_ell`). -/
def posteriorExpectedLoss (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) : ℝ :=
  ∫ w, (∫ y, ℓ (x, y, yhat) ∂ P_YXW (x, w)) ∂ (π : Measure W)

lemma posteriorExpectedLoss_def (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ) :
    posteriorExpectedLoss P_YXW ℓ =
      fun (π : ProbabilityMeasure W) x yhat ↦
        ∫ w, (∫ y, ℓ (x, y, yhat) ∂ P_YXW (x, w)) ∂ (π : Measure W) := by
  rfl

@[simp]
lemma posteriorExpectedLoss_apply (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    posteriorExpectedLoss P_YXW ℓ π x yhat =
      ∫ w, (∫ y, ℓ (x, y, yhat) ∂ P_YXW (x, w)) ∂ (π : Measure W) := by
  rfl

/-- Uniform bound $|\tilde{\ell}(\pi, x, \hat y)| \le M$ from $|\ell(x, y, \hat y)| \le M$. -/
theorem abs_posteriorExpectedLoss_le (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    |posteriorExpectedLoss P_YXW ℓ π x yhat| ≤ M := by
  rw [posteriorExpectedLoss_apply, ← Real.norm_eq_abs]
  have h1 : ∀ w : W, ‖∫ y, ℓ (x, y, yhat) ∂ P_YXW (x, w)‖ ≤ M := by
    intro w
    refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · exact Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact hM (x, y, yhat)
    · simp
  refine (norm_integral_le_of_norm_le_const (C := M) (Filter.Eventually.of_forall h1)).trans ?_
  simp

/-- Expresses $\tilde{\ell}(\pi, x, \hat y)$ as a single integral against the semidirect product
$(\pi : \mathrm{Measure}\; W) \otimes_m (w \mapsto P_{Y|X,W}(x, w))$. -/
theorem posteriorExpectedLoss_eq_integral_compProd (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] {ℓ : X × Y × YHat → ℝ} (π : ProbabilityMeasure W) (x : X) (yhat : YHat)
    (hInt : Integrable (fun wy : W × Y ↦ ℓ (x, wy.2, yhat))
      ((π : Measure W) ⊗ₘ P_YXW.comap (fun w : W ↦ (x, w))
        (measurable_const.prodMk measurable_id))) :
    posteriorExpectedLoss P_YXW ℓ π x yhat =
      ∫ wy, ℓ (x, wy.2, yhat)
        ∂ ((π : Measure W) ⊗ₘ P_YXW.comap (fun w : W ↦ (x, w))
          (measurable_const.prodMk measurable_id)) := by
  symm
  simpa [posteriorExpectedLoss_apply] using Measure.integral_compProd hInt

end PosteriorExpectedLossBasic

section PosteriorExpectedLossMeasurable

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Joint measurability of $(x, w, \hat y) \mapsto \int_{\mathsf{Y}} \ell(x, y, \hat y)\,
P_{Y|X,W}(\mathrm{d}y \mid x, w)$. -/
lemma measurable_innerExpectedLoss (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) :
    Measurable (fun p : X × W × YHat ↦ ∫ y, ℓ (p.1, y, p.2.2) ∂ P_YXW (p.1, p.2.1)) := by
  let κ : Kernel (X × W × YHat) Y := P_YXW.comap (fun p : X × W × YHat ↦ (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hsm : StronglyMeasurable (fun q : (X × W × YHat) × Y ↦ ℓ (q.1.1, q.2, q.1.2.2)) :=
    (hℓ.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_snd.comp measurable_snd).comp measurable_fst)))
      ).stronglyMeasurable
  exact (hsm.integral_kernel_prod_right' (κ := κ)).measurable

/-- Joint measurability of $(\pi, x, \hat y) \mapsto \tilde{\ell}(\pi, x, \hat y)$. -/
@[fun_prop]
theorem measurable_posteriorExpectedLoss (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) :
    Measurable (fun p : ProbabilityMeasure W × X × YHat ↦
      posteriorExpectedLoss P_YXW ℓ p.1 p.2.1 p.2.2) := by
  let κW : Kernel (ProbabilityMeasure W × X × YHat) W :=
    (TauCeti.Probability.samplingKernel W).comap Prod.fst measurable_fst
  have hinner : Measurable (fun q : (ProbabilityMeasure W × X × YHat) × W ↦
      ∫ y, ℓ (q.1.2.1, y, q.1.2.2) ∂ P_YXW (q.1.2.1, q.2)) :=
    (measurable_innerExpectedLoss P_YXW hℓ).comp
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
        (measurable_snd.prodMk
          (((measurable_snd.comp measurable_snd).comp measurable_fst))))
  have hmeas := (hinner.stronglyMeasurable.integral_kernel_prod_right' (κ := κW)).measurable
  simpa only [κW, Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply,
    posteriorExpectedLoss_apply] using hmeas

end PosteriorExpectedLossMeasurable

/-! ### Offline-learned estimation strategies and trajectory measures (Section 3) -/

section OfflineProjections

/-- Sample space $W \times Z^m \times (X \times Y \times \widehat{Y})^n$ of an $n$-round offline
dynamic inference trajectory. -/
abbrev OfflineSample (W Z X Y YHat : Type*) (m n : ℕ) : Type _ :=
  W × (Fin m → Z) × (Fin n → X × Y × YHat)

variable {W Z X Y YHat : Type*}

/-- Parameter coordinate $W$ on `OfflineSample`. -/
def offlineW {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) : W := ω.1

/-- Training dataset coordinate $Z^m$ on `OfflineSample`. -/
def offlineZ {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) : Fin m → Z := ω.2.1

/-- Round-`i` observation $X_i$ on `OfflineSample`. -/
def offlineX {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) : X := (ω.2.2 i).1

/-- Round-`i` latent quantity $Y_i$ on `OfflineSample`. -/
def offlineY {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) : Y := (ω.2.2 i).2.1

/-- Round-`i` estimate $\widehat{Y}_i$ on `OfflineSample`. -/
def offlineYHat {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) : YHat := (ω.2.2 i).2.2

@[simp]
lemma offlineW_apply {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) :
    offlineW ω = ω.1 := by rfl

@[simp]
lemma offlineZ_apply {m n : ℕ} (ω : OfflineSample W Z X Y YHat m n) :
    offlineZ ω = ω.2.1 := by rfl

@[simp]
lemma offlineX_apply {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) :
    offlineX i ω = (ω.2.2 i).1 := by rfl

@[simp]
lemma offlineY_apply {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) :
    offlineY i ω = (ω.2.2 i).2.1 := by rfl

@[simp]
lemma offlineYHat_apply {m n : ℕ} (i : Fin n) (ω : OfflineSample W Z X Y YHat m n) :
    offlineYHat i ω = (ω.2.2 i).2.2 := by rfl

end OfflineProjections

section OfflineStrategies

/-- An offline-learned estimation strategy with an $m$-sample training dataset for an $n$-round
dynamic inference (`BL_DI_v1.tex`, Definition 1, lines 256–258). In round `i : Fin n`, the
estimator maps `(Z^m, X^{i+1}, YHat^i)` to an estimate in `YHat`. Setting `Z = X × YHat` recovers
the literal domain `(X × YHat)^m` of Definition 1, while `Z = X × Y` covers the imitation-learning
dataset of lines 250–254. -/
@[ext]
structure OfflineStrategy (Z X YHat : Type*) [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace YHat] (m n : ℕ) where
  /-- Round-`i` estimator mapping `(Z^m, X^{i+1}, YHat^i)` to `YHat`. -/
  estimator : (i : Fin n) → ((Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) → YHat
  /-- Measurability of each round's estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- Truncates an $(n + 1)$-round offline strategy to its first $n$ rounds. -/
def OfflineStrategy.init {Z X YHat : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace YHat] {m n : ℕ} (ψ : OfflineStrategy Z X YHat m (n + 1)) :
    OfflineStrategy Z X YHat m n where
  estimator i := ψ.estimator i.castSucc
  measurable_estimator i := ψ.measurable_estimator i.castSucc

@[simp]
lemma OfflineStrategy.init_estimator {Z X YHat : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace YHat] {m n : ℕ} (ψ : OfflineStrategy Z X YHat m (n + 1)) (i : Fin n) :
    ψ.init.estimator i = ψ.estimator i.castSucc := by
  rfl

/-- Truncates an $n$-round offline strategy to its first $k \le n$ rounds. -/
def OfflineStrategy.take {Z X YHat : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace YHat] {m n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ψ : OfflineStrategy Z X YHat m n) : OfflineStrategy Z X YHat m k where
  estimator i := ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  measurable_estimator i := ψ.measurable_estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

@[simp]
lemma OfflineStrategy.take_estimator {Z X YHat : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace YHat] {m n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ψ : OfflineStrategy Z X YHat m n) (i : Fin k) :
    (ψ.take k hk).estimator i = ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rfl

/-- A Markov offline-learned estimation strategy $\bar{\psi}_m^n = (\bar{\psi}_{m,1}, \ldots,
\bar{\psi}_{m,n})$, where each estimator $\bar{\psi}_{m,i} : \Delta \times \mathsf{X} \to
\widehat{\mathsf{Y}}$ depends only on the posterior parameter belief $\pi_m$ and current
observation $X_i$ (`BL_DI_v1.tex`, lines 349–350). -/
@[ext]
structure MarkovOfflineStrategy (W X YHat : Type*) [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] (n : ℕ) where
  /-- Round-`i` belief-Markov estimator mapping `(π_m, X_i)` to `YHat`. -/
  estimator : Fin n → ProbabilityMeasure W × X → YHat
  /-- Measurability of each round's Markov estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- Truncates an $(n + 1)$-round Markov offline strategy to its first $n$ rounds. -/
def MarkovOfflineStrategy.init {W X YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovOfflineStrategy W X YHat (n + 1)) :
    MarkovOfflineStrategy W X YHat n where
  estimator i := ψ.estimator i.castSucc
  measurable_estimator i := ψ.measurable_estimator i.castSucc

@[simp]
lemma MarkovOfflineStrategy.init_estimator {W X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (ψ : MarkovOfflineStrategy W X YHat (n + 1)) (i : Fin n) :
    ψ.init.estimator i = ψ.estimator i.castSucc := by
  rfl

/-- The posterior parameter distribution $\pi_m(z^m) = \mathbb{P}[W \in \cdot \mid Z^m = z^m] \in
\Delta$ obtained from prior `P_W` and training channel `P_ZW` via `ProbabilityTheory.posterior`. -/
def offlinePosterior {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {m : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW] :
    (Fin m → Z) → ProbabilityMeasure W :=
  (P_ZW†P_W).probabilityMeasure

lemma offlinePosterior_def {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {m : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW] :
    offlinePosterior P_W P_ZW = (P_ZW†P_W).probabilityMeasure := by
  rfl

@[simp]
lemma offlinePosterior_toMeasure {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {m : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (z : Fin m → Z) :
    (offlinePosterior P_W P_ZW z : Measure W) = (P_ZW†P_W) z :=
  Kernel.probabilityMeasure_toMeasure (P_ZW†P_W) z

@[fun_prop]
lemma measurable_offlinePosterior {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {m : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW] :
    Measurable (offlinePosterior P_W P_ZW) :=
  Kernel.measurable_probabilityMeasure (P_ZW†P_W)

/-- Views a Markov offline-learned strategy $\bar{\psi}_m^n$ as an `OfflineStrategy` via
$\widehat{Y}_i = \bar{\psi}_{m,i}(\pi_m(Z^m), X_i)$. -/
def MarkovOfflineStrategy.toOfflineStrategy {W Z X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace YHat] {m n : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z)) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (ψ : MarkovOfflineStrategy W X YHat n) : OfflineStrategy Z X YHat m n where
  estimator i p := ψ.estimator i (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last i.1))
  measurable_estimator i :=
    (ψ.measurable_estimator i).comp
      (((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk
        ((measurable_pi_apply (Fin.last i.1)).comp (measurable_fst.comp measurable_snd)))

@[simp]
lemma MarkovOfflineStrategy.toOfflineStrategy_estimator {W Z X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace YHat] {m n : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z)) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (p : (Fin m → Z) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) :
    (ψ.toOfflineStrategy P_W P_ZW).estimator i p =
      ψ.estimator i (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last i.1)) := by
  rfl

/-- Replaces round `r` of an `OfflineStrategy` by a Markov estimator
$\bar{\varphi} : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$. -/
def OfflineStrategy.replaceAtMarkov {W Z X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace YHat] {m n : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z)) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (ψ : OfflineStrategy Z X YHat m n) (r : Fin n)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ) :
    OfflineStrategy Z X YHat m n where
  estimator i :=
    if i = r then
      fun p ↦ φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last i.1))
    else
      ψ.estimator i
  measurable_estimator i := by
    by_cases h : i = r
    · subst h
      simp only [↓reduceIte]
      exact hφ.comp
        (((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk
          ((measurable_pi_apply (Fin.last i.1)).comp (measurable_fst.comp measurable_snd)))
    · simp only [h, ↓reduceIte]
      exact ψ.measurable_estimator i

@[simp]
lemma OfflineStrategy.replaceAtMarkov_estimator_self {W Z X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace YHat] {m n : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z)) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (ψ : OfflineStrategy Z X YHat m n) (r : Fin n)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ)
    (p : (Fin m → Z) × (Fin (r.1 + 1) → X) × (Fin r.1 → YHat)) :
    (ψ.replaceAtMarkov P_W P_ZW r φ hφ).estimator r p =
      φ (offlinePosterior P_W P_ZW p.1, p.2.1 (Fin.last r.1)) := by
  simp [OfflineStrategy.replaceAtMarkov]

@[simp]
lemma OfflineStrategy.replaceAtMarkov_estimator_ne {W Z X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace YHat] {m n : ℕ}
    (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z)) [StandardBorelSpace W] [Nonempty W]
    [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (ψ : OfflineStrategy Z X YHat m n) {i r : Fin n} (hir : i ≠ r)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ) :
    (ψ.replaceAtMarkov P_W P_ZW r φ hφ).estimator i = ψ.estimator i := by
  simp [OfflineStrategy.replaceAtMarkov, hir]

end OfflineStrategies

section OfflineMeasure

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

@[fun_prop]
lemma measurable_offlineW {m n : ℕ} :
    Measurable (offlineW (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) (n := n)) :=
  measurable_fst

@[fun_prop]
lemma measurable_offlineZ {m n : ℕ} :
    Measurable (offlineZ (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) (n := n)) :=
  measurable_fst.comp measurable_snd

@[fun_prop]
lemma measurable_offlineX {m n : ℕ} (i : Fin n) :
    Measurable (offlineX (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) i) :=
  measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

@[fun_prop]
lemma measurable_offlineY {m n : ℕ} (i : Fin n) :
    Measurable (offlineY (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) i) :=
  (measurable_fst.comp measurable_snd).comp
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

@[fun_prop]
lemma measurable_offlineYHat {m n : ℕ} (i : Fin n) :
    Measurable (offlineYHat (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) i) :=
  (measurable_snd.comp measurable_snd).comp
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

/-- Observation kernel from an $n$-round offline prefix into round `n + 1`. -/
def offlineNextObsKernel {m : ℕ} (P_X1 : Measure X) :
    ∀ {n : ℕ}, (Fin n → Kernel (X × YHat) X) →
      Kernel (OfflineSample W Z X Y YHat m n) X
  | 0, _ => Kernel.const _ P_X1
  | k + 1, K_X =>
      (K_X (Fin.last k)).comap
        (fun ω : OfflineSample W Z X Y YHat m (k + 1) ↦
          ((ω.2.2 (Fin.last k)).1, (ω.2.2 (Fin.last k)).2.2))
        (by
          have hlast : Measurable (fun ω : OfflineSample W Z X Y YHat m (k + 1) ↦
              ω.2.2 (Fin.last k)) :=
            (measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)
          exact (measurable_fst.comp hlast).prodMk
            ((measurable_snd.comp measurable_snd).comp hlast))

@[simp]
lemma offlineNextObsKernel_zero {m : ℕ} (P_X1 : Measure X) (K_X : Fin 0 → Kernel (X × YHat) X) :
    offlineNextObsKernel (W := W) (Z := Z) (Y := Y) (m := m) P_X1 K_X = Kernel.const _ P_X1 := by
  rfl

@[simp]
lemma offlineNextObsKernel_succ_apply {m k : ℕ} (P_X1 : Measure X)
    (K_X : Fin (k + 1) → Kernel (X × YHat) X)
    (ω : OfflineSample W Z X Y YHat m (k + 1)) :
    offlineNextObsKernel P_X1 K_X ω =
      K_X (Fin.last k) ((ω.2.2 (Fin.last k)).1, (ω.2.2 (Fin.last k)).2.2) := by
  rfl

instance instIsMarkovKernelOfflineNextObsKernel {m n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (offlineNextObsKernel (W := W) (Z := Z) (Y := Y) (m := m) P_X1 K_X) := by
  cases n with
  | zero =>
    rw [offlineNextObsKernel_zero]
    infer_instance
  | succ k =>
    unfold offlineNextObsKernel
    infer_instance

private lemma measurable_snoc_obs {n : ℕ} :
    Measurable (fun p : (Fin n → X × Y × YHat) × X ↦
      Fin.snoc (α := fun _ ↦ X) (fun j : Fin n ↦ (p.1 j).1) p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)

private lemma measurable_snoc_triple {m n : ℕ} :
    Measurable (fun p : OfflineSample W Z X Y YHat m n × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk <|
    ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk ?_
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp ((measurable_snd.comp measurable_snd).comp measurable_fst)

/-- One-round kernel generating `(X_{n+1}, Y_{n+1}, YHat_{n+1})` from an $n$-round
offline prefix. -/
def offlineStepKernel {m n : ℕ} (P_X1 : Measure X) (K_X : Fin n → Kernel (X × YHat) X)
    (P_YXW : Kernel (X × W) Y)
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) :
    Kernel (OfflineSample W Z X Y YHat m n) (X × Y × YHat) :=
  let κX := offlineNextObsKernel (W := W) (Z := Z) (Y := Y) (m := m) P_X1 K_X
  let yhatFn : OfflineSample W Z X Y YHat m n × X → YHat := fun p ↦
    ψ_last (p.1.2.1,
      Fin.snoc (α := fun _ ↦ X) (fun j ↦ (p.1.2.2 j).1) p.2,
      fun j ↦ (p.1.2.2 j).2.2)
  have hyhat : Measurable yhatFn := by
    have hsnoc : Measurable (fun p : OfflineSample W Z X Y YHat m n × X ↦
        Fin.snoc (α := fun _ ↦ X) (fun j ↦ (p.1.2.2 j).1) p.2) :=
      measurable_snoc_obs.comp
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    have hyhist : Measurable (fun p : OfflineSample W Z X Y YHat m n × X ↦
        fun j : Fin n ↦ (p.1.2.2 j).2.2) :=
      Measurable.of_eval fun j ↦
        (measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply j).comp ((measurable_snd.comp measurable_snd).comp measurable_fst))
    exact hψ.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
      (hsnoc.prodMk hyhist))
  let κYZ : Kernel (OfflineSample W Z X Y YHat m n × X) (Y × YHat) :=
    (P_YXW.comap (fun p : OfflineSample W Z X Y YHat m n × X ↦ (p.2, p.1.1))
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) ×ₖ
      Kernel.deterministic yhatFn hyhat
  κX ⊗ₖ κYZ

instance instIsMarkovKernelOfflineStepKernel {m n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) :
    IsMarkovKernel (offlineStepKernel P_X1 K_X P_YXW ψ_last hψ) := by
  unfold offlineStepKernel
  infer_instance

/-- Fiber kernel generating `(Y_{n+1}, YHat_{n+1})` given an $n$-round offline prefix `ω` and
current observation `x`. -/
def offlineYZKernel {m n : ℕ} (P_YXW : Kernel (X × W) Y)
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) (ω : OfflineSample W Z X Y YHat m n) :
    Kernel X (Y × YHat) :=
  have hyhat_x : Measurable (fun x : X ↦
      ψ_last (ω.2.1, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (ω.2.2 j).1) x,
        fun j ↦ (ω.2.2 j).2.2)) :=
    hψ.comp <| measurable_const.prodMk <|
      (measurable_snoc_obs.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const
  (P_YXW.comap (fun x : X ↦ (x, ω.1)) (measurable_id.prodMk measurable_const)) ×ₖ
    Kernel.deterministic
      (fun x : X ↦ ψ_last (ω.2.1, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (ω.2.2 j).1) x,
        fun j ↦ (ω.2.2 j).2.2))
      hyhat_x

instance instIsMarkovKernelOfflineYZKernel {m n : ℕ} (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) (ω : OfflineSample W Z X Y YHat m n) :
    IsMarkovKernel (offlineYZKernel P_YXW ψ_last hψ ω) := by
  unfold offlineYZKernel
  infer_instance

@[simp]
lemma offlineYZKernel_apply {m n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) (ω : OfflineSample W Z X Y YHat m n) (x : X) :
    offlineYZKernel P_YXW ψ_last hψ ω x =
      (P_YXW (x, ω.1)).prod
        (Measure.dirac (ψ_last (ω.2.1, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (ω.2.2 j).1) x,
          fun j ↦ (ω.2.2 j).2.2))) := by
  simp [offlineYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]

theorem offlineStepKernel_apply {m n : ℕ} (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin m → Z) × (Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) (ω : OfflineSample W Z X Y YHat m n) :
    offlineStepKernel P_X1 K_X P_YXW ψ_last hψ ω =
      (offlineNextObsKernel P_X1 K_X ω) ⊗ₘ offlineYZKernel P_YXW ψ_last hψ ω := by
  unfold offlineStepKernel
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hfibre :
      (((P_YXW.comap (fun p : OfflineSample W Z X Y YHat m n × X ↦ (p.2, p.1.1))
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) ×ₖ
        Kernel.deterministic
          (fun p : OfflineSample W Z X Y YHat m n × X ↦
            ψ_last (p.1.2.1, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (p.1.2.2 j).1) p.2,
              fun j ↦ (p.1.2.2 j).2.2))
          (by
            have hsnoc : Measurable (fun p : OfflineSample W Z X Y YHat m n × X ↦
                Fin.snoc (α := fun _ ↦ X) (fun j ↦ (p.1.2.2 j).1) p.2) :=
              measurable_snoc_obs.comp
                (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
            have hyhist : Measurable (fun p : OfflineSample W Z X Y YHat m n × X ↦
                fun j : Fin n ↦ (p.1.2.2 j).2.2) :=
              Measurable.of_eval fun j ↦
                (measurable_snd.comp measurable_snd).comp
                  ((measurable_pi_apply j).comp
                    ((measurable_snd.comp measurable_snd).comp measurable_fst))
            exact hψ.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
              (hsnoc.prodMk hyhist)))) (ω, x)) =
        offlineYZKernel P_YXW ψ_last hψ ω x := by
    simp [offlineYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]
  rw [hfibre]

/-- Joint probability measure of `(W, Z^m, (X_i, Y_i, YHat_i)_{i < n})` under an $n$-round
offline-learned estimation strategy `ψ`. -/
def offlineMeasure {m : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) :
    ∀ {n : ℕ}, OfflineStrategy Z X YHat m n →
      (Fin (n - 1) → Kernel (X × YHat) X) → Measure (OfflineSample W Z X Y YHat m n)
  | 0, _, _ =>
      (P_W ⊗ₘ P_ZW).map (fun wz : W × (Fin m → Z) ↦ (wz.1, wz.2, Fin.elim0))
  | n + 1, ψ, K_X =>
      let μ_prev := offlineMeasure P_W P_ZW P_X1 P_YXW ψ.init
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)
      let κ := offlineStepKernel P_X1 K_X P_YXW (ψ.estimator (Fin.last n))
        (ψ.measurable_estimator (Fin.last n))
      (μ_prev ⊗ₘ κ).map (fun p ↦
        (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2))

lemma offlineMeasure_zero {m : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y)
    (ψ : OfflineStrategy Z X YHat m 0) (K_X : Fin 0 → Kernel (X × YHat) X) :
    offlineMeasure (Y := Y) P_W P_ZW P_X1 P_YXW ψ K_X =
      (P_W ⊗ₘ P_ZW).map (fun wz : W × (Fin m → Z) ↦ (wz.1, wz.2, Fin.elim0)) := by
  rfl

lemma offlineMeasure_succ {m n : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y)
    (ψ : OfflineStrategy Z X YHat m (n + 1)) (K_X : Fin n → Kernel (X × YHat) X) :
    offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X =
      ((offlineMeasure P_W P_ZW P_X1 P_YXW ψ.init
          (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)) ⊗ₘ
        offlineStepKernel P_X1 K_X P_YXW (ψ.estimator (Fin.last n))
          (ψ.measurable_estimator (Fin.last n))).map
        (fun p ↦ (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) := by
  rfl

instance instIsProbabilityMeasureOfflineMeasure {m n : ℕ} (P_W : Measure W)
    [IsProbabilityMeasure P_W] (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsProbabilityMeasure (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X) := by
  induction n with
  | zero =>
    rw [offlineMeasure_zero]
    have hmeas : Measurable (fun wz : W × (Fin m → Z) ↦
        (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
      measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i))
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  | succ k ih =>
    rw [offlineMeasure_succ]
    have : IsProbabilityMeasure (offlineMeasure P_W P_ZW P_X1 P_YXW ψ.init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)) :=
      ih ψ.init (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
    exact (Measure.isProbabilityMeasure_map_iff measurable_snoc_triple.aemeasurable).2 inferInstance

/-- Projecting an $(n + 1)$-round `offlineMeasure` onto the first $n$ rounds recovers the
$n$-round `offlineMeasure` for `ψ.init`. -/
theorem map_init_offlineMeasure {m n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OfflineStrategy Z X YHat m (n + 1))
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (ω.1, ω.2.1, Fin.init ω.2.2)) =
      offlineMeasure P_W P_ZW P_X1 P_YXW ψ.init
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) := by
  have hproj : Measurable (fun ω : OfflineSample W Z X Y YHat m (n + 1) ↦
      (ω.1, ω.2.1, Fin.init ω.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin n ↦
        (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd)))
  rw [offlineMeasure_succ, Measure.map_map hproj measurable_snoc_triple]
  have hcomp : ((fun ω : OfflineSample W Z X Y YHat m (n + 1) ↦ (ω.1, ω.2.1, Fin.init ω.2.2)) ∘
      (fun p : OfflineSample W Z X Y YHat m n × (X × Y × YHat) ↦
        (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2))) = Prod.fst := by
    funext p
    simp [Fin.init_def]
  rw [hcomp, ← Measure.fst]
  exact Measure.fst_compProd _ _

/-- Projecting an $n$-round `offlineMeasure` onto the first $k \le n$ rounds recovers the
$k$-round `offlineMeasure` for `ψ.take k hk`. -/
theorem map_take_offlineMeasure {m n : ℕ} (k : ℕ) (hk : k ≤ n)
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) =
      offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.take k hk)
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hk 1)⟩) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hid : (fun ω : OfflineSample W Z X Y YHat m 0 ↦
        (ω.1, ω.2.1, fun j : Fin 0 ↦ ω.2.2 ⟨j.1, j.2⟩)) = id := by
      funext ω
      exact Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j))
    rw [hid, Measure.map_id]
    rfl
  | succ r ih =>
    rcases Nat.of_le_succ hk with hle | rfl
    · have hproj_init : Measurable (fun ω : OfflineSample W Z X Y YHat m (r + 1) ↦
          (ω.1, ω.2.1, Fin.init ω.2.2)) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (Measurable.of_eval fun j : Fin r ↦
            (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd)))
      have hproj_take : Measurable (fun ω : OfflineSample W Z X Y YHat m r ↦
          (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩)) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (Measurable.of_eval fun j : Fin k ↦
            (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ : Fin r)).comp
              (measurable_snd.comp measurable_snd)))
      have hcomp : (fun ω : OfflineSample W Z X Y YHat m (r + 1) ↦
          (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) =
          (fun ω : OfflineSample W Z X Y YHat m r ↦
            (ω.1, ω.2.1, fun j : Fin k ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩)) ∘
          (fun ω : OfflineSample W Z X Y YHat m (r + 1) ↦ (ω.1, ω.2.1, Fin.init ω.2.2)) := by
        funext ω
        rfl
      rw [hcomp, ← Measure.map_map hproj_take hproj_init, map_init_offlineMeasure]
      exact ih hle ψ.init (fun j : Fin (r - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le r 1)⟩)
    · have hid : (fun ω : OfflineSample W Z X Y YHat m (r + 1) ↦
          (ω.1, ω.2.1, fun j : Fin (r + 1) ↦ ω.2.2 ⟨j.1, j.2⟩)) = id := by
        funext ω
        rfl
      rw [hid, Measure.map_id]
      rfl

/-- Projecting `offlineMeasure` onto `(W, Z^m)` always yields `P_W ⊗ₘ P_ZW`. -/
theorem map_wz_offlineMeasure {m n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map (fun ω ↦ (ω.1, ω.2.1)) = P_W ⊗ₘ P_ZW := by
  have h0 := map_take_offlineMeasure (Y := Y) 0 (Nat.zero_le n) P_W P_ZW P_X1 P_YXW ψ K_X
  have hmeas0 : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      (ω.1, ω.2.1, fun j : Fin 0 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le n)⟩)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin 0 ↦ Fin.elim0 j))
  have hmeas1 : Measurable (fun ω : OfflineSample W Z X Y YHat m 0 ↦ (ω.1, ω.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hcomp : (fun ω : OfflineSample W Z X Y YHat m n ↦ (ω.1, ω.2.1)) =
      (fun ω : OfflineSample W Z X Y YHat m 0 ↦ (ω.1, ω.2.1)) ∘
        (fun ω : OfflineSample W Z X Y YHat m n ↦
          (ω.1, ω.2.1, fun j : Fin 0 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le n)⟩)) :=
    rfl
  rw [hcomp, ← Measure.map_map hmeas1 hmeas0, h0, offlineMeasure_zero,
    Measure.map_map hmeas1
      (measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i)))]
  exact Measure.map_id

/-- Total expected inference loss $\mathbb{E}[\sum_{i=1}^n \ell(X_i, Y_i, \widehat{Y}_i)]$ of an
offline-learned estimation strategy `ψ` (`BL_DI_v1.tex`, Eq. `eq:problem_LDI`). -/
def offlineInferenceLoss {m n : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OfflineStrategy Z X YHat m n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) : ℝ :=
  ∫ ω, (∑ i : Fin n, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
    ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X

lemma offlineInferenceLoss_def {m n : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OfflineStrategy Z X YHat m n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) :
    offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X =
      ∫ ω, (∑ i : Fin n, ℓ (offlineX i ω, offlineY i ω, offlineYHat i ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X := by
  rfl

/-- Posterior-reduced inference loss $J(\psi_m^n) = \mathbb{E}[\sum_{i=1}^n \tilde{\ell}(\pi_m, X_i,
\widehat{Y}_i)]$ (`BL_DI_v1.tex`, Eq. `eq:def_inf_loss`). -/
def offlineReducedLoss {m n : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OfflineStrategy Z X YHat m n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) : ℝ :=
  ∫ ω, (∑ i : Fin n,
      posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX i ω) (offlineYHat i ω))
    ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X

lemma offlineReducedLoss_def {m n : ℕ} (P_W : Measure W) (P_ZW : Kernel W (Fin m → Z))
    [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure P_W] [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OfflineStrategy Z X YHat m n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) :
    offlineReducedLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X =
      ∫ ω, (∑ i : Fin n,
          posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
            (offlineX i ω) (offlineYHat i ω))
        ∂ offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X := by
  rfl

end OfflineMeasure

end Papers.arxiv_2301_00032

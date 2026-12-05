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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2301_00032.Defs

/-!
# Bayesian Learning for Dynamic Inference: Online Definitions and Belief Updates

This module formalizes the online-learned estimation strategy types, canonical Bayes belief update
map $f : \Delta \times \mathsf{X} \times \mathsf{Y} \to \Delta$, recursive online belief filter
$\pi_i$, joint online trajectory laws, and online inference loss functionals for
`arXiv:2301.00032v1` (*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan).

## Main declarations

* `Papers.«arxiv-2301.00032».OnlineStrategy` and
  `Papers.«arxiv-2301.00032».MarkovOnlineStrategy`: general history-dependent and belief-Markov
  online-learned estimation strategies for $n$-round dynamic inference.
* `Papers.«arxiv-2301.00032».bayesUpdate` and `Papers.«arxiv-2301.00032».onlineBelief`:
  canonical Bayes posterior update map $f(\pi, x, y)$ via kernel disintegration and the induced
  recursive belief sequence $\pi_i(Z^{i-1})$.
* `Papers.«arxiv-2301.00032».onlineMeasure`, `Papers.«arxiv-2301.00032».onlineCondPosterior`,
  `Papers.«arxiv-2301.00032».onlineInferenceLoss`, and
  `Papers.«arxiv-2301.00032».onlineReducedLoss`: joint law of $(W, X^n, Y^n, \widehat{Y}^n)$,
  regular conditional posterior $\mathbb{P}[W \in \cdot \mid Z^{i-1}]$, and online loss
  functionals.

## Source correspondence

* `BL_DI_v1.tex`, Section 4 (`sec:online`), Definition 2 (lines 566–568), Eq. `eq:problem_onLDI`
  (line 595), Eq. `eq:def_inf_loss_on` (line 632), Lemma 7 (`lm:controlled_MC_onLDI`, lines
  643–650), and Appendix I Eq. `eq:pf_cMC_onLDI_3` (line 1091).

## Formalization notes

None in this module; see `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`) for
attainment conditions on non-compact estimate spaces in downstream optimization results.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section OnlineProjections

/-- Sample space $W \times (X \times Y \times \widehat{Y})^n$ of an $n$-round online dynamic
inference trajectory. -/
abbrev OnlineSample (W X Y YHat : Type*) (n : ℕ) : Type _ :=
  W × (Fin n → X × Y × YHat)

variable {W X Y YHat : Type*}

/-- Parameter coordinate $W$ on `OnlineSample`. -/
def onlineW {n : ℕ} (ω : OnlineSample W X Y YHat n) : W := ω.1

/-- Round-`i` observation $X_i$ on `OnlineSample`. -/
def onlineX {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) : X := (ω.2 i).1

/-- Round-`i` latent quantity $Y_i$ on `OnlineSample`. -/
def onlineY {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) : Y := (ω.2 i).2.1

/-- Round-`i` estimate $\widehat{Y}_i$ on `OnlineSample`. -/
def onlineYHat {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) : YHat := (ω.2 i).2.2

/-- Past observed pairs $Z^{i-1} = (X_j, Y_j)_{j < i}$ prior to round `i : Fin n`. -/
def onlineZPrefix {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) : Fin i.1 → X × Y :=
  fun j ↦ ((ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩).1, (ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩).2.1)

/-- All $n$ observed pairs $Z^n = (X_j, Y_j)_{j < n}$ of an $n$-round online sample. -/
def onlineZAll {n : ℕ} (ω : OnlineSample W X Y YHat n) : Fin n → X × Y :=
  fun j ↦ ((ω.2 j).1, (ω.2 j).2.1)

@[simp]
lemma onlineW_apply {n : ℕ} (ω : OnlineSample W X Y YHat n) : onlineW ω = ω.1 := by rfl

@[simp]
lemma onlineX_apply {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    onlineX i ω = (ω.2 i).1 := by rfl

@[simp]
lemma onlineY_apply {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    onlineY i ω = (ω.2 i).2.1 := by rfl

@[simp]
lemma onlineYHat_apply {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    onlineYHat i ω = (ω.2 i).2.2 := by rfl

@[simp]
lemma onlineZPrefix_apply {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) (j : Fin i.1) :
    onlineZPrefix i ω j =
      ((ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩).1, (ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩).2.1) := by
  rfl

@[simp]
lemma onlineZAll_apply {n : ℕ} (ω : OnlineSample W X Y YHat n) (j : Fin n) :
    onlineZAll ω j = ((ω.2 j).1, (ω.2 j).2.1) := by rfl

end OnlineProjections

section OnlineStrategiesAndBelief

/-- An online-learned estimation strategy $\psi^n = (\psi_1, \ldots, \psi_n)$ for an $n$-round
dynamic inference (`BL_DI_v1.tex`, Definition 2, lines 566–568). In round `i : Fin n`, the
estimator maps past observed pairs $Z^{i-1} = (X_j, Y_j)_{j < i}$, past estimates
$\widehat{Y}^{i-1}$, and the current observation $X_i$ to an estimate in `YHat`. -/
@[ext]
structure OnlineStrategy (X Y YHat : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] (n : ℕ) where
  /-- Round-`i` estimator mapping `(Z^{i-1}, YHat^{i-1}, X_i)` to `YHat`. -/
  estimator : (i : Fin n) → ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) → YHat
  /-- Measurability of each round's estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- Truncates an $(n + 1)$-round online strategy to its first $n$ rounds. -/
def OnlineStrategy.init {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (ψ : OnlineStrategy X Y YHat (n + 1)) :
    OnlineStrategy X Y YHat n where
  estimator i := ψ.estimator i.castSucc
  measurable_estimator i := ψ.measurable_estimator i.castSucc

@[simp]
lemma OnlineStrategy.init_estimator {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (ψ : OnlineStrategy X Y YHat (n + 1)) (i : Fin n) :
    ψ.init.estimator i = ψ.estimator i.castSucc := by
  rfl

/-- Truncates an $n$-round online strategy to its first $k \le n$ rounds. -/
def OnlineStrategy.take {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ψ : OnlineStrategy X Y YHat n) : OnlineStrategy X Y YHat k where
  estimator i := ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  measurable_estimator i := ψ.measurable_estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

@[simp]
lemma OnlineStrategy.take_estimator {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (ψ : OnlineStrategy X Y YHat n) (i : Fin k) :
    (ψ.take k hk).estimator i = ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rfl

/-- A Markov online-learned estimation strategy $\bar{\psi}^n = (\bar{\psi}_1, \ldots,
\bar{\psi}_n)$, where each estimator
$\bar{\psi}_i : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$ maps the current parameter
belief $\pi_i$ and observation $X_i$ to $\widehat{Y}_i$ (`BL_DI_v1.tex`, line 706). -/
@[ext]
structure MarkovOnlineStrategy (W X YHat : Type*) [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] (n : ℕ) where
  /-- Round-`i` belief-Markov online estimator mapping `(π_i, X_i)` to `YHat`. -/
  estimator : Fin n → ProbabilityMeasure W × X → YHat
  /-- Measurability of each round's Markov estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- Truncates an $(n + 1)$-round Markov online strategy to its first $n$ rounds. -/
def MarkovOnlineStrategy.init {W X YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovOnlineStrategy W X YHat (n + 1)) :
    MarkovOnlineStrategy W X YHat n where
  estimator i := ψ.estimator i.castSucc
  measurable_estimator i := ψ.measurable_estimator i.castSucc

@[simp]
lemma MarkovOnlineStrategy.init_estimator {W X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (ψ : MarkovOnlineStrategy W X YHat (n + 1)) (i : Fin n) :
    ψ.init.estimator i = ψ.estimator i.castSucc := by
  rfl

/-- Joint `(Y × W)` Markov kernel from `(π, x) : ProbabilityMeasure W × X` generated by drawing
`w ~ π` and `y ~ P_YXW (x, w)` and swapping to `(y, w)`. -/
def jointYWKernel {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (P_YXW : Kernel (X × W) Y) : Kernel (ProbabilityMeasure W × X) (Y × W) :=
  let κW : Kernel (ProbabilityMeasure W × X) W :=
    (TauCeti.Probability.samplingKernel W).comap Prod.fst measurable_fst
  let κY : Kernel ((ProbabilityMeasure W × X) × W) Y :=
    P_YXW.comap (fun p : (ProbabilityMeasure W × X) × W ↦ (p.1.2, p.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  Kernel.swapRight (κW ⊗ₖ κY)

instance instIsMarkovKernelJointYWKernel {W X Y : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] :
    IsMarkovKernel (jointYWKernel P_YXW) := by
  unfold jointYWKernel
  infer_instance

lemma jointYWKernel_apply {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (π : ProbabilityMeasure W) (x : X) :
    jointYWKernel P_YXW (π, x) =
      (((π : Measure W) ⊗ₘ P_YXW.comap (fun w : W ↦ (x, w))
        (measurable_const.prodMk measurable_id))).map Prod.swap := by
  unfold jointYWKernel
  rw [Kernel.swapRight_apply]
  congr 1
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]

/-- Canonical Bayes posterior update map $f : \Delta \times \mathsf{X} \times \mathsf{Y} \to
\Delta$ from Lemma 7 (`lm:controlled_MC_onLDI`) and Appendix I (`eq:pf_cMC_onLDI_3`),
defined via disintegration (`Kernel.condKernel`) of `jointYWKernel`. -/
def bayesUpdate {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (p : ProbabilityMeasure W × X × Y) : ProbabilityMeasure W :=
  (jointYWKernel P_YXW).condKernel.probabilityMeasure ((p.1, p.2.1), p.2.2)

lemma bayesUpdate_def {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    bayesUpdate P_YXW =
      fun p ↦ (jointYWKernel P_YXW).condKernel.probabilityMeasure ((p.1, p.2.1), p.2.2) := by
  rfl

@[simp]
lemma bayesUpdate_toMeasure {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (π : ProbabilityMeasure W) (x : X) (y : Y) :
    (bayesUpdate P_YXW (π, x, y) : Measure W) =
      (jointYWKernel P_YXW).condKernel ((π, x), y) :=
  Kernel.probabilityMeasure_toMeasure _ ((π, x), y)

@[fun_prop]
theorem measurable_bayesUpdate {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    Measurable (bayesUpdate P_YXW) :=
  (Kernel.measurable_probabilityMeasure (jointYWKernel P_YXW).condKernel).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- Fundamental disintegration identity of `bayesUpdate`: sampling `y` from the marginal
observation law `(jointYWKernel P_YXW).fst (π, x)` and then `w` from `bayesUpdate P_YXW (π, x, y)`
recovers the joint `(y, w)` law `jointYWKernel P_YXW (π, x)`. -/
theorem compProd_fst_bayesUpdate {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (π : ProbabilityMeasure W) (x : X) :
    ((jointYWKernel P_YXW).fst (π, x)) ⊗ₘ
        Kernel.comap (jointYWKernel P_YXW).condKernel (fun y : Y ↦ ((π, x), y))
          (measurable_const.prodMk measurable_id) =
      jointYWKernel P_YXW (π, x) := by
  have hdis := (jointYWKernel P_YXW).disintegrate (jointYWKernel P_YXW).condKernel
  calc
    ((jointYWKernel P_YXW).fst (π, x)) ⊗ₘ
        Kernel.comap (jointYWKernel P_YXW).condKernel (fun y : Y ↦ ((π, x), y))
          (measurable_const.prodMk measurable_id)
      = ((jointYWKernel P_YXW).fst ⊗ₖ (jointYWKernel P_YXW).condKernel) (π, x) := by
          ext s hs
          rw [Measure.compProd_apply hs, Kernel.compProd_apply hs]
          rfl
    _ = jointYWKernel P_YXW (π, x) := by rw [hdis]

/-- Recursive belief filter $\pi_{k+1}(z^k) \in \Delta$ mapping $k$ observed pairs
$z^k = (x_j, y_j)_{j < k}$ to the posterior parameter belief, starting from `P_W`. -/
def onlineBelief {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    ∀ k : ℕ, (Fin k → X × Y) → ProbabilityMeasure W
  | 0, _ => P_W.toProbabilityMeasure
  | k + 1, z =>
      bayesUpdate P_YXW
        (onlineBelief P_W P_YXW k (Fin.init z), (z (Fin.last k)).1, (z (Fin.last k)).2)

@[simp]
lemma onlineBelief_zero {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (z : Fin 0 → X × Y) :
    onlineBelief P_W P_YXW 0 z = P_W.toProbabilityMeasure := by
  rfl

@[simp]
lemma onlineBelief_succ {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (k : ℕ) (z : Fin (k + 1) → X × Y) :
    onlineBelief P_W P_YXW (k + 1) z =
      bayesUpdate P_YXW
        (onlineBelief P_W P_YXW k (Fin.init z), (z (Fin.last k)).1, (z (Fin.last k)).2) := by
  rfl

@[fun_prop]
theorem measurable_onlineBelief {W X Y : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    ∀ k : ℕ, Measurable (onlineBelief P_W P_YXW k)
  | 0 => measurable_const
  | k + 1 => by
      have hinit : Measurable (Fin.init : (Fin (k + 1) → X × Y) → (Fin k → X × Y)) :=
        Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.castSucc
      exact (measurable_bayesUpdate P_YXW).comp <|
        ((measurable_onlineBelief P_W P_YXW k).comp hinit).prodMk
          ((measurable_fst.comp (measurable_pi_apply (Fin.last k))).prodMk
            (measurable_snd.comp (measurable_pi_apply (Fin.last k))))

/-- Views a Markov online-learned strategy $\bar{\psi}^n$ as an `OnlineStrategy` via
$\widehat{Y}_i = \bar{\psi}_i(\pi_i(Z^{i-1}), X_i)$. -/
def MarkovOnlineStrategy.toOnlineStrategy {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ψ : MarkovOnlineStrategy W X YHat n) : OnlineStrategy X Y YHat n where
  estimator i p := ψ.estimator i (onlineBelief P_W P_YXW i.1 p.1, p.2.2)
  measurable_estimator i :=
    (ψ.measurable_estimator i).comp
      (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))

@[simp]
lemma MarkovOnlineStrategy.toOnlineStrategy_estimator {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (p : (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) :
    (ψ.toOnlineStrategy P_W P_YXW).estimator i p =
      ψ.estimator i (onlineBelief P_W P_YXW i.1 p.1, p.2.2) := by
  rfl

/-- Replaces round `r` of an `OnlineStrategy` by a Markov online estimator
$\bar{\varphi} : \Delta \times \mathsf{X} \to \widehat{\mathsf{Y}}$. -/
def OnlineStrategy.replaceAtMarkov {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ψ : OnlineStrategy X Y YHat n) (r : Fin n)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ) :
    OnlineStrategy X Y YHat n where
  estimator i :=
    if i = r then
      fun p ↦ φ (onlineBelief P_W P_YXW i.1 p.1, p.2.2)
    else
      ψ.estimator i
  measurable_estimator i := by
    by_cases h : i = r
    · subst h
      simp only [↓reduceIte]
      exact hφ.comp
        (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))
    · simp only [h, ↓reduceIte]
      exact ψ.measurable_estimator i

@[simp]
lemma OnlineStrategy.replaceAtMarkov_estimator_self {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ψ : OnlineStrategy X Y YHat n) (r : Fin n)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ)
    (p : (Fin r.1 → X × Y) × (Fin r.1 → YHat) × X) :
    (ψ.replaceAtMarkov P_W P_YXW r φ hφ).estimator r p =
      φ (onlineBelief P_W P_YXW r.1 p.1, p.2.2) := by
  simp [OnlineStrategy.replaceAtMarkov]

@[simp]
lemma OnlineStrategy.replaceAtMarkov_estimator_ne {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ψ : OnlineStrategy X Y YHat n) {i r : Fin n} (hir : i ≠ r)
    (φ : ProbabilityMeasure W × X → YHat) (hφ : Measurable φ) :
    (ψ.replaceAtMarkov P_W P_YXW r φ hφ).estimator i = ψ.estimator i := by
  simp [OnlineStrategy.replaceAtMarkov, hir]

end OnlineStrategiesAndBelief

section OnlineMeasure

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

@[fun_prop]
lemma measurable_onlineW {n : ℕ} :
    Measurable (onlineW (W := W) (X := X) (Y := Y) (YHat := YHat) (n := n)) :=
  measurable_fst

@[fun_prop]
lemma measurable_onlineX {n : ℕ} (i : Fin n) :
    Measurable (onlineX (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)

@[fun_prop]
lemma measurable_onlineY {n : ℕ} (i : Fin n) :
    Measurable (onlineY (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_snd)

@[fun_prop]
lemma measurable_onlineYHat {n : ℕ} (i : Fin n) :
    Measurable (onlineYHat (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_snd)

@[fun_prop]
lemma measurable_onlineZPrefix {n : ℕ} (i : Fin n) :
    Measurable (onlineZPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  Measurable.of_eval fun j : Fin i.1 ↦
    (measurable_onlineX ⟨j.1, Nat.lt_trans j.2 i.2⟩).prodMk
      (measurable_onlineY ⟨j.1, Nat.lt_trans j.2 i.2⟩)

@[fun_prop]
lemma measurable_onlineZAll {n : ℕ} :
    Measurable (onlineZAll (W := W) (X := X) (Y := Y) (YHat := YHat) (n := n)) :=
  Measurable.of_eval fun j : Fin n ↦ (measurable_onlineX j).prodMk (measurable_onlineY j)

/-- Observation transition kernel into round `n + 1` from an $n$-round online prefix. -/
def onlineNextObsKernel (P_X1 : Measure X) :
    ∀ {n : ℕ}, (Fin n → Kernel (X × YHat) X) →
      Kernel (OnlineSample W X Y YHat n) X
  | 0, _ => Kernel.const _ P_X1
  | k + 1, K_X =>
      (K_X (Fin.last k)).comap
        (fun ω : OnlineSample W X Y YHat (k + 1) ↦
          ((ω.2 (Fin.last k)).1, (ω.2 (Fin.last k)).2.2))
        (by
          have hlast : Measurable (fun ω : OnlineSample W X Y YHat (k + 1) ↦
              ω.2 (Fin.last k)) :=
            (measurable_pi_apply (Fin.last k)).comp measurable_snd
          exact (measurable_fst.comp hlast).prodMk
            ((measurable_snd.comp measurable_snd).comp hlast))

@[simp]
lemma onlineNextObsKernel_zero (P_X1 : Measure X) (K_X : Fin 0 → Kernel (X × YHat) X) :
    onlineNextObsKernel (W := W) (Y := Y) P_X1 K_X = Kernel.const _ P_X1 := by
  rfl

@[simp]
lemma onlineNextObsKernel_succ_apply {k : ℕ} (P_X1 : Measure X)
    (K_X : Fin (k + 1) → Kernel (X × YHat) X)
    (ω : OnlineSample W X Y YHat (k + 1)) :
    onlineNextObsKernel P_X1 K_X ω =
      K_X (Fin.last k) ((ω.2 (Fin.last k)).1, (ω.2 (Fin.last k)).2.2) := by
  rfl

instance instIsMarkovKernelOnlineNextObsKernel {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (onlineNextObsKernel (W := W) (Y := Y) P_X1 K_X) := by
  cases n with
  | zero =>
    rw [onlineNextObsKernel_zero]
    infer_instance
  | succ k =>
    unfold onlineNextObsKernel
    infer_instance

private lemma measurable_online_snoc_triple {n : ℕ} :
    Measurable (fun p : OnlineSample W X Y YHat n × (X × Y × YHat) ↦
      (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

/-- One-round kernel generating `(X_{n+1}, Y_{n+1}, YHat_{n+1})` from an $n$-round
online prefix. -/
def onlineStepKernel {n : ℕ} (P_X1 : Measure X) (K_X : Fin n → Kernel (X × YHat) X)
    (P_YXW : Kernel (X × W) Y)
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) :
    Kernel (OnlineSample W X Y YHat n) (X × Y × YHat) :=
  let κX := onlineNextObsKernel (W := W) (Y := Y) P_X1 K_X
  let yhatFn : OnlineSample W X Y YHat n × X → YHat := fun p ↦
    ψ_last (fun j ↦ ((p.1.2 j).1, (p.1.2 j).2.1), fun j ↦ (p.1.2 j).2.2, p.2)
  have hyhat : Measurable yhatFn := by
    have hxy : Measurable (fun p : OnlineSample W X Y YHat n × X ↦
        fun j : Fin n ↦ ((p.1.2 j).1, (p.1.2 j).2.1)) :=
      Measurable.of_eval fun j ↦
        (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
          ).prodMk
          ((measurable_fst.comp measurable_snd).comp
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
    have hyhist : Measurable (fun p : OnlineSample W X Y YHat n × X ↦
        fun j : Fin n ↦ (p.1.2 j).2.2) :=
      Measurable.of_eval fun j ↦
        (measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    exact hψ.comp (hxy.prodMk (hyhist.prodMk measurable_snd))
  let κYZ : Kernel (OnlineSample W X Y YHat n × X) (Y × YHat) :=
    (P_YXW.comap (fun p : OnlineSample W X Y YHat n × X ↦ (p.2, p.1.1))
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) ×ₖ
      Kernel.deterministic yhatFn hyhat
  κX ⊗ₖ κYZ

instance instIsMarkovKernelOnlineStepKernel {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) :
    IsMarkovKernel (onlineStepKernel P_X1 K_X P_YXW ψ_last hψ) := by
  unfold onlineStepKernel
  infer_instance

/-- Fiber kernel generating `(Y_{n+1}, YHat_{n+1})` given an $n$-round online prefix `ω` and
current observation `x`. -/
def onlineYZKernel {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) (ω : OnlineSample W X Y YHat n) :
    Kernel X (Y × YHat) :=
  have hyhat_x : Measurable (fun x : X ↦
      ψ_last (fun j ↦ ((ω.2 j).1, (ω.2 j).2.1), fun j ↦ (ω.2 j).2.2, x)) :=
    hψ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  (P_YXW.comap (fun x : X ↦ (x, ω.1)) (measurable_id.prodMk measurable_const)) ×ₖ
    Kernel.deterministic
      (fun x : X ↦ ψ_last (fun j ↦ ((ω.2 j).1, (ω.2 j).2.1), fun j ↦ (ω.2 j).2.2, x))
      hyhat_x

instance instIsMarkovKernelOnlineYZKernel {n : ℕ} (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) (ω : OnlineSample W X Y YHat n) :
    IsMarkovKernel (onlineYZKernel P_YXW ψ_last hψ ω) := by
  unfold onlineYZKernel
  infer_instance

@[simp]
lemma onlineYZKernel_apply {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) (ω : OnlineSample W X Y YHat n) (x : X) :
    onlineYZKernel P_YXW ψ_last hψ ω x =
      (P_YXW (x, ω.1)).prod
        (Measure.dirac (ψ_last (fun j ↦ ((ω.2 j).1, (ω.2 j).2.1),
          fun j ↦ (ω.2 j).2.2, x))) := by
  simp [onlineYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]

theorem onlineStepKernel_apply {n : ℕ} (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ_last : ((Fin n → X × Y) × (Fin n → YHat) × X) → YHat)
    (hψ : Measurable ψ_last) (ω : OnlineSample W X Y YHat n) :
    onlineStepKernel P_X1 K_X P_YXW ψ_last hψ ω =
      (onlineNextObsKernel P_X1 K_X ω) ⊗ₘ onlineYZKernel P_YXW ψ_last hψ ω := by
  unfold onlineStepKernel
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hfibre :
      (((P_YXW.comap (fun p : OnlineSample W X Y YHat n × X ↦ (p.2, p.1.1))
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) ×ₖ
        Kernel.deterministic
          (fun p : OnlineSample W X Y YHat n × X ↦
            ψ_last (fun j ↦ ((p.1.2 j).1, (p.1.2 j).2.1), fun j ↦ (p.1.2 j).2.2, p.2))
          (by
            have hxy : Measurable (fun p : OnlineSample W X Y YHat n × X ↦
                fun j : Fin n ↦ ((p.1.2 j).1, (p.1.2 j).2.1)) :=
              Measurable.of_eval fun j ↦
                (measurable_fst.comp
                    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))).prodMk
                  ((measurable_fst.comp measurable_snd).comp
                    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
            have hyhist : Measurable (fun p : OnlineSample W X Y YHat n × X ↦
                fun j : Fin n ↦ (p.1.2 j).2.2) :=
              Measurable.of_eval fun j ↦
                (measurable_snd.comp measurable_snd).comp
                  ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
            exact hψ.comp (hxy.prodMk (hyhist.prodMk measurable_snd)))) (ω, x)) =
        onlineYZKernel P_YXW ψ_last hψ ω x := by
    simp [onlineYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]
  rw [hfibre]

/-- Joint probability measure of `(W, (X_i, Y_i, YHat_i)_{i < n})` under an $n$-round
online-learned estimation strategy `ψ`. -/
def onlineMeasure (P_W : Measure W) (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) :
    ∀ {n : ℕ}, OnlineStrategy X Y YHat n →
      (Fin (n - 1) → Kernel (X × YHat) X) → Measure (OnlineSample W X Y YHat n)
  | 0, _, _ =>
      P_W.map (fun w : W ↦ (w, Fin.elim0))
  | n + 1, ψ, K_X =>
      let μ_prev := onlineMeasure P_W P_X1 P_YXW ψ.init
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)
      let κ := onlineStepKernel P_X1 K_X P_YXW (ψ.estimator (Fin.last n))
        (ψ.measurable_estimator (Fin.last n))
      (μ_prev ⊗ₘ κ).map (fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2))

lemma onlineMeasure_zero (P_W : Measure W) (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y)
    (ψ : OnlineStrategy X Y YHat 0) (K_X : Fin 0 → Kernel (X × YHat) X) :
    onlineMeasure P_W P_X1 P_YXW ψ K_X = P_W.map (fun w : W ↦ (w, Fin.elim0)) := by
  rfl

lemma onlineMeasure_succ {n : ℕ} (P_W : Measure W) (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y)
    (ψ : OnlineStrategy X Y YHat (n + 1)) (K_X : Fin n → Kernel (X × YHat) X) :
    onlineMeasure P_W P_X1 P_YXW ψ K_X =
      ((onlineMeasure P_W P_X1 P_YXW ψ.init
          (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)) ⊗ₘ
        onlineStepKernel P_X1 K_X P_YXW (ψ.estimator (Fin.last n))
          (ψ.measurable_estimator (Fin.last n))).map
        (fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)) := by
  rfl

instance instIsProbabilityMeasureOnlineMeasure {n : ℕ} (P_W : Measure W)
    [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsProbabilityMeasure (onlineMeasure P_W P_X1 P_YXW ψ K_X) := by
  induction n with
  | zero =>
    rw [onlineMeasure_zero]
    have hmeas : Measurable (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
      measurable_id.prodMk (Measurable.of_eval fun i ↦ Fin.elim0 i)
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  | succ k ih =>
    rw [onlineMeasure_succ]
    have : IsProbabilityMeasure (onlineMeasure P_W P_X1 P_YXW ψ.init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)) :=
      ih ψ.init (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
    exact (Measure.isProbabilityMeasure_map_iff measurable_online_snoc_triple.aemeasurable).2
      inferInstance

/-- Projecting an $(n + 1)$-round `onlineMeasure` onto the first $n$ rounds recovers the
$n$-round `onlineMeasure` for `ψ.init`. -/
theorem map_init_onlineMeasure {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat (n + 1))
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (fun ω ↦ (ω.1, Fin.init ω.2)) =
      onlineMeasure P_W P_X1 P_YXW ψ.init
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) := by
  have hproj : Measurable (fun ω : OnlineSample W X Y YHat (n + 1) ↦ (ω.1, Fin.init ω.2)) :=
    measurable_fst.prodMk
      (Measurable.of_eval fun j : Fin n ↦ (measurable_pi_apply j.castSucc).comp measurable_snd)
  rw [onlineMeasure_succ, Measure.map_map hproj measurable_online_snoc_triple]
  have hcomp : ((fun ω : OnlineSample W X Y YHat (n + 1) ↦ (ω.1, Fin.init ω.2)) ∘
      (fun p : OnlineSample W X Y YHat n × (X × Y × YHat) ↦
        (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2))) = Prod.fst := by
    funext p
    simp [Fin.init_def]
  rw [hcomp, ← Measure.fst]
  exact Measure.fst_compProd _ _

/-- Projecting an $n$-round `onlineMeasure` onto the first $k \le n$ rounds recovers the
$k$-round `onlineMeasure` for `ψ.take k hk`. -/
theorem map_take_onlineMeasure {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (onlineMeasure P_W P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (ω.1, fun j : Fin k ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) =
      onlineMeasure P_W P_X1 P_YXW (ψ.take k hk)
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hk 1)⟩) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hid : (fun ω : OnlineSample W X Y YHat 0 ↦
        (ω.1, fun j : Fin 0 ↦ ω.2 ⟨j.1, j.2⟩)) = id := by
      funext ω
      exact Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
    rw [hid, Measure.map_id]
    rfl
  | succ r ih =>
    rcases Nat.of_le_succ hk with hle | rfl
    · have hproj_init : Measurable (fun ω : OnlineSample W X Y YHat (r + 1) ↦
          (ω.1, Fin.init ω.2)) :=
        measurable_fst.prodMk
          (Measurable.of_eval fun j : Fin r ↦
            (measurable_pi_apply j.castSucc).comp measurable_snd)
      have hproj_take : Measurable (fun ω : OnlineSample W X Y YHat r ↦
          (ω.1, fun j : Fin k ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩)) :=
        measurable_fst.prodMk
          (Measurable.of_eval fun j : Fin k ↦
            (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ : Fin r)).comp measurable_snd)
      have hcomp : (fun ω : OnlineSample W X Y YHat (r + 1) ↦
          (ω.1, fun j : Fin k ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)) =
          (fun ω : OnlineSample W X Y YHat r ↦
            (ω.1, fun j : Fin k ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩)) ∘
          (fun ω : OnlineSample W X Y YHat (r + 1) ↦ (ω.1, Fin.init ω.2)) := by
        funext ω
        rfl
      rw [hcomp, ← Measure.map_map hproj_take hproj_init, map_init_onlineMeasure]
      exact ih hle ψ.init (fun j : Fin (r - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le r 1)⟩)
    · have hid : (fun ω : OnlineSample W X Y YHat (r + 1) ↦
          (ω.1, fun j : Fin (r + 1) ↦ ω.2 ⟨j.1, j.2⟩)) = id := by
        funext ω
        rfl
      rw [hid, Measure.map_id]
      rfl

/-- Regular conditional distribution $\mathbb{P}[W \in \cdot \mid Z^{i-1}]$ bundled as a
`ProbabilityMeasure W` on `OnlineSample` via `ProbabilityTheory.condDistrib`. -/
def onlineCondPosterior {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] [StandardBorelSpace W] [Nonempty W]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) (ω : OnlineSample W X Y YHat n) : ProbabilityMeasure W :=
  (condDistrib onlineW (onlineZPrefix i) (onlineMeasure P_W P_X1 P_YXW ψ K_X)).probabilityMeasure
    (onlineZPrefix i ω)

@[simp]
lemma onlineCondPosterior_toMeasure {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] [StandardBorelSpace W] [Nonempty W]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (onlineCondPosterior P_W P_X1 P_YXW ψ K_X i ω : Measure W) =
      condDistrib onlineW (onlineZPrefix i) (onlineMeasure P_W P_X1 P_YXW ψ K_X)
        (onlineZPrefix i ω) := by
  exact Kernel.probabilityMeasure_toMeasure _ _

/-- Total expected inference loss $\mathbb{E}[\sum_{i=1}^n \ell(X_i, Y_i, \widehat{Y}_i)]$ of an
online-learned estimation strategy `ψ` (`BL_DI_v1.tex`, Eq. `eq:problem_onLDI`). -/
def onlineInferenceLoss {n : ℕ} (P_W : Measure W) (P_X1 : Measure X)
    (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) : ℝ :=
  ∫ ω, (∑ i : Fin n, ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
    ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X

lemma onlineInferenceLoss_def {n : ℕ} (P_W : Measure W) (P_X1 : Measure X)
    (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X =
      ∫ ω, (∑ i : Fin n, ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  rfl

end OnlineMeasure

section OnlinePiDef

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]

/-- Round-`i` online belief $\pi_i(\omega) = \mathrm{onlineBelief}_i(Z^{i-1}(\omega))$.
In `OnlineMDP.lean` we prove this agrees $\mathbb{P}$-almost everywhere with
`onlineCondPosterior`. -/
def onlinePi {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (i : Fin n) (ω : OnlineSample W X Y YHat n) : ProbabilityMeasure W :=
  onlineBelief P_W P_YXW i.1 (onlineZPrefix i ω)

@[simp]
lemma onlinePi_apply {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    onlinePi P_W P_YXW i ω = onlineBelief P_W P_YXW i.1 (onlineZPrefix i ω) := by
  rfl

end OnlinePiDef

section OnlineReducedLoss

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

@[fun_prop]
lemma measurable_onlinePi {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (i : Fin n) :
    Measurable (onlinePi (X := X) (YHat := YHat) P_W P_YXW i) := by
  exact (measurable_onlineBelief P_W P_YXW i.1).comp (measurable_onlineZPrefix i)

/-- Posterior-reduced online inference loss $J(\psi^n) = \mathbb{E}[\sum_{i=1}^n
\tilde{\ell}(\pi_i, X_i, \widehat{Y}_i)]$ (`BL_DI_v1.tex`, Eq. `eq:def_inf_loss_on`). -/
def onlineReducedLoss {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (ℓ : X × Y × YHat → ℝ)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) : ℝ :=
  ∫ ω, (∑ i : Fin n,
      posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω) (onlineX i ω) (onlineYHat i ω))
    ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X

lemma onlineReducedLoss_def {n : ℕ} (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] (ℓ : X × Y × YHat → ℝ)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin (n - 1) → Kernel (X × YHat) X) :
    onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X =
      ∫ ω, (∑ i : Fin n,
          posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω) (onlineX i ω) (onlineYHat i ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  rfl

end OnlineReducedLoss

end Papers.arxiv_2301_00032

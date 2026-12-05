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

public import Papers.arxiv_2301_00032.OfflineDP

/-!
# Known-Model Dynamic Inference and Dynamic Programming (Section 2)

This module formalizes Section 2 (`sec:overview_di`, `BL_DI_v1.tex:155-238`, `BN_DI_1.png`) of
`arXiv:2301.00032v1` (*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan),
covering the known-model dynamic inference problem and its exact reduction to the trivial-prior
offline Bayesian DP of `OfflineDP.lean` (`W := Unit`, `Z := Unit`, `m := 0`):

* `KnownStrategy` and `MarkovKnownStrategy`: sequential estimation strategies
  $\psi^n = (\psi_1, \ldots, \psi_n)$ with $\psi_i : \mathsf{X}^i \times \widehat{\mathsf{Y}}^{i-1}
  \to \widehat{\mathsf{Y}}$ and Markov policies $\psi_i : \mathsf{X} \to \widehat{\mathsf{Y}}$.
* `knownMeasure`, `knownInferenceLoss` (Eq. `eq:di_loss`), `knownBarEll`
  ($\bar\ell(x, \hat y) = \mathbb{E}[\ell(x, Y, \hat y) \mid X = x]$), and `knownReducedLoss`
  (Eq. `eq:di_mdp`).
* MDP reformulation `knownInferenceLoss_eq_knownReducedLoss_of_bdd`, Markov sufficiency
  `exists_markov_knownInferenceLoss_le`, dynamic programming recursions `knownOptQ` / `knownOptV`
  and `IsKnownBellmanOptimal` (`BL_DI_v1.tex:215-229`), global and tail optimality
  (`isLeast_knownInferenceLoss_of_bellmanOptimal`, `corollary_isLeast_knownTailLoss`),
  unconditional finite-`YHat` existence (`exists_knownBellmanOptimal_of_finite`), a concrete
  2-round active-steering example illustrating `BL_DI_v1.tex:237`, and a concrete non-stationary
  $K_{Y_i|X_i}$ counterexample (`nonstationary_knownBarEll_counterexample`).

## Source correspondence

* `BL_DI_v1.tex`, Section 2 (`sec:overview_di`, lines 155–238, Eqs. 1–4) and Figure `fig:BN_DI`
  (`BN_DI_1.png`), specializing the stationary quantity-generation kernel $(K_{Y_i|X_i})_{i=1}^n$
  in line 172 to a shared kernel `K_Y : Kernel X Y` as used in $\bar\ell(x, \hat y)$ and the
  Bellman recursion in lines 197–229.

## Formalization notes

1. Non-attainment of unguarded `\min`/`\argmin` on non-compact $\widehat{Y}$ (addressed via
   `IsKnownBellmanOptimal` and finite-`YHat` existence; see `Counterexamples.lean`).
2. `nonstationary_knownBarEll_counterexample`: when $(K_{Y_i|X_i})_{i=1}^n$ varies across rounds,
   no single round-independent $\bar\ell(x, \hat y)$ satisfies Eq. `eq:di_mdp` (`BL_DI_v1.tex:199`)
   or line 207. See `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Strategies and trajectory measure for known-model dynamic inference -/

section KnownStrategies

/-- An estimation strategy $\psi^n = (\psi_1, \ldots, \psi_n)$ for known-model dynamic inference,
with $\psi_i : \mathsf{X}^i \times \widehat{\mathsf{Y}}^{i-1} \to \widehat{\mathsf{Y}}$
(`BL_DI_v1.tex:167-170`). -/
@[ext]
structure KnownStrategy (X YHat : Type*) [MeasurableSpace X] [MeasurableSpace YHat] (n : ℕ) where
  /-- Round-$i$ estimator mapping $(X^i, \widehat{Y}^{i-1})$ to $\widehat{Y}_i$. -/
  estimator : ∀ i : Fin n, ((Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) → YHat
  /-- Joint measurability of each round-$i$ estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- Truncate a `KnownStrategy` to its first `n` rounds (`n + 1 → n`). -/
def KnownStrategy.init {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (ψ : KnownStrategy X YHat (n + 1)) : KnownStrategy X YHat n where
  estimator i := ψ.estimator i.castSucc
  measurable_estimator i := ψ.measurable_estimator i.castSucc

@[simp]
lemma KnownStrategy.init_estimator {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (ψ : KnownStrategy X YHat (n + 1)) (i : Fin n) :
    ψ.init.estimator i = ψ.estimator i.castSucc := by
  rfl

/-- Truncate a `KnownStrategy` to the first `k ≤ n` rounds. -/
def KnownStrategy.take {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (k : ℕ) (hk : k ≤ n) (ψ : KnownStrategy X YHat n) : KnownStrategy X YHat k where
  estimator i := ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  measurable_estimator i := ψ.measurable_estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

@[simp]
lemma KnownStrategy.take_estimator {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (ψ : KnownStrategy X YHat n) (i : Fin k) :
    (ψ.take k hk).estimator i = ψ.estimator ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rfl

/-- A Markov estimation strategy for known-model dynamic inference, where each estimator takes
only the current observation: $\psi_i : \mathsf{X} \to \widehat{\mathsf{Y}}$ (`BN_DI_1.png`,
`BL_DI_v1.tex:174, 212`). -/
@[ext]
structure MarkovKnownStrategy (X YHat : Type*) [MeasurableSpace X] [MeasurableSpace YHat]
    (n : ℕ) where
  /-- Round-$i$ Markov estimator $x \mapsto \psi_i(x)$. -/
  estimator : Fin n → X → YHat
  /-- Measurability of each round-$i$ Markov estimator. -/
  measurable_estimator : ∀ i : Fin n, Measurable (estimator i)

/-- View a `MarkovKnownStrategy` as a general `KnownStrategy`. -/
def MarkovKnownStrategy.toKnownStrategy {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (ψ : MarkovKnownStrategy X YHat n) : KnownStrategy X YHat n where
  estimator i p := ψ.estimator i (p.1 (Fin.last i.1))
  measurable_estimator i :=
    (ψ.measurable_estimator i).comp ((measurable_pi_apply (Fin.last i.1)).comp measurable_fst)

@[simp]
lemma MarkovKnownStrategy.toKnownStrategy_estimator {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovKnownStrategy X YHat n) (i : Fin n)
    (p : (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) :
    ψ.toKnownStrategy.estimator i p = ψ.estimator i (p.1 (Fin.last i.1)) := by
  rfl

/-- Suffix of a `MarkovKnownStrategy` from round `i : Fin n` through round `n - 1`. -/
def MarkovKnownStrategy.dropFrom {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (i : Fin n) (ψ : MarkovKnownStrategy X YHat n) :
    MarkovKnownStrategy X YHat (n - i.1) where
  estimator k := ψ.estimator ⟨i.1 + k.1, by omega⟩
  measurable_estimator k := ψ.measurable_estimator ⟨i.1 + k.1, by omega⟩

@[simp]
lemma MarkovKnownStrategy.dropFrom_estimator {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (i : Fin n) (ψ : MarkovKnownStrategy X YHat n)
    (k : Fin (n - i.1)) :
    (ψ.dropFrom i).estimator k = ψ.estimator ⟨i.1 + k.1, by omega⟩ := by
  rfl

/-- Embed a `KnownStrategy` as an `OfflineStrategy Unit X YHat 0 n` ignoring the empty training
sample `Fin 0 → Unit`. -/
def KnownStrategy.toOfflineStrategy {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (ψ : KnownStrategy X YHat n) : OfflineStrategy Unit X YHat 0 n where
  estimator i p := ψ.estimator i p.2
  measurable_estimator i := (ψ.measurable_estimator i).comp measurable_snd

@[simp]
lemma KnownStrategy.toOfflineStrategy_estimator {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : KnownStrategy X YHat n) (i : Fin n)
    (p : (Fin 0 → Unit) × (Fin (i.1 + 1) → X) × (Fin i.1 → YHat)) :
    ψ.toOfflineStrategy.estimator i p = ψ.estimator i p.2 := by
  rfl

/-- Extract the underlying `KnownStrategy` from an `OfflineStrategy Unit X YHat 0 n` by evaluating
on the unique empty training dataset `Fin.elim0`. -/
def OfflineStrategy.toKnownStrategy {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat]
    {n : ℕ} (ψ : OfflineStrategy Unit X YHat 0 n) : KnownStrategy X YHat n where
  estimator i p := ψ.estimator i (Fin.elim0, p)
  measurable_estimator i :=
    (ψ.measurable_estimator i).comp (measurable_const.prodMk measurable_id)

@[simp]
lemma OfflineStrategy.toKnownStrategy_toOfflineStrategy {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : OfflineStrategy Unit X YHat 0 n) :
    ψ.toKnownStrategy.toOfflineStrategy = ψ := by
  ext i p
  simp only [KnownStrategy.toOfflineStrategy_estimator, OfflineStrategy.toKnownStrategy]
  congr 1

@[simp]
lemma KnownStrategy.toOfflineStrategy_toKnownStrategy {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : KnownStrategy X YHat n) :
    ψ.toOfflineStrategy.toKnownStrategy = ψ := by
  ext i p
  rfl

/-- Embed a `MarkovKnownStrategy` as a `MarkovOfflineStrategy Unit X YHat n`. -/
def MarkovKnownStrategy.toMarkovOfflineStrategy {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovKnownStrategy X YHat n) :
    MarkovOfflineStrategy Unit X YHat n where
  estimator i p := ψ.estimator i p.2
  measurable_estimator i := (ψ.measurable_estimator i).comp measurable_snd

@[simp]
lemma MarkovKnownStrategy.toMarkovOfflineStrategy_estimator {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovKnownStrategy X YHat n) (i : Fin n)
    (p : ProbabilityMeasure Unit × X) :
    ψ.toMarkovOfflineStrategy.estimator i p = ψ.estimator i p.2 := by
  rfl

/-- Extract a `MarkovKnownStrategy` from a `MarkovOfflineStrategy Unit X YHat n` by evaluating at
the unique point-mass belief on `Unit`. -/
def MarkovOfflineStrategy.toMarkovKnownStrategy {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovOfflineStrategy Unit X YHat n) :
    MarkovKnownStrategy X YHat n where
  estimator i x := ψ.estimator i (⟨Measure.dirac Unit.unit, inferInstance⟩, x)
  measurable_estimator i :=
    (ψ.measurable_estimator i).comp (measurable_const.prodMk measurable_id)

@[simp]
lemma MarkovOfflineStrategy.toMarkovKnownStrategy_estimator {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (ψ : MarkovOfflineStrategy Unit X YHat n) (i : Fin n) (x : X) :
    ψ.toMarkovKnownStrategy.estimator i x =
      ψ.estimator i (⟨Measure.dirac Unit.unit, inferInstance⟩, x) := by
  rfl

end KnownStrategies

section KnownProjections

/-- Trajectory sample space `(X_i, Y_i, YHat_i)_{i < n}` for known-model dynamic inference
(`BL_DI_v1.tex:173`, `BN_DI_1.png`). -/
abbrev KnownSample (X Y YHat : Type*) (n : ℕ) := Fin n → X × Y × YHat

variable {X Y YHat : Type*}

/-- Observation $X_i$ in round `i`. -/
def knownX {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) : X := (ω i).1

/-- Quantity of interest $Y_i$ in round `i`. -/
def knownY {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) : Y := (ω i).2.1

/-- Estimate $\widehat{Y}_i$ in round `i`. -/
def knownYHat {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) : YHat := (ω i).2.2

@[simp]
lemma knownX_apply {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) :
    knownX i ω = (ω i).1 := by
  rfl

@[simp]
lemma knownY_apply {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) :
    knownY i ω = (ω i).2.1 := by
  rfl

@[simp]
lemma knownYHat_apply {n : ℕ} (i : Fin n) (ω : KnownSample X Y YHat n) :
    knownYHat i ω = (ω i).2.2 := by
  rfl

end KnownProjections

section KnownMeasure

variable {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

@[fun_prop]
lemma measurable_knownX {n : ℕ} (i : Fin n) :
    Measurable (knownX (X := X) (Y := Y) (YHat := YHat) i) :=
  measurable_fst.comp (measurable_pi_apply i)

@[fun_prop]
lemma measurable_knownY {n : ℕ} (i : Fin n) :
    Measurable (knownY (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)

@[fun_prop]
lemma measurable_knownYHat {n : ℕ} (i : Fin n) :
    Measurable (knownYHat (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)

/-- Next-observation kernel from an $n$-round trajectory prefix into round `n + 1`. -/
def knownNextObsKernel (P_X1 : Measure X) :
    ∀ {n : ℕ}, (Fin n → Kernel (X × YHat) X) → Kernel (KnownSample X Y YHat n) X
  | 0, _ => Kernel.const _ P_X1
  | k + 1, K_X =>
      (K_X (Fin.last k)).comap
        (fun ω : KnownSample X Y YHat (k + 1) ↦
          ((ω (Fin.last k)).1, (ω (Fin.last k)).2.2))
        (by
          have hlast : Measurable (fun ω : KnownSample X Y YHat (k + 1) ↦ ω (Fin.last k)) :=
            measurable_pi_apply (Fin.last k)
          exact (measurable_fst.comp hlast).prodMk
            ((measurable_snd.comp measurable_snd).comp hlast))

@[simp]
lemma knownNextObsKernel_zero (P_X1 : Measure X) (K_X : Fin 0 → Kernel (X × YHat) X) :
    knownNextObsKernel (Y := Y) P_X1 K_X = Kernel.const _ P_X1 := by
  rfl

@[simp]
lemma knownNextObsKernel_succ_apply {k : ℕ} (P_X1 : Measure X)
    (K_X : Fin (k + 1) → Kernel (X × YHat) X) (ω : KnownSample X Y YHat (k + 1)) :
    knownNextObsKernel P_X1 K_X ω =
      K_X (Fin.last k) ((ω (Fin.last k)).1, (ω (Fin.last k)).2.2) := by
  simp [knownNextObsKernel]

instance instIsMarkovKernelKnownNextObsKernel {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (knownNextObsKernel (Y := Y) P_X1 K_X) := by
  cases n with
  | zero =>
    rw [knownNextObsKernel_zero]
    infer_instance
  | succ k =>
    unfold knownNextObsKernel
    infer_instance

omit [MeasurableSpace Y] [MeasurableSpace YHat] in
private lemma measurable_known_snoc_x_const {n : ℕ} (ω : KnownSample X Y YHat n) :
    Measurable (fun x : X ↦ Fin.snoc (α := fun _ ↦ X) (fun j : Fin n ↦ (ω j).1) x) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_id
  · intro j
    simp only [Fin.snoc_castSucc]
    exact measurable_const

private lemma measurable_known_snoc_x {n : ℕ} :
    Measurable (fun p : KnownSample X Y YHat n × X ↦
      Fin.snoc (α := fun _ ↦ X) (fun j : Fin n ↦ (p.1 j).1) p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)

private lemma measurable_known_yhat_hist {n : ℕ} :
    Measurable (fun p : KnownSample X Y YHat n × X ↦ fun j : Fin n ↦ (p.1 j).2.2) :=
  Measurable.of_eval fun j ↦
    (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply j).comp measurable_fst)

/-- Given a prefix `ω` and next observation `x`, jointly generates `(Y_{n+1}, \widehat{Y}_{n+1})`
from $K_{Y|X}(x)$ and the deterministic estimator $\psi_{n+1}(X^{n+1}, \widehat{Y}^n)$. -/
def knownYZKernel {n : ℕ} (K_Y : Kernel X Y)
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last)
    (ω : KnownSample X Y YHat n) : Kernel X (Y × YHat) :=
  K_Y ×ₖ Kernel.deterministic
    (fun x : X ↦ ψ_last (Fin.snoc (fun j : Fin n ↦ (ω j).1) x, fun j : Fin n ↦ (ω j).2.2))
    (hψ.comp ((measurable_known_snoc_x_const ω).prodMk measurable_const))

instance instIsMarkovKernelKnownYZKernel {n : ℕ} (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last)
    (ω : KnownSample X Y YHat n) :
    IsMarkovKernel (knownYZKernel K_Y ψ_last hψ ω) := by
  unfold knownYZKernel
  infer_instance

lemma knownYZKernel_apply {n : ℕ} (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last)
    (ω : KnownSample X Y YHat n) (x : X) :
    knownYZKernel K_Y ψ_last hψ ω x =
      (K_Y x).prod (Measure.dirac
        (ψ_last (Fin.snoc (fun j : Fin n ↦ (ω j).1) x, fun j : Fin n ↦ (ω j).2.2))) := by
  simp [knownYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]

/-- Full transition step kernel generating `(X_{n+1}, Y_{n+1}, \widehat{Y}_{n+1})`. -/
def knownStepKernel {n : ℕ} (P_X1 : Measure X) (K_X : Fin n → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat)
    (hψ : Measurable ψ_last) :
    Kernel (KnownSample X Y YHat n) (X × Y × YHat) :=
  knownNextObsKernel P_X1 K_X ⊗ₖ
    ((K_Y.comap Prod.snd measurable_snd) ×ₖ
      Kernel.deterministic
        (fun p : KnownSample X Y YHat n × X ↦
          ψ_last (Fin.snoc (fun j : Fin n ↦ (p.1 j).1) p.2, fun j : Fin n ↦ (p.1 j).2.2))
        (hψ.comp (measurable_known_snoc_x.prodMk measurable_known_yhat_hist)))

instance instIsMarkovKernelKnownStepKernel {n : ℕ} (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last) :
    IsMarkovKernel (knownStepKernel P_X1 K_X K_Y ψ_last hψ) := by
  unfold knownStepKernel
  infer_instance

theorem knownStepKernel_apply {n : ℕ} (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last)
    (ω : KnownSample X Y YHat n) :
    knownStepKernel P_X1 K_X K_Y ψ_last hψ ω =
      (knownNextObsKernel P_X1 K_X ω) ⊗ₘ knownYZKernel K_Y ψ_last hψ ω := by
  unfold knownStepKernel
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hfibre :
      (((K_Y.comap Prod.snd measurable_snd) ×ₖ
        Kernel.deterministic
          (fun p : KnownSample X Y YHat n × X ↦
            ψ_last (Fin.snoc (fun j : Fin n ↦ (p.1 j).1) p.2, fun j : Fin n ↦ (p.1 j).2.2))
          (hψ.comp (measurable_known_snoc_x.prodMk measurable_known_yhat_hist))) (ω, x)) =
        knownYZKernel K_Y ψ_last hψ ω x := by
    simp [knownYZKernel, Kernel.prod_apply, Kernel.deterministic_apply]
  rw [hfibre]

private lemma measurable_known_snoc {n : ℕ} :
    Measurable (fun p : KnownSample X Y YHat n × (X × Y × YHat) ↦
      Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Joint trajectory probability measure on `(X_i, Y_i, YHat_i)_{i < n}` induced by `P_X1`, `K_X`,
`K_Y`, and a known-model estimation strategy `ψ` (`BL_DI_v1.tex:172-173`, `BN_DI_1.png`). -/
def knownMeasure (P_X1 : Measure X) :
    ∀ {n : ℕ}, (Fin (n - 1) → Kernel (X × YHat) X) → Kernel X Y →
      KnownStrategy X YHat n → Measure (KnownSample X Y YHat n)
  | 0, _, _, _ => Measure.dirac Fin.elim0
  | n + 1, K_X, K_Y, ψ =>
      let μ_prev := knownMeasure P_X1
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) K_Y ψ.init
      let κ := knownStepKernel P_X1 K_X K_Y (ψ.estimator (Fin.last n))
        (ψ.measurable_estimator (Fin.last n))
      (μ_prev ⊗ₘ κ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1 p.2)

lemma knownMeasure_zero (P_X1 : Measure X) (K_X : Fin 0 → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ψ : KnownStrategy X YHat 0) :
    knownMeasure P_X1 K_X K_Y ψ = Measure.dirac Fin.elim0 := by
  rfl

lemma knownMeasure_succ {n : ℕ} (P_X1 : Measure X) (K_X : Fin n → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ψ : KnownStrategy X YHat (n + 1)) :
    knownMeasure (n := n + 1) P_X1 K_X K_Y ψ =
      ((knownMeasure P_X1
          (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) K_Y ψ.init) ⊗ₘ
        knownStepKernel P_X1 K_X K_Y (ψ.estimator (Fin.last n))
          (ψ.measurable_estimator (Fin.last n))).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1 p.2) := by
  rfl

instance instIsProbabilityMeasureKnownMeasure {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    (ψ : KnownStrategy X YHat n) :
    IsProbabilityMeasure (knownMeasure P_X1 K_X K_Y ψ) := by
  induction n with
  | zero =>
    rw [knownMeasure_zero]
    infer_instance
  | succ k ih =>
    rw [knownMeasure_succ (n := k)]
    have _ : IsProbabilityMeasure (knownMeasure P_X1
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
        K_Y ψ.init) :=
      ih (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩) ψ.init
    exact (Measure.isProbabilityMeasure_map_iff measurable_known_snoc.aemeasurable).2 inferInstance

/-- Total expected inference loss $\mathbb{E}[\sum_{i=1}^n \ell(X_i, Y_i, \widehat{Y}_i)]$ in
known-model dynamic inference (`BL_DI_v1.tex`, Eq. `eq:di_loss`). -/
def knownInferenceLoss {n : ℕ} (P_X1 : Measure X) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (ψ : KnownStrategy X YHat n) : ℝ :=
  ∫ ω, (∑ i : Fin n, ℓ (knownX i ω, knownY i ω, knownYHat i ω))
    ∂ knownMeasure P_X1 K_X K_Y ψ

lemma knownInferenceLoss_def {n : ℕ} (P_X1 : Measure X)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (ψ : KnownStrategy X YHat n) :
    knownInferenceLoss P_X1 K_X K_Y ℓ ψ =
      ∫ ω, (∑ i : Fin n, ℓ (knownX i ω, knownY i ω, knownYHat i ω))
        ∂ knownMeasure P_X1 K_X K_Y ψ := by
  rfl

/-- Effective contextual MDP loss $\bar\ell(x, \hat y) \triangleq \mathbb{E}[\ell(x, Y, \hat y)
\mid X = x]$ (`BL_DI_v1.tex:203-208`). -/
def knownBarEll (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (x : X) (yhat : YHat) : ℝ :=
  ∫ y, ℓ (x, y, yhat) ∂ K_Y x

omit [MeasurableSpace YHat] in
lemma knownBarEll_def (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (x : X) (yhat : YHat) :
    knownBarEll K_Y ℓ x yhat = ∫ y, ℓ (x, y, yhat) ∂ K_Y x := by
  rfl

@[fun_prop]
lemma measurable_knownBarEll (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) :
    Measurable (fun p : X × YHat ↦ knownBarEll K_Y ℓ p.1 p.2) := by
  let κ : Kernel (X × YHat) Y := K_Y.comap Prod.fst measurable_fst
  have hF : Measurable (fun q : (X × YHat) × Y ↦ ℓ (q.1.1, q.2, q.1.2)) :=
    hℓ.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- Equivalent MDP expected loss $\mathbb{E}[\sum_{i=1}^n \bar\ell(X_i, \widehat{Y}_i)]$
(`BL_DI_v1.tex`, Eq. `eq:di_mdp`). -/
def knownReducedLoss {n : ℕ} (P_X1 : Measure X) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (ψ : KnownStrategy X YHat n) : ℝ :=
  ∫ ω, (∑ i : Fin n, knownBarEll K_Y ℓ (knownX i ω) (knownYHat i ω))
    ∂ knownMeasure P_X1 K_X K_Y ψ

lemma knownReducedLoss_def {n : ℕ} (P_X1 : Measure X) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (ψ : KnownStrategy X YHat n) :
    knownReducedLoss P_X1 K_X K_Y ℓ ψ =
      ∫ ω, (∑ i : Fin n, knownBarEll K_Y ℓ (knownX i ω) (knownYHat i ω))
        ∂ knownMeasure P_X1 K_X K_Y ψ := by
  rfl

end KnownMeasure

/-! ### Exact trivial-prior embedding into `OfflineDP` -/

section KnownToOfflineBridge

variable {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private def unitZeroKernel' : Kernel Unit (Fin 0 → Unit) :=
  Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const

private lemma unitZeroKernel'_def :
    unitZeroKernel' = Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const := rfl

private instance instIsMarkovKernelUnitZeroKernel' : IsMarkovKernel unitZeroKernel' := by
  rw [unitZeroKernel'_def]; infer_instance

/-- Embedded parameter-indexed quantity kernel `(x, w) ↦ K_Y x` on the singleton parameter space
`W = Unit`. -/
def knownYXW (K_Y : Kernel X Y) : Kernel (X × Unit) Y :=
  K_Y.comap Prod.fst measurable_fst

instance instIsMarkovKernelKnownYXW (K_Y : Kernel X Y) [IsMarkovKernel K_Y] :
    IsMarkovKernel (knownYXW K_Y) := by
  unfold knownYXW
  infer_instance

@[simp]
lemma knownYXW_apply (K_Y : Kernel X Y) (x : X) (w : Unit) :
    knownYXW K_Y (x, w) = K_Y x := by
  rfl

private lemma probMeasure_unit_eq (π₁ π₂ : ProbabilityMeasure Unit) : π₁ = π₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨u, hu⟩
  · simp
  · have hsu : s = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
      Subsingleton.elim u v ▸ hu
    subst hsu
    simp

private lemma probMeasure_unit_toMeasure (π : ProbabilityMeasure Unit) :
    (π : Measure Unit) = Measure.dirac Unit.unit := by
  have h : π = (⟨Measure.dirac Unit.unit, inferInstance⟩ : ProbabilityMeasure Unit) :=
    probMeasure_unit_eq π _
  exact congrArg (fun μ : ProbabilityMeasure Unit ↦ (μ : Measure Unit)) h

omit [MeasurableSpace YHat] in
/-- On the singleton parameter space `Unit`, `knownBarEll` coincides identically with
`posteriorExpectedLoss` for `knownYXW K_Y`. -/
theorem knownBarEll_eq_posteriorExpectedLoss (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (π : ProbabilityMeasure Unit) (x : X) (yhat : YHat) :
    knownBarEll K_Y ℓ x yhat = posteriorExpectedLoss (knownYXW K_Y) ℓ π x yhat := by
  rw [knownBarEll_def, posteriorExpectedLoss_apply, probMeasure_unit_toMeasure π]
  have hconst : (fun w : Unit ↦ ∫ y, ℓ (x, y, yhat) ∂ knownYXW K_Y (x, w)) =
      fun _ ↦ ∫ y, ℓ (x, y, yhat) ∂ K_Y x := rfl
  rw [hconst, integral_dirac' _ Unit.unit stronglyMeasurable_const]

private lemma map_prodMap_compProd_known {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A C) [IsMarkovKernel κ] (η : Kernel B D) [IsMarkovKernel η]
    {f : A → B} {g : C → D} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ a, (κ a).map g = η (f a)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply (hf.prodMap hg) hs, Measure.compProd_apply (hs.preimage (hf.prodMap hg)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [← hfg a, Measure.map_apply hg (hs.preimage measurable_prodMk_left)]; rfl

/-- Projecting the trivial-prior `offlineMeasure` onto `(X_i, Y_i, YHat_i)_{i < n}` recovers
`knownMeasure`. -/
theorem map_offlineMeasure_eq_knownMeasure (P_W : Measure Unit) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel Unit (Fin 0 → Unit)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y] :
    ∀ {n : ℕ} (ψ : KnownStrategy X YHat n) (K_X : Fin (n - 1) → Kernel (X × YHat) X)
      [∀ i, IsMarkovKernel (K_X i)],
      (offlineMeasure P_W P_ZW P_X1 (knownYXW K_Y) ψ.toOfflineStrategy K_X).map
          (fun ω ↦ ω.2.2) =
        knownMeasure P_X1 K_X K_Y ψ
  | 0, ψ, K_X, _ => by
      rw [offlineMeasure_zero, knownMeasure_zero]
      have hmeas : Measurable (fun wz : Unit × (Fin 0 → Unit) ↦
          (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
        measurable_fst.prodMk
          (measurable_snd.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j))
      have hproj0 : Measurable (fun ω : OfflineSample Unit Unit X Y YHat 0 0 ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      rw [Measure.map_map hproj0 hmeas]
      have hcomp : ((fun ω : OfflineSample Unit Unit X Y YHat 0 0 ↦ ω.2.2) ∘
          fun wz : Unit × (Fin 0 → Unit) ↦
            (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) =
          fun _ ↦ Fin.elim0 := rfl
      rw [hcomp, Measure.map_const, measure_univ, one_smul]
  | n + 1, ψ, K_X, hK => by
      let K_init : Fin (n - 1) → Kernel (X × YHat) X :=
        fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
      have _ : ∀ a, IsMarkovKernel (K_init a) := fun a ↦ by dsimp [K_init]; infer_instance
      have hinit : ψ.toOfflineStrategy.init = ψ.init.toOfflineStrategy := by
        ext j p
        simp [OfflineStrategy.init_estimator]
      have ih := map_offlineMeasure_eq_knownMeasure P_W P_ZW P_X1 K_Y ψ.init K_init
      have hproj : Measurable (fun ω : OfflineSample Unit Unit X Y YHat 0 n ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      have hproj1 : Measurable (fun ω : OfflineSample Unit Unit X Y YHat 0 (n + 1) ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      have hsnoc_off : Measurable (fun p : OfflineSample Unit Unit X Y YHat 0 n × (X × Y × YHat) ↦
          (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk <|
          ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
            Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
              simp only [Fin.snoc_castSucc]
              exact (measurable_pi_apply j).comp
                ((measurable_snd.comp measurable_snd).comp measurable_fst))
      have hstep : ∀ ω : OfflineSample Unit Unit X Y YHat 0 n,
          (offlineStepKernel P_X1 K_X (knownYXW K_Y)
              (ψ.toOfflineStrategy.estimator (Fin.last n))
              (ψ.toOfflineStrategy.measurable_estimator (Fin.last n)) ω) =
            knownStepKernel P_X1 K_X K_Y (ψ.estimator (Fin.last n))
              (ψ.measurable_estimator (Fin.last n)) ω.2.2 := fun ω ↦ by
        rw [offlineStepKernel_apply, knownStepKernel_apply]
        have hobs : offlineNextObsKernel P_X1 K_X ω = knownNextObsKernel P_X1 K_X ω.2.2 := by
          cases n <;> simp
        rw [hobs]
        congr 1
        refine Kernel.ext fun x ↦ ?_
        rw [offlineYZKernel_apply, knownYZKernel_apply]
        simp only [knownYXW_apply, KnownStrategy.toOfflineStrategy_estimator]
      rw [offlineMeasure_succ, knownMeasure_succ (n := n), Measure.map_map hproj1 hsnoc_off,
        show (fun ω : OfflineSample Unit Unit X Y YHat 0 (n + 1) ↦ ω.2.2) ∘
            (fun p : OfflineSample Unit Unit X Y YHat 0 n × (X × Y × YHat) ↦
              (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
          (fun q : KnownSample X Y YHat n × (X × Y × YHat) ↦
            Fin.snoc (α := fun _ ↦ X × Y × YHat) q.1 q.2) ∘
            Prod.map (fun ω ↦ ω.2.2) id from rfl,
        ← Measure.map_map measurable_known_snoc (hproj.prodMap measurable_id)]
      have _ : IsProbabilityMeasure (offlineMeasure P_W P_ZW P_X1
          (knownYXW K_Y) ψ.toOfflineStrategy.init K_init) :=
        instIsProbabilityMeasureOfflineMeasure _ _ _ _ _ _
      rw [map_prodMap_compProd_known _ _
        (knownStepKernel P_X1 K_X K_Y (ψ.estimator (Fin.last n))
          (ψ.measurable_estimator (Fin.last n)))
        hproj measurable_id (fun ω ↦ by rw [Measure.map_id, hstep ω]), hinit]
      dsimp only [K_init] at ih
      rw [ih]

/-- Identification of `knownInferenceLoss` with `offlineInferenceLoss` on `(Unit, Unit, 0)`. -/
theorem knownInferenceLoss_eq_offlineInferenceLoss {n : ℕ}
    (P_W : Measure Unit) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel Unit (Fin 0 → Unit)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (ψ : KnownStrategy X YHat n) :
    knownInferenceLoss P_X1 K_X K_Y ℓ ψ =
      offlineInferenceLoss P_W P_ZW P_X1 (knownYXW K_Y) ℓ ψ.toOfflineStrategy K_X := by
  have hproj : Measurable (fun ω : OfflineSample Unit Unit X Y YHat 0 n ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hm : Measurable (fun ω : KnownSample X Y YHat n ↦
      ∑ i : Fin n, ℓ (knownX i ω, knownY i ω, knownYHat i ω)) :=
    Finset.measurable_sum _ fun i _ ↦ hℓ.comp ((measurable_knownX i).prodMk
      ((measurable_knownY i).prodMk (measurable_knownYHat i)))
  rw [knownInferenceLoss_def, ← map_offlineMeasure_eq_knownMeasure P_W P_ZW P_X1 K_Y ψ K_X,
    integral_map hproj.aemeasurable hm.aestronglyMeasurable, offlineInferenceLoss_def]
  simp only [knownX_apply, knownY_apply, knownYHat_apply, offlineX_apply, offlineY_apply,
    offlineYHat_apply]

/-- Identification of `knownReducedLoss` with `offlineReducedLoss` on `(Unit, Unit, 0)`. -/
theorem knownReducedLoss_eq_offlineReducedLoss {n : ℕ}
    (P_W : Measure Unit) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel Unit (Fin 0 → Unit)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (ψ : KnownStrategy X YHat n) :
    knownReducedLoss P_X1 K_X K_Y ℓ ψ =
      offlineReducedLoss P_W P_ZW P_X1 (knownYXW K_Y) ℓ ψ.toOfflineStrategy K_X := by
  have hproj : Measurable (fun ω : OfflineSample Unit Unit X Y YHat 0 n ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hm : Measurable (fun ω : KnownSample X Y YHat n ↦
      ∑ i : Fin n, knownBarEll K_Y ℓ (knownX i ω) (knownYHat i ω)) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_knownBarEll K_Y hℓ).comp
      ((measurable_knownX i).prodMk (measurable_knownYHat i))
  rw [knownReducedLoss_def, ← map_offlineMeasure_eq_knownMeasure P_W P_ZW P_X1 K_Y ψ K_X,
    integral_map hproj.aemeasurable hm.aestronglyMeasurable, offlineReducedLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [knownX_apply, knownYHat_apply, ← offlineX_apply, ← offlineYHat_apply]
  exact knownBarEll_eq_posteriorExpectedLoss K_Y ℓ _ (offlineX i ω) (offlineYHat i ω)

/-- **Known-model MDP reformulation (`BL_DI_v1.tex`, Eq. `eq:di_mdp`)**:
$\mathbb{E}[\sum_{i=1}^n \ell(X_i, Y_i, \widehat{Y}_i)] = \mathbb{E}[\sum_{i=1}^n \bar\ell(X_i,
\widehat{Y}_i)]$. -/
theorem knownInferenceLoss_eq_knownReducedLoss_of_bdd {n : ℕ}
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : KnownStrategy X YHat n) :
    knownInferenceLoss P_X1 K_X K_Y ℓ ψ = knownReducedLoss P_X1 K_X K_Y ℓ ψ := by
  rw [knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
      P_X1 K_X K_Y hℓ ψ,
    knownReducedLoss_eq_offlineReducedLoss (Measure.dirac Unit.unit) unitZeroKernel'
      P_X1 K_X K_Y hℓ ψ]
  exact offlineInferenceLoss_eq_offlineReducedLoss_of_bdd (Measure.dirac Unit.unit) unitZeroKernel'
    P_X1 (knownYXW K_Y) hℓ hbdd ψ.toOfflineStrategy K_X

/-- **Known-model Markov sufficiency (`BL_DI_v1.tex:212`)**: any estimation strategy $\psi^n$ can
be replaced by a Markov estimation strategy $(\bar\psi_1, \ldots, \bar\psi_n)$ without increasing
`knownInferenceLoss`. -/
theorem exists_markov_knownInferenceLoss_le {n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : KnownStrategy X YHat n) :
    ∃ ψ_bar : MarkovKnownStrategy X YHat n,
      knownInferenceLoss P_X1 K_X K_Y ℓ ψ_bar.toKnownStrategy ≤
        knownInferenceLoss P_X1 K_X K_Y ℓ ψ := by
  obtain ⟨φ_off, hle⟩ := exists_markov_offlineInferenceLoss_le (Measure.dirac Unit.unit)
    unitZeroKernel' P_X1 (knownYXW K_Y) hℓ hbdd ψ.toOfflineStrategy K_X
  refine ⟨φ_off.toMarkovKnownStrategy, ?_⟩
  rw [knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
      P_X1 K_X K_Y hℓ _,
    knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
      P_X1 K_X K_Y hℓ ψ]
  refine le_trans (le_of_eq ?_) hle
  congr 1
  ext i p
  simp only [KnownStrategy.toOfflineStrategy_estimator,
    MarkovKnownStrategy.toKnownStrategy_estimator,
    MarkovOfflineStrategy.toMarkovKnownStrategy_estimator,
    MarkovOfflineStrategy.toOfflineStrategy_estimator]
  rw [probMeasure_unit_eq
    (offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel' p.1)
    ⟨Measure.dirac Unit.unit, inferInstance⟩]

end KnownToOfflineBridge

/-! ### Known-model Bellman recursion, optimality theorems, and active steering -/

section KnownBellmanDP

variable {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Known-model backward Bellman $Q$-recursion indexed by remaining transition count `r`. -/
def knownTailQ (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) :
    ∀ (r : ℕ), (Fin r → Kernel (X × YHat) X) → X → YHat → ℝ
  | 0, _, x, yhat => knownBarEll K_Y ℓ x yhat
  | r + 1, K_rem, x, yhat =>
      knownBarEll K_Y ℓ x yhat +
        ∫ x', (⨅ yhat' : YHat, knownTailQ K_Y ℓ r (Fin.tail K_rem) x' yhat') ∂ K_rem 0 (x, yhat)

private lemma knownTailQ_congr {K_Y : Kernel X Y} {ℓ : X × Y × YHat → ℝ} :
    ∀ {r₁ r₂ : ℕ} (_hr : r₁ = r₂) {K₁ : Fin r₁ → Kernel (X × YHat) X}
      {K₂ : Fin r₂ → Kernel (X × YHat) X}
      (_ : ∀ (a : ℕ) (ha₁ : a < r₁) (ha₂ : a < r₂), K₁ ⟨a, ha₁⟩ = K₂ ⟨a, ha₂⟩)
      (x : X) (yhat : YHat),
      knownTailQ K_Y ℓ r₁ K₁ x yhat = knownTailQ K_Y ℓ r₂ K₂ x yhat
  | 0, 0, _, _, _, _, _, _ => rfl
  | r₁ + 1, r₂ + 1, hr, K₁, K₂, hK, x, yhat => by
      obtain rfl : r₁ = r₂ := Nat.succ.inj hr
      have h0 : K₁ 0 = K₂ 0 := hK 0 (Nat.zero_lt_succ r₁) (Nat.zero_lt_succ r₁)
      have htail : Fin.tail K₁ = Fin.tail K₂ := by
        funext k
        exact hK (k.1 + 1) (Nat.succ_lt_succ k.2) (Nat.succ_lt_succ k.2)
      simp only [knownTailQ, h0, htail]

/-- Known-model optimal action-value function $Q^*_i(x, \hat y)$ (`BL_DI_v1.tex:215-225`). -/
def knownOptQ {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (i : Fin n) (x : X) (yhat : YHat) : ℝ :=
  knownTailQ K_Y ℓ (n - 1 - i.1) (remKernels K_X i) x yhat

/-- Known-model optimal state-value function $V^*_i(x) = \inf_{\hat y} Q^*_i(x, \hat y)$
(`BL_DI_v1.tex:218`). -/
def knownOptV {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (i : Fin n) (x : X) : ℝ :=
  ⨅ yhat : YHat, knownOptQ K_X K_Y ℓ i x yhat

lemma knownOptV_def {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (i : Fin n) (x : X) :
    knownOptV K_X K_Y ℓ i x = ⨅ yhat : YHat, knownOptQ K_X K_Y ℓ i x yhat := by
  rfl

/-- Terminal known-model Bellman equation $Q^*_n(x, \hat y) = \bar\ell(x, \hat y)$
(`BL_DI_v1.tex:215`). -/
theorem knownOptQ_of_last {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) {i : Fin n} (hi : i.1 + 1 = n) (x : X) (yhat : YHat) :
    knownOptQ K_X K_Y ℓ i x yhat = knownBarEll K_Y ℓ x yhat := by
  have h0 :
      knownTailQ K_Y ℓ (n - 1 - i.1) (remKernels K_X i) x yhat =
        knownTailQ K_Y ℓ 0 Fin.elim0 x yhat :=
    knownTailQ_congr (by omega) (fun a _ ha₂ ↦ (Nat.not_lt_zero a ha₂).elim) x yhat
  rw [knownOptQ, h0]
  rfl

@[simp]
lemma knownOptQ_last {k : ℕ} (K_X : Fin k → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (x : X) (yhat : YHat) :
    knownOptQ (n := k + 1) K_X K_Y ℓ (Fin.last k) x yhat = knownBarEll K_Y ℓ x yhat :=
  knownOptQ_of_last (n := k + 1) K_X K_Y ℓ (by simp) x yhat

/-- Recursive known-model Bellman equation $Q^*_i(x, \hat y) = \bar\ell(x, \hat y) +
\mathbb{E}[V^*_{i+1}(X_{i+1}) \mid X_i = x, \widehat{Y}_i = \hat y]$ (`BL_DI_v1.tex:223`). -/
theorem knownOptQ_of_lt {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) {i : Fin n} (hi : i.1 + 1 < n) (x : X) (yhat : YHat) :
    knownOptQ K_X K_Y ℓ i x yhat =
      knownBarEll K_Y ℓ x yhat +
        ∫ x', knownOptV K_X K_Y ℓ ⟨i.1 + 1, hi⟩ x'
          ∂ K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, yhat) := by
  let r := n - 1 - (i.1 + 1)
  let K_step : Fin (r + 1) → Kernel (X × YHat) X := fun k ↦ K_X ⟨i.1 + k.1, by omega⟩
  have hstep :
      knownTailQ K_Y ℓ (n - 1 - i.1) (remKernels K_X i) x yhat =
        knownTailQ K_Y ℓ (r + 1) K_step x yhat :=
    knownTailQ_congr (by omega) (fun _ _ _ ↦ by simp only [remKernels_apply, K_step]) x yhat
  rw [knownOptQ, hstep]
  simp only [knownTailQ]
  congr 1
  have h0 : K_step 0 = K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ := rfl
  rw [h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  change (⨅ yhat' : YHat, knownTailQ K_Y ℓ r (Fin.tail K_step) x' yhat') =
    ⨅ yhat' : YHat,
      knownTailQ K_Y ℓ (n - 1 - (i.1 + 1)) (remKernels K_X ⟨i.1 + 1, hi⟩) x' yhat'
  refine iInf_congr fun yhat' ↦ knownTailQ_congr rfl (fun a _ _ ↦ ?_) x' yhat'
  simp only [Fin.tail, K_step, remKernels_apply]
  congr 1
  ext
  simp [Nat.add_assoc, Nat.add_comm 1]

private lemma knownOptQ_eq_offlineOptQ_aux {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y] (ℓ : X × Y × YHat → ℝ) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - i.1 = k →
      ∀ (π : ProbabilityMeasure Unit) (x : X) (yhat : YHat),
        knownOptQ K_X K_Y ℓ i x yhat = offlineOptQ (knownYXW K_Y) K_X ℓ i π x yhat
  | 0, i, hik, π, x, yhat => by
      have hi : i.1 + 1 = n := by omega
      rw [knownOptQ_of_last K_X K_Y ℓ hi x yhat,
        offlineOptQ_of_last (knownYXW K_Y) K_X ℓ hi π x yhat,
        knownBarEll_eq_posteriorExpectedLoss]
  | k + 1, i, hik, π, x, yhat => by
      have hi : i.1 + 1 < n := by omega
      rw [knownOptQ_of_lt K_X K_Y ℓ hi x yhat,
        offlineOptQ_of_lt (knownYXW K_Y) K_X ℓ hi π x yhat,
        knownBarEll_eq_posteriorExpectedLoss K_Y ℓ π x yhat]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      rw [knownOptV_def, offlineOptV_def]
      refine iInf_congr fun yhat' ↦ ?_
      exact knownOptQ_eq_offlineOptQ_aux K_X K_Y ℓ k ⟨i.1 + 1, hi⟩ (by dsimp; omega) π x' yhat'

/-- Exact identification of `knownOptQ` with `offlineOptQ` on `Unit`. -/
theorem knownOptQ_eq_offlineOptQ {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y] (ℓ : X × Y × YHat → ℝ) (i : Fin n)
    (π : ProbabilityMeasure Unit) (x : X) (yhat : YHat) :
    knownOptQ K_X K_Y ℓ i x yhat = offlineOptQ (knownYXW K_Y) K_X ℓ i π x yhat :=
  knownOptQ_eq_offlineOptQ_aux K_X K_Y ℓ (n - 1 - i.1) i rfl π x yhat

/-- Exact identification of `knownOptV` with `offlineOptV` on `Unit`. -/
theorem knownOptV_eq_offlineOptV {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y] (ℓ : X × Y × YHat → ℝ) (i : Fin n)
    (π : ProbabilityMeasure Unit) (x : X) :
    knownOptV K_X K_Y ℓ i x = offlineOptV (knownYXW K_Y) K_X ℓ i π x := by
  rw [knownOptV_def, offlineOptV_def]
  exact iInf_congr fun yhat ↦ knownOptQ_eq_offlineOptQ K_X K_Y ℓ i π x yhat

/-- Round-wise Bellman $\arg\min$ optimality predicate for a `MarkovKnownStrategy`
(`BL_DI_v1.tex`, Eq. `eq:dp_policy`, line 228). -/
def IsKnownBellmanOptimal {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (ψ_star : MarkovKnownStrategy X YHat n) : Prop :=
  ∀ (i : Fin n) (x : X) (yhat : YHat),
    knownOptQ K_X K_Y ℓ i x (ψ_star.estimator i x) ≤ knownOptQ K_X K_Y ℓ i x yhat

@[simp]
lemma isKnownBellmanOptimal_iff {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (ψ_star : MarkovKnownStrategy X YHat n) :
    IsKnownBellmanOptimal K_X K_Y ℓ ψ_star ↔
      ∀ (i : Fin n) (x : X) (yhat : YHat),
        knownOptQ K_X K_Y ℓ i x (ψ_star.estimator i x) ≤ knownOptQ K_X K_Y ℓ i x yhat := by
  rfl

/-- Equivalence between `IsKnownBellmanOptimal` and `IsOfflineBellmanOptimal` on `Unit`. -/
theorem isKnownBellmanOptimal_iff_offline {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y] (ℓ : X × Y × YHat → ℝ)
    (ψ_star : MarkovKnownStrategy X YHat n) :
    IsKnownBellmanOptimal K_X K_Y ℓ ψ_star ↔
      IsOfflineBellmanOptimal (knownYXW K_Y) K_X ℓ ψ_star.toMarkovOfflineStrategy := by
  simp only [IsKnownBellmanOptimal, isOfflineBellmanOptimal_iff,
    MarkovKnownStrategy.toMarkovOfflineStrategy_estimator]
  constructor
  · intro h i π x yhat
    rw [← knownOptQ_eq_offlineOptQ K_X K_Y ℓ i π x _,
      ← knownOptQ_eq_offlineOptQ K_X K_Y ℓ i π x yhat]
    exact h i x yhat
  · intro h i x yhat
    let π0 : ProbabilityMeasure Unit := ⟨Measure.dirac Unit.unit, inferInstance⟩
    rw [knownOptQ_eq_offlineOptQ K_X K_Y ℓ i π0 x _,
      knownOptQ_eq_offlineOptQ K_X K_Y ℓ i π0 x yhat]
    exact h i π0 x yhat

/-- **Known-model global DP optimality (`BL_DI_v1.tex:230-231`)**: any Bellman-optimal Markov
strategy $\psi^*_n$ attains the minimum of `knownInferenceLoss` over all `KnownStrategy`, with
minimum $\mathbb{E}[V^*_1(X_1)]$. -/
theorem isLeast_knownInferenceLoss_of_bellmanOptimal {n : ℕ} (hn : 0 < n)
    [StandardBorelSpace YHat] [Nonempty YHat]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovKnownStrategy X YHat n} (hopt : IsKnownBellmanOptimal K_X K_Y ℓ ψ_star) :
    IsLeast
      (Set.range fun ψ : KnownStrategy X YHat n ↦ knownInferenceLoss P_X1 K_X K_Y ℓ ψ)
      (∫ x, knownOptV K_X K_Y ℓ ⟨0, hn⟩ x ∂ P_X1) ∧
    knownInferenceLoss P_X1 K_X K_Y ℓ ψ_star.toKnownStrategy =
      ∫ x, knownOptV K_X K_Y ℓ ⟨0, hn⟩ x ∂ P_X1 := by
  have hres := isLeast_offlineInferenceLoss_of_bellmanOptimal hn (Measure.dirac Unit.unit)
    unitZeroKernel' P_X1 (knownYXW K_Y) hℓ hbdd K_X
    ((isKnownBellmanOptimal_iff_offline K_X K_Y ℓ ψ_star).1 hopt)
  dsimp only at hres
  have hcomp_bind : unitZeroKernel' ∘ₘ Measure.dirac Unit.unit = Measure.dirac Fin.elim0 := by
    ext s hs
    rw [Measure.bind_apply hs unitZeroKernel'.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), unitZeroKernel'_def,
      Kernel.deterministic_apply]
  have hv_eq : (∫ p : (Fin 0 → Unit) × X, offlineOptV (knownYXW K_Y) K_X ℓ ⟨0, hn⟩
        (offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel' p.1) p.2
        ∂ ((unitZeroKernel' ∘ₘ Measure.dirac Unit.unit).prod P_X1)) =
      ∫ x, knownOptV K_X K_Y ℓ ⟨0, hn⟩ x ∂ P_X1 := by
    rw [hcomp_bind, Measure.dirac_prod]
    obtain ⟨-, -, hVm, -⟩ := measurable_abs_le_offlineOptV_of_bellmanOptimal (knownYXW K_Y) K_X
      hℓ hbdd ((isKnownBellmanOptimal_iff_offline K_X K_Y ℓ ψ_star).1 hopt) ⟨0, hn⟩
    have hm : Measurable (fun p : (Fin 0 → Unit) × X ↦ offlineOptV (knownYXW K_Y) K_X ℓ ⟨0, hn⟩
        (offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel' p.1) p.2) :=
      hVm.comp (((measurable_offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel').comp
        measurable_fst).prodMk measurable_snd)
    rw [integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (knownOptV_eq_offlineOptV K_X K_Y ℓ ⟨0, hn⟩ _ x).symm
  have hrange : (Set.range fun ψ : KnownStrategy X YHat n ↦ knownInferenceLoss P_X1 K_X K_Y ℓ ψ) =
      Set.range fun ψ : OfflineStrategy Unit X YHat 0 n ↦
        offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel' P_X1 (knownYXW K_Y)
          ℓ ψ K_X := by
    ext r
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨ψ.toOfflineStrategy, (knownInferenceLoss_eq_offlineInferenceLoss
        (Measure.dirac Unit.unit) unitZeroKernel' P_X1 K_X K_Y hℓ ψ).symm⟩
    · rintro ⟨ψ, rfl⟩
      refine ⟨ψ.toKnownStrategy, ?_⟩
      dsimp only
      rw [knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
        P_X1 K_X K_Y hℓ _, OfflineStrategy.toKnownStrategy_toOfflineStrategy]
  have hstar_eq :
      knownInferenceLoss P_X1 K_X K_Y ℓ ψ_star.toKnownStrategy =
        offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel' P_X1 (knownYXW K_Y) ℓ
          (ψ_star.toMarkovOfflineStrategy.toOfflineStrategy (Measure.dirac Unit.unit)
            unitZeroKernel') K_X := by
    rw [knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
      P_X1 K_X K_Y hℓ _]
    congr 1
    ext i p
    simp only [KnownStrategy.toOfflineStrategy_estimator,
      MarkovKnownStrategy.toKnownStrategy_estimator,
      MarkovOfflineStrategy.toOfflineStrategy_estimator,
      MarkovKnownStrategy.toMarkovOfflineStrategy_estimator]
  rw [hrange, ← hv_eq, hstar_eq]
  exact hres

/-- Subproblem invariance of `knownOptQ`: round `k` of the $(n - i)$-round tail subproblem
equals round `i + k` of the $n$-round problem. -/
theorem knownOptQ_subproblem {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    (K_Y : Kernel X Y) (ℓ : X × Y × YHat → ℝ) (i : Fin n) :
    ∀ (r : ℕ) (k : Fin (n - i.1)), n - i.1 - 1 - k.1 = r → ∀ x yhat,
      knownOptQ (subproblemKernels K_X i) K_Y ℓ k x yhat =
        knownOptQ K_X K_Y ℓ ⟨i.1 + k.1, by omega⟩ x yhat
  | 0, k, hrk, x, yhat => by
      rw [knownOptQ_of_last (subproblemKernels K_X i) K_Y ℓ (by omega) x yhat,
        knownOptQ_of_last K_X K_Y ℓ (by dsimp; omega) x yhat]
  | r + 1, k, hrk, x, yhat => by
      have hk : k.1 + 1 < n - i.1 := by omega
      have hik : (i.1 + k.1) + 1 < n := by omega
      rw [knownOptQ_of_lt (subproblemKernels K_X i) K_Y ℓ hk x yhat,
        knownOptQ_of_lt K_X K_Y ℓ hik x yhat,
        subproblemKernels_apply K_X i ⟨k.1, Nat.lt_sub_of_add_lt hk⟩]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      rw [knownOptV_def, knownOptV_def]
      refine iInf_congr fun yhat' ↦ ?_
      exact knownOptQ_subproblem K_X K_Y ℓ i r ⟨k.1 + 1, hk⟩ (by dsimp; omega) x' yhat'

/-- **Known-model tail DP optimality (`BL_DI_v1.tex:232-236`)**: for any round `i : Fin n` and any
round-$i$ observation distribution $P_{X_i}$, $(\psi^*_i, \ldots, \psi^*_n)$ minimizes the expected
tail inference loss from round `i` onward, with minimum $\mathbb{E}[V^*_i(X_i)]$. -/
theorem corollary_isLeast_knownTailLoss {n : ℕ}
    [StandardBorelSpace YHat] [Nonempty YHat]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovKnownStrategy X YHat n} (hopt : IsKnownBellmanOptimal K_X K_Y ℓ ψ_star)
    (i : Fin n) (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    IsLeast
      (Set.range fun ψ_tail : KnownStrategy X YHat (n - i.1) ↦
        knownInferenceLoss P_Xi (subproblemKernels K_X i) K_Y ℓ ψ_tail)
      (∫ x, knownOptV K_X K_Y ℓ i x ∂ P_Xi) ∧
    knownInferenceLoss P_Xi (subproblemKernels K_X i) K_Y ℓ (ψ_star.dropFrom i).toKnownStrategy =
      ∫ x, knownOptV K_X K_Y ℓ i x ∂ P_Xi := by
  have hopt_sub : IsKnownBellmanOptimal (subproblemKernels K_X i) K_Y ℓ (ψ_star.dropFrom i) := by
    intro k x yhat
    rw [MarkovKnownStrategy.dropFrom_estimator,
      knownOptQ_subproblem K_X K_Y ℓ i (n - i.1 - 1 - k.1) k rfl,
      knownOptQ_subproblem K_X K_Y ℓ i (n - i.1 - 1 - k.1) k rfl]
    exact hopt ⟨i.1 + k.1, by omega⟩ x yhat
  have hres := isLeast_knownInferenceLoss_of_bellmanOptimal (Nat.sub_pos_of_lt i.2) P_Xi
    (subproblemKernels K_X i) K_Y hℓ hbdd hopt_sub
  have hv_eq : (∫ x, knownOptV (subproblemKernels K_X i) K_Y ℓ ⟨0, Nat.sub_pos_of_lt i.2⟩ x
        ∂ P_Xi) = ∫ x, knownOptV K_X K_Y ℓ i x ∂ P_Xi := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [knownOptV_def, knownOptV_def]
    refine iInf_congr fun yhat ↦ ?_
    exact knownOptQ_subproblem K_X K_Y ℓ i (n - i.1 - 1) ⟨0, Nat.sub_pos_of_lt i.2⟩ rfl x yhat
  simpa only [hv_eq] using hres

/-- Existence of a Bellman-optimal `MarkovKnownStrategy` whenever `YHat` is finite and nonempty
(without requiring `[StandardBorelSpace YHat]` or `[MeasurableSingletonClass YHat]`). -/
theorem exists_knownBellmanOptimal_of_finite {n : ℕ}
    [Finite YHat] [Nonempty YHat]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) :
    ∃ ψ_star : MarkovKnownStrategy X YHat n, IsKnownBellmanOptimal K_X K_Y ℓ ψ_star := by
  obtain ⟨ψ_off, hopt⟩ :=
    exists_offlineBellmanOptimal_of_finite (knownYXW K_Y) K_X hℓ hbdd
  rw [isOfflineBellmanOptimal_iff] at hopt
  refine ⟨ψ_off.toMarkovKnownStrategy, (isKnownBellmanOptimal_iff_offline K_X K_Y ℓ _).2 ?_⟩
  rw [isOfflineBellmanOptimal_iff]
  intro i π x yhat
  rw [probMeasure_unit_eq π ⟨Measure.dirac Unit.unit, inferInstance⟩]
  exact hopt i ⟨Measure.dirac Unit.unit, inferInstance⟩ x yhat

/-- Unconditional global known-model DP optimality for finite nonempty `YHat` with measurable
singletons. -/
theorem corollary_finite_knownBellmanOptimal_isLeast {n : ℕ} (hn : 0 < n)
    [Finite YHat] [MeasurableSingletonClass YHat] [Nonempty YHat]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (K_Y : Kernel X Y) [IsMarkovKernel K_Y]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) :
    ∃ ψ_star : MarkovKnownStrategy X YHat n,
      IsKnownBellmanOptimal K_X K_Y ℓ ψ_star ∧
      IsLeast
        (Set.range fun ψ : KnownStrategy X YHat n ↦ knownInferenceLoss P_X1 K_X K_Y ℓ ψ)
        (∫ x, knownOptV K_X K_Y ℓ ⟨0, hn⟩ x ∂ P_X1) ∧
      knownInferenceLoss P_X1 K_X K_Y ℓ ψ_star.toKnownStrategy =
        ∫ x, knownOptV K_X K_Y ℓ ⟨0, hn⟩ x ∂ P_X1 := by
  have _ : DiscreteMeasurableSpace YHat := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  have _ : StandardBorelSpace YHat := inferInstance
  obtain ⟨ψ_star, hopt⟩ := exists_knownBellmanOptimal_of_finite K_X K_Y hℓ hbdd
  obtain ⟨hle, heq⟩ := isLeast_knownInferenceLoss_of_bellmanOptimal hn P_X1 K_X K_Y hℓ hbdd hopt
  exact ⟨ψ_star, hopt, hle, heq⟩

end KnownBellmanDP

/-! ### Active steering in two-round known-model dynamic inference (`BL_DI_v1.tex:237`) -/

section KnownSteeringExample

/-- Bounded continuous contextual loss on `Bool × Bool × ℝ`: quadratic estimation error clamped at
`4` plus a state difficulty penalty (`0` at `true`, `2` at `false`). -/
def knownSteeringLoss (q : Bool × Bool × ℝ) : ℝ :=
  min 4 ((q.2.2 - if q.2.1 then 1 else 0) ^ 2) + if q.1 then 0 else 2

@[fun_prop]
lemma measurable_knownSteeringLoss : Measurable knownSteeringLoss := by
  have hy : Continuous (fun q : Bool × Bool × ℝ ↦ (if q.2.1 then (1 : ℝ) else 0)) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun q : Bool × Bool × ℝ ↦ (if q.1 then (0 : ℝ) else 2)) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (0 : ℝ) else 2)).comp
      continuous_fst
  exact ((continuous_const.min (((continuous_snd.comp continuous_snd).sub hy).pow 2)).add
    hx).measurable

lemma abs_knownSteeringLoss_le (q : Bool × Bool × ℝ) : |knownSteeringLoss q| ≤ 6 := by
  have h1 : 0 ≤ min (4 : ℝ) ((q.2.2 - if q.2.1 then 1 else 0) ^ 2) :=
    le_min (by norm_num) (sq_nonneg _)
  have h2 : (0 : ℝ) ≤ if q.1 then 0 else 2 := by cases q.1 <;> norm_num
  have h3 : (if q.1 then (0 : ℝ) else 2) ≤ 2 := by cases q.1 <;> norm_num
  have hnn : 0 ≤ knownSteeringLoss q := by dsimp [knownSteeringLoss]; linarith
  rw [abs_of_nonneg hnn, knownSteeringLoss]
  linarith [min_le_left (4 : ℝ) ((q.2.2 - if q.2.1 then 1 else 0) ^ 2)]

private def knownNextObsFn (p : Bool × ℝ) : Bool :=
  @ite _ (1 ≤ p.2) (Classical.propDecidable _) true false

private lemma measurable_knownNextObsFn : Measurable knownNextObsFn := by
  let _ : DecidablePred fun p : Bool × ℝ ↦ 1 ≤ p.2 := fun _ ↦ Classical.propDecidable _
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd) measurable_const measurable_const

/-- Controlled transition kernel steering the next observation to `true` iff `yhat ≥ 1`. -/
def knownSteeringObsKernel : Fin 1 → Kernel (Bool × ℝ) Bool :=
  fun _ ↦ Kernel.deterministic knownNextObsFn measurable_knownNextObsFn

scoped instance instIsMarkovKernelKnownSteeringObs (i : Fin 1) :
    IsMarkovKernel (knownSteeringObsKernel i) := by
  dsimp [knownSteeringObsKernel]; infer_instance

/-- Deterministic quantity kernel $K_{Y|X}(x) = \delta_{\mathrm{false}}$. -/
def knownSteeringYKernel : Kernel Bool Bool :=
  Kernel.const Bool (Measure.dirac false)

scoped instance instIsMarkovKernelKnownSteeringY : IsMarkovKernel knownSteeringYKernel := by
  dsimp [knownSteeringYKernel]; infer_instance

private lemma knownBarEll_steering (x : Bool) (yhat : ℝ) :
    knownBarEll knownSteeringYKernel knownSteeringLoss x yhat =
      min 4 (yhat ^ 2) + if x then 0 else 2 := by
  have hm : Measurable (fun y : Bool ↦ knownSteeringLoss (x, y, yhat)) :=
    measurable_knownSteeringLoss.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [knownBarEll_def, knownSteeringYKernel, Kernel.const_apply,
    integral_dirac' _ false hm.stronglyMeasurable]
  simp [knownSteeringLoss]

/-- **Active steering (`BL_DI_v1.tex:237`)**: in the known-model dynamic inference problem
`(knownSteeringObsKernel, knownSteeringYKernel, knownSteeringLoss)`, the round-0 myopic action
$\hat y_0 = 0$ achieves single-round cost `0` (strictly below action `1`, which pays `1`), yet the
Bellman-optimal strategy chooses $\hat y_0 = 1$ to steer `X_1` to `true`, achieving total two-round
optimal risk `1 < 2`. -/
theorem knownSteering_active_steering :
    (knownBarEll knownSteeringYKernel knownSteeringLoss true 0 <
      knownBarEll knownSteeringYKernel knownSteeringLoss true 1) ∧
    (let ψ_opt : MarkovKnownStrategy Bool ℝ 2 :=
      { estimator := fun i _ ↦ if i.1 = 0 then 1 else 0
        measurable_estimator := fun _ ↦ measurable_const }
    let ψ_myopic : MarkovKnownStrategy Bool ℝ 2 :=
      { estimator := fun _ _ ↦ 0
        measurable_estimator := fun _ ↦ measurable_const }
    IsKnownBellmanOptimal knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss ψ_opt ∧
    knownInferenceLoss (Measure.dirac true) knownSteeringObsKernel knownSteeringYKernel
        knownSteeringLoss ψ_opt.toKnownStrategy = 1 ∧
    knownInferenceLoss (Measure.dirac true) knownSteeringObsKernel knownSteeringYKernel
        knownSteeringLoss ψ_myopic.toKnownStrategy = 2) := by
  have hbar_ge : ∀ x yhat, (if x then (0 : ℝ) else 2) ≤
      knownBarEll knownSteeringYKernel knownSteeringLoss x yhat := fun x yhat ↦ by
    rw [knownBarEll_steering]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg yhat)]
  have hQ1 : ∀ (x : Bool) (yhat : ℝ),
      knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 1 x yhat =
        knownBarEll knownSteeringYKernel knownSteeringLoss x yhat := fun x yhat ↦
    knownOptQ_of_last (n := 2) _ _ _ (by decide : (1 : Fin 2).1 + 1 = 2) x yhat
  have hV1 : ∀ x : Bool,
      knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 1 x =
        if x then 0 else 2 := fun x ↦ by
    rw [knownOptV_def]
    refine le_antisymm ?_ (le_ciInf fun yhat ↦ ?_)
    · refine (ciInf_le ⟨0, ?_⟩ 0).trans ?_
      · rintro _ ⟨yhat, rfl⟩
        dsimp only
        rw [hQ1]
        have h := hbar_ge x yhat
        cases x
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith
        · simp only [↓reduceIte] at h; linarith
      · rw [hQ1, knownBarEll_steering]
        cases x <;> norm_num
    · rw [hQ1]; exact hbar_ge x yhat
  have hQ0 : ∀ (x : Bool) (yhat : ℝ),
      knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 0 x yhat =
        (min 4 (yhat ^ 2) + if x then 0 else 2) + if 1 ≤ yhat then 0 else 2 := fun x yhat ↦ by
    have hV1_meas : Measurable (fun x' : Bool ↦
        knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss 1 x') :=
      (continuous_of_discreteTopology (f := fun x' : Bool ↦
        knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss 1 x')).measurable
    rw [knownOptQ_of_lt (n := 2) _ _ _ (by decide : (0 : Fin 2).1 + 1 < 2), knownBarEll_steering,
      knownSteeringObsKernel, Kernel.deterministic_apply,
      show (⟨(0 : Fin 2).1 + 1, (by decide : (0 : Fin 2).1 + 1 < 2)⟩ : Fin 2) = 1 from rfl,
      integral_dirac' _ (knownNextObsFn (x, yhat)) hV1_meas.stronglyMeasurable, hV1]
    by_cases hy : 1 ≤ yhat
    · simp only [knownNextObsFn, hy, ↓reduceIte]
    · simp only [knownNextObsFn, hy, Bool.false_eq_true, ↓reduceIte]
  have hQ0_ge_one : ∀ x yhat, (if x then (1 : ℝ) else 3) ≤
      knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss
        0 x yhat := by
    intro x yhat
    rw [hQ0]
    by_cases hy : 1 ≤ yhat
    · have hmin : 1 ≤ min (4 : ℝ) (yhat ^ 2) := le_min (by norm_num) (by nlinarith)
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, hy]; linarith
      · simp only [↓reduceIte, hy]; linarith
    · have hmin : 0 ≤ min (4 : ℝ) (yhat ^ 2) := le_min (by norm_num) (sq_nonneg _)
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, hy]; linarith
      · simp only [↓reduceIte, hy]; linarith
  refine ⟨by rw [knownBarEll_steering, knownBarEll_steering]; norm_num, ?_⟩
  dsimp only
  have hopt : IsKnownBellmanOptimal (n := 2) knownSteeringObsKernel knownSteeringYKernel
      knownSteeringLoss
      { estimator := fun i _ ↦ if i.1 = 0 then 1 else 0
        measurable_estimator := fun _ ↦ measurable_const } := by
    intro i x yhat
    rcases i with ⟨i, hi⟩
    interval_cases i
    · have h1 : knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss 0 x 1 = if x then 1 else 3 := by
        rw [hQ0]
        cases x <;> norm_num
      change knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss
          0 x 1 ≤
        knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 0 x yhat
      rw [h1]
      exact hQ0_ge_one x yhat
    · change knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss
          1 x 0 ≤
        knownOptQ (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 1 x yhat
      rw [hQ1, hQ1, knownBarEll_steering]
      have h0 : min (4 : ℝ) ((0 : ℝ) ^ 2) + (if x then (0 : ℝ) else 2) =
          if x then 0 else 2 := by
        cases x <;> norm_num
      rw [h0]
      exact hbar_ge x yhat
  have hV0_true :
      knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel knownSteeringLoss 0 true =
        1 := by
    rw [knownOptV_def]
    refine le_antisymm ?_ (le_ciInf fun yhat ↦ by simpa using hQ0_ge_one true yhat)
    refine (ciInf_le ⟨1, ?_⟩ 1).trans ?_
    · rintro _ ⟨yhat, rfl⟩; simpa using hQ0_ge_one true yhat
    · rw [hQ0]; norm_num
  have hopt_loss : knownInferenceLoss (n := 2) (Measure.dirac true) knownSteeringObsKernel
      knownSteeringYKernel knownSteeringLoss
      (MarkovKnownStrategy.toKnownStrategy
        { estimator := fun i _ ↦ if i.1 = 0 then 1 else 0
          measurable_estimator := fun _ ↦ measurable_const }) = 1 := by
    have hL := (isLeast_knownInferenceLoss_of_bellmanOptimal (by decide : 0 < 2)
      (Measure.dirac true) knownSteeringObsKernel knownSteeringYKernel measurable_knownSteeringLoss
      ⟨6, abs_knownSteeringLoss_le⟩ hopt).2
    rw [show (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 from rfl] at hL
    have hV0_meas : Measurable (fun x : Bool ↦
        knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss 0 x) :=
      (continuous_of_discreteTopology (f := fun x : Bool ↦
        knownOptV (n := 2) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss 0 x)).measurable
    rw [hL, integral_dirac' _ true hV0_meas.stronglyMeasurable, hV0_true]
  refine ⟨hopt, hopt_loss, ?_⟩
  let ψm_known : MarkovKnownStrategy Bool ℝ 2 :=
    { estimator := fun _ _ ↦ 0, measurable_estimator := fun _ ↦ measurable_const }
  let ψm_off : MarkovOfflineStrategy Unit Bool ℝ 2 := ψm_known.toMarkovOfflineStrategy
  let πu : ProbabilityMeasure Unit := ⟨Measure.dirac Unit.unit, inferInstance⟩
  have hloss_eq :
      knownInferenceLoss (Measure.dirac true) knownSteeringObsKernel knownSteeringYKernel
          knownSteeringLoss ψm_known.toKnownStrategy =
        offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel' (Measure.dirac true)
          (knownYXW knownSteeringYKernel) knownSteeringLoss
          (ψm_off.toOfflineStrategy (Measure.dirac Unit.unit) unitZeroKernel')
          knownSteeringObsKernel := by
    rw [knownInferenceLoss_eq_offlineInferenceLoss (Measure.dirac Unit.unit) unitZeroKernel'
      (Measure.dirac true) knownSteeringObsKernel knownSteeringYKernel
      measurable_knownSteeringLoss ψm_known.toKnownStrategy]
    congr 1
    ext i p
    simp [ψm_off, ψm_known, MarkovOfflineStrategy.toOfflineStrategy_estimator]
  have hcomp_bind : unitZeroKernel' ∘ₘ Measure.dirac Unit.unit = Measure.dirac Fin.elim0 := by
    ext s hs
    rw [Measure.bind_apply hs unitZeroKernel'.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), unitZeroKernel'_def,
      Kernel.deterministic_apply]
  have hL1 : ∀ x : Bool, offlineLossToGo (knownYXW knownSteeringYKernel) knownSteeringObsKernel
      knownSteeringLoss ψm_off 1 πu x = if x then 0 else 2 :=
    fun x ↦ by
      rw [offlineLossToGo_of_last (knownYXW knownSteeringYKernel) knownSteeringObsKernel
        measurable_knownSteeringLoss ⟨6, abs_knownSteeringLoss_le⟩ ψm_off
        (by decide : (1 : Fin 2).1 + 1 = 2) πu x,
        ← knownBarEll_eq_posteriorExpectedLoss knownSteeringYKernel knownSteeringLoss πu x _]
      change knownBarEll knownSteeringYKernel knownSteeringLoss x 0 = if x then 0 else 2
      rw [knownBarEll_steering]; simp
  have hL0 : offlineLossToGo (knownYXW knownSteeringYKernel) knownSteeringObsKernel
      knownSteeringLoss ψm_off 0 πu true = 2 := by
    rw [offlineLossToGo_of_lt (knownYXW knownSteeringYKernel) knownSteeringObsKernel
      measurable_knownSteeringLoss ⟨6, abs_knownSteeringLoss_le⟩ ψm_off
      (by decide : (0 : Fin 2).1 + 1 < 2) πu true,
      ← knownBarEll_eq_posteriorExpectedLoss knownSteeringYKernel knownSteeringLoss πu true _]
    have hbar0 : knownBarEll knownSteeringYKernel knownSteeringLoss true
        (ψm_off.estimator 0 (πu, true)) = 0 := by
      change knownBarEll knownSteeringYKernel knownSteeringLoss true 0 = 0
      rw [knownBarEll_steering]; simp
    have hker0 : knownSteeringObsKernel 0 (true, ψm_off.estimator 0 (πu, true)) =
        Measure.dirac false := by
      change Kernel.deterministic knownNextObsFn measurable_knownNextObsFn (true, (0 : ℝ)) =
        Measure.dirac false
      rw [Kernel.deterministic_apply]
      have hnot : ¬ (1 : ℝ) ≤ 0 := by norm_num
      simp [knownNextObsFn, hnot]
    rw [show (⟨(0 : Fin 2).1 + 1, (by decide : (0 : Fin 2).1 + 1 < 2)⟩ : Fin 2) = 1 from rfl]
    change _ + ∫ (x' : Bool), _
        ∂(knownSteeringObsKernel 0 (true, ψm_off.estimator 0 (πu, true))) = 2
    rw [hbar0, hker0, zero_add, integral_dirac _ false, hL1]
    simp
  rw [hloss_eq, offlineInferenceLoss_markov_eq_integral_lossToGo (by decide : 0 < 2)
    (Measure.dirac Unit.unit) unitZeroKernel' (Measure.dirac true) (knownYXW knownSteeringYKernel)
    measurable_knownSteeringLoss ⟨6, abs_knownSteeringLoss_le⟩ ψm_off knownSteeringObsKernel,
    hcomp_bind, Measure.dirac_prod,
    show (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 from rfl]
  have hm_base : Measurable (fun p : ProbabilityMeasure Unit × Bool ↦
      offlineLossToGo (knownYXW knownSteeringYKernel) knownSteeringObsKernel knownSteeringLoss
        ψm_off 0 p.1 p.2) :=
    measurable_offlineLossToGo (knownYXW knownSteeringYKernel) knownSteeringObsKernel
      measurable_knownSteeringLoss ⟨6, abs_knownSteeringLoss_le⟩ ψm_off 0
  have hm_int : Measurable (fun p : (Fin 0 → Unit) × Bool ↦
      offlineLossToGo (knownYXW knownSteeringYKernel) knownSteeringObsKernel knownSteeringLoss
        ψm_off 0 (offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel' p.1) p.2) :=
    hm_base.comp (((measurable_offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel').comp
      measurable_fst).prodMk measurable_snd)
  rw [integral_map measurable_prodMk_left.aemeasurable hm_int.aestronglyMeasurable,
    integral_dirac _ true]
  dsimp only
  rw [probMeasure_unit_eq (offlinePosterior (Measure.dirac Unit.unit) unitZeroKernel' Fin.elim0) πu]
  exact hL0

end KnownSteeringExample

/-! ### Non-stationary $K_{Y_i|X_i}$ counterexample (`BL_DI_v1.tex:172` vs. `197-229`) -/

section KnownNonstationaryCounterexample

/-- One-round trajectory step kernel at round `n + 1` using round-indexed `K_Y`. -/
def knownNonstationaryStepKernel {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (P_X1 : Measure X)
    (K_X : Fin n → Kernel (X × YHat) X) (K_Y : Fin (n + 1) → Kernel X Y)
    (ψ_last : ((Fin (n + 1) → X) × (Fin n → YHat)) → YHat) (hψ : Measurable ψ_last) :
    Kernel (KnownSample X Y YHat n) (X × Y × YHat) :=
  knownStepKernel P_X1 K_X (K_Y (Fin.last n)) ψ_last hψ

/-- Joint trajectory measure on `KnownSample X Y YHat n` with round-indexed quantity kernels
`K_Y : Fin n → Kernel X Y` (`BL_DI_v1.tex:172`). -/
def knownNonstationaryMeasure {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] (P_X1 : Measure X) :
    ∀ {n : ℕ}, (Fin (n - 1) → Kernel (X × YHat) X) → (Fin n → Kernel X Y) →
      KnownStrategy X YHat n → Measure (KnownSample X Y YHat n)
  | 0, _, _, _ => Measure.dirac Fin.elim0
  | n + 1, K_X, K_Y, ψ =>
      let μ_prev := knownNonstationaryMeasure P_X1
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)
        (fun j : Fin n ↦ K_Y j.castSucc) ψ.init
      let κ := knownNonstationaryStepKernel P_X1 K_X K_Y (ψ.estimator (Fin.last n))
        (ψ.measurable_estimator (Fin.last n))
      (μ_prev ⊗ₘ κ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1 p.2)

/-- Expected cumulative inference loss $\mathbb{E}[\sum_{i=1}^n \ell(X_i, Y_i, \widehat{Y}_i)]$
under round-indexed quantity kernels `K_Y : Fin n → Kernel X Y` (`BL_DI_v1.tex:172`,
Eq. `eq:di_loss`). -/
def knownNonstationaryInferenceLoss {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] {n : ℕ} (P_X1 : Measure X)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (K_Y : Fin n → Kernel X Y)
    (ℓ : X × Y × YHat → ℝ) (ψ : KnownStrategy X YHat n) : ℝ :=
  ∫ ω, (∑ i : Fin n, ℓ (knownX i ω, knownY i ω, knownYHat i ω))
    ∂ knownNonstationaryMeasure P_X1 K_X K_Y ψ

/-- When `K_Y` is constant across rounds (`fun _ ↦ K`), `knownNonstationaryMeasure` reduces
identically to `knownMeasure`. -/
theorem knownNonstationaryMeasure_const {X Y YHat : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace YHat] (P_X1 : Measure X) (K : Kernel X Y) :
    ∀ {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ψ : KnownStrategy X YHat n),
      knownNonstationaryMeasure P_X1 K_X (fun _ ↦ K) ψ = knownMeasure P_X1 K_X K ψ
  | 0, _, _ => rfl
  | _ + 1, K_X, ψ => by
      simp only [knownNonstationaryMeasure, knownMeasure, knownNonstationaryStepKernel]
      rw [knownNonstationaryMeasure_const P_X1 K _ ψ.init]

private lemma dirac_compProd_of_eq_dirac {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : A) (κ : Kernel A B) [IsMarkovKernel κ] {b : B} (hb : κ a = Measure.dirac b) :
    (Measure.dirac a) ⊗ₘ κ = Measure.dirac (a, b) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    hb, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
  rfl

private def twoRoundConstKnownStrategy (c₀ c₁ : ℝ) : KnownStrategy ℝ ℝ 2 where
  estimator i _ := if i.1 = 0 then c₀ else c₁
  measurable_estimator _ := measurable_const

private lemma knownNonstationaryMeasure_twoRound (c₀ c₁ : ℝ) :
    let P_X1 : Measure ℝ := Measure.dirac 0
    let K_X : Fin 1 → Kernel (ℝ × ℝ) ℝ := fun _ ↦ Kernel.const (ℝ × ℝ) (Measure.dirac 0)
    let K_Y : Fin 2 → Kernel ℝ ℝ :=
      fun i ↦ Kernel.const ℝ (Measure.dirac (if i.1 = 0 then (0 : ℝ) else 1))
    knownNonstationaryMeasure P_X1 K_X K_Y (twoRoundConstKnownStrategy c₀ c₁) =
      Measure.dirac (Fin.snoc (Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀)) ((0 : ℝ), 1, c₁)) := by
  intro P_X1 K_X K_Y
  let ω₁ : KnownSample ℝ ℝ ℝ 1 := Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀)
  have h1 : knownNonstationaryMeasure P_X1
      (fun j : Fin 0 ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 1 1)⟩)
      (fun j : Fin 1 ↦ K_Y j.castSucc) (twoRoundConstKnownStrategy c₀ c₁).init =
      Measure.dirac ω₁ := by
    rw [knownNonstationaryMeasure, knownNonstationaryMeasure, knownNonstationaryStepKernel]
    have hstep0 : knownStepKernel P_X1
        (fun j : Fin 0 ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le 1 1)⟩)
        (K_Y (Fin.castSucc (Fin.last 0)))
        ((twoRoundConstKnownStrategy c₀ c₁).init.estimator (Fin.last 0))
        ((twoRoundConstKnownStrategy c₀ c₁).init.measurable_estimator (Fin.last 0))
        Fin.elim0 =
        Measure.dirac ((0 : ℝ), (0 : ℝ), c₀) := by
      rw [knownStepKernel_apply, knownNextObsKernel_zero, Kernel.const_apply]
      refine dirac_compProd_of_eq_dirac (0 : ℝ) _ ?_
      rw [knownYZKernel_apply]
      simp [K_Y, twoRoundConstKnownStrategy, Measure.dirac_prod_dirac]
    rw [dirac_compProd_of_eq_dirac Fin.elim0 _ hstep0, Measure.map_dirac]
  rw [knownNonstationaryMeasure, knownNonstationaryStepKernel, h1]
  have hstep1 : knownStepKernel P_X1 K_X (K_Y (Fin.last 1))
      ((twoRoundConstKnownStrategy c₀ c₁).estimator (Fin.last 1))
      ((twoRoundConstKnownStrategy c₀ c₁).measurable_estimator (Fin.last 1)) ω₁ =
      Measure.dirac ((0 : ℝ), (1 : ℝ), c₁) := by
    rw [knownStepKernel_apply, knownNextObsKernel_succ_apply]
    simp only [K_X, Kernel.const_apply]
    refine dirac_compProd_of_eq_dirac (0 : ℝ) _ ?_
    rw [knownYZKernel_apply]
    simp [K_Y, twoRoundConstKnownStrategy, Measure.dirac_prod_dirac]
  rw [dirac_compProd_of_eq_dirac ω₁ _ hstep1, Measure.map_dirac]

/-- **Non-stationary $K_{Y_i|X_i}$ counterexample (`BL_DI_v1.tex:172` vs. `197-229`)**:
for bounded continuous $\ell(x, y, \hat y) = \min(1, (y - \hat y)^2)$ on $\mathbb{R}$,
initial observation $X_1 = 0$, deterministic transition $X_2 = 0$, and non-stationary quantity
kernels $K_{Y_1|X_1}(x) = \delta_0$ and $K_{Y_2|X_2}(x) = \delta_1$:
(1) no single round-independent $\bar\ell : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
    matches $\int \ell(x, y, \hat y)\, K_{Y_i|X_i}(\mathrm{d}y \mid x)$ in both rounds
    (`BL_DI_v1.tex:207`); and
(2) no single round-independent $\bar\ell : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
    satisfies Eq. `eq:di_mdp` across all two-round strategies `KnownStrategy ℝ ℝ 2`. -/
theorem nonstationary_knownBarEll_counterexample :
    let P_X1 : Measure ℝ := Measure.dirac 0
    let K_X : Fin 1 → Kernel (ℝ × ℝ) ℝ := fun _ ↦ Kernel.const (ℝ × ℝ) (Measure.dirac 0)
    let K_Y : Fin 2 → Kernel ℝ ℝ :=
      fun i ↦ Kernel.const ℝ (Measure.dirac (if i.1 = 0 then (0 : ℝ) else 1))
    let ℓ : ℝ × ℝ × ℝ → ℝ := fun q ↦ min 1 ((q.2.1 - q.2.2) ^ 2)
    Measurable ℓ ∧ (∀ q, |ℓ q| ≤ 1) ∧
    (¬ ∃ barEll : ℝ × ℝ → ℝ, ∀ (i : Fin 2) (x yhat : ℝ),
      barEll (x, yhat) = ∫ y, ℓ (x, y, yhat) ∂ K_Y i x) ∧
    (¬ ∃ barEll : ℝ × ℝ → ℝ, ∀ ψ : KnownStrategy ℝ ℝ 2,
      knownNonstationaryInferenceLoss P_X1 K_X K_Y ℓ ψ =
        ∫ ω, (∑ i : Fin 2, barEll (knownX i ω, knownYHat i ω))
          ∂ knownNonstationaryMeasure P_X1 K_X K_Y ψ) := by
  intro P_X1 K_X K_Y ℓ
  have hℓ_meas : Measurable ℓ :=
    (continuous_const.min (((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)).pow 2)).measurable
  have hℓ_bdd : ∀ q, |ℓ q| ≤ 1 := fun q ↦ by
    have hnn : 0 ≤ ℓ q := le_min zero_le_one (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    exact min_le_left _ _
  refine ⟨hℓ_meas, hℓ_bdd, ?_, ?_⟩
  · rintro ⟨barEll, hbar⟩
    have h0 := hbar 0 0 0
    have h1 := hbar 1 0 0
    have hint0 : (∫ y : ℝ, ℓ (0, y, 0) ∂ K_Y 0 0) = 0 := by
      simp [K_Y, ℓ, integral_dirac]
    have hint1 : (∫ y : ℝ, ℓ (0, y, 0) ∂ K_Y 1 0) = 1 := by
      simp [K_Y, ℓ, integral_dirac]
    linarith
  · rintro ⟨barEll, hmdp⟩
    have heval : ∀ c₀ c₁ : ℝ,
        min (1 : ℝ) ((0 - c₀) ^ 2) + min (1 : ℝ) ((1 - c₁) ^ 2) =
          barEll (0, c₀) + barEll (0, c₁) := by
      intro c₀ c₁
      have h := hmdp (twoRoundConstKnownStrategy c₀ c₁)
      have hmeas := knownNonstationaryMeasure_twoRound c₀ c₁
      have hidx0 : (Fin.snoc (Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀)) ((0 : ℝ), 1, c₁) :
          KnownSample ℝ ℝ ℝ 2) 0 = ((0 : ℝ), (0 : ℝ), c₀) := by
        change Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) (Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀))
          ((0 : ℝ), 1, c₁) (Fin.castSucc (Fin.last 0)) = _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hidx1 : (Fin.snoc (Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀)) ((0 : ℝ), 1, c₁) :
          KnownSample ℝ ℝ ℝ 2) 1 = ((0 : ℝ), (1 : ℝ), c₁) := by
        change Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) (Fin.snoc Fin.elim0 ((0 : ℝ), (0 : ℝ), c₀))
          ((0 : ℝ), 1, c₁) (Fin.last 1) = _
        rw [Fin.snoc_last]
      rw [knownNonstationaryInferenceLoss, hmeas, integral_dirac, integral_dirac] at h
      simpa only [Fin.sum_univ_two, knownX_apply, knownY_apply, knownYHat_apply, hidx0, hidx1,
        ℓ] using h
    have h00 := heval 0 0
    have h11 := heval 1 1
    have h01 := heval 0 1
    norm_num at h00 h11 h01
    linarith

end KnownNonstationaryCounterexample

end Papers.arxiv_2301_00032

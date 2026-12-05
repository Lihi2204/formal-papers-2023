module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_01639.Characterization
public import Papers.arxiv_2301_01639.DiscreteSheet
public import Papers.arxiv_2301_01639.StripReconstruction

/-!
# Multi-Parameter Fractional Ornstein–Uhlenbeck Random Fields and Synthesis

This module connects the discrete fractional Gaussian sheet constructions of
`Papers.arxiv_2301_01639.DiscreteSheet` directly to the stochastic field predicates, class
$\mathcal{G}_{\Theta}$, Lamperti correspondence, and autoregressive difference-equation
characterization and uniqueness theorems of `Papers.arxiv_2301_01639.Characterization`:

1. **First- and Second-Kind Fractional Ornstein–Uhlenbeck Instantiations**:
   * Stationary increments of `fbsIntGrid N` (`isStationaryIncrementField_fbsIntGrid`) and
     `fouFirstNoise N` (`isStationaryIncrementField_fouFirstNoise`), and class membership
     `MemClassG (fbsLaw H hH0 hH1) Θ (fouFirstNoise N)` (`memClassG_fouFirstNoise`) proved via the
     $L^1$ unit-increment criterion `memClassG_of_integrable_squareIncrement`.
   * Stationarity (`isStationaryDiscreteField_fouFirstKind`), coordinate-axis exponential boundary
     decay (`tendstoInMeasure_exp_mul_update_fouFirstKind_atBot`), unique `MemClassG` driving noise
     existence (`existsUnique_memClassG_fouFirstKind`), canonical pathwise driving noise
     `exactFouFirstNoise Θ`, and almost-sure agreement of any `MemClassG` driving noise of
     `fouFirstKind Θ` with `fouFirstNoise N` (`ae_eq_fouFirstNoise_of_memClassG_recursion`).
   * Discrete $H$-self-similarity of `fbsExpGrid N` (`isSelfSimilarDiscreteField_fbsExpGrid`),
     Lamperti-inverse stationarity of `fouSecondKind H` (`isStationaryDiscreteField_fouSecondKind`),
     class membership `MemClassG (fbsLaw H hH0 hH1) H (fouSecondNoise H)`
     (`memClassG_fouSecondNoise`), everywhere-pointwise recursion
     (`fouSecondKind_eq_weightedPrev_add_fouSecondNoise`), and uniqueness
     (`fouSecondNoise_eq_unique`).
2. **Boundary-Extension Impossibility via `IsStationaryIncrementField`**:
   * Non-existence of stationary-increment anti-diagonal-strip extensions of `fbsIntGrid 2` from
     $\mathbb{N}_0^2$ or $\mathbb{N}_+^2$
     (`not_exists_isStationaryIncrementField_natZero_extension`,
     `not_exists_isStationaryIncrementField_posNat_extension`).
3. **Intended-Domain Non-Vacuity**:
   * Joint $N$-dimensional inhabitation (`exists_distinct_stationary_ornsteinUhlenbeck_fields`) and
     an unconditional, hypothesis-free two-dimensional Brownian-sheet specialization at
     $H = (1/2, 1/2)$ (`ornsteinUhlenbeck_two_half_nonvacuous`).

## Main declarations

* `Papers.arxiv_2301_01639.isStationaryIncrementField_fbsIntGrid`,
  `Papers.arxiv_2301_01639.isStationaryIncrementField_fouFirstNoise`,
  `Papers.arxiv_2301_01639.memClassG_fouFirstNoise`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_fouFirstKind`,
  `Papers.arxiv_2301_01639.tendstoInMeasure_exp_mul_update_fouFirstKind_atBot`,
  `Papers.arxiv_2301_01639.existsUnique_memClassG_fouFirstKind`
* `Papers.arxiv_2301_01639.exactFouFirstNoise`,
  `Papers.arxiv_2301_01639.exactFouFirstNoise_def`,
  `Papers.arxiv_2301_01639.exactFouFirstNoise_apply`,
  `Papers.arxiv_2301_01639.memClassG_exactFouFirstNoise`,
  `Papers.arxiv_2301_01639.fouFirstKind_eq_weightedPrev_add_exactFouFirstNoise`,
  `Papers.arxiv_2301_01639.ae_eq_fouFirstNoise_of_memClassG_recursion`,
  `Papers.arxiv_2301_01639.exactFouFirstNoise_ae_eq_fouFirstNoise`
* `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_fbsExpGrid`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_fouSecondKind`,
  `Papers.arxiv_2301_01639.memClassG_fouSecondNoise`,
  `Papers.arxiv_2301_01639.fouSecondKind_eq_weightedPrev_add_fouSecondNoise`,
  `Papers.arxiv_2301_01639.fouSecondNoise_eq_unique`
* `Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_natZero_extension`,
  `Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_posNat_extension`
* `Papers.arxiv_2301_01639.exists_distinct_stationary_ornsteinUhlenbeck_fields`,
  `Papers.arxiv_2301_01639.ornsteinUhlenbeck_two_half_nonvacuous`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{subsec:example}`, `\label{eq:recursion3}`:
    `Papers.arxiv_2301_01639.memClassG_fouFirstNoise`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_fouFirstKind`,
    `Papers.arxiv_2301_01639.existsUnique_memClassG_fouFirstKind`,
    `Papers.arxiv_2301_01639.ae_eq_fouFirstNoise_of_memClassG_recursion`,
    `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_fbsExpGrid`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_fouSecondKind`,
    `Papers.arxiv_2301_01639.memClassG_fouSecondNoise`,
    `Papers.arxiv_2301_01639.fouSecondKind_eq_weightedPrev_add_fouSecondNoise`,
    `Papers.arxiv_2301_01639.fouSecondNoise_eq_unique`,
    `Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_natZero_extension`,
    `Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_posNat_extension`,
    `Papers.arxiv_2301_01639.exists_distinct_stationary_ornsteinUhlenbeck_fields`,
    `Papers.arxiv_2301_01639.ornsteinUhlenbeck_two_half_nonvacuous`.

## Formalization notes

* In `discretefields-arxiv.tex` (`arXiv:2301.01639v1`),
  `\label{subsec:example}` (lines 895–896) proposes restricting a continuous self-similar Gaussian
  stationary-rectangular-increment field $\tilde{X}$ ($\mathbb{E}[\tilde{X}(1, 1)^2] = 1$) to
  $\mathbb{N}^2$ and extending it to $\mathbb{Z}^2$ by setting $G_{t, -t} = G_{t, -t - 1} = 0$ and
  requiring stationary increments. Because self-similarity forces $\tilde{X}$ to vanish almost
  surely along the coordinate axes while $\mathcal{G}_\Theta$ prescribes vanishing along the
  anti-diagonal lines $t_1 + t_2 \in \{-1, 0\}$, these conditions cannot hold simultaneously for raw
  point evaluations on $\mathbb{N}_0^2$ or $\mathbb{N}_+^2$
  (`Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_natZero_extension`,
  `Papers.arxiv_2301_01639.not_exists_isStationaryIncrementField_posNat_extension`).
  Reconstructing the noise from the unit-square increments $\Delta_t \tilde{X}$ via
  `stripReconstruct` (`Papers.arxiv_2301_01639.fouFirstNoise`) preserves
  $\Delta_t G = \Delta_t \tilde{X}$ across $\mathbb{Z}^N$, satisfies `MemClassG`
  (`Papers.arxiv_2301_01639.memClassG_fouFirstNoise`), and yields the stationary fractional
  Ornstein–Uhlenbeck field of the first kind
  (`Papers.arxiv_2301_01639.isStationaryDiscreteField_fouFirstKind`).
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. First- and second-kind fractional Ornstein–Uhlenbeck predicate instantiations -/

section FirstAndSecondKind

/-- The integer-lattice restriction `fbsIntGrid N` of the $N$-parameter fractional Brownian sheet is
a stationary-increment discrete random field under `fbsLaw H hH0 hH1`. -/
theorem isStationaryIncrementField_fbsIntGrid {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsStationaryIncrementField (fbsLaw H hH0 hH1) (fbsIntGrid N) :=
  fun s _ ts ↦ identDistrib_squareIncrement_fbsIntGrid_shift hH0 hH1 s ts

/-- The strip-reconstructed fractional Gaussian noise `fouFirstNoise N` has stationary increments
under `fbsLaw H hH0 hH1`. -/
theorem isStationaryIncrementField_fouFirstNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsStationaryIncrementField (fbsLaw H hH0 hH1) (fouFirstNoise N) :=
  fun s _ ts ↦ identDistrib_squareIncrement_fouFirstNoise_shift hH0 hH1 s ts

/-- For every Hurst multi-index $H \in (0, 1]^N$ and damping multi-index $\Theta \in (0, \infty)^N$,
the Gaussian noise field `fouFirstNoise N` belongs to class $\mathcal{G}_{\Theta}$ under
`fbsLaw H hH0 hH1`. -/
theorem memClassG_fouFirstNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    MemClassG (fbsLaw H hH0 hH1) Θ (fouFirstNoise N) := by
  refine memClassG_of_integrable_squareIncrement hΘ
    (isStationaryIncrementField_fouFirstNoise hH0 hH1)
    (fun _ ht ↦ fouFirstNoise_eq_zero_of_sum_mem_Icc ht) ?_
  have heq : squareIncrement (fouFirstNoise N) (fun _ ↦ 1) =
      fbsRectInc (fun _ ↦ ((1 : ℤ) : ℝ) - 1) (fun _ ↦ ((1 : ℤ) : ℝ)) := by
    ext ω
    rw [squareIncrement_fouFirstNoise, squareIncrement_fbsIntGrid_eq_fbsRectInc]
  rw [heq]
  exact integrable_fbsRectInc hH0 hH1 _ _

/-- For every $H \in (0, 1]^N$ and $\Theta \in (0, \infty)^N$, the discrete fractional
Ornstein–Uhlenbeck field `fouFirstKind Θ` is stationary under `fbsLaw H hH0 hH1`. -/
theorem isStationaryDiscreteField_fouFirstKind {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    IsStationaryDiscreteField (fbsLaw H hH0 hH1) (fouFirstKind Θ) :=
  fun s _ ts ↦ identDistrib_fouFirstKind_shift hH0 hH1 hΘ s ts

/-- Coordinate-axis exponential boundary decay in probability of `fouFirstKind Θ` as $m \to -\infty$
under `fbsLaw H hH0 hH1`. -/
theorem tendstoInMeasure_exp_mul_update_fouFirstKind_atBot {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    (j : Fin N) (t : Fin N → ℤ) :
    TendstoInMeasure (fbsLaw H hH0 hH1)
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * fouFirstKind Θ (Function.update t j m) ω)
      Filter.atBot 0 :=
  (isStationaryDiscreteField_fouFirstKind hH0 hH1 hΘ).tendstoInMeasure_exp_mul_update_atBot hΘ j t

/-- `fouFirstKind Θ` admits a unique everywhere-pointwise driving noise field $G \in
\mathcal{G}_{\Theta}$ under `fbsLaw H hH0 hH1`. -/
theorem existsUnique_memClassG_fouFirstKind {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    ∃! G : (Fin N → ℤ) → FbsSpace N → ℝ,
      MemClassG (fbsLaw H hH0 hH1) Θ G ∧
        ∀ t ω, fouFirstKind Θ t ω = weightedPrev Θ (fouFirstKind Θ) t ω + squareIncrement G t ω :=
  (isStationaryDiscreteField_fouFirstKind hH0 hH1 hΘ).existsUnique_memClassG hΘ

/-- Canonical pathwise driving noise `selfSimilarNoise Θ (discreteLamperti Θ (fouFirstKind Θ))`
satisfying the autoregressive difference equation for `fouFirstKind Θ` at every sample point. -/
noncomputable def exactFouFirstNoise {N : ℕ} (Θ : Fin N → ℝ) :
    (Fin N → ℤ) → FbsSpace N → ℝ :=
  selfSimilarNoise Θ (discreteLamperti Θ (fouFirstKind Θ))

/-- Definitional expansion of `exactFouFirstNoise`. -/
theorem exactFouFirstNoise_def {N : ℕ} (Θ : Fin N → ℝ) :
    exactFouFirstNoise Θ = selfSimilarNoise Θ (discreteLamperti Θ (fouFirstKind Θ)) :=
  rfl

/-- Pointwise evaluation formula for `exactFouFirstNoise`. -/
@[grind =]
theorem exactFouFirstNoise_apply {N : ℕ} (Θ : Fin N → ℝ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    exactFouFirstNoise Θ t ω = selfSimilarNoise Θ (discreteLamperti Θ (fouFirstKind Θ)) t ω :=
  rfl

/-- `exactFouFirstNoise Θ` belongs to class $\mathcal{G}_{\Theta}$ under `fbsLaw H hH0 hH1`. -/
theorem memClassG_exactFouFirstNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    MemClassG (fbsLaw H hH0 hH1) Θ (exactFouFirstNoise Θ) :=
  (isStationaryDiscreteField_fouFirstKind hH0 hH1 hΘ).memClassG_selfSimilarNoise_discreteLamperti hΘ

/-- `fouFirstKind Θ` satisfies the autoregressive difference equation with driving noise
`exactFouFirstNoise Θ` at every lattice point $t \in \mathbb{Z}^N$ and sample point $\omega$. -/
theorem fouFirstKind_eq_weightedPrev_add_exactFouFirstNoise {N : ℕ} (Θ : Fin N → ℝ)
    (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouFirstKind Θ t ω =
      weightedPrev Θ (fouFirstKind Θ) t ω + squareIncrement (exactFouFirstNoise Θ) t ω := by
  rw [exactFouFirstNoise_def, squareIncrement_selfSimilarNoise, squareIncrement_discreteLamperti,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

/-- Any driving noise $G \in \mathcal{G}_{\Theta}$ satisfying the pointwise autoregressive
difference equation for `fouFirstKind Θ` agrees almost surely under `fbsLaw H hH0 hH1` with
`fouFirstNoise N` at every $t \in \mathbb{Z}^N$. -/
theorem ae_eq_fouFirstNoise_of_memClassG_recursion {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ}
    {G : (Fin N → ℤ) → FbsSpace N → ℝ}
    (hG : MemClassG (fbsLaw H hH0 hH1) Θ G)
    (hrec : ∀ t ω,
      fouFirstKind Θ t ω = weightedPrev Θ (fouFirstKind Θ) t ω + squareIncrement G t ω) :
    ∀ t : Fin N → ℤ, G t =ᵐ[fbsLaw H hH0 hH1] fouFirstNoise N t := by
  have hrec_ae : ∀ t : Fin N → ℤ, fouFirstKind Θ t =ᵐ[fbsLaw H hH0 hH1] fun ω ↦
      weightedPrev Θ (fouFirstKind Θ) t ω + squareIncrement (fouFirstNoise N) t ω := by
    intro t
    filter_upwards [ae_forall_fouFirstKind_eq_recursion hH0 hH1 hG.pos_theta] with ω hω using hω t
  exact memClassG_ae_unique_of_recursion hG (memClassG_fouFirstNoise hH0 hH1 hG.pos_theta)
    (fun t ↦ Filter.Eventually.of_forall (hrec t)) hrec_ae

/-- `exactFouFirstNoise Θ` agrees almost surely with `fouFirstNoise N` at every $t \in \mathbb{Z}^N$
under `fbsLaw H hH0 hH1`. -/
theorem exactFouFirstNoise_ae_eq_fouFirstNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    (t : Fin N → ℤ) :
    exactFouFirstNoise Θ t =ᵐ[fbsLaw H hH0 hH1] fouFirstNoise N t :=
  ae_eq_fouFirstNoise_of_memClassG_recursion hH0 hH1 (memClassG_exactFouFirstNoise hH0 hH1 hΘ)
    (fouFirstKind_eq_weightedPrev_add_exactFouFirstNoise Θ) t

/-- Exponential-grid sampling `fbsExpGrid N` of `fbsField N` is a discrete $H$-self-similar random
field under `fbsLaw H hH0 hH1`. -/
theorem isSelfSimilarDiscreteField_fbsExpGrid {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsSelfSimilarDiscreteField (fbsLaw H hH0 hH1) H (fbsExpGrid N) :=
  ⟨hH0, fun s _ ts ↦ identDistrib_fbsExpGrid_shift hH0 hH1 s ts⟩

/-- The discrete fractional Ornstein–Uhlenbeck field of the second kind `fouSecondKind H` is
stationary under `fbsLaw H hH0 hH1` via the inverse Lamperti transformation. -/
theorem isStationaryDiscreteField_fouSecondKind {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsStationaryDiscreteField (fbsLaw H hH0 hH1) (fouSecondKind H) := by
  rw [fouSecondKind_def]
  exact (isSelfSimilarDiscreteField_fbsExpGrid hH0 hH1).discreteLampertiInv

/-- The second-kind driving noise `fouSecondNoise H` belongs to class $\mathcal{G}_H$ under
`fbsLaw H hH0 hH1`. -/
theorem memClassG_fouSecondNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    MemClassG (fbsLaw H hH0 hH1) H (fouSecondNoise H) := by
  rw [fouSecondNoise_def]
  exact (isSelfSimilarDiscreteField_fbsExpGrid hH0 hH1).memClassG_selfSimilarNoise

/-- `fouSecondKind H` satisfies the autoregressive difference equation with driving noise
`fouSecondNoise H` at every lattice point $t \in \mathbb{Z}^N$ and every sample point $\omega$. -/
theorem fouSecondKind_eq_weightedPrev_add_fouSecondNoise {N : ℕ} (H : Fin N → ℝ)
    (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouSecondKind H t ω =
      weightedPrev H (fouSecondKind H) t ω + squareIncrement (fouSecondNoise H) t ω := by
  have hY : discreteLamperti H (fouSecondKind H) = fbsExpGrid N := by
    rw [fouSecondKind_def, discreteLamperti_discreteLampertiInv]
  rw [fouSecondNoise_def, ← hY, squareIncrement_selfSimilarNoise, squareIncrement_discreteLamperti,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

/-- `fouSecondNoise H` is the unique field in class $\mathcal{G}_H$ driving `fouSecondKind H`. -/
theorem fouSecondNoise_eq_unique {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    {G : (Fin N → ℤ) → FbsSpace N → ℝ}
    (hG : MemClassG (fbsLaw H hH0 hH1) H G)
    (hrec : ∀ t ω,
      fouSecondKind H t ω = weightedPrev H (fouSecondKind H) t ω + squareIncrement G t ω) :
    G = fouSecondNoise H :=
  memClassG_unique_of_recursion hG (memClassG_fouSecondNoise hH0 hH1) hrec
    (fouSecondKind_eq_weightedPrev_add_fouSecondNoise H)

end FirstAndSecondKind

/-! ### 2. Boundary-extension impossibility in terms of `IsStationaryIncrementField` -/

section BoundaryImpossibility

/-- For every Hurst pair $H \in (0, 1]^2$, no $\mathbb{Z}^2$-indexed random field $G$ on any
probability space simultaneously satisfies `IsStationaryIncrementField P G`, vanishes almost surely
along $t_1 + t_2 \in \{-1, 0\}$, and matches `fbsIntGrid 2` in finite-dimensional distributions on
$\mathbb{N}_0^2$. -/
theorem not_exists_isStationaryIncrementField_natZero_extension {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : (Fin 2 → ℤ) → Ω → ℝ),
        IsStationaryIncrementField P G ∧
        (∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0) ∧
        (∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ),
          IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
            (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) := by
  simpa only [isStationaryIncrementField_iff, isStationaryDiscreteField_iff] using
    not_exists_natZero_extension_fbsIntGrid hH0 hH1

/-- For every Hurst pair $H \in (0, 1]^2$, no $\mathbb{Z}^2$-indexed random field $G$ on any
probability space simultaneously satisfies `IsStationaryIncrementField P G`, vanishes almost surely
along $t_1 + t_2 \in \{-1, 0\}$, and matches `fbsIntGrid 2` in finite-dimensional distributions on
$\mathbb{N}_+^2 = \{1, 2, \dots\}^2$. -/
theorem not_exists_isStationaryIncrementField_posNat_extension {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : (Fin 2 → ℤ) → Ω → ℝ),
        IsStationaryIncrementField P G ∧
        (∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0) ∧
        (∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ), (∀ k l, 1 ≤ ts k l) →
          IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
            (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) := by
  simpa only [isStationaryIncrementField_iff, isStationaryDiscreteField_iff] using
    not_exists_posNat_extension_fbsIntGrid hH0 hH1

end BoundaryImpossibility

/-! ### 3. Joint intended-domain non-vacuity on fractional Ornstein–Uhlenbeck fields -/

section NonVacuity

/-- **Joint multi-parameter non-vacuity of the stationary-field characterization**: for every
dimension $N \ge 1$ and Hurst vector $H \in (0, 1]^N$, on the canonical fractional Brownian sheet
probability space `(FbsSpace N, fbsLaw H hH0 hH1)`, both `fouFirstKind H` and `fouSecondKind H` are
non-degenerate stationary discrete random fields satisfying exponential coordinate-axis decay and
possessing unique `MemClassG` driving noises, while `fouFirstNoise N` and `fouSecondNoise H` both
inhabit $\mathcal{G}_H$ with strictly distinct unit-increment laws. -/
theorem exists_distinct_stationary_ornsteinUhlenbeck_fields {N : ℕ} (hN : 1 ≤ N) {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsStationaryDiscreteField (fbsLaw H hH0 hH1) (fouFirstKind H) ∧
    IsStationaryDiscreteField (fbsLaw H hH0 hH1) (fouSecondKind H) ∧
    IsGaussianProcess (fouSecondKind H) (fbsLaw H hH0 hH1) ∧
    IsGaussianProcess (fouFirstNoise N) (fbsLaw H hH0 hH1) ∧
    ¬ (fouFirstKind H 0 =ᵐ[fbsLaw H hH0 hH1] 0) ∧
    (∫ ω, (fouSecondKind H 0 ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1) ∧
    (∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure (fbsLaw H hH0 hH1)
        (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * H j) * fouFirstKind H (Function.update t j m) ω)
        Filter.atBot 0) ∧
    (∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure (fbsLaw H hH0 hH1)
        (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * H j) * fouSecondKind H (Function.update t j m) ω)
        Filter.atBot 0) ∧
    (∃! G : (Fin N → ℤ) → FbsSpace N → ℝ,
      MemClassG (fbsLaw H hH0 hH1) H G ∧
        ∀ t ω, fouFirstKind H t ω = weightedPrev H (fouFirstKind H) t ω + squareIncrement G t ω) ∧
    (∃! G : (Fin N → ℤ) → FbsSpace N → ℝ,
      MemClassG (fbsLaw H hH0 hH1) H G ∧
        ∀ t ω, fouSecondKind H t ω = weightedPrev H (fouSecondKind H) t ω + squareIncrement G t ω) ∧
    MemClassG (fbsLaw H hH0 hH1) H (fouFirstNoise N) ∧
    MemClassG (fbsLaw H hH0 hH1) H (fouSecondNoise H) ∧
    ¬ IdentDistrib (squareIncrement (fouFirstNoise N) 0) (squareIncrement (fouSecondNoise H) 0)
        (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) ∧
    fouFirstNoise N ≠ fouSecondNoise H := by
  have hstat₁ := isStationaryDiscreteField_fouFirstKind hH0 hH1 hH0
  have hstat₂ := isStationaryDiscreteField_fouSecondKind hH0 hH1
  have hiff₁ := (isStationaryDiscreteField_iff_existsUnique hH0 (X := fouFirstKind H)).mp hstat₁
  have hiff₂ := (isStationaryDiscreteField_iff_existsUnique hH0 (X := fouSecondKind H)).mp hstat₂
  exact ⟨hstat₁, hstat₂, isGaussianProcess_fouSecondKind hH0 hH1,
    isGaussianProcess_fouFirstNoise hH0 hH1, not_ae_eq_zero_fouFirstKind hH0 hH1 hH0 0,
    integral_sq_fouSecondKind hH0 hH1 0, hiff₁.1, hiff₂.1, hiff₁.2, hiff₂.2,
    memClassG_fouFirstNoise hH0 hH1 hH0, memClassG_fouSecondNoise hH0 hH1,
    not_identDistrib_squareIncrement_fouFirstNoise_fouSecondNoise hN hH0 hH1 0,
    fouFirstNoise_ne_fouSecondNoise hN H⟩

/-- **Unconditional two-dimensional non-vacuity on $\mathbb{Z}^2$ at $H = (1/2, 1/2)$**: there exist
a probability space $(\Omega, P)$ and two non-degenerate stationary random fields $X_1, X_2$ on
$\mathbb{Z}^2$ with distinct driving noises $G_1, G_2 \in \mathcal{G}_{(1/2, 1/2)}$ satisfying the
two-dimensional autoregressive characterization `isStationaryDiscreteField_two_iff_existsUnique`. -/
theorem ornsteinUhlenbeck_two_half_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₁ X₂ G₁ G₂ : (Fin 2 → ℤ) → Ω → ℝ),
      let Θ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
      IsStationaryDiscreteField P X₁ ∧
      IsStationaryDiscreteField P X₂ ∧
      ¬ (X₁ 0 =ᵐ[P] 0) ∧
      (∫ ω, (X₂ 0 ω) ^ 2 ∂P = 1) ∧
      MemClassG P Θ G₁ ∧
      MemClassG P Θ G₂ ∧
      G₁ ≠ G₂ ∧
      ¬ IdentDistrib (squareIncrement G₁ 0) (squareIncrement G₂ 0) P P ∧
      ((∀ t₁ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 1) * X₁ ![t₁, m] ω) Filter.atBot 0) ∧
        (∀ t₂ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 0) * X₁ ![m, t₂] ω) Filter.atBot 0)) ∧
      ((∀ t₁ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 1) * X₂ ![t₁, m] ω) Filter.atBot 0) ∧
        (∀ t₂ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 0) * X₂ ![m, t₂] ω) Filter.atBot 0)) ∧
      (∀ (t : Fin 2 → ℤ) (ω : Ω),
        X₁ t ω = Real.exp (-Θ 0) * X₁ ![t 0 - 1, t 1] ω +
          Real.exp (-Θ 1) * X₁ ![t 0, t 1 - 1] ω -
          Real.exp (-Θ 0 - Θ 1) * X₁ ![t 0 - 1, t 1 - 1] ω + squareIncrement G₁ t ω) ∧
      (∀ (t : Fin 2 → ℤ) (ω : Ω),
        X₂ t ω = Real.exp (-Θ 0) * X₂ ![t 0 - 1, t 1] ω +
          Real.exp (-Θ 1) * X₂ ![t 0, t 1 - 1] ω -
          Real.exp (-Θ 0 - Θ 1) * X₂ ![t 0 - 1, t 1 - 1] ω + squareIncrement G₂ t ω) := by
  let H : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hH0 : ∀ l : Fin 2, 0 < H l := fun _ ↦ by norm_num [H]
  have hH1 : ∀ l : Fin 2, H l ≤ 1 := fun _ ↦ by norm_num [H]
  let P : Measure (FbsSpace 2) := fbsLaw H hH0 hH1
  refine ⟨FbsSpace 2, inferInstance, P, inferInstance,
    fouFirstKind H, fouSecondKind H, exactFouFirstNoise H, fouSecondNoise H, ?_⟩
  dsimp only
  have hstat₁ := isStationaryDiscreteField_fouFirstKind hH0 hH1 hH0
  have hstat₂ := isStationaryDiscreteField_fouSecondKind hH0 hH1
  have htwo₁ := (isStationaryDiscreteField_two_iff_existsUnique hH0 (X := fouFirstKind H)).mp hstat₁
  have htwo₂ :=
    (isStationaryDiscreteField_two_iff_existsUnique hH0 (X := fouSecondKind H)).mp hstat₂
  have hG₁ : MemClassG P H (exactFouFirstNoise H) := memClassG_exactFouFirstNoise hH0 hH1 hH0
  have hG₂ : MemClassG P H (fouSecondNoise H) := memClassG_fouSecondNoise hH0 hH1
  have hΔ_ae : squareIncrement (fouFirstNoise 2) 0 =ᵐ[P]
      squareIncrement (exactFouFirstNoise H) 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin 2 → Fin 2,
        fouFirstNoise 2 (fun l ↦ (0 : Fin 2 → ℤ) l - (i l : ℤ)) ω =
          exactFouFirstNoise H (fun l ↦ (0 : Fin 2 → ℤ) l - (i l : ℤ)) ω :=
      Filter.eventually_all.mpr fun i ↦
        (exactFouFirstNoise_ae_eq_fouFirstNoise hH0 hH1 hH0 _).symm
    filter_upwards [hall] with ω hω
    rw [squareIncrement_apply, squareIncrement_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  have hΔ₁_meas : AEMeasurable (squareIncrement (fouFirstNoise 2) 0) P := by
    rw [funext (squareIncrement_fouFirstNoise 2 0),
      funext (squareIncrement_fbsIntGrid_eq_fbsRectInc 0)]
    exact (measurable_fbsRectInc _ _).aemeasurable
  have hnot_id : ¬ IdentDistrib (squareIncrement (exactFouFirstNoise H) 0)
      (squareIncrement (fouSecondNoise H) 0) P P := by
    intro hid
    have hid₀ := (IdentDistrib.of_ae_eq hΔ₁_meas hΔ_ae).trans hid
    exact not_identDistrib_squareIncrement_fouFirstNoise_fouSecondNoise
      (by decide : 1 ≤ 2) hH0 hH1 0 hid₀
  have hne : exactFouFirstNoise H ≠ fouSecondNoise H := by
    intro heq
    rw [heq] at hnot_id
    exact hnot_id (IdentDistrib.refl (hG₂.stationary_increments.aemeasurable 0))
  have hrec₁ : ∀ (t : Fin 2 → ℤ) (ω : FbsSpace 2),
      fouFirstKind H t ω = Real.exp (-H 0) * fouFirstKind H ![t 0 - 1, t 1] ω +
        Real.exp (-H 1) * fouFirstKind H ![t 0, t 1 - 1] ω -
        Real.exp (-H 0 - H 1) * fouFirstKind H ![t 0 - 1, t 1 - 1] ω +
        squareIncrement (exactFouFirstNoise H) t ω := by
    intro t ω
    have ht : t = ![t 0, t 1] := by ext l; fin_cases l <;> rfl
    conv_lhs => rw [fouFirstKind_eq_weightedPrev_add_exactFouFirstNoise H t ω]
    conv_lhs => enter [1]; rw [ht, weightedPrev_two]
  have hrec₂ : ∀ (t : Fin 2 → ℤ) (ω : FbsSpace 2),
      fouSecondKind H t ω = Real.exp (-H 0) * fouSecondKind H ![t 0 - 1, t 1] ω +
        Real.exp (-H 1) * fouSecondKind H ![t 0, t 1 - 1] ω -
        Real.exp (-H 0 - H 1) * fouSecondKind H ![t 0 - 1, t 1 - 1] ω +
        squareIncrement (fouSecondNoise H) t ω := by
    intro t ω
    have ht : t = ![t 0, t 1] := by ext l; fin_cases l <;> rfl
    conv_lhs => rw [fouSecondKind_eq_weightedPrev_add_fouSecondNoise H t ω]
    conv_lhs => enter [1]; rw [ht, weightedPrev_two]
  exact ⟨hstat₁, hstat₂, not_ae_eq_zero_fouFirstKind hH0 hH1 hH0 0,
    integral_sq_fouSecondKind hH0 hH1 0, hG₁, hG₂, hne, hnot_id,
    htwo₁.1, htwo₂.1, hrec₁, hrec₂⟩

end NonVacuity

end Papers.arxiv_2301_01639

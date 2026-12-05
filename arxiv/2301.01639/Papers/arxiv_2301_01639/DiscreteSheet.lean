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

public import Papers.arxiv_2301_01639.FractionalSheet
public import Papers.arxiv_2301_01639.IteratedLimit
public import Papers.arxiv_2301_01639.Operators
public import Papers.arxiv_2301_01639.StripReconstruction

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Discrete Fractional Ornstein–Uhlenbeck Random Fields on $\mathbb{Z}^N$

This module formalizes the discrete fractional Gaussian noise and discrete fractional
Ornstein–Uhlenbeck random fields of the first and second kinds on $\mathbb{Z}^N$ from
`arXiv:2301.01639v1`, together with an exact analysis of the two-dimensional boundary-extension
condition:

1. **Integer-Lattice Sampling (`fbsIntGrid`)**: restriction of `fbsField N` to $\mathbb{Z}^N$,
   Gaussianity, coordinate-hyperplane vanishing, unit normalization at $(1, \dots, 1)$, and
   stationary unit-cube square increments with unit second moment.
2. **Boundary-Extension Discrepancy on $\mathbb{Z}^2$**: proof that for every $H \in (0, 1]^2$, no
   $\mathbb{Z}^2$-indexed random field simultaneously has stationary unit increments, vanishes
   almost surely on $t_1 + t_2 \in \{-1, 0\}$, and matches `fbsIntGrid 2` in finite-dimensional
   distributions on $\mathbb{N}^2$ (for both $\mathbb{N}_0$ and $\mathbb{N}_+$).
3. **First-Kind Discrete Fractional Ornstein–Uhlenbeck Field (`fouFirstNoise`, `fouFirstKind`)**:
   strip-vanishing Gaussian noise `fouFirstNoise` reconstructed via `stripReconstruct`, moving
   average `fouFirstKind`, absolute $L^1$ summability, iterated lag-box convergence in probability,
   shift stationarity, almost-sure autoregressive difference equation, and non-degeneracy.
4. **Second-Kind Discrete Fractional Ornstein–Uhlenbeck Field (`fbsExpGrid`, `fouSecondKind`,
   `fouSecondNoise`)**: exponential-grid sampling `fbsExpGrid` with discrete $H$-self-similarity,
   inverse-Lamperti stationary field `fouSecondKind` with unit second moment, associated noise
   `fouSecondNoise` with increment second moment $\prod_{l=1}^N (1 - e^{-1})^{2 H_l} < 1$ for
   $N \ge 1$, and distinctness of the first- and second-kind driving noises.

## Main declarations

* `Papers.arxiv_2301_01639.fbsIntGrid`,
  `Papers.arxiv_2301_01639.isGaussianProcess_fbsIntGrid`,
  `Papers.arxiv_2301_01639.integral_sq_fbsIntGrid_ones`,
  `Papers.arxiv_2301_01639.fbsIntGrid_coord_zero_ae_eq_zero`,
  `Papers.arxiv_2301_01639.squareIncrement_fbsIntGrid_eq_fbsRectInc`,
  `Papers.arxiv_2301_01639.identDistrib_squareIncrement_fbsIntGrid_shift`,
  `Papers.arxiv_2301_01639.integral_sq_squareIncrement_fbsIntGrid`
* `Papers.arxiv_2301_01639.false_of_natZero_extension_fbsIntGrid`,
  `Papers.arxiv_2301_01639.not_exists_natZero_extension_fbsIntGrid`,
  `Papers.arxiv_2301_01639.false_of_posNat_extension_fbsIntGrid`,
  `Papers.arxiv_2301_01639.not_exists_posNat_extension_fbsIntGrid`
* `Papers.arxiv_2301_01639.fouFirstNoise`,
  `Papers.arxiv_2301_01639.isGaussianProcess_fouFirstNoise`,
  `Papers.arxiv_2301_01639.fouFirstNoise_eq_zero_of_sum_mem_Icc`,
  `Papers.arxiv_2301_01639.squareIncrement_fouFirstNoise`,
  `Papers.arxiv_2301_01639.fouFirstKind`,
  `Papers.arxiv_2301_01639.summable_integral_norm_fouFirstTerm`,
  `Papers.arxiv_2301_01639.ae_forall_summable_fouFirstTerm`,
  `Papers.arxiv_2301_01639.integrable_fouFirstKind`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_lagBoxSum_fouFirstKind`,
  `Papers.arxiv_2301_01639.identDistrib_fouFirstKind_shift`,
  `Papers.arxiv_2301_01639.ae_forall_fouFirstKind_eq_recursion`,
  `Papers.arxiv_2301_01639.not_ae_eq_zero_fouFirstKind`
* `Papers.arxiv_2301_01639.fbsExpGrid`,
  `Papers.arxiv_2301_01639.identDistrib_fbsExpGrid_shift`,
  `Papers.arxiv_2301_01639.fouSecondKind`,
  `Papers.arxiv_2301_01639.identDistrib_fouSecondKind_shift`,
  `Papers.arxiv_2301_01639.integral_sq_fouSecondKind`,
  `Papers.arxiv_2301_01639.fouSecondNoise`,
  `Papers.arxiv_2301_01639.integral_sq_squareIncrement_fouSecondNoise`,
  `Papers.arxiv_2301_01639.integral_sq_squareIncrement_fouSecondNoise_lt_one`,
  `Papers.arxiv_2301_01639.not_identDistrib_squareIncrement_fouFirstNoise_fouSecondNoise`,
  `Papers.arxiv_2301_01639.fouFirstNoise_ne_fouSecondNoise`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{subsec:example}`, `\label{eq:grecursion3}`:
    `Papers.arxiv_2301_01639.fbsIntGrid`, `Papers.arxiv_2301_01639.fouFirstNoise`,
    `Papers.arxiv_2301_01639.fouFirstKind`, `Papers.arxiv_2301_01639.fbsExpGrid`,
    `Papers.arxiv_2301_01639.fouSecondKind`, `Papers.arxiv_2301_01639.fouSecondNoise`,
    `Papers.arxiv_2301_01639.identDistrib_fbsExpGrid_shift`,
    `Papers.arxiv_2301_01639.identDistrib_fouFirstKind_shift`,
    `Papers.arxiv_2301_01639.ae_forall_fouFirstKind_eq_recursion`.

## Formalization notes

* In `discretefields-arxiv.tex` (`arXiv:2301.01639v1`),
  `\label{subsec:example}` (lines 895–896) sketches constructing $G \in \mathcal{G}_\Theta$ on
  $\mathbb{Z}^2$ by restricting a continuous self-similar Gaussian stationary-rectangular-increment
  field $\tilde{X}$ ($\mathbb{E}[\tilde{X}(1, 1)^2] = 1$) to $\mathbb{N}^2$ and extending to
  $\mathbb{Z}^2$ via $G_{t, -t} = G_{t, -t - 1} = 0$ and stationary increments. Because
  self-similarity forces $\tilde{X}$ to vanish almost surely along $t_1 = 0$ and $t_2 = 0$ whereas
  $\mathcal{G}_\Theta$ prescribes vanishing along $t_1 + t_2 \in \{-1, 0\}$, no random field $G$ on
  $\mathbb{Z}^2$ can simultaneously satisfy stationary increments, $G_{t, -t} = G_{t, -t - 1} = 0$
  almost surely, and equality in finite-dimensional distribution with $\tilde{X}$ on $\mathbb{N}^2$
  (for either $\mathbb{N}_0$ or $\mathbb{N}_+$; see
  `Papers.arxiv_2301_01639.not_exists_natZero_extension_fbsIntGrid` and
  `Papers.arxiv_2301_01639.not_exists_posNat_extension_fbsIntGrid`). Reconstructing $G$ from
  $\Delta_t \tilde{X}$ via `stripReconstruct` (`Papers.arxiv_2301_01639.fouFirstNoise`) preserves
  $\Delta_t G = \Delta_t \tilde{X}$ on $\mathbb{Z}^N$, vanishes on
  $\sum_{l=1}^N t_l \in \{-N + 1, \dots, 0\}$, and yields the stationary fractional
  Ornstein–Uhlenbeck field of the first kind (`Papers.arxiv_2301_01639.fouFirstKind`).
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Integer-lattice sampling `fbsIntGrid` -/

section FbsIntGrid

/-- Restriction of `fbsField N` to the integer lattice $\mathbb{Z}^N$. -/
def fbsIntGrid (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) : ℝ := fbsField N (fun l ↦ (t l : ℝ)) ω

theorem fbsIntGrid_def (N : ℕ) :
    fbsIntGrid N = fun (t : Fin N → ℤ) (ω : FbsSpace N) ↦ fbsField N (fun l ↦ (t l : ℝ)) ω := rfl

@[simp, grind =]
theorem fbsIntGrid_apply (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fbsIntGrid N t ω = fbsField N (fun l ↦ (t l : ℝ)) ω := rfl

/-- Each integer-lattice coordinate `fbsIntGrid N t` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fbsIntGrid (N : ℕ) (t : Fin N → ℤ) : Measurable (fbsIntGrid N t) :=
  measurable_fbsField N _

/-- `fbsIntGrid N` is a Gaussian random field under `fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fbsIntGrid {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    IsGaussianProcess (fbsIntGrid N) (fbsLaw H hH0 hH1) := by
  rw [fbsIntGrid_def]
  exact (isGaussianProcess_fbsField hH0 hH1).comp_right fun (t : Fin N → ℤ) l ↦ (t l : ℝ)

/-- Every lattice value `fbsIntGrid N t` belongs to $L^2$ under `fbsLaw H hH0 hH1`. -/
theorem memLp_two_fbsIntGrid {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    (t : Fin N → ℤ) : MemLp (fbsIntGrid N t) 2 (fbsLaw H hH0 hH1) := memLp_two_fbsField hH0 hH1 _

/-- Every lattice value `fbsIntGrid N t` is integrable under `fbsLaw H hH0 hH1`. -/
theorem integrable_fbsIntGrid {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    (t : Fin N → ℤ) : Integrable (fbsIntGrid N t) (fbsLaw H hH0 hH1) :=
  integrable_fbsField hH0 hH1 _

/-- `fbsIntGrid N` has zero mean at every lattice point under `fbsLaw H hH0 hH1`. -/
theorem integral_fbsIntGrid {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    (t : Fin N → ℤ) : ∫ ω, fbsIntGrid N t ω ∂(fbsLaw H hH0 hH1) = 0 := integral_fbsField hH0 hH1 _

/-- Unit second moment of `fbsIntGrid N` at $(1, \dots, 1) \in \mathbb{Z}^N$. -/
theorem integral_sq_fbsIntGrid_ones {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ∫ ω, (fbsIntGrid N (fun _ ↦ 1) ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  simpa only [fbsIntGrid_apply, Int.cast_one] using integral_sq_fbsField_ones hH0 hH1

/-- Almost-sure vanishing of `fbsIntGrid N` whenever a coordinate $t_l$ equals $0$. -/
theorem fbsIntGrid_coord_zero_ae_eq_zero {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {t : Fin N → ℤ} {l : Fin N} (htl : t l = 0) :
    fbsIntGrid N t =ᵐ[fbsLaw H hH0 hH1] 0 :=
  fbsField_coord_zero_ae_eq_zero hH0 hH1 (l := l) (by simp [htl])

/-- `squareIncrement (fbsIntGrid N) t` coincides with `fbsRectInc` on $\prod_l [t_l - 1, t_l]$. -/
theorem squareIncrement_fbsIntGrid_eq_fbsRectInc {N : ℕ} (t : Fin N → ℤ) (ω : FbsSpace N) :
    squareIncrement (fbsIntGrid N) t ω =
      fbsRectInc (fun l ↦ (t l : ℝ) - 1) (fun l ↦ (t l : ℝ)) ω := by
  rw [fbsRectInc_sub_one_eq, squareIncrement_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fbsIntGrid_apply]; congr 2; ext l; push_cast; rfl

/-- **Stationary unit-cube increments of `fbsIntGrid N`** under `fbsLaw H hH0 hH1`. -/
theorem identDistrib_squareIncrement_fbsIntGrid_shift {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (s : Fin N → ℤ) {n : ℕ} (ts : Fin n → Fin N → ℤ) :
    IdentDistrib (fun ω k ↦ squareIncrement (fbsIntGrid N) (ts k + s) ω)
      (fun ω k ↦ squareIncrement (fbsIntGrid N) (ts k) ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  simp_rw [squareIncrement_fbsIntGrid_eq_fbsRectInc]
  have ha (k : Fin n) : (fun l ↦ (((ts k + s) l : ℤ) : ℝ) - 1) =
      (fun l ↦ (ts k l : ℝ) - 1) + fun l ↦ (s l : ℝ) := by ext l; simp [Pi.add_apply]; ring
  have hb (k : Fin n) : (fun l ↦ (((ts k + s) l : ℤ) : ℝ)) =
      (fun l ↦ (ts k l : ℝ)) + fun l ↦ (s l : ℝ) := by ext l; simp [Pi.add_apply]
  simp_rw [ha, hb]
  exact identDistrib_fbsRectInc_shift hH0 hH1 (fun l ↦ (s l : ℝ))
    (fun k l ↦ (ts k l : ℝ) - 1) (fun k l ↦ (ts k l : ℝ))

private lemma identDistrib_squareIncrement_fbsIntGrid_unit {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    IdentDistrib (squareIncrement (fbsIntGrid N) t)
      (fbsRectInc (0 : Fin N → ℝ) (fun _ ↦ 1)) (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  let s : Fin N → ℝ := fun l ↦ (t l : ℝ) - 1
  have hId0 := (identDistrib_fbsRectInc_shift hH0 hH1 s
    (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ fun _ ↦ 1)).comp (measurable_pi_apply 0)
  have ha : (0 : Fin N → ℝ) + s = fun l ↦ (t l : ℝ) - 1 := zero_add s
  have hb : (fun _ : Fin N ↦ (1 : ℝ)) + s = fun l ↦ (t l : ℝ) := by ext l; simp [s]
  simpa only [Function.comp_def, ha, hb, ← squareIncrement_fbsIntGrid_eq_fbsRectInc] using hId0

/-- Unit second moment of `squareIncrement (fbsIntGrid N) t` under `fbsLaw H hH0 hH1`. -/
theorem integral_sq_squareIncrement_fbsIntGrid {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ∫ ω, (squareIncrement (fbsIntGrid N) t ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  simpa only [Function.comp_def, integral_sq_fbsRectInc_unit hH0 hH1] using
    ((identDistrib_squareIncrement_fbsIntGrid_unit hH0 hH1 t).comp
      (continuous_pow 2).measurable).integral_eq

end FbsIntGrid

/-! ### 2. Boundary-extension counterexamples on `fbsField 2` -/

section BoundaryExtensionCounterexamples

private lemma ae_eq_zero_of_identDistrib_left {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {U : Ω₁ → ℝ} {V : Ω₂ → ℝ}
    (hId : IdentDistrib U V P₁ P₂) (hV : V =ᵐ[P₂] 0) : U =ᵐ[P₁] 0 := by
  rw [Filter.EventuallyEq, ae_iff] at hV ⊢; dsimp only [Pi.zero_apply] at hV ⊢
  have hset₁ : {ω | ¬ U ω = 0} = U ⁻¹' ({0} : Set ℝ)ᶜ := rfl
  have hset₂ : {ω | ¬ V ω = 0} = V ⁻¹' ({0} : Set ℝ)ᶜ := rfl
  rw [hset₁, hId.measure_mem_eq (measurableSet_singleton (0 : ℝ)).compl, ← hset₂]; exact hV

private lemma vec2_add (a₁ a₂ b₁ b₂ : ℤ) :
    (![a₁, a₂] : Fin 2 → ℤ) + ![b₁, b₂] = ![a₁ + b₁, a₂ + b₂] := by
  ext l; match l with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma vec2_nat_coe (a₁ a₂ : ℕ) :
    (fun l : Fin 2 ↦ (![a₁, a₂] l : ℤ)) = ![(a₁ : ℤ), (a₂ : ℤ)] := by
  ext l; match l with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private lemma sum_three_squareIncrement_two (f : (Fin 2 → ℤ) → ℝ) (c₁ c₂ : ℤ) :
    squareIncrement (fun u (_ : Unit) ↦ f u) ![c₁, c₂ + 1] () +
        squareIncrement (fun u (_ : Unit) ↦ f u) ![c₁ + 1, c₂] () +
        squareIncrement (fun u (_ : Unit) ↦ f u) ![c₁ + 1, c₂ + 1] () =
      f ![c₁ + 1, c₂ + 1] + f ![c₁ - 1, c₂] - f ![c₁ - 1, c₂ + 1] -
        f ![c₁, c₂] + f ![c₁, c₂ - 1] - f ![c₁ + 1, c₂ - 1] := by
  rw [squareIncrement_two, squareIncrement_two, squareIncrement_two,
    show c₂ + 1 - 1 = c₂ by omega, show c₁ + 1 - 1 = c₁ by omega]; ring

private lemma sum_three_inc_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : (Fin 2 → ℤ) → Ω → ℝ} (s u₀ u₁ u₂ : Fin 2 → ℤ)
    (hstat : ∀ ts : Fin 3 → Fin 2 → ℤ, IdentDistrib (fun ω k ↦ squareIncrement X (ts k + s) ω)
      (fun ω k ↦ squareIncrement X (ts k) ω) P P) :
    IdentDistrib (fun ω ↦ squareIncrement X (u₀ + s) ω + squareIncrement X (u₁ + s) ω +
      squareIncrement X (u₂ + s) ω)
      (fun ω ↦ squareIncrement X u₀ ω + squareIncrement X u₁ ω + squareIncrement X u₂ ω) P P := by
  let ts : Fin 3 → Fin 2 → ℤ := fun k ↦
    if (k : ℕ) = 0 then u₀ else if (k : ℕ) = 1 then u₁ else u₂
  let sum3 : (Fin 3 → ℝ) → ℝ := fun v ↦ v 0 + v 1 + v 2
  have hmeas : Measurable sum3 := by fun_prop
  simpa only [Function.comp_def, sum3, ts, Fin.val_zero, Fin.val_one, Fin.val_two, ite_true,
    one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false] using (hstat ts).comp hmeas

/-- **Impossibility of extending `fbsIntGrid 2` from $\mathbb{N}_0^2$ via the anti-diagonal strip**:
for every $H \in (0, 1]^2$, no random field $G$ on $\mathbb{Z}^2$ on any measurable space
$(\Omega, P)$ simultaneously has stationary unit increments, vanishes almost surely on
$t_1 + t_2 \in \{-1, 0\}$, and matches `fbsIntGrid 2` in finite-dimensional distributions on
$\mathbb{N}_0^2 = \{0, 1, \dots\}^2$. -/
theorem false_of_natZero_extension_fbsIntGrid {H : Fin 2 → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : (Fin 2 → ℤ) → Ω → ℝ}
    (hstat : ∀ (s : Fin 2 → ℤ) (n : ℕ) (ts : Fin n → Fin 2 → ℤ),
      IdentDistrib (fun ω k ↦ squareIncrement G (ts k + s) ω)
        (fun ω k ↦ squareIncrement G (ts k) ω) P P)
    (hstrip : ∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0)
    (hfdd : ∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ),
      IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
        (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) : False := by
  have hG10 : G ![1, 0] =ᵐ[P] 0 := by
    have hId10 : IdentDistrib (G ![1, 0]) (fbsIntGrid 2 ![1, 0]) P (fbsLaw H hH0 hH1) := by
      simpa only [Function.comp_def, vec2_nat_coe, Nat.cast_one, Nat.cast_zero] using
        (hfdd 1 (fun _ ↦ ![1, 0])).comp (measurable_pi_apply 0)
    exact ae_eq_zero_of_identDistrib_left hId10
      (fbsIntGrid_coord_zero_ae_eq_zero hH0 hH1 (l := 1) rfl)
  have hΔ10_zero : squareIncrement G ![1, 0] =ᵐ[P] 0 := by
    filter_upwards [hG10, (hstrip 0).2, (hstrip 0).1, (hstrip 1).1] with ω h1 h2 h3 h4
    rw [squareIncrement_two]; dsimp only [Pi.zero_apply] at h1 h2 h3 h4 ⊢; norm_num at *; linarith
  have hΔ11_zero : squareIncrement G ![1, 1] =ᵐ[P] 0 := by
    have hId : IdentDistrib (squareIncrement G ![1, 1]) (squareIncrement G ![1, 0]) P P := by
      simpa only [Function.comp_def, vec2_add, add_zero, zero_add] using
        (hstat ![0, 1] 1 (fun _ ↦ ![1, 0])).comp (measurable_pi_apply 0)
    exact ae_eq_zero_of_identDistrib_left hId hΔ10_zero
  let ts4 : Fin 4 → Fin 2 → ℕ := fun k ↦
    if (k : ℕ) = 0 then ![1, 1] else if (k : ℕ) = 1 then ![0, 0]
    else if (k : ℕ) = 2 then ![0, 1] else ![1, 0]
  let L4 : (Fin 4 → ℝ) → ℝ := fun v ↦ v 0 + v 1 - v 2 - v 3
  have hmeas_L4 : Measurable L4 := by fun_prop
  have hcoe4 (f : (Fin 2 → ℤ) → ℝ) : L4 (fun k ↦ f (fun l ↦ (ts4 k l : ℤ))) =
      squareIncrement (fun u (_ : Unit) ↦ f u) ![1, 1] () := by
    dsimp only [L4, ts4]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, ite_true, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, show (3 : ℕ) ≠ 2 by decide, ite_false, vec2_nat_coe, Nat.cast_zero,
      Nat.cast_one]; rw [squareIncrement_two]; norm_num
  have hId_Δ11 : IdentDistrib (squareIncrement G ![1, 1])
      (squareIncrement (fbsIntGrid 2) ![1, 1]) P (fbsLaw H hH0 hH1) := by
    have h4 := (hfdd 4 ts4).comp hmeas_L4
    have hL : (L4 ∘ fun ω k ↦ G (fun l ↦ (ts4 k l : ℤ)) ω) = squareIncrement G ![1, 1] :=
      funext fun ω ↦ hcoe4 fun u ↦ G u ω
    have hR : (L4 ∘ fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts4 k l : ℤ)) ω) =
        squareIncrement (fbsIntGrid 2) ![1, 1] := funext fun ω ↦ hcoe4 fun u ↦ fbsIntGrid 2 u ω
    rwa [hL, hR] at h4
  have hfbs_zero := ae_eq_zero_of_identDistrib_left hId_Δ11.symm hΔ11_zero
  have hint0 : ∫ ω, (squareIncrement (fbsIntGrid 2) ![1, 1] ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 0 := by
    have hsq0 : (fun ω ↦ (squareIncrement (fbsIntGrid 2) ![1, 1] ω) ^ 2) =ᵐ[fbsLaw H hH0 hH1]
        fun _ ↦ 0 := hfbs_zero.mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω; simp [hω]
    rw [integral_congr_ae hsq0]; simp
  linarith [integral_sq_squareIncrement_fbsIntGrid hH0 hH1 ![1, 1]]

/-- Non-existence formulation of `false_of_natZero_extension_fbsIntGrid` for $\mathbb{N}_0^2$. -/
theorem not_exists_natZero_extension_fbsIntGrid {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : (Fin 2 → ℤ) → Ω → ℝ),
        (∀ (s : Fin 2 → ℤ) (n : ℕ) (ts : Fin n → Fin 2 → ℤ),
          IdentDistrib (fun ω k ↦ squareIncrement G (ts k + s) ω)
            (fun ω k ↦ squareIncrement G (ts k) ω) P P) ∧
        (∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0) ∧
        (∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ),
          IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
            (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) := by
  rintro ⟨Ω, mΩ, P, _, G, hstat, hstrip, hfdd⟩
  exact @false_of_natZero_extension_fbsIntGrid H hH0 hH1 Ω mΩ P G hstat hstrip hfdd

/-- **Impossibility of extending `fbsIntGrid 2` from $\mathbb{N}_+^2$ via the anti-diagonal strip**:
for every $H \in (0, 1]^2$, no random field $G$ on $\mathbb{Z}^2$ on any measurable space
$(\Omega, P)$ simultaneously has stationary unit increments, vanishes almost surely on
$t_1 + t_2 \in \{-1, 0\}$, and matches `fbsIntGrid 2` in finite-dimensional distributions on
$\mathbb{N}_+^2 = \{1, 2, \dots\}^2$. -/
theorem false_of_posNat_extension_fbsIntGrid {H : Fin 2 → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : (Fin 2 → ℤ) → Ω → ℝ}
    (hstat : ∀ (s : Fin 2 → ℤ) (n : ℕ) (ts : Fin n → Fin 2 → ℤ),
      IdentDistrib (fun ω k ↦ squareIncrement G (ts k + s) ω)
        (fun ω k ↦ squareIncrement G (ts k) ω) P P)
    (hstrip : ∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0)
    (hfdd : ∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ), (∀ k l, 1 ≤ ts k l) →
      IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
        (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) : False := by
  have hG11_ae : G ![1, 1] =ᵐ[P] fun ω ↦ squareIncrement G ![0, 1] ω +
      squareIncrement G ![1, 0] ω + squareIncrement G ![1, 1] ω := by
    filter_upwards [(hstrip (-1)).2, (hstrip (-1)).1, (hstrip 0).1, (hstrip 0).2,
      (hstrip 1).1] with ω h1 h2 h3 h4 h5
    have hid := sum_three_squareIncrement_two (fun u ↦ G u ω) 0 0
    change squareIncrement G ![0, 0 + 1] ω + squareIncrement G ![0 + 1, 0] ω +
      squareIncrement G ![0 + 1, 0 + 1] ω = _ at hid
    norm_num at hid h1 h2 h3 h4 h5; linarith
  have hId11 : IdentDistrib (G ![1, 1]) (fbsIntGrid 2 ![1, 1]) P (fbsLaw H hH0 hH1) := by
    have hpos : ∀ (_ : Fin 1) (l : Fin 2), 1 ≤ (![1, 1] : Fin 2 → ℕ) l := fun _ l ↦ by
      match l with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
    simpa only [Function.comp_def, vec2_nat_coe, Nat.cast_one] using
      (hfdd 1 (fun _ ↦ ![1, 1]) hpos).comp (measurable_pi_apply 0)
  have hId_step1 := (IdentDistrib.of_ae_eq hId11.aemeasurable_fst hG11_ae).symm.trans hId11
  have hId_step2 : IdentDistrib
      (fun ω ↦ squareIncrement G ![2, 3] ω + squareIncrement G ![3, 2] ω +
        squareIncrement G ![3, 3] ω)
      (fun ω ↦ squareIncrement G ![0, 1] ω + squareIncrement G ![1, 0] ω +
        squareIncrement G ![1, 1] ω) P P := by
    have h := sum_three_inc_shift ![2, 2] ![0, 1] ![1, 0] ![1, 1] (hstat ![2, 2] 3)
    norm_num [vec2_add] at h; exact h
  let p6 : ℕ → ℕ × ℕ := fun k ↦
    if k = 0 then (3, 3) else if k = 1 then (1, 2) else if k = 2 then (1, 3)
    else if k = 3 then (2, 2) else if k = 4 then (2, 1) else (3, 1)
  let ts6 : Fin 6 → Fin 2 → ℕ := fun k l ↦ if (l : ℕ) = 0 then (p6 k.1).1 else (p6 k.1).2
  have hpos6 : ∀ k l, 1 ≤ ts6 k l := fun _ _ ↦ by dsimp only [ts6, p6]; split_ifs <;> omega
  let L6 : (Fin 6 → ℝ) → ℝ := fun w ↦ w 0 + w 1 - w 2 - w 3 + w 4 - w 5
  have hmeas_L6 : Measurable L6 := by fun_prop
  have hcoe6 (f : (Fin 2 → ℤ) → ℝ) : L6 (fun k ↦ f (fun l ↦ (ts6 k l : ℤ))) =
      squareIncrement (fun u (_ : Unit) ↦ f u) ![2, 3] () +
        squareIncrement (fun u (_ : Unit) ↦ f u) ![3, 2] () +
        squareIncrement (fun u (_ : Unit) ↦ f u) ![3, 3] () := by
    have pt (k : Fin 6) : (fun l : Fin 2 ↦ (ts6 k l : ℤ)) =
        ![((p6 k.1).1 : ℤ), ((p6 k.1).2 : ℤ)] := by
      ext l; match l with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hid := sum_three_squareIncrement_two f 2 2
    norm_num at hid; dsimp only [L6]; simp only [pt, p6, Fin.val_zero, Fin.val_one, Fin.val_two]
    change f ![3, 3] + f ![1, 2] - f ![1, 3] - f ![2, 2] + f ![2, 1] - f ![3, 1] = _; exact hid.symm
  have hId_step3 : IdentDistrib
      (fun ω ↦ squareIncrement G ![2, 3] ω + squareIncrement G ![3, 2] ω +
        squareIncrement G ![3, 3] ω)
      (fun ω ↦ squareIncrement (fbsIntGrid 2) ![2, 3] ω +
        squareIncrement (fbsIntGrid 2) ![3, 2] ω + squareIncrement (fbsIntGrid 2) ![3, 3] ω)
      P (fbsLaw H hH0 hH1) := by
    have h6 := (hfdd 6 ts6 hpos6).comp hmeas_L6
    have hL : (L6 ∘ fun ω k ↦ G (fun l ↦ (ts6 k l : ℤ)) ω) = _ :=
      funext fun ω ↦ hcoe6 fun u ↦ G u ω
    have hR : (L6 ∘ fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts6 k l : ℤ)) ω) = _ :=
      funext fun ω ↦ hcoe6 fun u ↦ fbsIntGrid 2 u ω
    rwa [hL, hR] at h6
  have hId_step4 : IdentDistrib
      (fun ω ↦ squareIncrement (fbsIntGrid 2) ![2, 3] ω +
        squareIncrement (fbsIntGrid 2) ![3, 2] ω + squareIncrement (fbsIntGrid 2) ![3, 3] ω)
      (fun ω ↦ squareIncrement (fbsIntGrid 2) ![1, 2] ω +
        squareIncrement (fbsIntGrid 2) ![2, 1] ω + squareIncrement (fbsIntGrid 2) ![2, 2] ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
    have h := sum_three_inc_shift ![1, 1] ![1, 2] ![2, 1] ![2, 2]
      (identDistrib_squareIncrement_fbsIntGrid_shift hH0 hH1 ![1, 1])
    norm_num [vec2_add] at h; exact h
  have hfbs_diag_ae :
      (fun ω ↦ squareIncrement (fbsIntGrid 2) ![1, 2] ω +
        squareIncrement (fbsIntGrid 2) ![2, 1] ω + squareIncrement (fbsIntGrid 2) ![2, 2] ω)
        =ᵐ[fbsLaw H hH0 hH1] fun ω ↦ fbsField 2 ![2, 2] ω - fbsField 2 ![1, 1] ω := by
    filter_upwards [fbsIntGrid_coord_zero_ae_eq_zero hH0 hH1 (t := ![0, 1]) (l := 0) rfl,
      fbsIntGrid_coord_zero_ae_eq_zero hH0 hH1 (t := ![0, 2]) (l := 0) rfl,
      fbsIntGrid_coord_zero_ae_eq_zero hH0 hH1 (t := ![1, 0]) (l := 1) rfl,
      fbsIntGrid_coord_zero_ae_eq_zero hH0 hH1 (t := ![2, 0]) (l := 1) rfl] with ω h1 h2 h3 h4
    have hid := sum_three_squareIncrement_two (fun u ↦ fbsIntGrid 2 u ω) 1 1
    change squareIncrement (fbsIntGrid 2) ![1, 1 + 1] ω +
      squareIncrement (fbsIntGrid 2) ![1 + 1, 1] ω +
      squareIncrement (fbsIntGrid 2) ![1 + 1, 1 + 1] ω =
      fbsIntGrid 2 ![1 + 1, 1 + 1] ω + fbsIntGrid 2 ![1 - 1, 1] ω -
        fbsIntGrid 2 ![1 - 1, 1 + 1] ω - fbsIntGrid 2 ![1, 1] ω +
        fbsIntGrid 2 ![1, 1 - 1] ω - fbsIntGrid 2 ![1 + 1, 1 - 1] ω at hid
    rw [show (1 : ℤ) + 1 = 2 from rfl, show (1 : ℤ) - 1 = 0 from rfl] at hid
    dsimp only [Pi.zero_apply] at h1 h2 h3 h4 ⊢
    have hc22 : (fun l : Fin 2 ↦ ((![2, 2] : Fin 2 → ℤ) l : ℝ)) = ![2, 2] := by
      ext l; match l with | ⟨0, _⟩ => norm_num | ⟨1, _⟩ => norm_num
    have hc11 : (fun l : Fin 2 ↦ ((![1, 1] : Fin 2 → ℤ) l : ℝ)) = ![1, 1] := by
      ext l; match l with | ⟨0, _⟩ => norm_num | ⟨1, _⟩ => norm_num
    rw [hid, h1, h2, h3, h4, fbsIntGrid_apply, fbsIntGrid_apply, hc22, hc11]; ring
  have hId_final := hId_step1.symm.trans (hId_step2.symm.trans
    (hId_step3.trans (hId_step4.trans
      (IdentDistrib.of_ae_eq hId_step4.aemeasurable_snd hfbs_diag_ae))))
  have hsq_eq := (hId_final.comp (continuous_pow 2).measurable).integral_eq
  have hones_eq : (![1, 1] : Fin 2 → ℤ) = fun _ ↦ 1 := by
    ext l; match l with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  simp only [Function.comp_def] at hsq_eq
  rw [hones_eq, integral_sq_fbsIntGrid_ones hH0 hH1] at hsq_eq
  linarith [one_lt_integral_sub_sq_fbsField_two hH0 hH1]

/-- Non-existence formulation of `false_of_posNat_extension_fbsIntGrid` for $\mathbb{N}_+^2$. -/
theorem not_exists_posNat_extension_fbsIntGrid {H : Fin 2 → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : (Fin 2 → ℤ) → Ω → ℝ),
        (∀ (s : Fin 2 → ℤ) (n : ℕ) (ts : Fin n → Fin 2 → ℤ),
          IdentDistrib (fun ω k ↦ squareIncrement G (ts k + s) ω)
            (fun ω k ↦ squareIncrement G (ts k) ω) P P) ∧
        (∀ t : ℤ, G ![t, -t] =ᵐ[P] 0 ∧ G ![t, -t - 1] =ᵐ[P] 0) ∧
        (∀ (n : ℕ) (ts : Fin n → Fin 2 → ℕ), (∀ k l, 1 ≤ ts k l) →
          IdentDistrib (fun ω k ↦ G (fun l ↦ (ts k l : ℤ)) ω)
            (fun ω k ↦ fbsIntGrid 2 (fun l ↦ (ts k l : ℤ)) ω) P (fbsLaw H hH0 hH1)) := by
  rintro ⟨Ω, mΩ, P, _, G, hstat, hstrip, hfdd⟩
  exact @false_of_posNat_extension_fbsIntGrid H hH0 hH1 Ω mΩ P G hstat hstrip hfdd

end BoundaryExtensionCounterexamples

/-! ### 3. Discrete fractional Ornstein–Uhlenbeck field of the first kind -/

section FouFirstKind

/-- Canonical discrete fractional Gaussian noise `fouFirstNoise N` on $\mathbb{Z}^N$. -/
def fouFirstNoise (N : ℕ) : (Fin N → ℤ) → FbsSpace N → ℝ :=
  stripReconstruct (squareIncrement (fbsIntGrid N))

theorem fouFirstNoise_def (N : ℕ) :
    fouFirstNoise N = stripReconstruct (squareIncrement (fbsIntGrid N)) := rfl

@[grind =]
theorem fouFirstNoise_apply (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouFirstNoise N t ω = stripReconstruct (squareIncrement (fbsIntGrid N)) t ω := rfl

/-- Each `fouFirstNoise N t` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fouFirstNoise (N : ℕ) (t : Fin N → ℤ) : Measurable (fouFirstNoise N t) := by
  have hinc (k : Fin N → ℤ) : Measurable (squareIncrement (fbsIntGrid N) k) := by
    rw [funext (squareIncrement_fbsIntGrid_eq_fbsRectInc k)]; exact measurable_fbsRectInc _ _
  rw [funext (fouFirstNoise_apply N t), funext (stripReconstruct_apply _ t)]
  by_cases ht : 1 ≤ ∑ l, t l
  · simp only [ite_eq_left ht]; exact Finset.measurable_sum _ fun k _ ↦ hinc k
  · simp only [ite_eq_right ht]; exact (Finset.measurable_sum _ fun k _ ↦ hinc k).const_mul _

/-- `fouFirstNoise N` is a Gaussian random field under `fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fouFirstNoise {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) : IsGaussianProcess (fouFirstNoise N) (fbsLaw H hH0 hH1) := by
  classical
  have hZ : IsGaussianProcess (squareIncrement (fbsIntGrid N)) (fbsLaw H hH0 hH1) := by
    rw [show squareIncrement (fbsIntGrid N) = fun (k : Fin N → ℤ) ω ↦
        fbsRectInc (fun l ↦ (k l : ℝ) - 1) (fun l ↦ (k l : ℝ)) ω from
      funext₂ squareIncrement_fbsIntGrid_eq_fbsRectInc]
    exact (isGaussianProcess_fbsRectInc hH0 hH1).comp_right
      fun (k : Fin N → ℤ) ↦ (fun l ↦ (k l : ℝ) - 1, fun l ↦ (k l : ℝ))
  refine hZ.of_isGaussianProcess fun t ↦ ?_
  by_cases ht : 1 ≤ ∑ l, t l
  · refine ⟨posNestedFinset t 1, ∑ k : posNestedFinset t 1, ContinuousLinearMap.proj (R := ℝ) k,
      fun ω ↦ ?_⟩
    simp only [fouFirstNoise_apply, stripReconstruct_apply, ite_eq_left ht, sum_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict_def, Finset.univ_eq_attach]
    exact (Finset.sum_attach _ fun k ↦ squareIncrement (fbsIntGrid N) k ω).symm
  · refine ⟨negNestedFinset t 0,
      ((-1 : ℝ) ^ N) • ∑ k : negNestedFinset t 0, ContinuousLinearMap.proj (R := ℝ) k, fun ω ↦ ?_⟩
    simp only [fouFirstNoise_apply, stripReconstruct_apply, ite_eq_right ht, smul_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.restrict_def, Finset.univ_eq_attach]
    rw [Finset.sum_attach _ fun k ↦ squareIncrement (fbsIntGrid N) k ω]

/-- Every `fouFirstNoise N t` belongs to $L^2$ under `fbsLaw H hH0 hH1`. -/
theorem memLp_two_fouFirstNoise {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    (t : Fin N → ℤ) : MemLp (fouFirstNoise N t) 2 (fbsLaw H hH0 hH1) :=
  ((isGaussianProcess_fouFirstNoise hH0 hH1).hasGaussianLaw_eval t).memLp_two

/-- Every `fouFirstNoise N t` is integrable under `fbsLaw H hH0 hH1`. -/
theorem integrable_fouFirstNoise {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    (t : Fin N → ℤ) : Integrable (fouFirstNoise N t) (fbsLaw H hH0 hH1) :=
  ((isGaussianProcess_fouFirstNoise hH0 hH1).hasGaussianLaw_eval t).integrable

/-- `fouFirstNoise N` vanishes identically on the strip $\sum_l t_l \in \{-N + 1, \dots, 0\}$. -/
theorem fouFirstNoise_eq_zero_of_sum_mem_Icc {N : ℕ} {t : Fin N → ℤ}
    (ht : ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0) : fouFirstNoise N t = 0 :=
  stripReconstruct_eq_zero_of_sum_mem_Icc _ ht

/-- Exact increment recovery for `fouFirstNoise N`. -/
@[simp]
theorem squareIncrement_fouFirstNoise (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    squareIncrement (fouFirstNoise N) t ω = squareIncrement (fbsIntGrid N) t ω :=
  squareIncrement_stripReconstruct _ t ω

/-- `fouFirstNoise N` has stationary square increments under `fbsLaw H hH0 hH1`. -/
theorem identDistrib_squareIncrement_fouFirstNoise_shift {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (s : Fin N → ℤ) {n : ℕ} (ts : Fin n → Fin N → ℤ) :
    IdentDistrib (fun ω k ↦ squareIncrement (fouFirstNoise N) (ts k + s) ω)
      (fun ω k ↦ squareIncrement (fouFirstNoise N) (ts k) ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  simpa only [squareIncrement_fouFirstNoise] using
    identDistrib_squareIncrement_fbsIntGrid_shift hH0 hH1 s ts

/-- Unit second moment of `squareIncrement (fouFirstNoise N) t` under `fbsLaw H hH0 hH1`. -/
theorem integral_sq_squareIncrement_fouFirstNoise {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ∫ ω, (squareIncrement (fouFirstNoise N) t ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  simpa only [squareIncrement_fouFirstNoise] using integral_sq_squareIncrement_fbsIntGrid hH0 hH1 t

/-- **Discrete fractional Ornstein–Uhlenbeck field of the first kind** on $\mathbb{Z}^N$ with
damping multi-index $\Theta \in (0, \infty)^N$. -/
noncomputable def fouFirstKind {N : ℕ} (Θ : Fin N → ℝ) (t : Fin N → ℤ) (ω : FbsSpace N) : ℝ :=
  ∑' m : Fin N → ℕ, Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
    squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω

theorem fouFirstKind_def {N : ℕ} (Θ : Fin N → ℝ) :
    fouFirstKind Θ = fun (t : Fin N → ℤ) (ω : FbsSpace N) ↦
      ∑' m : Fin N → ℕ, Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
        squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω := rfl

@[grind =]
theorem fouFirstKind_apply {N : ℕ} (Θ : Fin N → ℝ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouFirstKind Θ t ω = ∑' m : Fin N → ℕ, Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
      squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω := rfl

private lemma summable_exp_neg_dot {N : ℕ} {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    Summable (fun m : Fin N → ℕ ↦ Real.exp (-(∑ l, (m l : ℝ) * Θ l))) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    have h0 : Summable (fun k : ℕ ↦ Real.exp (-((k : ℝ) * Θ 0))) := by
      rw [show (fun k : ℕ ↦ Real.exp (-((k : ℝ) * Θ 0))) = fun k : ℕ ↦ (Real.exp (-Θ 0)) ^ k by
        ext k; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hΘ 0)))
    have hprod := h0.mul_of_nonneg (ih fun l ↦ hΘ l.succ) (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)
    let e : ℕ × (Fin N → ℕ) ≃ (Fin (N + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun m ↦ (m 0, Fin.tail m),
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun m ↦ Fin.cons_self_tail m }
    rw [← e.summable_iff]; refine hprod.congr fun p ↦ ?_
    rw [← Real.exp_add]; congr 1
    simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_add]

private lemma integrable_fouFirstTerm {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (Θ : Fin N → ℝ) (t : Fin N → ℤ) (m : Fin N → ℕ) :
    Integrable (fun ω ↦ Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
      squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω) (fbsLaw H hH0 hH1) := by
  rw [show squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) =
      fbsRectInc (fun l ↦ ((t l - (m l : ℤ) : ℤ) : ℝ) - 1)
        (fun l ↦ ((t l - (m l : ℤ) : ℤ) : ℝ)) from
    funext (squareIncrement_fbsIntGrid_eq_fbsRectInc _)]
  exact (integrable_fbsRectInc hH0 hH1 _ _).const_mul _

/-- **Absolute $L^1$ summability of the moving-average series** defining `fouFirstKind`. -/
theorem summable_integral_norm_fouFirstTerm {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    (t : Fin N → ℤ) :
    Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
      squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω‖ ∂(fbsLaw H hH0 hH1)) := by
  let C : ℝ := ∫ ω, ‖fbsRectInc (0 : Fin N → ℝ) (fun _ ↦ 1) ω‖ ∂(fbsLaw H hH0 hH1)
  have hterm (m : Fin N → ℕ) :
      ∫ ω, ‖Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
          squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω‖ ∂(fbsLaw H hH0 hH1) =
        Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * C := by
    set u : Fin N → ℤ := fun l ↦ t l - (m l : ℤ)
    have hp (ω : FbsSpace N) :
        ‖Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * squareIncrement (fbsIntGrid N) u ω‖ =
          Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * ‖squareIncrement (fbsIntGrid N) u ω‖ := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [hp, integral_const_mul,
      (identDistrib_squareIncrement_fbsIntGrid_unit hH0 hH1 u).norm.integral_eq]
    rfl
  simp_rw [hterm]; exact (summable_exp_neg_dot hΘ).mul_right C

/-- Almost surely under `fbsLaw H hH0 hH1`, the series defining `fouFirstKind Θ t` is absolutely
summable simultaneously for all $t \in \mathbb{Z}^N$. -/
theorem ae_forall_summable_fouFirstTerm {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    ∀ᵐ ω ∂(fbsLaw H hH0 hH1), ∀ t : Fin N → ℤ,
      Summable (fun m : Fin N → ℕ ↦ ‖Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
        squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω‖) :=
  ae_all_iff.mpr fun t ↦ ae_summable_norm_of_summable_integral_norm
    (integrable_fouFirstTerm hH0 hH1 Θ t) (summable_integral_norm_fouFirstTerm hH0 hH1 hΘ t)

/-- `fouFirstKind Θ t` is integrable under `fbsLaw H hH0 hH1`. -/
theorem integrable_fouFirstKind {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1)
    {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) (t : Fin N → ℤ) :
    Integrable (fouFirstKind Θ t) (fbsLaw H hH0 hH1) :=
  integrable_tsum_of_summable_integral_norm
    (integrable_fouFirstTerm hH0 hH1 Θ t) (summable_integral_norm_fouFirstTerm hH0 hH1 hΘ t)

/-- **Iterated convergence in probability of truncated lag-box sums** to `fouFirstKind Θ t`. -/
theorem iteratedTendstoInMeasure_lagBoxSum_fouFirstKind {N : ℕ} {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    (t : Fin N → ℤ) :
    IteratedTendstoInMeasure (fbsLaw H hH0 hH1)
      (fun K ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K t) (fouFirstKind Θ t) := by
  rw [show (fun K ω ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K t ω) =
      fun K ω ↦ ∑ m ∈ Fintype.piFinset (fun l ↦ Finset.range (K l + 1)),
        Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
          squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω by
    ext K ω; simp only [lagBoxSum_apply, squareIncrement_fouFirstNoise]]
  exact iteratedTendstoInMeasure_tsum_of_summable_integral_norm
    (integrable_fouFirstTerm hH0 hH1 Θ t) (summable_integral_norm_fouFirstTerm hH0 hH1 hΘ t)

/-- **Stationarity of `fouFirstKind`** in finite-dimensional distributions under
`fbsLaw H hH0 hH1`. -/
theorem identDistrib_fouFirstKind_shift {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) (s : Fin N → ℤ) {n : ℕ}
    (ts : Fin n → Fin N → ℤ) : IdentDistrib (fun ω k ↦ fouFirstKind Θ (ts k + s) ω)
      (fun ω k ↦ fouFirstKind Θ (ts k) ω) (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  refine identDistrib_pi_of_iteratedTendstoInMeasure
    (S₁ := fun k K ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K (ts k + s))
    (S₂ := fun k K ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K (ts k)) (fun K ↦ ?_)
    (fun k ↦ iteratedTendstoInMeasure_lagBoxSum_fouFirstKind hH0 hH1 hΘ (ts k + s))
    (fun k ↦ iteratedTendstoInMeasure_lagBoxSum_fouFirstKind hH0 hH1 hΘ (ts k))
  let B : Finset (Fin N → ℕ) := Fintype.piFinset fun l ↦ Finset.range (K l + 1)
  let e : (Fin n × B) ≃ Fin (Fintype.card (Fin n × B)) := Fintype.equivFin (Fin n × B)
  let pts : Fin (Fintype.card (Fin n × B)) → Fin N → ℤ := fun r l ↦
    ts (e.symm r).1 l - ((e.symm r).2.1 l : ℤ)
  let Φ : (Fin (Fintype.card (Fin n × B)) → ℝ) → (Fin n → ℝ) := fun z k ↦
    ∑ m : B, Real.exp (-(∑ l, (m.1 l : ℝ) * Θ l)) * z (e (k, m))
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun k ↦
    Finset.measurable_sum _ fun m _ ↦ (measurable_pi_apply (e (k, m))).const_mul _
  have hcomp := (identDistrib_squareIncrement_fouFirstNoise_shift hH0 hH1 s pts).comp hΦ
  have hL : (Φ ∘ fun ω r ↦ squareIncrement (fouFirstNoise N) (pts r + s) ω) =
      fun ω k ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K (ts k + s) ω := by
    ext ω k; simp only [Function.comp_def, Φ, lagBoxSum_apply, Finset.univ_eq_attach]
    rw [← Finset.sum_attach B]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2; ext l; simp only [pts, Equiv.symm_apply_apply, Pi.add_apply]; ring
  have hR : (Φ ∘ fun ω r ↦ squareIncrement (fouFirstNoise N) (pts r) ω) =
      fun ω k ↦ lagBoxSum Θ (squareIncrement (fouFirstNoise N)) K (ts k) ω := by
    ext ω k; simp only [Function.comp_def, Φ, lagBoxSum_apply, Finset.univ_eq_attach]
    rw [← Finset.sum_attach B]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2; ext l; simp only [pts, Equiv.symm_apply_apply]
  rwa [hL, hR] at hcomp

private lemma sum_binary_ite_eq_zero_vec {N : ℕ} (m : Fin N → ℕ) :
    (∑ i : Fin N → Fin 2, if (∀ l, (i l : ℕ) ≤ m l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) =
      if m = 0 then 1 else 0 := by
  have hfac (i : Fin N → Fin 2) :
      (if (∀ l, (i l : ℕ) ≤ m l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) =
        ∏ l : Fin N, if (i l : ℕ) ≤ m l then (-1 : ℝ) ^ (i l : ℕ) else 0 := by
    by_cases hall : ∀ l, (i l : ℕ) ≤ m l
    · rw [ite_eq_left hall, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun l _ ↦ (ite_eq_left (hall l)).symm
    · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨l₀, hl₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right (not_le.mpr hl₀))).symm
  simp_rw [hfac, ← Fintype.prod_sum fun l (c : Fin 2) ↦
    if (c : ℕ) ≤ m l then (-1 : ℝ) ^ (c : ℕ) else 0]
  have h1d (l : Fin N) : (∑ c : Fin 2, if (c : ℕ) ≤ m l then (-1 : ℝ) ^ (c : ℕ) else 0) =
      if m l = 0 then 1 else 0 := by
    rw [Fin.sum_univ_two]; rcases Nat.eq_zero_or_pos (m l) with h0 | hpos
    · simp [h0]
    · simp [Nat.pos_iff_ne_zero.mp hpos, show 1 ≤ m l from hpos]
  simp_rw [h1d]; by_cases hm0 : m = 0
  · rw [hm0, ite_eq_left rfl]; exact Finset.prod_eq_one fun _ _ ↦ ite_eq_left rfl
  · rw [ite_eq_right hm0]; rcases Function.ne_iff.mp hm0 with ⟨l₀, hl₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (ite_eq_right hl₀)

/-- **Autoregressive difference equation of `fouFirstKind`**: almost surely under
`fbsLaw H hH0 hH1`, `fouFirstKind Θ t ω = weightedPrev Θ (fouFirstKind Θ) t ω +
squareIncrement (fouFirstNoise N) t ω` for all $t \in \mathbb{Z}^N$. -/
theorem ae_forall_fouFirstKind_eq_recursion {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) :
    ∀ᵐ ω ∂(fbsLaw H hH0 hH1), ∀ t : Fin N → ℤ, fouFirstKind Θ t ω =
      weightedPrev Θ (fouFirstKind Θ) t ω + squareIncrement (fouFirstNoise N) t ω := by
  filter_upwards [ae_forall_summable_fouFirstTerm hH0 hH1 hΘ] with ω hω t
  let A (m : Fin N → ℕ) : ℝ := Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
    squareIncrement (fbsIntGrid N) (fun l ↦ t l - (m l : ℤ)) ω
  have hA_norm : Summable (fun m ↦ ‖A m‖) := hω t
  have hdiff : fouFirstKind Θ t ω - weightedPrev Θ (fouFirstKind Θ) t ω =
      ∑ i : Fin N → Fin 2, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l)) *
        fouFirstKind Θ (fun l ↦ t l - (i l : ℤ)) ω := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2)),
      weightedPrev_eq_sum]
    have h0 : (-1 : ℝ) ^ (∑ l, ((0 : Fin N → Fin 2) l : ℕ)) *
        Real.exp (-(∑ l, ((0 : Fin N → Fin 2) l : ℝ) * Θ l)) *
        fouFirstKind Θ (fun l ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) ω =
        fouFirstKind Θ t ω := by simp
    rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add (-1 : ℝ) 1, pow_one]; ring
  have hshift (i : Fin N → Fin 2) :
      Real.exp (-(∑ l, (i l : ℝ) * Θ l)) * fouFirstKind Θ (fun l ↦ t l - (i l : ℤ)) ω =
        ∑' n : Fin N → ℕ, if (∀ l, (i l : ℕ) ≤ n l) then A n else 0 := by
    rw [fouFirstKind_apply, ← tsum_mul_left]
    let S : Set (Fin N → ℕ) := {n | ∀ l, (i l : ℕ) ≤ n l}
    let e : (Fin N → ℕ) ≃ S :=
      { toFun := fun m ↦ ⟨fun l ↦ m l + (i l : ℕ), fun l ↦ Nat.le_add_left _ _⟩,
        invFun := fun n l ↦ n.1 l - (i l : ℕ),
        left_inv := fun m ↦ by ext l; exact Nat.add_sub_cancel _ _,
        right_inv := fun n ↦ by ext l; exact Nat.sub_add_cancel (n.2 l) }
    have hterm_eq (m : Fin N → ℕ) : Real.exp (-(∑ l, (i l : ℝ) * Θ l)) *
        (Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
          squareIncrement (fbsIntGrid N) (fun l ↦ t l - (i l : ℤ) - (m l : ℤ)) ω) = A (e m).1 := by
      simp only [A, e, Equiv.coe_fn_mk, ← mul_assoc, ← Real.exp_add]; congr 1
      · congr 1; rw [← neg_add, neg_inj, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
      · congr 1; ext l; push_cast; ring
    simp_rw [hterm_eq]; rw [e.tsum_eq (fun n : S ↦ A n.1), tsum_subtype S A]
    exact tsum_congr fun n ↦ by simp [S, Set.indicator_apply]
  have hsum_ite (i : Fin N → Fin 2) : Summable (fun n : Fin N → ℕ ↦
      (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * if (∀ l, (i l : ℕ) ≤ n l) then A n else 0) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hA_norm)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; split_ifs
    · exact le_rfl
    · simp
  have hcalc : fouFirstKind Θ t ω - weightedPrev Θ (fouFirstKind Θ) t ω =
      squareIncrement (fouFirstNoise N) t ω := by
    rw [hdiff]; simp_rw [mul_assoc, hshift, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ ↦ hsum_ite i]
    have hinner (n : Fin N → ℕ) : (∑ i : Fin N → Fin 2,
        (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * if (∀ l, (i l : ℕ) ≤ n l) then A n else 0) =
        if n = 0 then A 0 else 0 := by
      have hpull : (∑ i : Fin N → Fin 2,
          (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * if (∀ l, (i l : ℕ) ≤ n l) then A n else 0) =
          (∑ i : Fin N → Fin 2,
            if (∀ l, (i l : ℕ) ≤ n l) then (-1 : ℝ) ^ (∑ l, (i l : ℕ)) else 0) * A n := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hpull, sum_binary_ite_eq_zero_vec n]; by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    simp_rw [hinner]; rw [tsum_ite_eq]; simp [A, squareIncrement_fouFirstNoise]
  linarith

/-- **Non-degeneracy of `fouFirstKind`** under `fbsLaw H hH0 hH1`. -/
theorem not_ae_eq_zero_fouFirstKind {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) (t : Fin N → ℤ) :
    ¬ (fouFirstKind Θ t =ᵐ[fbsLaw H hH0 hH1] 0) := by
  intro hzero
  have hall : ∀ u : Fin N → ℤ, fouFirstKind Θ u =ᵐ[fbsLaw H hH0 hH1] 0 := fun u ↦ by
    have hsh := (identDistrib_fouFirstKind_shift hH0 hH1 hΘ (t - u) (fun _ : Fin 1 ↦ u)).comp
      (measurable_pi_apply 0)
    have hId : IdentDistrib (fouFirstKind Θ t) (fouFirstKind Θ u)
        (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
      simpa only [Function.comp_def, add_sub_cancel] using hsh
    exact ae_eq_zero_of_identDistrib_left hId.symm hzero
  have hnoise0 : squareIncrement (fouFirstNoise N) 0 =ᵐ[fbsLaw H hH0 hH1] 0 := by
    filter_upwards [ae_forall_fouFirstKind_eq_recursion hH0 hH1 hΘ,
      ae_all_iff.mpr hall] with ω hrec hu
    dsimp only [Pi.zero_apply] at hu ⊢
    have hw0 : weightedPrev Θ (fouFirstKind Θ) 0 ω = 0 := by
      rw [weightedPrev_eq_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hu]
    linarith [hrec 0, hu 0]
  have hint0 : ∫ ω, (squareIncrement (fouFirstNoise N) 0 ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ 0)
      (hnoise0.mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω; simp [hω])]; simp
  linarith [integral_sq_squareIncrement_fouFirstNoise hH0 hH1 0]

end FouFirstKind

/-! ### 4. Discrete fractional Ornstein–Uhlenbeck field of the second kind & noise distinctness -/

section FouSecondKind

/-- Exponential-grid sampling $(\tilde{X}_{e^{t_1}, \dots, e^{t_N}})_{t \in \mathbb{Z}^N}$. -/
noncomputable def fbsExpGrid (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) : ℝ :=
  fbsField N (fun l ↦ Real.exp (t l)) ω

theorem fbsExpGrid_def (N : ℕ) : fbsExpGrid N = fun (t : Fin N → ℤ) (ω : FbsSpace N) ↦
    fbsField N (fun l ↦ Real.exp (t l)) ω := rfl

@[simp, grind =]
theorem fbsExpGrid_apply (N : ℕ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fbsExpGrid N t ω = fbsField N (fun l ↦ Real.exp (t l)) ω := rfl

/-- Each `fbsExpGrid N t` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fbsExpGrid (N : ℕ) (t : Fin N → ℤ) : Measurable (fbsExpGrid N t) :=
  measurable_fbsField N _

/-- `fbsExpGrid N` is a Gaussian random field under `fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fbsExpGrid {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) : IsGaussianProcess (fbsExpGrid N) (fbsLaw H hH0 hH1) := by
  rw [fbsExpGrid_def]
  exact (isGaussianProcess_fbsField hH0 hH1).comp_right fun (t : Fin N → ℤ) l ↦ Real.exp (t l)

/-- **Discrete $H$-self-similarity of `fbsExpGrid N`** under `fbsLaw H hH0 hH1`. -/
theorem identDistrib_fbsExpGrid_shift {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) (s : Fin N → ℤ) {n : ℕ} (ts : Fin n → Fin N → ℤ) :
    IdentDistrib (fun ω k ↦ fbsExpGrid N (ts k + s) ω)
      (fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * H l) * fbsExpGrid N (ts k) ω)
      (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  have hsc := identDistrib_fbsField_scale hH0 hH1 (c := fun l ↦ Real.exp (s l))
    (fun l ↦ Real.exp_pos _) (fun k l ↦ Real.exp (ts k l))
  have harg (k : Fin n) : (fun l : Fin N ↦ Real.exp (s l) * Real.exp (ts k l)) =
      fun l ↦ Real.exp (((ts k + s) l : ℤ)) := by
    ext l; rw [← Real.exp_add, Pi.add_apply, Int.cast_add, add_comm]
  have hprod : (∏ l : Fin N, (Real.exp (s l)) ^ (H l)) = Real.exp (∑ l, (s l : ℝ) * H l) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun l _ ↦ (Real.exp_mul (s l : ℝ) (H l)).symm
  simpa only [fbsExpGrid_apply, harg, hprod] using hsc

/-- **Discrete fractional Ornstein–Uhlenbeck field of the second kind** on $\mathbb{Z}^N$. -/
noncomputable def fouSecondKind {N : ℕ} (H : Fin N → ℝ) : (Fin N → ℤ) → FbsSpace N → ℝ :=
  discreteLampertiInv H (fbsExpGrid N)

theorem fouSecondKind_def {N : ℕ} (H : Fin N → ℝ) :
    fouSecondKind H = discreteLampertiInv H (fbsExpGrid N) := rfl

@[simp, grind =]
theorem fouSecondKind_apply {N : ℕ} (H : Fin N → ℝ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouSecondKind H t ω =
      Real.exp (-(∑ l, (t l : ℝ) * H l)) * fbsField N (fun l ↦ Real.exp (t l)) ω := rfl

/-- Each `fouSecondKind H t` is measurable on `FbsSpace N`. -/
@[fun_prop]
theorem measurable_fouSecondKind {N : ℕ} (H : Fin N → ℝ) (t : Fin N → ℤ) :
    Measurable (fouSecondKind H t) := (measurable_fbsField N _).const_mul _

/-- `fouSecondKind H` is a Gaussian random field under `fbsLaw H hH0 hH1`. -/
theorem isGaussianProcess_fouSecondKind {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) : IsGaussianProcess (fouSecondKind H) (fbsLaw H hH0 hH1) := by
  rw [show fouSecondKind H = fun (t : Fin N → ℤ) ω ↦
      Real.exp (-(∑ l, (t l : ℝ) * H l)) • fbsExpGrid N t ω by ext t ω; simp [fouSecondKind_apply]]
  exact (isGaussianProcess_fbsExpGrid hH0 hH1).smul
    fun (t : Fin N → ℤ) ↦ Real.exp (-(∑ l, (t l : ℝ) * H l))

/-- **Stationarity of `fouSecondKind`** in finite-dimensional distributions under
`fbsLaw H hH0 hH1`. -/
theorem identDistrib_fouSecondKind_shift {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) (s : Fin N → ℤ) {n : ℕ} (ts : Fin n → Fin N → ℤ) :
    IdentDistrib (fun ω k ↦ fouSecondKind H (ts k + s) ω)
      (fun ω k ↦ fouSecondKind H (ts k) ω) (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun v k ↦
    Real.exp (-(∑ l, (((ts k + s) l : ℤ) : ℝ) * H l)) * v k
  have hS : Measurable S := measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).const_mul _
  have hcomp := (identDistrib_fbsExpGrid_shift hH0 hH1 s ts).comp hS
  have hR : (S ∘ fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * H l) * fbsExpGrid N (ts k) ω) =
      fun ω k ↦ fouSecondKind H (ts k) ω := by
    ext ω k; simp only [Function.comp_def, S, fbsExpGrid_apply, fouSecondKind_apply, ← mul_assoc,
      ← Real.exp_add]; congr 2
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Pi.add_apply]; ring
  rw [hR] at hcomp; exact hcomp

/-- Unit marginal second moment of `fouSecondKind H t` under `fbsLaw H hH0 hH1`. -/
theorem integral_sq_fouSecondKind {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ∫ ω, (fouSecondKind H t ω) ^ 2 ∂(fbsLaw H hH0 hH1) = 1 := by
  have heq (ω : FbsSpace N) : (fouSecondKind H t ω) ^ 2 = (Real.exp (-(∑ l, (t l : ℝ) * H l))) ^ 2 *
      (fbsField N (fun l ↦ Real.exp (t l)) ω * fbsField N (fun l ↦ Real.exp (t l)) ω) := by
    rw [fouSecondKind_apply]; ring
  simp_rw [heq, integral_const_mul, integral_mul_fbsField hH0 hH1, fbsCov_apply]
  have hprod : (∏ l : Fin N, twoSidedFbmCov (H l) (Real.exp (t l)) (Real.exp (t l))) =
      Real.exp (2 * ∑ l, (t l : ℝ) * H l) := by
    rw [Finset.mul_sum, Real.exp_sum]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [twoSidedFbmCov_self (hH0 l).ne', abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
  rw [hprod, sq, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show -(∑ l, (t l : ℝ) * H l) + (-(∑ l, (t l : ℝ) * H l) + 2 * ∑ l, (t l : ℝ) * H l) = 0 by ring,
    Real.exp_zero]

/-- Driving stationary-increment noise field `fouSecondNoise H` associated to `fouSecondKind H`. -/
noncomputable def fouSecondNoise {N : ℕ} (H : Fin N → ℝ) : (Fin N → ℤ) → FbsSpace N → ℝ :=
  selfSimilarNoise H (fbsExpGrid N)

theorem fouSecondNoise_def {N : ℕ} (H : Fin N → ℝ) :
    fouSecondNoise H = selfSimilarNoise H (fbsExpGrid N) := rfl

@[grind =]
theorem fouSecondNoise_apply {N : ℕ} (H : Fin N → ℝ) (t : Fin N → ℤ) (ω : FbsSpace N) :
    fouSecondNoise H t ω = selfSimilarNoise H (fbsExpGrid N) t ω := rfl

private lemma squareIncrement_fbsExpGrid_eq_fbsRectInc {N : ℕ} (t : Fin N → ℤ) (ω : FbsSpace N) :
    squareIncrement (fbsExpGrid N) t ω =
      fbsRectInc (fun l ↦ Real.exp ((t l : ℝ) - 1)) (fun l ↦ Real.exp (t l)) ω := by
  rw [squareIncrement_apply, fbsRectInc_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fbsExpGrid_apply]; congr 2; ext l; match i l with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp

/-- **Exact increment variance of `fouSecondNoise`** under `fbsLaw H hH0 hH1`. -/
theorem integral_sq_squareIncrement_fouSecondNoise {N : ℕ} {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l)
    (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ∫ ω, (squareIncrement (fouSecondNoise H) t ω) ^ 2 ∂(fbsLaw H hH0 hH1) =
      ∏ l : Fin N, (1 - Real.exp (-1)) ^ (2 * H l) := by
  let a : Fin N → ℝ := fun l ↦ Real.exp ((t l : ℝ) - 1)
  let b : Fin N → ℝ := fun l ↦ Real.exp (t l)
  have hsq (ω : FbsSpace N) : (squareIncrement (fouSecondNoise H) t ω) ^ 2 =
      (Real.exp (-(∑ l, (t l : ℝ) * H l))) ^ 2 * (fbsRectInc a b ω) ^ 2 := by
    rw [fouSecondNoise_def, squareIncrement_selfSimilarNoise,
      squareIncrement_fbsExpGrid_eq_fbsRectInc]; ring
  simp_rw [hsq, integral_const_mul]
  have hcov := covariance_eq_sub (memLp_two_fbsRectInc hH0 hH1 a b)
    (memLp_two_fbsRectInc hH0 hH1 a b)
  rw [integral_fbsRectInc hH0 hH1, zero_mul, sub_zero, covariance_fbsRectInc hH0 hH1] at hcov
  simp only [Pi.mul_apply, ← sq] at hcov; rw [← hcov]
  have h1m : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have h1d (l : Fin N) : twoSidedFbmCov (H l) (b l) (b l) - twoSidedFbmCov (H l) (a l) (b l) -
      twoSidedFbmCov (H l) (b l) (a l) + twoSidedFbmCov (H l) (a l) (a l) =
      Real.exp (2 * ((t l : ℝ) * H l)) * (1 - Real.exp (-1)) ^ (2 * H l) := by
    rw [twoSidedFbmCov_self (hH0 l).ne', twoSidedFbmCov_self (hH0 l).ne',
      twoSidedFbmCov_symm (H l) (b l) (a l), twoSidedFbmCov_apply]
    have hdiff : b l - a l = Real.exp (t l) * (1 - Real.exp (-1)) := by
      change Real.exp (t l) - Real.exp ((t l : ℝ) + -1) = _; rw [Real.exp_add]; ring
    have hpos : 0 < b l - a l := by rw [hdiff]; exact mul_pos (Real.exp_pos _) h1m
    rw [show |b l| ^ (2 * H l) -
        1 / 2 * (|a l| ^ (2 * H l) + |b l| ^ (2 * H l) - |b l - a l| ^ (2 * H l)) -
        1 / 2 * (|a l| ^ (2 * H l) + |b l| ^ (2 * H l) - |b l - a l| ^ (2 * H l)) +
        |a l| ^ (2 * H l) = |b l - a l| ^ (2 * H l) by ring,
      abs_of_pos hpos, hdiff, Real.mul_rpow (Real.exp_pos _).le h1m.le, ← Real.exp_mul]
    congr 2; ring
  simp_rw [h1d, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rw [← mul_assoc, sq, mul_assoc (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    show -(∑ l, (t l : ℝ) * H l) + (-(∑ l, (t l : ℝ) * H l) + 2 * ∑ l, (t l : ℝ) * H l) = 0 by ring,
    Real.exp_zero, one_mul]

/-- For $N \ge 1$ and $H \in (0, 1]^N$, the increment variance of `fouSecondNoise H` is `< 1`. -/
theorem integral_sq_squareIncrement_fouSecondNoise_lt_one {N : ℕ} (hN : 1 ≤ N) {H : Fin N → ℝ}
    (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ∫ ω, (squareIncrement (fouSecondNoise H) t ω) ^ 2 ∂(fbsLaw H hH0 hH1) < 1 := by
  rw [integral_sq_squareIncrement_fouSecondNoise hH0 hH1 t]
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hbase_pos : 0 < 1 - Real.exp (-1) := by linarith
  have hbase_lt : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hle_prod : ∀ {k : ℕ} (g : Fin k → ℝ), (∀ i, 0 ≤ g i) → (∀ i, g i ≤ 1) → ∏ i, g i ≤ 1 := by
    intro k; induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro g hg0 hg1; rw [Fin.prod_univ_succ]
      exact (mul_le_of_le_one_right (hg0 0)
        (ih _ (fun i ↦ hg0 i.succ) (fun i ↦ hg1 i.succ))).trans (hg1 0)
  cases N with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_succ]
    exact (mul_le_of_le_one_right (Real.rpow_pos_of_pos hbase_pos (2 * H 0)).le
      (hle_prod (fun i : Fin m ↦ (1 - Real.exp (-1)) ^ (2 * H i.succ))
        (fun _ ↦ (Real.rpow_pos_of_pos hbase_pos _).le)
        (fun i ↦ (Real.rpow_lt_one hbase_pos.le hbase_lt (by linarith [hH0 i.succ])).le))).trans_lt
      (Real.rpow_lt_one hbase_pos.le hbase_lt (by linarith [hH0 0]))

/-- **Distributional distinctness of first- and second-kind driving noises** for $N \ge 1$. -/
theorem not_identDistrib_squareIncrement_fouFirstNoise_fouSecondNoise {N : ℕ} (hN : 1 ≤ N)
    {H : Fin N → ℝ} (hH0 : ∀ l, 0 < H l) (hH1 : ∀ l, H l ≤ 1) (t : Fin N → ℤ) :
    ¬ IdentDistrib (squareIncrement (fouFirstNoise N) t)
        (squareIncrement (fouSecondNoise H) t) (fbsLaw H hH0 hH1) (fbsLaw H hH0 hH1) := by
  intro hId
  have hsq := (hId.comp (continuous_pow 2).measurable).integral_eq
  simp only [Function.comp_def, integral_sq_squareIncrement_fouFirstNoise hH0 hH1 t] at hsq
  linarith [integral_sq_squareIncrement_fouSecondNoise_lt_one hN hH0 hH1 t]

/-- For $N \ge 1$, `fouFirstNoise N` and `fouSecondNoise H` are distinct on `FbsSpace N`. -/
theorem fouFirstNoise_ne_fouSecondNoise {N : ℕ} (hN : 1 ≤ N) (H : Fin N → ℝ) :
    fouFirstNoise N ≠ fouSecondNoise H := by
  intro heq; classical
  let ones : Fin N → ℝ := fun _ ↦ 1
  let ω₀ : FbsSpace N := fun x ↦ if x = ones then 1 else 0
  have hinc : squareIncrement (fouFirstNoise N) 0 ω₀ = squareIncrement (fouSecondNoise H) 0 ω₀ := by
    rw [heq]
  have h1 : squareIncrement (fouFirstNoise N) 0 ω₀ = 0 := by
    rw [squareIncrement_fouFirstNoise, squareIncrement_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : (fun l : Fin N ↦ (((0 : Fin N → ℤ) l - (i l : ℤ) : ℤ) : ℝ)) ≠ ones := fun hpt ↦ by
        have h0 := congrFun hpt ⟨0, hN⟩
        simp only [Pi.zero_apply, zero_sub, Int.cast_neg, Int.cast_natCast, ones] at h0
        linarith [Nat.cast_nonneg (α := ℝ) (i ⟨0, hN⟩ : ℕ)]
      rw [fbsIntGrid_apply, fbsField_apply]; dsimp only [ω₀]; rw [ite_eq_right hne, mul_zero]
  have h2 : squareIncrement (fouSecondNoise H) 0 ω₀ = 1 := by
    rw [fouSecondNoise_def, squareIncrement_selfSimilarNoise,
      show Real.exp (-(∑ l : Fin N, (((0 : Fin N → ℤ) l : ℝ) * H l))) = 1 by simp, one_mul,
      squareIncrement_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2))]
    have h0 : (-1 : ℝ) ^ (∑ l, ((0 : Fin N → Fin 2) l : ℕ)) *
        fbsExpGrid N (fun l ↦ (0 : Fin N → ℤ) l - ((0 : Fin N → Fin 2) l : ℤ)) ω₀ = 1 := by
      have hpt : (fun l : Fin N ↦ Real.exp (((0 : Fin N → ℤ) l -
          ((0 : Fin N → Fin 2) l : ℤ) : ℤ))) = ones := by ext l; simp [ones]
      rw [show (∑ l : Fin N, ((0 : Fin N → Fin 2) l : ℕ)) = 0 by simp, pow_zero, one_mul,
        fbsExpGrid_apply, fbsField_apply]; exact ite_eq_left hpt
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin N → Fin 2), (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
        fbsExpGrid N (fun l ↦ (0 : Fin N → ℤ) l - (i l : ℤ)) ω₀ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases Function.ne_iff.mp (Finset.mem_erase.mp hi).1 with ⟨l₀, hl₀⟩
        have hne : (fun l : Fin N ↦ Real.exp (((0 : Fin N → ℤ) l - (i l : ℤ) : ℤ))) ≠ ones :=
          fun hpt ↦ hl₀ (Fin.ext (by
            have hl := congrFun hpt l₀; simp only [Pi.zero_apply, zero_sub, Int.cast_neg,
              Int.cast_natCast, ones, Real.exp_eq_one_iff, neg_eq_zero, Nat.cast_eq_zero] at hl
            simpa using hl))
        rw [fbsExpGrid_apply, fbsField_apply]; dsimp only [ω₀]; rw [ite_eq_right hne, mul_zero]
    rw [h0, hrest, add_zero]
  linarith

end FouSecondKind

end Papers.arxiv_2301_01639

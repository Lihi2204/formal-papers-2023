module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikara Nakayama, Tsuyoshi Yoneda,
   "Universality of almost periodic orbits in certain composite functions", arXiv:2310.00290
   (v1), https://arxiv.org/abs/2310.00290. Original paper copyright (c) 2025 the author(s),
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2310_00290.BohrAlmostPeriodic
public import Papers.arxiv_2310_00290.Discretization

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Delay-Coordinate Maps, Autoregressive Models, and Asymptotic Almost Periodicity

Formalization of delay-coordinate maps, linear autoregressive (AR) companion maps on
$[-1, 1]^d$, the coefficient characterization $\sum_{\ell=1}^d |p_\ell| \le 1$, characteristic
polynomial factorization, the unit-circle root dichotomy (all roots satisfy $|\mu_j| \le 1$, with
unit-circle roots simple), the explicit representation
$z(t) = \sum_{j=1}^d a_j t^{k_j} \mu_j^t$, the decomposition $z(t) = ap(t) + R(t)$, and
asymptotic convergence to a unique almost periodic orbit from Chikara Nakayama and Tsuyoshi
Yoneda, *Universality of almost periodic orbits in certain composite functions*
(`arXiv:2310.00290v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2310_00290.IsDelayCoordinateMap`,
  `Papers.arxiv_2310_00290.isDelayCoordinateMap_def`,
  `Papers.arxiv_2310_00290.isDelayCoordinateMap_iff`: delay-coordinate condition $w_i = x_{i+1}$
  on `hypercube d`.
- `Papers.arxiv_2310_00290.arMap`, `Papers.arxiv_2310_00290.arMap_def`,
  `Papers.arxiv_2310_00290.arMap_apply_zero`, `Papers.arxiv_2310_00290.arMap_apply_succ`,
  `Papers.arxiv_2310_00290.isDelayCoordinateMap_arMap`: autoregressive companion map on
  `EuclideanSpace ℝ (Fin d)` and verification of the delay-coordinate property.
- `Papers.arxiv_2310_00290.IsAutoregressiveModel`,
  `Papers.arxiv_2310_00290.isAutoregressiveModel_def`,
  `Papers.arxiv_2310_00290.isAutoregressiveModel_iff`: predicate asserting that `Φ` agrees with
  an autoregressive companion map on `hypercube d` and preserves `hypercube d`.
- `Papers.arxiv_2310_00290.arExtendedSeries`, `Papers.arxiv_2310_00290.arExtendedSeries_def`,
  `Papers.arxiv_2310_00290.arExtendedSeries_nat`,
  `Papers.arxiv_2310_00290.arExtendedSeries_neg_of_lt`,
  `Papers.arxiv_2310_00290.compositeOrbit_arMap_eq_arExtendedSeries`,
  `Papers.arxiv_2310_00290.arExtendedSeries_rec`: scalar AR time series $z : \mathbb{Z} \to
  \mathbb{R}$ extending `compositeOrbit (arMap p) y₀ t 0` to negative lags $-(d - 1) \le t < 0$.
- `Papers.arxiv_2310_00290.mapsTo_hypercube_arMap_iff_sum_abs_le_one`: equivalence between
  invariance of $[-1, 1]^d$ under `arMap p` and $\sum_{\ell=1}^d |p_\ell| \le 1$.
- `Papers.arxiv_2310_00290.arCharPoly`, `Papers.arxiv_2310_00290.arCharPoly_def`,
  `Papers.arxiv_2310_00290.arCharPoly_eval`, `Papers.arxiv_2310_00290.arCharPoly_monic`,
  `Papers.arxiv_2310_00290.arCharPoly_natDegree`,
  `Papers.arxiv_2310_00290.exists_arCharPoly_factorization`: complex characteristic polynomial
  and its $d$-factor splitting over $\mathbb{C}$.
- `Papers.arxiv_2310_00290.norm_le_one_of_isRoot_arCharPoly`,
  `Papers.arxiv_2310_00290.sum_abs_eq_one_of_isRoot_arCharPoly_of_norm_eq_one`,
  `Papers.arxiv_2310_00290.coeff_mul_zpow_eq_abs_of_isRoot_arCharPoly_of_norm_eq_one`,
  `Papers.arxiv_2310_00290.rootMultiplicity_eq_one_of_isRoot_arCharPoly_of_norm_eq_one`: root
  bound $\|\xi\| \le 1$ and simplicity of unit-circle roots.
- `Papers.arxiv_2310_00290.exists_arExtendedSeries_representation`,
  `Papers.arxiv_2310_00290.exists_almostPeriodic_decomposition_arExtendedSeries`: explicit series
  representation $z(t) = \sum_{j=1}^d a_j t^{k_j} \mu_j^t$ for $t \ge 1$ and decomposition
  $z(t) = ap(t) + R(t)$ with $R(t) \to 0$.
- `Papers.arxiv_2310_00290.existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_of_isAutoregressiveModel`,
  `Papers.arxiv_2310_00290.existsUnique_almostPeriodicOrbit_tendsto_of_scalar_ar`: asymptotic
  almost periodicity for autoregressive models in dimension `d ≥ 1` and its 1D specialization.
- `Papers.arxiv_2310_00290.ar_nonvacuity_oscillatory_dim_two`,
  `Papers.arxiv_2310_00290.ar_nonvacuity_damped_dim_two`: intended-domain non-vacuity witnesses
  in dimension `d = 2`.

## Source correspondence

`arXiv:2310.00290v1` (`main.tex`):

- Lines 241–250: `Papers.arxiv_2310_00290.IsDelayCoordinateMap`,
  `Papers.arxiv_2310_00290.isDelayCoordinateMap_arMap`,
  `Papers.arxiv_2310_00290.compositeOrbit_arMap_eq_arExtendedSeries`.
- Lines 256–261: `Papers.arxiv_2310_00290.arMap`,
  `Papers.arxiv_2310_00290.IsAutoregressiveModel`,
  `Papers.arxiv_2310_00290.arExtendedSeries`, `Papers.arxiv_2310_00290.arExtendedSeries_rec`,
  `Papers.arxiv_2310_00290.mapsTo_hypercube_arMap_iff_sum_abs_le_one`.
- Lines 613–625: `Papers.arxiv_2310_00290.arCharPoly`,
  `Papers.arxiv_2310_00290.exists_arCharPoly_factorization`.
- Lines 626–657:
  `Papers.arxiv_2310_00290.norm_le_one_of_isRoot_arCharPoly`,
  `Papers.arxiv_2310_00290.rootMultiplicity_eq_one_of_isRoot_arCharPoly_of_norm_eq_one`,
  `Papers.arxiv_2310_00290.exists_arExtendedSeries_representation`,
  `Papers.arxiv_2310_00290.exists_almostPeriodic_decomposition_arExtendedSeries`.
- Lines 298–306:
  `Papers.arxiv_2310_00290.existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel`,
  `Papers.arxiv_2310_00290.exists_almostPeriodicVec_tendsto_of_isAutoregressiveModel`,
  `Papers.arxiv_2310_00290.existsUnique_almostPeriodicOrbit_tendsto_of_scalar_ar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00290

/-! ### 1. Delay-Coordinate Maps and Autoregressive Models -/

section AutoregressiveDefinitions

/-- A map `Φ` on `hypercube d` is a delay-coordinate map if `(Φ w) (i + 1) = w i` for all
`w ∈ hypercube d` and all indices `i : Fin d` with `(i : ℕ) + 1 < d`. -/
def IsDelayCoordinateMap {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w ∈ hypercube d, ∀ (i : Fin d) (hi : (i : ℕ) + 1 < d),
    Φ w ⟨(i : ℕ) + 1, hi⟩ = w i

/-- Definitional equality for `IsDelayCoordinateMap`. -/
theorem isDelayCoordinateMap_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDelayCoordinateMap Φ =
      (∀ w ∈ hypercube d, ∀ (i : Fin d) (hi : (i : ℕ) + 1 < d),
        Φ w ⟨(i : ℕ) + 1, hi⟩ = w i) := by
  rfl

/-- Characterization of `IsDelayCoordinateMap`. -/
@[simp, grind =]
theorem isDelayCoordinateMap_iff {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDelayCoordinateMap Φ ↔
      ∀ w ∈ hypercube d, ∀ (i : Fin d) (hi : (i : ℕ) + 1 < d),
        Φ w ⟨(i : ℕ) + 1, hi⟩ = w i :=
  Iff.rfl

/-- Autoregressive companion map on `EuclideanSpace ℝ (Fin d)` associated with coefficient vector
`p : Fin d → ℝ`, sending `w` to `(∑ ℓ, p ℓ * w ℓ, w 0, ..., w (d - 2))`. -/
noncomputable def arMap {d : ℕ} (p : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i : Fin d ↦
    if _h : (i : ℕ) = 0 then ∑ ℓ : Fin d, p ℓ * w ℓ
    else w ⟨(i : ℕ) - 1, by omega⟩

/-- Definitional equality for `arMap`. -/
theorem arMap_def {d : ℕ} (p : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    arMap p w =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i : Fin d ↦
        if _h : (i : ℕ) = 0 then ∑ ℓ : Fin d, p ℓ * w ℓ
        else w ⟨(i : ℕ) - 1, by omega⟩ := by
  rfl

/-- Coordinate `0` of `arMap p w` equals the linear combination `∑ ℓ, p ℓ * w ℓ`. -/
@[simp]
theorem arMap_apply_zero {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    arMap p w 0 = ∑ ℓ : Fin d, p ℓ * w ℓ := by
  rw [arMap_def]
  change (if _h : ((0 : Fin d) : ℕ) = 0 then ∑ ℓ : Fin d, p ℓ * w ℓ
    else w ⟨((0 : Fin d) : ℕ) - 1, by omega⟩) = _
  simp

/-- Every shifted coordinate `(i : ℕ) + 1 < d` of `arMap p w` equals `w i`. -/
@[simp]
theorem arMap_apply_succ {d : ℕ} (p : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (hi : (i : ℕ) + 1 < d) :
    arMap p w ⟨(i : ℕ) + 1, hi⟩ = w i := by
  rw [arMap_def]
  change (if _h : (i : ℕ) + 1 = 0 then ∑ ℓ : Fin d, p ℓ * w ℓ
    else w ⟨(i : ℕ) + 1 - 1, by omega⟩) = w i
  simp

/-- Every autoregressive companion map `arMap p` is a delay-coordinate map. -/
theorem isDelayCoordinateMap_arMap {d : ℕ} (p : Fin d → ℝ) :
    IsDelayCoordinateMap (arMap p) :=
  fun w _ i hi ↦ arMap_apply_succ p w i hi

/-- A map `Φ` on `EuclideanSpace ℝ (Fin d)` generates an autoregressive model on `[-1, 1]^d` if
`Φ` agrees with `arMap p` on `hypercube d` for some `p : Fin d → ℝ` and maps `hypercube d` into
itself. -/
def IsAutoregressiveModel {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p : Fin d → ℝ, Set.EqOn Φ (arMap p) (hypercube d) ∧ Set.MapsTo Φ (hypercube d) (hypercube d)

/-- Definitional equality for `IsAutoregressiveModel`. -/
theorem isAutoregressiveModel_def {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAutoregressiveModel Φ =
      (∃ p : Fin d → ℝ,
        Set.EqOn Φ (arMap p) (hypercube d) ∧ Set.MapsTo Φ (hypercube d) (hypercube d)) := by
  rfl

/-- Characterization of `IsAutoregressiveModel`. -/
@[simp, grind =]
theorem isAutoregressiveModel_iff {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsAutoregressiveModel Φ ↔
      ∃ p : Fin d → ℝ,
        Set.EqOn Φ (arMap p) (hypercube d) ∧ Set.MapsTo Φ (hypercube d) (hypercube d) :=
  Iff.rfl

/-- Scalar time series $z : \mathbb{Z} \to \mathbb{R}$ associated with
`compositeOrbit (arMap p) y₀` for `t ≥ -(d : ℤ) + 1`, with `z (-i) = y₀ i` for `i : Fin d` and
`z t = compositeOrbit (arMap p) y₀ t 0` for `t ≥ 0` (and `0` for `t ≤ -d`). -/
noncomputable def arExtendedSeries {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℤ) : ℝ :=
  if 0 ≤ t then compositeOrbit (arMap p) y₀ t.toNat 0
  else if _h : -(d : ℤ) + 1 ≤ t then y₀ ⟨(-t).toNat, by have := NeZero.pos d; omega⟩
  else 0

/-- Definitional equality for `arExtendedSeries`. -/
theorem arExtendedSeries_def {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℤ) :
    arExtendedSeries p y₀ t =
      if 0 ≤ t then compositeOrbit (arMap p) y₀ t.toNat 0
      else if _h : -(d : ℤ) + 1 ≤ t then y₀ ⟨(-t).toNat, by have := NeZero.pos d; omega⟩
      else 0 := by
  rfl

/-- At nonnegative integer times `t : ℕ`, `arExtendedSeries` equals coordinate `0` of
`compositeOrbit (arMap p) y₀ t`. -/
@[simp]
theorem arExtendedSeries_nat {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    arExtendedSeries p y₀ (t : ℤ) = compositeOrbit (arMap p) y₀ t 0 := by
  rw [arExtendedSeries_def, ite_eq_left (Int.natCast_nonneg t)]
  simp

/-- At lag `-i` for `i : Fin d`, `arExtendedSeries` recovers `y₀ i`. -/
@[simp]
theorem arExtendedSeries_neg_of_lt {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    arExtendedSeries p y₀ (-(i : ℤ)) = y₀ i := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    simpa using arExtendedSeries_nat p y₀ 0
  · have hd : 0 < d := NeZero.pos d
    rw [arExtendedSeries_def, ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congr_arg y₀ (Fin.ext (by simp))

/-- Delay-coordinate representation of `compositeOrbit (arMap p) y₀ t`: for every `t : ℕ` and
`i : Fin d`, `compositeOrbit (arMap p) y₀ t i = arExtendedSeries p y₀ ((t : ℤ) - (i : ℕ))`. -/
theorem compositeOrbit_arMap_eq_arExtendedSeries {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    compositeOrbit (arMap p) y₀ t i = arExtendedSeries p y₀ ((t : ℤ) - (i : ℕ)) := by
  induction t generalizing i with
  | zero => rw [compositeOrbit_zero, Nat.cast_zero, zero_sub, arExtendedSeries_neg_of_lt]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hsub : ((t + 1 : ℕ) : ℤ) - (((0 : Fin d) : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) := by simp
      rw [hsub, arExtendedSeries_nat]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hk_lt : k < d := by omega
      have hsucc : k + 1 < d := by omega
      have hi_eq : i = ⟨k + 1, hsucc⟩ := Fin.ext (by omega)
      rw [hi_eq, compositeOrbit_succ, arMap_apply_succ p _ ⟨k, hk_lt⟩ hsucc, ih ⟨k, hk_lt⟩]
      congr 1
      push_cast
      ring

/-- Autoregressive recurrence for `arExtendedSeries`: for every `t : ℤ` with `1 ≤ t`,
`arExtendedSeries p y₀ t = ∑ ℓ : Fin d, p ℓ * arExtendedSeries p y₀ (t - ((ℓ : ℕ) + 1 : ℤ))`. -/
theorem arExtendedSeries_rec {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) {t : ℤ} (ht : 1 ≤ t) :
    arExtendedSeries p y₀ t =
      ∑ ℓ : Fin d, p ℓ * arExtendedSeries p y₀ (t - ((ℓ : ℕ) + 1 : ℤ)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t = (n + 1 : ℕ) := ⟨(t - 1).toNat, by omega⟩
  rw [hn, arExtendedSeries_nat, compositeOrbit_succ, arMap_apply_zero]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [compositeOrbit_arMap_eq_arExtendedSeries]
  congr 2
  push_cast
  ring

/-- The autoregressive map `arMap p` maps `hypercube d` into itself if and only if
`∑ ℓ : Fin d, |p ℓ| ≤ 1`. -/
theorem mapsTo_hypercube_arMap_iff_sum_abs_le_one {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    Set.MapsTo (arMap p) (hypercube d) (hypercube d) ↔ ∑ ℓ : Fin d, |p ℓ| ≤ 1 := by
  constructor
  · intro hmap
    let w : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun ℓ : Fin d ↦ if 0 ≤ p ℓ then 1 else -1
    have hw : w ∈ hypercube d := by
      rw [mem_hypercube_iff]
      intro ℓ
      change (if 0 ≤ p ℓ then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
      split_ifs <;> norm_num
    have harw : arMap p w 0 ∈ Set.Icc (-1 : ℝ) 1 := (mem_hypercube_iff _).mp (hmap hw) 0
    rw [arMap_apply_zero] at harw
    have hsum_eq : ∑ ℓ : Fin d, p ℓ * w ℓ = ∑ ℓ : Fin d, |p ℓ| := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change p ℓ * (if 0 ≤ p ℓ then (1 : ℝ) else -1) = |p ℓ|
      split_ifs with hp
      · rw [mul_one, abs_of_nonneg hp]
      · rw [mul_neg_one, abs_of_neg (not_le.mp hp)]
    linarith [harw.2]
  · intro hsum w hw
    rw [mem_hypercube_iff] at hw ⊢
    intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, arMap_apply_zero]
      refine abs_le.mp ?_
      calc
        |∑ ℓ : Fin d, p ℓ * w ℓ| ≤ ∑ ℓ : Fin d, |p ℓ * w ℓ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ℓ : Fin d, |p ℓ| * |w ℓ| := Finset.sum_congr rfl fun ℓ _ ↦ abs_mul _ _
        _ ≤ ∑ ℓ : Fin d, |p ℓ| * 1 := Finset.sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left (abs_le.mpr (hw ℓ)) (abs_nonneg _)
        _ = ∑ ℓ : Fin d, |p ℓ| := by simp
        _ ≤ 1 := hsum
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hsucc : k + 1 < d := by omega
      rw [show i = ⟨k + 1, hsucc⟩ from Fin.ext (by omega),
        arMap_apply_succ p w ⟨k, by omega⟩ hsucc]
      exact hw ⟨k, by omega⟩

end AutoregressiveDefinitions

/-! ### 2. Characteristic Polynomial Factorization and Unit-Circle Root Dichotomy -/

section CharacteristicPolynomial

/-- The characteristic polynomial $\mu^d - \sum_{\ell=1}^d p_\ell \mu^{d-\ell}$ over `ℂ`
associated with autoregressive coefficients `p : Fin d → ℝ`. -/
noncomputable def arCharPoly {d : ℕ} (p : Fin d → ℝ) : Polynomial ℂ :=
  Polynomial.X ^ d -
    ∑ ℓ : Fin d, Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ))

/-- Definitional equality for `arCharPoly`. -/
theorem arCharPoly_def {d : ℕ} (p : Fin d → ℝ) :
    arCharPoly p =
      Polynomial.X ^ d -
        ∑ ℓ : Fin d, Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ)) := by
  rfl

/-- Evaluation of `arCharPoly p` at `μ : ℂ`. -/
@[simp]
theorem arCharPoly_eval {d : ℕ} (p : Fin d → ℝ) (μ : ℂ) :
    (arCharPoly p).eval μ = μ ^ d - ∑ ℓ : Fin d, (p ℓ : ℂ) * μ ^ (d - 1 - (ℓ : ℕ)) := by
  rw [arCharPoly_def]
  simp [Polynomial.eval_finsetSum]

private lemma degree_arCharPoly_tail_lt {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    (∑ ℓ : Fin d, Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ))).degree <
      (d : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun ℓ _ ↦ ?_
  have hd : 0 < d := NeZero.pos d
  exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))

/-- For `d ≥ 1`, `arCharPoly p` is a monic polynomial. -/
theorem arCharPoly_monic {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    (arCharPoly p).Monic := by
  rw [arCharPoly_def]
  exact Polynomial.monic_X_pow_sub (degree_arCharPoly_tail_lt p)

/-- For `d ≥ 1`, `arCharPoly p` has `natDegree = d`. -/
theorem arCharPoly_natDegree {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    (arCharPoly p).natDegree = d := by
  rw [arCharPoly_def]
  have hdeg := degree_arCharPoly_tail_lt p
  have hnat :
      (∑ ℓ : Fin d, Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ))).natDegree <
        (Polynomial.X ^ d : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hd : 0 < d := NeZero.pos d
    set tail := ∑ ℓ : Fin d, Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ))
    rcases eq_or_ne tail 0 with h0 | hne
    · simpa [h0] using hd
    · rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hdeg
      exact hdeg
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat, Polynomial.natDegree_X_pow]

/-- Characteristic polynomial factorization: for `d ≥ 1` and `p : Fin d → ℝ`, there exist
`μ : Fin d → ℂ` splitting `arCharPoly p` into `d` linear factors. -/
theorem exists_arCharPoly_factorization {d : ℕ} [NeZero d] (p : Fin d → ℝ) :
    ∃ μ : Fin d → ℂ,
      arCharPoly p = ∏ j : Fin d, (Polynomial.X - Polynomial.C (μ j)) ∧
      ∀ z : ℂ,
        (∏ j : Fin d, (z - μ j)) =
          z ^ d - ∑ ℓ : Fin d, (p ℓ : ℂ) * z ^ (d - 1 - (ℓ : ℕ)) := by
  classical
  have hsplit : (arCharPoly p).Splits := IsAlgClosed.splits (arCharPoly p)
  have hcard : (arCharPoly p).roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, arCharPoly_natDegree p]
  let l : List ℂ := (arCharPoly p).roots.toList
  have hl : l.length = d := by simpa [l, Multiset.length_toList] using hcard
  let μ : Fin d → ℂ := fun j ↦ l[j.1]'(by omega)
  have hofFn : List.ofFn μ = l := by
    refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 ↦ by simp [μ]
  have hprod : arCharPoly p = ∏ j : Fin d, (Polynomial.X - Polynomial.C (μ j)) := by
    rw [hsplit.eq_prod_roots_of_monic (arCharPoly_monic p),
      ← Multiset.coe_toList (arCharPoly p).roots]
    change ((l : Multiset ℂ).map fun a ↦ Polynomial.X - Polynomial.C a).prod = _
    calc
      ((l : Multiset ℂ).map fun a ↦ Polynomial.X - Polynomial.C a).prod
          = (l.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by simp
      _ = ((List.ofFn μ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by rw [hofFn]
      _ = (((List.finRange d).map μ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          rw [List.ofFn_eq_map]
      _ = ((List.finRange d).map fun j : Fin d ↦ Polynomial.X - Polynomial.C (μ j)).prod := by
          rw [List.map_map]; rfl
      _ = ∏ j : Fin d, (Polynomial.X - Polynomial.C (μ j)) := (Fin.prod_univ_def _).symm
  refine ⟨μ, hprod, fun z ↦ ?_⟩
  have hev := congr_arg (Polynomial.eval z) hprod
  rw [arCharPoly_eval, Polynomial.eval_prod] at hev
  simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev.symm

/-- Every root `ξ : ℂ` of `arCharPoly p` satisfies `‖ξ‖ ≤ 1` when `arMap p` maps `hypercube d`
into itself. -/
theorem norm_le_one_of_isRoot_arCharPoly {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    {ξ : ℂ} (hroot : (arCharPoly p).IsRoot ξ) :
    ‖ξ‖ ≤ 1 := by
  have hsum : ∑ ℓ : Fin d, |p ℓ| ≤ 1 :=
    (mapsTo_hypercube_arMap_iff_sum_abs_le_one p).mp hmap
  have hev : ξ ^ d = ∑ ℓ : Fin d, (p ℓ : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) :=
    sub_eq_zero.mp (by simpa [arCharPoly_eval] using hroot.eq_zero)
  by_contra hgt
  push Not at hgt
  have hd : 0 < d := NeZero.pos d
  have hnorm_pos : 0 < ‖ξ‖ := zero_lt_one.trans hgt
  have hle : ‖ξ‖ ^ d ≤ ∑ ℓ : Fin d, |p ℓ| * ‖ξ‖ ^ (d - 1 - (ℓ : ℕ)) := by
    calc
      ‖ξ‖ ^ d = ‖ξ ^ d‖ := (norm_pow ξ d).symm
      _ = ‖∑ ℓ : Fin d, (p ℓ : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ))‖ := by rw [hev]
      _ ≤ ∑ ℓ : Fin d, ‖(p ℓ : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ))‖ := norm_sum_le _ _
      _ = ∑ ℓ : Fin d, |p ℓ| * ‖ξ‖ ^ (d - 1 - (ℓ : ℕ)) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hbound : ∑ ℓ : Fin d, |p ℓ| * ‖ξ‖ ^ (d - 1 - (ℓ : ℕ)) ≤ ‖ξ‖ ^ (d - 1) := by
    calc
      ∑ ℓ : Fin d, |p ℓ| * ‖ξ‖ ^ (d - 1 - (ℓ : ℕ))
          ≤ ∑ ℓ : Fin d, |p ℓ| * ‖ξ‖ ^ (d - 1) := Finset.sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt.le (Nat.sub_le _ _)) (abs_nonneg _)
      _ = (∑ ℓ : Fin d, |p ℓ|) * ‖ξ‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ‖ξ‖ ^ (d - 1) := mul_le_mul_of_nonneg_right hsum (pow_nonneg hnorm_pos.le _)
      _ = ‖ξ‖ ^ (d - 1) := one_mul _
  linarith [pow_lt_pow_right₀ hgt (by omega : d - 1 < d)]

private lemma coeff_zpow_and_sum_abs_aux {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    {ξ : ℂ} (hroot : (arCharPoly p).IsRoot ξ) (hnorm : ‖ξ‖ = 1) :
    (∀ ℓ : Fin d, (p ℓ : ℂ) * ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ)) = ((|p ℓ| : ℝ) : ℂ)) ∧
      ∑ ℓ : Fin d, |p ℓ| = 1 := by
  have hd : 0 < d := NeZero.pos d
  have hsum_le : ∑ ℓ : Fin d, |p ℓ| ≤ 1 :=
    (mapsTo_hypercube_arMap_iff_sum_abs_le_one p).mp hmap
  have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hev : ξ ^ d = ∑ ℓ : Fin d, (p ℓ : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) :=
    sub_eq_zero.mp (by simpa [arCharPoly_eval] using hroot.eq_zero)
  let c : Fin d → ℂ := fun ℓ ↦ (p ℓ : ℂ) * ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ))
  have hone : (1 : ℂ) = ∑ ℓ : Fin d, c ℓ := by
    have hmul := congr_arg (fun z : ℂ ↦ z * (ξ ^ d)⁻¹) hev
    rw [mul_inv_cancel₀ (pow_ne_zero d hξ0), Finset.sum_mul] at hmul
    refine hmul.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    dsimp only [c]
    rw [mul_assoc, zpow_neg, zpow_natCast]
    congr 1
    have hpow : ξ ^ d = ξ ^ (d - 1 - (ℓ : ℕ)) * ξ ^ ((ℓ : ℕ) + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hξ0]
  have hcnorm : ∀ ℓ : Fin d, ‖c ℓ‖ = |p ℓ| := fun ℓ ↦ by
    simp [c, hnorm]
  have hre_sum : ∑ ℓ : Fin d, (c ℓ).re = 1 := by
    have h1 := congr_arg Complex.re hone
    rw [Complex.one_re, Complex.re_sum] at h1
    exact h1.symm
  have hre_le : ∀ ℓ : Fin d, (c ℓ).re ≤ |p ℓ| := fun ℓ ↦
    (Complex.re_le_norm (c ℓ)).trans_eq (hcnorm ℓ)
  have hsum_eq : ∑ ℓ : Fin d, |p ℓ| = 1 := le_antisymm hsum_le (by
    calc (1 : ℝ) = ∑ ℓ : Fin d, (c ℓ).re := hre_sum.symm
      _ ≤ ∑ ℓ : Fin d, |p ℓ| := Finset.sum_le_sum fun ℓ _ ↦ hre_le ℓ)
  have hdiff_zero : ∑ ℓ : Fin d, (|p ℓ| - (c ℓ).re) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, hre_sum, sub_self]
  have hre_eq : ∀ ℓ : Fin d, (c ℓ).re = |p ℓ| := fun ℓ ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hre_le k)).mp
      hdiff_zero ℓ (Finset.mem_univ ℓ)
    linarith
  refine ⟨fun ℓ ↦ ?_, hsum_eq⟩
  have hsq : (c ℓ).re ^ 2 + (c ℓ).im ^ 2 = |p ℓ| ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq (c ℓ)
    rw [Complex.normSq_apply, hcnorm ℓ] at h1
    nlinarith
  rw [hre_eq ℓ] at hsq
  have him : (c ℓ).im = 0 := sq_eq_zero_iff.mp (by linarith)
  exact Complex.ext (by rw [hre_eq ℓ, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])

/-- If `arMap p` maps `hypercube d` into itself and `arCharPoly p` has a root on the unit circle,
then `∑ ℓ : Fin d, |p ℓ| = 1`. -/
theorem sum_abs_eq_one_of_isRoot_arCharPoly_of_norm_eq_one {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    {ξ : ℂ} (hroot : (arCharPoly p).IsRoot ξ) (hnorm : ‖ξ‖ = 1) :
    ∑ ℓ : Fin d, |p ℓ| = 1 :=
  (coeff_zpow_and_sum_abs_aux hmap hroot hnorm).2

/-- Unit-circle root alignment: if `arMap p` preserves `hypercube d`, `(arCharPoly p).IsRoot ξ`,
and `‖ξ‖ = 1`, then `(p ℓ : ℂ) * ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ)) = ((|p ℓ| : ℝ) : ℂ)` for every
`ℓ : Fin d`. -/
theorem coeff_mul_zpow_eq_abs_of_isRoot_arCharPoly_of_norm_eq_one {d : ℕ} [NeZero d]
    {p : Fin d → ℝ} (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    {ξ : ℂ} (hroot : (arCharPoly p).IsRoot ξ) (hnorm : ‖ξ‖ = 1) (ℓ : Fin d) :
    (p ℓ : ℂ) * ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ)) = ((|p ℓ| : ℝ) : ℂ) :=
  (coeff_zpow_and_sum_abs_aux hmap hroot hnorm).1 ℓ

/-- Every unit-circle root of `arCharPoly p` under
`Set.MapsTo (arMap p) (hypercube d) (hypercube d)` is simple (`rootMultiplicity = 1`). -/
theorem rootMultiplicity_eq_one_of_isRoot_arCharPoly_of_norm_eq_one {d : ℕ} [NeZero d]
    {p : Fin d → ℝ} (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    {ξ : ℂ} (hroot : (arCharPoly p).IsRoot ξ) (hnorm : ‖ξ‖ = 1) :
    (arCharPoly p).rootMultiplicity ξ = 1 := by
  have hd : 0 < d := NeZero.pos d
  have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have halign := coeff_mul_zpow_eq_abs_of_isRoot_arCharPoly_of_norm_eq_one hmap hroot hnorm
  have hsum_abs := sum_abs_eq_one_of_isRoot_arCharPoly_of_norm_eq_one hmap hroot hnorm
  have hderiv :
      (arCharPoly p).derivative =
        Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1) -
          ∑ ℓ : Fin d,
            Polynomial.C ((p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ)) *
              Polynomial.X ^ (d - 1 - (ℓ : ℕ) - 1) := by
    rw [arCharPoly_def, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp [mul_assoc]
  have hev_deriv :
      (ξ * (arCharPoly p).derivative.eval ξ) * (ξ ^ d)⁻¹ =
        ∑ ℓ : Fin d, ((((ℓ : ℕ) + 1 : ℕ) : ℂ) * ((|p ℓ| : ℝ) : ℂ)) := by
    have hmul1 :
        ξ * (arCharPoly p).derivative.eval ξ =
          (d : ℂ) * ξ ^ d -
            ∑ ℓ : Fin d,
              (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) := by
      rw [hderiv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, mul_sub,
        Finset.mul_sum]
      congr 1
      · calc
          ξ * ((d : ℂ) * ξ ^ (d - 1)) = (d : ℂ) * (ξ ^ (d - 1) * ξ) := by ring
          _ = (d : ℂ) * ξ ^ (d - 1 + 1) := by rw [← pow_succ]
          _ = (d : ℂ) * ξ ^ d := by rw [Nat.sub_add_cancel hd]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rcases Nat.eq_zero_or_pos (d - 1 - (ℓ : ℕ)) with hk0 | hkpos
        · simp [hk0]
        · calc
            ξ * ((p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ) - 1))
                = (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) *
                    (ξ ^ (d - 1 - (ℓ : ℕ) - 1) * ξ) := by ring
            _ = (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) *
                    ξ ^ (d - 1 - (ℓ : ℕ) - 1 + 1) := by rw [← pow_succ]
            _ = (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) := by
                  rw [Nat.sub_add_cancel hkpos]
    rw [hmul1, sub_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hξ0), mul_one, Finset.sum_mul]
    have hd_sum : (d : ℂ) = ∑ ℓ : Fin d, (d : ℂ) * ((|p ℓ| : ℝ) : ℂ) := by
      rw [← Finset.mul_sum]
      have hsum_c : (∑ ℓ : Fin d, ((|p ℓ| : ℝ) : ℂ)) = 1 := by exact_mod_cast hsum_abs
      rw [hsum_c, mul_one]
    have htail_sum :
        ∑ ℓ : Fin d,
            (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) * (ξ ^ d)⁻¹ =
          ∑ ℓ : Fin d, ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ((|p ℓ| : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hpow_eq : ξ ^ (d - 1 - (ℓ : ℕ)) * (ξ ^ d)⁻¹ = ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        have hpow : ξ ^ d = ξ ^ (d - 1 - (ℓ : ℕ)) * ξ ^ ((ℓ : ℕ) + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hξ0]
      calc
        (p ℓ : ℂ) * ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ξ ^ (d - 1 - (ℓ : ℕ)) * (ξ ^ d)⁻¹
            = ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) *
                ((p ℓ : ℂ) * (ξ ^ (d - 1 - (ℓ : ℕ)) * (ξ ^ d)⁻¹)) := by ring
        _ = ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ((p ℓ : ℂ) * ξ ^ (-(((ℓ : ℕ) + 1 : ℕ) : ℤ))) := by
              rw [hpow_eq]
        _ = ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) * ((|p ℓ| : ℝ) : ℂ) := by rw [halign ℓ]
    rw [hd_sum, htail_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hcast : (d : ℂ) = ((d - 1 - (ℓ : ℕ) : ℕ) : ℂ) + (((ℓ : ℕ) + 1 : ℕ) : ℂ) := by
      exact_mod_cast (show d = (d - 1 - (ℓ : ℕ)) + ((ℓ : ℕ) + 1) by omega)
    rw [← sub_mul]
    congr 1
    linear_combination hcast
  have hreal_pos : 0 < ∑ ℓ : Fin d, ((ℓ : ℕ) + 1 : ℝ) * |p ℓ| := by
    have hle : ∑ ℓ : Fin d, |p ℓ| ≤ ∑ ℓ : Fin d, ((ℓ : ℕ) + 1 : ℝ) * |p ℓ| := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have h1 : (1 : ℝ) ≤ ((ℓ : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (ℓ : ℕ)
      simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (p ℓ))
    linarith [hsum_abs]
  have hderiv_ne : (arCharPoly p).derivative.eval ξ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hev_deriv
    have hcast :
        (((∑ ℓ : Fin d, ((ℓ : ℕ) + 1 : ℝ) * |p ℓ|) : ℝ) : ℂ) = 0 := by
      have h0 : ∑ ℓ : Fin d, ((((ℓ : ℕ) + 1 : ℕ) : ℂ) * ((|p ℓ| : ℝ) : ℂ)) = 0 :=
        hev_deriv.symm
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one] using h0
    linarith [Complex.ofReal_injective hcast]
  have hne0 : arCharPoly p ≠ 0 := (arCharPoly_monic p).ne_zero
  have hpos : 0 < (arCharPoly p).rootMultiplicity ξ :=
    (Polynomial.rootMultiplicity_pos hne0).mpr hroot
  have hnot_gt : ¬ 1 < (arCharPoly p).rootMultiplicity ξ := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hne0]
    exact fun hboth ↦ hderiv_ne hboth.2.eq_zero
  omega

end CharacteristicPolynomial

/-! ### 3. Explicit Representation, Decomposition, and Asymptotic Almost Periodicity -/

section RepresentationAndTheorem3

private noncomputable def seqShift : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma seqShift_apply (f : ℕ → ℂ) (n : ℕ) : seqShift f n = f (n + 1) := by
  rfl

private lemma seqShift_pow_apply (k : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (seqShift ^ k) f n = f (n + k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, seqShift_apply, add_assoc]

private lemma aeval_seqShift_arCharPoly_eq_zero {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    Polynomial.aeval seqShift (arCharPoly p)
      (fun n : ℕ ↦ (arExtendedSeries p y₀ ((n : ℤ) - (d : ℤ) + 1) : ℂ)) = 0 := by
  ext n
  rw [arCharPoly_def, map_sub, map_pow, Polynomial.aeval_X, map_sum]
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    Pi.zero_apply]
  have hhead : (seqShift ^ d)
      (fun k : ℕ ↦ (arExtendedSeries p y₀ ((k : ℤ) - (d : ℤ) + 1) : ℂ)) n =
      (arExtendedSeries p y₀ ((n : ℤ) + 1) : ℂ) := by
    rw [seqShift_pow_apply]
    congr 2; push_cast; ring
  have htail : ∀ ℓ : Fin d,
      (Polynomial.aeval seqShift
        (Polynomial.C (p ℓ : ℂ) * Polynomial.X ^ (d - 1 - (ℓ : ℕ))))
        (fun k : ℕ ↦ (arExtendedSeries p y₀ ((k : ℤ) - (d : ℤ) + 1) : ℂ)) n =
      (p ℓ : ℂ) * (arExtendedSeries p y₀ (((n : ℤ) + 1) - ((ℓ : ℕ) + 1 : ℤ)) : ℂ) := by
    intro ℓ
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, seqShift_pow_apply]
    congr 3
    have hd : 0 < d := NeZero.pos d
    have hle : (ℓ : ℕ) + 1 ≤ d := ℓ.isLt
    rw [Nat.cast_add, Int.ofNat_sub (by omega), Int.ofNat_sub hd]
    push_cast
    ring
  rw [hhead, Finset.sum_congr rfl fun ℓ _ ↦ htail ℓ]
  have hrec := arExtendedSeries_rec p y₀ (t := (n : ℤ) + 1) (by omega)
  exact sub_eq_zero.mpr (by exact_mod_cast hrec)

private lemma primary_decomp_seqShift (s : Finset ℂ) (m : ℂ → ℕ) (f : ℕ → ℂ)
    (hf : Polynomial.aeval seqShift
      (∏ ξ ∈ s, (Polynomial.X - Polynomial.C ξ) ^ (m ξ)) f = 0) :
    ∃ g : ℂ → ℕ → ℂ,
      (∀ n : ℕ, f n = ∑ ξ ∈ s, g ξ n) ∧
      ∀ ξ ∈ s, Polynomial.aeval seqShift ((Polynomial.X - Polynomial.C ξ) ^ (m ξ)) (g ξ) = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.prod_empty, map_one, one_apply_eq_self] at hf
    exact ⟨fun _ _ ↦ 0, fun n ↦ by simp [hf], fun ξ hξ ↦ by simp at hξ⟩
  | @insert a s ha ih =>
    let P₁ : Polynomial ℂ := (Polynomial.X - Polynomial.C a) ^ (m a)
    let P₂ : Polynomial ℂ := ∏ ξ ∈ s, (Polynomial.X - Polynomial.C ξ) ^ (m ξ)
    rw [Finset.prod_insert ha] at hf
    have hcop : IsCoprime P₁ P₂ := IsCoprime.prod_right fun ξ hξ ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem hξ ha).symm).isUnit).pow
    obtain ⟨U₁, U₂, hbez⟩ := hcop
    let f₁ : ℕ → ℂ := Polynomial.aeval seqShift (U₂ * P₂) f
    let f₂ : ℕ → ℂ := Polynomial.aeval seqShift (U₁ * P₁) f
    have hf_split : f = f₁ + f₂ := by
      have h1 := congr_arg (fun Q : Polynomial ℂ ↦ Polynomial.aeval seqShift Q f) hbez
      rw [map_add, map_one, one_apply_eq_self, LinearMap.add_apply] at h1
      exact add_comm f₂ f₁ ▸ h1.symm
    have hf₁_ann : Polynomial.aeval seqShift P₁ f₁ = 0 := by
      dsimp only [f₁]
      rw [← mul_apply_eq_comp (f := Polynomial.aeval seqShift P₁), ← map_mul,
        show P₁ * (U₂ * P₂) = U₂ * (P₁ * P₂) by ring, map_mul, mul_apply_eq_comp,
        hf, map_zero]
    have hf₂_ann : Polynomial.aeval seqShift P₂ f₂ = 0 := by
      dsimp only [f₂]
      rw [← mul_apply_eq_comp (f := Polynomial.aeval seqShift P₂), ← map_mul,
        show P₂ * (U₁ * P₁) = U₁ * (P₁ * P₂) by ring, map_mul, mul_apply_eq_comp,
        hf, map_zero]
    obtain ⟨g', hg'_sum, hg'_ann⟩ := ih f₂ hf₂_ann
    refine ⟨fun ξ ↦ if ξ = a then f₁ else g' ξ, ?_, ?_⟩
    · intro n
      rw [hf_split, Pi.add_apply, Finset.sum_insert ha]
      dsimp only
      rw [ite_eq_left rfl, hg'_sum n]
      congr 1
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      rw [ite_eq_right (ne_of_mem_of_not_mem hξ ha)]
    · intro ξ hξ
      rcases Finset.mem_insert.mp hξ with rfl | hξs
      · dsimp only; rw [ite_eq_left rfl]; exact hf₁_ann
      · dsimp only; rw [ite_eq_right (ne_of_mem_of_not_mem hξs ha)]; exact hg'_ann ξ hξs

private noncomputable def seqDiff : Module.End ℂ (ℕ → ℂ) :=
  seqShift - 1

private lemma seqDiff_apply (v : ℕ → ℂ) (n : ℕ) : seqDiff v n = v (n + 1) - v n := by
  rfl

private noncomputable def scalePow (ξ : ℂ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ξ ^ n * v n

private lemma scalePow_shift_pow (k : ℕ) (ξ : ℂ) (v : ℕ → ℂ) (n : ℕ) :
    ((seqShift - algebraMap ℂ (Module.End ℂ (ℕ → ℂ)) ξ) ^ k) (scalePow ξ v) n =
      ξ ^ (n + k) * (seqDiff ^ k) v n := by
  induction k generalizing v with
  | zero => simp [scalePow]
  | succ k ih =>
    have hstep :
        (seqShift - algebraMap ℂ (Module.End ℂ (ℕ → ℂ)) ξ) (scalePow ξ v) =
          ξ • scalePow ξ (seqDiff v) := by
      ext m
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, seqShift_apply, scalePow, seqDiff_apply]
      rw [pow_succ']
      ring
    rw [pow_succ, mul_apply_eq_comp, hstep, map_smul, Pi.smul_apply,
      smul_eq_mul, ih, pow_succ, mul_apply_eq_comp]
    have hpow : ξ * ξ ^ (n + k) = ξ ^ (n + (k + 1)) := by
      rw [← pow_succ', add_assoc]
    rw [← mul_assoc, hpow]

private noncomputable def binomPoly (k : ℕ) : Polynomial ℂ :=
  (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℂ))) *
    Polynomial.C ((Nat.factorial k : ℂ)⁻¹)

private lemma natDegree_binomPoly_le (k : ℕ) : (binomPoly k).natDegree ≤ k := by
  have hdeg : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (i : ℂ))).natDegree ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_X_sub_C]; exact Nat.add_le_add_right ih 1)
  rw [binomPoly]
  exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, add_zero]; exact hdeg k)

private lemma prod_sub_natCast_eq_descFactorial (n k : ℕ) :
    (∏ i ∈ Finset.range k, ((n : ℂ) - (i : ℂ))) = (Nat.descFactorial n k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    rcases le_or_gt k n with hkn | hnk
    · have hcast : (n : ℂ) = ((n - k : ℕ) : ℂ) + (k : ℂ) := by
        exact_mod_cast (Nat.sub_add_cancel hkn).symm
      rw [show ((n : ℂ) - (k : ℂ)) = ((n - k : ℕ) : ℂ) by linear_combination hcast,
        Nat.descFactorial_succ, mul_comm (n - k)]
      push_cast; rfl
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnk,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hnk)]
      simp

private lemma binomPoly_eval_natCast (k n : ℕ) :
    (binomPoly k).eval (n : ℂ) = (Nat.choose n k : ℂ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_sub_natCast_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hk0]

private lemma seq_eq_sum_choose_of_seqDiff_pow_eq_zero (m : ℕ) (v : ℕ → ℂ)
    (hv : (seqDiff ^ m) v = 0) (n : ℕ) :
    v n = ∑ k ∈ Finset.range m, ((seqDiff ^ k) v 0) * (Nat.choose n k : ℂ) := by
  induction m generalizing v n with
  | zero => rw [pow_zero, one_apply_eq_self] at hv; simp [hv]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at hv
    have ih_w := ih (seqDiff v) hv
    let u : ℕ → ℂ := fun t ↦
      v 0 + ∑ k ∈ Finset.range m, ((seqDiff ^ (k + 1)) v 0) * (Nat.choose t (k + 1) : ℂ)
    have huv : ∀ t : ℕ, v t = u t := by
      intro t
      induction t with
      | zero => simp [u]
      | succ t iht =>
        have hstep_u : u (t + 1) - u t = seqDiff v t := by
          dsimp only [u]
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have hterm : ∀ k ∈ Finset.range m,
              ((seqDiff ^ (k + 1)) v 0) * (Nat.choose (t + 1) (k + 1) : ℂ) -
                ((seqDiff ^ (k + 1)) v 0) * (Nat.choose t (k + 1) : ℂ) =
                ((seqDiff ^ k) (seqDiff v) 0) * (Nat.choose t k : ℂ) := by
            intro k _
            have hc : (Nat.choose (t + 1) (k + 1) : ℂ) =
                (Nat.choose t k : ℂ) + (Nat.choose t (k + 1) : ℂ) := by
              exact_mod_cast Nat.choose_succ_succ t k
            rw [pow_succ, mul_apply_eq_comp]
            linear_combination ((seqDiff ^ k) (seqDiff v) 0) * hc
          rw [Finset.sum_congr rfl hterm, ← ih_w t]
        have hstep_v : v (t + 1) - v t = seqDiff v t := rfl
        linear_combination iht + hstep_v - hstep_u
    rw [huv n, Finset.sum_range_succ']
    dsimp only [u]
    simp [add_comm]

private lemma exists_poly_coeff_eq_zero_of_ann_pow (ξ : ℂ) (hξ : ξ ≠ 0) (m : ℕ) (g : ℕ → ℂ)
    (hg : Polynomial.aeval seqShift ((Polynomial.X - Polynomial.C ξ) ^ m) g = 0) :
    ∃ Q : Polynomial ℂ, (∀ r ≥ m, Q.coeff r = 0) ∧ ∀ n : ℕ, g n = Q.eval (n : ℂ) * ξ ^ n := by
  let v : ℕ → ℂ := fun n ↦ (ξ ^ n)⁻¹ * g n
  have hgv : g = scalePow ξ v := by ext n; simp [scalePow, v, hξ]
  have hdiff : (seqDiff ^ m) v = 0 := by
    ext n
    have hn : ((seqShift - algebraMap ℂ (Module.End ℂ (ℕ → ℂ)) ξ) ^ m) (scalePow ξ v) n = 0 := by
      have h1 : Polynomial.aeval seqShift ((Polynomial.X - Polynomial.C ξ) ^ m) =
          (seqShift - algebraMap ℂ (Module.End ℂ (ℕ → ℂ)) ξ) ^ m := by
        simp [Polynomial.aeval_C]
      rw [← h1, ← hgv, hg]; rfl
    rw [scalePow_shift_pow] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero (n + m) hξ)
  let Q : Polynomial ℂ :=
    ∑ k ∈ Finset.range m, Polynomial.C ((seqDiff ^ k) v 0) * binomPoly k
  refine ⟨Q, ?_, ?_⟩
  · intro r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hdeg : (Polynomial.C ((seqDiff ^ k) v 0) * binomPoly k).natDegree < r := by
      calc
        (Polynomial.C ((seqDiff ^ k) v 0) * binomPoly k).natDegree
            ≤ (Polynomial.C ((seqDiff ^ k) v 0)).natDegree + (binomPoly k).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ k := by
              rw [Polynomial.natDegree_C, zero_add]
              exact natDegree_binomPoly_le k
        _ < r := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  · intro n
    have hvn := seq_eq_sum_choose_of_seqDiff_pow_eq_zero m v hdiff n
    have hQ : Q.eval (n : ℂ) = v n := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_natCast]
      exact hvn.symm
    rw [hQ]
    dsimp only [v]
    field_simp [hξ]

private lemma eq_zero_of_ann_X_pow (m : ℕ) (g : ℕ → ℂ)
    (hg : Polynomial.aeval seqShift ((Polynomial.X : Polynomial ℂ) ^ m) g = 0)
    {n : ℕ} (hn : m ≤ n) :
    g n = 0 := by
  have h1 : (seqShift ^ m) g = 0 := by simpa [map_pow, Polynomial.aeval_X] using hg
  have h2 := congr_fun h1 (n - m)
  rw [seqShift_pow_apply, Nat.sub_add_cancel hn] at h2
  exact h2

private lemma poly_eval_eq_sum_range_of_coeff_eq_zero (Q : Polynomial ℂ) (m : ℕ)
    (hQ : ∀ r ≥ m, Q.coeff r = 0) (z : ℂ) :
    Q.eval z = ∑ r ∈ Finset.range m, Q.coeff r * z ^ r := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · have hdeg : Q.natDegree < m := by
      by_contra hle; push Not at hle
      exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp (hQ Q.natDegree hle))
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hdeg)) fun r _ hr ↦ ?_
    have hdeg_lt : Q.natDegree < r := by
      by_contra hle; exact hr (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, zero_mul]

/-- Explicit representation for the extended scalar AR series: for `d ≥ 1`, `arMap p` preserving
`hypercube d`, and any initial state `y₀ : EuclideanSpace ℝ (Fin d)`, there exist roots
`μ : Fin d → ℂ`, exponents `k : Fin d → ℕ`, and coefficients `a : Fin d → ℂ` such that
`arCharPoly p = ∏ j : Fin d, (Polynomial.X - Polynomial.C (μ j))`, every `(μ j, k j)` satisfies
`(‖μ j‖ = 1 ∧ k j = 0) ∨ ‖μ j‖ < 1`, and for all `t ≥ 1`,
`(arExtendedSeries p y₀ (t : ℤ) : ℂ) = ∑ j : Fin d, a j * (t : ℂ) ^ (k j) * (μ j) ^ t`. -/
theorem exists_arExtendedSeries_representation {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (μ : Fin d → ℂ) (k : Fin d → ℕ) (a : Fin d → ℂ),
      arCharPoly p = ∏ j : Fin d, (Polynomial.X - Polynomial.C (μ j)) ∧
      (∀ j : Fin d, (‖μ j‖ = 1 ∧ k j = 0) ∨ ‖μ j‖ < 1) ∧
      ∀ t : ℕ, 1 ≤ t →
        (arExtendedSeries p y₀ (t : ℤ) : ℂ) =
          ∑ j : Fin d, a j * (t : ℂ) ^ (k j) * (μ j) ^ t := by
  classical
  have hd : 0 < d := NeZero.pos d
  let s : Finset ℂ := (arCharPoly p).roots.toFinset
  let m : ℂ → ℕ := fun ξ ↦ (arCharPoly p).rootMultiplicity ξ
  have hsplit : (arCharPoly p).Splits := IsAlgClosed.splits (arCharPoly p)
  have har_prod : arCharPoly p = ∏ ξ ∈ s, (Polynomial.X - Polynomial.C ξ) ^ (m ξ) := by
    rw [hsplit.eq_prod_roots_of_monic (arCharPoly_monic p),
      Polynomial.prod_multiset_root_eq_finset_root]
  let zC : ℕ → ℂ := fun n ↦ (arExtendedSeries p y₀ ((n : ℤ) - (d : ℤ) + 1) : ℂ)
  have hzC_ann : Polynomial.aeval seqShift (∏ ξ ∈ s, (Polynomial.X - Polynomial.C ξ) ^ (m ξ))
      zC = 0 := by
    rw [← har_prod]
    exact aeval_seqShift_arCharPoly_eq_zero p y₀
  obtain ⟨g, hg_sum, hg_ann⟩ := primary_decomp_seqShift s m zC hzC_ann
  have hm_le_d : ∀ ξ : ℂ, m ξ ≤ d := by
    intro ξ
    calc
      m ξ = (arCharPoly p).roots.count ξ := (Polynomial.count_roots (arCharPoly p)).symm
      _ ≤ (arCharPoly p).roots.card := Multiset.count_le_card _ _
      _ = (arCharPoly p).natDegree := hsplit.natDegree_eq_card_roots.symm
      _ = d := arCharPoly_natDegree p
  have hterm_rep : ∀ ξ : ℂ, ξ ∈ s →
      ∃ c : Fin (m ξ) → ℂ, ∀ t : ℕ, 1 ≤ t →
        g ξ (t + d - 1) = ∑ r : Fin (m ξ), c r * (t : ℂ) ^ (r : ℕ) * ξ ^ t := by
    intro ξ hξ
    by_cases hξ0 : ξ = 0
    · refine ⟨0, fun t ht ↦ ?_⟩
      have hge : m ξ ≤ t + d - 1 := by have := hm_le_d ξ; omega
      have hann0 :
          Polynomial.aeval seqShift ((Polynomial.X : Polynomial ℂ) ^ (m ξ)) (g ξ) = 0 := by
        simpa [hξ0] using hg_ann ξ hξ
      have hg0 := eq_zero_of_ann_X_pow (m ξ) (g ξ) hann0 hge
      subst hξ0
      simp [hg0]
    · obtain ⟨Q, hQ_deg, hQ_eval⟩ :=
        exists_poly_coeff_eq_zero_of_ann_pow ξ hξ0 (m ξ) (g ξ) (hg_ann ξ hξ)
      let Q' : Polynomial ℂ :=
        Polynomial.C (ξ ^ (d - 1)) * Q.comp (Polynomial.X + Polynomial.C ((d - 1 : ℕ) : ℂ))
      have hQ'_deg : ∀ r ≥ m ξ, Q'.coeff r = 0 := by
        intro r hr
        rcases eq_or_ne Q 0 with rfl | hQ0
        · simp [Q']
        · have hQ_nat : Q.natDegree < m ξ := by
            by_contra hle; push Not at hle
            exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp (hQ_deg Q.natDegree hle))
          have hQ'_nat : Q'.natDegree < r := by
            calc
              Q'.natDegree
                  ≤ (Polynomial.C (ξ ^ (d - 1))).natDegree +
                      (Q.comp (Polynomial.X + Polynomial.C ((d - 1 : ℕ) : ℂ))).natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ Q.natDegree * (Polynomial.X + Polynomial.C ((d - 1 : ℕ) : ℂ)).natDegree := by
                    rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_comp_le
              _ ≤ Q.natDegree * 1 := Nat.mul_le_mul_left _ (by
                    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X])
              _ < r := by omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hQ'_nat
      refine ⟨fun r ↦ Q'.coeff r, fun t ht ↦ ?_⟩
      rw [show t + d - 1 = t + (d - 1) by omega, hQ_eval (t + (d - 1))]
      have hpow_shift : ξ ^ (t + (d - 1)) = ξ ^ (d - 1) * ξ ^ t := by rw [pow_add, mul_comm]
      have heval_shift :
          Q.eval ((t + (d - 1) : ℕ) : ℂ) * ξ ^ (t + (d - 1)) = Q'.eval (t : ℂ) * ξ ^ t := by
        dsimp only [Q']
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, hpow_shift]
        ring
      rw [heval_shift, poly_eval_eq_sum_range_of_coeff_eq_zero Q' (m ξ) hQ'_deg (t : ℂ),
        Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  choose c hc using hterm_rep
  have hcard_sum : Fintype.card (Σ ξ : s, Fin (m ξ.1)) = d := by
    rw [Fintype.card_sigma, Finset.univ_eq_attach]
    simp only [Fintype.card_fin]
    have hsum_attach : (∑ ξ ∈ s.attach, m ξ.1) = ∑ ξ ∈ s, m ξ := by
      simpa using Finset.sum_attach s (fun ξ ↦ m ξ)
    rw [hsum_attach]
    calc
      ∑ ξ ∈ s, m ξ = ∑ ξ ∈ (arCharPoly p).roots.toFinset, (arCharPoly p).roots.count ξ :=
          Finset.sum_congr rfl fun ξ _ ↦ (Polynomial.count_roots (arCharPoly p)).symm
      _ = (arCharPoly p).roots.card := by
          simpa using (Finset.sum_multiset_map_count (arCharPoly p).roots (fun _ ↦ (1 : ℕ))).symm
      _ = (arCharPoly p).natDegree := hsplit.natDegree_eq_card_roots.symm
      _ = d := arCharPoly_natDegree p
  let e : (Σ ξ : s, Fin (m ξ.1)) ≃ Fin d := Fintype.equivFinOfCardEq hcard_sum
  let μ : Fin d → ℂ := fun j ↦ (e.symm j).1.1
  let k : Fin d → ℕ := fun j ↦ ((e.symm j).2 : ℕ)
  let a : Fin d → ℂ := fun j ↦ c (e.symm j).1.1 (e.symm j).1.2 (e.symm j).2
  refine ⟨μ, k, a, ?_, ?_, ?_⟩
  · rw [har_prod, ← Fintype.prod_equiv e
        (fun idx : Σ ξ : s, Fin (m ξ.1) ↦ Polynomial.X - Polynomial.C idx.1.1)
        (fun j : Fin d ↦ Polynomial.X - Polynomial.C (μ j))
        (fun idx ↦ by simp [μ]),
      Fintype.prod_sigma, Finset.univ_eq_attach]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_attach s (fun ξ ↦ (Polynomial.X - Polynomial.C ξ) ^ (m ξ))).symm
  · intro j
    have hmem : μ j ∈ (arCharPoly p).roots := Multiset.mem_toFinset.mp (e.symm j).1.2
    have hroot : (arCharPoly p).IsRoot (μ j) :=
      (Polynomial.mem_roots (arCharPoly_monic p).ne_zero).mp hmem
    rcases eq_or_lt_of_le (norm_le_one_of_isRoot_arCharPoly hmap hroot) with h1 | hlt
    · left
      refine ⟨h1, ?_⟩
      have hm1 : m (μ j) = 1 :=
        rootMultiplicity_eq_one_of_isRoot_arCharPoly_of_norm_eq_one hmap hroot h1
      have hk_lt : k j < m (μ j) := (e.symm j).2.isLt
      omega
    · exact Or.inr hlt
  · intro t ht
    have hzC_t : (arExtendedSeries p y₀ (t : ℤ) : ℂ) = zC (t + d - 1) := by
      dsimp only [zC]
      rw [show ((t + d - 1 : ℕ) : ℤ) - (d : ℤ) + 1 = (t : ℤ) by omega]
    rw [hzC_t, hg_sum (t + d - 1)]
    rw [← Fintype.sum_equiv e
        (fun idx : Σ ξ : s, Fin (m ξ.1) ↦
          c idx.1.1 idx.1.2 idx.2 * (t : ℂ) ^ (idx.2 : ℕ) * idx.1.1 ^ t)
        (fun j : Fin d ↦ a j * (t : ℂ) ^ (k j) * (μ j) ^ t)
        (fun idx ↦ (congr_arg
          (fun q : Σ ξ : s, Fin (m ξ.1) ↦
            c q.1.1 q.1.2 q.2 * (t : ℂ) ^ (q.2 : ℕ) * q.1.1 ^ t)
          (e.symm_apply_apply idx)).symm),
      Fintype.sum_sigma, Finset.univ_eq_attach]
    have hsum_att :
        ∑ ξ ∈ s.attach, ∑ r : Fin (m ξ.val),
            c ξ.val ξ.property r * (t : ℂ) ^ (r : ℕ) * ξ.val ^ t =
          ∑ ξ ∈ s.attach, g ξ.val (t + d - 1) :=
      Finset.sum_congr rfl fun ξ _ ↦ (hc ξ.val ξ.property t ht).symm
    rw [hsum_att]
    exact (Finset.sum_attach s (fun ξ ↦ g ξ (t + d - 1))).symm

/-- Asymptotic decomposition $z(t) = ap(t) + R(t)$ for the extended scalar AR series: when
`arMap p` preserves `hypercube d`, there exist an almost periodic function `ap : ℝ → ℝ` and a
decaying remainder `R : ℕ → ℝ` with `R t → 0` as `t → ∞` such that
`arExtendedSeries p y₀ (t : ℤ) = ap (t : ℝ) + R t` for all `t : ℕ`. -/
theorem exists_almostPeriodic_decomposition_arExtendedSeries {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (ap : ℝ → ℝ) (R : ℕ → ℝ),
      IsAlmostPeriodic ap ∧
      Filter.Tendsto R Filter.atTop (nhds 0) ∧
      ∀ t : ℕ, arExtendedSeries p y₀ (t : ℤ) = ap (t : ℝ) + R t := by
  classical
  obtain ⟨μ, k, a, _, hnorm_dichotomy, hrep⟩ :=
    exists_arExtendedSeries_representation hmap y₀
  let c : Fin d → ℂ := fun j ↦ if ‖μ j‖ = 1 then a j else 0
  let lam : Fin d → ℝ := fun j ↦ Complex.arg (μ j)
  let ap : ℝ → ℝ := fun x ↦ (trigPolyEval c lam x).re
  let R : ℕ → ℝ := fun t ↦ arExtendedSeries p y₀ (t : ℤ) - ap (t : ℝ)
  refine ⟨ap, R, isAlmostPeriodic_re_trigPolyEval c lam, ?_, fun t ↦ by dsimp only [R]; ring⟩
  have hdiff_eq : ∀ᶠ t : ℕ in Filter.atTop,
      R t = (∑ j : Fin d, if ‖μ j‖ = 1 then 0 else a j * (t : ℂ) ^ (k j) * (μ j) ^ t).re := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    dsimp only [R, ap]
    have hz_re : arExtendedSeries p y₀ (t : ℤ) = (arExtendedSeries p y₀ (t : ℤ) : ℂ).re := rfl
    rw [hz_re, hrep t ht, trigPolyEval_def, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : ‖μ j‖ = 1
    · have hk0 : k j = 0 := by
        rcases hnorm_dichotomy j with ⟨_, hk0⟩ | hlt
        · exact hk0
        · exact False.elim (hlt.ne hj)
      have hexp1 : Complex.exp (Complex.I * (lam j : ℂ)) = μ j := by
        have hpol := Complex.norm_mul_exp_arg_mul_I (μ j)
        rw [hj, Complex.ofReal_one, one_mul] at hpol
        simpa [lam, mul_comm] using hpol
      have hexp_t : Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) = (μ j) ^ t := by
        rw [show Complex.I * (lam j : ℂ) * (t : ℂ) = (t : ℂ) * (Complex.I * (lam j : ℂ)) by ring,
          Complex.exp_nat_mul, hexp1]
      simp [c, hj, hk0, hexp_t]
    · simp [c, hj]
  have hsum_tend : Filter.Tendsto
      (fun t : ℕ ↦ ∑ j : Fin d, if ‖μ j‖ = 1 then (0 : ℂ) else a j * (t : ℂ) ^ (k j) * (μ j) ^ t)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℂ) = ∑ _j : Fin d, (0 : ℂ) by simp]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hj : ‖μ j‖ = 1
    · simp [hj]
    · simp only [ite_eq_right hj]
      have hlt : ‖μ j‖ < 1 := by
        rcases hnorm_dichotomy j with ⟨h1, _⟩ | hlt
        · exact False.elim (hj h1)
        · exact hlt
      have hreal_tend :
          Filter.Tendsto (fun t : ℕ ↦ ‖a j‖ * ((t : ℝ) ^ (k j) * ‖μ j‖ ^ t))
            Filter.atTop (nhds 0) := by
        simpa using
          (tendsto_pow_const_mul_const_pow_of_lt_one (k j) (norm_nonneg (μ j)) hlt).const_mul ‖a j‖
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hreal_tend.congr fun t ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_pow, mul_assoc]
  have hre_tend := (Complex.continuous_re.tendsto 0).comp hsum_tend
  simpa only [Function.comp_def, Complex.zero_re] using
    hre_tend.congr' (hdiff_eq.mono fun _ h ↦ h.symm)

private lemma tendsto_euclideanSpace_zero_of_coord {d : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i : Fin d, Filter.Tendsto (fun t : ℕ ↦ u t i) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hpi : Filter.Tendsto (fun t i ↦ u t i) Filter.atTop (nhds 0) := tendsto_pi_nhds.mpr hu
  have hcomp := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto 0).comp hpi
  rw [map_zero] at hcomp
  exact hcomp.congr fun t ↦ by ext i; rfl

private lemma exists_almostPeriodicVec_tendsto_of_arMap {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hmap : Set.MapsTo (arMap p) (hypercube d) (hypercube d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      Filter.Tendsto (fun t : ℕ ↦ compositeOrbit (arMap p) y₀ t - ap (t : ℝ))
        Filter.atTop (nhds 0) := by
  obtain ⟨ap_z, R, hap_z, hR, hdecomp⟩ :=
    exists_almostPeriodic_decomposition_arExtendedSeries hmap y₀
  let ap : ℝ → EuclideanSpace ℝ (Fin d) := fun x ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i : Fin d ↦ ap_z (x - (i : ℕ))
  have hap : IsAlmostPeriodicVec ap := by
    rw [isAlmostPeriodicVec_iff]
    intro i
    exact hap_z.comp_sub_right (i : ℝ)
  refine ⟨ap, hap, tendsto_euclideanSpace_zero_of_coord fun i ↦ ?_⟩
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      (compositeOrbit (arMap p) y₀ t - ap (t : ℝ)) i = R (t - (i : ℕ)) := by
    refine Filter.eventually_atTop.mpr ⟨d, fun t ht ↦ ?_⟩
    have hit : (i : ℕ) ≤ t := le_trans i.isLt.le ht
    have hcast_z : ((t : ℤ) - (i : ℕ)) = ((t - (i : ℕ) : ℕ) : ℤ) := by omega
    have hcast_r : ((t : ℝ) - ((i : ℕ) : ℝ)) = ((t - (i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hit]
    rw [PiLp.sub_apply, compositeOrbit_arMap_eq_arExtendedSeries, hcast_z, hdecomp (t - (i : ℕ))]
    change ap_z ((t - (i : ℕ) : ℕ) : ℝ) + R (t - (i : ℕ)) - ap_z ((t : ℝ) - ((i : ℕ) : ℝ)) =
      R (t - (i : ℕ))
    rw [hcast_r]
    ring
  have hsub_tend : Filter.Tendsto (fun t : ℕ ↦ t - (i : ℕ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + (i : ℕ), fun t ht ↦ by omega⟩
  exact (hR.comp hsub_tend).congr' (hev.mono fun _ h ↦ h.symm)

private lemma compositeOrbit_eq_of_eqOn {d : ℕ}
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : Set.EqOn Φ Ψ (hypercube d))
    (hmap : Set.MapsTo Φ (hypercube d) (hypercube d))
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d) (t : ℕ) :
    compositeOrbit Φ y₀ t = compositeOrbit Ψ y₀ t := by
  induction t with
  | zero => rw [compositeOrbit_zero, compositeOrbit_zero]
  | succ t ih =>
    rw [compositeOrbit_succ, compositeOrbit_succ, ← ih]
    exact hEq (compositeOrbit_mem_hypercube hmap hy₀ t)

/-- Asymptotic almost periodicity for autoregressive models: for any `d ≥ 1`, any autoregressive
model `Φ : [-1, 1]^d → [-1, 1]^d`, and any initial state `y₀ ∈ hypercube d`, there exists a unique
discrete almost periodic orbit `ap : ℕ → EuclideanSpace ℝ (Fin d)` such that
`compositeOrbit Φ y₀ t - ap t → 0` as `t → ∞`. -/
theorem existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel
    {d : ℕ} [NeZero d]
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAR : IsAutoregressiveModel Φ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d) :
    ∃! ap : ℕ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicOrbit ap ∧
        Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap t) Filter.atTop (nhds 0) := by
  obtain ⟨p, hEq, hmap⟩ := isAutoregressiveModel_iff.mp hAR
  have hmap_ar : Set.MapsTo (arMap p) (hypercube d) (hypercube d) := fun w hw ↦ by
    rw [← hEq hw]
    exact hmap hw
  obtain ⟨f, hf, htend_ar⟩ := exists_almostPeriodicVec_tendsto_of_arMap hmap_ar y₀
  have horbit_eq : ∀ t : ℕ, compositeOrbit Φ y₀ t = compositeOrbit (arMap p) y₀ t :=
    compositeOrbit_eq_of_eqOn hEq hmap hy₀
  have htend : Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - f (t : ℝ))
      Filter.atTop (nhds 0) :=
    htend_ar.congr fun t ↦ by rw [horbit_eq t]
  refine ⟨fun t : ℕ ↦ f (t : ℝ), ⟨hf.isAlmostPeriodicOrbit, htend⟩, ?_⟩
  rintro ap' ⟨hap', htend'⟩
  exact eq_of_isAlmostPeriodicOrbit_of_tendsto hap' hf.isAlmostPeriodicOrbit htend' htend

/-- Continuous almost-periodic function formulation for autoregressive models: for any
autoregressive model `Φ` on `hypercube d` (`d ≥ 1`) and `y₀ ∈ hypercube d`, there exists a
vector-valued Bohr almost periodic function `ap : ℝ → EuclideanSpace ℝ (Fin d)` such that
`compositeOrbit Φ y₀ t - ap (t : ℝ) → 0`, and any other vector-valued Bohr almost periodic
function with this asymptotic property agrees with `ap` at every `t : ℕ`. -/
theorem exists_almostPeriodicVec_tendsto_of_isAutoregressiveModel
    {d : ℕ} [NeZero d]
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAR : IsAutoregressiveModel Φ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ hypercube d) :
    ∃ ap : ℝ → EuclideanSpace ℝ (Fin d),
      IsAlmostPeriodicVec ap ∧
      Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap (t : ℝ))
        Filter.atTop (nhds 0) ∧
      ∀ ap' : ℝ → EuclideanSpace ℝ (Fin d),
        IsAlmostPeriodicVec ap' →
        Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap' (t : ℝ))
          Filter.atTop (nhds 0) →
        ∀ t : ℕ, ap' (t : ℝ) = ap (t : ℝ) := by
  obtain ⟨p, hEq, hmap⟩ := isAutoregressiveModel_iff.mp hAR
  have hmap_ar : Set.MapsTo (arMap p) (hypercube d) (hypercube d) := fun w hw ↦ by
    rw [← hEq hw]
    exact hmap hw
  obtain ⟨ap, hap, htend_ar⟩ := exists_almostPeriodicVec_tendsto_of_arMap hmap_ar y₀
  have horbit_eq : ∀ t : ℕ, compositeOrbit Φ y₀ t = compositeOrbit (arMap p) y₀ t :=
    compositeOrbit_eq_of_eqOn hEq hmap hy₀
  have htend : Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap (t : ℝ))
      Filter.atTop (nhds 0) :=
    htend_ar.congr fun t ↦ by rw [horbit_eq t]
  refine ⟨ap, hap, htend, fun ap' hap' htend' t ↦ ?_⟩
  exact eq_on_nat_of_isAlmostPeriodicVec_of_tendsto hap' hap htend' htend t

/-- One-dimensional specialization for scalar autoregressive maps: for any map `Φ : ℝ → ℝ`
agreeing with `w ↦ p₁ * w` on `[-1, 1]` and mapping `[-1, 1]` into itself, and any
`y₀ ∈ [-1, 1]`, there exists a unique sequence `ap : ℕ → ℝ` extending to an `IsAlmostPeriodic`
function `ℝ → ℝ` such that `Φ^[t] y₀ - ap t → 0` as `t → ∞`. -/
theorem existsUnique_almostPeriodicOrbit_tendsto_of_scalar_ar
    {Φ : ℝ → ℝ} {p₁ : ℝ}
    (hΦ : ∀ w ∈ Set.Icc (-1 : ℝ) 1, Φ w = p₁ * w)
    (hmaps : Set.MapsTo Φ (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃! ap : ℕ → ℝ,
      (∃ f : ℝ → ℝ, IsAlmostPeriodic f ∧ ∀ t : ℕ, ap t = f (t : ℝ)) ∧
      Filter.Tendsto (fun t : ℕ ↦ Φ^[t] y₀ - ap t) Filter.atTop (nhds 0) := by
  let p : Fin 1 → ℝ := fun _ ↦ p₁
  let ΦVec : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := arMap p
  let y₀Vec : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ y₀
  have hp1_abs : |p₁| ≤ 1 := abs_le.mpr (by
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    simpa [hΦ 1 h1] using hmaps h1)
  have hmapVec : Set.MapsTo ΦVec (hypercube 1) (hypercube 1) :=
    (mapsTo_hypercube_arMap_iff_sum_abs_le_one p).mpr (by simpa [p] using hp1_abs)
  have hAR : IsAutoregressiveModel ΦVec :=
    isAutoregressiveModel_iff.mpr ⟨p, Set.eqOn_refl _ _, hmapVec⟩
  have hy₀Vec : y₀Vec ∈ hypercube 1 :=
    (mem_hypercube_iff _).mpr fun _ ↦ by simpa [y₀Vec] using hy₀
  have hiter_mem : ∀ t : ℕ, Φ^[t] y₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t
    induction t with
    | zero => simpa using hy₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps ih
  have horbit_eq : ∀ t : ℕ, compositeOrbit ΦVec y₀Vec t 0 = Φ^[t] y₀ := by
    intro t
    induction t with
    | zero => rw [compositeOrbit_zero]; rfl
    | succ t ih =>
      rw [compositeOrbit_succ, arMap_apply_zero, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Function.iterate_succ_apply', ih, hΦ _ (hiter_mem t)]
  obtain ⟨apVec, ⟨hapVec, htendVec⟩, huniqVec⟩ :=
    existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel hAR hy₀Vec
  obtain ⟨fVec, hfVec, hfVec_eq⟩ := isAlmostPeriodicOrbit_iff.mp hapVec
  have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  refine ⟨fun t ↦ apVec t 0,
      ⟨⟨fun x ↦ fVec x 0, (isAlmostPeriodicVec_iff.mp hfVec) 0,
        fun t ↦ by dsimp only; rw [hfVec_eq t]⟩, ?_⟩, ?_⟩
  · exact ((hproj.tendsto 0).comp htendVec).congr fun t ↦ by simp [horbit_eq t]
  · rintro ap' ⟨⟨f', hf', hf'_eq⟩, htend'⟩
    let ap'Vec : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ ap' t
    let f'Vec : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ f' x
    have hf'Vec : IsAlmostPeriodicVec f'Vec := isAlmostPeriodicVec_iff.mpr fun _ ↦ hf'
    have hap'Vec : IsAlmostPeriodicOrbit ap'Vec :=
      isAlmostPeriodicOrbit_iff.mpr
        ⟨f'Vec, hf'Vec, fun t ↦ by ext i; simp [ap'Vec, f'Vec, hf'_eq t]⟩
    have htend'Vec : Filter.Tendsto (fun t : ℕ ↦ compositeOrbit ΦVec y₀Vec t - ap'Vec t)
        Filter.atTop (nhds 0) := by
      refine tendsto_euclideanSpace_zero_of_coord fun i ↦ ?_
      rw [Fin.fin_one_eq_zero i]
      exact htend'.congr fun t ↦ by simp [ap'Vec, horbit_eq t]
    have heqVec := huniqVec ap'Vec ⟨hap'Vec, htend'Vec⟩
    ext t
    simpa [ap'Vec] using congr_arg (fun v : ℕ → EuclideanSpace ℝ (Fin 1) ↦ v t 0) heqVec

end RepresentationAndTheorem3

/-! ### 4. Intended-Domain Non-Vacuity Witnesses in Dimension 2 -/

section NonVacuity

private lemma damped_step_bound {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |1 / 2 * a + 1 / 4 * b| ≤ 3 / 4 * r := by
  have htri : |1 / 2 * a + 1 / 4 * b| ≤ 1 / 2 * |a| + 1 / 4 * |b| := by
    calc
      |1 / 2 * a + 1 / 4 * b| ≤ |1 / 2 * a| + |1 / 4 * b| := abs_add_le _ _
      _ = 1 / 2 * |a| + 1 / 4 * |b| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- Concrete non-vacuity witness in dimension `d = 2` with non-constant period-2 oscillation and a
non-zero initial transient: `p = ![-1, 0]` and `y₀ = (1, 1/2)` satisfy all hypotheses of
`existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel`, and the unique asymptotic
almost periodic limit is `(cos(πx), cos(π(x - 1)))`, which satisfies `ap 0 ≠ ap 1`. -/
theorem ar_nonvacuity_oscillatory_dim_two :
    let p : Fin 2 → ℝ := ![-1, 0]
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := arMap p
    let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1 / 2]
    let ap : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (Real.pi * x), Real.cos (Real.pi * (x - 1))]
    IsAutoregressiveModel Φ ∧
      y₀ ∈ hypercube 2 ∧
      IsAlmostPeriodicVec ap ∧
      ap 0 ≠ ap 1 ∧
      Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap (t : ℝ)) Filter.atTop (nhds 0) ∧
      ∃! ap_seq : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlmostPeriodicOrbit ap_seq ∧
        Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap_seq t) Filter.atTop (nhds 0) := by
  intro p Φ y₀ ap
  have hmap : Set.MapsTo Φ (hypercube 2) (hypercube 2) :=
    (mapsTo_hypercube_arMap_iff_sum_abs_le_one p).mpr (by simp [p, Fin.sum_univ_two])
  have hAR : IsAutoregressiveModel Φ :=
    isAutoregressiveModel_iff.mpr ⟨p, Set.eqOn_refl _ _, hmap⟩
  have hy₀ : y₀ ∈ hypercube 2 := (mem_hypercube_iff _).mpr fun i ↦ by
    fin_cases i
    · simp [y₀]
    · simp [y₀]; norm_num
  have hap : IsAlmostPeriodicVec ap := by
    rw [isAlmostPeriodicVec_iff]
    intro i
    fin_cases i
    · simpa [ap] using isAlmostPeriodic_cos Real.pi
    · simpa [ap] using (isAlmostPeriodic_cos Real.pi).comp_sub_right 1
  have hneq : ap 0 ≠ ap 1 := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [ap, mul_zero, Real.cos_zero, mul_one, Real.cos_pi] at h0
    norm_num at h0
  have h01 : ((0 : Fin 2) : ℕ) + 1 < 2 := by omega
  have hfin1 : (1 : Fin 2) = ⟨((0 : Fin 2) : ℕ) + 1, h01⟩ := rfl
  have horbit_ge_one : ∀ t : ℕ, 1 ≤ t → compositeOrbit Φ y₀ t = ap (t : ℝ) := by
    intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction n with
    | zero =>
      ext i; revert i; rw [Fin.forall_fin_two]
      constructor
      · simp [Φ, p, y₀, ap, Fin.sum_univ_two]
      · rw [compositeOrbit_succ, compositeOrbit_zero, hfin1, arMap_apply_succ]
        simp [y₀, ap]
    | succ n ih =>
      rw [compositeOrbit_succ, ih (by omega)]
      ext i; revert i; rw [Fin.forall_fin_two]
      constructor
      · rw [arMap_apply_zero, Fin.sum_univ_two]
        have hp0 : p 0 = -1 := rfl
        have hp1 : p 1 = 0 := rfl
        have hcos0 : ap ((n + 1 : ℕ) : ℝ) 0 = Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) := rfl
        have hcos1 : ap ((n + 1 + 1 : ℕ) : ℝ) 0 =
            Real.cos (Real.pi * ((n + 1 + 1 : ℕ) : ℝ)) := rfl
        rw [hp0, hp1, hcos0, hcos1]
        simp only [Nat.cast_add, Nat.cast_one, zero_mul, add_zero, neg_mul, one_mul]
        rw [show Real.pi * (((n : ℝ) + 1) + 1) = Real.pi * ((n : ℝ) + 1) + Real.pi by ring,
          Real.cos_add_pi]
      · conv_lhs => rw [hfin1, arMap_apply_succ]
        have hcos0 : ap ((n + 1 : ℕ) : ℝ) 0 = Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) := rfl
        have hcos1 : ap ((n + 1 + 1 : ℕ) : ℝ) 1 =
            Real.cos (Real.pi * (((n + 1 + 1 : ℕ) : ℝ) - 1)) := rfl
        rw [hcos0, hcos1]
        congr 2; push_cast; ring
  have htend : Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap (t : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    dsimp only
    rw [horbit_ge_one t ht, sub_self]
  exact ⟨hAR, hy₀, hap, hneq, htend,
    existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel hAR hy₀⟩

/-- Concrete damped non-vacuity witness in dimension `d = 2`: `p = ![1 / 2, 1 / 4]` and
`y₀ = (1, 1 / 2)` satisfy `IsAutoregressiveModel (arMap p)`, `y₀ ∈ hypercube 2`,
`compositeOrbit (arMap p) y₀ t → 0`, and the unique almost periodic limit orbit is `0`. -/
theorem ar_nonvacuity_damped_dim_two :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := arMap p
    let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1 / 2]
    IsAutoregressiveModel Φ ∧
      y₀ ∈ hypercube 2 ∧
      Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t) Filter.atTop (nhds 0) ∧
      ∃! ap_seq : ℕ → EuclideanSpace ℝ (Fin 2),
        IsAlmostPeriodicOrbit ap_seq ∧
        Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t - ap_seq t) Filter.atTop (nhds 0) := by
  intro p Φ y₀
  have hmap : Set.MapsTo Φ (hypercube 2) (hypercube 2) :=
    (mapsTo_hypercube_arMap_iff_sum_abs_le_one p).mpr (by simp [p, Fin.sum_univ_two]; norm_num)
  have hAR : IsAutoregressiveModel Φ :=
    isAutoregressiveModel_iff.mpr ⟨p, Set.eqOn_refl _ _, hmap⟩
  have hy₀ : y₀ ∈ hypercube 2 := (mem_hypercube_iff _).mpr fun i ↦ by
    fin_cases i
    · simp [y₀]
    · simp [y₀]; norm_num
  have h01 : ((0 : Fin 2) : ℕ) + 1 < 2 := by omega
  have hfin1 : (1 : Fin 2) = ⟨((0 : Fin 2) : ℕ) + 1, h01⟩ := rfl
  have hp0 : p 0 = 1 / 2 := rfl
  have hp1 : p 1 = 1 / 4 := rfl
  have hbound : ∀ k : ℕ,
      |compositeOrbit Φ y₀ (2 * k) 0| ≤ (3 / 4 : ℝ) ^ k ∧
      |compositeOrbit Φ y₀ (2 * k) 1| ≤ (3 / 4 : ℝ) ^ k ∧
      |compositeOrbit Φ y₀ (2 * k + 1) 0| ≤ (3 / 4 : ℝ) ^ (k + 1) ∧
      |compositeOrbit Φ y₀ (2 * k + 1) 1| ≤ (3 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      have h00 : |compositeOrbit Φ y₀ 0 0| ≤ 1 := by simp [y₀]
      have h01' : |compositeOrbit Φ y₀ 0 1| ≤ 1 := by simp [y₀]; norm_num
      have h10 : |compositeOrbit Φ y₀ 1 0| ≤ 3 / 4 := by
        rw [compositeOrbit_succ, compositeOrbit_zero, arMap_apply_zero, Fin.sum_univ_two]
        simp [p, y₀]; norm_num
      have h11 : |compositeOrbit Φ y₀ 1 1| ≤ 1 := by
        rw [compositeOrbit_succ, compositeOrbit_zero, hfin1, arMap_apply_succ]
        simpa [compositeOrbit_zero] using h00
      simpa only [Nat.mul_zero, zero_add, pow_zero, pow_one] using ⟨h00, h01', h10, h11⟩
    | succ k ih =>
      obtain ⟨_, _, h10, h11⟩ := ih
      have hpow_le : (3 / 4 : ℝ) ^ (k + 1) ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h20 : |compositeOrbit Φ y₀ (2 * (k + 1)) 0| ≤ (3 / 4 : ℝ) ^ (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, compositeOrbit_succ, arMap_apply_zero,
          Fin.sum_univ_two, hp0, hp1, pow_succ']
        exact damped_step_bound (h10.trans hpow_le) h11
      have h21 : |compositeOrbit Φ y₀ (2 * (k + 1)) 1| ≤ (3 / 4 : ℝ) ^ (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, compositeOrbit_succ, hfin1,
          arMap_apply_succ]
        exact h10
      have h30 : |compositeOrbit Φ y₀ (2 * (k + 1) + 1) 0| ≤ (3 / 4 : ℝ) ^ (k + 2) := by
        rw [compositeOrbit_succ, arMap_apply_zero, Fin.sum_univ_two, hp0, hp1, pow_succ']
        exact damped_step_bound h20 h21
      have h31 : |compositeOrbit Φ y₀ (2 * (k + 1) + 1) 1| ≤ (3 / 4 : ℝ) ^ (k + 1) := by
        rw [compositeOrbit_succ, hfin1, arMap_apply_succ]
        exact h20
      exact ⟨h20, h21, h30, h31⟩
  have htend : Filter.Tendsto (fun t : ℕ ↦ compositeOrbit Φ y₀ t) Filter.atTop (nhds 0) := by
    refine tendsto_euclideanSpace_zero_of_coord fun i ↦ ?_
    have hpow_tend : Filter.Tendsto (fun t : ℕ ↦ (3 / 4 : ℝ) ^ (t / 2)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun t ht ↦ by omega⟩)
    refine squeeze_zero_norm (fun t ↦ ?_) hpow_tend
    rw [Real.norm_eq_abs]
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, show (2 * k) / 2 = k by omega]
      fin_cases i
      · exact (hbound k).1
      · exact (hbound k).2.1
    · rw [show (2 * k + 1) / 2 = k by omega]
      fin_cases i
      · exact (hbound k).2.2.1.trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      · exact (hbound k).2.2.2
  exact ⟨hAR, hy₀, htend,
    existsUnique_almostPeriodicOrbit_tendsto_of_isAutoregressiveModel hAR hy₀⟩

end NonVacuity

end Papers.arxiv_2310_00290

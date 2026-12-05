module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v1), https://arxiv.org/abs/2301.11764v1, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Euclidean Contact Carriers and Formal Power-Series Branches at the Unit Cube

This module develops the Euclidean 3D bead carriers, power-law partial contact solution sets,
algebraic branched-cover coordinate ring, and formal Taylor branches centered at the unit-cube
configuration for Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas, *3D genome reconstruction
from partially phased Hi-C data* (`arXiv:2301.11764v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.Point3D`, `Papers.arxiv_2301_11764.NoiselessParamSpace`,
  `Papers.arxiv_2301_11764.NoisyParamSpace`, `Papers.arxiv_2301_11764.SevenAnchorParamSpace`:
  Euclidean 3D bead space and parameter spaces for noiseless, noisy, and seven-anchor settings.
* `Papers.arxiv_2301_11764.partialContactSolSet`,
  `Papers.arxiv_2301_11764.totalizedPartialContactSolSet`,
  `Papers.arxiv_2301_11764.noiselessContactVec`, `Papers.arxiv_2301_11764.noisyContactVec`:
  guarded and totalized six-anchor power-law solution sets and contact count vectors.
* `Papers.arxiv_2301_11764.CoverRing`, `Papers.arxiv_2301_11764.liftCoverRingAlgHom`,
  `Papers.arxiv_2301_11764.contactPullbackHom`, `Papers.arxiv_2301_11764.branchCoverHom`,
  `Papers.arxiv_2301_11764.branchTargetSeries`: coordinate ring of the $n^{12}$-sheeted branched
  cover and its $n^{12}$ formal power-series branches centered at the unit-cube configuration.

## Source correspondence

* Section 3.2: partial contact
  equations, complex quadric $\mathcal{Q}$, branched cover equations, and unit-cube Taylor branches.

## Formalization Notes

None. Note a minor typographical label repetition in the displayed unit-cube list on line 413 of
`main.tex` (`c^*` printed twice and `e^*` omitted, whereas lines 419–438 use all six vertices
`a^*, b^*, c^*, d^*, e^*, f^*`); `unitCubeAnchor` lists those six intended unit-cube vertices.
-/

public section

namespace Papers.arxiv_2301_11764

open scoped BigOperators
open Set MvPolynomial

/-! ### Euclidean 3D carriers and partial contact solution sets -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$, modeling bead positions. -/
abbrev Point3D : Type := EuclideanSpace ℝ (Fin 3)

/-- Parameter space $(\mathbb{R}^3)^6 \times \mathbb{R}^3 \times \mathbb{R}^3$ for six unambiguous
anchor beads and one true homologous bead pair $(x^*, y^*)$. -/
abbrev NoiselessParamSpace : Type := (Fin 6 → Point3D) × Point3D × Point3D

/-- Parameter space $(\mathbb{R}^3)^6 \times \mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{R}^6$
for six anchor positions, one true bead pair, and six additive contact perturbations. -/
abbrev NoisyParamSpace : Type := (Fin 6 → Point3D) × Point3D × Point3D × (Fin 6 → ℝ)

/-- Parameter space $(\mathbb{R}^3)^7 \times \mathbb{R}^3 \times \mathbb{R}^3$ for seven
unambiguous anchor beads and one true homologous bead pair. -/
abbrev SevenAnchorParamSpace : Type := (Fin 7 → Point3D) × Point3D × Point3D

/-- Index type `(Fin 6 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)` of the 24 coordinates of
`NoiselessParamSpace`. -/
abbrev BaseIdx : Type := (Fin 6 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)

/-- Index type `(Fin 6 × Fin 3) ⊕ Fin 6` of the 24 target coordinates `(T, C)` of the contact
map. -/
abbrev TargetIdx : Type := (Fin 6 × Fin 3) ⊕ Fin 6

/-- Index type `BaseIdx ⊕ (Fin 6 ⊕ Fin 6)` of the 36 coordinates `(T, X, Y, R, S)` of the cover. -/
abbrev CoverIdx : Type := BaseIdx ⊕ (Fin 6 ⊕ Fin 6)

/-- Index type `BaseIdx ⊕ Fin 6` of the 30 coordinates of `NoisyParamSpace`. -/
abbrev NoisyIdx : Type := BaseIdx ⊕ Fin 6

/-- Guarded solution set of the six-anchor partial contact system
$\|x - t_i\|^\alpha + \|y - t_i\|^\alpha = c_i$ on the non-coincident locus where neither bead
coincides with any anchor ($x \neq t_i$ and $y \neq t_i$ for all $i$). -/
def partialContactSolSet (α : ℚ) (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) :
    Set (Point3D × Point3D) :=
  {xy | (∀ i, xy.1 ≠ t i ∧ xy.2 ≠ t i) ∧
    ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i}

theorem partialContactSolSet_def (α : ℚ) (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) :
    partialContactSolSet α t c =
      {xy | (∀ i, xy.1 ≠ t i ∧ xy.2 ≠ t i) ∧
        ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i} := by rfl

@[simp, grind =] theorem mem_partialContactSolSet_iff {α : ℚ} {t : Fin 6 → Point3D}
    {c : Fin 6 → ℝ} {xy : Point3D × Point3D} :
    xy ∈ partialContactSolSet α t c ↔
      (∀ i, xy.1 ≠ t i ∧ xy.2 ≠ t i) ∧
        ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i := by rfl

/-- Homolog-swap symmetry of `partialContactSolSet`. -/
theorem partialContactSolSet_swap {α : ℚ} {t : Fin 6 → Point3D} {c : Fin 6 → ℝ} {x y : Point3D} :
    (y, x) ∈ partialContactSolSet α t c ↔ (x, y) ∈ partialContactSolSet α t c := by
  simp only [mem_partialContactSolSet_iff, and_comm, add_comm]

/-- Unguarded solution set of $\|x - t_i\|^\alpha + \|y - t_i\|^\alpha = c_i$ across all pairs
$(x, y) \in \mathbb{R}^3 \times \mathbb{R}^3$ under real power totalization. -/
def totalizedPartialContactSolSet (α : ℚ) (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) :
    Set (Point3D × Point3D) :=
  {xy | ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i}

theorem totalizedPartialContactSolSet_def (α : ℚ) (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) :
    totalizedPartialContactSolSet α t c =
      {xy | ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i} := by rfl

@[simp, grind =] theorem mem_totalizedPartialContactSolSet_iff {α : ℚ} {t : Fin 6 → Point3D}
    {c : Fin 6 → ℝ} {xy : Point3D × Point3D} :
    xy ∈ totalizedPartialContactSolSet α t c ↔
      ∀ i, ‖xy.1 - t i‖ ^ (α : ℝ) + ‖xy.2 - t i‖ ^ (α : ℝ) = c i := by rfl

/-- Every guarded solution belongs to `totalizedPartialContactSolSet`. -/
theorem partialContactSolSet_subset_totalized (α : ℚ) (t : Fin 6 → Point3D) (c : Fin 6 → ℝ) :
    partialContactSolSet α t c ⊆ totalizedPartialContactSolSet α t c := fun _ h ↦ h.2

/-- Homolog-swap symmetry of `totalizedPartialContactSolSet`. -/
theorem totalizedPartialContactSolSet_swap {α : ℚ} {t : Fin 6 → Point3D} {c : Fin 6 → ℝ}
    {x y : Point3D} :
    (y, x) ∈ totalizedPartialContactSolSet α t c ↔
      (x, y) ∈ totalizedPartialContactSolSet α t c := by
  simp only [mem_totalizedPartialContactSolSet_iff, add_comm]

/-- True noiseless partial contact vector $c_i^* = \|x^* - t_i^*\|^\alpha + \|y^* - t_i^*\|^\alpha$
associated to six anchors `tStar` and homologous bead positions `xStar, yStar`. -/
noncomputable def noiselessContactVec (α : ℚ) (tStar : Fin 6 → Point3D)
    (xStar yStar : Point3D) : Fin 6 → ℝ :=
  fun i ↦ ‖xStar - tStar i‖ ^ (α : ℝ) + ‖yStar - tStar i‖ ^ (α : ℝ)

theorem noiselessContactVec_def (α : ℚ) (tStar : Fin 6 → Point3D) (xStar yStar : Point3D) :
    noiselessContactVec α tStar xStar yStar =
      fun i ↦ ‖xStar - tStar i‖ ^ (α : ℝ) + ‖yStar - tStar i‖ ^ (α : ℝ) := by rfl

@[simp, grind =] theorem noiselessContactVec_apply (α : ℚ) (tStar : Fin 6 → Point3D)
    (xStar yStar : Point3D) (i : Fin 6) :
    noiselessContactVec α tStar xStar yStar i =
      ‖xStar - tStar i‖ ^ (α : ℝ) + ‖yStar - tStar i‖ ^ (α : ℝ) := by rfl

/-- Noisy partial contact vector $c_i = \|x^* - t_i\|^\alpha + \|y^* - t_i\|^\alpha + \varepsilon_i$
associated to six anchor estimates `t`, bead positions `xStar, yStar`, and noise `eps`. -/
noncomputable def noisyContactVec (α : ℚ) (t : Fin 6 → Point3D) (xStar yStar : Point3D)
    (eps : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ ‖xStar - t i‖ ^ (α : ℝ) + ‖yStar - t i‖ ^ (α : ℝ) + eps i

theorem noisyContactVec_def (α : ℚ) (t : Fin 6 → Point3D) (xStar yStar : Point3D)
    (eps : Fin 6 → ℝ) :
    noisyContactVec α t xStar yStar eps =
      fun i ↦ ‖xStar - t i‖ ^ (α : ℝ) + ‖yStar - t i‖ ^ (α : ℝ) + eps i := by rfl

@[simp, grind =] theorem noisyContactVec_apply (α : ℚ) (t : Fin 6 → Point3D) (xStar yStar : Point3D)
    (eps : Fin 6 → ℝ) (i : Fin 6) :
    noisyContactVec α t xStar yStar eps i =
      ‖xStar - t i‖ ^ (α : ℝ) + ‖yStar - t i‖ ^ (α : ℝ) + eps i := by rfl

@[simp] theorem noisyContactVec_zero (α : ℚ) (t : Fin 6 → Point3D) (xStar yStar : Point3D) :
    noisyContactVec α t xStar yStar 0 = noiselessContactVec α t xStar yStar := by ext i; simp

/-! ### Reduced rational exponent and primitive $n$-th roots of unity -/

/-- Numerator $k > 0$ of $-\alpha / 2 = k / n$ in lowest terms for $\alpha < 0$. -/
def alphaNum (α : ℚ) : ℕ := (-α / 2).num.toNat

/-- Denominator $n > 0$ of $-\alpha / 2 = k / n$ in lowest terms. -/
def alphaDen (α : ℚ) : ℕ := (-α / 2).den

/-- Positivity of `alphaNum α` when `α < 0`. -/
theorem alphaNum_pos {α : ℚ} (hα : α < 0) : 0 < alphaNum α := by
  unfold alphaNum; have := Rat.num_pos.mpr (show 0 < -α / 2 by linarith); omega

/-- Positivity of `alphaDen α`. -/
theorem alphaDen_pos (α : ℚ) : 0 < alphaDen α := (-α / 2).pos

/-- Representation $\alpha / 2 = -k / n$ in terms of `alphaNum α` and `alphaDen α` for
$\alpha < 0$. -/
theorem alpha_div_two_eq_neg_ratio {α : ℚ} (hα : α < 0) :
    (α : ℚ) / 2 = -(alphaNum α : ℚ) / (alphaDen α : ℚ) := by
  have hnum : 0 ≤ (-α / 2).num := le_of_lt (Rat.num_pos.mpr (by linarith))
  have htoNat : (alphaNum α : ℚ) = ((-α / 2).num : ℚ) := by
    unfold alphaNum; exact_mod_cast Int.toNat_of_nonneg hnum
  have hrat : (-α / 2 : ℚ) = ((-α / 2).num : ℚ) / (alphaDen α : ℚ) := (Rat.num_div_den _).symm
  rw [htoNat]; linear_combination -hrat

@[simp] theorem alphaNum_neg_two : alphaNum (-2) = 1 := by
  unfold alphaNum; rw [show (-(-2 : ℚ) / 2) = 1 by norm_num]; rfl

@[simp] theorem alphaDen_neg_two : alphaDen (-2) = 1 := by
  unfold alphaDen; rw [show (-(-2 : ℚ) / 2) = 1 by norm_num]; rfl

/-- Standard primitive $n$-th root of unity $\exp(2 \pi i / n) \in \mathbb{C}$. -/
noncomputable def primRootC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- `primRootC n` is nonzero. -/
theorem primRootC_ne_zero (n : ℕ) : primRootC n ≠ 0 := Complex.exp_ne_zero _

/-- `primRootC n` has unit modulus. -/
theorem primRootC_norm (n : ℕ) : ‖primRootC n‖ = 1 := by
  unfold primRootC
  rw [show (2 * Real.pi * Complex.I / (n : ℂ)) =
    ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every natural power of `primRootC n` has unit modulus. -/
theorem primRootC_pow_norm (n m : ℕ) : ‖primRootC n ^ m‖ = 1 := by
  rw [norm_pow, primRootC_norm, one_pow]

/-- `primRootC n ^ n = 1` for $n > 0$. -/
theorem primRootC_pow_self {n : ℕ} (hn : 0 < n) : primRootC n ^ n = 1 := by
  unfold primRootC; rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I by
    field_simp [hnC], Complex.exp_two_pi_mul_I]

/-- `primRootC n ^ m ≠ 1` for $0 < m < n$. -/
theorem primRootC_pow_ne_one {n m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    primRootC n ^ m ≠ 1 := by
  unfold primRootC; rw [← Complex.exp_nat_mul]; intro h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hm0.trans hmn)
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast htwo_pi_pos.ne') Complex.I_ne_zero
  have hratio : ((m : ℂ) / (n : ℂ)) * ((2 * (Real.pi : ℂ)) * Complex.I) =
      (k : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I) := by
    calc (m : ℂ) / (n : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I)
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) := by ring
      _ = (k : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I) := by
          rw [← mul_assoc]; simpa [mul_assoc] using hk
  have hreal : (m : ℝ) / (n : ℝ) = (k : ℝ) :=
    Complex.ofReal_injective (by push_cast; exact mul_right_cancel₀ hpi hratio)
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp (hreal ▸ by positivity : (0 : ℝ) < (k : ℝ))
  have hk1 : k < 1 := Int.cast_lt.mp (by
    change (k : ℝ) < ((1 : ℤ) : ℝ); rw [Int.cast_one, ← hreal, div_lt_one hnR]
    exact Nat.cast_lt.mpr hmn)
  omega

private lemma binomialSeries_pow_mul_one_add_X_pow (k n : ℕ) (hn : 0 < n) :
    (1 + PowerSeries.X : PowerSeries ℂ) ^ k *
      (PowerSeries.binomialSeries ℂ (-(k : ℚ) / (n : ℚ))) ^ n = 1 := by
  have hpow : ∀ m : ℕ, (PowerSeries.binomialSeries ℂ (-(k : ℚ) / (n : ℚ))) ^ m =
      PowerSeries.binomialSeries ℂ ((m : ℚ) * (-(k : ℚ) / (n : ℚ))) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hpow n, show (n : ℚ) * (-(k : ℚ) / (n : ℚ)) = -(k : ℚ) by field_simp [hnQ],
    ← PowerSeries.binomialSeries_nat (A := ℂ) (R := ℚ) k, ← PowerSeries.binomialSeries_add]
  simp

private lemma binomialSeries_coeff_one (r : ℚ) :
    PowerSeries.coeff 1 (PowerSeries.binomialSeries ℂ r) = (r : ℂ) := by
  rw [PowerSeries.binomialSeries_coeff, show Ring.choose r 1 = r by rw [Ring.choose]; simp,
    Rat.smul_one_eq_cast]

private lemma coeff_single_subst_of_constantCoeff_zero {σ : Type*}
    (δ : MvPowerSeries σ ℂ) (hδ : MvPowerSeries.constantCoeff δ = 0)
    (f : PowerSeries ℂ) (v : σ) :
    MvPowerSeries.coeff (Finsupp.single v 1) (PowerSeries.subst δ f) =
      PowerSeries.coeff 1 f * MvPowerSeries.coeff (Finsupp.single v 1) δ := by
  classical
  have hsub : PowerSeries.HasSubst δ := PowerSeries.HasSubst.of_constantCoeff_zero hδ
  rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ 1]
  · simp [pow_one, smul_eq_mul]
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [pow_zero, MvPowerSeries.coeff_one]
    · have hd2 : 2 ≤ d := by omega
      have hord : (2 : ℕ∞) ≤ (δ ^ d).order :=
        le_trans (by exact_mod_cast hd2)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero d hδ)
      have hdeg1 : Finsupp.degree (Finsupp.single v 1) = 1 := by simp
      have hdeg : (Nat.cast (Finsupp.degree (Finsupp.single v 1)) : ℕ∞) < (δ ^ d).order := by
        rw [hdeg1]; exact lt_of_lt_of_le (by decide : (Nat.cast 1 : ℕ∞) < 2) hord
      rw [MvPowerSeries.coeff_of_lt_order hdeg, smul_zero]

/-! ### Complex quadrics, branched-cover coordinate ring, and formal unit-cube branches -/

/-- Complex Euclidean-type quadratic form $\mathcal{Q}(u) = u_0^2 + u_1^2 + u_2^2$ on
$\mathbb{C}^3$. -/
def quadricC (u : Fin 3 → ℂ) : ℂ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

theorem quadricC_def (u : Fin 3 → ℂ) : quadricC u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rfl

@[simp, grind =]
theorem quadricC_apply (u : Fin 3 → ℂ) : quadricC u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rfl

/-- On real vectors $u \in \mathbb{R}^3$, `quadricC` agrees with the squared Euclidean norm. -/
theorem quadricC_real_eq_norm_sq (u : Point3D) :
    quadricC (fun c ↦ ((u.ofLp c : ℝ) : ℂ)) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [quadricC]

/-- Polynomial $\mathcal{Q}(x - t_i) = \sum_{c=0}^2 (X_c - T_{i,c})^2$ over `BaseIdx`. -/
noncomputable def quadricXPoly (i : Fin 6) : MvPolynomial BaseIdx ℂ :=
  ∑ c : Fin 3, (X (Sum.inr (Sum.inl c)) - X (Sum.inl (i, c))) ^ 2

/-- Polynomial $\mathcal{Q}(y - t_i) = \sum_{c=0}^2 (Y_c - T_{i,c})^2$ over `BaseIdx`. -/
noncomputable def quadricYPoly (i : Fin 6) : MvPolynomial BaseIdx ℂ :=
  ∑ c : Fin 3, (X (Sum.inr (Sum.inr c)) - X (Sum.inl (i, c))) ^ 2

@[simp] theorem eval_quadricXPoly (b : BaseIdx → ℂ) (i : Fin 6) :
    eval b (quadricXPoly i) = quadricC (fun c ↦ b (Sum.inr (Sum.inl c)) - b (Sum.inl (i, c))) := by
  rw [quadricXPoly, map_sum, Fin.sum_univ_three]; simp

@[simp] theorem eval_quadricYPoly (b : BaseIdx → ℂ) (i : Fin 6) :
    eval b (quadricYPoly i) = quadricC (fun c ↦ b (Sum.inr (Sum.inr c)) - b (Sum.inl (i, c))) := by
  rw [quadricYPoly, map_sum, Fin.sum_univ_three]; simp

/-- Product $\prod_{i=0}^5 \mathcal{Q}(x - t_i) \mathcal{Q}(y - t_i)$ cutting out the collision
divisor in `BaseIdx → ℂ`. -/
noncomputable def collisionProdPoly : MvPolynomial BaseIdx ℂ :=
  ∏ i : Fin 6, (quadricXPoly i * quadricYPoly i)

theorem collisionProdPoly_def :
    collisionProdPoly = ∏ i : Fin 6, (quadricXPoly i * quadricYPoly i) := by rfl

@[simp] theorem eval_collisionProdPoly (b : BaseIdx → ℂ) :
    eval b collisionProdPoly = ∏ i : Fin 6, (eval b (quadricXPoly i) * eval b (quadricYPoly i)) :=
  by simp [collisionProdPoly]

/-- Six vertices of the unit cube $[0, 1]^3$ used as the anchor configuration where the Jacobian of
the branched contact map is nonsingular across all $n^{12}$ branches. -/
def unitCubeAnchor : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]
  | 3 => ![0, 1, 1] | 4 => ![1, 0, 1] | 5 => ![1, 1, 0]

theorem unitCubeAnchor_def : unitCubeAnchor = fun
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]
  | 3 => ![0, 1, 1] | 4 => ![1, 0, 1] | 5 => ![1, 1, 0] := by rfl

private def unitCubeBaseC : BaseIdx → ℂ
  | Sum.inl (i, c) => (unitCubeAnchor i c : ℂ) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 1

private def unitCubeDistSqX (i : Fin 6) : ℝ := if i.1 < 3 then 1 else 2
private def unitCubeDistSqY (i : Fin 6) : ℝ := if i.1 < 3 then 2 else 1

private lemma unitCubeDistSqX_pos (i : Fin 6) : 0 < unitCubeDistSqX i := by
  unfold unitCubeDistSqX; split_ifs <;> norm_num

private lemma unitCubeDistSqY_pos (i : Fin 6) : 0 < unitCubeDistSqY i := by
  unfold unitCubeDistSqY; split_ifs <;> norm_num

private lemma eval_unitCube_quadricXPoly (i : Fin 6) :
    eval unitCubeBaseC (quadricXPoly i) = (unitCubeDistSqX i : ℂ) := by
  rw [quadricXPoly, map_sum, Fin.sum_univ_three]
  fin_cases i <;> simp [unitCubeBaseC, unitCubeAnchor, unitCubeDistSqX] <;> norm_num

private lemma eval_unitCube_quadricYPoly (i : Fin 6) :
    eval unitCubeBaseC (quadricYPoly i) = (unitCubeDistSqY i : ℂ) := by
  rw [quadricYPoly, map_sum, Fin.sum_univ_three]
  fin_cases i <;> simp [unitCubeBaseC, unitCubeAnchor, unitCubeDistSqY] <;> norm_num

/-- `quadricXPoly i` is a nonzero polynomial. -/
theorem quadricXPoly_ne_zero (i : Fin 6) : quadricXPoly i ≠ 0 := fun h0 ↦
  (Complex.ofReal_ne_zero.mpr (unitCubeDistSqX_pos i).ne')
    ((map_zero (eval unitCubeBaseC) ▸ h0 ▸ eval_unitCube_quadricXPoly i).symm)

/-- `quadricYPoly i` is a nonzero polynomial. -/
theorem quadricYPoly_ne_zero (i : Fin 6) : quadricYPoly i ≠ 0 := fun h0 ↦
  (Complex.ofReal_ne_zero.mpr (unitCubeDistSqY_pos i).ne')
    ((map_zero (eval unitCubeBaseC) ▸ h0 ▸ eval_unitCube_quadricYPoly i).symm)

/-- `collisionProdPoly` is a nonzero polynomial. -/
theorem collisionProdPoly_ne_zero : collisionProdPoly ≠ 0 := fun h0 ↦ by
  refine (?_ : eval unitCubeBaseC collisionProdPoly ≠ 0) (by simp [h0])
  rw [collisionProdPoly, map_prod]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [map_mul, eval_unitCube_quadricXPoly, eval_unitCube_quadricYPoly]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (unitCubeDistSqX_pos i).ne')
    (Complex.ofReal_ne_zero.mpr (unitCubeDistSqY_pos i).ne')

/-- Defining ideal of the complex branched cover $X \subseteq (\mathbb{C}^3)^8 \times
(\mathbb{C}^2)^6$ generated by $\mathcal{Q}(x - t_i)^k r_i^n - 1$ and
$\mathcal{Q}(y - t_i)^k s_i^n - 1$ for $i \in \mathrm{Fin}\ 6$. -/
noncomputable def coverIdeal (k n : ℕ) : Ideal (MvPolynomial CoverIdx ℂ) :=
  Ideal.span ((Set.range fun i : Fin 6 ↦
      rename Sum.inl (quadricXPoly i) ^ k * X (Sum.inr (Sum.inl i)) ^ n - 1) ∪
    (Set.range fun i : Fin 6 ↦
      rename Sum.inl (quadricYPoly i) ^ k * X (Sum.inr (Sum.inr i)) ^ n - 1))

/-- Coordinate ring $\mathbb{C}[T, X, Y, R, S] / \mathrm{coverIdeal}(k, n)$ of the complex
branched cover $X$. -/
abbrev CoverRing (k n : ℕ) : Type := MvPolynomial CoverIdx ℂ ⧸ coverIdeal k n

/-- First-homolog cover relation $\mathcal{Q}(x - t_i)^k r_i^n = 1$ in `CoverRing k n`. -/
theorem coverRing_quadricX_mul_pow_eq_one (k n : ℕ) (i : Fin 6) :
    Ideal.Quotient.mk (coverIdeal k n)
      (rename Sum.inl (quadricXPoly i) ^ k * X (Sum.inr (Sum.inl i)) ^ n) = 1 := by
  have hmem : rename Sum.inl (quadricXPoly i) ^ k * X (Sum.inr (Sum.inl i)) ^ n - 1 ∈
      coverIdeal k n := Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-- Second-homolog cover relation $\mathcal{Q}(y - t_i)^k s_i^n = 1$ in `CoverRing k n`. -/
theorem coverRing_quadricY_mul_pow_eq_one (k n : ℕ) (i : Fin 6) :
    Ideal.Quotient.mk (coverIdeal k n)
      (rename Sum.inl (quadricYPoly i) ^ k * X (Sum.inr (Sum.inr i)) ^ n) = 1 := by
  have hmem : rename Sum.inl (quadricYPoly i) ^ k * X (Sum.inr (Sum.inr i)) ^ n - 1 ∈
      coverIdeal k n := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-- Universal property of `CoverRing k n`: any assignment `f : CoverIdx → A` into a commutative
$\mathbb{C}$-algebra satisfying the 12 cover equations descends to `CoverRing k n →ₐ[ℂ] A`. -/
noncomputable def liftCoverRingAlgHom {k n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : CoverIdx → A)
    (hfX : ∀ i : Fin 6,
      aeval (fun b ↦ f (Sum.inl b)) (quadricXPoly i) ^ k * f (Sum.inr (Sum.inl i)) ^ n = 1)
    (hfY : ∀ i : Fin 6,
      aeval (fun b ↦ f (Sum.inl b)) (quadricYPoly i) ^ k * f (Sum.inr (Sum.inr i)) ^ n = 1) :
    CoverRing k n →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ (coverIdeal k n) (aeval f) (by
    intro p hp; refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp)
    rintro q (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
      change aeval f _ = 0 <;>
      simp only [map_sub, map_mul, map_pow, map_one, aeval_rename, aeval_X, sub_eq_zero]
    · exact hfX i
    · exact hfY i)

@[simp] theorem liftCoverRingAlgHom_mk {k n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : CoverIdx → A) (hfX) (hfY) (p : MvPolynomial CoverIdx ℂ) :
    liftCoverRingAlgHom f hfX hfY (Ideal.Quotient.mk (coverIdeal k n) p) = aeval f p := by rfl

/-- Characterization of complex tuples `p : CoverIdx → ℂ` annihilating `coverIdeal k n`. -/
theorem forall_mem_coverIdeal_eval_eq_zero_iff {k n : ℕ} (p : CoverIdx → ℂ) :
    (∀ q ∈ coverIdeal k n, eval p q = 0) ↔
      (∀ i : Fin 6,
        eval (fun b ↦ p (Sum.inl b)) (quadricXPoly i) ^ k * p (Sum.inr (Sum.inl i)) ^ n = 1 ∧
        eval (fun b ↦ p (Sum.inl b)) (quadricYPoly i) ^ k * p (Sum.inr (Sum.inr i)) ^ n = 1) := by
  constructor
  · intro hp i
    have hx := hp _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    have hy := hp _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
    simp only [map_sub, map_mul, map_pow, map_one, eval_X, eval_rename, sub_eq_zero] at hx hy
    exact ⟨hx, hy⟩
  · intro h q hq
    have hker : q ∈ RingHom.ker (aeval p).toRingHom := Ideal.span_le.mpr (by
      rintro g (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
        change eval p _ = 0 <;>
        simp only [map_sub, map_mul, map_pow, map_one, eval_rename, eval_X, sub_eq_zero]
      · exact (h j).1
      · exact (h j).2) hq
    simpa [aeval_eq_eval] using hker

private noncomputable def contactPullbackFun : TargetIdx → MvPolynomial CoverIdx ℂ
  | Sum.inl tc => X (Sum.inl (Sum.inl tc))
  | Sum.inr i => X (Sum.inr (Sum.inl i)) + X (Sum.inr (Sum.inr i))

/-- Pullback homomorphism $\psi^* : \mathbb{C}[T, C] \to \mathrm{CoverRing}(k, n)$ sending
$T_{i,c} \mapsto T_{i,c}$ and $C_i \mapsto R_i + S_i$. -/
noncomputable def contactPullbackHom (k n : ℕ) :
    MvPolynomial TargetIdx ℂ →ₐ[ℂ] CoverRing k n :=
  (Ideal.Quotient.mkₐ ℂ (coverIdeal k n)).comp (aeval contactPullbackFun)

@[simp] theorem contactPullbackHom_X_inl (k n : ℕ) (tc : Fin 6 × Fin 3) :
    contactPullbackHom k n (X (Sum.inl tc)) =
      Ideal.Quotient.mk (coverIdeal k n) (X (Sum.inl (Sum.inl tc))) := by
  simp [contactPullbackHom, contactPullbackFun]

@[simp] theorem contactPullbackHom_X_inr (k n : ℕ) (i : Fin 6) :
    contactPullbackHom k n (X (Sum.inr i)) = Ideal.Quotient.mk (coverIdeal k n)
      (X (Sum.inr (Sum.inl i)) + X (Sum.inr (Sum.inr i))) := by
  simp [contactPullbackHom, contactPullbackFun]

/-- Canonical base inclusion $\pi^* : \mathbb{C}[T, X, Y] \to \mathrm{CoverRing}(k, n)$. -/
noncomputable def baseToCoverHom (k n : ℕ) : MvPolynomial BaseIdx ℂ →ₐ[ℂ] CoverRing k n :=
  (Ideal.Quotient.mkₐ ℂ (coverIdeal k n)).comp (rename Sum.inl)

@[simp] theorem baseToCoverHom_apply (k n : ℕ) (p : MvPolynomial BaseIdx ℂ) :
    baseToCoverHom k n p = Ideal.Quotient.mk (coverIdeal k n) (rename Sum.inl p) := by rfl

/-- Image of `collisionProdPoly` in `CoverRing k n` is a unit whenever $k > 0$. -/
theorem isUnit_baseToCoverHom_collisionProdPoly {k n : ℕ} (hk : 0 < k) :
    IsUnit (baseToCoverHom k n collisionProdPoly) := by
  rw [collisionProdPoly, map_prod]; refine IsUnit.prod_iff.mpr fun i _ ↦ ?_
  rw [map_mul]; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine IsUnit.mul (IsUnit.of_mul_eq_one (baseToCoverHom (k' + 1) n (quadricXPoly i) ^ k' *
      Ideal.Quotient.mk (coverIdeal (k' + 1) n) (X (Sum.inr (Sum.inl i))) ^ n) ?_)
    (IsUnit.of_mul_eq_one (baseToCoverHom (k' + 1) n (quadricYPoly i) ^ k' *
      Ideal.Quotient.mk (coverIdeal (k' + 1) n) (X (Sum.inr (Sum.inr i))) ^ n) ?_)
  · simpa [baseToCoverHom, pow_succ', mul_assoc] using
      coverRing_quadricX_mul_pow_eq_one (k' + 1) n i
  · simpa [baseToCoverHom, pow_succ', mul_assoc] using
      coverRing_quadricY_mul_pow_eq_one (k' + 1) n i

/-- Taylor expansion homomorphism embedding `MvPolynomial BaseIdx ℂ` into formal power series
centered at the unit-cube base point `unitCubeBaseC`. -/
noncomputable def taylorAtUnitCube : MvPolynomial BaseIdx ℂ →ₐ[ℂ] MvPowerSeries BaseIdx ℂ :=
  (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp (MvPolynomial.taylor unitCubeBaseC)

private lemma constantCoeff_taylorAtUnitCube (f : MvPolynomial BaseIdx ℂ) :
    MvPowerSeries.constantCoeff (taylorAtUnitCube f) = eval unitCubeBaseC f := by
  simp [taylorAtUnitCube, MvPolynomial.coeToMvPowerSeries.algHom_apply]

/-- `taylorAtUnitCube` is injective. -/
theorem taylorAtUnitCube_injective : Function.Injective taylorAtUnitCube := fun f g hfg ↦
  MvPolynomial.taylor_injective unitCubeBaseC <| MvPolynomial.coe_inj.mp <| by
    simpa [taylorAtUnitCube] using hfg

private noncomputable def deltaXSeries (i : Fin 6) : MvPowerSeries BaseIdx ℂ :=
  ((unitCubeDistSqX i : ℂ)⁻¹ • taylorAtUnitCube (quadricXPoly i)) - 1

private noncomputable def deltaYSeries (i : Fin 6) : MvPowerSeries BaseIdx ℂ :=
  ((unitCubeDistSqY i : ℂ)⁻¹ • taylorAtUnitCube (quadricYPoly i)) - 1

private lemma constantCoeff_deltaXSeries (i : Fin 6) :
    MvPowerSeries.constantCoeff (deltaXSeries i) = 0 := by
  rw [deltaXSeries, Algebra.smul_def, map_sub, map_mul, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply,
    constantCoeff_taylorAtUnitCube, eval_unitCube_quadricXPoly,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (unitCubeDistSqX_pos i).ne'), map_one, sub_self]

private lemma constantCoeff_deltaYSeries (i : Fin 6) :
    MvPowerSeries.constantCoeff (deltaYSeries i) = 0 := by
  rw [deltaYSeries, Algebra.smul_def, map_sub, map_mul, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply,
    constantCoeff_taylorAtUnitCube, eval_unitCube_quadricYPoly,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (unitCubeDistSqY_pos i).ne'), map_one, sub_self]

/-- Principal formal power-series branch of $\mathcal{Q}(x - t_i)^{\alpha / 2}$ around the
unit-cube configuration. -/
noncomputable def baseBranchR (α : ℚ) (i : Fin 6) : MvPowerSeries BaseIdx ℂ :=
  (((unitCubeDistSqX i) ^ ((α : ℝ) / 2) : ℝ) : ℂ) •
    PowerSeries.subst (deltaXSeries i)
      (PowerSeries.binomialSeries ℂ (-(alphaNum α : ℚ) / (alphaDen α : ℚ)))

/-- Principal formal power-series branch of $\mathcal{Q}(y - t_i)^{\alpha / 2}$ around the
unit-cube configuration. -/
noncomputable def baseBranchS (α : ℚ) (i : Fin 6) : MvPowerSeries BaseIdx ℂ :=
  (((unitCubeDistSqY i) ^ ((α : ℝ) / 2) : ℝ) : ℂ) •
    PowerSeries.subst (deltaYSeries i)
      (PowerSeries.binomialSeries ℂ (-(alphaNum α : ℚ) / (alphaDen α : ℚ)))

private lemma baseBranch_eq_aux {α : ℚ} (hα : α < 0) {d : ℝ} (hd : 0 < d)
    (q δ : MvPowerSeries BaseIdx ℂ) (hq : q = (d : ℂ) • (1 + δ))
    (hδ : MvPowerSeries.constantCoeff δ = 0) :
    q ^ alphaNum α * ((((d ^ ((α : ℝ) / 2) : ℝ) : ℂ) •
      PowerSeries.subst δ (PowerSeries.binomialSeries ℂ
        (-(alphaNum α : ℚ) / (alphaDen α : ℚ)))) ^ alphaDen α) = 1 := by
  set k := alphaNum α; set n := alphaDen α; have hn : 0 < n := alphaDen_pos α
  have hbin := congrArg (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hδ))
    (binomialSeries_pow_mul_one_add_X_pow k n hn)
  rw [map_mul, map_pow, map_pow, map_add, map_one, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hbin
  have hscal_real : d ^ k * (d ^ ((α : ℝ) / 2)) ^ n = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    have hrat : (α : ℝ) / 2 = -(k : ℝ) / (n : ℝ) := by exact_mod_cast alpha_div_two_eq_neg_ratio hα
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show (k : ℝ) + (α : ℝ) / 2 * (n : ℝ) = 0 by rw [hrat]; field_simp [hnR]; ring,
      Real.rpow_zero]
  have hscalC : (d : ℂ) ^ k * ((d ^ ((α : ℝ) / 2) : ℝ) : ℂ) ^ n = 1 := by
    exact_mod_cast hscal_real
  rw [hq, smul_pow, smul_pow, smul_mul_smul_comm, hscalC, hbin, one_smul]

/-- Defining power-series equation $\mathcal{Q}(x - t_i)^k \, r_i^n = 1$ for `baseBranchR`. -/
theorem baseBranchR_eq_satisfied {α : ℚ} (hα : α < 0) (i : Fin 6) :
    taylorAtUnitCube (quadricXPoly i) ^ alphaNum α * baseBranchR α i ^ alphaDen α = 1 :=
  baseBranch_eq_aux hα (unitCubeDistSqX_pos i) _ _
    (by simp [deltaXSeries, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (unitCubeDistSqX_pos i).ne')])
    (constantCoeff_deltaXSeries i)

/-- Defining power-series equation $\mathcal{Q}(y - t_i)^k \, s_i^n = 1$ for `baseBranchS`. -/
theorem baseBranchS_eq_satisfied {α : ℚ} (hα : α < 0) (i : Fin 6) :
    taylorAtUnitCube (quadricYPoly i) ^ alphaNum α * baseBranchS α i ^ alphaDen α = 1 :=
  baseBranch_eq_aux hα (unitCubeDistSqY_pos i) _ _
    (by simp [deltaYSeries, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (unitCubeDistSqY_pos i).ne')])
    (constantCoeff_deltaYSeries i)

/-- `baseBranchR α i` is a unit in `MvPowerSeries BaseIdx ℂ`. -/
theorem isUnit_baseBranchR {α : ℚ} (hα : α < 0) (i : Fin 6) : IsUnit (baseBranchR α i) := by
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (alphaDen_pos α).ne'
  have heq := baseBranchR_eq_satisfied hα i
  rw [hn', pow_succ', ← mul_assoc, mul_comm _ (baseBranchR α i), mul_assoc] at heq
  exact IsUnit.of_mul_eq_one _ heq

/-- `baseBranchS α i` is a unit in `MvPowerSeries BaseIdx ℂ`. -/
theorem isUnit_baseBranchS {α : ℚ} (hα : α < 0) (i : Fin 6) : IsUnit (baseBranchS α i) := by
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (alphaDen_pos α).ne'
  have heq := baseBranchS_eq_satisfied hα i
  rw [hn', pow_succ', ← mul_assoc, mul_comm _ (baseBranchS α i), mul_assoc] at heq
  exact IsUnit.of_mul_eq_one _ heq

private noncomputable def branchEvalFun (α : ℚ) (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
    CoverIdx → MvPowerSeries BaseIdx ℂ
  | Sum.inl b => taylorAtUnitCube (X b)
  | Sum.inr (Sum.inl i) => (primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ)) • baseBranchR α i
  | Sum.inr (Sum.inr i) => (primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ)) • baseBranchS α i

/-- Formal power-series branch homomorphism $\mathrm{CoverRing}(k, n) \to
\mathbb{C}\llbracket \mathrm{BaseIdx} \rrbracket$ indexed by $m \in (\mathbb{Z}/n\mathbb{Z})^{12}$
around the unit-cube configuration. -/
noncomputable def branchCoverHom {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) :
    CoverRing (alphaNum α) (alphaDen α) →ₐ[ℂ] MvPowerSeries BaseIdx ℂ :=
  liftCoverRingAlgHom (branchEvalFun α m)
    (fun i ↦ by
      have hhom : aeval (fun b ↦ branchEvalFun α m (Sum.inl b)) = taylorAtUnitCube :=
        MvPolynomial.algHom_ext fun b ↦ by simp [branchEvalFun]
      rw [AlgHom.congr_fun hhom _, branchEvalFun, smul_pow, mul_smul_comm, ← pow_mul,
        mul_comm _ (alphaDen α), pow_mul, primRootC_pow_self (alphaDen_pos α), one_pow, one_smul]
      exact baseBranchR_eq_satisfied hα i)
    (fun i ↦ by
      have hhom : aeval (fun b ↦ branchEvalFun α m (Sum.inl b)) = taylorAtUnitCube :=
        MvPolynomial.algHom_ext fun b ↦ by simp [branchEvalFun]
      rw [AlgHom.congr_fun hhom _, branchEvalFun, smul_pow, mul_smul_comm, ← pow_mul,
        mul_comm _ (alphaDen α), pow_mul, primRootC_pow_self (alphaDen_pos α), one_pow, one_smul]
      exact baseBranchS_eq_satisfied hα i)

@[simp] theorem branchCoverHom_mk_X_inl {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (b : BaseIdx) :
    branchCoverHom hα m (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X (Sum.inl b))) =
      taylorAtUnitCube (X b) := by simp [branchCoverHom, branchEvalFun]

@[simp] theorem branchCoverHom_mk_X_inr_inl {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (i : Fin 6) :
    branchCoverHom hα m
        (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X (Sum.inr (Sum.inl i)))) =
      (primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ)) • baseBranchR α i := by
  simp [branchCoverHom, branchEvalFun]

@[simp] theorem branchCoverHom_mk_X_inr_inr {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (i : Fin 6) :
    branchCoverHom hα m
        (Ideal.Quotient.mk (coverIdeal (alphaNum α) (alphaDen α)) (X (Sum.inr (Sum.inr i)))) =
      (primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ)) • baseBranchS α i := by
  simp [branchCoverHom, branchEvalFun]

/-- Compatibility of `branchCoverHom` with `baseToCoverHom`. -/
theorem branchCoverHom_baseToCoverHom {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (p : MvPolynomial BaseIdx ℂ) :
    branchCoverHom hα m (baseToCoverHom (alphaNum α) (alphaDen α) p) = taylorAtUnitCube p := by
  rw [baseToCoverHom_apply, branchCoverHom, liftCoverRingAlgHom_mk, aeval_rename]
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp [branchEvalFun]) p

private lemma coeff_single_one_zero (v : Fin 3 ⊕ Fin 3) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1)
      (1 : MvPowerSeries BaseIdx ℂ) = 0 := by
  classical
  rw [MvPowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)]

private lemma coeff_single_deltaXSeries (i : Fin 6) (c : Fin 3) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl c) : BaseIdx) 1) (deltaXSeries i) =
      (unitCubeDistSqX i : ℂ)⁻¹ * (-2 * (unitCubeAnchor i c : ℂ)) ∧
    MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inr c) : BaseIdx) 1)
      (deltaXSeries i) = 0 := by
  constructor
  · simp only [deltaXSeries, map_sub, map_smul, coeff_single_one_zero, sub_zero, smul_eq_mul,
      taylorAtUnitCube, AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_single_one_taylor]
    congr 1; rw [quadricXPoly, map_sum, map_sum, Finset.sum_eq_single c]
    · simp [unitCubeBaseC]
    · intro c' _ hc'
      simp [show (Sum.inr (Sum.inl c') : BaseIdx) ≠ Sum.inr (Sum.inl c) by simp [hc'],
        show (Sum.inl (i, c') : BaseIdx) ≠ Sum.inr (Sum.inl c) by simp]
    · simp
  · simp only [deltaXSeries, map_sub, map_smul, coeff_single_one_zero, sub_zero, smul_eq_mul,
      taylorAtUnitCube, AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_single_one_taylor]
    rw [quadricXPoly, map_sum, map_sum, Finset.sum_eq_zero fun c' _ ↦ ?_, map_zero, mul_zero]
    simp [show (Sum.inr (Sum.inl c') : BaseIdx) ≠ Sum.inr (Sum.inr c) by simp,
      show (Sum.inl (i, c') : BaseIdx) ≠ Sum.inr (Sum.inr c) by simp]

private lemma coeff_single_deltaYSeries (i : Fin 6) (c : Fin 3) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl c) : BaseIdx) 1) (deltaYSeries i) = 0 ∧
    MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inr c) : BaseIdx) 1) (deltaYSeries i) =
      (unitCubeDistSqY i : ℂ)⁻¹ * (2 * (1 - (unitCubeAnchor i c : ℂ))) := by
  constructor
  · simp only [deltaYSeries, map_sub, map_smul, coeff_single_one_zero, sub_zero, smul_eq_mul,
      taylorAtUnitCube, AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_single_one_taylor]
    rw [quadricYPoly, map_sum, map_sum, Finset.sum_eq_zero fun c' _ ↦ ?_, map_zero, mul_zero]
    simp [show (Sum.inr (Sum.inr c') : BaseIdx) ≠ Sum.inr (Sum.inl c) by simp,
      show (Sum.inl (i, c') : BaseIdx) ≠ Sum.inr (Sum.inl c) by simp]
  · simp only [deltaYSeries, map_sub, map_smul, coeff_single_one_zero, sub_zero, smul_eq_mul,
      taylorAtUnitCube, AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_single_one_taylor]
    congr 1; rw [quadricYPoly, map_sum, map_sum, Finset.sum_eq_single c]
    · simp [unitCubeBaseC]
    · intro c' _ hc'
      simp [show (Sum.inr (Sum.inr c') : BaseIdx) ≠ Sum.inr (Sum.inr c) by simp [hc'],
        show (Sum.inl (i, c') : BaseIdx) ≠ Sum.inr (Sum.inr c) by simp]
    · simp

/-- Centered formal power-series image of target coordinate `idx` along branch `m` around the
unit-cube configuration, obtained by subtracting its constant term. -/
noncomputable def branchTargetSeries {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (idx : TargetIdx) : MvPowerSeries BaseIdx ℂ :=
  let s := branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X idx))
  s - MvPowerSeries.C (MvPowerSeries.constantCoeff s)

theorem branchTargetSeries_def {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (idx : TargetIdx) :
    branchTargetSeries hα m idx =
      branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X idx)) -
        MvPowerSeries.C (MvPowerSeries.constantCoeff
          (branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X idx)))) := by rfl

/-- `branchTargetSeries hα m idx` has zero constant term. -/
theorem constantCoeff_branchTargetSeries {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (idx : TargetIdx) :
    MvPowerSeries.constantCoeff (branchTargetSeries hα m idx) = 0 := by
  simp [branchTargetSeries]

/-- On anchor coordinates `Sum.inl tc`, `branchTargetSeries` is `MvPowerSeries.X (Sum.inl tc)`. -/
theorem branchTargetSeries_inl {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (tc : Fin 6 × Fin 3) :
    branchTargetSeries hα m (Sum.inl tc) = MvPowerSeries.X (Sum.inl tc) := by
  rw [branchTargetSeries_def, contactPullbackHom_X_inl, branchCoverHom_mk_X_inl]
  have htx : taylorAtUnitCube (X (Sum.inl tc)) =
      MvPowerSeries.X (Sum.inl tc) + MvPowerSeries.C (unitCubeBaseC (Sum.inl tc)) := by
    simp [taylorAtUnitCube, MvPolynomial.coeToMvPowerSeries.algHom_apply]
  rw [htx]; simp

/-- First-order partial derivative coefficients of `branchTargetSeries` with respect to bead
coordinates `Sum.inr v` along branch `m` at the unit-cube configuration. -/
theorem coeff_single_branchTargetSeries_inr {α : ℚ} (hα : α < 0)
    (m : Fin 6 ⊕ Fin 6 → Fin (alphaDen α)) (i : Fin 6) (v : Fin 3 ⊕ Fin 3) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1)
      (branchTargetSeries hα m (Sum.inr i)) =
      (α : ℂ) * (match v with
        | Sum.inl c =>
            if i.1 < 3 then
              primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ) * (-(unitCubeAnchor i c : ℂ))
            else
              primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ) *
                (((2 : ℝ) ^ (((α : ℝ) - 2) / 2) : ℝ) : ℂ) * (-(unitCubeAnchor i c : ℂ))
        | Sum.inr c =>
            if i.1 < 3 then
              primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ) *
                (((2 : ℝ) ^ (((α : ℝ) - 2) / 2) : ℝ) : ℂ) * (1 - (unitCubeAnchor i c : ℂ))
            else
              primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ) * (1 - (unitCubeAnchor i c : ℂ))) := by
  have hs : branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inr i))) =
      (primRootC (alphaDen α) ^ (m (Sum.inl i) : ℕ)) • baseBranchR α i +
        (primRootC (alphaDen α) ^ (m (Sum.inr i) : ℕ)) • baseBranchS α i := by simp
  have hc0 : MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1)
      (MvPowerSeries.C (MvPowerSeries.constantCoeff
        (branchCoverHom hα m (contactPullbackHom (alphaNum α) (alphaDen α) (X (Sum.inr i)))))) =
      0 := by
    classical
    rw [MvPowerSeries.coeff_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)]
  have hbin1 : PowerSeries.coeff 1
      (PowerSeries.binomialSeries ℂ (-(alphaNum α : ℚ) / (alphaDen α : ℚ))) = ((α : ℂ) / 2) := by
    rw [binomialSeries_coeff_one, ← alpha_div_two_eq_neg_ratio hα]; push_cast; rfl
  have hR_coeff : MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1) (baseBranchR α i) =
      (((unitCubeDistSqX i) ^ ((α : ℝ) / 2) : ℝ) : ℂ) * ((α : ℂ) / 2) *
        MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1) (deltaXSeries i) := by
    rw [baseBranchR, map_smul, smul_eq_mul,
      coeff_single_subst_of_constantCoeff_zero _ (constantCoeff_deltaXSeries i), hbin1, mul_assoc]
  have hS_coeff : MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1) (baseBranchS α i) =
      (((unitCubeDistSqY i) ^ ((α : ℝ) / 2) : ℝ) : ℂ) * ((α : ℂ) / 2) *
        MvPowerSeries.coeff (Finsupp.single (Sum.inr v : BaseIdx) 1) (deltaYSeries i) := by
    rw [baseBranchS, map_smul, smul_eq_mul,
      coeff_single_subst_of_constantCoeff_zero _ (constantCoeff_deltaYSeries i), hbin1, mul_assoc]
  have hrpow2C : (((2 : ℝ) ^ ((α : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ)⁻¹ =
      (((2 : ℝ) ^ (((α : ℝ) - 2) / 2) : ℝ) : ℂ) := by
    have hrpow2 : ((2 : ℝ) ^ ((α : ℝ) / 2) * (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ) ^ (((α : ℝ) - 2) / 2) := by
      rw [show ((α : ℝ) - 2) / 2 = (α : ℝ) / 2 + (-1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hrpow2
  rw [branchTargetSeries_def, map_sub, hc0, sub_zero, hs, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, hR_coeff, hS_coeff]
  rcases v with c | c
  · rw [(coeff_single_deltaXSeries i c).1, (coeff_single_deltaYSeries i c).1, mul_zero, mul_zero,
      add_zero]
    split_ifs with hi
    · simp only [show unitCubeDistSqX i = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        Real.one_rpow, Complex.ofReal_one, inv_one, one_mul]; ring
    · simp only [show unitCubeDistSqX i = 2 from ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        Complex.ofReal_ofNat]
      rw [← hrpow2C]; ring
  · rw [(coeff_single_deltaXSeries i c).2, (coeff_single_deltaYSeries i c).2, mul_zero, mul_zero,
      zero_add]
    split_ifs with hi
    · simp only [show unitCubeDistSqY i = 2 from ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        Complex.ofReal_ofNat]
      rw [← hrpow2C]; ring
    · simp only [show unitCubeDistSqY i = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        Real.one_rpow, Complex.ofReal_one, inv_one, one_mul]; ring

end Papers.arxiv_2301_11764

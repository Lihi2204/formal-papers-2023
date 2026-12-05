module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier–Dedekind Sums and Formal Laurent Constant Terms at Zero

This module formalizes the definition and basic symmetries of Fourier–Dedekind sums together
with the formal Laurent constant-term operator at $\lambda = 0$ from Guoce Xin and Xinyu Xu,
*A polynomial time algorithm for calculating Fourier-Dedekind sums* (`arXiv:2303.01185v1`,
`FDsums4.tex`), Sections 1 and 2.1:

- The primitive $b$-th root of unity $\xi_b = \exp(2\pi i / b)$ and the Fourier–Dedekind sum
  $s_n(a_1, \dots, a_d; b)$ for $n \in \mathbb{Z}$ (Eq. `\label{FD-defn}`), together with
  weight-permutation invariance, congruence/periodicity modulo $b$, and the dimension-zero
  evaluation.
- Formal Laurent series expansion at $\lambda = 0$ on `RatFunc K` (`laurentConstTermAtZero`),
  yielding the constant-term extraction formula when all denominator factors expand at
  $\lambda = 0$ (`elliottConstTerm_of_pfd_all_small`). The general iterated Hahn–Laurent
  expansion handling mixed small/large factors (Proposition `\label{p-partialfraction}`) is proved
  in `Papers.arxiv_2303_01185.ElliottConstTerm`.

## Main declarations

- `Papers.arxiv_2303_01185.rootOfUnity`: primitive $b$-th root of unity
  $\xi_b = \exp(2\pi i / b)$.
- `Papers.arxiv_2303_01185.fourierDedekindSum`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_def`: the Fourier–Dedekind sum
  $s_n(a_1, \dots, a_d; b)$ for $n \in \mathbb{Z}$.
- `Papers.arxiv_2303_01185.fourierDedekindSum_perm`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_congr`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_mod`,
  `Papers.arxiv_2303_01185.fourierDedekindSum_dim_zero`: weight-permutation invariance,
  congruence/periodicity in $n \bmod b$, and dimension-$0$ closed form.
- `Papers.arxiv_2303_01185.zeroLaurentHom`,
  `Papers.arxiv_2303_01185.laurentConstTermAtZero`,
  `Papers.arxiv_2303_01185.elliottConstTerm_of_pfd_all_small`: formal Laurent expansion and
  $[\lambda^0]$ constant-term extraction at $\lambda = 0$.

## Source correspondence

- `FDsums4.tex`:
  - Eq. `\label{FD-defn}` (lines 180–183): `Papers.arxiv_2303_01185.rootOfUnity`,
    `Papers.arxiv_2303_01185.fourierDedekindSum`.
  - Proposition `\label{p-partialfraction}` at $\lambda = 0$ (lines 206–216):
    `Papers.arxiv_2303_01185.laurentConstTermAtZero`,
    `Papers.arxiv_2303_01185.elliottConstTerm_of_pfd_all_small`.

## Formalization Notes

None for the results in this module. (See `README.md#formalization-notes` for the missing
factor $1/7$ in Example 6.)
-/

public section

open scoped Polynomial LaurentSeries PowerSeries nonZeroDivisors
open Finset

namespace Papers.arxiv_2303_01185

/-! ### 1. Primitive roots of unity and Fourier–Dedekind sums -/

section BasicDef

/-- The canonical primitive $b$-th root of unity $\xi_b = \exp(2\pi i / b)$ in $\mathbb{C}$. -/
noncomputable def rootOfUnity (b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))

/-- Definitional unfolding of `rootOfUnity`. -/
theorem rootOfUnity_def (b : ℕ) :
    rootOfUnity b = Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) := by
  rfl

/-- For `b ≠ 0`, `rootOfUnity b` is a primitive `b`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_rootOfUnity {b : ℕ} (hb : b ≠ 0) :
    IsPrimitiveRoot (rootOfUnity b) b :=
  Complex.isPrimitiveRoot_exp b hb

@[simp, grind =]
theorem rootOfUnity_pow_self {b : ℕ} (hb : b ≠ 0) : (rootOfUnity b) ^ b = 1 :=
  (isPrimitiveRoot_rootOfUnity hb).pow_eq_one

@[grind =]
theorem rootOfUnity_zpow_natCast_self {b : ℕ} (hb : b ≠ 0) :
    (rootOfUnity b) ^ (b : ℤ) = 1 := by
  rw [zpow_natCast, rootOfUnity_pow_self hb]

/-- Integer power periodicity: `(rootOfUnity b) ^ ((b : ℤ) * q) = 1` for `b ≠ 0` and `q : ℤ`. -/
theorem rootOfUnity_zpow_mul_self {b : ℕ} (hb : b ≠ 0) (q : ℤ) :
    (rootOfUnity b) ^ ((b : ℤ) * q) = 1 := by
  rw [zpow_mul, rootOfUnity_zpow_natCast_self hb, one_zpow]

/-- For every `b : ℕ`, `rootOfUnity b` is nonzero. -/
theorem rootOfUnity_ne_zero (b : ℕ) : rootOfUnity b ≠ 0 :=
  Complex.exp_ne_zero _

/-- When `Nat.Coprime a b` and `1 ≤ k < b`, `1 - (rootOfUnity b) ^ (k * a) ≠ 0`. -/
theorem one_sub_rootOfUnity_pow_ne_zero {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk1 : 1 ≤ k) (hkb : k < b) :
    1 - (rootOfUnity b) ^ (k * a) ≠ 0 := by
  have hb0 : b ≠ 0 := by omega
  have hprim := isPrimitiveRoot_rootOfUnity hb0
  intro hzero
  have hpow : (rootOfUnity b) ^ (k * a) = 1 := (sub_eq_zero.mp hzero).symm
  have hdvd : b ∣ k * a := hprim.dvd_of_pow_eq_one (k * a) hpow
  have hdvd_k : b ∣ k := hcop.symm.dvd_of_dvd_mul_right hdvd
  have hle : b ≤ k := Nat.le_of_dvd (by omega) hdvd_k
  omega

/-- When `b` is coprime to every weight `a j` and `1 ≤ k < b`, the denominator product
$\prod_{j=1}^d (1 - \xi_b^{k a_j})$ in the Fourier–Dedekind sum is nonzero. -/
theorem prod_one_sub_rootOfUnity_pow_ne_zero {d : ℕ} {a : Fin d → ℕ} {b k : ℕ}
    (hcop : ∀ j : Fin d, Nat.Coprime (a j) b) (hk1 : 1 ≤ k) (hkb : k < b) :
    ∏ j : Fin d, (1 - (rootOfUnity b) ^ (k * a j)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_sub_rootOfUnity_pow_ne_zero (hcop j) hk1 hkb

/-- The Fourier–Dedekind sum
$$s_n(a_1, \dots, a_d; b) = \frac{1}{b} \sum_{k=1}^{b-1}
  \frac{\xi_b^{kn}}{\prod_{j=1}^d (1 - \xi_b^{k a_j})}$$
for integer index `n : ℤ`, weights `a : Fin d → ℕ`, and modulus `b : ℕ`. -/
noncomputable def fourierDedekindSum {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) : ℂ :=
  ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b,
    (rootOfUnity b) ^ ((k : ℤ) * n) / ∏ j : Fin d, (1 - (rootOfUnity b) ^ (k * a j))

/-- Definitional unfolding of `fourierDedekindSum`. -/
theorem fourierDedekindSum_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) :
    fourierDedekindSum n a b =
      ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b,
        (rootOfUnity b) ^ ((k : ℤ) * n) / ∏ j : Fin d, (1 - (rootOfUnity b) ^ (k * a j)) := by
  rfl

/-- For natural-number index `m : ℕ`, `fourierDedekindSum (m : ℤ) a b` uses natural-number powers
`(rootOfUnity b) ^ (k * m)` in the numerator. -/
theorem fourierDedekindSum_natCast {d : ℕ} (m : ℕ) (a : Fin d → ℕ) (b : ℕ) :
    fourierDedekindSum (m : ℤ) a b =
      ((b : ℂ)⁻¹) * ∑ k ∈ Finset.Ico 1 b,
        (rootOfUnity b) ^ (k * m) / ∏ j : Fin d, (1 - (rootOfUnity b) ^ (k * a j)) := by
  rw [fourierDedekindSum_def]
  norm_cast

/-- Permuting the weights `a₁, …, a_d` leaves `fourierDedekindSum` invariant. -/
theorem fourierDedekindSum_perm {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    fourierDedekindSum n (a ∘ σ) b = fourierDedekindSum n a b := by
  rw [fourierDedekindSum_def, fourierDedekindSum_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Equiv.prod_comp σ fun j ↦ 1 - (rootOfUnity b) ^ (k * a j)

/-- Congruence invariance: if `n₁ ≡ n₂ [ZMOD (b : ℤ)]` (`b ≠ 0`), then
`fourierDedekindSum n₁ a b = fourierDedekindSum n₂ a b`. -/
theorem fourierDedekindSum_congr {d : ℕ} {n₁ n₂ : ℤ} (a : Fin d → ℕ) {b : ℕ} (hb : b ≠ 0)
    (h : n₁ ≡ n₂ [ZMOD (b : ℤ)]) :
    fourierDedekindSum n₁ a b = fourierDedekindSum n₂ a b := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  have hn₁ : n₁ = n₂ + (b : ℤ) * q := by linarith
  rw [fourierDedekindSum_def, fourierDedekindSum_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [hn₁, mul_add, zpow_add₀ (rootOfUnity_ne_zero b),
    show (k : ℤ) * ((b : ℤ) * q) = (b : ℤ) * ((k : ℤ) * q) by ring,
    rootOfUnity_zpow_mul_self hb, mul_one]

/-- Periodicity of `fourierDedekindSum` in `n` modulo `b` (for `b ≠ 0`). -/
theorem fourierDedekindSum_mod {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : b ≠ 0) :
    fourierDedekindSum (n % (b : ℤ)) a b = fourierDedekindSum n a b :=
  fourierDedekindSum_congr a hb (Int.mod_modEq n (b : ℤ))

/-- Dimension-zero Fourier–Dedekind sum (`d = 0`): equals `1 - 1/b` when `(b : ℤ) ∣ n`, and `-1/b`
otherwise (for `1 ≤ b`). -/
theorem fourierDedekindSum_dim_zero (n : ℤ) (a : Fin 0 → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    fourierDedekindSum n a b = if (b : ℤ) ∣ n then 1 - (b : ℂ)⁻¹ else -((b : ℂ)⁻¹) := by
  have hb0 : b ≠ 0 := by omega
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hprim := isPrimitiveRoot_rootOfUnity hb0
  rw [fourierDedekindSum_def]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one]
  have hrange : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit : ∑ k ∈ Finset.range b, (rootOfUnity b) ^ ((k : ℤ) * n) =
      1 + ∑ k ∈ Finset.Ico 1 b, (rootOfUnity b) ^ ((k : ℤ) * n) := by
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zpow_zero]
  have hgeom : ∑ k ∈ Finset.range b, ((rootOfUnity b) ^ n) ^ k =
      if (b : ℤ) ∣ n then (b : ℂ) else 0 := by
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [rootOfUnity_zpow_mul_self hb0]
      simp
    · have hne : (rootOfUnity b) ^ n ≠ 1 := fun h1 ↦ hdvd ((hprim.zpow_eq_one_iff_dvd n).mp h1)
      have hmul := geom_sum_mul ((rootOfUnity b) ^ n) b
      have hpow : ((rootOfUnity b) ^ n) ^ b = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, rootOfUnity_zpow_natCast_self hb0,
          one_zpow]
      rw [hpow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  have hsum_eq : ∑ k ∈ Finset.range b, (rootOfUnity b) ^ ((k : ℤ) * n) =
      ∑ k ∈ Finset.range b, ((rootOfUnity b) ^ n) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hsum_eq, hgeom] at hsplit
  split_ifs at hsplit ⊢
  · have hIco : ∑ k ∈ Finset.Ico 1 b, (rootOfUnity b) ^ ((k : ℤ) * n) = (b : ℂ) - 1 := by
      linear_combination -hsplit
    rw [hIco]; field_simp
  · have hIco : ∑ k ∈ Finset.Ico 1 b, (rootOfUnity b) ^ ((k : ℤ) * n) = -1 := by
      linear_combination -hsplit
    rw [hIco]; ring

end BasicDef

/-! ### 2. Formal Laurent constant term at $\lambda = 0$ -/

section ZeroLaurentConstTerm

/-- The formal Laurent series embedding `K(X) →+* K⸨X⸩` at `0`, mapping polynomials into
`K⟦X⟧ ⊆ K⸨X⸩`. -/
noncomputable def zeroLaurentHom (K : Type*) [Field K] : RatFunc K →+* LaurentSeries K :=
  IsLocalization.lift (M := K[X]⁰)
    (g := (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom)
    fun ⟨p, hp⟩ ↦ isUnit_iff_ne_zero.mpr <|
      (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ K)
        (HahnSeries.ofPowerSeries_injective)).mpr <| by
        simpa [Polynomial.coe_eq_zero_iff] using nonZeroDivisors.ne_zero hp

/-- Definitional unfolding of `zeroLaurentHom`. -/
theorem zeroLaurentHom_def (K : Type*) [Field K] :
    zeroLaurentHom K = IsLocalization.lift (M := K[X]⁰)
      (g := (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom)
      fun ⟨p, hp⟩ ↦ isUnit_iff_ne_zero.mpr <|
        (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ K)
          (HahnSeries.ofPowerSeries_injective)).mpr <| by
          simpa [Polynomial.coe_eq_zero_iff] using nonZeroDivisors.ne_zero hp := by
  rfl

variable {K : Type*} [Field K]

@[simp, grind =]
theorem zeroLaurentHom_algebraMap (p : K[X]) :
    zeroLaurentHom K (algebraMap K[X] (RatFunc K) p) = ((p : PowerSeries K) : LaurentSeries K) := by
  rw [zeroLaurentHom_def, IsLocalization.lift_eq]; rfl

@[simp, grind =]
theorem zeroLaurentHom_C (c : K) : zeroLaurentHom K (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, zeroLaurentHom_algebraMap]; simp

@[simp, grind =]
theorem zeroLaurentHom_X : zeroLaurentHom K (RatFunc.X : RatFunc K) = HahnSeries.single 1 1 := by
  rw [← RatFunc.algebraMap_X, zeroLaurentHom_algebraMap]; simp

/-- The formal Laurent constant term `[λ^0]` at `λ = 0` of a rational function `f ∈ K(λ)`. -/
noncomputable def laurentConstTermAtZero (f : RatFunc K) : K :=
  (zeroLaurentHom K f).coeff 0

/-- Definitional unfolding of `laurentConstTermAtZero`. -/
theorem laurentConstTermAtZero_def (f : RatFunc K) :
    laurentConstTermAtZero f = (zeroLaurentHom K f).coeff 0 := by
  rfl

@[simp, grind =]
theorem laurentConstTermAtZero_zero : laurentConstTermAtZero (0 : RatFunc K) = 0 := by
  simp [laurentConstTermAtZero_def]

@[simp, grind =]
theorem laurentConstTermAtZero_add (f g : RatFunc K) :
    laurentConstTermAtZero (f + g) = laurentConstTermAtZero f + laurentConstTermAtZero g := by
  simp [laurentConstTermAtZero_def]

@[simp, grind =]
theorem laurentConstTermAtZero_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) :
    laurentConstTermAtZero (∑ i ∈ s, f i) = ∑ i ∈ s, laurentConstTermAtZero (f i) := by
  simp [laurentConstTermAtZero_def, map_sum, HahnSeries.coeff_sum]

@[simp, grind =]
theorem laurentConstTermAtZero_algebraMap (p : K[X]) :
    laurentConstTermAtZero (algebraMap K[X] (RatFunc K) p) = p.eval 0 := by
  rw [laurentConstTermAtZero_def, zeroLaurentHom_algebraMap,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]

/-- For a strictly proper negative-power Laurent term `p(λ) / λ^k` with `deg p < k`, its constant
term at `0` vanishes. -/
theorem laurentConstTermAtZero_div_X_pow_eq_zero {p : K[X]} {k : ℕ}
    (hdeg : p.degree < (k : WithBot ℕ)) :
    laurentConstTermAtZero (algebraMap K[X] (RatFunc K) p / (RatFunc.X : RatFunc K) ^ k) = 0 := by
  have hsingle : (HahnSeries.single (1 : ℤ) (1 : K)) ^ (-(k : ℤ)) =
      HahnSeries.single (-(k : ℤ)) (1 : K) := by
    have hpow : ∀ m : ℕ, (HahnSeries.single (1 : ℤ) (1 : K)) ^ m =
        HahnSeries.single (m : ℤ) (1 : K) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
    have hmul : HahnSeries.single (-(k : ℤ)) (1 : K) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ k =
        1 := by
      rw [hpow k, HahnSeries.single_mul_single, one_mul, neg_add_cancel]; rfl
    rw [zpow_neg, zpow_natCast]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  rw [laurentConstTermAtZero_def, map_div₀, map_pow, zeroLaurentHom_algebraMap, zeroLaurentHom_X,
    div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, hsingle, mul_comm,
    HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg,
    LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_degree_lt hdeg

/-- Expansion as a power series at `0`: for any `A : K[X]`, `u : K`, and `a ≥ 1`, the term
`A(λ) / (1 - u λ^a)` has formal constant term `A(0)` at `0`. -/
theorem laurentConstTermAtZero_div_one_sub_C_mul_X_pow (A : K[X]) (u : K) {a : ℕ} (ha : 1 ≤ a) :
    laurentConstTermAtZero
        (algebraMap K[X] (RatFunc K) A / (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
      A.eval 0 := by
  let q : K[X] := 1 - Polynomial.C u * Polynomial.X ^ a
  have hq0 : q.coeff 0 = 1 := by
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, show (0 : ℕ) ≠ a by omega, mul_zero, sub_zero]
  have hq_unit : IsUnit (q : PowerSeries K) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [Polynomial.constantCoeff_coe, hq0]; exact isUnit_one)
  obtain ⟨v, hv⟩ := hq_unit
  have hv_ne : ((v : PowerSeries K) : LaurentSeries K) ≠ 0 :=
    (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).mpr v.ne_zero
  have hq_rat : (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a) =
      algebraMap K[X] (RatFunc K) q := by
    simp [q, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hdiv : zeroLaurentHom K (algebraMap K[X] (RatFunc K) A /
        (1 - RatFunc.C u * (RatFunc.X : RatFunc K) ^ a)) =
      (((A : PowerSeries K) * ((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) : PowerSeries K) :
        LaurentSeries K) := by
    rw [hq_rat, map_div₀, zeroLaurentHom_algebraMap, zeroLaurentHom_algebraMap, ← hv,
      div_eq_iff hv_ne, ← PowerSeries.coe_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [laurentConstTermAtZero_def, hdiv, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  have hv0 : PowerSeries.constantCoeff (v : PowerSeries K) = 1 := by
    rw [hv, Polynomial.constantCoeff_coe, hq0]
  have hv_inv0 : PowerSeries.constantCoeff ((v⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (Units.mul_inv v)
    rw [map_mul, map_one, hv0, one_mul] at h1
    exact h1
  rw [hv_inv0, mul_one]

/-- Specialization of Elliott constant-term extraction when all denominator factors satisfy
$u_i \lambda^{a_i} < 1$ (power-series expansion at $\lambda = 0$). -/
theorem elliottConstTerm_of_pfd_all_small {ι : Type*} (S : Finset ι)
    (P p : K[X]) (k : ℕ) (hp : p.degree < (k : WithBot ℕ))
    (u : ι → K) (a : ι → ℕ) (ha : ∀ i ∈ S, 1 ≤ a i) (A : ι → K[X])
    {E : RatFunc K}
    (hE : E = algebraMap K[X] (RatFunc K) P +
      algebraMap K[X] (RatFunc K) p / (RatFunc.X : RatFunc K) ^ k +
      ∑ i ∈ S, algebraMap K[X] (RatFunc K) (A i) /
        (1 - RatFunc.C (u i) * (RatFunc.X : RatFunc K) ^ a i)) :
    laurentConstTermAtZero E = P.eval 0 + ∑ i ∈ S, (A i).eval 0 := by
  rw [hE, laurentConstTermAtZero_add, laurentConstTermAtZero_add,
    laurentConstTermAtZero_algebraMap, laurentConstTermAtZero_div_X_pow_eq_zero hp, add_zero,
    laurentConstTermAtZero_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦
    laurentConstTermAtZero_div_one_sub_C_mul_X_pow (A i) (u i) (ha i hi)

end ZeroLaurentConstTerm

end Papers.arxiv_2303_01185

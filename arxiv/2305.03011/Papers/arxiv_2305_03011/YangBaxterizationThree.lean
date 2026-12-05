module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03011.SpectralAnsatz
public import Papers.arxiv_2305_03011.NCBAlgebras

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Yang-Baxterization for Three-Eigenvalue Braid Group Representations ($n = 3$)

Formalization of Section 4.4 of `arXiv:2305.03011v1`: Li's $n = 3$ Yang-Baxterization formula
$\check{R}(u) = L(u) B + M(u) I + N(u) B^{-1}$, equivalence with `baxterizedOfProj`, cubic
inverse expansion and repaired rescaling $m = (\lambda_1 + \lambda_2)/k$ to $\mathrm{BMW}^+$
($\varepsilon = -1$), full algebraic proof of `SatisfiesAbstractBraidYBE` on arbitrary signed
$\mathrm{BMW}(\varepsilon)$ algebras for all four adjacent eigenvalue orderings, rational and real
matrix instantiations, and permutation sharpness on `![2, 1 / 3, -1 / 2]`.

## Source correspondence

* `main.tex:1843-1852`: `liThreeL`, `liThreeM`, `liThreeN`, `baxterizedThree`,
  `baxterizedOfProj_three_eq`.
* `main.tex:1856`: `cubic_eq_inv_expansion`.
* `main.tex:1858-1865`: `cubic_rescaled_to_bmwPlus` (repaired $m = (\lambda_1 + \lambda_2) / k$).
* `main.tex:1866-1870`: `baxterizedThree_eq_of_skein`, `baxterizedThree_rev_eq`,
  `isSignedBMWGenerators_baxterizedThree_ybe`, `bmwPrime5x5_nonadjacent_perm_fails_ybe`.
-/

public section

namespace Papers.arxiv_2305_03011

open scoped BigOperators

/-! ### 1. Li's $n = 3$ Yang-Baxterization formula and spectral-projector equivalence -/

section BaxterizedThree

/-- First coefficient $L(u) = 1 - y(u)$ in Li's $n = 3$ Yang-Baxterization (`main.tex:1849`). -/
def liThreeL {K : Type*} [Ring K] (y : K → K) (u : K) : K := 1 - y u

theorem liThreeL_def {K : Type*} [Ring K] (y : K → K) : liThreeL y = fun u ↦ 1 - y u := (rfl)

@[simp] theorem liThreeL_apply {K : Type*} [Ring K] (y : K → K) (u : K) :
    liThreeL y u = 1 - y u := (rfl)

/-- Middle coefficient $M(u) = (\lambda_1 + \lambda_2)(\lambda_2 + \lambda_3)\lambda_2^{-1} y(u)$
(`main.tex:1850`). -/
def liThreeM {K : Type*} [Field K] (lam : Fin 3 → K) (y : K → K) (u : K) : K :=
  (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u

theorem liThreeM_def {K : Type*} [Field K] (lam : Fin 3 → K) (y : K → K) :
    liThreeM lam y = fun u ↦ (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u := (rfl)

@[simp] theorem liThreeM_apply {K : Type*} [Field K] (lam : Fin 3 → K) (y : K → K) (u : K) :
    liThreeM lam y u = (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u := (rfl)

/-- Inverse coefficient $N(u) = \lambda_1 \lambda_3 y(u)(y(u) - 1)$ (`main.tex:1851`). -/
def liThreeN {K : Type*} [Ring K] (lam : Fin 3 → K) (y : K → K) (u : K) : K :=
  lam 0 * lam 2 * y u * (y u - 1)

theorem liThreeN_def {K : Type*} [Ring K] (lam : Fin 3 → K) (y : K → K) :
    liThreeN lam y = fun u ↦ lam 0 * lam 2 * y u * (y u - 1) := (rfl)

@[simp] theorem liThreeN_apply {K : Type*} [Ring K] (lam : Fin 3 → K) (y : K → K) (u : K) :
    liThreeN lam y u = lam 0 * lam 2 * y u * (y u - 1) := (rfl)

/-- Li's $n = 3$ operator $\check{R}(u) = L(u) B + M(u) I + N(u) B^{-1}$ (`main.tex:1845`). -/
def baxterizedThree {K A : Type*} [Field K] [Ring A] [Module K A]
    (lam : Fin 3 → K) (y : K → K) (B BInv : A) (u : K) : A :=
  liThreeL y u • B + liThreeM lam y u • (1 : A) + liThreeN lam y u • BInv

theorem baxterizedThree_def {K A : Type*} [Field K] [Ring A] [Module K A]
    (lam : Fin 3 → K) (y : K → K) (B BInv : A) :
    baxterizedThree lam y B BInv =
      fun u ↦ liThreeL y u • B + liThreeM lam y u • (1 : A) + liThreeN lam y u • BInv := (rfl)

@[simp] theorem baxterizedThree_apply {K A : Type*} [Field K] [Ring A] [Module K A]
    (lam : Fin 3 → K) (y : K → K) (B BInv : A) (u : K) :
    baxterizedThree lam y B BInv u =
      liThreeL y u • B + liThreeM lam y u • (1 : A) + liThreeN lam y u • BInv := (rfl)

/-- Reversal invariance of Li's $n = 3$ Yang-Baxterized operator: swapping $\lambda_1$ and
$\lambda_3$ leaves `baxterizedThree` unchanged. -/
theorem baxterizedThree_rev_eq {K A : Type*} [Field K] [Ring A] [Module K A]
    (a b c : K) (y : K → K) (B BInv : A) (u : K) :
    baxterizedThree ![a, b, c] y B BInv u = baxterizedThree ![c, b, a] y B BInv u := by
  simp only [baxterizedThree_apply, liThreeL_apply, liThreeM_apply, liThreeN_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hM : (a + b) * (b + c) * b⁻¹ * y u = (c + b) * (b + a) * b⁻¹ * y u := by ring
  have hN : a * c * y u * (y u - 1) = c * a * y u * (y u - 1) := by ring
  rw [hM, hN]

private theorem liLambda_three_eq_three_coeffs {K : Type*} [Field K] (lam : Fin 3 → K)
    (h0 : lam 0 ≠ 0) (h1 : lam 1 ≠ 0) (h2 : lam 2 ≠ 0) (y : K → K) (u : K) (i : Fin 3) :
    liLambda lam (fun _ ↦ y) i u =
      liThreeL y u * lam i + liThreeM lam y u + liThreeN lam y u * (lam i)⁻¹ := by
  rw [liLambda_def, Fin.prod_univ_two, liThreeL_apply, liThreeM_apply, liThreeN_apply]
  fin_cases i
  · simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Fin.last]
    change (y u + lam 0 / lam 1) * (y u + lam 1 / lam 2) * lam 2 =
      (1 - y u) * lam 0 + (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u +
        lam 0 * lam 2 * y u * (y u - 1) * (lam 0)⁻¹
    field_simp [h0, h1, h2]; ring
  · simp only [Fin.val_one, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false,
      Fin.last]
    change (lam 0 / lam 1 * y u + 1) * (y u + lam 1 / lam 2) * lam 2 =
      (1 - y u) * lam 1 + (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u +
        lam 0 * lam 2 * y u * (y u - 1) * (lam 1)⁻¹
    field_simp [h0, h1, h2]; ring
  · simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, Fin.last]
    change (lam 0 / lam 1 * y u + 1) * (lam 1 / lam 2 * y u + 1) * lam 2 =
      (1 - y u) * lam 2 + (lam 0 + lam 1) * (lam 1 + lam 2) * (lam 1)⁻¹ * y u +
        lam 0 * lam 2 * y u * (y u - 1) * (lam 2)⁻¹
    field_simp [h0, h1, h2]; ring

/-- Equivalence between Li's Lagrange spectral-projector ansatz `baxterizedOfProj` and
`baxterizedThree` (`main.tex:1845`) for any element `B` with three distinct nonzero eigenvalues
annihilated by `(B - lam 0 • 1) * (B - lam 1 • 1) * (B - lam 2 • 1) = 0`. -/
theorem baxterizedOfProj_three_eq {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : Fin 3 → K) (hinj : Function.Injective lam) (hlam : ∀ i : Fin 3, lam i ≠ 0)
    (y : K → K) (B BInv : A)
    (hcubic : (B - lam 0 • (1 : A)) * (B - lam 1 • (1 : A)) * (B - lam 2 • (1 : A)) = 0)
    (hinv₁ : B * BInv = 1) (u : K) :
    baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B u = baxterizedThree lam y B BInv u := by
  have hpoly :
      Polynomial.aeval B (∏ i : Fin 3, (Polynomial.X - Polynomial.C (lam i))) = 0 := by
    rw [Fin.prod_univ_three, map_mul, map_mul, map_sub, map_sub, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact hcubic
  let P : Fin 3 → A := lagrangeProjector lam B
  have hsum : ∑ i : Fin 3, P i = 1 := sum_lagrangeProjector lam hinj B
  have hmul : ∀ i j : Fin 3, P i * P j = if i = j then P i else 0 :=
    lagrangeProjector_mul lam hinj B hpoly
  have hB : ∑ i : Fin 3, lam i • P i = B := sum_smul_lagrangeProjector lam hinj B hpoly
  let QInv : A := ∑ i : Fin 3, (lam i)⁻¹ • P i
  have hQB : QInv * B = 1 := by
    rw [← hB]
    calc (∑ i : Fin 3, (lam i)⁻¹ • P i) * (∑ j : Fin 3, lam j • P j)
        = ∑ i : Fin 3, ((lam i)⁻¹ * lam i) • P i :=
          sum_smul_mul_sum_smul_of_orthogonal_idempotent P hmul (fun i ↦ (lam i)⁻¹) lam
      _ = ∑ i : Fin 3, (1 : K) • P i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inv_mul_cancel₀ (hlam i)]
      _ = 1 := by simpa only [one_smul] using hsum
  have hBInv : BInv = QInv := by
    calc BInv = 1 * BInv := (one_mul BInv).symm
      _ = (QInv * B) * BInv := by rw [hQB]
      _ = QInv * (B * BInv) := mul_assoc QInv B BInv
      _ = QInv := by rw [hinv₁, mul_one]
  have h1_decomp : (1 : A) = ∑ i : Fin 3, (1 : K) • P i := by simpa only [one_smul] using hsum.symm
  have hrhs :
      baxterizedThree lam y B BInv u =
        ∑ i : Fin 3,
          (liThreeL y u * lam i + liThreeM lam y u + liThreeN lam y u * (lam i)⁻¹) • P i := by
    rw [baxterizedThree_apply, hBInv]
    conv_lhs => rw [← hB, h1_decomp]
    simp only [QInv, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul, mul_one]
  rw [baxterizedOfProj_def, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liLambda_three_eq_three_coeffs lam (hlam 0) (hlam 1) (hlam 2) y u i]

/-- Vector-notation specialization of `baxterizedOfProj_three_eq` for three distinct nonzero
eigenvalues `λ₁, λ₂, λ₃`. -/
theorem baxterizedOfProj_three_vec_eq {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {lam₁ lam₂ lam₃ : K} (h12 : lam₁ ≠ lam₂) (h13 : lam₁ ≠ lam₃) (h23 : lam₂ ≠ lam₃)
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) (h3 : lam₃ ≠ 0) (y : K → K) (B : Aˣ)
    (hcubic : ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) *
      ((B : A) - lam₃ • (1 : A)) = 0) (u : K) :
    baxterizedOfProj ![lam₁, lam₂, lam₃] (liLambda ![lam₁, lam₂, lam₃] (fun _ ↦ y)) (B : A) u =
      baxterizedThree ![lam₁, lam₂, lam₃] y (B : A) (((B⁻¹ : Aˣ) : A)) u := by
  refine baxterizedOfProj_three_eq ![lam₁, lam₂, lam₃] ?_ ?_ y (B : A) (((B⁻¹ : Aˣ) : A))
    hcubic B.mul_inv u
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> assumption

end BaxterizedThree

/-! ### 2. Cubic relations and rescaling to `BMW⁺` (`main.tex:1856-1865`) -/

section CubicRescaling

/-- Equivalence between the cubic eigenvalue relation `(B - λ₁)(B - λ₂)(B - λ₃) = 0` and the
inverse expansion `B^2 = (λ₁ + λ₂ + λ₃) B - (λ₁ λ₂ + λ₁ λ₃ + λ₂ λ₃) 1 + λ₁ λ₂ λ₃ B⁻¹`
(`main.tex:1856`) for any unit `B : Aˣ`. -/
theorem cubic_eq_inv_expansion {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (lam₁ lam₂ lam₃ : K) (B : Aˣ) :
    ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) *
        ((B : A) - lam₃ • (1 : A)) = 0 ↔
      (B : A) ^ 2 =
        (lam₁ + lam₂ + lam₃) • (B : A) -
          (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (1 : A) +
          (lam₁ * lam₂ * lam₃) • (((B⁻¹ : Aˣ) : A)) := by
  have hcubic :
      ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) * ((B : A) - lam₃ • (1 : A)) =
        (B : A) ^ 3 - (lam₁ + lam₂ + lam₃) • (B : A) ^ 2 +
          (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (B : A) -
          (lam₁ * lam₂ * lam₃) • (1 : A) := by
    simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      mul_one]; module
  constructor
  · intro h; rw [hcubic] at h
    have hm := congrArg (· * (((B⁻¹ : Aˣ) : A))) h
    have hB3 : (B : A) ^ 3 * (((B⁻¹ : Aˣ) : A)) = (B : A) ^ 2 := by
      rw [pow_succ, mul_assoc, Units.mul_inv, mul_one]
    have hB2 : (B : A) ^ 2 * (((B⁻¹ : Aˣ) : A)) = (B : A) := by
      rw [sq, mul_assoc, Units.mul_inv, mul_one]
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, zero_mul, hB3, hB2, Units.mul_inv] at hm
    exact eq_of_sub_eq_zero (by rw [← hm]; module)
  · intro h
    have hm := congrArg (· * (B : A)) h
    have hB2 : (B : A) ^ 2 * (B : A) = (B : A) ^ 3 := (pow_succ (B : A) 2).symm
    have hB1 : (B : A) * (B : A) = (B : A) ^ 2 := (sq (B : A)).symm
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hB2, hB1, Units.inv_mul] at hm
    rw [hcubic, hm]; module

/-- Repaired cubic rescaling (`main.tex:1858-1865`, correcting $m = (\lambda_1 + \lambda_2) k$ to
$m = (\lambda_1 + \lambda_2) / k$): for $k^2 = \lambda_1 \lambda_2$, $l = k / \lambda_3$,
$m = (\lambda_1 + \lambda_2) / k$, and $G = k^{-1} B$, the cubic relation for $B$ is equivalent to
$G^2 = (m + l^{-1}) G - (m l^{-1} + 1) I + l^{-1} G^{-1}$, and setting $E = m^{-1}(G + G^{-1}) - I$
gives the $\mathrm{BMW}^+$ ($\varepsilon = -1$) skein relation $G^{-1} + G = m(E + I)$. -/
theorem cubic_rescaled_to_bmwPlus {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {k lam₁ lam₂ lam₃ : K} (hk0 : k ≠ 0) (hk : k ^ 2 = lam₁ * lam₂) (hlam₃ : lam₃ ≠ 0)
    (hm : lam₁ + lam₂ ≠ 0) (B : Aˣ) :
    let l : K := k / lam₃
    let m : K := (lam₁ + lam₂) / k
    let G : A := k⁻¹ • (B : A)
    let GInv : A := k • (((B⁻¹ : Aˣ) : A))
    let E : A := m⁻¹ • (G + GInv) - (1 : A)
    (G * GInv = 1 ∧ GInv * G = 1) ∧
    (((B : A) ^ 2 =
        (lam₁ + lam₂ + lam₃) • (B : A) -
          (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (1 : A) +
          (lam₁ * lam₂ * lam₃) • (((B⁻¹ : Aˣ) : A))) ↔
      G ^ 2 = (m + l⁻¹) • G - (m * l⁻¹ + 1) • (1 : A) + l⁻¹ • GInv) ∧
    (GInv + G = m • (E + (1 : A))) ∧
    (GInv - (-1 : K) • G = m • (E - (-1 : K) • (1 : A))) := by
  intro l m G GInv E
  have hm0 : m ≠ 0 := div_ne_zero hm hk0
  have hGGInv : G * GInv = 1 := by
    simp only [G, GInv, smul_mul_smul_comm, inv_mul_cancel₀ hk0, Units.mul_inv, one_smul]
  have hGInvG : GInv * G = 1 := by
    simp only [G, GInv, smul_mul_smul_comm, mul_inv_cancel₀ hk0, Units.inv_mul, one_smul]
  have hG2 : (k ^ 2) • (G ^ 2) = (B : A) ^ 2 := by
    simp only [G, sq, smul_mul_smul_comm, smul_smul]
    rw [show k * k * (k⁻¹ * k⁻¹) = 1 by field_simp [hk0], one_smul]
  have hrhs :
      (k ^ 2) • ((m + l⁻¹) • G - (m * l⁻¹ + 1) • (1 : A) + l⁻¹ • GInv) =
        (lam₁ + lam₂ + lam₃) • (B : A) -
          (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (1 : A) +
          (lam₁ * lam₂ * lam₃) • (((B⁻¹ : Aˣ) : A)) := by
    have h1 : k ^ 2 * (m + l⁻¹) * k⁻¹ = lam₁ + lam₂ + lam₃ := by
      dsimp only [m, l]; field_simp [hk0, hlam₃]
    have h2 : k ^ 2 * (m * l⁻¹ + 1) = lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃ := by
      dsimp only [m, l]
      rw [show k ^ 2 * (((lam₁ + lam₂) / k) * (k / lam₃)⁻¹ + 1) =
        (lam₁ + lam₂) * lam₃ + k ^ 2 by field_simp [hk0, hlam₃], hk]
      ring
    have h3 : k ^ 2 * l⁻¹ * k = lam₁ * lam₂ * lam₃ := by
      dsimp only [l]
      rw [show k ^ 2 * (k / lam₃)⁻¹ * k = k ^ 2 * lam₃ by field_simp [hk0, hlam₃], hk]
    simp only [G, GInv, smul_add, smul_sub, smul_smul, ← mul_assoc]; rw [h1, h2, h3]
  have hiff :
      ((B : A) ^ 2 =
          (lam₁ + lam₂ + lam₃) • (B : A) -
            (lam₁ * lam₂ + lam₁ * lam₃ + lam₂ * lam₃) • (1 : A) +
            (lam₁ * lam₂ * lam₃) • (((B⁻¹ : Aˣ) : A))) ↔
        G ^ 2 = (m + l⁻¹) • G - (m * l⁻¹ + 1) • (1 : A) + l⁻¹ • GInv := by
    constructor
    · intro hB
      have hs := congrArg ((k ^ 2)⁻¹ • ·) (hG2.trans (hB.trans hrhs.symm))
      simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hk0), one_smul] using hs
    · intro hG; rw [← hG2, ← hrhs, hG]
  have hskein_plus : GInv + G = m • (E + (1 : A)) := by
    dsimp only [E]; rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ hm0, one_smul, add_comm]
  exact ⟨⟨hGGInv, hGInvG⟩, hiff, hskein_plus,
    by simpa only [neg_one_smul, sub_neg_eq_add] using hskein_plus⟩

end CubicRescaling

/-! ### 3. Full algebraic $n = 3$ Yang-Baxterization theorem on `IsSignedBMWGenerators` -/

section SignedBMWYangBaxterization

/-- Rewriting Li's $n = 3$ operator `baxterizedThree ![k1, k2, l⁻¹] y G G⁻¹ u` in the
`(G, 1, E)` basis using the signed $\mathrm{BMW}(\varepsilon)$ skein relation
`G⁻¹ - ε G = mParam (E - ε 1)`. -/
theorem baxterizedThree_eq_of_skein {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {ε mParam : K} {l : Kˣ} {G : Aˣ} {E : A} (heps : ε ^ 2 = 1)
    (hskein : (((G⁻¹ : Aˣ) : A)) - ε • (G : A) = mParam • (E - ε • (1 : A)))
    {k1 k2 : K} (hk_add : k1 + k2 = mParam) (hk_mul : k1 * k2 = -ε)
    (y : K → K) (u : K) :
    let γ : K := ε * k1 * ((l⁻¹ : Kˣ) : K)
    baxterizedThree ![k1, k2, ((l⁻¹ : Kˣ) : K)] y (G : A) (((G⁻¹ : Aˣ) : A)) u =
      ((1 - y u) * (1 - γ * y u)) • (G : A) +
        (mParam * y u * (1 - γ * y u)) • (1 : A) -
        (ε * mParam * γ * y u * (1 - y u)) • E := by
  intro γ
  have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp heps
  have hGinv : (((G⁻¹ : Aˣ) : A)) = ε • (G : A) + mParam • E - (ε * mParam) • (1 : A) := by
    rw [eq_add_of_sub_eq' hskein, smul_sub, smul_smul, mul_comm mParam ε, add_sub_assoc]
  have hk1 : k1 ≠ 0 := by
    intro hk10; rw [hk10, zero_mul] at hk_mul; rcases hε with rfl | rfl <;> norm_num at hk_mul
  have hk2_val : k2 = -ε / k1 := eq_div_of_mul_eq hk1 (by rw [mul_comm, hk_mul])
  have hm_val : mParam = k1 - ε / k1 := by rw [← hk_add, hk2_val]; ring
  simp only [baxterizedThree_apply, liThreeL_apply, liThreeM_apply, liThreeN_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hGinv]
  have hcG : (1 - y u) + (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * ε =
      (1 - y u) * (1 - γ * y u) := by dsimp only [γ]; ring
  have hc1 :
      (k1 + k2) * (k2 + ((l⁻¹ : Kˣ) : K)) * k2⁻¹ * y u -
          (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * (ε * mParam) =
        mParam * y u * (1 - γ * y u) := by
    dsimp only [γ]; rw [hm_val, hk2_val]; rcases hε with rfl | rfl <;> field_simp [hk1] <;> ring
  have hcE : (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * mParam =
      -(ε * mParam * γ * y u * (1 - y u)) := by
    dsimp only [γ]; rcases hε with rfl | rfl <;> ring
  calc (1 - y u) • (G : A) +
        ((k1 + k2) * (k2 + ((l⁻¹ : Kˣ) : K)) * k2⁻¹ * y u) • (1 : A) +
        (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) •
          (ε • (G : A) + mParam • E - (ε * mParam) • (1 : A))
      = ((1 - y u) + (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * ε) • (G : A) +
          ((k1 + k2) * (k2 + ((l⁻¹ : Kˣ) : K)) * k2⁻¹ * y u -
            (k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * (ε * mParam)) • (1 : A) +
          ((k1 * ((l⁻¹ : Kˣ) : K) * y u * (y u - 1)) * mParam) • E := by
        simp only [smul_sub, smul_add, smul_smul]; module
    _ = ((1 - y u) * (1 - γ * y u)) • (G : A) +
          (mParam * y u * (1 - γ * y u)) • (1 : A) -
          (ε * mParam * γ * y u * (1 - y u)) • E := by
        rw [hcG, hc1, hcE, neg_smul, ← sub_eq_add_neg]

private theorem signedBMW_mParam_delta_smul_E {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E) (k : Fin (p - 1)) :
    (mParam * delta) • E k =
      ((l : K) - ε * ((l⁻¹ : Kˣ) : K) + ε * mParam) • E k := by
  have hp := h.param_eq_of_E k
  calc (mParam * delta) • E k = (mParam * (delta - ε)) • E k + (ε * mParam) • E k := by
        rw [← add_smul]; congr 1; ring
    _ = ((l : K) - ε * ((l⁻¹ : Kˣ) : K)) • E k + (ε * mParam) • E k := by rw [← hp]
    _ = ((l : K) - ε * ((l⁻¹ : Kˣ) : K) + ε * mParam) • E k := (add_smul _ _ _).symm

private theorem signedBMW_G0_E1_E0 {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) :
    (G i : A) * E ⟨(i : ℕ) + 1, hi⟩ * E i =
      ε • ((G ⟨(i : ℕ) + 1, hi⟩ : A) * E i) +
        mParam • (E ⟨(i : ℕ) + 1, hi⟩ * E i) - (ε * mParam) • E i := by
  rw [h.cup_absorb_rev hi, h.skein_inv_eq ⟨(i : ℕ) + 1, hi⟩]
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]

private theorem signedBMW_E0_E1_G0 {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) :
    E i * E ⟨(i : ℕ) + 1, hi⟩ * (G i : A) =
      ε • (E i * (G ⟨(i : ℕ) + 1, hi⟩ : A)) +
        mParam • (E i * E ⟨(i : ℕ) + 1, hi⟩) - (ε * mParam) • E i := by
  rw [← h.cup_absorb_right_rev hi, h.skein_inv_eq ⟨(i : ℕ) + 1, hi⟩]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one]

private theorem signedBMW_G1_E0_E1 {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) :
    (G ⟨(i : ℕ) + 1, hi⟩ : A) * E i * E ⟨(i : ℕ) + 1, hi⟩ =
      ε • ((G i : A) * E ⟨(i : ℕ) + 1, hi⟩) +
        mParam • (E i * E ⟨(i : ℕ) + 1, hi⟩) -
        (ε * mParam) • E ⟨(i : ℕ) + 1, hi⟩ := by
  rw [h.cup_absorb hi, h.skein_inv_eq i]
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]

private theorem signedBMW_E1_E0_G1 {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) :
    E ⟨(i : ℕ) + 1, hi⟩ * E i * (G ⟨(i : ℕ) + 1, hi⟩ : A) =
      ε • (E ⟨(i : ℕ) + 1, hi⟩ * (G i : A)) +
        mParam • (E ⟨(i : ℕ) + 1, hi⟩ * E i) -
        (ε * mParam) • E ⟨(i : ℕ) + 1, hi⟩ := by
  rw [h.cup_absorb_left hi, h.skein_inv_eq i]
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one]

private theorem signedBMW_G_E_G_succ {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) :
    let G0 : A := (G i : A); let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let E0 : A := E i; let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    G1 * E0 * G1 =
      G0 * E1 * G0 + mParam • (G1 * E0 + E0 * G1 - G0 * E1 - E1 * G0) +
        (mParam ^ 2) • (E1 - E0) := by
  dsimp only
  let i1 : Fin (p - 1) := ⟨(i : ℕ) + 1, hi⟩
  let G0 : A := (G i : A); let G1 : A := (G i1 : A); let E0 : A := E i; let E1 : A := E i1
  have heps : ε * ε = 1 := by simpa only [sq] using h.eps_sq
  have hL :
      (ε • G0 + mParam • E0 - (ε * mParam) • (1 : A)) * E1 =
        ε • (G0 * E1) + mParam • (E0 * E1) - (ε * mParam) • E1 := by
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]
  have he2m : ε * (ε * mParam) = mParam := by rw [← mul_assoc, heps, one_mul]
  have hm_e : mParam * (ε * mParam) = ε * mParam ^ 2 := by ring
  have he_m : ε * mParam * ε = mParam := by calc ε * mParam * ε = (ε * ε) * mParam := by ring
    _ = mParam := by rw [heps, one_mul]
  have he_m2 : ε * mParam * (ε * mParam) = mParam ^ 2 := by
    calc ε * mParam * (ε * mParam) = (ε * ε) * mParam ^ 2 := by ring
      _ = mParam ^ 2 := by rw [heps, one_mul]
  have he_m2' : ε * (ε * mParam ^ 2) = mParam ^ 2 := by rw [← mul_assoc, heps, one_mul]
  have hLc : ε * mParam * mParam = ε * mParam ^ 2 := by ring
  rw [h.conj_swap hi, h.skein_inv_eq i, hL]
  simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_one]
  rw [signedBMW_G0_E1_E0 h hi, signedBMW_E0_E1_G0 h hi, h.tl.adj_succ hi]
  simp only [smul_sub, smul_add, smul_smul, heps, one_smul, he_m, he_m2, he2m, hm_e,
    mul_comm mParam ε, (sq mParam).symm, he_m2', hLc]
  module

private theorem signedBMW_triple_lhs_expand {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1)
    (au bu du aw bw cw av bv cv : K) :
    let G0 : A := (G i : A); let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let E0 : A := E i; let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    let cu : K := mParam * du; let li : K := ((l⁻¹ : Kˣ) : K); let lv : K := (l : K)
    let md : K := lv - ε * li + ε * mParam
    (au • (1 : A) + bu • G0 + cu • E0) * (aw • (1 : A) + bw • G1 + cw • E1) *
        (av • (1 : A) + bv • G0 + cv • E0) =
      (au * aw * av + bu * aw * bv * ε) • (1 : A) +
      (au * aw * bv + bu * aw * av + bu * aw * bv * mParam) • G0 +
      (au * bw * av) • G1 +
      (au * aw * cv - bu * aw * bv * ε * mParam * li + bu * aw * cv * li + cu * aw * av +
        cu * aw * bv * li + du * aw * cv * md + cu * bw * cv * lv - bu * cw * cv * ε * mParam -
        cu * cw * bv * ε * mParam + cu * cw * cv) • E0 +
      (au * cw * av) • E1 + (bu * bw * av) • (G0 * G1) + (au * bw * bv) • (G1 * G0) +
      (cu * bw * bv + cu * cw * av + cu * cw * bv * mParam) • (E0 * E1) +
      (bu * bw * cv + au * cw * cv + bu * cw * cv * mParam) • (E1 * E0) +
      (bu * cw * av) • (G0 * E1) + (au * cw * bv) • (E1 * G0) +
      (au * bw * cv + bu * cw * cv * ε) • (G1 * E0) +
      (cu * bw * av + cu * cw * bv * ε) • (E0 * G1) +
      (bu * bw * bv) • (G0 * G1 * G0) + (bu * cw * bv) • (G0 * E1 * G0) := by
  intro G0 G1 E0 E1 cu li lv md
  have hpair :
      (au • (1 : A) + bu • G0 + cu • E0) * (aw • (1 : A) + bw • G1 + cw • E1) =
        (au * aw) • (1 : A) + (bu * aw) • G0 + (cu * aw) • E0 + (au * bw) • G1 +
          (bu * bw) • (G0 * G1) + (cu * bw) • (E0 * G1) + (au * cw) • E1 +
          (bu * cw) • (G0 * E1) + (cu * cw) • (E0 * E1) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have hmd : (cv * (cu * aw * delta)) • E0 = (du * aw * cv * md) • E0 := by
    have hcalc : (cv * (cu * aw * delta)) • E0 = (du * aw * cv) • ((mParam * delta) • E0) := by
      simp only [cu, smul_smul]; congr 1; ring
    rw [hcalc, signedBMW_mParam_delta_smul_E h i, smul_smul]
  rw [hpair]
  have hG00 : G0 * G0 = ε • (1 : A) - (ε * mParam * li) • E0 + mParam • G0 :=
    h.fourCBSkein_three_term i
  have hG0E0 : G0 * E0 = li • E0 := h.curl_left i
  have hE0G0 : E0 * G0 = li • E0 := h.curl_right i
  have hE00 : E0 * E0 = delta • E0 := h.tl.sq i
  have hG01E0 : G0 * G1 * E0 = E1 * E0 := h.braid_absorb_left_rev hi
  have hE0G10 : E0 * G1 * G0 = E0 * E1 := h.braid_absorb_right hi
  have hE0G1E0 : E0 * G1 * E0 = lv • E0 := h.sandwich hi
  have hG0E1E0 : G0 * E1 * E0 = ε • (G1 * E0) + mParam • (E1 * E0) - (ε * mParam) • E0 :=
    signedBMW_G0_E1_E0 h hi
  have hE0E1G0 : E0 * E1 * G0 = ε • (E0 * G1) + mParam • (E0 * E1) - (ε * mParam) • E0 :=
    signedBMW_E0_E1_G0 h hi
  have hE0E1E0 : E0 * E1 * E0 = E0 := h.tl.adj_succ hi
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    hG00, hG0E0, hE0G0, hE00, hG01E0, hE0G10, hE0G1E0, hG0E1E0, hE0E1G0, hE0E1E0]
  simp only [smul_sub, smul_add, smul_smul]
  rw [show (cv * (cu * aw * delta)) • E0 = (du * aw * cv * md) • E0 from hmd]
  module

private theorem signedBMW_triple_rhs_expand {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1)
    (av bv dv aw bw cw au bu cu : K) :
    let G0 : A := (G i : A); let G1 : A := (G ⟨(i : ℕ) + 1, hi⟩ : A)
    let E0 : A := E i; let E1 : A := E ⟨(i : ℕ) + 1, hi⟩
    let cv : K := mParam * dv; let li : K := ((l⁻¹ : Kˣ) : K); let lv : K := (l : K)
    let md : K := lv - ε * li + ε * mParam
    (av • (1 : A) + bv • G1 + cv • E1) * (aw • (1 : A) + bw • G0 + cw • E0) *
        (au • (1 : A) + bu • G1 + cu • E1) =
      (av * aw * au + bv * aw * bu * ε) • (1 : A) + (av * bw * au) • G0 +
      (av * aw * bu + bv * aw * au + bv * aw * bu * mParam) • G1 +
      (av * cw * au - bv * cw * bu * mParam ^ 2) • E0 +
      (av * aw * cu - bv * aw * bu * ε * mParam * li + bv * aw * cu * li + cv * aw * au +
        cv * aw * bu * li + dv * aw * cu * md + cv * bw * cu * lv - bv * cw * cu * ε * mParam -
        cv * cw * bu * ε * mParam + cv * cw * cu + bv * cw * bu * mParam ^ 2) • E1 +
      (av * bw * bu) • (G0 * G1) + (bv * bw * au) • (G1 * G0) +
      (bv * bw * cu + av * cw * cu + bv * cw * cu * mParam) • (E0 * E1) +
      (cv * bw * bu + cv * cw * au + cv * cw * bu * mParam) • (E1 * E0) +
      (av * bw * cu + bv * cw * cu * ε - bv * cw * bu * mParam) • (G0 * E1) +
      (cv * bw * au + cv * cw * bu * ε - bv * cw * bu * mParam) • (E1 * G0) +
      (bv * cw * au + bv * cw * bu * mParam) • (G1 * E0) +
      (av * cw * bu + bv * cw * bu * mParam) • (E0 * G1) +
      (bv * bw * bu) • (G0 * G1 * G0) + (bv * cw * bu) • (G0 * E1 * G0) := by
  intro G0 G1 E0 E1 cv li lv md
  let i1 : Fin (p - 1) := ⟨(i : ℕ) + 1, hi⟩
  have hpair :
      (av • (1 : A) + bv • G1 + cv • E1) * (aw • (1 : A) + bw • G0 + cw • E0) =
        (av * aw) • (1 : A) + (bv * aw) • G1 + (cv * aw) • E1 + (av * bw) • G0 +
          (bv * bw) • (G1 * G0) + (cv * bw) • (E1 * G0) + (av * cw) • E0 +
          (bv * cw) • (G1 * E0) + (cv * cw) • (E1 * E0) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have hmd : (cu * (cv * aw * delta)) • E1 = (dv * aw * cu * md) • E1 := by
    have hcalc : (cu * (cv * aw * delta)) • E1 = (dv * aw * cu) • ((mParam * delta) • E1) := by
      simp only [cv, smul_smul]; congr 1; ring
    rw [hcalc, signedBMW_mParam_delta_smul_E h i1, smul_smul]
  rw [hpair]
  have hG11 : G1 * G1 = ε • (1 : A) - (ε * mParam * li) • E1 + mParam • G1 :=
    h.fourCBSkein_three_term i1
  have hG1E1 : G1 * E1 = li • E1 := h.curl_left i1
  have hE1G1 : E1 * G1 = li • E1 := h.curl_right i1
  have hE11 : E1 * E1 = delta • E1 := h.tl.sq i1
  have hG101 : G1 * G0 * G1 = G0 * G1 * G0 := h.braid_succ hi
  have hG10E1 : G1 * G0 * E1 = E0 * E1 := h.braid_absorb_left hi
  have hE1G01 : E1 * G0 * G1 = E1 * E0 := h.braid_absorb_right_rev hi
  have hE1G0E1 : E1 * G0 * E1 = lv • E1 := h.sandwich_rev hi
  have hG1E0G1 : G1 * E0 * G1 =
      G0 * E1 * G0 + mParam • (G1 * E0 + E0 * G1 - G0 * E1 - E1 * G0) +
        (mParam ^ 2) • (E1 - E0) := signedBMW_G_E_G_succ h hi
  have hG1E0E1 : G1 * E0 * E1 = ε • (G0 * E1) + mParam • (E0 * E1) - (ε * mParam) • E1 :=
    signedBMW_G1_E0_E1 h hi
  have hE1E0G1 : E1 * E0 * G1 = ε • (E1 * G0) + mParam • (E1 * E0) - (ε * mParam) • E1 :=
    signedBMW_E1_E0_G1 h hi
  have hE1E0E1 : E1 * E0 * E1 = E1 := h.tl.adj_pred hi
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    hG11, hG1E1, hE1G1, hE11, hG101, hG10E1, hE1G01, hE1G0E1, hG1E0G1, hG1E0E1, hE1E0G1, hE1E0E1]
  simp only [smul_sub, smul_add, smul_smul]
  rw [show (cu * (cv * aw * delta)) • E1 = (dv * aw * cu * md) • E1 from hmd]
  module

private theorem smul_add15_eq {K A : Type*} [Ring K] [AddCommMonoid A] [Module K A]
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13
      a14 b14 a15 b15 : K} {w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : A}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5)
    (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10)
    (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15) :
    a1 • w1 + a2 • w2 + a3 • w3 + a4 • w4 + a5 • w5 + a6 • w6 + a7 • w7 + a8 • w8 +
      a9 • w9 + a10 • w10 + a11 • w11 + a12 • w12 + a13 • w13 + a14 • w14 + a15 • w15 =
    b1 • w1 + b2 • w2 + b3 • w3 + b4 • w4 + b5 • w5 + b6 • w6 + b7 • w7 + b8 • w8 +
      b9 • w9 + b10 • w10 + b11 • w11 + b12 • w12 + b13 • w13 + b14 • w14 + b15 • w15 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

private theorem signedBMW_poly_coeff4 {K : Type*} [CommRing K] [IsDomain K]
    (ε k1 k2 m lv li yu yv : K) (hε : ε ^ 2 = 1) (hl : lv * li = 1)
    (hm : k1 + k2 = m) (hk : k1 * k2 = -ε) :
    let γ : K := ε * k1 * li
    let aFn : K → K := fun t ↦ m * t * (1 - γ * t)
    let bFn : K → K := fun t ↦ (1 - t) * (1 - γ * t)
    let dFn : K → K := fun t ↦ -(ε * γ * t * (1 - t))
    let cFn : K → K := fun t ↦ m * dFn t
    let md : K := lv - ε * li + ε * m
    (aFn yu * aFn (yu * yv) * cFn yv - bFn yu * aFn (yu * yv) * bFn yv * ε * m * li +
      bFn yu * aFn (yu * yv) * cFn yv * li + cFn yu * aFn (yu * yv) * aFn yv +
      cFn yu * aFn (yu * yv) * bFn yv * li + dFn yu * aFn (yu * yv) * cFn yv * md +
      cFn yu * bFn (yu * yv) * cFn yv * lv - bFn yu * cFn (yu * yv) * cFn yv * ε * m -
      cFn yu * cFn (yu * yv) * bFn yv * ε * m + cFn yu * cFn (yu * yv) * cFn yv) =
      aFn yv * cFn (yu * yv) * aFn yu - bFn yv * cFn (yu * yv) * bFn yu * m ^ 2 := by
  intro γ aFn bFn dFn cFn md
  dsimp only [aFn, bFn, cFn, dFn, md, γ]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> rw [← hm]
  · linear_combination
      (k1 ^ 2 * (k1 + k2) ^ 2 * li * yu * yv * (1 - yu) * (1 - yv) * (1 - k1 * li * yu * yv)) *
        hl -
      ((k1 + k2) ^ 2 * li * yu * yv * (1 - yu) * (1 - yv) * (1 - k1 * li * yu * yv)) * hk
  · linear_combination
      (k1 ^ 2 * (k1 + k2) ^ 2 * li * yu * yv * (1 - yu) * (1 - yv) * (1 + k1 * li * yu * yv)) *
        hl -
      ((k1 + k2) ^ 2 * li * yu * yv * (1 - yu) * (1 - yv) * (1 + k1 * li * yu * yv)) * hk

private theorem signedBMW_poly_coeff_checks {K : Type*} [CommRing K] [IsDomain K]
    (ε k1 k2 m lv li yu yv : K) (hε : ε ^ 2 = 1) (hl : lv * li = 1)
    (hm : k1 + k2 = m) (hk : k1 * k2 = -ε) :
    let γ : K := ε * k1 * li
    let aFn : K → K := fun t ↦ m * t * (1 - γ * t)
    let bFn : K → K := fun t ↦ (1 - t) * (1 - γ * t)
    let dFn : K → K := fun t ↦ -(ε * γ * t * (1 - t))
    let cFn : K → K := fun t ↦ m * dFn t
    let md : K := lv - ε * li + ε * m
    (aFn yu * aFn (yu * yv) * cFn yv - bFn yu * aFn (yu * yv) * bFn yv * ε * m * li +
      bFn yu * aFn (yu * yv) * cFn yv * li + cFn yu * aFn (yu * yv) * aFn yv +
      cFn yu * aFn (yu * yv) * bFn yv * li + dFn yu * aFn (yu * yv) * cFn yv * md +
      cFn yu * bFn (yu * yv) * cFn yv * lv - bFn yu * cFn (yu * yv) * cFn yv * ε * m -
      cFn yu * cFn (yu * yv) * bFn yv * ε * m + cFn yu * cFn (yu * yv) * cFn yv =
      aFn yv * cFn (yu * yv) * aFn yu - bFn yv * cFn (yu * yv) * bFn yu * m ^ 2) ∧
    (aFn yu * cFn (yu * yv) * aFn yv =
      aFn yv * aFn (yu * yv) * cFn yu - bFn yv * aFn (yu * yv) * bFn yu * ε * m * li +
      bFn yv * aFn (yu * yv) * cFn yu * li + cFn yv * aFn (yu * yv) * aFn yu +
      cFn yv * aFn (yu * yv) * bFn yu * li + dFn yv * aFn (yu * yv) * cFn yu * md +
      cFn yv * bFn (yu * yv) * cFn yu * lv - bFn yv * cFn (yu * yv) * cFn yu * ε * m -
      cFn yv * cFn (yu * yv) * bFn yu * ε * m + cFn yv * cFn (yu * yv) * cFn yu +
      bFn yv * cFn (yu * yv) * bFn yu * m ^ 2) ∧
    (bFn yu * cFn (yu * yv) * aFn yv =
      aFn yv * bFn (yu * yv) * cFn yu + bFn yv * cFn (yu * yv) * cFn yu * ε -
        bFn yv * cFn (yu * yv) * bFn yu * m) ∧
    (aFn yu * cFn (yu * yv) * bFn yv =
      cFn yv * bFn (yu * yv) * aFn yu + cFn yv * cFn (yu * yv) * bFn yu * ε -
        bFn yv * cFn (yu * yv) * bFn yu * m) ∧
    (aFn yu * bFn (yu * yv) * cFn yv + bFn yu * cFn (yu * yv) * cFn yv * ε =
      bFn yv * cFn (yu * yv) * aFn yu + bFn yv * cFn (yu * yv) * bFn yu * m) ∧
    (cFn yu * bFn (yu * yv) * aFn yv + cFn yu * cFn (yu * yv) * bFn yv * ε =
      aFn yv * cFn (yu * yv) * bFn yu + bFn yv * cFn (yu * yv) * bFn yu * m) := by
  refine ⟨signedBMW_poly_coeff4 ε k1 k2 m lv li yu yv hε hl hm hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hswap := signedBMW_poly_coeff4 ε k1 k2 m lv li yv yu hε hl hm hk
    dsimp only at hswap ⊢; rw [mul_comm yv yu] at hswap; linear_combination -hswap
  all_goals rcases sq_eq_one_iff.mp hε with rfl | rfl <;> ring

private theorem signedBMW_baxterized_adj_ybe {K A : Type*} [CommRing K] [IsDomain K]
    [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {k1 k2 : K} (hk_add : k1 + k2 = mParam) (hk_mul : k1 * k2 = -ε)
    {i : Fin (p - 1)} (hi : (i : ℕ) + 1 < p - 1) (yu yv : K) :
    let γ : K := ε * k1 * ((l⁻¹ : Kˣ) : K)
    let op := fun (k : Fin (p - 1)) (t : K) ↦
      ((1 - t) * (1 - γ * t)) • (G k : A) + (mParam * t * (1 - γ * t)) • (1 : A) -
        (ε * mParam * γ * t * (1 - t)) • E k
    op i yu * op ⟨(i : ℕ) + 1, hi⟩ (yu * yv) * op i yv =
      op ⟨(i : ℕ) + 1, hi⟩ yv * op i (yu * yv) * op ⟨(i : ℕ) + 1, hi⟩ yu := by
  intro γ op
  let i1 : Fin (p - 1) := ⟨(i : ℕ) + 1, hi⟩
  let aFn : K → K := fun t ↦ mParam * t * (1 - γ * t)
  let bFn : K → K := fun t ↦ (1 - t) * (1 - γ * t)
  let dFn : K → K := fun t ↦ -(ε * γ * t * (1 - t))
  let cFn : K → K := fun t ↦ mParam * dFn t
  have hop : ∀ k t, op k t = aFn t • (1 : A) + bFn t • (G k : A) + cFn t • E k := fun k t ↦ by
    simp only [op, aFn, bFn, cFn, dFn, mul_smul]; module
  rw [hop i yu, hop i1 (yu * yv), hop i yv, hop i1 yv, hop i (yu * yv), hop i1 yu]
  rw [signedBMW_triple_lhs_expand h hi (aFn yu) (bFn yu) (dFn yu)
        (aFn (yu * yv)) (bFn (yu * yv)) (cFn (yu * yv)) (aFn yv) (bFn yv) (cFn yv),
      signedBMW_triple_rhs_expand h hi (aFn yv) (bFn yv) (dFn yv)
        (aFn (yu * yv)) (bFn (yu * yv)) (cFn (yu * yv)) (aFn yu) (bFn yu) (cFn yu)]
  have hl : (l : K) * ((l⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨hc4, hc5, hc10, hc11, hc12, hc13⟩ :=
    signedBMW_poly_coeff_checks ε k1 k2 mParam (l : K) ((l⁻¹ : Kˣ) : K) yu yv
      h.eps_sq hl hk_add hk_mul
  refine smul_add15_eq (by ring) (by ring) (by ring) hc4 hc5 (by ring) (by ring) (by ring)
    (by ring) hc10 hc11 hc12 hc13 (by ring) (by ring)

private theorem signedBMW_far_comm_mSmulE {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {i j : Fin (p - 1)} (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (G i : A) * (mParam • E j) = (mParam • E j) * (G i : A) ∧
      (mParam • E i) * (G j : A) = (G j : A) * (mParam • E i) := by
  have hmE : ∀ k : Fin (p - 1),
      mParam • E k = (((G k)⁻¹ : Aˣ) : A) - ε • (G k : A) + (ε * mParam) • (1 : A) := by
    intro k; rw [h.skein_inv_eq k]; module
  have hGG : (G i : A) * (G j : A) = (G j : A) * (G i : A) := h.braid_comm hij
  have hGi_inv_Gj : (((G i)⁻¹ : Aˣ) : A) * (G j : A) = (G j : A) * (((G i)⁻¹ : Aˣ) : A) := by
    calc (((G i)⁻¹ : Aˣ) : A) * (G j : A)
        = (((G i)⁻¹ : Aˣ) : A) * (((G j : A) * (G i : A)) * (((G i)⁻¹ : Aˣ) : A)) := by
            simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = (((G i)⁻¹ : Aˣ) : A) * (((G i : A) * (G j : A)) * (((G i)⁻¹ : Aˣ) : A)) := by
            rw [← hGG]
      _ = (G j : A) * (((G i)⁻¹ : Aˣ) : A) := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  have hGi_Gj_inv : (G i : A) * (((G j)⁻¹ : Aˣ) : A) = (((G j)⁻¹ : Aˣ) : A) * (G i : A) := by
    calc (G i : A) * (((G j)⁻¹ : Aˣ) : A)
        = ((((G j)⁻¹ : Aˣ) : A) * (G j : A)) * ((G i : A) * (((G j)⁻¹ : Aˣ) : A)) := by
            rw [Units.inv_mul, one_mul]
      _ = (((G j)⁻¹ : Aˣ) : A) * (((G i : A) * (G j : A)) * (((G j)⁻¹ : Aˣ) : A)) := by
            rw [hGG]; simp only [mul_assoc]
      _ = (((G j)⁻¹ : Aˣ) : A) * (G i : A) := by simp only [mul_assoc, Units.mul_inv, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hmE j]; simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, hGG, hGi_Gj_inv]
  · rw [hmE i]; simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, hGG, hGi_inv_Gj]

/-- Full algebraic $n = 3$ Yang-Baxterization theorem (`main.tex:1845-1870`): for ANY signed
$\mathrm{BMW}(\varepsilon)$ algebra generators `(G, E)` over any field `K`, any two roots
`k1, k2 : K` of the quadratic Hecke factor (`k1 + k2 = mParam`, `k1 * k2 = -ε`), and any
multiplicative spectral function `y (u + v) = y u * y v`, Li's $n = 3$ Baxterized operators
`baxterizedThree ![k1, k2, (l⁻¹ : Kˣ)] y (G i) (G i)⁻¹ u` satisfy `SatisfiesAbstractBraidYBE`. -/
theorem isSignedBMWGenerators_baxterizedThree_ybe {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ} {E : Fin (p - 1) → A}
    (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {k1 k2 : K} (hk_add : k1 + k2 = mParam) (hk_mul : k1 * k2 = -ε)
    (y : K → K) (hy : ∀ u v : K, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![k1, k2, ((l⁻¹ : Kˣ) : K)] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) := by
  let γ : K := ε * k1 * ((l⁻¹ : Kˣ) : K)
  let ME : Fin (p - 1) → A := fun k ↦ mParam • E k
  let op := fun (k : Fin (p - 1)) (t : K) ↦
    ((1 - t) * (1 - γ * t)) • (G k : A) + (mParam * t * (1 - γ * t)) • (1 : A) -
      (ε * γ * t * (1 - t)) • ME k
  have hrewrite : ∀ (k : Fin (p - 1)) (t : K),
      baxterizedThree ![k1, k2, ((l⁻¹ : Kˣ) : K)] y (G k : A) (((G k)⁻¹ : Aˣ) : A) t =
        op k (y t) := by
    intro k t
    rw [baxterizedThree_eq_of_skein h.eps_sq (h.skein k) hk_add hk_mul y t]
    simp only [op, ME, smul_smul]; congr 2; ring
  simp_rw [hrewrite]
  rw [satisfiesAbstractBraidYBE_iff]
  constructor
  · intro i j u v hij
    have hGG : (G i : A) * (G j : A) = (G j : A) * (G i : A) := h.braid_comm hij
    have hEE : ME i * ME j = ME j * ME i := by simp only [ME, smul_mul_smul_comm, h.tl.comm hij]
    have hcomm := signedBMW_far_comm_mSmulE h hij
    have hGE : (G i : A) * ME j = ME j * (G i : A) := hcomm.1
    have hEG : ME i * (G j : A) = (G j : A) * ME i := hcomm.2
    simp only [op, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hGG, hEE, hGE, hEG]
    module
  · intro i j u v hij
    rw [hy u v]
    rcases hij with hij | hij
    · have hi1 : (i : ℕ) + 1 < p - 1 := by omega
      have hj : j = ⟨(i : ℕ) + 1, hi1⟩ := Fin.ext hij.symm
      subst hj
      simpa only [op, ME, smul_smul, show ∀ x : K, ε * γ * x * (1 - x) * mParam =
        ε * mParam * γ * x * (1 - x) by intro x; ring] using
        signedBMW_baxterized_adj_ybe h hk_add hk_mul hi1 (y u) (y v)
    · have hj1 : (j : ℕ) + 1 < p - 1 := by omega
      have hi : i = ⟨(j : ℕ) + 1, hj1⟩ := Fin.ext hij.symm
      subst hi
      rw [mul_comm (y u) (y v)]
      simpa only [op, ME, smul_smul, show ∀ x : K, ε * γ * x * (1 - x) * mParam =
        ε * mParam * γ * x * (1 - x) by intro x; ring] using
        (signedBMW_baxterized_adj_ybe h hk_add hk_mul hj1 (y v) (y u)).symm

/-- All four adjacent eigenvalue orderings `![k1, k2, l⁻¹]`, `![k2, k1, l⁻¹]`,
`![l⁻¹, k1, k2]`, and `![l⁻¹, k2, k1]` satisfy `SatisfiesAbstractBraidYBE` in any signed
$\mathrm{BMW}(\varepsilon)$ algebra. -/
theorem isSignedBMWGenerators_baxterizedThree_adjacent_ybe {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {p : ℕ} {ε mParam delta : K} {l : Kˣ} {G : Fin (p - 1) → Aˣ}
    {E : Fin (p - 1) → A} (h : IsSignedBMWGenerators p ε mParam delta l G E)
    {k1 k2 : K} (hk_add : k1 + k2 = mParam) (hk_mul : k1 * k2 = -ε)
    (y : K → K) (hy : ∀ u v : K, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![k1, k2, ((l⁻¹ : Kˣ) : K)] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) ∧
    SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![k2, k1, ((l⁻¹ : Kˣ) : K)] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) ∧
    SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![((l⁻¹ : Kˣ) : K), k1, k2] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) ∧
    SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![((l⁻¹ : Kˣ) : K), k2, k1] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) := by
  have hk_add' : k2 + k1 = mParam := by rw [add_comm, hk_add]
  have hk_mul' : k2 * k1 = -ε := by rw [mul_comm, hk_mul]
  have h1 := isSignedBMWGenerators_baxterizedThree_ybe h hk_add hk_mul y hy
  have h2 := isSignedBMWGenerators_baxterizedThree_ybe h hk_add' hk_mul' y hy
  have h3 : SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![((l⁻¹ : Kˣ) : K), k1, k2] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) := by
    simpa only [baxterizedThree_rev_eq] using h2
  have h4 : SatisfiesAbstractBraidYBE p
      (fun i u ↦ baxterizedThree ![((l⁻¹ : Kˣ) : K), k2, k1] y (G i : A)
        (((G i)⁻¹ : Aˣ) : A) u) := by
    simpa only [baxterizedThree_rev_eq] using h1
  exact ⟨h1, h2, h3, h4⟩

end SignedBMWYangBaxterization

/-! ### 4. Matrix witnesses and permutation sharpness (`main.tex:1870`) -/

section MatrixSharpness

private theorem coe_units_map_ringHom {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (u : Aˣ) :
    ((Units.map f.toMonoidHom u : Bˣ) : B) = f (u : A) := (rfl)

private theorem coe_units_map_ringHom_inv {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (u : Aˣ) :
    (((Units.map f.toMonoidHom u)⁻¹ : Bˣ) : B) = f ((u⁻¹ : Aˣ) : A) := (rfl)

/-- Functorial pushforward of `IsSignedBMWGenerators` along a scalar ring homomorphism `φ` and
compatible algebra ring homomorphism `f`. -/
theorem IsSignedBMWGenerators.map_ringHom {K L A B : Type*} [CommRing K] [CommRing L]
    [Ring A] [Ring B] [Algebra K A] [Algebra L B] {m : ℕ} {ε mParam delta : K} {l : Kˣ}
    {G : Fin (m - 1) → Aˣ} {E : Fin (m - 1) → A}
    (h : IsSignedBMWGenerators m ε mParam delta l G E) (φ : K →+* L) (f : A →+* B)
    (hsmul : ∀ (c : K) (a : A), f (c • a) = φ c • f a) :
    IsSignedBMWGenerators m (φ ε) (φ mParam) (φ delta) (Units.map φ.toMonoidHom l)
      (fun i ↦ Units.map f.toMonoidHom (G i)) (fun i ↦ f (E i)) where
  eps_sq := by rw [← map_pow, h.eps_sq, map_one]
  braid := fun {i j} ↦ ⟨
    fun hij ↦ by
      simpa only [coe_units_map_ringHom, ← map_mul] using congrArg f (h.braid_comm hij),
    fun hij ↦ by
      simpa only [coe_units_map_ringHom, ← map_mul] using congrArg f (h.braid_adj hij)⟩
  tl := ⟨
    fun hij ↦ by simpa only [← map_mul] using congrArg f (h.tl.comm hij),
    fun hij ↦ by simpa only [← map_mul] using congrArg f (h.tl.adj hij),
    fun i ↦ by simpa only [← map_mul, hsmul] using congrArg f (h.tl.sq i)⟩
  skein i := by
    have hs := congrArg f (h.skein i)
    simpa only [coe_units_map_ringHom_inv, coe_units_map_ringHom, map_sub, hsmul, map_one]
      using hs
  braid_absorb_left hi := by
    simpa only [coe_units_map_ringHom, ← map_mul] using congrArg f (h.braid_absorb_left hi)
  braid_absorb_right hi := by
    simpa only [coe_units_map_ringHom, ← map_mul] using congrArg f (h.braid_absorb_right hi)
  conj_swap hi := by
    simpa only [coe_units_map_ringHom, coe_units_map_ringHom_inv, ← map_mul] using
      congrArg f (h.conj_swap hi)
  cup_absorb hi := by
    simpa only [coe_units_map_ringHom, coe_units_map_ringHom_inv, ← map_mul] using
      congrArg f (h.cup_absorb hi)
  curl_left i := by
    simpa only [coe_units_map_ringHom, ← map_mul, hsmul, coe_units_map_ringHom_inv] using
      congrArg f (h.curl_left i)
  curl_right i := by
    simpa only [coe_units_map_ringHom, ← map_mul, hsmul, coe_units_map_ringHom_inv] using
      congrArg f (h.curl_right i)
  sandwich hi := by
    simpa only [coe_units_map_ringHom, ← map_mul, hsmul] using congrArg f (h.sandwich hi)

/-- `3×3` rational $\mathrm{BMW}'$ witness (`q = 2, -q⁻¹ = -1/2, l⁻¹ = 1/3`) satisfies
`SatisfiesAbstractBraidYBE` for all four adjacent eigenvalue orderings. -/
theorem bmwPrime3x3_baxterizedThree_ybe (y : ℚ → ℚ) (hy : ∀ u v : ℚ, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![2, -1 / 2, 1 / 3] y
        (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPrimeGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![-1 / 2, 2, 1 / 3] y
        (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPrimeGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, 2, -1 / 2] y
        (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPrimeGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, -1 / 2, 2] y
        (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPrimeGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) := by
  have hbmw := isBMWPrimeGenerators_iff.mp bmwPrime3x3_isBMWPrime
  simpa only [coe_bmwPrimeL_inv] using
    isSignedBMWGenerators_baxterizedThree_adjacent_ybe hbmw
      (k1 := (2 : ℚ)) (k2 := (-1 / 2 : ℚ)) (by norm_num) (by norm_num) y hy

/-- `3×3` rational $\mathrm{BMW}^+$ witness (`k₁ = 2, k₂ = 1/2, l⁻¹ = 5/4`) satisfies
`SatisfiesAbstractBraidYBE` for all four adjacent eigenvalue orderings. -/
theorem bmwPlus3x3_baxterizedThree_ybe (y : ℚ → ℚ) (hy : ∀ u v : ℚ, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![2, 1 / 2, 5 / 4] y
        (bmwPlusGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPlusGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 2, 2, 5 / 4] y
        (bmwPlusGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPlusGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![5 / 4, 2, 1 / 2] y
        (bmwPlusGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPlusGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![5 / 4, 1 / 2, 2] y
        (bmwPlusGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
        (((bmwPlusGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ) u) := by
  have hbmw := isBMWPlusGenerators_iff.mp bmwPlus3x3_isBMWPlus
  simpa only [coe_bmwPlusL_inv] using
    isSignedBMWGenerators_baxterizedThree_adjacent_ybe hbmw
      (k1 := (2 : ℚ)) (k2 := (1 / 2 : ℚ)) (by norm_num) (by norm_num) y hy

/-- `5×5` block-diagonal rational $\mathrm{BMW}'$ witness satisfies `SatisfiesAbstractBraidYBE`
for all four adjacent eigenvalue orderings. -/
theorem bmwPrime5x5_baxterizedThree_ybe (y : ℚ → ℚ) (hy : ∀ u v : ℚ, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![2, -1 / 2, 1 / 3] y
        (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ)
        (((bmwPrime5x5GUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![-1 / 2, 2, 1 / 3] y
        (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ)
        (((bmwPrime5x5GUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, 2, -1 / 2] y
        (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ)
        (((bmwPrime5x5GUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, -1 / 2, 2] y
        (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ)
        (((bmwPrime5x5GUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) u) := by
  have hbmw := isBMWPrimeGenerators_iff.mp bmwPrime5x5_isBMWPrime
  simpa only [coe_bmwPrimeL_inv] using
    isSignedBMWGenerators_baxterizedThree_adjacent_ybe hbmw
      (k1 := (2 : ℚ)) (k2 := (-1 / 2 : ℚ)) (by norm_num) (by norm_num) y hy

/-- Real pushforward of the `5×5` block-diagonal $\mathrm{BMW}'$ unit generators via
`Rat.castHom ℝ`, allowing non-constant multiplicative spectral functions such as `Real.exp`. -/
noncomputable def bmwPrime5x5RealGUnit :
    Fin 2 → (Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)ˣ :=
  fun i ↦ Units.map ((Rat.castHom ℝ).mapMatrix).toMonoidHom (bmwPrime5x5GUnit i)

theorem bmwPrime5x5RealGUnit_def :
    bmwPrime5x5RealGUnit =
      fun i ↦ Units.map ((Rat.castHom ℝ).mapMatrix).toMonoidHom (bmwPrime5x5GUnit i) := (rfl)

@[simp]
theorem bmwPrime5x5RealGUnit_apply (i : Fin 2) :
    (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) =
      (Rat.castHom ℝ).mapMatrix (bmwPrime5x5GUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) :=
  (rfl)

/-- Real pushforward of the `5×5` block-diagonal $\mathrm{BMW}'$ Temperley--Lieb generators. -/
noncomputable def bmwPrime5x5RealE : Fin 2 → Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fun i ↦ (Rat.castHom ℝ).mapMatrix (bmwPrime5x5E i)

theorem bmwPrime5x5RealE_def :
    bmwPrime5x5RealE = fun i ↦ (Rat.castHom ℝ).mapMatrix (bmwPrime5x5E i) := (rfl)

@[simp]
theorem bmwPrime5x5RealE_apply (i : Fin 2) :
    bmwPrime5x5RealE i = (Rat.castHom ℝ).mapMatrix (bmwPrime5x5E i) := (rfl)

/-- Real pushforward of `bmwPrimeL` (`l = 3`). -/
noncomputable def bmwPrimeRealL : ℝˣ := Units.map (Rat.castHom ℝ).toMonoidHom bmwPrimeL

@[simp]
theorem coe_bmwPrimeRealL : (bmwPrimeRealL : ℝ) = 3 := by
  simp [bmwPrimeRealL, coe_bmwPrimeL]

theorem coe_bmwPrimeRealL_inv : ((bmwPrimeRealL⁻¹ : ℝˣ) : ℝ) = 1 / 3 := by
  rw [Units.val_inv_eq_inv_val, coe_bmwPrimeRealL]; norm_num

/-- The `5×5` real block-diagonal representation satisfies `IsBMWPrimeGenerators` over `ℝ`. -/
theorem bmwPrime5x5Real_isBMWPrime :
    IsBMWPrimeGenerators 3 (3 / 2 : ℝ) (25 / 9 : ℝ) bmwPrimeRealL
      bmwPrime5x5RealGUnit bmwPrime5x5RealE := by
  rw [isBMWPrimeGenerators_iff]
  have hbmw := isBMWPrimeGenerators_iff.mp bmwPrime5x5_isBMWPrime
  have hmap := hbmw.map_ringHom (Rat.castHom ℝ) ((Rat.castHom ℝ).mapMatrix) (fun c M ↦ by
    ext a b; simp [RingHom.mapMatrix_apply])
  have hnum1 : Rat.castHom ℝ (1 : ℚ) = (1 : ℝ) := by norm_num
  have hnum2 : Rat.castHom ℝ (3 / 2 : ℚ) = (3 / 2 : ℝ) := by norm_num
  have hnum3 : Rat.castHom ℝ (25 / 9 : ℚ) = (25 / 9 : ℝ) := by norm_num
  rwa [hnum1, hnum2, hnum3] at hmap

/-- On the `5×5` real $\mathrm{BMW}'$ witness, all four adjacent eigenvalue orderings satisfy
`SatisfiesAbstractBraidYBE` for any multiplicative spectral function `y : ℝ → ℝ` (in particular
`y = Real.exp`). -/
theorem bmwPrime5x5Real_baxterizedThree_ybe (y : ℝ → ℝ) (hy : ∀ u v : ℝ, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![2, -1 / 2, 1 / 3] y
        (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
        (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![-1 / 2, 2, 1 / 3] y
        (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
        (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, 2, -1 / 2] y
        (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
        (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) u) ∧
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedThree ![1 / 3, -1 / 2, 2] y
        (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
        (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) u) := by
  have hbmw := isBMWPrimeGenerators_iff.mp bmwPrime5x5Real_isBMWPrime
  simpa only [coe_bmwPrimeRealL_inv] using
    isSignedBMWGenerators_baxterizedThree_adjacent_ybe hbmw
      (k1 := (2 : ℝ)) (k2 := (-1 / 2 : ℝ)) (by norm_num) (by norm_num) y hy

private theorem heckeReal_nonadjacent_entry_diff (y : ℝ → ℝ) (u : ℝ)
    (h2u : y (u + u) = y u * y u) :
    let h0 : Matrix (Fin 2) (Fin 2) ℝ :=
      (Rat.castHom ℝ).mapMatrix (heckeGUnit 0 : Matrix (Fin 2) (Fin 2) ℚ)
    let h0i : Matrix (Fin 2) (Fin 2) ℝ :=
      (Rat.castHom ℝ).mapMatrix (((heckeGUnit 0)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)
    let h1 : Matrix (Fin 2) (Fin 2) ℝ :=
      (Rat.castHom ℝ).mapMatrix (heckeGUnit 1 : Matrix (Fin 2) (Fin 2) ℚ)
    let h1i : Matrix (Fin 2) (Fin 2) ℝ :=
      (Rat.castHom ℝ).mapMatrix (((heckeGUnit 1)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)
    let R0 := baxterizedThree ![2, 1 / 3, -1 / 2] y h0 h0i
    let R1 := baxterizedThree ![2, 1 / 3, -1 / 2] y h1 h1i
    (R0 u * R1 (u + u) * R0 u - R1 u * R0 (u + u) * R1 u) 0 1 =
      (100 / 9 : ℝ) * (y u) ^ 2 * (1 - y u) ^ 3 * (1 + y u) := by
  intro h0 h0i h1 h1i R0 R1
  have h0_eq : h0 = !![-1 / 2, 0; 1, 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [h0, heckeGUnit_def, heckeG1_def]
  have h1_eq : h1 = !![2, 1; 0, -1 / 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [h1, heckeGUnit_def, heckeG2_def]
  have h0i_eq : h0i = !![-2, 0; 1, 1 / 2] := by
    have hq : (((heckeGUnit 0)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ) =
        heckeG1 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [heckeGUnit_def]; exact coe_heckeG1Unit_inv
    ext a b; fin_cases a <;> fin_cases b <;> simp [h0i, hq, heckeG1_def] <;> norm_num
  have h1i_eq : h1i = !![1 / 2, 1; 0, -2] := by
    have hq : (((heckeGUnit 1)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ) =
        heckeG2 - (3 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [heckeGUnit_def]; exact coe_heckeG2Unit_inv
    ext a b; fin_cases a <;> fin_cases b <;> simp [h1i, hq, heckeG2_def] <;> norm_num
  simp only [R0, R1, baxterizedThree_apply, liThreeL_apply, liThreeM_apply, liThreeN_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0_eq, h1_eq, h0i_eq, h1i_eq]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, zero_ne_one]
  rw [h2u]; ring

private theorem bmwPrime5x5Real_inr_block (i : Fin 2) (t : ℝ) :
    let R := baxterizedThree ![2, 1 / 3, -1 / 2] Real.exp
      (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
      (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) t
    ∃ A₃ : Matrix (Fin 3) (Fin 3) ℝ,
      R = Matrix.fromBlocks A₃ 0 0
        (baxterizedThree ![2, 1 / 3, -1 / 2] Real.exp
          ((Rat.castHom ℝ).mapMatrix (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ))
          ((Rat.castHom ℝ).mapMatrix (((heckeGUnit i)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)) t) := by
  intro R
  let G3 : Matrix (Fin 3) (Fin 3) ℝ :=
    (Rat.castHom ℝ).mapMatrix (bmwPrimeGUnit i : Matrix (Fin 3) (Fin 3) ℚ)
  let G3i : Matrix (Fin 3) (Fin 3) ℝ :=
    (Rat.castHom ℝ).mapMatrix (((bmwPrimeGUnit i)⁻¹ : _) : Matrix (Fin 3) (Fin 3) ℚ)
  refine ⟨baxterizedThree ![2, 1 / 3, -1 / 2] Real.exp G3 G3i t, ?_⟩
  have hunit : bmwPrime5x5GUnit i = blockUnit (bmwPrimeGUnit i) (heckeGUnit i) :=
    Units.ext ((bmwPrime5x5GUnit_apply i).trans (coe_blockUnit _ _).symm)
  have hunitInv : (bmwPrime5x5GUnit i)⁻¹ = (blockUnit (bmwPrimeGUnit i) (heckeGUnit i))⁻¹ :=
    congrArg Inv.inv hunit
  have hG5 : (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks G3 0 0
        ((Rat.castHom ℝ).mapMatrix (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [bmwPrime5x5RealGUnit_apply, bmwPrime5x5GUnit_apply]
    ext (a | a) (b | b) <;> simp [G3, RingHom.mapMatrix_apply]
  have hGi5 : (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) =
      Matrix.fromBlocks G3i 0 0
        ((Rat.castHom ℝ).mapMatrix (((heckeGUnit i)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)) := by
    change (Rat.castHom ℝ).mapMatrix
        (((bmwPrime5x5GUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ) = _
    rw [hunitInv, coe_blockUnit_inv]
    ext (a | a) (b | b) <;> simp [G3i, RingHom.mapMatrix_apply]
  simp only [R, baxterizedThree_apply, hG5, hGi5, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_add, add_zero]

/-- Permutation sharpness (`main.tex:1870`): on the `5×5` block-diagonal $\mathrm{BMW}'$
representation (pushed forward to `ℝ`), the non-adjacent eigenvalue ordering `![2, 1 / 3, -1 / 2]`
fails `SatisfiesAbstractBraidYBE` for the multiplicative spectral function `y = Real.exp`. -/
theorem bmwPrime5x5_nonadjacent_perm_fails_ybe :
    ∃ y : ℝ → ℝ, (∀ u v : ℝ, y (u + v) = y u * y v) ∧
      ¬ SatisfiesAbstractBraidYBE 3
        (fun i u ↦ baxterizedThree ![2, 1 / 3, -1 / 2] y
          (bmwPrime5x5RealGUnit i : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
          (((bmwPrime5x5RealGUnit i)⁻¹ : _) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) u) := by
  refine ⟨Real.exp, fun u v ↦ Real.exp_add u v, ?_⟩
  intro hYBE
  rw [satisfiesAbstractBraidYBE_iff] at hYBE
  have heq := hYBE.2 (i := 0) (j := 1) 1 1 (Or.inl rfl)
  obtain ⟨A0, hR0⟩ := bmwPrime5x5Real_inr_block 0 1
  obtain ⟨A1, hR1⟩ := bmwPrime5x5Real_inr_block 1 (1 + 1)
  obtain ⟨A0', hR0'⟩ := bmwPrime5x5Real_inr_block 0 (1 + 1)
  obtain ⟨A1', hR1'⟩ := bmwPrime5x5Real_inr_block 1 1
  have hmul :
      ∀ (P Q R : Matrix (Fin 3) (Fin 3) ℝ) (X Y Z : Matrix (Fin 2) (Fin 2) ℝ),
        Matrix.fromBlocks P 0 0 X * Matrix.fromBlocks Q 0 0 Y * Matrix.fromBlocks R 0 0 Z =
          Matrix.fromBlocks (P * Q * R) 0 0 (X * Y * Z) := fun _ _ _ _ _ _ ↦ by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hdiff := congrArg (fun M ↦ (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ)
      (Sum.inr 0) (Sum.inr 1)) heq
  rw [hR0, hR1, hR1', hR0', hmul, hmul] at hdiff
  simp only [Matrix.fromBlocks_apply₂₂] at hdiff
  let h0 : Matrix (Fin 2) (Fin 2) ℝ :=
    (Rat.castHom ℝ).mapMatrix (heckeGUnit 0 : Matrix (Fin 2) (Fin 2) ℚ)
  let h0i : Matrix (Fin 2) (Fin 2) ℝ :=
    (Rat.castHom ℝ).mapMatrix (((heckeGUnit 0)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)
  let h1 : Matrix (Fin 2) (Fin 2) ℝ :=
    (Rat.castHom ℝ).mapMatrix (heckeGUnit 1 : Matrix (Fin 2) (Fin 2) ℚ)
  let h1i : Matrix (Fin 2) (Fin 2) ℝ :=
    (Rat.castHom ℝ).mapMatrix (((heckeGUnit 1)⁻¹ : _) : Matrix (Fin 2) (Fin 2) ℚ)
  let R0 := baxterizedThree ![2, 1 / 3, -1 / 2] Real.exp h0 h0i
  let R1 := baxterizedThree ![2, 1 / 3, -1 / 2] Real.exp h1 h1i
  have hsub : (R0 1 * R1 (1 + 1) * R0 1 - R1 1 * R0 (1 + 1) * R1 1) 0 1 = 0 := by
    rw [Matrix.sub_apply, hdiff, sub_self]
  rw [heckeReal_nonadjacent_entry_diff Real.exp 1 (Real.exp_add 1 1)] at hsub
  have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hpos : 0 < (100 / 9 : ℝ) * (Real.exp 1) ^ 2 * (1 + Real.exp 1) := by positivity
  have hneg : ((100 / 9 : ℝ) * (Real.exp 1) ^ 2 * (1 + Real.exp 1)) * (1 - Real.exp 1) ^ 3 < 0 :=
    mul_neg_of_pos_of_neg hpos (Odd.pow_neg (by decide) (by linarith))
  linarith [show (100 / 9 : ℝ) * (Real.exp 1) ^ 2 * (1 - Real.exp 1) ^ 3 * (1 + Real.exp 1) =
    ((100 / 9 : ℝ) * (Real.exp 1) ^ 2 * (1 + Real.exp 1)) * (1 - Real.exp 1) ^ 3 by ring]

end MatrixSharpness

end Papers.arxiv_2305_03011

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
public import TauCeti.Algebra.TypeAHeckeAlgebra.TemperleyLieb
public import PaperLib.Algebra.TemperleyLieb.KauffmanPair

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Yang-Baxterization for Two-Eigenvalue Braid Group Representations ($n = 2$)

Formalization of Section 4.3 of `arXiv:2305.03011v1`: Li's $n = 2$ Yang-Baxterization formula
$\check{R}(u) = B + \lambda_1 \lambda_2 y(u) B^{-1}$, its equivalence with the spectral-projector
ansatz `baxterizedOfProj` for two distinct nonzero eigenvalues, verification of the abstract
braid Yang-Baxter equation for arbitrary quadratic braid representations, bridges to
`TauCeti.TypeAHeckeAlgebra` and the $2 \times 2$ rational Hecke $(2, -1/2)$ matrix representation,
the linear Temperley--Lieb braid ansatz $B_i = c (1 + \xi E_i)$ bridged to
`TauCeti.TemperleyLieb.crossing_braid` and `TauCeti.IsTemperleyLiebPair.kauffmanBraidRep`, and
the rational Temperley--Lieb Baxterized operator $\check{R}_i(u) = F(u)(1 + G(u) \xi E_i)$.

## Main declarations

* `Papers.arxiv_2305_03011.baxterizedTwo`: Li's $n = 2$ Baxterized operator
  $B + \lambda_1 \lambda_2 y(u) B^{-1}$.
* `Papers.arxiv_2305_03011.hecke_inv_formula`: explicit inverse formula
  $B^{-1} = (\lambda_1 \lambda_2)^{-1}((\lambda_1 + \lambda_2) \cdot 1 - B)$ for quadratic
  generators with nonzero eigenvalues.
* `Papers.arxiv_2305_03011.baxterizedOfProj_two_eq`: exact identity between
  `baxterizedOfProj` with `liLambda` and `baxterizedTwo` for $n = 2$.
* `Papers.arxiv_2305_03011.baxterizedTwo_abstractBraidYBE`: abstract braid Yang-Baxter
  equation for `baxterizedTwo` under any multiplicative spectral function $y(u + v) = y(u) y(v)$.
* `Papers.arxiv_2305_03011.typeAHeckeAlgebra_baxterizedTwo_abstractBraidYBE` and
  `Papers.arxiv_2305_03011.hecke2x2_baxterizedTwo_abstractBraidYBE`: universal Hecke algebra
  and $2 \times 2$ rational matrix instantiations.
* `Papers.arxiv_2305_03011.tlLinear_braid_expansion`,
  `Papers.arxiv_2305_03011.tlLinear_satisfiesBraidRelations`,
  `Papers.arxiv_2305_03011.tlLinear_kauffmanBraid_eq`: linear Temperley--Lieb braid ansatz,
  its braid condition $\xi + \xi^2 \delta + \xi^3 = 0$, and bridges to
  `TauCeti.TemperleyLieb.crossing_braid` and `TauCeti.IsTemperleyLiebPair.kauffmanBraidRep`.
* `Papers.arxiv_2305_03011.tlLinearAnsatz`,
  `Papers.arxiv_2305_03011.tlLinearAnsatz_adj_diff`,
  `Papers.arxiv_2305_03011.tlLinearAnsatz_abstractBraidYBE`: Temperley--Lieb Baxterized
  operator $F(u)(1 + G(u) \xi E_i)$ and its abstract braid Yang-Baxter equation.

## Source correspondence

* `main.tex:1802-1805`: `baxterizedTwo`, `hecke_inv_formula`, `baxterizedOfProj_two_eq`,
  `baxterizedTwo_abstractBraidYBE`.
* `main.tex:1806-1832`: `b_eq_tlLinear_of_projectors`, `tlLinear_braid_expansion`,
  `tlLinear_satisfiesBraidRelations`, `tlLinear_crossing_braid`, `tlLinear_kauffmanBraid_eq`.
* `main.tex:1833-1837`: `tlLinearAnsatz`, `tlLinearAnsatz_adj_diff`,
  `tlLinearAnsatz_abstractBraidYBE`.
-/

public section

namespace Papers.arxiv_2305_03011

open TauCeti
open scoped BigOperators

/-! ### 1. Li's $n = 2$ Yang-Baxterization formula and abstract braid YBE -/

section BaxterizedTwo

/-- Li's $n = 2$ Yang-Baxterized operator $\check{R}(u) = B + \lambda_1 \lambda_2 y(u) B^{-1}$
(`main.tex:1804`). -/
def baxterizedTwo {K A : Type*} [Ring K] [Ring A] [Module K A]
    (lam₁ lam₂ : K) (B BInv : A) (y : K → K) (u : K) : A :=
  B + (lam₁ * lam₂ * y u) • BInv

theorem baxterizedTwo_def {K A : Type*} [Ring K] [Ring A] [Module K A]
    (lam₁ lam₂ : K) (B BInv : A) (y : K → K) :
    baxterizedTwo lam₁ lam₂ B BInv y = fun u ↦ B + (lam₁ * lam₂ * y u) • BInv := by
  rfl

@[simp]
theorem baxterizedTwo_apply {K A : Type*} [Ring K] [Ring A] [Module K A]
    (lam₁ lam₂ : K) (B BInv : A) (y : K → K) (u : K) :
    baxterizedTwo lam₁ lam₂ B BInv y u = B + (lam₁ * lam₂ * y u) • BInv := by
  rfl

/-- Quadratic relation `(B - λ₁ • 1) * (B - λ₂ • 1) = 0` rewritten as
`B * B = (λ₁ + λ₂) • B - (λ₁ * λ₂) • 1`. -/
theorem hecke_sq_eq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {lam₁ lam₂ : K} {B : A} (hquad : (B - lam₁ • (1 : A)) * (B - lam₂ • (1 : A)) = 0) :
    B * B = (lam₁ + lam₂) • B - (lam₁ * lam₂) • (1 : A) := by
  have hexp : (B - lam₁ • (1 : A)) * (B - lam₂ • (1 : A)) =
      B * B - (lam₁ + lam₂) • B + (lam₁ * lam₂) • (1 : A) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [hexp] at hquad
  exact eq_sub_of_add_eq (sub_eq_zero.mp (by rw [← hquad]; module))

/-- For any unit `B : Aˣ` satisfying `(B - λ₁ • 1) * (B - λ₂ • 1) = 0`, the rescaled inverse
`(λ₁ * λ₂) • B⁻¹` equals `(λ₁ + λ₂) • 1 - B` without requiring `λ₁, λ₂` to be invertible. -/
theorem hecke_smul_inv_eq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {lam₁ lam₂ : K} {B : Aˣ}
    (hquad : ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) = 0) :
    (lam₁ * lam₂) • (((B⁻¹ : Aˣ) : A)) = (lam₁ + lam₂) • (1 : A) - (B : A) := by
  have hsq : (B : A) * (B : A) = (lam₁ + lam₂) • (B : A) - (lam₁ * lam₂) • (1 : A) :=
    hecke_sq_eq hquad
  have hmul := congrArg (fun x : A ↦ x * (((B⁻¹ : Aˣ) : A))) hsq
  simp only [mul_assoc, Units.mul_inv, mul_one, sub_mul, smul_mul_assoc, one_mul] at hmul
  exact eq_sub_of_add_eq (by rw [hmul]; module)

/-- Explicit inverse formula for an element satisfying the two-eigenvalue quadratic relation
`(B - λ₁ • 1) * (B - λ₂ • 1) = 0` with `λ₁ ≠ 0` and `λ₂ ≠ 0`. -/
theorem hecke_inv_formula {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {lam₁ lam₂ : K} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) {B : A}
    (hquad : (B - lam₁ • (1 : A)) * (B - lam₂ • (1 : A)) = 0) :
    let BInv : A := (lam₁ * lam₂)⁻¹ • ((lam₁ + lam₂) • (1 : A) - B)
    B * BInv = 1 ∧ BInv * B = 1 := by
  intro BInv
  have hsq : B * B = (lam₁ + lam₂) • B - (lam₁ * lam₂) • (1 : A) := hecke_sq_eq hquad
  have hprod : lam₁ * lam₂ ≠ 0 := mul_ne_zero hlam₁ hlam₂
  constructor
  · calc
      B * BInv = (lam₁ * lam₂)⁻¹ • ((lam₁ + lam₂) • B - B * B) := by
        simp only [BInv, mul_smul_comm, mul_sub, mul_one]
      _ = (lam₁ * lam₂)⁻¹ • ((lam₁ * lam₂) • (1 : A)) := by
        rw [hsq]; congr 1; module
      _ = ((lam₁ * lam₂)⁻¹ * (lam₁ * lam₂)) • (1 : A) := by rw [smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hprod, one_smul]
  · calc
      BInv * B = (lam₁ * lam₂)⁻¹ • ((lam₁ + lam₂) • B - B * B) := by
        simp only [BInv, smul_mul_assoc, sub_mul, one_mul]
      _ = (lam₁ * lam₂)⁻¹ • ((lam₁ * lam₂) • (1 : A)) := by
        rw [hsq]; congr 1; module
      _ = ((lam₁ * lam₂)⁻¹ * (lam₁ * lam₂)) • (1 : A) := by rw [smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hprod, one_smul]

/-- For a unit `B : Aˣ` satisfying `(B - λ₁ • 1) * (B - λ₂ • 1) = 0` with `λ₁ ≠ 0` and `λ₂ ≠ 0`,
its unit inverse equals `(λ₁ * λ₂)⁻¹ • ((λ₁ + λ₂) • 1 - B)`. -/
theorem hecke_unit_inv_eq {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {lam₁ lam₂ : K} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) {B : Aˣ}
    (hquad : ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) = 0) :
    (((B⁻¹ : Aˣ) : A)) = (lam₁ * lam₂)⁻¹ • ((lam₁ + lam₂) • (1 : A) - (B : A)) := by
  have hprod : lam₁ * lam₂ ≠ 0 := mul_ne_zero hlam₁ hlam₂
  have hsmul := hecke_smul_inv_eq hquad
  calc
    (((B⁻¹ : Aˣ) : A)) = ((lam₁ * lam₂)⁻¹ * (lam₁ * lam₂)) • (((B⁻¹ : Aˣ) : A)) := by
      rw [inv_mul_cancel₀ hprod, one_smul]
    _ = (lam₁ * lam₂)⁻¹ • ((lam₁ * lam₂) • (((B⁻¹ : Aˣ) : A))) := by rw [smul_smul]
    _ = (lam₁ * lam₂)⁻¹ • ((lam₁ + lam₂) • (1 : A) - (B : A)) := by rw [hsmul]

/-- Linear form of Li's $n = 2$ spectral-projector ansatz `baxterizedOfProj` for distinct
eigenvalues with `lam 1 ≠ 0`. -/
theorem baxterizedOfProj_two_eq_linear {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : Fin 2 → K) (h1 : lam 1 ≠ 0) (hne : lam 0 ≠ lam 1)
    (y : K → K) (B : A) (u : K) :
    baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B u =
      (1 - y u) • B + ((lam 0 + lam 1) * y u) • (1 : A) := by
  have hdiff : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdiff' : lam 1 - lam 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hL0 : liLambda lam (fun _ ↦ y) 0 u = lam 1 * y u + lam 0 := by
    rw [liLambda_def, Fin.prod_univ_one]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.last]
    change (y u + lam 0 / lam 1) * lam 1 = lam 1 * y u + lam 0
    field_simp [h1]
  have hL1 : liLambda lam (fun _ ↦ y) 1 u = lam 0 * y u + lam 1 := by
    rw [liLambda_def, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_lt_one, ↓reduceIte, Fin.last]
    change (lam 0 / lam 1 * y u + 1) * lam 1 = lam 0 * y u + lam 1
    field_simp [h1]
  have hcB : (lam 1 * y u + lam 0) * (lam 0 - lam 1)⁻¹ +
      (lam 0 * y u + lam 1) * (lam 1 - lam 0)⁻¹ = 1 - y u := by
    field_simp [hdiff, hdiff']
    ring
  have hc1 : (lam 1 * y u + lam 0) * ((lam 0 - lam 1)⁻¹ * (-lam 1)) +
      (lam 0 * y u + lam 1) * ((lam 1 - lam 0)⁻¹ * (-lam 0)) = (lam 0 + lam 1) * y u := by
    field_simp [hdiff, hdiff']
    ring
  rw [baxterizedOfProj_def, Fin.sum_univ_two, hL0, hL1,
    lagrangeProjector_two_zero, lagrangeProjector_two_one]
  calc
    (lam 1 * y u + lam 0) • ((lam 0 - lam 1)⁻¹ • (B - lam 1 • (1 : A))) +
        (lam 0 * y u + lam 1) • ((lam 1 - lam 0)⁻¹ • (B - lam 0 • (1 : A)))
        = ((lam 1 * y u + lam 0) * (lam 0 - lam 1)⁻¹ +
            (lam 0 * y u + lam 1) * (lam 1 - lam 0)⁻¹) • B +
          ((lam 1 * y u + lam 0) * ((lam 0 - lam 1)⁻¹ * (-lam 1)) +
            (lam 0 * y u + lam 1) * ((lam 1 - lam 0)⁻¹ * (-lam 0))) • (1 : A) := by
          simp only [smul_sub, smul_smul]
          module
    _ = (1 - y u) • B + ((lam 0 + lam 1) * y u) • (1 : A) := by rw [hcB, hc1]

/-- Linear form of `baxterizedTwo` for any unit `B : Aˣ` satisfying the quadratic relation
`(B - λ₁ • 1) * (B - λ₂ • 1) = 0`. -/
theorem baxterizedTwo_eq_linear {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {lam₁ lam₂ : K} {B : Aˣ}
    (hquad : ((B : A) - lam₁ • (1 : A)) * ((B : A) - lam₂ • (1 : A)) = 0)
    (y : K → K) (u : K) :
    baxterizedTwo lam₁ lam₂ (B : A) (((B⁻¹ : Aˣ) : A)) y u =
      (1 - y u) • (B : A) + ((lam₁ + lam₂) * y u) • (1 : A) := by
  rw [baxterizedTwo_apply, mul_comm (lam₁ * lam₂) (y u), mul_smul, hecke_smul_inv_eq hquad,
    smul_sub, smul_smul]
  module

/-- Li's $n = 2$ spectral-projector ansatz `baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B u`
agrees identically with `baxterizedTwo (lam 0) (lam 1) B B⁻¹ y u` (`main.tex:1802-1805`) for any
unit `B : Aˣ` satisfying the quadratic relation `(B - lam 0 • 1) * (B - lam 1 • 1) = 0`. -/
theorem baxterizedOfProj_two_eq {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : Fin 2 → K) (h1 : lam 1 ≠ 0) (hne : lam 0 ≠ lam 1)
    (y : K → K) (B : Aˣ)
    (hquad : ((B : A) - lam 0 • (1 : A)) * ((B : A) - lam 1 • (1 : A)) = 0) (u : K) :
    baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) (B : A) u =
      baxterizedTwo (lam 0) (lam 1) (B : A) (((B⁻¹ : Aˣ) : A)) y u := by
  rw [baxterizedOfProj_two_eq_linear lam h1 hne y (B : A) u,
    baxterizedTwo_eq_linear hquad y u]

/-- Explicit inverse-expression form of `baxterizedOfProj_two_eq` for any algebra element `B : A`
with nonzero distinct eigenvalues `lam 0, lam 1`. -/
theorem baxterizedOfProj_two_eq_explicit {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : Fin 2 → K) (h0 : lam 0 ≠ 0) (h1 : lam 1 ≠ 0) (hne : lam 0 ≠ lam 1)
    (y : K → K) (B : A) (u : K) :
    baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B u =
      baxterizedTwo (lam 0) (lam 1) B
        ((lam 0 * lam 1)⁻¹ • ((lam 0 + lam 1) • (1 : A) - B)) y u := by
  have hprod : lam 0 * lam 1 ≠ 0 := mul_ne_zero h0 h1
  have hrhs_coeff : lam 0 * lam 1 * y u * (lam 0 * lam 1)⁻¹ = y u := by
    field_simp [hprod]
  rw [baxterizedOfProj_two_eq_linear lam h1 hne y B u, baxterizedTwo_apply, smul_smul,
    hrhs_coeff, smul_sub, smul_smul]
  module

private theorem baxterizedTwo_triple_expand {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (s p : K) (a b : A) (ha : a * a = s • a - p • (1 : A)) (hb : b * b = s • b - p • (1 : A))
    (hbraid : a * b * a = b * a * b) (yu yv : K) :
    let Ra := fun t : K ↦ (1 - t) • a + (s * t) • (1 : A)
    let Rb := fun t : K ↦ (1 - t) • b + (s * t) • (1 : A)
    Ra yu * Rb (yu * yv) * Ra yv = Rb yv * Ra (yu * yv) * Rb yu := by
  intro Ra Rb
  set x := yu
  set z := yv
  set w := yu * yv
  have h1 :
      Ra x * Rb w * Ra z =
        ((1 - x) * (1 - w) * (1 - z)) • (a * b * a) +
        ((1 - x) * (1 - w) * (s * z)) • (a * b) +
        ((1 - x) * (s * w) * (1 - z) * s + (s * x) * (1 - w) * (s * z) * 0 +
          (1 - x) * (s * w) * (s * z) + (s * x) * (s * w) * (1 - z)) • a +
        ((s * x) * (1 - w) * (1 - z)) • (b * a) +
        ((s * x) * (1 - w) * (s * z)) • b +
        ((s * x) * (s * w) * (s * z) - (1 - x) * (s * w) * (1 - z) * p) • (1 : A) := by
    simp only [Ra, Rb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ha]
    module
  have h2 :
      Rb z * Ra w * Rb x =
        ((1 - z) * (1 - w) * (1 - x)) • (b * a * b) +
        ((s * z) * (1 - w) * (1 - x)) • (a * b) +
        ((s * z) * (1 - w) * (s * x)) • a +
        ((1 - z) * (1 - w) * (s * x)) • (b * a) +
        ((1 - z) * (s * w) * (1 - x) * s + (1 - z) * (s * w) * (s * x) +
          (s * z) * (s * w) * (1 - x)) • b +
        ((s * z) * (s * w) * (s * x) - (1 - z) * (s * w) * (1 - x) * p) • (1 : A) := by
    simp only [Ra, Rb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hb]
    module
  have hc_aba : (1 - x) * (1 - w) * (1 - z) = (1 - z) * (1 - w) * (1 - x) := by ring
  have hc_ab : (1 - x) * (1 - w) * (s * z) = (s * z) * (1 - w) * (1 - x) := by ring
  have hc_ba : (s * x) * (1 - w) * (1 - z) = (1 - z) * (1 - w) * (s * x) := by ring
  have hc_a :
      (1 - x) * (s * w) * (1 - z) * s + (s * x) * (1 - w) * (s * z) * 0 +
          (1 - x) * (s * w) * (s * z) + (s * x) * (s * w) * (1 - z) =
        (s * z) * (1 - w) * (s * x) := by
    simp only [w]
    ring
  have hc_b :
      (s * x) * (1 - w) * (s * z) =
        (1 - z) * (s * w) * (1 - x) * s + (1 - z) * (s * w) * (s * x) +
          (s * z) * (s * w) * (1 - x) := by
    simp only [w]
    ring
  have hc_1 :
      (s * x) * (s * w) * (s * z) - (1 - x) * (s * w) * (1 - z) * p =
        (s * z) * (s * w) * (s * x) - (1 - z) * (s * w) * (1 - x) * p := by ring
  rw [h1, h2, hbraid, hc_aba, hc_ab, hc_ba, hc_a, hc_b, hc_1]

/-- Main theorem of Section 4.3 (`main.tex:1804`): for any family of invertible braid generators
`B : Fin (m - 1) → Aˣ` satisfying the Artin braid relations and the common two-eigenvalue
quadratic relation `(B i - λ₁ • 1) * (B i - λ₂ • 1) = 0`, and any multiplicative spectral function
`y : K → K` with `y (u + v) = y u * y v`, Li's $n = 2$ Baxterized family
`checkR_i(u) = B_i + λ₁ λ₂ y(u) B_i⁻¹` satisfies `SatisfiesAbstractBraidYBE`. -/
theorem baxterizedTwo_abstractBraidYBE {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} (lam₁ lam₂ : K) (B : Fin (m - 1) → Aˣ)
    (hB : SatisfiesBraidRelations m (fun i ↦ (B i : A)))
    (hquad : ∀ i : Fin (m - 1),
      ((B i : A) - lam₁ • (1 : A)) * ((B i : A) - lam₂ • (1 : A)) = 0)
    (y : K → K) (hy : ∀ u v : K, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE m
      (fun i u ↦ baxterizedTwo lam₁ lam₂ (B i : A) (((B i)⁻¹ : Aˣ) : A) y u) := by
  rw [satisfiesBraidRelations_iff] at hB
  rw [satisfiesAbstractBraidYBE_iff]
  constructor
  · intro i j u v hij
    rw [baxterizedTwo_eq_linear (hquad i), baxterizedTwo_eq_linear (hquad j)]
    have hcomm : (B i : A) * (B j : A) = (B j : A) * (B i : A) := hB.1 hij
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
    module
  · intro i j u v hij
    simp_rw [baxterizedTwo_eq_linear (hquad i), baxterizedTwo_eq_linear (hquad j), hy u v]
    exact baxterizedTwo_triple_expand (lam₁ + lam₂) (lam₁ * lam₂) (B i : A) (B j : A)
      (hecke_sq_eq (hquad i)) (hecke_sq_eq (hquad j)) (hB.2 hij) (y u) (y v)

/-- Bridge to `TauCeti.TypeAHeckeAlgebra`: the canonical Hecke generators `T q i` satisfy
`SatisfiesBraidRelations`. -/
theorem typeAHeckeAlgebra_satisfiesBraidRelations {K : Type*} [CommRing K] (q : Kˣ) (m : ℕ) :
    SatisfiesBraidRelations m (fun i : Fin (m - 1) ↦ (TypeAHeckeAlgebra.unitT (R := K) q i :
      TypeAHeckeAlgebra K q m)) := by
  rw [satisfiesBraidRelations_iff]
  refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
  · simp only [TypeAHeckeAlgebra.val_unitT]
    exact (TypeAHeckeAlgebra.commute_T hij).eq
  · simp only [TypeAHeckeAlgebra.val_unitT]
    exact TypeAHeckeAlgebra.T_braid hij

/-- The canonical Hecke generators `T q i` satisfy the two-eigenvalue quadratic relation with
eigenvalues `λ₁ = q` and `λ₂ = -q⁻¹`. -/
theorem typeAHeckeAlgebra_quadratic {K : Type*} [CommRing K] (q : Kˣ) (m : ℕ) (i : Fin (m - 1)) :
    ((TypeAHeckeAlgebra.unitT (R := K) (n := m) q i : TypeAHeckeAlgebra K q m) -
        (q : K) • (1 : TypeAHeckeAlgebra K q m)) *
      ((TypeAHeckeAlgebra.unitT (R := K) (n := m) q i : TypeAHeckeAlgebra K q m) -
        (-((q⁻¹ : Kˣ) : K)) • (1 : TypeAHeckeAlgebra K q m)) = 0 := by
  rw [TypeAHeckeAlgebra.val_unitT, neg_smul, sub_neg_eq_add,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
  exact TypeAHeckeAlgebra.T_sub_algebraMap_mul_T_add_algebraMap_eq_zero i

/-- Universal Hecke algebra Yang-Baxterization: for any unit parameter `q : Kˣ` and any
multiplicative spectral function `y (u + v) = y u * y v`, Li's $n = 2$ Baxterized operators in
`TauCeti.TypeAHeckeAlgebra K q m` satisfy `SatisfiesAbstractBraidYBE`. -/
theorem typeAHeckeAlgebra_baxterizedTwo_abstractBraidYBE {K : Type*} [CommRing K]
    (q : Kˣ) (m : ℕ) (y : K → K) (hy : ∀ u v : K, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE m
      (fun i u ↦ baxterizedTwo (q : K) (-((q⁻¹ : Kˣ) : K))
        (TypeAHeckeAlgebra.unitT (R := K) (n := m) q i : TypeAHeckeAlgebra K q m)
        (((TypeAHeckeAlgebra.unitT (R := K) (n := m) q i)⁻¹ :
          (TypeAHeckeAlgebra K q m)ˣ) : TypeAHeckeAlgebra K q m) y u) :=
  baxterizedTwo_abstractBraidYBE (q : K) (-((q⁻¹ : Kˣ) : K))
    (TypeAHeckeAlgebra.unitT (R := K) (n := m) q)
    (typeAHeckeAlgebra_satisfiesBraidRelations q m)
    (typeAHeckeAlgebra_quadratic q m) y hy

/-- The $2 \times 2$ rational Hecke representation `heckeGUnit` from `NCBAlgebras.lean` satisfies
the quadratic relation with eigenvalues `λ₁ = 2` and `λ₂ = -1 / 2`. -/
theorem hecke2x2_quadratic (i : Fin 2) :
    ((heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ) - (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) *
      ((heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ) -
        (-1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = 0 := by
  fin_cases i
  · change ((heckeGUnit 0 : Matrix (Fin 2) (Fin 2) ℚ) - (2 : ℚ) • 1) *
        ((heckeGUnit 0 : Matrix (Fin 2) (Fin 2) ℚ) - (-1 / 2 : ℚ) • 1) = 0
    rw [heckeGUnit_def, Matrix.cons_val_zero, coe_heckeG1Unit, heckeG1_def]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change ((heckeGUnit 1 : Matrix (Fin 2) (Fin 2) ℚ) - (2 : ℚ) • 1) *
        ((heckeGUnit 1 : Matrix (Fin 2) (Fin 2) ℚ) - (-1 / 2 : ℚ) • 1) = 0
    rw [heckeGUnit_def, Matrix.cons_val_one, Matrix.cons_val_zero, coe_heckeG2Unit, heckeG2_def]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete $2 \times 2$ rational Hecke $(2, -1/2)$ matrix witness for
`baxterizedTwo_abstractBraidYBE`. -/
theorem hecke2x2_baxterizedTwo_abstractBraidYBE (y : ℚ → ℚ)
    (hy : ∀ u v : ℚ, y (u + v) = y u * y v) :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedTwo (2 : ℚ) (-1 / 2 : ℚ)
        (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ)
        (((heckeGUnit i)⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) y u) := by
  refine baxterizedTwo_abstractBraidYBE (m := 3) (2 : ℚ) (-1 / 2 : ℚ) heckeGUnit ?_
    hecke2x2_quadratic y hy
  have hbmw := isBMWPrimeGenerators_iff.mp hecke_isBMWPrime
  exact (satisfiesBraidRelations_iff 3 _).mpr
    ⟨fun hij ↦ hbmw.braid.1 hij, fun hij ↦ hbmw.braid.2 hij⟩

/-- Concrete witness with constant multiplicative spectral function `y(u) = 1` on the
$2 \times 2$ rational Hecke representation, together with exact agreement with `baxterizedOfProj`
at `u = 0`. -/
theorem hecke2x2_baxterizedTwo_witness :
    SatisfiesAbstractBraidYBE 3
      (fun i u ↦ baxterizedTwo (2 : ℚ) (-1 / 2 : ℚ)
        (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ)
        (((heckeGUnit i)⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ)
        (fun _ ↦ 1) u) ∧
    (∀ i : Fin 2,
      baxterizedOfProj ![2, -1 / 2] (liLambda ![2, -1 / 2] (fun _ _ ↦ (1 : ℚ)))
        (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ) 0 =
        baxterizedTwo (2 : ℚ) (-1 / 2 : ℚ) (heckeGUnit i : Matrix (Fin 2) (Fin 2) ℚ)
          (((heckeGUnit i)⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ)
          (fun _ ↦ 1) 0) := by
  refine ⟨hecke2x2_baxterizedTwo_abstractBraidYBE (fun _ ↦ 1) (fun _ _ ↦ by norm_num), ?_⟩
  intro i
  have hproj := baxterizedOfProj_two_eq (![2, -1 / 2] : Fin 2 → ℚ) (by norm_num) (by norm_num)
    (fun _ ↦ (1 : ℚ)) (heckeGUnit i) (by simpa using hecke2x2_quadratic i) 0
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hproj

end BaxterizedTwo

/-! ### 2. Linear Temperley--Lieb ansatz and braid condition -/

section TemperleyLiebLinear

/-- Projector decomposition
$B = \lambda_1 P_1 + \lambda_2 P_2 = \lambda_1 (1 + (\lambda_2 / \lambda_1 - 1) P_2)$
from `main.tex:1808-1812` whenever $P_1 + P_2 = 1$ and $\lambda_1 \ne 0$. -/
theorem b_eq_tlLinear_of_projectors {K A : Type*} [Field K] [Ring A] [Module K A]
    {lam₁ lam₂ : K} (hlam₁ : lam₁ ≠ 0) {P₁ P₂ : A} (hsum : P₁ + P₂ = 1) :
    lam₁ • P₁ + lam₂ • P₂ = lam₁ • ((1 : A) + (lam₂ / lam₁ - 1) • P₂) := by
  have hP₁ : P₁ = (1 : A) - P₂ := eq_sub_of_add_eq hsum
  have hc : lam₁ * (lam₂ / lam₁ - 1) = lam₂ - lam₁ := by
    field_simp [hlam₁]
  rw [hP₁, smul_sub, smul_add, smul_smul, hc]
  module

/-- Exact braid difference for the linear Temperley--Lieb ansatz `B k = c • (1 + ξ • E k)`
(`main.tex:1817-1831`): for adjacent `i j`,
`B i * B j * B i - B j * B i * B j = (c ^ 3 * (ξ + ξ ^ 2 * δ + ξ ^ 3)) • (E i - E j)`. -/
theorem tlLinear_braid_expansion {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (c ξ : K) {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    let B : Fin (m - 1) → A := fun k ↦ c • ((1 : A) + ξ • E k)
    B i * B j * B i - B j * B i * B j =
      (c ^ 3 * (ξ + ξ ^ 2 * δ + ξ ^ 3)) • (E i - E j) := by
  intro B
  have hi2 : E i * E i = δ • E i := hTL.sq i
  have hj2 : E j * E j = δ • E j := hTL.sq j
  have hiji : E i * E j * E i = E i := hTL.adj hij
  have hjij : E j * E i * E j = E j := hTL.adj hij.symm
  have hL :
      B i * B j * B i =
        (c ^ 3) • (1 : A) + (c ^ 3 * (2 * ξ + ξ ^ 2 * δ + ξ ^ 3)) • E i +
          (c ^ 3 * ξ) • E j + (c ^ 3 * ξ ^ 2) • (E i * E j) +
          (c ^ 3 * ξ ^ 2) • (E j * E i) := by
    simp only [B, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, hi2, hiji]
    module
  have hR :
      B j * B i * B j =
        (c ^ 3) • (1 : A) + (c ^ 3 * ξ) • E i +
          (c ^ 3 * (2 * ξ + ξ ^ 2 * δ + ξ ^ 3)) • E j +
          (c ^ 3 * ξ ^ 2) • (E i * E j) + (c ^ 3 * ξ ^ 2) • (E j * E i) := by
    simp only [B, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, hj2, hjij]
    module
  rw [hL, hR]
  module

/-- The linear Temperley--Lieb ansatz `B k = c • (1 + ξ • E k)` satisfies the Artin braid
relations `SatisfiesBraidRelations` whenever `ξ + ξ ^ 2 * δ + ξ ^ 3 = 0` (`main.tex:1828-1832`). -/
theorem tlLinear_satisfiesBraidRelations {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (c ξ : K) (hξ : ξ + ξ ^ 2 * δ + ξ ^ 3 = 0) :
    SatisfiesBraidRelations m (fun k ↦ c • ((1 : A) + ξ • E k)) := by
  rw [satisfiesBraidRelations_iff]
  constructor
  · intro i j hij
    have hcomm : E i * E j = E j * E i := hTL.comm hij
    simp only [smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, hcomm]
    module
  · intro i j hij
    have hdiff := tlLinear_braid_expansion hTL c ξ hij
    rw [hξ, mul_zero, zero_smul] at hdiff
    exact sub_eq_zero.mp hdiff

/-- On `TauCeti.TemperleyLieb K δ m`, `c • (1 + ξ • e δ i)` equals
`TemperleyLieb.crossing δ c (c * ξ) i`, bridging `tlLinear_satisfiesBraidRelations` directly to
`TauCeti.TemperleyLieb.crossing_braid`. -/
theorem tlLinear_eq_crossing {K : Type*} [CommRing K] {m : ℕ} (δ c ξ : K) (i : Fin (m - 1)) :
    c • ((1 : TemperleyLieb K δ m) + ξ • TemperleyLieb.e δ i) =
      TemperleyLieb.crossing δ c (c * ξ) i := by
  rw [TemperleyLieb.crossing_def, smul_add, smul_smul]

/-- Direct bridge to `TauCeti.TemperleyLieb.crossing_braid`: under `ξ + ξ ^ 2 * δ + ξ ^ 3 = 0`,
`TemperleyLieb.crossing δ c (c * ξ) i` satisfies the Artin braid relation via `crossing_braid`. -/
theorem tlLinear_crossing_braid {K : Type*} [CommRing K] {m : ℕ} (δ c ξ : K)
    (hξ : ξ + ξ ^ 2 * δ + ξ ^ 3 = 0) {i j : Fin (m - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    TemperleyLieb.crossing (R := K) (n := m) δ c (c * ξ) i *
        TemperleyLieb.crossing δ c (c * ξ) j *
        TemperleyLieb.crossing δ c (c * ξ) i =
      TemperleyLieb.crossing δ c (c * ξ) j *
        TemperleyLieb.crossing δ c (c * ξ) i *
        TemperleyLieb.crossing δ c (c * ξ) j := by
  refine TemperleyLieb.crossing_braid ?_ hij
  calc
    c * ξ * (c ^ 2 + c * (c * ξ) * δ + (c * ξ) ^ 2)
        = c ^ 3 * (ξ + ξ ^ 2 * δ + ξ ^ 3) := by ring
    _ = 0 := by rw [hξ, mul_zero]

/-- When `q * qInv = 1`, setting `ξ = qInv ^ 2` gives
`ξ + ξ ^ 2 * kauffmanLoopParam q qInv + ξ ^ 3 = 0`. -/
theorem tlLinear_kauffman_poly {K : Type*} [CommRing K] {q qInv : K} (hq : q * qInv = 1) :
    qInv ^ 2 + (qInv ^ 2) ^ 2 * kauffmanLoopParam q qInv + (qInv ^ 2) ^ 3 = 0 := by
  rw [kauffmanLoopParam_def]
  have hsq : q ^ 2 * qInv ^ 2 = 1 := by linear_combination (q * qInv + 1) * hq
  linear_combination (-qInv ^ 2) * hsq

/-- With `c = q` and `ξ = qInv ^ 2` (`q * qInv = 1`), `c • (1 + ξ • e)` equals `kauffmanBraid`. -/
theorem tlLinear_kauffmanBraid_eq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {q qInv : K} (hq : q * qInv = 1) (e : A) :
    q • ((1 : A) + (qInv ^ 2) • e) = kauffmanBraid q qInv e := by
  rw [kauffmanBraid_def, smul_add, smul_smul]
  have hc : q * qInv ^ 2 = qInv := by linear_combination qInv * hq
  rw [hc]

/-- Bridge to `TauCeti.IsTemperleyLiebPair.kauffmanBraidRep`: the linear Temperley--Lieb ansatz
with `c = q`, `ξ = qInv ^ 2` satisfies `SatisfiesBraidRelations` and recovers the image of
`sigma 0` and `sigma 1` under `kauffmanBraidRep`. -/
theorem tlLinear_kauffmanBraidRep_bridge {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {q qInv : K} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    SatisfiesBraidRelations 3 (fun k : Fin 2 ↦ q • ((1 : A) + (qInv ^ 2) • ![e₁, e₂] k)) ∧
      ((hpair.kauffmanBraidRep hq (BraidGroup.sigma 0) : Aˣ) : A) =
        q • ((1 : A) + (qInv ^ 2) • e₁) ∧
      ((hpair.kauffmanBraidRep hq (BraidGroup.sigma 1) : Aˣ) : A) =
        q • ((1 : A) + (qInv ^ 2) • e₂) := by
  refine ⟨tlLinear_satisfiesBraidRelations
      ((satisfiesTLRelations_three_iff_isTemperleyLiebPair _ _ _).mpr hpair)
      q (qInv ^ 2) (tlLinear_kauffman_poly hq), ?_, ?_⟩
  · rw [IsTemperleyLiebPair.kauffmanBraidRep_sigma_zero,
      IsTemperleyLiebPair.val_kauffmanUnitLeft, tlLinear_kauffmanBraid_eq hq]
  · rw [IsTemperleyLiebPair.kauffmanBraidRep_sigma_one,
      IsTemperleyLiebPair.val_kauffmanUnitRight, tlLinear_kauffmanBraid_eq hq]

end TemperleyLiebLinear

/-! ### 3. Rational Temperley--Lieb Baxterized operator `F(u)(1 + G(u) ξ E_i)` -/

section TemperleyLiebAnsatz

/-- Temperley--Lieb Baxterized operator $\check{R}_i(u) = F(u)(1 + G(u) \xi E_i)$
(`main.tex:1835`). -/
def tlLinearAnsatz {K A : Type*} [Ring K] [Ring A] [Module K A] {m : ℕ}
    (F G : K → K) (ξ : K) (E : Fin (m - 1) → A) (i : Fin (m - 1)) (u : K) : A :=
  F u • ((1 : A) + (G u * ξ) • E i)

theorem tlLinearAnsatz_def {K A : Type*} [Ring K] [Ring A] [Module K A] {m : ℕ}
    (F G : K → K) (ξ : K) (E : Fin (m - 1) → A) :
    tlLinearAnsatz F G ξ E = fun i u ↦ F u • ((1 : A) + (G u * ξ) • E i) := by
  rfl

@[simp]
theorem tlLinearAnsatz_apply {K A : Type*} [Ring K] [Ring A] [Module K A] {m : ℕ}
    (F G : K → K) (ξ : K) (E : Fin (m - 1) → A) (i : Fin (m - 1)) (u : K) :
    tlLinearAnsatz F G ξ E i u = F u • ((1 : A) + (G u * ξ) • E i) := by
  rfl

/-- Exact adjacent braid Yang-Baxter difference for `tlLinearAnsatz`:
`R_i(u) R_j(u+v) R_i(v) - R_j(v) R_i(u+v) R_j(u)` factors through the scalar Yang-Baxter
functional relation for `g(u) = G(u) * ξ` multiplied by `E_i - E_j`. -/
theorem tlLinearAnsatz_adj_diff {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (F G : K → K) (ξ : K) {i j : Fin (m - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (u v : K) :
    tlLinearAnsatz F G ξ E i u * tlLinearAnsatz F G ξ E j (u + v) *
        tlLinearAnsatz F G ξ E i v -
      tlLinearAnsatz F G ξ E j v * tlLinearAnsatz F G ξ E i (u + v) *
        tlLinearAnsatz F G ξ E j u =
      (F u * F (u + v) * F v *
        (G u * ξ + G v * ξ + δ * (G u * ξ) * (G v * ξ) +
          (G u * ξ) * (G (u + v) * ξ) * (G v * ξ) - G (u + v) * ξ)) • (E i - E j) := by
  have hi2 : E i * E i = δ • E i := hTL.sq i
  have hj2 : E j * E j = δ • E j := hTL.sq j
  have hiji : E i * E j * E i = E i := hTL.adj hij
  have hjij : E j * E i * E j = E j := hTL.adj hij.symm
  set a : K := G u * ξ
  set b : K := G (u + v) * ξ
  set c : K := G v * ξ
  set P : K := F u * F (u + v) * F v
  have hL :
      tlLinearAnsatz F G ξ E i u * tlLinearAnsatz F G ξ E j (u + v) *
          tlLinearAnsatz F G ξ E i v =
        P • (1 : A) +
          (P * (a + c + δ * a * c + a * b * c)) • E i +
          (P * b) • E j +
          (P * (a * b)) • (E i * E j) +
          (P * (b * c)) • (E j * E i) := by
    simp only [tlLinearAnsatz_apply, P, a, b, c, smul_add, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, one_mul, mul_one, hi2, hiji]
    module
  have hR :
      tlLinearAnsatz F G ξ E j v * tlLinearAnsatz F G ξ E i (u + v) *
          tlLinearAnsatz F G ξ E j u =
        P • (1 : A) +
          (P * b) • E i +
          (P * (a + c + δ * a * c + a * b * c)) • E j +
          (P * (a * b)) • (E i * E j) +
          (P * (b * c)) • (E j * E i) := by
    simp only [tlLinearAnsatz_apply, P, a, b, c, smul_add, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, one_mul, mul_one, hj2, hjij]
    module
  rw [hL, hR]
  module

/-- Abstract braid Yang-Baxter equation for the Temperley--Lieb ansatz `F(u)(1 + G(u) ξ E_i)`
(`main.tex:1835`) whenever `g(u) = G(u) * ξ` satisfies the scalar functional equation
`g(u) + g(v) + δ g(u) g(v) + g(u) g(u + v) g(v) = g(u + v)`. -/
theorem tlLinearAnsatz_abstractBraidYBE {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (F G : K → K) (ξ : K)
    (hG : ∀ u v : K,
      G u * ξ + G v * ξ + δ * (G u * ξ) * (G v * ξ) +
        (G u * ξ) * (G (u + v) * ξ) * (G v * ξ) = G (u + v) * ξ) :
    SatisfiesAbstractBraidYBE m (tlLinearAnsatz F G ξ E) := by
  rw [satisfiesAbstractBraidYBE_iff]
  constructor
  · intro i j u v hij
    have hcomm : E i * E j = E j * E i := hTL.comm hij
    simp only [tlLinearAnsatz_apply, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hcomm]
    module
  · intro i j u v hij
    have hdiff := tlLinearAnsatz_adj_diff hTL F G ξ hij u v
    have hzero : G u * ξ + G v * ξ + δ * (G u * ξ) * (G v * ξ) +
        (G u * ξ) * (G (u + v) * ξ) * (G v * ξ) - G (u + v) * ξ = 0 :=
      sub_eq_zero.mpr (hG u v)
    rw [hzero, mul_zero, zero_smul] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Constant non-vacuity witness for `tlLinearAnsatz_abstractBraidYBE` in
`TauCeti.TemperleyLieb ℚ (-2) m` with $F(u) = 1$, $G(u) = 1$, $\xi = 1$. -/
theorem temperleyLieb_neg_two_tlLinearAnsatz_const_witness (m : ℕ) :
    SatisfiesAbstractBraidYBE m
      (tlLinearAnsatz (K := ℚ) (fun _ ↦ 1) (fun _ ↦ 1) 1 (TemperleyLieb.e (-2 : ℚ))) := by
  refine tlLinearAnsatz_abstractBraidYBE (satisfiesTLRelations_temperleyLieb_e m (-2 : ℚ))
    (fun _ ↦ 1) (fun _ ↦ 1) 1 ?_
  intro _ _
  norm_num

/-- Exact adjacent braid Yang-Baxter equality for the rational Yang ansatz `G(u) = u / (1 + u)`,
`F(u) = 1 + u`, `ξ = 1` at `δ = -2` away from the poles `u = -1`, `v = -1`, and `u + v = -1`. -/
theorem temperleyLieb_neg_two_tlLinearAnsatz_rational_adj {m : ℕ}
    {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    {u v : ℚ} (hu : 1 + u ≠ 0) (hv : 1 + v ≠ 0) (huv : 1 + (u + v) ≠ 0) :
    let R := tlLinearAnsatz (fun t : ℚ ↦ 1 + t) (fun t : ℚ ↦ t / (1 + t)) (1 : ℚ)
      (TemperleyLieb.e (-2 : ℚ) (n := m))
    R i u * R j (u + v) * R i v = R j v * R i (u + v) * R j u := by
  intro R
  have hdiff := tlLinearAnsatz_adj_diff (satisfiesTLRelations_temperleyLieb_e m (-2 : ℚ))
    (fun t : ℚ ↦ 1 + t) (fun t : ℚ ↦ t / (1 + t)) (1 : ℚ) hij u v
  have hscalar : u / (1 + u) * 1 + v / (1 + v) * 1 +
      (-2) * (u / (1 + u) * 1) * (v / (1 + v) * 1) +
      u / (1 + u) * 1 * ((u + v) / (1 + (u + v)) * 1) * (v / (1 + v) * 1) -
      (u + v) / (1 + (u + v)) * 1 = 0 := by
    field_simp [hu, hv, huv]
    ring
  rw [hscalar, mul_zero, zero_smul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Non-constant spectral-parameter witness in `TauCeti.TemperleyLieb ℚ (-2) m`: clearing the
denominator in $G(u) = u / (1 + u)$ yields the rational Yang Temperley--Lieb operator
$\check{R}_i(u) = (1 + u) \cdot 1 + u E_i$ at $\delta = -2$, satisfying `SatisfiesAbstractBraidYBE`
globally for all $u, v \in \mathbb{Q}$. -/
theorem temperleyLieb_neg_two_yang_abstractBraidYBE (m : ℕ) :
    SatisfiesAbstractBraidYBE m
      (fun i (u : ℚ) ↦ (1 + u) • (1 : TemperleyLieb ℚ (-2 : ℚ) m) +
        u • TemperleyLieb.e (-2 : ℚ) i) := by
  have hTL := satisfiesTLRelations_temperleyLieb_e (K := ℚ) m (-2 : ℚ)
  rw [satisfiesAbstractBraidYBE_iff]
  constructor
  · intro i j u v hij
    have hcomm : TemperleyLieb.e (-2 : ℚ) i * TemperleyLieb.e (-2 : ℚ) j =
        TemperleyLieb.e (-2 : ℚ) j * TemperleyLieb.e (-2 : ℚ) i := hTL.comm hij
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
    module
  · intro i j u v hij
    have hi2 := hTL.sq i
    have hj2 := hTL.sq j
    have hiji := hTL.adj hij
    have hjij := hTL.adj hij.symm
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      hi2, hj2, hiji, hjij]
    module

/-- Exact match between the polynomial Yang Temperley--Lieb solution $(1 + u) \cdot 1 + u E_i$ and
`tlLinearAnsatz` away from the pole $u = -1$. -/
theorem temperleyLieb_neg_two_yang_eq_tlLinearAnsatz (m : ℕ) (i : Fin (m - 1)) {u : ℚ}
    (hu : 1 + u ≠ 0) :
    tlLinearAnsatz (fun t : ℚ ↦ 1 + t) (fun t : ℚ ↦ t / (1 + t)) (1 : ℚ)
        (TemperleyLieb.e (-2 : ℚ)) i u =
      (1 + u) • (1 : TemperleyLieb ℚ (-2 : ℚ) m) + u • TemperleyLieb.e (-2 : ℚ) i := by
  rw [tlLinearAnsatz_apply, smul_add, smul_smul]
  have hc : (1 + u) * (u / (1 + u) * 1) = u := by
    field_simp [hu]
  rw [hc]

end TemperleyLiebAnsatz

end Papers.arxiv_2305_03011

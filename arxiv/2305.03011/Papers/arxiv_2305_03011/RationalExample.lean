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

public import Papers.arxiv_2305_03011.VertexModel
public import Papers.arxiv_2305_03011.NCBAlgebras
public import Papers.arxiv_2305_03011.YangBaxterizationTwo

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Rational Temperley--Lieb Yang-Baxterization Example ($n = 2$)

Formalization of Section 4.5 of `arXiv:2305.03011v1` (`main.tex:1873-1983`): the additive
Temperley--Lieb ansatz $\check{R}_i(u) = 1 + f(u) E_i$, unitarity reduction and Cayley-transform
oddness (repairing the sign typo at `main.tex:1898` and the denominator typo at `main.tex:1900`),
the braid Yang-Baxter functional equation in $f$ and in $y$ (repairing the missing `1 +` at
`main.tex:1921`), the rational solution $f(u) = \pm u / (k - u)$ at $\delta = \pm 2$, and the
concrete $4 \times 4$ matrix realization $(B, T, \check{R}(u))$ over arbitrary fields (and over
`ℝ` for `fourByFourT`) with explicit $\mathbb{Q}$-witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_03011.tlAddAnsatz`,
  `Papers.arxiv_2305_03011.tlAddAnsatz_eq_tlLinearAnsatz`: additive Temperley--Lieb ansatz
  $1 + f(u) E_i$ and bridge to `tlLinearAnsatz`.
* `Papers.arxiv_2305_03011.tlAddAnsatz_unitarity_diff`,
  `Papers.arxiv_2305_03011.cayleyOdd_of_unitarity`, `Papers.arxiv_2305_03011.f_of_y_eq`:
  first inversion reduction and repaired Cayley parameterization.
* `Papers.arxiv_2305_03011.tlAddAnsatz_ybe_iff`,
  `Papers.arxiv_2305_03011.tlAddAnsatz_ybe_in_y`,
  `Papers.arxiv_2305_03011.tlAddAnsatz_delta_pm_two`: Yang-Baxter functional equations and
  rational $\delta = \pm 2$ solution.
* `Papers.arxiv_2305_03011.fourByFourB`, `Papers.arxiv_2305_03011.fourByFourT`,
  `Papers.arxiv_2305_03011.fourByFourTReal`, `Papers.arxiv_2305_03011.fourByFourCheckR`:
  concrete $4 \times 4$ braid matrix, Temperley--Lieb generator ($\delta = -2$), and rational
  $\check{R}(u)$ operator with braid, cubic, TL, unitarity, and Yang-Baxter theorems.

## Source correspondence

* `main.tex:1880-1896`: `tlAddAnsatz`, `tlAddAnsatz_unitarity_diff`,
  `tlAddAnsatz_unitarity_scalar_eq_zero`.
* `main.tex:1898-1903`: `cayleyOdd_of_unitarity` (repaired sign), `f_of_y_eq` (repaired
  denominator $\delta/2$).
* `main.tex:1906-1937`: `tlAddAnsatz_ybe_iff`, `tlAddAnsatz_ybe_in_y` (repaired `1 +`),
  `tlAddAnsatz_delta_pm_two`.
* `main.tex:1941-1982`: `fourByFourB`, `fourByFourB_braid`, `fourByFourB_cubic`, `fourByFourT`,
  `fourByFourT_sq`, `fourByFourT_tl`, `fourByFourB_mul_T`, `fourByFourT_mul_B`,
  `fourByFourCheckR`, `fourByFourCheckR_unitarity`, `fourByFourCheckR_ybe_at`.
-/

public section

namespace Papers.arxiv_2305_03011

open EllipticDynamicalRMatrix TauCeti
open scoped BigOperators Matrix

/-! ### 1. Additive Temperley--Lieb ansatz and rational $\delta = \pm 2$ reduction -/

section RationalTLAnsatz

/-- Additive $n = 2$ Temperley--Lieb Yang-Baxterization ansatz $\check{R}_i(u) = 1 + f(u) E_i$
(`main.tex:1880`). -/
def tlAddAnsatz {K A : Type*} [Semiring K] [Semiring A] [Module K A] {m : ℕ}
    (f : K → K) (E : Fin (m - 1) → A) (i : Fin (m - 1)) (u : K) : A :=
  (1 : A) + f u • E i

theorem tlAddAnsatz_def {K A : Type*} [Semiring K] [Semiring A] [Module K A] {m : ℕ}
    (f : K → K) (E : Fin (m - 1) → A) :
    tlAddAnsatz f E = fun i u ↦ (1 : A) + f u • E i := (rfl)

@[simp]
theorem tlAddAnsatz_apply {K A : Type*} [Semiring K] [Semiring A] [Module K A] {m : ℕ}
    (f : K → K) (E : Fin (m - 1) → A) (i : Fin (m - 1)) (u : K) :
    tlAddAnsatz f E i u = (1 : A) + f u • E i := (rfl)

/-- Bridge between `tlAddAnsatz` and `YangBaxterizationTwo.tlLinearAnsatz` with `F(u) = 1`,
`G(u) = f(u)`, and `ξ = 1`. -/
theorem tlAddAnsatz_eq_tlLinearAnsatz {K A : Type*} [Ring K] [Ring A] [Module K A] {m : ℕ}
    (f : K → K) (E : Fin (m - 1) → A) :
    tlAddAnsatz f E = tlLinearAnsatz (fun _ ↦ (1 : K)) f (1 : K) E := by
  funext i u
  simp [tlAddAnsatz_apply, tlLinearAnsatz_apply]

/-- Unitarity product $\check{R}_i(u)\,\check{R}_i(-u)$ for `tlAddAnsatz` (`main.tex:1883-1885`). -/
theorem tlAddAnsatz_mul_neg {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) (i : Fin (m - 1)) (u : K) :
    tlAddAnsatz f E i u * tlAddAnsatz f E i (-u) =
      (1 : A) + (f u + f (-u) + δ * f u * f (-u)) • E i := by
  have hi2 : E i * E i = δ • E i := hTL.sq i
  simp only [tlAddAnsatz_apply, smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, one_mul, mul_one, hi2]
  have hmul : f (-u) * (f u * δ) = δ * f u * f (-u) := by ring
  rw [hmul]
  module

/-- Unitarity difference $\check{R}_i(u)\check{R}_i(-u) - \check{R}_j(u)\check{R}_j(-u)$
(`main.tex:1882-1894`). -/
theorem tlAddAnsatz_unitarity_diff {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) (i j : Fin (m - 1)) (u : K) :
    tlAddAnsatz f E i u * tlAddAnsatz f E i (-u) -
        tlAddAnsatz f E j u * tlAddAnsatz f E j (-u) =
      (f u + f (-u) + δ * f u * f (-u)) • (E i - E j) := by
  rw [tlAddAnsatz_mul_neg hTL f i u, tlAddAnsatz_mul_neg hTL f j u]
  module

/-- When $E_i \neq E_j$ over a field, equal unitarity products force the scalar equation
$f(u) + f(-u) + \delta f(u) f(-u) = 0$ (`main.tex:1896`). -/
theorem tlAddAnsatz_unitarity_scalar_eq_zero {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) {i j : Fin (m - 1)} (hij : E i ≠ E j) (u : K)
    (heq : tlAddAnsatz f E i u * tlAddAnsatz f E i (-u) =
      tlAddAnsatz f E j u * tlAddAnsatz f E j (-u)) :
    f u + f (-u) + δ * f u * f (-u) = 0 := by
  have hdiff := tlAddAnsatz_unitarity_diff hTL f i j u
  rw [sub_eq_zero.mpr heq] at hdiff
  rcases smul_eq_zero.mp hdiff.symm with h0 | hE
  · exact h0
  · exact (hij (sub_eq_zero.mp hE)).elim

/-- Whenever $f(u) + f(-u) + \delta f(u) f(-u) = 0$, the additive ansatz satisfies
$\check{R}_i(u)\,\check{R}_i(-u) = 1$. -/
theorem tlAddAnsatz_mul_neg_eq_one {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) (i : Fin (m - 1)) {u : K} (hf : f u + f (-u) + δ * f u * f (-u) = 0) :
    tlAddAnsatz f E i u * tlAddAnsatz f E i (-u) = 1 := by
  rw [tlAddAnsatz_mul_neg hTL, hf, zero_smul, add_zero]

/-- Repaired Cayley transform oddness (`main.tex:1898`): if $f(u) + f(-u) + \delta f(u) f(-u) = 0$
with nonzero denominators, then $z(x) := f(x)/(1 + (\delta/2) f(x))$ is odd (`z(-u) = -z(u)`). -/
theorem cayleyOdd_of_unitarity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (f : K → K) (δ u : K) (hf : f u + f (-u) + δ * f u * f (-u) = 0)
    (hu : 1 + (δ / 2) * f u ≠ 0) (hnu : 1 + (δ / 2) * f (-u) ≠ 0) :
    f (-u) / (1 + (δ / 2) * f (-u)) = -(f u / (1 + (δ / 2) * f u)) := by
  rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hnu hu, div_eq_zero_iff]
  left
  field_simp [h2]
  linear_combination 2 * hf

/-- Repaired Cayley inversion (`main.tex:1900-1903`): setting
$f(u)/(1 + (\delta/2) f(u)) = (2/\delta) y(u)$ (correcting the dropped $\delta/2$ at `L1900`)
gives $f(u) = (2/\delta)(y(u)/(1 - y(u)))$. -/
theorem f_of_y_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f y : K → K) (δ u : K)
    (hδ : δ ≠ 0) (hden : 1 + (δ / 2) * f u ≠ 0) (hy : 1 - y u ≠ 0)
    (hz : f u / (1 + (δ / 2) * f u) = (2 / δ) * y u) :
    f u = (2 / δ) * (y u / (1 - y u)) := by
  rw [div_eq_iff hden] at hz
  have h1 : f u * δ * (1 - y u) = 2 * y u := by
    have h2' : f u * δ = 2 * y u + δ * y u * f u := by
      calc
        f u * δ = ((2 / δ) * y u * (1 + (δ / 2) * f u)) * δ := by rw [← hz]
        _ = 2 * y u + δ * y u * f u := by field_simp [h2, hδ]
    linear_combination h2'
  calc
    f u = (f u * δ * (1 - y u)) / (δ * (1 - y u)) := by field_simp [hδ, hy]
    _ = (2 * y u) / (δ * (1 - y u)) := by rw [h1]
    _ = (2 / δ) * (y u / (1 - y u)) := by field_simp [hδ, hy]

/-- Converse of `f_of_y_eq`: substituting $f(u) = (2/\delta)(y(u)/(1 - y(u)))$ ensures
$1 + (\delta/2) f(u) \neq 0$ and recovers $f(u)/(1 + (\delta/2) f(u)) = (2/\delta) y(u)$. -/
theorem cayley_of_f_eq_y {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f y : K → K) (δ u : K)
    (hδ : δ ≠ 0) (hy : 1 - y u ≠ 0) (hf : f u = (2 / δ) * (y u / (1 - y u))) :
    1 + (δ / 2) * f u ≠ 0 ∧ f u / (1 + (δ / 2) * f u) = (2 / δ) * y u := by
  have hden_val : 1 + (δ / 2) * f u = (1 - y u)⁻¹ := by
    rw [hf]
    field_simp [h2, hδ, hy]
    ring
  have hden : 1 + (δ / 2) * f u ≠ 0 := by
    rw [hden_val]
    exact inv_ne_zero hy
  refine ⟨hden, ?_⟩
  rw [hden_val, hf, div_inv_eq_mul]
  field_simp [h2, hδ, hy]

/-- Adjacent Yang-Baxter difference for `tlAddAnsatz` (`main.tex:1906-1917`), obtained directly
from `tlLinearAnsatz_adj_diff` via `tlAddAnsatz_eq_tlLinearAnsatz`. -/
theorem tlAddAnsatz_ybe_iff {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (u v : K) :
    tlAddAnsatz f E i u * tlAddAnsatz f E j (u + v) * tlAddAnsatz f E i v -
        tlAddAnsatz f E j v * tlAddAnsatz f E i (u + v) * tlAddAnsatz f E j u =
      (f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v)) • (E i - E j) := by
  rw [tlAddAnsatz_eq_tlLinearAnsatz]
  simpa only [one_mul, mul_one] using tlLinearAnsatz_adj_diff hTL (fun _ ↦ 1) f 1 hij u v

/-- Over a field, when $E_i \neq E_j$ for adjacent generators, the braid Yang-Baxter relation
for `tlAddAnsatz` is equivalent to the scalar equation
$f(u) + f(v) + \delta f(u) f(v) + f(u) f(u+v) f(v) - f(u+v) = 0$. -/
theorem tlAddAnsatz_ybe_adj_eq_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (f : K → K) {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (hne : E i ≠ E j) (u v : K) :
    tlAddAnsatz f E i u * tlAddAnsatz f E j (u + v) * tlAddAnsatz f E i v =
        tlAddAnsatz f E j v * tlAddAnsatz f E i (u + v) * tlAddAnsatz f E j u ↔
      f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 := by
  have hdiff := tlAddAnsatz_ybe_iff hTL f hij u v
  constructor
  · intro h
    rw [sub_eq_zero.mpr h] at hdiff
    rcases smul_eq_zero.mp hdiff.symm with h0 | hE
    · exact h0
    · exact (hne (sub_eq_zero.mp hE)).elim
  · intro h
    rw [h, zero_smul] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Abstract braid Yang-Baxter equation `SatisfiesAbstractBraidYBE m (tlAddAnsatz f E)` whenever
`f` satisfies the scalar functional equation everywhere. -/
theorem tlAddAnsatz_abstractBraidYBE {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E) (f : K → K)
    (hf : ∀ u v : K, f u + f v + δ * f u * f v + f u * f (u + v) * f v = f (u + v)) :
    SatisfiesAbstractBraidYBE m (tlAddAnsatz f E) := by
  rw [tlAddAnsatz_eq_tlLinearAnsatz]
  refine tlLinearAnsatz_abstractBraidYBE hTL (fun _ ↦ 1) f 1 ?_
  simpa only [mul_one] using hf

/-- Exact rational identity transforming the scalar Yang-Baxter equation in `f` into the
repaired functional equation in `y` (`main.tex:1921`). -/
theorem tlAddAnsatz_ybe_in_y_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f y : K → K)
    {δ u v : K} (hδ : δ ≠ 0) (hyu : 1 - y u ≠ 0) (hyv : 1 - y v ≠ 0)
    (hyuv : 1 - y (u + v) ≠ 0)
    (hfu : f u = (2 / δ) * (y u / (1 - y u)))
    (hfv : f v = (2 / δ) * (y v / (1 - y v)))
    (hfuv : f (u + v) = (2 / δ) * (y (u + v) / (1 - y (u + v)))) :
    f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) =
      (2 / δ) * (y u + y v - y (u + v) * (1 + (1 - 4 / δ ^ 2) * y u * y v)) /
        ((1 - y u) * (1 - y v) * (1 - y (u + v))) := by
  rw [hfu, hfv, hfuv]
  field_simp [h2, hδ, hyu, hyv, hyuv]
  ring

/-- Repaired constraint on `y` (`main.tex:1921`, restoring the missing `1 +`):
`f(u) + f(v) + δ f(u)f(v) + f(u)f(u+v)f(v) - f(u+v) = 0 ↔`
`y(u) + y(v) - y(u+v)(1 + (1 - 4/δ^2) y(u)y(v)) = 0`. -/
theorem tlAddAnsatz_ybe_in_y {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f y : K → K)
    {δ u v : K} (hδ : δ ≠ 0) (hyu : 1 - y u ≠ 0) (hyv : 1 - y v ≠ 0)
    (hyuv : 1 - y (u + v) ≠ 0)
    (hfu : f u = (2 / δ) * (y u / (1 - y u)))
    (hfv : f v = (2 / δ) * (y v / (1 - y v)))
    (hfuv : f (u + v) = (2 / δ) * (y (u + v) / (1 - y (u + v)))) :
    f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 ↔
      y u + y v - y (u + v) * (1 + (1 - 4 / δ ^ 2) * y u * y v) = 0 := by
  rw [tlAddAnsatz_ybe_in_y_eq h2 f y hδ hyu hyv hyuv hfu hfv hfuv]
  have hden : (1 - y u) * (1 - y v) * (1 - y (u + v)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hyu hyv) hyuv
  have hcoef : (2 : K) / δ ≠ 0 := div_ne_zero h2 hδ
  rw [div_eq_zero_iff, mul_eq_zero]
  exact ⟨fun h ↦ (h.resolve_right hden).resolve_left hcoef, fun h ↦ Or.inl (Or.inr h)⟩

/-- At $\delta = 2$, the rational ansatz simplifies to $\check{R}_i(u) = 1 + \frac{u}{k - u} E_i$
(`main.tex:1937`). -/
theorem tlAddAnsatz_delta_two_eq {K A : Type*} [Field K] [Ring A] [Module K A] {m : ℕ}
    (h2 : (2 : K) ≠ 0) (E : Fin (m - 1) → A) (k : K) (i : Fin (m - 1)) (u : K) :
    tlAddAnsatz (fun x ↦ (2 / (2 : K)) * (x / (k - x))) E i u =
      (1 : A) + (u / (k - u)) • E i := by
  rw [tlAddAnsatz_apply, div_self h2, one_mul]

/-- At $\delta = -2$, the rational ansatz simplifies to
$\check{R}_i(u) = 1 - \frac{u}{k - u} E_i$ (`main.tex:1937`). -/
theorem tlAddAnsatz_delta_neg_two_eq {K A : Type*} [Field K] [Ring A] [Module K A] {m : ℕ}
    (h2 : (2 : K) ≠ 0) (E : Fin (m - 1) → A) (k : K) (i : Fin (m - 1)) (u : K) :
    tlAddAnsatz (fun x ↦ (2 / (-2 : K)) * (x / (k - x))) E i u =
      (1 : A) - (u / (k - u)) • E i := by
  rw [tlAddAnsatz_apply, div_neg, div_self h2, neg_one_mul, neg_smul, ← sub_eq_add_neg]

/-- Rational $\delta = \pm 2$ reduction (`main.tex:1923-1937`): when $\delta = \pm 2$, we have
$1 - 4 / \delta^2 = 0$, $y(x) = x / k$ satisfies $y(u) + y(v) - y(u+v) = 0$, and
$f(x) = (2/\delta)(x/(k - x)) = \pm x / (k - x)$ satisfies both the unitarity and Yang-Baxter
scalar equations away from the poles. -/
theorem tlAddAnsatz_delta_pm_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {δ k u v : K} (hδ : δ = 2 ∨ δ = -2) (hk : k ≠ 0)
    (huk : u ≠ k) (hunk : u ≠ -k) (hvk : v ≠ k) (huvk : u + v ≠ k) :
    let y : K → K := fun x ↦ x / k
    let f : K → K := fun x ↦ (2 / δ) * (x / (k - x))
    (1 - 4 / δ ^ 2 = 0) ∧
    (y u + y v - y (u + v) = 0) ∧
    (f u = (2 / δ) * (y u / (1 - y u))) ∧
    (f u + f (-u) + δ * f u * f (-u) = 0) ∧
    (f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0) := by
  intro y f
  have hδ0 : δ ≠ 0 := by
    rcases hδ with rfl | rfl
    · exact h2
    · exact neg_ne_zero.mpr h2
  have h4 : 1 - 4 / δ ^ 2 = 0 := by
    rcases hδ with rfl | rfl <;> (field_simp [h2]; norm_num)
  have hy_add : y u + y v - y (u + v) = 0 := by
    dsimp only [y]
    field_simp [hk]
    ring
  have hsub : ∀ {x : K}, x ≠ k → 1 - y x ≠ 0 ∧ k - x ≠ 0 ∧
      f x = (2 / δ) * (y x / (1 - y x)) := by
    intro x hxk
    have hkx : k - x ≠ 0 := sub_ne_zero.mpr hxk.symm
    have h1y : 1 - y x ≠ 0 := by
      dsimp only [y]
      rw [sub_ne_zero]
      intro h
      exact hxk (by field_simp [hk] at h; exact h.symm)
    refine ⟨h1y, hkx, ?_⟩
    dsimp only [f, y]
    field_simp [hk, hkx, h1y]
  obtain ⟨hyu, hku, hfu⟩ := hsub huk
  obtain ⟨hyv, _, hfv⟩ := hsub hvk
  obtain ⟨hyuv, _, hfuv⟩ := hsub huvk
  have hkpu : k - (-u) ≠ 0 := by
    intro h
    apply hunk
    linear_combination h
  have hunit : f u + f (-u) + δ * f u * f (-u) = 0 := by
    dsimp only [f]
    rcases hδ with rfl | rfl <;>
    · field_simp [h2, hku, hkpu]
      ring
  have hybe : f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 := by
    rw [tlAddAnsatz_ybe_in_y h2 f y hδ0 hyu hyv hyuv hfu hfv hfuv, h4]
    simpa only [zero_mul, add_zero, mul_one] using hy_add
  exact ⟨h4, hy_add, hfu, hunit, hybe⟩

/-- Operator-level unitarity for `tlAddAnsatz` with $f(x) = (2/\delta)(x / (k - x))$ at
$\delta = \pm 2$ away from $u = \pm k$. -/
theorem tlAddAnsatz_rational_unitarity {K A : Type*} [Field K] [Ring A] [Algebra K A] {m : ℕ}
    (h2 : (2 : K) ≠ 0) {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (hδ : δ = 2 ∨ δ = -2) (k : K) (i : Fin (m - 1)) {u : K} (huk : u ≠ k) (hunk : u ≠ -k) :
    let f : K → K := fun x ↦ (2 / δ) * (x / (k - x))
    tlAddAnsatz f E i u * tlAddAnsatz f E i (-u) = 1 := by
  intro f
  refine tlAddAnsatz_mul_neg_eq_one hTL f i ?_
  have hku : k - u ≠ 0 := sub_ne_zero.mpr huk.symm
  have hkpu : k - (-u) ≠ 0 := by
    intro h; apply hunk; linear_combination h
  dsimp only [f]
  rcases hδ with rfl | rfl <;>
  · field_simp [h2, hku, hkpu]
    ring

/-- Operator-level adjacent braid Yang-Baxter equality for `tlAddAnsatz` with
$f(x) = (2/\delta)(x / (k - x))$ at $\delta = \pm 2$ away from $u = k, v = k, u + v = k$. -/
theorem tlAddAnsatz_rational_ybe_adj {K A : Type*} [Field K] [Ring A] [Algebra K A] {m : ℕ}
    (h2 : (2 : K) ≠ 0) {δ : K} {E : Fin (m - 1) → A} (hTL : SatisfiesTLRelations m δ E)
    (hδ : δ = 2 ∨ δ = -2) (k : K) {i j : Fin (m - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    {u v : K} (hu : u ≠ k) (hv : v ≠ k) (huv : u + v ≠ k) :
    let f : K → K := fun x ↦ (2 / δ) * (x / (k - x))
    tlAddAnsatz f E i u * tlAddAnsatz f E j (u + v) * tlAddAnsatz f E i v =
      tlAddAnsatz f E j v * tlAddAnsatz f E i (u + v) * tlAddAnsatz f E j u := by
  intro f
  have hdiff := tlAddAnsatz_ybe_iff hTL f hij u v
  have hscalar : f u + f v + δ * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 := by
    have hku : k - u ≠ 0 := sub_ne_zero.mpr hu.symm
    have hkv : k - v ≠ 0 := sub_ne_zero.mpr hv.symm
    have hkuv : k - (u + v) ≠ 0 := sub_ne_zero.mpr huv.symm
    dsimp only [f]
    rcases hδ with rfl | rfl <;>
    · field_simp [h2, hku, hkv, hkuv]
      ring
  rw [hscalar, zero_smul] at hdiff
  exact sub_eq_zero.mp hdiff

end RationalTLAnsatz

/-! ### 2. Concrete $4 \times 4$ matrix model (`L1941-1982`) -/

section FourByFourModel

private theorem embed12_mul_embed23_mul_embed12_apply {K : Type*} [Semiring K] {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed12 A * embed23 B * embed12 C) (a, b, c) (d, e, f) =
      ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
        A (a, b) (β, γ) * B (γ, c) (α, f) * C (β, α) (d, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          embed12 A (a, b, c) (p, q, r) * embed23 B (p, q, r) (x, y, z)) *
          embed12 C (x, y, z) (d, e, f)
      = ∑ x : Fin N, ∑ y : Fin N,
          (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            embed12 A (a, b, c) (p, q, r) * embed23 B (p, q, r) (x, y, f)) *
            C (x, y) (d, e) := Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_eq_single f _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · simp [embed12_apply]
          · intro z _ hz; simp [embed12_apply, hz]
    _ = ∑ x : Fin N, ∑ y : Fin N,
          (∑ q : Fin N, A (a, b) (x, q) * B (q, c) (y, f)) * C (x, y) (d, e) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) <| by
          rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · simp [embed12_apply, embed23_apply]
            · intro r _ hr; simp [embed12_apply, Ne.symm hr]
          · intro p _ hp
            exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ by
              simp [embed23_apply, hp]
    _ = ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          A (a, b) (β, γ) * B (γ, c) (α, f) * C (β, α) (d, e) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul _ _ _

private theorem embed23_mul_embed12_mul_embed23_apply {K : Type*} [Semiring K] {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed23 A * embed12 B * embed23 C) (a, b, c) (d, e, f) =
      ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
        A (b, c) (α, β) * B (a, α) (d, γ) * C (γ, β) (e, f) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          embed23 A (a, b, c) (p, q, r) * embed12 B (p, q, r) (x, y, z)) *
          embed23 C (x, y, z) (d, e, f)
      = ∑ y : Fin N, ∑ z : Fin N,
          (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            embed23 A (a, b, c) (p, q, r) * embed12 B (p, q, r) (d, y, z)) *
            C (y, z) (e, f) := by
          rw [Finset.sum_eq_single d _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
              simp [embed23_apply]
          · intro x _ hx
            exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by
              simp [embed23_apply, hx]
    _ = ∑ y : Fin N, ∑ z : Fin N,
          (∑ q : Fin N, A (b, c) (q, z) * B (a, q) (d, y)) * C (y, z) (e, f) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ congrArg (· * _) <| by
          rw [Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · simp [embed23_apply, embed12_apply]
            · intro r _ hr; simp [embed12_apply, hr]
          · intro p _ hp
            exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ by
              simp [embed23_apply, Ne.symm hp]
    _ = ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          A (b, c) (α, β) * B (a, α) (d, γ) * C (γ, β) (e, f) := by
          simp_rw [Finset.sum_mul]
          refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm) ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm

private theorem embed12_one_sub_smul {K : Type*} [Ring K] {N : ℕ} (c : K)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) - c • M) =
      (1 : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K) +
        (-c) • embed12 M := by
  ext ⟨a, b, d⟩ ⟨e, f, g⟩
  by_cases hae : a = e <;> by_cases hbf : b = f <;> by_cases hdg : d = g <;>
    simp [hae, hbf, hdg, sub_eq_add_neg]

private theorem embed23_one_sub_smul {K : Type*} [Ring K] {N : ℕ} (c : K)
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) - c • M) =
      (1 : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K) +
        (-c) • embed23 M := by
  ext ⟨a, b, d⟩ ⟨e, f, g⟩
  by_cases hae : a = e <;> by_cases hbf : b = f <;> by_cases hdg : d = g <;>
    simp [hae, hbf, hdg, sub_eq_add_neg]

private theorem reindex_same_mul {K α β : Type*} [Fintype α] [Fintype β] [Semiring K]
    (e : α ≃ β) (A B : Matrix α α K) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

/-- Concrete $4 \times 4$ braid group representation `B` from `main.tex:1941`, indexed on
`Fin 2 × Fin 2` in standard row-major order `(0,0), (0,1), (1,0), (1,1)` via `finProdFinEquiv`. -/
def fourByFourB {K : Type*} [Field K] (p q t : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    !![q, 0, 0, 0;
       t, 0, p, 0;
       t, p, 0, 0;
       2 * t ^ 2 / (q - p), -t, -t, q]

theorem fourByFourB_def {K : Type*} [Field K] (p q t : K) :
    fourByFourB p q t =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        !![q, 0, 0, 0;
           t, 0, p, 0;
           t, p, 0, 0;
           2 * t ^ 2 / (q - p), -t, -t, q] := (rfl)

theorem fourByFourB_apply {K : Type*} [Field K] (p q t : K) (a b : Fin 2 × Fin 2) :
    fourByFourB p q t a b =
      (!![q, 0, 0, 0;
          t, 0, p, 0;
          t, p, 0, 0;
          2 * t ^ 2 / (q - p), -t, -t, q] : Matrix (Fin 4) (Fin 4) K)
        (finProdFinEquiv a) (finProdFinEquiv b) := (rfl)

private def fourByFourBPoly {K : Type*} [CommRing K] (p q t : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    !![(q - p) * q, 0, 0, 0;
       (q - p) * t, 0, (q - p) * p, 0;
       (q - p) * t, (q - p) * p, 0, 0;
       2 * t ^ 2, -((q - p) * t), -((q - p) * t), (q - p) * q]

private theorem fourByFourBPoly_apply {K : Type*} [CommRing K] (p q t : K) (a b : Fin 2 × Fin 2) :
    fourByFourBPoly p q t a b =
      (!![(q - p) * q, 0, 0, 0;
          (q - p) * t, 0, (q - p) * p, 0;
          (q - p) * t, (q - p) * p, 0, 0;
          2 * t ^ 2, -((q - p) * t), -((q - p) * t), (q - p) * q] : Matrix (Fin 4) (Fin 4) K)
        (finProdFinEquiv a) (finProdFinEquiv b) := (rfl)

private theorem fourByFourB_eq_inv_smul_poly {K : Type*} [Field K] {p q : K}
    (hpq : p ≠ q) (t : K) :
    fourByFourB p q t = (q - p)⁻¹ • fourByFourBPoly p q t := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [fourByFourB_apply, fourByFourBPoly_apply, finProdFinEquiv, hqp];
    field_simp [hqp]

/-- Concrete $4 \times 4$ Temperley--Lieb generator `T` from `main.tex:1952`, defined over an
arbitrary `[Ring K]` (in particular `ℚ` and `ℝ`). -/
def fourByFourT {K : Type*} [Ring K] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    !![0, 0, 0, 0;
       0, -1, 1, 0;
       0, 1, -1, 0;
       0, 0, 0, 0]

theorem fourByFourT_def {K : Type*} [Ring K] :
    (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        !![0, 0, 0, 0;
           0, -1, 1, 0;
           0, 1, -1, 0;
           0, 0, 0, 0] := (rfl)

@[simp]
theorem fourByFourT_apply {K : Type*} [Ring K] (a b : Fin 2 × Fin 2) :
    (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) a b =
      if a.1 = a.2 ∨ b.1 = b.2 then 0 else if a = b then (-1 : K) else 1 := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [fourByFourT_def, finProdFinEquiv]

/-- Real specialization of `fourByFourT`, used to check real scalar-multiple identities. -/
def fourByFourTReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fourByFourT

theorem fourByFourTReal_def :
    fourByFourTReal = (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := (rfl)

@[simp]
theorem fourByFourTReal_apply (a b : Fin 2 × Fin 2) :
    fourByFourTReal a b =
      if a.1 = a.2 ∨ b.1 = b.2 then 0 else if a = b then (-1 : ℝ) else 1 :=
  fourByFourT_apply a b

/-- Pushing `fourByFourT (K := ℚ)` forward via `Rat.castHom ℝ` yields `fourByFourTReal`. -/
theorem fourByFourT_mapMatrix_ratCast :
    (Rat.castHom ℝ).mapMatrix (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) =
      fourByFourTReal := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_ratCast, fourByFourT_apply,
    fourByFourTReal_apply]
  split_ifs <;> norm_num

/-- Non-vanishing of `fourByFourT` over any nontrivial ring (e.g. `ℚ` or `ℝ`). -/
theorem fourByFourT_ne_zero {K : Type*} [Ring K] [Nontrivial K] :
    (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) ≠ 0 := by
  intro h
  have h01 := congrArg (fun M ↦ M (0, 1) (1, 0)) h
  simp only [fourByFourT_apply, Matrix.zero_apply] at h01
  norm_num at h01

theorem fourByFourTReal_ne_zero : fourByFourTReal ≠ 0 :=
  fourByFourT_ne_zero (K := ℝ)

/-- Over any nontrivial ring, the embedded generators $T_{12}$ and $T_{23}$ are distinct. -/
theorem fourByFourT_embed12_ne_embed23 {K : Type*} [Ring K] [Nontrivial K] :
    embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) ≠
      embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) := by
  intro h
  have h0 := congrArg (fun M ↦ M (0, 1, 0) (1, 0, 0)) h
  simp only [embed12_apply, embed23_apply, fourByFourT_apply] at h0
  norm_num at h0

/-- Quadratic Temperley--Lieb relation $T^2 = -2 T$ (`main.tex:1960-1972`). -/
theorem fourByFourT_sq {K : Type*} [Ring K] :
    (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) * fourByFourT =
      (-2 : K) • fourByFourT := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem fourByFourTReal_sq : fourByFourTReal * fourByFourTReal = (-2 : ℝ) • fourByFourTReal :=
  fourByFourT_sq (K := ℝ)

/-- First cubic Temperley--Lieb absorption relation $T_{12} T_{23} T_{12} = T_{12}$. -/
theorem fourByFourT_tl_12_23_12 {K : Type*} [Ring K] :
    embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
        embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) =
      embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [embed12_mul_embed23_mul_embed12_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases f <;> simp [Fin.sum_univ_two, embed12_apply]

/-- Second cubic Temperley--Lieb absorption relation $T_{23} T_{12} T_{23} = T_{23}$. -/
theorem fourByFourT_tl_23_12_23 {K : Type*} [Ring K] :
    embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
        embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) =
      embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [embed23_mul_embed12_mul_embed23_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
    fin_cases f <;> simp [Fin.sum_univ_two, embed23_apply]

/-- The embedded operators $T_{12}$ and $T_{23}$ satisfy `SatisfiesTLRelations 3 (-2)` over
any `[Ring K]`. -/
theorem fourByFourT_tl {K : Type*} [Ring K] :
    SatisfiesTLRelations 3 (-2 : K)
      ![embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K),
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)] := by
  rw [satisfiesTLRelations_three_iff_isTemperleyLiebPair, isTemperleyLiebPair_iff_mul_self]
  refine ⟨?_, ?_, fourByFourT_tl_12_23_12, fourByFourT_tl_23_12_23⟩
  · rw [← embed12_mul, fourByFourT_sq, embed12_smul]
  · rw [← embed23_mul, fourByFourT_sq, embed23_smul]

/-- Three-strand `embedAdjacent` counterpart of `fourByFourT_tl`. -/
theorem fourByFourT_embedAdjacent_tl {K : Type*} [Ring K] :
    SatisfiesTLRelations 3 (-2 : K)
      ![embedAdjacent (m := 3) (0 : Fin 2)
          (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K),
        embedAdjacent (m := 3) (1 : Fin 2)
          (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)] := by
  rw [satisfiesTLRelations_three_iff_isTemperleyLiebPair, isTemperleyLiebPair_iff_mul_self]
  have h1 : embedAdjacent (m := 3) (0 : Fin 2)
        (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
      embedAdjacent (m := 3) (0 : Fin 2) fourByFourT =
      (-2 : K) • embedAdjacent (m := 3) (0 : Fin 2) fourByFourT := by
    rw [← embedAdjacent_mul, fourByFourT_sq, embedAdjacent_smul]
  have h2 : embedAdjacent (m := 3) (1 : Fin 2)
        (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) *
      embedAdjacent (m := 3) (1 : Fin 2) fourByFourT =
      (-2 : K) • embedAdjacent (m := 3) (1 : Fin 2) fourByFourT := by
    rw [← embedAdjacent_mul, fourByFourT_sq, embedAdjacent_smul]
  refine ⟨h1, h2, ?_, ?_⟩
  · apply (Matrix.reindex (finThreeProdEquiv 2) (finThreeProdEquiv 2)).injective
    rw [reindex_same_mul, reindex_same_mul, reindex_embedAdjacent_three_zero,
      reindex_embedAdjacent_three_one, fourByFourT_tl_12_23_12]
  · apply (Matrix.reindex (finThreeProdEquiv 2) (finThreeProdEquiv 2)).injective
    rw [reindex_same_mul, reindex_same_mul, reindex_embedAdjacent_three_zero,
      reindex_embedAdjacent_three_one, fourByFourT_tl_23_12_23]

/-- Left absorption of $T$ into the $4 \times 4$ braid matrix: $B T = (-p) T$. -/
theorem fourByFourB_mul_T {K : Type*} [Field K] {p q : K} (hpq : p ≠ q) (t : K) :
    fourByFourB p q t * fourByFourT = (-p) • fourByFourT := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  rw [fourByFourB_eq_inv_smul_poly hpq t, smul_mul_assoc]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, fourByFourBPoly_apply,
      finProdFinEquiv]
  all_goals field_simp [hqp]

/-- Right absorption of $T$ into the $4 \times 4$ braid matrix: $T B = (-p) T$. -/
theorem fourByFourT_mul_B {K : Type*} [Field K] {p q : K} (hpq : p ≠ q) (t : K) :
    fourByFourT * fourByFourB p q t = (-p) • fourByFourT := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  rw [fourByFourB_eq_inv_smul_poly hpq t, mul_smul_comm]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, fourByFourBPoly_apply,
      finProdFinEquiv]
  all_goals field_simp [hqp]

/-- Quadratic factor identity $(B - q I)(B - p I) = (-p(q + p)) T$ whenever $p \neq q$. -/
theorem fourByFourB_sub_q_mul_sub_p {K : Type*} [Field K] {p q : K} (hpq : p ≠ q) (t : K) :
    (fourByFourB p q t - q • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)) *
        (fourByFourB p q t - p • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)) =
      (-p * (q + p)) • fourByFourT := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, fourByFourB_apply,
      finProdFinEquiv]
  all_goals field_simp [hqp]
  all_goals ring

/-- Cubic minimal-polynomial relation $(B - q I)(B - p I)(B + p I) = 0$ (`main.tex:1948`)
for $p \neq q$. -/
theorem fourByFourB_cubic {K : Type*} [Field K] {p q : K} (hpq : p ≠ q) (t : K) :
    (fourByFourB p q t - q • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)) *
        (fourByFourB p q t - p • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)) *
        (fourByFourB p q t + p • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)) = 0 := by
  rw [fourByFourB_sub_q_mul_sub_p hpq t, smul_mul_assoc, Matrix.mul_add, mul_smul_comm,
    Matrix.mul_one, fourByFourT_mul_B hpq]
  simp [neg_smul]

/-- Artin braid relation $B_{12} B_{23} B_{12} = B_{23} B_{12} B_{23}$ for `fourByFourB p q t`
whenever $p \neq q$. -/
theorem fourByFourB_braid {K : Type*} [Field K] {p q : K} (hpq : p ≠ q) (t : K) :
    embed12 (fourByFourB p q t) * embed23 (fourByFourB p q t) * embed12 (fourByFourB p q t) =
      embed23 (fourByFourB p q t) * embed12 (fourByFourB p q t) * embed23 (fourByFourB p q t) := by
  have hpoly :
      embed12 (fourByFourBPoly p q t) * embed23 (fourByFourBPoly p q t) *
          embed12 (fourByFourBPoly p q t) =
        embed23 (fourByFourBPoly p q t) * embed12 (fourByFourBPoly p q t) *
          embed23 (fourByFourBPoly p q t) := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [embed12_mul_embed23_mul_embed12_apply, embed23_mul_embed12_mul_embed23_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
      fin_cases f <;> simp [fourByFourBPoly_apply, Fin.sum_univ_two, finProdFinEquiv] <;> ring
  rw [fourByFourB_eq_inv_smul_poly hpq t]
  simp only [embed12_smul, embed23_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hpoly]

/-- Three-strand `SatisfiesBraidRelations` witness for `embedAdjacent` of `fourByFourB p q t`. -/
theorem fourByFourB_satisfiesBraidRelations {K : Type*} [Field K] {p q : K} (hpq : p ≠ q)
    (t : K) :
    SatisfiesBraidRelations 3
      ![embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t),
        embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t)] := by
  rw [satisfiesBraidRelations_iff]
  refine ⟨fun {i j} hij ↦ by omega, fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simp at hij
  · change embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t) =
      embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t)
    apply (Matrix.reindex (finThreeProdEquiv 2) (finThreeProdEquiv 2)).injective
    rw [reindex_same_mul, reindex_same_mul, reindex_embedAdjacent_three_zero,
      reindex_embedAdjacent_three_one, reindex_same_mul, reindex_same_mul,
      reindex_embedAdjacent_three_zero, reindex_embedAdjacent_three_one]
    exact fourByFourB_braid hpq t
  · change embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t) =
      embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (1 : Fin 2) (fourByFourB p q t) *
        embedAdjacent (m := 3) (0 : Fin 2) (fourByFourB p q t)
    apply (Matrix.reindex (finThreeProdEquiv 2) (finThreeProdEquiv 2)).injective
    rw [reindex_same_mul, reindex_same_mul, reindex_embedAdjacent_three_zero,
      reindex_embedAdjacent_three_one, reindex_same_mul, reindex_same_mul,
      reindex_embedAdjacent_three_zero, reindex_embedAdjacent_three_one]
    exact (fourByFourB_braid hpq t).symm
  · simp at hij

/-- Rational $4 \times 4$ Yang-Baxterized operator $\check{R}(u) = I - \frac{u}{k - u} T$ from
`main.tex:1976`. -/
def fourByFourCheckR {K : Type*} [Field K] (k u : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) - (u / (k - u)) • fourByFourT

theorem fourByFourCheckR_def {K : Type*} [Field K] (k u : K) :
    fourByFourCheckR k u =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) - (u / (k - u)) • fourByFourT := (rfl)

theorem fourByFourCheckR_apply {K : Type*} [Field K] (k u : K) (a b : Fin 2 × Fin 2) :
    fourByFourCheckR k u a b =
      (if a = b then (1 : K) else 0) - (u / (k - u)) * fourByFourT a b := by
  simp [fourByFourCheckR_def, Matrix.one_apply]

/-- Explicit $4 \times 4$ matrix form of `fourByFourCheckR k u` (`main.tex:1976-1981`) away from
the pole $u = k$. -/
theorem fourByFourCheckR_eq_matrix {K : Type*} [Field K] {k u : K} (huk : u ≠ k) :
    fourByFourCheckR k u =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        !![1, 0, 0, 0;
           0, k / (k - u), -u / (k - u), 0;
           0, -u / (k - u), k / (k - u), 0;
           0, 0, 0, 1] := by
  have hku : k - u ≠ 0 := sub_ne_zero.mpr huk.symm
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [fourByFourCheckR_apply, finProdFinEquiv]
  all_goals field_simp [hku]
  all_goals ring

@[simp]
theorem fourByFourCheckR_at_zero {K : Type*} [Field K] (k : K) (hk : k ≠ 0) :
    fourByFourCheckR k 0 = 1 := by
  rw [fourByFourCheckR_eq_matrix hk.symm]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [finProdFinEquiv, hk]

theorem fourByFourCheckR_hasInitialCondition {K : Type*} [Field K] (k : K) (hk : k ≠ 0) :
    HasInitialCondition (fourByFourCheckR k) (1 : K) := by
  rw [hasInitialCondition_iff, fourByFourCheckR_at_zero k hk, one_smul]

/-- Unitarity (first inversion) relation $\check{R}(-u)\,\check{R}(u) = I$ away from $u = \pm k$. -/
theorem fourByFourCheckR_unitarity {K : Type*} [Field K] {k u : K}
    (hu : u ≠ k) (hnu : u ≠ -k) :
    fourByFourCheckR k (-u) * fourByFourCheckR k u = 1 := by
  have hku : k - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hkpu : k - (-u) ≠ 0 := by
    intro h; apply hnu; linear_combination h
  have hdef : ∀ x : K,
      fourByFourCheckR k x =
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) + (-(x / (k - x))) • fourByFourT :=
    fun x ↦ by rw [fourByFourCheckR_def, sub_eq_add_neg, neg_smul]
  rw [hdef (-u), hdef u]
  have hmul :
      ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) + (-((-u) / (k - (-u)))) • fourByFourT) *
          (1 + (-(u / (k - u))) • fourByFourT) =
        1 + ((-((-u) / (k - (-u)))) + (-(u / (k - u))) +
          (-2) * (-((-u) / (k - (-u)))) * (-(u / (k - u)))) • fourByFourT := by
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
      mul_one, fourByFourT_sq]
    have hcomm :
        -(u / (k - u)) * (-((-u) / (k - -u)) * (-2 : K)) =
          (-2 : K) * -((-u) / (k - -u)) * -(u / (k - u)) := by ring
    rw [hcomm]
    module
  have hscalar :
      (-((-u) / (k - (-u)))) + (-(u / (k - u))) +
        (-2 : K) * (-((-u) / (k - (-u)))) * (-(u / (k - u))) = 0 := by
    field_simp [hku, hkpu]
    ring
  rw [hmul, hscalar, zero_smul, add_zero]

/-- Braid Yang-Baxter equation for `fourByFourCheckR` (`main.tex:1976`) away from the poles
$u = k$, $v = k$, and $u + v = k$. -/
theorem fourByFourCheckR_ybe_at {K : Type*} [Field K] {k u v : K}
    (hu : u ≠ k) (hv : v ≠ k) (huv : u + v ≠ k) :
    embed12 (fourByFourCheckR k u) * embed23 (fourByFourCheckR k (u + v)) *
        embed12 (fourByFourCheckR k v) =
      embed23 (fourByFourCheckR k v) * embed12 (fourByFourCheckR k (u + v)) *
        embed23 (fourByFourCheckR k u) := by
  let E : Fin 2 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
    ![embed12 fourByFourT, embed23 fourByFourT]
  let f : K → K := fun x ↦ -(x / (k - x))
  have h12 : ∀ x : K, embed12 (fourByFourCheckR k x) = tlAddAnsatz (m := 3) f E 0 x :=
    fun x ↦ by
      rw [fourByFourCheckR_def, embed12_one_sub_smul, tlAddAnsatz_apply (m := 3) f E 0 x]
      rfl
  have h23 : ∀ x : K, embed23 (fourByFourCheckR k x) = tlAddAnsatz (m := 3) f E 1 x :=
    fun x ↦ by
      rw [fourByFourCheckR_def, embed23_one_sub_smul, tlAddAnsatz_apply (m := 3) f E 1 x]
      rfl
  have hdiff := tlAddAnsatz_ybe_iff (fourByFourT_tl (K := K)) f (i := 0) (j := 1) (Or.inl rfl)
    u v
  have hku : k - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hkv : k - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hkuv : k - (u + v) ≠ 0 := sub_ne_zero.mpr huv.symm
  have hscalar : f u + f v + (-2 : K) * f u * f v + f u * f (u + v) * f v - f (u + v) = 0 := by
    dsimp only [f]
    field_simp [hku, hkv, hkuv]
    ring
  rw [hscalar, zero_smul] at hdiff
  simpa only [h12, h23] using sub_eq_zero.mp hdiff

/-- Concrete rational witness for `fourByFourB` (`p = 2, q = 3, t = 1`). -/
theorem fourByFourB_rat_witness :
    embed12 (fourByFourB (2 : ℚ) 3 1) * embed23 (fourByFourB (2 : ℚ) 3 1) *
        embed12 (fourByFourB (2 : ℚ) 3 1) =
      embed23 (fourByFourB (2 : ℚ) 3 1) * embed12 (fourByFourB (2 : ℚ) 3 1) *
        embed23 (fourByFourB (2 : ℚ) 3 1) ∧
    (fourByFourB (2 : ℚ) 3 1 - (3 : ℚ) • 1) *
        (fourByFourB (2 : ℚ) 3 1 - (2 : ℚ) • 1) *
        (fourByFourB (2 : ℚ) 3 1 + (2 : ℚ) • 1) = 0 ∧
    fourByFourB (2 : ℚ) 3 1 * fourByFourT = (-2 : ℚ) • fourByFourT ∧
    fourByFourT * fourByFourB (2 : ℚ) 3 1 = (-2 : ℚ) • fourByFourT :=
  ⟨fourByFourB_braid (by norm_num) 1, fourByFourB_cubic (by norm_num) 1,
    fourByFourB_mul_T (by norm_num) 1, fourByFourT_mul_B (by norm_num) 1⟩

/-- Concrete rational witness for `fourByFourCheckR` (`k = 5, u = 1, v = 2`) and
`fourByFourT_tl`. -/
theorem fourByFourCheckR_rat_witness :
    embed12 (fourByFourCheckR (5 : ℚ) 1) * embed23 (fourByFourCheckR (5 : ℚ) (1 + 2)) *
        embed12 (fourByFourCheckR (5 : ℚ) 2) =
      embed23 (fourByFourCheckR (5 : ℚ) 2) * embed12 (fourByFourCheckR (5 : ℚ) (1 + 2)) *
        embed23 (fourByFourCheckR (5 : ℚ) 1) ∧
    fourByFourCheckR (5 : ℚ) (-1) * fourByFourCheckR (5 : ℚ) 1 = 1 ∧
    fourByFourCheckR (5 : ℚ) 0 = 1 ∧
    SatisfiesTLRelations 3 (-2 : ℚ)
      ![embed12 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ),
        embed23 (fourByFourT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)] :=
  ⟨fourByFourCheckR_ybe_at (by norm_num) (by norm_num) (by norm_num),
    fourByFourCheckR_unitarity (by norm_num) (by norm_num),
    fourByFourCheckR_at_zero 5 (by norm_num), fourByFourT_tl⟩

/-- Concrete rational witness exercising `tlAddAnsatz_rational_unitarity` and
`tlAddAnsatz_rational_ybe_adj` on `fourByFourT_tl` (`k = 5, u = 1, v = 2`). -/
theorem tlAddAnsatz_rat_witness :
    let E : Fin 2 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℚ :=
      ![embed12 fourByFourT, embed23 fourByFourT]
    let f : ℚ → ℚ := fun x ↦ (2 / (-2 : ℚ)) * (x / (5 - x))
    tlAddAnsatz (m := 3) f E 0 1 * tlAddAnsatz (m := 3) f E 0 (-1) = 1 ∧
    tlAddAnsatz (m := 3) f E 0 1 * tlAddAnsatz (m := 3) f E 1 (1 + 2) *
        tlAddAnsatz (m := 3) f E 0 2 =
      tlAddAnsatz (m := 3) f E 1 2 * tlAddAnsatz (m := 3) f E 0 (1 + 2) *
        tlAddAnsatz (m := 3) f E 1 1 :=
  ⟨tlAddAnsatz_rational_unitarity (by norm_num) (fourByFourT_tl (K := ℚ)) (Or.inr rfl)
      5 0 (u := 1) (by norm_num) (by norm_num),
    tlAddAnsatz_rational_ybe_adj (by norm_num) (fourByFourT_tl (K := ℚ)) (Or.inr rfl)
      5 (i := 0) (j := 1) (Or.inl rfl) (u := 1) (v := 2) (by norm_num) (by norm_num)
      (by norm_num)⟩

end FourByFourModel

end Papers.arxiv_2305_03011

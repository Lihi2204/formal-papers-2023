module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.GeneralCriteria
public import Papers.arxiv_2305_04144.IntervalBasis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Polynomial Example (Example 3)

This module formalizes Example 3 (`\label{ConstructExampleTheoremIntOpRepGenKernLp}`) from
Section 4 (`\label{SecRepreBothLIExample}`) of Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.04144v1`) under standard Lean axioms, establishing both the general rank-2
biorthogonal/proportional covariance construction on $[0, 1]$ and its concrete polynomial
specialization on $L^p(\mathbb{R})$.

## Main declarations

* `Papers.«arxiv-2305.04144».ex3Gen_lhs_kernel_eq`,
  `Papers.«arxiv-2305.04144».ex3Gen_rhs_kernel_eq`,
  `Papers.«arxiv-2305.04144».ex3Gen_kernel_eq_of_dichotomy`,
  `Papers.«arxiv-2305.04144».ex3Gen_comp_eq_smul_comp_sq`,
  `Papers.«arxiv-2305.04144».ex3Gen_comp_eq_comp_aeval_monomial`: general rank-2
  biorthogonal/proportional kernel identities
  (`\eqref{ConstructExamplesGenSeparatedKernelsEqConclu}`) and monomial covariance
  $A B = \delta B A^2$ on $[0, 1]$.
* `Papers.«arxiv-2305.04144».ex3PolyLeftA`, `Papers.«arxiv-2305.04144».ex3PolyLeftB`,
  `Papers.«arxiv-2305.04144».ex3PolyRight`, `Papers.«arxiv-2305.04144».ex3PolyOpA`,
  `Papers.«arxiv-2305.04144».ex3PolyOpB`: concrete polynomial separable integral operators on
  `Lp ℝ p volume` and their explicit integral representations (`coeFn_ex3PolyOpA`,
  `coeFn_ex3PolyOpB`).
* `Papers.«arxiv-2305.04144».pairingQ_ex3PolyRight_ex3PolyLeftA`,
  `Papers.«arxiv-2305.04144».pairingQ_ex3PolyLeftA_ex3PolyRight`,
  `Papers.«arxiv-2305.04144».pairingQ_ex3PolyLeftB_ex3PolyRight`,
  `Papers.«arxiv-2305.04144».ex3Poly_lhs_kernel_eq`,
  `Papers.«arxiv-2305.04144».ex3Poly_rhs_kernel_eq`: exact biorthogonality pairings and kernel sum
  evaluations on $[0, 1]$ under $\alpha \le 0$ and $1 \le \beta$.
* `Papers.«arxiv-2305.04144».ex3PolyOpB_eq_neg_ex3PolyOpA`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_comp_self`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_sq`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_comp_ex3PolyOpB`,
  `Papers.«arxiv-2305.04144».ex3PolyOpB_comp_ex3PolyOpA_sq`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_comp_ex3PolyOpB_eq_comp_sq`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_commute_ex3PolyOpB`,
  `Papers.«arxiv-2305.04144».ex3PolyOpA_ne_zero`,
  `Papers.«arxiv-2305.04144».ex3PolyOpB_ne_zero`: operator identities $B = -A$, $A^2 = A$,
  $A B = B A^2 = -A$, commutativity $A B = B A$, and non-triviality $A \neq 0, B \neq 0$.

## Source correspondence

* Section 4, Example 3 (`\label{ConstructExampleTheoremIntOpRepGenKernLp}`, `main.tex`
  lines 2558–2608): `ex3Gen_lhs_kernel_eq`, `ex3Gen_rhs_kernel_eq`,
  `ex3Gen_kernel_eq_of_dichotomy`, `ex3Gen_comp_eq_smul_comp_sq`,
  `ex3Gen_comp_eq_comp_aeval_monomial`.
* Section 4, Example 3 (`main.tex` lines 2609–2657): `ex3PolyLeftA` through `ex3PolyOpB_ne_zero`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

/-! ### Section 1: General Rank-2 Biorthogonal/Proportional Construction on `[0, 1]` -/

section ExampleThreeGeneral

/-- Left-hand kernel reduction in Example 3 (`main.tex` lines 2574–2579): under off-diagonal
orthogonality `Q_{[0,1]}(b_k, c_m) = 0` (`k ≠ m`) and proportionality `a_m = α_m • b_m`,
`c_k = π_k • e_k`, the rank-2 composition kernel reduces to the diagonal sum. -/
theorem ex3Gen_lhs_kernel_eq {a b c e : Fin 2 → ℝ → ℝ} {αCoeff πCoeff : Fin 2 → ℝ}
    (hbc_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (b i) (c j) = 0)
    (ha_prop : ∀ m : Fin 2, a m = αCoeff m • b m)
    (hc_prop : ∀ k : Fin 2, c k = πCoeff k • e k) (t s : ℝ) :
    (∑ k : Fin 2, ∑ m : Fin 2,
        a m t * pairingQ volume (Set.Icc (0 : ℝ) 1) (b k) (c m) * e k s) =
      ∑ m : Fin 2,
        πCoeff m * αCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) * b m t * e m s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · rw [ha_prop m, hc_prop m, pairingQ_smul_right, Pi.smul_apply, smul_eq_mul]; ring
  · intro k _ hkm; rw [hbc_orth k m hkm, mul_zero, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- Right-hand kernel reduction in Example 3 (`main.tex` lines 2583–2591): under off-diagonal
orthogonality `Q_{[0,1]}(e_i, a_j) = 0` and `Q_{[0,1]}(c_i, a_j) = 0` (`i ≠ j`) and proportionality
`a_m = α_m • b_m`, `c_k = π_k • e_k`, the degree-2 iterated kernel reduces to the diagonal sum. -/
theorem ex3Gen_rhs_kernel_eq {a b c e : Fin 2 → ℝ → ℝ} {αCoeff πCoeff : Fin 2 → ℝ}
    (hea_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (e i) (a j) = 0)
    (hca_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (c i) (a j) = 0)
    (ha_prop : ∀ m : Fin 2, a m = αCoeff m • b m)
    (hc_prop : ∀ k : Fin 2, c k = πCoeff k • e k) (δ t s : ℝ) :
    (∑ k : Fin 2, ∑ idx : Fin 2 → Fin 2,
        δ * b k t * pairingQ volume (Set.Icc (0 : ℝ) 1) (e k) (a (idx 0)) *
          iterGamma volume (Set.Icc (0 : ℝ) 1) a c 1 idx * c (idx 1) s) =
      ∑ m : Fin 2,
        δ * αCoeff m ^ 2 * πCoeff m ^ 2 *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (e m) (b m) ^ 2 * b m t * e m s := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ m)]
  · simp only [iterGamma_succ, iterGamma_zero, one_mul]
    rw [ha_prop m, hc_prop m, pairingQ_smul_left, pairingQ_smul_right, pairingQ_smul_right,
      pairingQ_comm volume (Set.Icc (0 : ℝ) 1) (b m) (e m), Pi.smul_apply, smul_eq_mul]
    ring
  · intro idx _ hne
    by_cases h0 : idx 0 = m
    · have h1 : idx 1 ≠ m := fun h1 ↦ hne (funext fun v ↦ by fin_cases v <;> assumption)
      simp only [iterGamma_succ, iterGamma_zero, one_mul]
      have hlast : idx (Fin.last 1) = idx 1 := rfl
      have hcast : idx (Fin.last 0).castSucc = idx 0 := rfl
      rw [hlast, hcast, h0, pairingQ_comm volume (Set.Icc (0 : ℝ) 1) (a (idx 1)) (c m),
        hca_orth m (idx 1) h1.symm, mul_zero, zero_mul]
    · rw [hea_orth m (idx 0) (Ne.symm h0), mul_zero, zero_mul, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Diagonal kernel identity `\eqref{ConstructExamplesGenSeparatedKernelsEqConclu}` in Example 3
(`main.tex` lines 2593–2607) under the four-way scalar dichotomy for each `m : Fin 2`. -/
theorem ex3Gen_kernel_eq_of_dichotomy {b e : Fin 2 → ℝ → ℝ} {αCoeff πCoeff : Fin 2 → ℝ} {δ : ℝ}
    (hdich : ∀ m : Fin 2,
      αCoeff m = 0 ∨ πCoeff m = 0 ∨
        pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 0 ∨
        δ * αCoeff m * πCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 1)
    (t s : ℝ) :
    (∑ m : Fin 2,
        πCoeff m * αCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) * b m t * e m s) =
      ∑ m : Fin 2,
        δ * αCoeff m ^ 2 * πCoeff m ^ 2 *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (e m) (b m) ^ 2 * b m t * e m s := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pairingQ_comm volume (Set.Icc (0 : ℝ) 1) (e m) (b m)]
  rcases hdich m with hα0 | hπ0 | hq0 | h1
  · simp [hα0]
  · simp [hπ0]
  · simp [hq0]
  · linear_combination
      -(πCoeff m * αCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) * b m t * e m s) * h1

/-- General rank-2 monomial covariance construction in Example 3 (`main.tex` lines 2566–2608):
under off-diagonal orthogonality, proportionality, and the scalar dichotomy,
`A ∘L B = δ • (B ∘L (A ^ 2))` holds on `Lp ℝ p volume`. -/
theorem ex3Gen_comp_eq_smul_comp_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {a b c e : Fin 2 → ℝ → ℝ}
    (ha : ∀ m : Fin 2, MemLp (a m) p volume) (hb : ∀ k : Fin 2, MemLp (b k) p volume)
    (hc : ∀ m : Fin 2, MemLp (c m) q (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (he : ∀ k : Fin 2, MemLp (e k) q (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {αCoeff πCoeff : Fin 2 → ℝ} {δ : ℝ}
    (hea_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (e i) (a j) = 0)
    (hca_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (c i) (a j) = 0)
    (hbc_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (b i) (c j) = 0)
    (ha_prop : ∀ m : Fin 2, a m = αCoeff m • b m)
    (hc_prop : ∀ k : Fin 2, c k = πCoeff k • e k)
    (hdich : ∀ m : Fin 2,
      αCoeff m = 0 ∨ πCoeff m = 0 ∨
        pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 0 ∨
        δ * αCoeff m * πCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 1) :
    sepIntOp (Set.Icc (0 : ℝ) 1) ha hc ∘L sepIntOp (Set.Icc (0 : ℝ) 1) hb he =
      δ • (sepIntOp (Set.Icc (0 : ℝ) 1) hb he ∘L (sepIntOp (Set.Icc (0 : ℝ) 1) ha hc ^ 2)) := by
  rw [corDiedroRelBothIntOPGenSeptedKernels_sameDomain measurableSet_Icc ha hc hb he δ 1]
  refine Filter.Eventually.of_forall fun r ↦ ?_
  have hlast : ∀ idx : Fin 2 → Fin 2, idx (Fin.last 1) = idx 1 := fun _ ↦ rfl
  simp_rw [hlast]
  rw [ex3Gen_lhs_kernel_eq hbc_orth ha_prop hc_prop,
    ex3Gen_rhs_kernel_eq hea_orth hca_orth ha_prop hc_prop,
    ex3Gen_kernel_eq_of_dichotomy hdich]

/-- Polynomial `aeval` form `A ∘L B = B ∘L (aeval A (monomial 2 δ))` of
`ex3Gen_comp_eq_smul_comp_sq`. -/
theorem ex3Gen_comp_eq_comp_aeval_monomial {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {a b c e : Fin 2 → ℝ → ℝ}
    (ha : ∀ m : Fin 2, MemLp (a m) p volume) (hb : ∀ k : Fin 2, MemLp (b k) p volume)
    (hc : ∀ m : Fin 2, MemLp (c m) q (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (he : ∀ k : Fin 2, MemLp (e k) q (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {αCoeff πCoeff : Fin 2 → ℝ} {δ : ℝ}
    (hea_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (e i) (a j) = 0)
    (hca_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (c i) (a j) = 0)
    (hbc_orth : ∀ i j : Fin 2, i ≠ j → pairingQ volume (Set.Icc (0 : ℝ) 1) (b i) (c j) = 0)
    (ha_prop : ∀ m : Fin 2, a m = αCoeff m • b m)
    (hc_prop : ∀ k : Fin 2, c k = πCoeff k • e k)
    (hdich : ∀ m : Fin 2,
      αCoeff m = 0 ∨ πCoeff m = 0 ∨
        pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 0 ∨
        δ * αCoeff m * πCoeff m * pairingQ volume (Set.Icc (0 : ℝ) 1) (b m) (e m) = 1) :
    sepIntOp (Set.Icc (0 : ℝ) 1) ha hc ∘L sepIntOp (Set.Icc (0 : ℝ) 1) hb he =
      sepIntOp (Set.Icc (0 : ℝ) 1) hb he ∘L
        Polynomial.aeval (sepIntOp (Set.Icc (0 : ℝ) 1) ha hc) (Polynomial.monomial 2 δ) := by
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ContinuousLinearMap.comp_smul]
  exact ex3Gen_comp_eq_smul_comp_sq ha hb hc he hea_orth hca_orth hbc_orth ha_prop hc_prop hdich

end ExampleThreeGeneral

/-! ### Section 2: Concrete Polynomial Specialization on `[0, 1]` -/

section ExampleThreePolynomial

/-- Left kernel factors `a_1, a_2` for the concrete polynomial operator `A` in Example 3
(`main.tex` line 2623, 0-indexed on `Fin 2`). -/
def ex3PolyLeftA (α β : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t * if i = 0 then -6 * t else 12 * t ^ 2

/-- Definitional unfolding lemma for `ex3PolyLeftA`. -/
theorem ex3PolyLeftA_def (α β : ℝ) (i : Fin 2) (t : ℝ) :
    ex3PolyLeftA α β i t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t * if i = 0 then -6 * t else 12 * t ^ 2 := by
  rfl

@[simp]
theorem ex3PolyLeftA_zero (α β t : ℝ) :
    ex3PolyLeftA α β 0 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (-6 * t) := by
  simp [ex3PolyLeftA]

@[simp]
theorem ex3PolyLeftA_one (α β t : ℝ) :
    ex3PolyLeftA α β 1 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (12 * t ^ 2) := by
  simp [ex3PolyLeftA]

/-- Left kernel factors `b_1, b_2` for the concrete polynomial operator `B` in Example 3
(`main.tex` line 2625, 0-indexed on `Fin 2`). -/
def ex3PolyLeftB (α β : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t * if i = 0 then 6 * t else -12 * t ^ 2

/-- Definitional unfolding lemma for `ex3PolyLeftB`. -/
theorem ex3PolyLeftB_def (α β : ℝ) (i : Fin 2) (t : ℝ) :
    ex3PolyLeftB α β i t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t * if i = 0 then 6 * t else -12 * t ^ 2 := by
  rfl

@[simp]
theorem ex3PolyLeftB_zero (α β t : ℝ) :
    ex3PolyLeftB α β 0 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (6 * t) := by
  simp [ex3PolyLeftB]

@[simp]
theorem ex3PolyLeftB_one (α β t : ℝ) :
    ex3PolyLeftB α β 1 t = (Set.Icc α β).indicator (fun _ ↦ 1) t * (-12 * t ^ 2) := by
  simp [ex3PolyLeftB]

/-- Shared right kernel factors `c_1 = e_1 = 4s - 3`, `c_2 = e_2 = 3s - 2` in Example 3
(`main.tex` lines 2624, 2626, 0-indexed on `Fin 2`). -/
def ex3PolyRight (i : Fin 2) (s : ℝ) : ℝ :=
  if i = 0 then 4 * s - 3 else 3 * s - 2

/-- Definitional unfolding lemma for `ex3PolyRight`. -/
theorem ex3PolyRight_def (i : Fin 2) (s : ℝ) :
    ex3PolyRight i s = if i = 0 then 4 * s - 3 else 3 * s - 2 := by
  rfl

@[simp]
theorem ex3PolyRight_zero (s : ℝ) : ex3PolyRight 0 s = 4 * s - 3 := by simp [ex3PolyRight]

@[simp]
theorem ex3PolyRight_one (s : ℝ) : ex3PolyRight 1 s = 3 * s - 2 := by simp [ex3PolyRight]

/-- `ex3PolyLeftA α β i` belongs to `L^p(ℝ, volume)` for every `p`. -/
theorem ex3PolyLeftA_memLp (p : ℝ≥0∞) (α β : ℝ) (i : Fin 2) :
    MemLp (ex3PolyLeftA α β i) p volume := by
  rw [funext (ex3PolyLeftA_def α β i)]
  refine memLp_indicator_mul_of_continuousOn_Icc (Continuous.continuousOn ?_) p
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

/-- `ex3PolyLeftB α β i` belongs to `L^p(ℝ, volume)` for every `p`. -/
theorem ex3PolyLeftB_memLp (p : ℝ≥0∞) (α β : ℝ) (i : Fin 2) :
    MemLp (ex3PolyLeftB α β i) p volume := by
  rw [funext (ex3PolyLeftB_def α β i)]
  refine memLp_indicator_mul_of_continuousOn_Icc (Continuous.continuousOn ?_) p
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

/-- `ex3PolyRight i` belongs to `L^q(volume.restrict [0, 1])` for every `q`. -/
theorem ex3PolyRight_memLp (q : ℝ≥0∞) (i : Fin 2) :
    MemLp (ex3PolyRight i) q (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [funext (ex3PolyRight_def i)]
  refine memLp_of_continuousOn_Icc (Continuous.continuousOn ?_) q
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

/-- Concrete polynomial integral operator `A` on `Lp ℝ p volume` in Example 3
(`main.tex` lines 2610–2628). -/
def ex3PolyOpA (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] (α β : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q)

/-- Definitional unfolding lemma for `ex3PolyOpA`. -/
theorem ex3PolyOpA_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] (α β : ℝ) :
    ex3PolyOpA p q α β =
      sepIntOp (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q) := by
  rfl

/-- Concrete polynomial integral operator `B` on `Lp ℝ p volume` in Example 3
(`main.tex` lines 2610–2628). -/
def ex3PolyOpB (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] (α β : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc (0 : ℝ) 1) (ex3PolyLeftB_memLp p α β) (ex3PolyRight_memLp q)

/-- Definitional unfolding lemma for `ex3PolyOpB`. -/
theorem ex3PolyOpB_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] (α β : ℝ) :
    ex3PolyOpB p q α β =
      sepIntOp (Set.Icc (0 : ℝ) 1) (ex3PolyLeftB_memLp p α β) (ex3PolyRight_memLp q) := by
  rfl

/-- Explicit integral formula for `ex3PolyOpA` (`main.tex` lines 2612, 2616). -/
theorem coeFn_ex3PolyOpA (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex3PolyOpA p q α β x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (0 : ℝ) 1,
        (Set.Icc α β).indicator (fun _ ↦ 1) t *
          (-6 * t * (4 * s - 3) + 12 * t ^ 2 * (3 * s - 2)) * x s := by
  rw [ex3PolyOpA_def]
  filter_upwards [coeFn_sepIntOp (Set.Icc (0 : ℝ) 1)
    (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_two, ex3PolyLeftA_zero, ex3PolyLeftA_one, ex3PolyRight_zero,
    ex3PolyRight_one]
  ring

/-- Explicit integral formula for `ex3PolyOpB` (`main.tex` lines 2612, 2617). -/
theorem coeFn_ex3PolyOpB (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) (x : Lp ℝ p (volume : Measure ℝ)) :
    (ex3PolyOpB p q α β x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc (0 : ℝ) 1,
        (Set.Icc α β).indicator (fun _ ↦ 1) t *
          (6 * t * (4 * s - 3) - 12 * t ^ 2 * (3 * s - 2)) * x s := by
  rw [ex3PolyOpB_def]
  filter_upwards [coeFn_sepIntOp (Set.Icc (0 : ℝ) 1)
    (ex3PolyLeftB_memLp p α β) (ex3PolyRight_memLp q) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_two, ex3PolyLeftB_zero, ex3PolyLeftB_one, ex3PolyRight_zero,
    ex3PolyRight_one]
  ring

private theorem pairingQ_Icc01_linear_quad {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (a₁ a₀ b₂ b₁ : ℝ) :
    pairingQ volume (Set.Icc (0 : ℝ) 1)
      (fun s ↦ a₁ * s + a₀)
      (fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * (b₂ * s ^ 2 + b₁ * s)) =
      a₁ * b₂ / 4 + (a₀ * b₂ + a₁ * b₁) / 3 + a₀ * b₁ / 2 := by
  rw [pairingQ_def]
  have hcongr : Set.EqOn
      (fun s ↦ (a₁ * s + a₀) *
        ((Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s * (b₂ * s ^ 2 + b₁ * s)))
      (fun s ↦ a₁ * b₂ * s ^ 3 + (a₀ * b₂ + a₁ * b₁) * s ^ 2 + a₀ * b₁ * s)
      (Set.Icc (0 : ℝ) 1) := fun s hs ↦ by
    have hs' : s ∈ Set.Icc α β := ⟨hα.trans hs.1, hs.2.trans hβ⟩
    simp only [Set.indicator_of_mem hs']; ring
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ a₁ * b₂ * x ^ 4 / 4 + (a₀ * b₂ + a₁ * b₁) * x ^ 3 / 3 + a₀ * b₁ * x ^ 2 / 2)
      (a₁ * b₂ * s ^ 3 + (a₀ * b₂ + a₁ * b₁) * s ^ 2 + a₀ * b₁ * s) s := fun s ↦ by
    have h4 : HasDerivAt (fun x : ℝ ↦ a₁ * b₂ * x ^ 4 / 4) (a₁ * b₂ * s ^ 3) s := by
      convert ((hasDerivAt_pow 4 s).const_mul (a₁ * b₂)).div_const 4 using 1; push_cast; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ (a₀ * b₂ + a₁ * b₁) * x ^ 3 / 3)
        ((a₀ * b₂ + a₁ * b₁) * s ^ 2) s := by
      convert ((hasDerivAt_pow 3 s).const_mul (a₀ * b₂ + a₁ * b₁)).div_const 3 using 1
      push_cast; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ a₀ * b₁ * x ^ 2 / 2) (a₀ * b₁ * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (a₀ * b₁)).div_const 2 using 1; push_cast; ring
    exact (h4.add h3).add h2
  have hcont : Continuous (fun s : ℝ ↦
      a₁ * b₂ * s ^ 3 + (a₀ * b₂ + a₁ * b₁) * s ^ 2 + a₀ * b₁ * s) := by fun_prop
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont.intervalIntegrable 0 1)]
  ring

/-- Biorthogonality pairings `Q_{[0,1]}(e_i, a_j) = δ_{i,j}` in Example 3
(`main.tex` lines 2633–2634). -/
theorem pairingQ_ex3PolyRight_ex3PolyLeftA {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (i j : Fin 2) :
    pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight i) (ex3PolyLeftA α β j) =
      if i = j then 1 else 0 := by
  have hl : ex3PolyRight i =
      fun s ↦ (if i = 0 then 4 else 3) * s + (if i = 0 then -3 else -2) := by
    ext s; by_cases hi : i = 0 <;> simp only [ex3PolyRight_def, hi, ↓reduceIte] <;> ring
  have hr : ex3PolyLeftA α β j = fun s ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) s *
      ((if j = 0 then 0 else 12) * s ^ 2 + (if j = 0 then -6 else 0) * s) := by
    ext s; by_cases hj : j = 0 <;> simp only [ex3PolyLeftA_def, hj, ↓reduceIte] <;> ring
  rw [hl, hr, pairingQ_Icc01_linear_quad hα hβ]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Symmetric pairings `γ_{j,i} = Q_{[0,1]}(a_i, c_j) = δ_{i,j}` in Example 3
(`main.tex` lines 2635–2636). -/
theorem pairingQ_ex3PolyLeftA_ex3PolyRight {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (i j : Fin 2) :
    pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA α β i) (ex3PolyRight j) =
      if i = j then 1 else 0 := by
  rw [pairingQ_comm, pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Pairings `Q_{[0,1]}(b_i, c_j) = -δ_{i,j}` in Example 3 (`main.tex` lines 2641–2643). -/
theorem pairingQ_ex3PolyLeftB_ex3PolyRight {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (i j : Fin 2) :
    pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftB α β i) (ex3PolyRight j) =
      if i = j then -1 else 0 := by
  have hneg : ex3PolyLeftB α β i = -ex3PolyLeftA α β i := by
    ext t; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.neg_apply,
      ex3PolyLeftB_zero, ex3PolyLeftA_zero, ex3PolyLeftB_one, ex3PolyLeftA_one] <;> ring
  rw [hneg, pairingQ_neg_left, pairingQ_ex3PolyLeftA_ex3PolyRight hα hβ]
  split_ifs <;> ring

/-- Explicit evaluation of the left-hand composition kernel sum in Example 3
(`main.tex` lines 2641–2644). -/
theorem ex3Poly_lhs_kernel_eq {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) (t s : ℝ) :
    (∑ k : Fin 2, ∑ m : Fin 2,
        ex3PolyLeftA α β m t *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftB α β k) (ex3PolyRight m) *
          ex3PolyRight k s) =
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        (6 * t * (4 * s - 3) - 12 * t ^ 2 * (3 * s - 2)) := by
  simp only [Fin.sum_univ_two, pairingQ_ex3PolyLeftB_ex3PolyRight hα hβ, Fin.isValue,
    ↓reduceIte, Fin.zero_eq_one_iff, one_ne_zero, ex3PolyLeftA_zero,
    ex3PolyLeftA_one, ex3PolyRight_zero, ex3PolyRight_one]
  norm_num; ring

/-- Explicit evaluation of the right-hand iterated kernel sum in Example 3
(`main.tex` lines 2647–2652). -/
theorem ex3Poly_rhs_kernel_eq {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) (t s : ℝ) :
    (∑ k : Fin 2, ∑ idx : Fin 2 → Fin 2,
        ex3PolyLeftB α β k t *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight k) (ex3PolyLeftA α β (idx 0)) *
          iterGamma volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA α β) ex3PolyRight 1 idx *
          ex3PolyRight (idx 1) s) =
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        (6 * t * (4 * s - 3) - 12 * t ^ 2 * (3 * s - 2)) := by
  have h1 := ex3Gen_rhs_kernel_eq
    (a := ex3PolyLeftA α β) (b := ex3PolyLeftB α β) (c := ex3PolyRight) (e := ex3PolyRight)
    (αCoeff := fun _ ↦ -1) (πCoeff := fun _ ↦ 1)
    (fun i j hij ↦ by simp [pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ, hij])
    (fun i j hij ↦ by simp [pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ, hij])
    (fun m ↦ by
      ext x; fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, ex3PolyLeftA_zero, ex3PolyLeftB_zero, ex3PolyLeftA_one,
        ex3PolyLeftB_one] <;> ring)
    (fun k ↦ by ext x; simp) 1 t s
  have h2 : (∑ k : Fin 2, ∑ idx : Fin 2 → Fin 2,
        ex3PolyLeftB α β k t *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight k) (ex3PolyLeftA α β (idx 0)) *
          iterGamma volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA α β) ex3PolyRight 1 idx *
          ex3PolyRight (idx 1) s) =
      ∑ k : Fin 2, ∑ idx : Fin 2 → Fin 2,
        1 * ex3PolyLeftB α β k t *
          pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight k) (ex3PolyLeftA α β (idx 0)) *
          iterGamma volume (Set.Icc (0 : ℝ) 1) (ex3PolyLeftA α β) ex3PolyRight 1 idx *
          ex3PolyRight (idx 1) s := by simp [one_mul]
  rw [h2, h1]
  simp only [Fin.sum_univ_two, pairingQ_comm volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight _),
    pairingQ_ex3PolyLeftB_ex3PolyRight hα hβ, Fin.isValue, ↓reduceIte, ex3PolyLeftB_zero,
    ex3PolyLeftB_one, ex3PolyRight_zero, ex3PolyRight_one]
  ring

/-- `B = -A` for all `α, β : ℝ` in Example 3. -/
theorem ex3PolyOpB_eq_neg_ex3PolyOpA (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β : ℝ) :
    ex3PolyOpB p q α β = -ex3PolyOpA p q α β := by
  ext x
  filter_upwards [coeFn_ex3PolyOpB p q α β x, Lp.coeFn_neg (ex3PolyOpA p q α β x),
    coeFn_ex3PolyOpA p q α β x] with t hB hneg hA
  change (ex3PolyOpB p q α β x : ℝ → ℝ) t = (-(ex3PolyOpA p q α β x) : Lp ℝ p volume) t
  rw [hB, hneg, Pi.neg_apply, hA, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)

/-- `A ∘L A = A` under `α ≤ 0` and `1 ≤ β` in Example 3 (`main.tex` line 2656). -/
theorem ex3PolyOpA_comp_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ∘L ex3PolyOpA p q α β = ex3PolyOpA p q α β := by
  ext x
  rw [ex3PolyOpA_def]
  filter_upwards [coeFn_sepIntOp_comp_sum (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q)
      (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q) x,
    coeFn_sepIntOp_sum (Set.Icc (0 : ℝ) 1)
      (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q) x] with t hcomp hsingle
  rw [hcomp, hsingle]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ]

/-- Idempotence `A ^ 2 = A` under `α ≤ 0` and `1 ≤ β` in Example 3 (`main.tex` line 2656). -/
theorem ex3PolyOpA_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ^ 2 = ex3PolyOpA p q α β := by
  rw [pow_two, ContinuousLinearMap.mul_def, ex3PolyOpA_comp_self hα hβ]

/-- `A ∘L B = -A` under `α ≤ 0` and `1 ≤ β` in Example 3 (`main.tex` line 2656). -/
theorem ex3PolyOpA_comp_ex3PolyOpB {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ∘L ex3PolyOpB p q α β = -ex3PolyOpA p q α β := by
  rw [ex3PolyOpB_eq_neg_ex3PolyOpA, ContinuousLinearMap.comp_neg, ex3PolyOpA_comp_self hα hβ]

/-- `B ∘L (A ^ 2) = -A` under `α ≤ 0` and `1 ≤ β` in Example 3 (`main.tex` line 2656). -/
theorem ex3PolyOpB_comp_ex3PolyOpA_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpB p q α β ∘L (ex3PolyOpA p q α β ^ 2) = -ex3PolyOpA p q α β := by
  rw [ex3PolyOpA_sq hα hβ, ex3PolyOpB_eq_neg_ex3PolyOpA, ContinuousLinearMap.neg_comp,
    ex3PolyOpA_comp_self hα hβ]

/-- Covariance relation `A ∘L B = B ∘L (A ^ 2)` under `α ≤ 0` and `1 ≤ β` in Example 3
(`main.tex` lines 2629, 2655). -/
theorem ex3PolyOpA_comp_ex3PolyOpB_eq_comp_sq {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ∘L ex3PolyOpB p q α β =
      ex3PolyOpB p q α β ∘L (ex3PolyOpA p q α β ^ 2) := by
  rw [ex3PolyOpA_comp_ex3PolyOpB hα hβ, ex3PolyOpB_comp_ex3PolyOpA_sq hα hβ]

/-- Commutativity `A ∘L B = B ∘L A` under `α ≤ 0` and `1 ≤ β` in Example 3
(`main.tex` line 2656). -/
theorem ex3PolyOpA_commute_ex3PolyOpB {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ∘L ex3PolyOpB p q α β =
      ex3PolyOpB p q α β ∘L ex3PolyOpA p q α β := by
  rw [ex3PolyOpA_comp_ex3PolyOpB hα hβ, ex3PolyOpB_eq_neg_ex3PolyOpA,
    ContinuousLinearMap.neg_comp, ex3PolyOpA_comp_self hα hβ]

/-- Non-triviality `ex3PolyOpA p q α β ≠ 0` under `α ≤ 0` and `1 ≤ β` (including `p = q = 2`). -/
theorem ex3PolyOpA_ne_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpA p q α β ≠ 0 := by
  intro hzero
  have hmem : MemLp (ex3PolyLeftA α β 0) p volume := ex3PolyLeftA_memLp p α β 0
  let x : Lp ℝ p (volume : Measure ℝ) := hmem.toLp (ex3PolyLeftA α β 0)
  have hx_ae : (x : ℝ → ℝ) =ᵐ[volume] ex3PolyLeftA α β 0 := hmem.coeFn_toLp
  have hAx_zero : (ex3PolyOpA p q α β x : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [hzero, zero_apply]; exact Lp.coeFn_zero ℝ p volume
  have hAx_eq : (ex3PolyOpA p q α β x : ℝ → ℝ) =ᵐ[volume] ex3PolyLeftA α β 0 := by
    rw [ex3PolyOpA_def]
    filter_upwards [coeFn_sepIntOp_sum (Set.Icc (0 : ℝ) 1)
      (ex3PolyLeftA_memLp p α β) (ex3PolyRight_memLp q) x] with t ht
    rw [ht]
    have hq0 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight 0) x = 1 := by
      rw [pairingQ_congr_ae_right volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight 0)
          (ae_restrict_of_ae hx_ae), pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ]
      rfl
    have hq1 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight 1) x = 0 := by
      rw [pairingQ_congr_ae_right volume (Set.Icc (0 : ℝ) 1) (ex3PolyRight 1)
          (ae_restrict_of_ae hx_ae), pairingQ_ex3PolyRight_ex3PolyLeftA hα hβ]
      simp
    rw [Fin.sum_univ_two, hq0, hq1]; ring
  have ha0 : ex3PolyLeftA α β 0 =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    ae_restrict_of_ae (hAx_eq.symm.trans hAx_zero)
  have hlin : (fun t : ℝ ↦ -6 * t) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ha0] with t ht ht0
    have ht' : t ∈ Set.Icc α β := ⟨hα.trans ht.1, ht.2.trans hβ⟩
    simpa [ex3PolyLeftA_zero, Set.indicator_of_mem ht'] using ht0
  have h1 : (-6 : ℝ) * 1 = 0 :=
    ae_eq_zero_of_continuousOn_Icc zero_lt_one (Continuous.continuousOn (by fun_prop))
      hlin 1 ⟨zero_le_one, le_rfl⟩
  norm_num at h1

/-- Non-triviality `ex3PolyOpB p q α β ≠ 0` under `α ≤ 0` and `1 ≤ β` (including `p = q = 2`). -/
theorem ex3PolyOpB_ne_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) :
    ex3PolyOpB p q α β ≠ 0 := by
  rw [ex3PolyOpB_eq_neg_ex3PolyOpA, neg_ne_zero]; exact ex3PolyOpA_ne_zero hα hβ

end ExampleThreePolynomial

end Papers.arxiv_2305_04144

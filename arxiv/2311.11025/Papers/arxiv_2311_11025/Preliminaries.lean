module

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Analysis.Fourier.PrimeUncertainty
public import PaperLib.Combinatorics.Additive.GowersUncertainty.CubeCount
public import PaperLib.Combinatorics.Additive.GowersUncertainty.SelfDuality
public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import Mathlib.Combinatorics.Additive.Energy

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Estimation of function's
   supports under arithmetic constraints", arXiv:2311.11025, https://arxiv.org/abs/2311.11025.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11025/README.md.
-/

/-!
# Preliminaries for Estimation of Function Supports Under Arithmetic Constraints

This module formalizes Sections 1 and 2 of Norbert Hegyvári, *"Estimation of function's supports
under arithmetic constraints"* (`arXiv:2311.11025`), connecting additive combinatorics, Boolean
Fourier analysis on $\mathbb{F}_2^n$, coordinate influences, and uncertainty inequalities.

## Main declarations

- `Papers.arxiv_2311_11025.IsZeroOneValued`: $\{0, 1\}$-valued Boolean predicate on
  $\mathbb{F}_2^n \to \mathbb{R}$.
- `Papers.arxiv_2311_11025.boolInd`: real $\{0, 1\}$-indicator of a subset
  $A \subseteq \mathbb{F}_2^n$.
- `Papers.arxiv_2311_11025.expectFin2`, `Papers.arxiv_2311_11025.innerFin2`: normalized
  uniform expectation $\mathbb{E}$ and inner product $\langle f, g \rangle$ on $\mathbb{F}_2^n$.
- `Papers.arxiv_2311_11025.walshCharZ2`, `Papers.arxiv_2311_11025.fourierZ2`,
  `Papers.arxiv_2311_11025.fourierSupport`: Walsh characters $\chi_r$, Fourier transform
  $\widehat{f}$, and Fourier support $\mathrm{supp}(\widehat{f})$ on $\mathbb{F}_2^n$, bridged to
  `CommunicationComplexity.walshChar` and `CommunicationComplexity.fourierCoeff`.
- `Papers.arxiv_2311_11025.convZ2`, `Papers.arxiv_2311_11025.convZ2_assoc`,
  `Papers.arxiv_2311_11025.fourierZ2_convZ2`: normalized convolution on $\mathbb{F}_2^n$,
  associativity, and convolution-product theorem.
- `Papers.arxiv_2311_11025.innerFin2_eq_sum_fourierZ2`,
  `Papers.arxiv_2311_11025.expectFin2_sq_eq_sum_fourierZ2`,
  `Papers.arxiv_2311_11025.sum_fourierZ2_boolInd_sq`: Plancherel, Parseval, and indicator
  Parseval identities.
- `Papers.arxiv_2311_11025.donoho_stark_finiteAbelian`,
  `Papers.arxiv_2311_11025.donoho_stark_fin2`,
  `Papers.arxiv_2311_11025.tao_prime_uncertainty`: Donoho–Stark uncertainty on finite abelian
  groups and $\mathbb{F}_2^n$, plus the prime-field uncertainty remark.
- `Papers.arxiv_2311_11025.coordInfZ2`, `Papers.arxiv_2311_11025.totalInfZ2`,
  `Papers.arxiv_2311_11025.coordInfZ2_le_one`, `Papers.arxiv_2311_11025.totalInfZ2_le`:
  coordinate and total influences on $\mathbb{F}_2^n$.
- `Papers.arxiv_2311_11025.card_sq_le_addEnergy`,
  `Papers.arxiv_2311_11025.addEnergy_le_card_cube`: elementary additive energy bounds
  $|A|^2 \le E(A) \le |A|^3$.

## Source correspondence

- `main.tex` (Section 1, , prime-field remark):
  `donoho_stark_finiteAbelian`, `donoho_stark_fin2`, `tao_prime_uncertainty`, `IsZeroOneValued`,
  `boolInd`.
- `main.tex` (Section 2, ):
  `card_sq_le_addEnergy`, `addEnergy_le_card_cube`, `expectFin2`, `innerFin2`, `walshCharZ2`,
  `convZ2`, `convZ2_assoc`, `fourierZ2`, `fourierZ2_convZ2`, `innerFin2_eq_sum_fourierZ2`,
  `expectFin2_sq_eq_sum_fourierZ2`, `sum_fourierZ2_boolInd_sq`, `coordInfZ2`, `totalInfZ2`,
  `fourierSupport`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11025

open Finset
open scoped BigOperators Combinatorics.Additive

/-! ### Section 1 & 2: Additive Energy Bounds and Uncertainty Principles -/

section AdditiveEnergy

variable {n : ℕ}

/-- Elementary lower bound $|A|^2 \le E(A)$ for the additive energy of a finite subset
$A \subseteq \mathbb{F}_2^n$, realized by diagonal quadruples $(a_1, a_2, a_1, a_2)$. -/
theorem card_sq_le_addEnergy (A : Finset (Fin n → ZMod 2)) :
    #A ^ 2 ≤ E[A] :=
  Finset.le_addEnergy_self

/-- Elementary upper bound $E(A) \le |A|^3$ for the additive energy of a finite subset
$A \subseteq \mathbb{F}_2^n$, since $a_1, a_2, a_3$ uniquely determine $a_4$. -/
theorem addEnergy_le_card_cube (A : Finset (Fin n → ZMod 2)) :
    E[A] ≤ #A ^ 3 :=
  Finset.addEnergy_le_card_pow_three A

end AdditiveEnergy

/-! ### Boolean Indicators, Uniform Expectation, and Inner Product on $\mathbb{F}_2^n$ -/

section IndicatorAndExpect

/-- Predicate asserting that $f : \mathbb{F}_2^n \to \mathbb{R}$ is $\{0, 1\}$-valued
(Boolean). -/
def IsZeroOneValued {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  ∀ x : Fin n → ZMod 2, f x = 0 ∨ f x = 1

/-- Definitional unfolding of `Papers.arxiv_2311_11025.IsZeroOneValued`. -/
lemma isZeroOneValued_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    IsZeroOneValued f = ∀ x : Fin n → ZMod 2, f x = 0 ∨ f x = 1 := rfl

/-- Characterization of `IsZeroOneValued`. -/
@[simp, grind =]
lemma isZeroOneValued_iff {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    IsZeroOneValued f ↔ ∀ x : Fin n → ZMod 2, f x = 0 ∨ f x = 1 := Iff.rfl

/-- Real $\{0, 1\}$-indicator function of a finite subset $A \subseteq \mathbb{F}_2^n$. -/
def boolInd {n : ℕ} (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℝ :=
  if x ∈ A then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2311_11025.boolInd`. -/
lemma boolInd_def {n : ℕ} (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    boolInd A x = if x ∈ A then 1 else 0 := rfl

/-- Pointwise evaluation of `boolInd` when $x \in A$. -/
@[simp, grind =]
lemma boolInd_of_mem {n : ℕ} {A : Finset (Fin n → ZMod 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ A) : boolInd A x = 1 := by
  simp [boolInd_def, hx]

/-- Pointwise evaluation of `boolInd` when $x \notin A$. -/
@[simp, grind =]
lemma boolInd_of_notMem {n : ℕ} {A : Finset (Fin n → ZMod 2)} {x : Fin n → ZMod 2}
    (hx : x ∉ A) : boolInd A x = 0 := by
  simp [boolInd_def, hx]

/-- Every subset indicator `boolInd A` is $\{0, 1\}$-valued. -/
lemma isZeroOneValued_boolInd {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    IsZeroOneValued (boolInd A) := by
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

/-- Every $\{0, 1\}$-valued function $f : \mathbb{F}_2^n \to \mathbb{R}$ equals `boolInd` of
its support finset. -/
lemma eq_boolInd_supportFinset {n : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsZeroOneValued f) :
    f = boolInd (Function.supportFinset f) := by
  ext x
  rcases hf x with hx | hx
  · simp [hx]
  · simp [hx]

/-- The support finset of `boolInd A` equals $A$. -/
@[simp, grind =]
lemma supportFinset_boolInd {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    Function.supportFinset (boolInd A) = A := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

/-- Complement indicator identity `boolInd (Finset.univ \ A) x = 1 - boolInd A x`. -/
lemma boolInd_sdiff_univ {n : ℕ} (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    boolInd (Finset.univ \ A) x = 1 - boolInd A x := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- Uniform expected value $\mathbb{E}(f) := 2^{-n} \sum_{x \in \mathbb{F}_2^n} f(x)$. -/
noncomputable def expectFin2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, f x

/-- Definitional unfolding of `Papers.arxiv_2311_11025.expectFin2`. -/
lemma expectFin2_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    expectFin2 f = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, f x := rfl

/-- Expectation of a constant function is the constant. -/
@[simp]
lemma expectFin2_const {n : ℕ} (c : ℝ) :
    expectFin2 (fun _ : Fin n → ZMod 2 ↦ c) = c := by
  simp only [expectFin2_def, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel_left₀ (by positivity) c

/-- Zero function has expectation $0$. -/
@[simp, grind =]
lemma expectFin2_zero {n : ℕ} : expectFin2 (0 : (Fin n → ZMod 2) → ℝ) = 0 :=
  expectFin2_const 0

/-- Expectation is additive. -/
lemma expectFin2_add {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    expectFin2 (fun x ↦ f x + g x) = expectFin2 f + expectFin2 g := by
  simp [expectFin2_def, Finset.sum_add_distrib, mul_add]

/-- Expectation is subtractive. -/
lemma expectFin2_sub {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    expectFin2 (fun x ↦ f x - g x) = expectFin2 f - expectFin2 g := by
  simp [expectFin2_def, Finset.sum_sub_distrib, mul_sub]

/-- Expectation scales homogeneously. -/
lemma expectFin2_smul {n : ℕ} (c : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    expectFin2 (fun x ↦ c * f x) = c * expectFin2 f := by
  simp [expectFin2_def, ← Finset.mul_sum, mul_left_comm]

/-- Expectation is monotone. -/
lemma expectFin2_mono {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ} (h : ∀ x, f x ≤ g x) :
    expectFin2 f ≤ expectFin2 g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ h x) (by positivity)

/-- Expectation of `boolInd A` equals $|A| / 2^n$. -/
@[simp, grind =]
lemma expectFin2_boolInd {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    expectFin2 (boolInd A) = (#A : ℝ) / (2 : ℝ) ^ n := by
  rw [expectFin2_def, div_eq_inv_mul]
  congr 1
  simp_rw [boolInd_def]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Expectation of the square of `boolInd A` equals $|A| / 2^n$. -/
@[simp]
lemma expectFin2_boolInd_sq {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    expectFin2 (fun x ↦ boolInd A x ^ 2) = (#A : ℝ) / (2 : ℝ) ^ n := by
  have hsq : (fun x : Fin n → ZMod 2 ↦ boolInd A x ^ 2) = boolInd A := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsq, expectFin2_boolInd]

/-- Normalized inner product $\langle f, g \rangle := \mathbb{E}(f g)$ on $\mathbb{F}_2^n$. -/
noncomputable def innerFin2 {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) : ℝ :=
  expectFin2 (fun x ↦ f x * g x)

/-- Definitional unfolding of `Papers.arxiv_2311_11025.innerFin2`. -/
lemma innerFin2_def {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    innerFin2 f g = expectFin2 (fun x ↦ f x * g x) := rfl

/-- Symmetry of `innerFin2`. -/
lemma innerFin2_comm {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    innerFin2 f g = innerFin2 g f := by
  simp only [innerFin2_def, mul_comm]

end IndicatorAndExpect

/-! ### Walsh Characters, Fourier Transform, and Convolution on $\mathbb{F}_2^n$ -/

section FourierAndConv

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

private lemma zmod2_neg_eq_self {n : ℕ} (x : Fin n → ZMod 2) : -x = x := by
  ext i
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h (x i)

/-- Walsh character $\chi_r(y) := (-1)^{\langle r, y \rangle_2}$ on $\mathbb{F}_2^n$, defined via
`CommunicationComplexity.walshChar` under `BooleanFunction.boolVecEquivZMod2` and
`BooleanFunction.boolSupport`. -/
def walshCharZ2 {n : ℕ} (r y : Fin n → ZMod 2) : ℝ :=
  CommunicationComplexity.walshChar
    (BooleanFunction.boolSupport ((BooleanFunction.boolVecEquivZMod2 n).symm r))
    ((BooleanFunction.boolVecEquivZMod2 n).symm y)

/-- Explicit product formula $\chi_r(y) = \prod_i (-1)^{r_i y_i}$ in terms of `boolSign`. -/
lemma walshCharZ2_eq_prod {n : ℕ} (r y : Fin n → ZMod 2) :
    walshCharZ2 r y =
      ∏ i : Fin n, CommunicationComplexity.boolSign ((r i * y i) == 1) := by
  rw [walshCharZ2, BooleanFunction.walshChar_boolSupport_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [BooleanFunction.boolVecEquivZMod2_symm_apply]
  rcases zmod2_eq_zero_or_one (r i) with hr | hr <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    simp [hr, hy]

/-- Direct link to `CommunicationComplexity.walshChar` on the Boolean hypercube. -/
lemma walshCharZ2_comp_equiv {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshCharZ2
        (BooleanFunction.boolVecEquivZMod2 n ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S))
        (BooleanFunction.boolVecEquivZMod2 n x) =
      CommunicationComplexity.walshChar S x := by
  rw [walshCharZ2, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← BooleanFunction.boolSupportOrderIso_apply, OrderIso.apply_symm_apply]

/-- Symmetry $\chi_r(y) = \chi_y(r)$. -/
lemma walshCharZ2_comm {n : ℕ} (r y : Fin n → ZMod 2) :
    walshCharZ2 r y = walshCharZ2 y r := by
  rw [walshCharZ2, BooleanFunction.walshChar_boolSupport_comm, ← walshCharZ2]

/-- Character value at $r = 0$ is $1$. -/
@[simp, grind =]
lemma walshCharZ2_zero_left {n : ℕ} (y : Fin n → ZMod 2) :
    walshCharZ2 0 y = 1 := by
  rw [walshCharZ2_eq_prod]
  have h01 : ((0 : ZMod 2) == 1) = false := by decide
  simp [h01]

/-- Character value at $y = 0$ is $1$. -/
@[simp, grind =]
lemma walshCharZ2_zero_right {n : ℕ} (r : Fin n → ZMod 2) :
    walshCharZ2 r 0 = 1 := by
  rw [walshCharZ2_comm, walshCharZ2_zero_left]

/-- Multiplicativity of Walsh characters under addition in $\mathbb{F}_2^n$. -/
lemma walshCharZ2_add_right {n : ℕ} (r y z : Fin n → ZMod 2) :
    walshCharZ2 r (y + z) = walshCharZ2 r y * walshCharZ2 r z := by
  simp only [walshCharZ2_eq_prod, ← Finset.prod_mul_distrib, ← CommunicationComplexity.boolSign_bne]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Pi.add_apply, mul_add]
  rcases zmod2_eq_zero_or_one (r i) with hr | hr <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
    simp [hr, hy, hz]

/-- Multiplicativity in the frequency variable. -/
lemma walshCharZ2_add_left {n : ℕ} (r s y : Fin n → ZMod 2) :
    walshCharZ2 (r + s) y = walshCharZ2 r y * walshCharZ2 s y := by
  rw [walshCharZ2_comm, walshCharZ2_add_right, walshCharZ2_comm y r, walshCharZ2_comm y s]

/-- Self-product of a Walsh character is $1$. -/
@[simp, grind =]
lemma walshCharZ2_mul_self {n : ℕ} (r y : Fin n → ZMod 2) :
    walshCharZ2 r y * walshCharZ2 r y = 1 := by
  rw [← walshCharZ2_add_right, zmod2_vec_add_self, walshCharZ2_zero_right]

/-- Character orthogonality $\sum_{y} \chi_r(y) = 2^n \mathbf{1}_{r = 0}$. -/
theorem sum_walshCharZ2 {n : ℕ} (r : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, walshCharZ2 r y) = if r = 0 then (2 : ℝ) ^ n else 0 := by
  have heq : (∑ y : Fin n → ZMod 2, walshCharZ2 r y) =
      ∑ x : CommunicationComplexity.Hypercube n,
        CommunicationComplexity.walshChar
          (BooleanFunction.boolSupport ((BooleanFunction.boolVecEquivZMod2 n).symm r)) x := by
    rw [← (BooleanFunction.boolVecEquivZMod2 n).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [walshCharZ2]
  have hiff :
      BooleanFunction.boolSupport ((BooleanFunction.boolVecEquivZMod2 n).symm r) = ∅ ↔ r = 0 := by
    rw [Finset.eq_empty_iff_forall_notMem, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [BooleanFunction.mem_boolSupport_iff, BooleanFunction.boolVecEquivZMod2_symm_apply,
      Pi.zero_apply]
    have hbit : ∀ a : ZMod 2, (a == 1) ≠ true ↔ a = 0 := by decide
    exact hbit (r i)
  rw [heq, CommunicationComplexity.sum_univ_walshChar_eq]
  by_cases hr : r = 0
  · rw [ite_eq_left (hiff.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (mt hiff.mp hr), ite_eq_right hr]

/-- Normalized Fourier transform $\widehat{f}(r) := \langle f, \chi_r \rangle$ on
$\mathbb{F}_2^n$. -/
noncomputable def fourierZ2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (r : Fin n → ZMod 2) : ℝ :=
  innerFin2 f (walshCharZ2 r)

/-- Definitional unfolding of `Papers.arxiv_2311_11025.fourierZ2`. -/
lemma fourierZ2_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (r : Fin n → ZMod 2) :
    fourierZ2 f r = innerFin2 f (walshCharZ2 r) := rfl

/-- Bridge identifying `fourierZ2 f r` with `CommunicationComplexity.fourierCoeff` on the Boolean
hypercube. -/
theorem fourierZ2_eq_fourierCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (r : Fin n → ZMod 2) :
    fourierZ2 f r =
      CommunicationComplexity.fourierCoeff (f ∘ BooleanFunction.boolVecEquivZMod2 n)
        (BooleanFunction.boolSupport ((BooleanFunction.boolVecEquivZMod2 n).symm r)) := by
  rw [fourierZ2_def, innerFin2_def, expectFin2_def, CommunicationComplexity.fourierCoeff_def,
    CommunicationComplexity.walshCoeff_def]
  congr 1
  rw [← (BooleanFunction.boolVecEquivZMod2 n).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [walshCharZ2]

/-- Subset-indexed Fourier coefficient equality via `boolSupportOrderIso`. -/
theorem fourierCoeff_comp_equiv_eq_fourierZ2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (S : Finset (Fin n)) :
    CommunicationComplexity.fourierCoeff (f ∘ BooleanFunction.boolVecEquivZMod2 n) S =
      fourierZ2 f (BooleanFunction.boolVecEquivZMod2 n
        ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S)) := by
  rw [fourierZ2_eq_fourierCoeff, Equiv.symm_apply_apply,
    ← BooleanFunction.boolSupportOrderIso_apply, OrderIso.apply_symm_apply]

/-- Fourier coefficient of a constant function vanishes at $r \neq 0$ and equals the constant
at $r = 0$. -/
lemma fourierZ2_const {n : ℕ} (c : ℝ) (r : Fin n → ZMod 2) :
    fourierZ2 (fun _ : Fin n → ZMod 2 ↦ c) r = if r = 0 then c else 0 := by
  rw [fourierZ2_def, innerFin2_def, expectFin2_def]
  simp_rw [← Finset.mul_sum, sum_walshCharZ2]
  split_ifs with hr
  · rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  · simp

/-- Fourier transform at frequency $0$ equals the expectation $\mathbb{E}(f)$. -/
@[simp, grind =]
lemma fourierZ2_zero {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    fourierZ2 f 0 = expectFin2 f := by
  simp [fourierZ2_def, innerFin2_def]

/-- Linearity of `fourierZ2` under subtraction. -/
lemma fourierZ2_sub {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (r : Fin n → ZMod 2) :
    fourierZ2 (fun x ↦ f x - g x) r = fourierZ2 f r - fourierZ2 g r := by
  simp only [fourierZ2_def, innerFin2_def, sub_mul, expectFin2_sub]

/-- Finite Fourier support
$\mathrm{supp}(\widehat{f}) := \{r \in \mathbb{F}_2^n \mid \widehat{f}(r) \ne 0\}$. -/
noncomputable def fourierSupport {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    Finset (Fin n → ZMod 2) :=
  Function.supportFinset (fourierZ2 f)

/-- Definitional unfolding of `Papers.arxiv_2311_11025.fourierSupport`. -/
lemma fourierSupport_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    fourierSupport f = Function.supportFinset (fourierZ2 f) := rfl

/-- Membership in `fourierSupport f`. -/
@[simp, grind =]
lemma mem_fourierSupport_iff {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} {r : Fin n → ZMod 2} :
    r ∈ fourierSupport f ↔ fourierZ2 f r ≠ 0 :=
  Function.mem_supportFinset_iff

/-- Complement of an indicator has the exact same Fourier support as the original indicator. -/
lemma fourierSupport_boolInd_sdiff_univ {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    fourierSupport (boolInd (Finset.univ \ A)) = fourierSupport (boolInd A) := by
  ext r
  simp only [mem_fourierSupport_iff]
  have hfn : boolInd (Finset.univ \ A) = fun x ↦ 1 - boolInd A x :=
    funext (boolInd_sdiff_univ A)
  rw [hfn, fourierZ2_sub, fourierZ2_const]
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, fourierZ2_zero, expectFin2_boolInd]
    have hposA : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    have hlt : #A < 2 ^ n := by
      have hss : A ⊂ Finset.univ := (Finset.subset_univ A).ssubset_of_ne hAnu
      simpa [Fintype.card_fun, ZMod.card] using Finset.card_lt_card hss
    have hltR : (#A : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hlt
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    constructor <;> intro _
    · exact div_ne_zero hposA.ne' h2n.ne'
    · exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one h2n).mpr hltR))
  · simp [hr]

/-- For a nonempty proper subset $A \subsetneq \mathbb{F}_2^n$, the Fourier support of `boolInd A`
has cardinality at least $2$. -/
theorem two_le_card_fourierSupport_boolInd {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    2 ≤ #(fourierSupport (boolInd A)) := by
  have h0_mem : (0 : Fin n → ZMod 2) ∈ fourierSupport (boolInd A) := by
    rw [mem_fourierSupport_iff, fourierZ2_zero, expectFin2_boolInd]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hAne.card_pos.ne') (by positivity)
  have hex_ne : ∃ r : Fin n → ZMod 2, r ≠ 0 ∧ r ∈ fourierSupport (boolInd A) := by
    by_contra! hall
    have hinv : ∀ x : Fin n → ZMod 2,
        boolInd A x = ∑ r : Fin n → ZMod 2, fourierZ2 (boolInd A) r * walshCharZ2 r x := by
      intro x
      have hci := CommunicationComplexity.fourier_inversion
        (boolInd A ∘ BooleanFunction.boolVecEquivZMod2 n)
        ((BooleanFunction.boolVecEquivZMod2 n).symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hci
      rw [hci]
      symm
      rw [← Equiv.sum_comp
        (((BooleanFunction.boolSupportOrderIso (Fin n)).symm.toEquiv).trans
          (BooleanFunction.boolVecEquivZMod2 n))
        (fun r ↦ fourierZ2 (boolInd A) r * walshCharZ2 r x)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [Equiv.trans_apply, OrderIso.coe_toEquiv]
      rw [fourierCoeff_comp_equiv_eq_fourierZ2,
        ← walshCharZ2_comp_equiv S ((BooleanFunction.boolVecEquivZMod2 n).symm x),
        Equiv.apply_symm_apply]
    have hconst : ∀ x : Fin n → ZMod 2, boolInd A x = expectFin2 (boolInd A) := fun x ↦ by
      rw [hinv x, Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have hrnot : r ∉ fourierSupport (boolInd A) := hall r hr0
        rw [mem_fourierSupport_iff, not_not] at hrnot
        rw [hrnot, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ 0) hmem
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ : ∃ b : Fin n → ZMod 2, b ∉ A := by
      by_contra! hsub
      exact hAnu (Finset.eq_univ_iff_forall.mpr hsub)
    have h01 : (0 : ℝ) = 1 := by
      calc (0 : ℝ) = boolInd A b := (boolInd_of_notMem hb).symm
        _ = expectFin2 (boolInd A) := hconst b
        _ = boolInd A a := (hconst a).symm
        _ = 1 := boolInd_of_mem ha
    norm_num at h01
  obtain ⟨r, hr0, hrmem⟩ := hex_ne
  have hsub : {0, r} ⊆ fourierSupport (boolInd A) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact h0_mem
    · rw [Finset.mem_singleton.mp hy']
      exact hrmem
  simpa [Finset.card_pair hr0.symm] using Finset.card_le_card hsub

/-- Plancherel identity on $\mathbb{F}_2^n$:
$\langle f, g \rangle = \sum_{r \in \mathbb{F}_2^n} \widehat{f}(r)\,\widehat{g}(r)$. -/
theorem innerFin2_eq_sum_fourierZ2 {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    innerFin2 f g = ∑ r : Fin n → ZMod 2, fourierZ2 f r * fourierZ2 g r := by
  have heq : (∑ r : Fin n → ZMod 2, fourierZ2 f r * fourierZ2 g r) =
      ∑ S : Finset (Fin n),
        CommunicationComplexity.fourierCoeff (f ∘ BooleanFunction.boolVecEquivZMod2 n) S *
          CommunicationComplexity.fourierCoeff (g ∘ BooleanFunction.boolVecEquivZMod2 n) S := by
    rw [← (BooleanFunction.boolVecEquivZMod2 n).sum_comp]
    refine Equiv.sum_comp (BooleanFunction.boolSupportOrderIso (Fin n)).symm.toEquiv
      (fun x ↦ fourierZ2 f (BooleanFunction.boolVecEquivZMod2 n x) *
        fourierZ2 g (BooleanFunction.boolVecEquivZMod2 n x)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [fourierCoeff_comp_equiv_eq_fourierZ2]
  rw [heq]
  simp_rw [CommunicationComplexity.fourierCoeff_def]
  have hpl := CommunicationComplexity.walsh_plancherel
    (f ∘ BooleanFunction.boolVecEquivZMod2 n)
    (g ∘ BooleanFunction.boolVecEquivZMod2 n)
  calc innerFin2 f g
      = ((2 : ℝ) ^ n)⁻¹ *
          ∑ x : CommunicationComplexity.Hypercube n,
            (f ∘ BooleanFunction.boolVecEquivZMod2 n) x *
              (g ∘ BooleanFunction.boolVecEquivZMod2 n) x := by
          rw [innerFin2_def, expectFin2_def]
          congr 1
          exact ((BooleanFunction.boolVecEquivZMod2 n).sum_comp (fun y ↦ f y * g y)).symm
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
          ((2 : ℝ) ^ n * ∑ x : CommunicationComplexity.Hypercube n,
            (f ∘ BooleanFunction.boolVecEquivZMod2 n) x *
              (g ∘ BooleanFunction.boolVecEquivZMod2 n) x) := by
          rw [mul_assoc ((2 : ℝ) ^ n)⁻¹ ((2 : ℝ) ^ n)⁻¹,
            inv_mul_cancel_left₀ (by positivity)]
    _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
          ∑ S : Finset (Fin n),
            CommunicationComplexity.walshCoeff (f ∘ BooleanFunction.boolVecEquivZMod2 n) S *
              CommunicationComplexity.walshCoeff (g ∘ BooleanFunction.boolVecEquivZMod2 n) S := by
          rw [hpl]
    _ = ∑ S : Finset (Fin n),
          (((2 : ℝ) ^ n)⁻¹ * CommunicationComplexity.walshCoeff
            (f ∘ BooleanFunction.boolVecEquivZMod2 n) S) *
          (((2 : ℝ) ^ n)⁻¹ * CommunicationComplexity.walshCoeff
            (g ∘ BooleanFunction.boolVecEquivZMod2 n) S) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by ring

/-- Parseval identity on $\mathbb{F}_2^n$:
$\mathbb{E}(f^2) = \sum_{r \in \mathbb{F}_2^n} \widehat{f}(r)^2$. -/
theorem expectFin2_sq_eq_sum_fourierZ2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    expectFin2 (fun x ↦ f x ^ 2) = ∑ r : Fin n → ZMod 2, fourierZ2 f r ^ 2 := by
  simpa [innerFin2_def, sq] using innerFin2_eq_sum_fourierZ2 f f

/-- Indicator Parseval identity:
$\sum_{r \in \mathbb{F}_2^n} \widehat{\mathbf{1}_A}(r)^2 = |A| / 2^n$. -/
theorem sum_fourierZ2_boolInd_sq {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    ∑ r : Fin n → ZMod 2, fourierZ2 (boolInd A) r ^ 2 = (#A : ℝ) / (2 : ℝ) ^ n := by
  rw [← expectFin2_sq_eq_sum_fourierZ2, expectFin2_boolInd_sq]

/-- Normalized convolution $(f \ast g)(x) := \mathbb{E}_y(f(y)\,g(x + y))$ on $\mathbb{F}_2^n$. -/
noncomputable def convZ2 {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  expectFin2 (fun y ↦ f y * g (x + y))

/-- Definitional unfolding of `Papers.arxiv_2311_11025.convZ2`. -/
lemma convZ2_def {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) :
    convZ2 f g x = expectFin2 (fun y ↦ f y * g (x + y)) := rfl

/-- Associativity of normalized convolution on $\mathbb{F}_2^n$:
$f \ast (g \ast h) = (f \ast g) \ast h$. -/
theorem convZ2_assoc {n : ℕ} (f g h : (Fin n → ZMod 2) → ℝ) :
    convZ2 f (convZ2 g h) = convZ2 (convZ2 f g) h := by
  ext x
  simp only [convZ2_def, expectFin2_def]
  have hL : ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, (f y * (((2 : ℝ) ^ n)⁻¹ *
      ∑ z : Fin n → ZMod 2, g z * h (x + y + z))) =
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
        ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2, f y * g z * h (x + y + z) := by
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, (f y * (((2 : ℝ) ^ n)⁻¹ *
          ∑ z : Fin n → ZMod 2, g z * h (x + y + z)))
        = ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
            ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (f y * g z * h (x + y + z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [mul_comm (f y), mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
            ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2, f y * g z * h (x + y + z) := by
          simp_rw [← Finset.mul_sum]
  have hR : ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod 2, ((((2 : ℝ) ^ n)⁻¹ *
      ∑ y : Fin n → ZMod 2, f y * g (u + y)) * h (x + u)) =
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
        ∑ u : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, f y * g (u + y) * h (x + u) := by
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ u : Fin n → ZMod 2, ((((2 : ℝ) ^ n)⁻¹ *
          ∑ y : Fin n → ZMod 2, f y * g (u + y)) * h (x + u))
        = ∑ u : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (f y * g (u + y) * h (x + u)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
            ∑ u : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, f y * g (u + y) * h (x + u) := by
          simp_rw [← Finset.mul_sum]
  rw [hL, hR]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ ?_
  have hyz : (y + z) + y = z := by
    rw [add_comm y z, add_assoc, zmod2_vec_add_self, add_zero]
  have hxyz : x + (y + z) = x + y + z := by abel
  have heq : Equiv.addLeft y z = y + z := rfl
  change f y * g z * h (x + y + z) = f y * g (Equiv.addLeft y z + y) * h (x + Equiv.addLeft y z)
  rw [heq, hyz, hxyz]

/-- Fourier transform of a convolution on $\mathbb{F}_2^n$ is the pointwise product:
$\widehat{f \ast g}(r) = \widehat{f}(r)\,\widehat{g}(r)$. -/
theorem fourierZ2_convZ2 {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (r : Fin n → ZMod 2) :
    fourierZ2 (convZ2 f g) r = fourierZ2 f r * fourierZ2 g r := by
  simp only [fourierZ2_def, innerFin2_def, convZ2_def, expectFin2_def]
  have hL : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2,
      (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, f y * g (x + y)) * walshCharZ2 r x =
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
        ∑ y : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, f y * g (x + y) * walshCharZ2 r x := by
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2,
          (((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → ZMod 2, f y * g (x + y)) * walshCharZ2 r x
        = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (f y * g (x + y) * walshCharZ2 r x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
            ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, f y * g (x + y) * walshCharZ2 r x := by
          simp_rw [← Finset.mul_sum]
      _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
            ∑ y : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, f y * g (x + y) * walshCharZ2 r x := by
          rw [Finset.sum_comm]
  have hshift : ∀ y : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, f y * g (x + y) * walshCharZ2 r x) =
        (f y * walshCharZ2 r y) * ∑ z : Fin n → ZMod 2, g z * walshCharZ2 r z := fun y ↦ by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
    have hadd : x + y = Equiv.addRight y x := rfl
    have hx : walshCharZ2 r x = walshCharZ2 r y * walshCharZ2 r (x + y) := by
      calc walshCharZ2 r x = walshCharZ2 r (y + (x + y)) := by
            rw [← add_assoc, add_comm y x, add_assoc, zmod2_vec_add_self, add_zero]
        _ = walshCharZ2 r y * walshCharZ2 r (x + y) := walshCharZ2_add_right r y (x + y)
    rw [← hadd, hx]
    ring
  rw [hL]
  simp_rw [hshift, ← Finset.sum_mul]
  ring

end FourierAndConv

/-! ### Donoho–Stark Uncertainty Principle and Prime-Field Remark -/

section UncertaintyPrinciples

/-- **Donoho–Stark uncertainty principle** on any finite abelian group $G$:
for every nonzero complex-valued function $f : G \to \mathbb{C}$,
$|G| \le |\mathrm{supp}(f)| \cdot |\mathrm{supp}(\widehat{f})|$. -/
theorem donoho_stark_finiteAbelian {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℂ} (hf : f ≠ 0) :
    Fintype.card G ≤ (Function.support f).ncard * (Function.support (AddChar.dft f)).ncard :=
  AddChar.card_le_ncard_support_mul_ncard_support_dft hf

private lemma stdAddChar_two_eq_boolSign (z : ZMod 2) :
    ZMod.stdAddChar z = (CommunicationComplexity.boolSign (z == 1) : ℂ) := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · change ZMod.stdAddChar (0 : ZMod 2) = (1 : ℂ)
    simp
  · have h1 : ZMod.stdAddChar (1 : ZMod 2) = (-1 : ℂ) := by
      have hsq : ZMod.stdAddChar (1 : ZMod 2) ^ 2 = 1 := by
        rw [sq, ← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide,
          AddChar.map_zero_eq_one]
      have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := by
        intro h
        exact absurd (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
          (by decide)
      exact (sq_eq_one_iff.mp hsq).resolve_left hne
    have h11 : ((1 : ZMod 2) == 1) = true := by decide
    rw [h1, h11, CommunicationComplexity.boolSign_true]
    norm_num

private lemma stdAddChar_neg_dotProduct_eq_walshCharZ2 {n : ℕ} (r x : Fin n → ZMod 2) :
    ZMod.stdAddChar (-dotProduct r x) = (walshCharZ2 r x : ℂ) := by
  have hneg : -dotProduct r x = dotProduct r x := by
    have h0 := zmod2_add_self (dotProduct r x)
    exact neg_eq_iff_add_eq_zero.mpr h0
  rw [hneg, walshCharZ2_eq_prod, dotProduct]
  clear hneg
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, AddChar.map_add_eq_mul, Finset.prod_insert his, ih,
      stdAddChar_two_eq_boolSign, Complex.ofReal_mul]

/-- Specialization of Donoho–Stark to subset indicators on $\mathbb{F}_2^n$ using
our normalized real Walsh–Fourier transform `fourierZ2`: for every nonempty
$A \subseteq \mathbb{F}_2^n$, $2^n \le |A| \cdot |\mathrm{supp}(\widehat{\mathbf{1}_A})|$. -/
theorem donoho_stark_fin2 {n : ℕ} {A : Finset (Fin n → ZMod 2)} (hA : A.Nonempty) :
    2 ^ n ≤ #A * #(fourierSupport (boolInd A)) := by
  let fC : (Fin n → ZMod 2) → ℂ := fun x ↦ (boolInd A x : ℂ)
  have hfC : fC ≠ 0 := by
    obtain ⟨a, ha⟩ := hA
    intro h0
    have ha0 := congr_fun h0 a
    simp [fC, boolInd_of_mem ha] at ha0
  have hds := ZMod.donoho_stark_uncertainty (N := 2) (d := n) hfC
  have hsupp_f : #(Function.supportFinset fC) = #A := by
    have heq : Function.supportFinset fC = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [fC, hx]
    rw [heq]
  have hprod_eq : ∀ r : Fin n → ZMod 2,
      ZMod.prodDFT fC r =
        (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (fourierZ2 (boolInd A) r : ℂ) := fun r ↦ by
    rw [ZMod.prodDFT_apply, fourierZ2_def, innerFin2_def, expectFin2_def]
    simp_rw [fC, stdAddChar_neg_dotProduct_eq_walshCharZ2]
    push_cast
    have hpow : (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hpow]
    push_cast
    ring
  have hsupp_hat : #(Function.supportFinset (ZMod.prodDFT fC)) =
      #(fourierSupport (boolInd A)) := by
    have hset : Function.supportFinset (ZMod.prodDFT fC) = fourierSupport (boolInd A) := by
      ext r
      rw [Function.mem_supportFinset_iff, mem_fourierSupport_iff, hprod_eq r,
        mul_ne_zero_iff, Complex.ofReal_ne_zero, Complex.ofReal_ne_zero]
      have hpos : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      simp [hpos]
    rw [hset]
  rw [hsupp_f, hsupp_hat] at hds
  exact hds

/-- Tao's uncertainty principle in prime fields (referenced in Section 1): for any prime $p$
and nonzero $f : \mathbb{Z}_p \to \mathbb{C}$,
$p + 1 \le |\mathrm{supp}(f)| + |\mathrm{supp}(\widehat{f})|$. -/
theorem tao_prime_uncertainty {p : ℕ} [Fact p.Prime] {f : ZMod p → ℂ} (hf : f ≠ 0) :
    p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard :=
  ZMod.tao_uncertainty_prime hf

end UncertaintyPrinciples

/-! ### Coordinate Influence and Total Influence on $\mathbb{F}_2^n$ -/

section Influences

/-- Coordinate influence $\mathrm{Inf}_i(f) := \Pr_{x \in \mathbb{F}_2^n}[f(x) \neq f(x + e_i)]$
on $\mathbb{F}_2^n$. -/
noncomputable def coordInfZ2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) : ℝ :=
  expectFin2 (fun x ↦ if f x ≠ f (x + Pi.single i 1) then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2311_11025.coordInfZ2`. -/
lemma coordInfZ2_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    coordInfZ2 f i = expectFin2 (fun x ↦ if f x ≠ f (x + Pi.single i 1) then 1 else 0) := rfl

/-- Total influence $I(f) := \sum_{i \in \mathrm{Fin}\,n} \mathrm{Inf}_i(f)$ on $\mathbb{F}_2^n$. -/
noncomputable def totalInfZ2 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ i : Fin n, coordInfZ2 f i

/-- Definitional unfolding of `Papers.arxiv_2311_11025.totalInfZ2`. -/
lemma totalInfZ2_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    totalInfZ2 f = ∑ i : Fin n, coordInfZ2 f i := rfl

/-- Every coordinate influence is non-negative. -/
lemma coordInfZ2_nonneg {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    0 ≤ coordInfZ2 f i := by
  rw [coordInfZ2_def, expectFin2_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
  split_ifs <;> norm_num

/-- Every coordinate influence is at most $1$. -/
lemma coordInfZ2_le_one {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    coordInfZ2 f i ≤ 1 := by
  rw [coordInfZ2_def]
  calc expectFin2 (fun x ↦ if f x ≠ f (x + Pi.single i 1) then (1 : ℝ) else 0)
      ≤ expectFin2 (fun _ : Fin n → ZMod 2 ↦ (1 : ℝ)) :=
        expectFin2_mono fun x ↦ by split_ifs <;> norm_num
    _ = 1 := expectFin2_const 1

/-- Total influence is non-negative. -/
lemma totalInfZ2_nonneg {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    0 ≤ totalInfZ2 f :=
  Finset.sum_nonneg fun i _ ↦ coordInfZ2_nonneg f i

/-- Total influence is bounded above by the ambient dimension $n$. -/
theorem totalInfZ2_le {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    totalInfZ2 f ≤ n := by
  rw [totalInfZ2_def]
  calc ∑ i : Fin n, coordInfZ2 f i
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ coordInfZ2_le_one f i
    _ = n := by simp

/-- Complementing a `{0, 1}`-valued indicator leaves coordinate influence unchanged. -/
lemma coordInfZ2_boolInd_sdiff_univ {n : ℕ} (A : Finset (Fin n → ZMod 2)) (i : Fin n) :
    coordInfZ2 (boolInd (Finset.univ \ A)) i = coordInfZ2 (boolInd A) i := by
  simp only [coordInfZ2_def, boolInd_sdiff_univ]
  congr 1
  ext x
  have hiff : (1 - boolInd A x ≠ 1 - boolInd A (x + Pi.single i 1)) ↔
      (boolInd A x ≠ boolInd A (x + Pi.single i 1)) := by
    constructor <;> intro h heq <;> apply h <;> linarith
  simp [hiff]

/-- Complementing a subset leaves total influence unchanged. -/
lemma totalInfZ2_boolInd_sdiff_univ {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    totalInfZ2 (boolInd (Finset.univ \ A)) = totalInfZ2 (boolInd A) := by
  simp only [totalInfZ2_def, coordInfZ2_boolInd_sdiff_univ]

end Influences

end Papers.arxiv_2311_11025

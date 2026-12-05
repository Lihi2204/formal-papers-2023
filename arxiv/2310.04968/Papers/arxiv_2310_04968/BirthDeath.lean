module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multivariate Birth and Death Operators and Stationary Weights

Lean 4 formalization of the lattice shift calculus, birth-and-death generator $L_{\mathrm{BD}}$,
detailed-balance and compatibility conditions, and existence and uniqueness of stationary weights
from Section 5.1 of Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death polynomials*
(`arXiv:2310.04968v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.latticeShiftUp`, `Papers.arxiv_2310_04968.latticeShiftDown`:
  upward and boundary-truncated downward shift operators $e^{\partial_j}$ and $e^{-\partial_j}$
  on `(Fin n → ℕ) → ℝ`, with transpose duality `tsum_mul_latticeShiftUp`.
* `Papers.arxiv_2310_04968.IsBirthDeathRates`: positivity and boundary-vanishing conditions on
  $n$-group birth and death rates $B_j, D_j$.
* `Papers.arxiv_2310_04968.bdOperator`, `Papers.arxiv_2310_04968.bdOperatorMatrix`: the
  $n$-variate birth-and-death generator $L_{\mathrm{BD}}$ and its matrix kernel, with
  `tsum_bdOperatorMatrix_mul_eq_bdOperator`, `bdOperator_eq_neg_sum_shift`, and
  `bdOperator_eq_neg_sum_one_sub_shiftDown`.
* `Papers.arxiv_2310_04968.SatisfiesDetailedBalance`,
  `Papers.arxiv_2310_04968.SatisfiesBDCompatibility`,
  `Papers.arxiv_2310_04968.bdStationaryWeight`: detailed-balance and compatibility conditions,
  with `bdOperator_eq_zero_of_satisfiesDetailedBalance`, `eq_of_satisfiesDetailedBalance`, and
  `existsUnique_satisfiesDetailedBalance`.

## Source correspondence

* `\label{bdeqformal2}`, `\label{BDeq2}`: `bdOperator`, `bdOperatorMatrix`,
  `tsum_bdOperatorMatrix_mul_eq_bdOperator`.
* `\label{becond2}`: `IsBirthDeathRates`.
* `\label{LBDop0}`, `\label{LBDop1}`: `bdOperator_eq_neg_sum_expanded`,
  `bdOperator_eq_neg_sum_shift`, `bdOperator_eq_neg_sum_one_sub_shiftDown`.
* `\label{stationaryn}`, `\label{compcond}`: `SatisfiesDetailedBalance`,
  `satisfiesDetailedBalance_iff_div_eq`, `bdOperator_eq_zero_of_satisfiesDetailedBalance`,
  `SatisfiesBDCompatibility`, `satisfiesBDCompatibility_of_satisfiesDetailedBalance`,
  `eq_of_satisfiesDetailedBalance`, `existsUnique_satisfiesDetailedBalance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04968

/-! ### Section 5.1: Lattice shift operators on $\mathbb{N}_0^n$ -/

/-- Upward discrete shift operator $e^{\partial_j}$ along the $j$-th coordinate on $\mathbb{N}_0^n$,
mapping $f$ to $x \mapsto f(x + e_j)$. -/
@[expose] def latticeShiftUp {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  f (x + Pi.single j 1)

/-- Defining equation for `latticeShiftUp`. -/
theorem latticeShiftUp_def {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) :
    latticeShiftUp j f = fun x ↦ f (x + Pi.single j 1) := rfl

@[simp, grind =]
theorem latticeShiftUp_apply {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    latticeShiftUp j f x = f (x + Pi.single j 1) := rfl

/-- Downward discrete shift operator $e^{-\partial_j}$ along the $j$-th coordinate on
$\mathbb{N}_0^n$, truncated to vanish on the boundary hyperplane $x_j = 0$ where
$x - e_j \notin \mathbb{N}_0^n$. -/
@[expose] def latticeShiftDown {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  if x j = 0 then 0 else f (x - Pi.single j 1)

/-- Defining equation for `latticeShiftDown`. -/
theorem latticeShiftDown_def {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) :
    latticeShiftDown j f = fun x ↦ if x j = 0 then 0 else f (x - Pi.single j 1) := rfl

@[simp, grind =]
theorem latticeShiftDown_apply {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    latticeShiftDown j f x = if x j = 0 then 0 else f (x - Pi.single j 1) := rfl

/-- Boundary vanishing of `latticeShiftDown j f x` whenever `x j = 0`. -/
theorem latticeShiftDown_of_eq_zero {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) {x : Fin n → ℕ}
    (hx : x j = 0) : latticeShiftDown j f x = 0 := by simp [hx]

/-- Interior evaluation of `latticeShiftDown j f x` whenever `x j ≠ 0`. -/
theorem latticeShiftDown_of_ne_zero {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) {x : Fin n → ℕ}
    (hx : x j ≠ 0) : latticeShiftDown j f x = f (x - Pi.single j 1) := by simp [hx]

private lemma add_single_sub_single {n : ℕ} (j : Fin n) (x : Fin n → ℕ) :
    x + Pi.single j 1 - Pi.single j 1 = x := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private lemma sub_single_add_single {n : ℕ} (j : Fin n) {x : Fin n → ℕ} (hx : x j ≠ 0) :
    x - Pi.single j 1 + Pi.single j 1 = x := by
  ext i; by_cases hij : i = j
  · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hij]

private lemma add_single_apply_ne_zero {n : ℕ} (j : Fin n) (x : Fin n → ℕ) :
    (x + (Pi.single j 1 : Fin n → ℕ)) j ≠ 0 := by simp

/-- Downward shifting an upward-stepped lattice point `x + Pi.single j 1` recovers `f x`. -/
theorem latticeShiftDown_add_single {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    latticeShiftDown j f (x + Pi.single j 1) = f x := by
  rw [latticeShiftDown_apply, ite_eq_right (add_single_apply_ne_zero j x), add_single_sub_single]

/-- Applying the boundary-truncated downward shift $e^{-\partial_j}$ to an upward-shifted function
$y \mapsto g(y + e_j)$ recovers $g(x)$ everywhere on $\mathbb{N}_0^n$ whenever $g$ vanishes on the
boundary $x_j = 0$. -/
theorem latticeShiftDown_shiftUp_of_eq_zero {n : ℕ} (j : Fin n) {g : (Fin n → ℕ) → ℝ}
    (hg : ∀ x : Fin n → ℕ, x j = 0 → g x = 0) (x : Fin n → ℕ) :
    latticeShiftDown j (fun y ↦ g (y + Pi.single j 1)) x = g x := by
  by_cases hx : x j = 0
  · rw [latticeShiftDown_of_eq_zero j _ hx, hg x hx]
  · rw [latticeShiftDown_of_ne_zero j _ hx, sub_single_add_single j hx]

/-- Equivalence between lattice points with positive $j$-th coordinate and $\mathbb{N}_0^n$, given
by decrementing/incrementing the $j$-th coordinate by $1$. -/
@[expose] def latticePosCoordEquiv {n : ℕ} (j : Fin n) :
    {y : Fin n → ℕ // y j ≠ 0} ≃ (Fin n → ℕ) where
  toFun y := y.1 - Pi.single j 1
  invFun x := ⟨x + Pi.single j 1, by simp⟩
  left_inv y := by
    ext i; by_cases hij : i = j
    · subst hij; have hy := y.2; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hij]
  right_inv x := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]

@[simp]
theorem latticePosCoordEquiv_apply {n : ℕ} (j : Fin n) (y : {y : Fin n → ℕ // y j ≠ 0}) :
    latticePosCoordEquiv j y = y.1 - Pi.single j 1 := rfl

@[simp]
theorem latticePosCoordEquiv_symm_apply {n : ℕ} (j : Fin n) (x : Fin n → ℕ) :
    ((latticePosCoordEquiv j).symm x : Fin n → ℕ) = x + Pi.single j 1 := rfl

/-- Summability equivalence for the transpose relation between `latticeShiftUp` and
`latticeShiftDown` over $\mathbb{N}_0^n$. -/
theorem summable_mul_latticeShiftUp_iff {n : ℕ} (j : Fin n) (f g : (Fin n → ℕ) → ℝ) :
    Summable (fun x ↦ g x * latticeShiftUp j f x) ↔
      Summable (fun y ↦ latticeShiftDown j g y * f y) := by
  let h : (Fin n → ℕ) → ℝ := fun y ↦ latticeShiftDown j g y * f y
  have h1 : Summable (h ∘ (↑) : {y : Fin n → ℕ // y j ≠ 0} → ℝ) ↔ Summable h :=
    Subtype.val_injective.summable_iff fun y hy ↦ by
      have hy0 : y j = 0 := by by_contra hne; exact hy ⟨⟨y, hne⟩, rfl⟩
      simp [h, hy0]
  have h2 : Summable (fun x ↦ g x * latticeShiftUp j f x) ↔
      Summable (h ∘ (↑) : {y : Fin n → ℕ // y j ≠ 0} → ℝ) := by
    rw [← (latticePosCoordEquiv j).symm.summable_iff]
    exact summable_congr fun x ↦ by simp [h, add_single_sub_single]
  exact h2.trans h1

/-- Transpose identity for `latticeShiftUp` and `latticeShiftDown` under unconditional summation
over $\mathbb{N}_0^n$: $\sum_x g(x)(e^{\partial_j} f)(x) = \sum_y (e^{-\partial_j} g)(y) f(y)$. -/
theorem tsum_mul_latticeShiftUp {n : ℕ} (j : Fin n) (f g : (Fin n → ℕ) → ℝ) :
    (∑' x, g x * latticeShiftUp j f x) = ∑' y, latticeShiftDown j g y * f y := by
  let h : (Fin n → ℕ) → ℝ := fun y ↦ latticeShiftDown j g y * f y
  have hsub : Function.support h ⊆ {y : Fin n → ℕ | y j ≠ 0} := fun y hy hy0 ↦ by
    simp [h, hy0] at hy
  calc
    (∑' x, g x * latticeShiftUp j f x)
      = ∑' x, h ((latticePosCoordEquiv j).symm x) :=
          tsum_congr fun x ↦ by simp [h, add_single_sub_single]
    _ = ∑' y : {y : Fin n → ℕ // y j ≠ 0}, h y :=
          (latticePosCoordEquiv j).symm.tsum_eq (fun y : {y : Fin n → ℕ // y j ≠ 0} ↦ h y)
    _ = ∑' y, h y := tsum_subtype_eq_of_support_subset hsub

/-! ### Section 5.1: Birth and death rates and the generator $L_{\mathrm{BD}}$ -/

/-- Positivity and boundary-vanishing conditions for $n$-variate birth and death rates
$B_j(x), D_j(x)$ on $\mathbb{N}_0^n$: $B_j(x) > 0$ everywhere, $D_j(x) > 0$ when $x_j \neq 0$,
and $D_j(x) = 0$ on the boundary $x_j = 0$ where $x - e_j \notin \mathbb{N}_0^n$. -/
@[expose] def IsBirthDeathRates {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) : Prop :=
  (∀ j x, 0 < B j x) ∧ (∀ j x, x j ≠ 0 → 0 < D j x) ∧ (∀ j x, x j = 0 → D j x = 0)

/-- Defining equation for `IsBirthDeathRates`. -/
theorem isBirthDeathRates_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) :
    IsBirthDeathRates B D =
      ((∀ j x, 0 < B j x) ∧ (∀ j x, x j ≠ 0 → 0 < D j x) ∧ (∀ j x, x j = 0 → D j x = 0)) := rfl

@[simp, grind =]
theorem isBirthDeathRates_iff {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ} :
    IsBirthDeathRates B D ↔
      (∀ j x, 0 < B j x) ∧ (∀ j x, x j ≠ 0 → 0 < D j x) ∧ (∀ j x, x j = 0 → D j x = 0) := Iff.rfl

/-- Strict positivity `0 < B j x` extracted from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.B_pos {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : 0 < B j x := h.1 j x

/-- Nonnegativity `0 ≤ B j x` extracted from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.B_nonneg {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : 0 ≤ B j x := (h.B_pos j x).le

/-- Nonvanishing `B j x ≠ 0` extracted from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.B_ne_zero {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : B j x ≠ 0 := (h.B_pos j x).ne'

/-- Strict interior positivity `0 < D j x` for `x j ≠ 0` from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.D_pos {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) {x : Fin n → ℕ} (hx : x j ≠ 0) : 0 < D j x :=
  h.2.1 j x hx

/-- Boundary vanishing `D j x = 0` for `x j = 0` from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.D_eq_zero {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) {x : Fin n → ℕ} (hx : x j = 0) : D j x = 0 :=
  h.2.2 j x hx

/-- Nonnegativity `0 ≤ D j x` everywhere on $\mathbb{N}_0^n$ from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.D_nonneg {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : 0 ≤ D j x := by
  by_cases hx : x j = 0
  · simp [h.D_eq_zero j hx]
  · exact (h.D_pos j hx).le

/-- Strict positivity `0 < D j (x + Pi.single j 1)` from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.D_add_single_pos {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : 0 < D j (x + Pi.single j 1) :=
  h.D_pos j (add_single_apply_ne_zero j x)

/-- Nonvanishing `D j (x + Pi.single j 1) ≠ 0` from `IsBirthDeathRates B D`. -/
theorem IsBirthDeathRates.D_add_single_ne_zero {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (h : IsBirthDeathRates B D) (j : Fin n) (x : Fin n → ℕ) : D j (x + Pi.single j 1) ≠ 0 :=
  (h.D_add_single_pos j x).ne'

/-- The $n$-variate Birth and Death operator $L_{\mathrm{BD}}$ acting on functions
$f : \mathbb{N}_0^n \to \mathbb{R}$, given by
$(L_{\mathrm{BD}} f)(x) = -\sum_j (B_j(x) + D_j(x)) f(x) + \sum_j B_j(x - e_j) f(x - e_j)
  + \sum_j D_j(x + e_j) f(x + e_j)$ with boundary truncation on $x_j = 0$. -/
@[expose] def bdOperator {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  -(∑ j : Fin n, (B j x + D j x) * f x) +
    ∑ j : Fin n, latticeShiftDown j (fun y ↦ B j y * f y) x +
    ∑ j : Fin n, D j (x + Pi.single j 1) * f (x + Pi.single j 1)

/-- Defining equation for `bdOperator`. -/
theorem bdOperator_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) (f : (Fin n → ℕ) → ℝ) :
    bdOperator B D f = fun x ↦
      -(∑ j : Fin n, (B j x + D j x) * f x) +
        ∑ j : Fin n, latticeShiftDown j (fun y ↦ B j y * f y) x +
        ∑ j : Fin n, D j (x + Pi.single j 1) * f (x + Pi.single j 1) := rfl

@[simp, grind =]
theorem bdOperator_apply {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D f x =
      -(∑ j : Fin n, (B j x + D j x) * f x) +
        ∑ j : Fin n, latticeShiftDown j (fun y ↦ B j y * f y) x +
        ∑ j : Fin n, D j (x + Pi.single j 1) * f (x + Pi.single j 1) := rfl

/-- Matrix kernel $(L_{\mathrm{BD}})_{x, y}$ of the $n$-variate Birth and Death operator on
$\mathbb{N}_0^n \times \mathbb{N}_0^n$. -/
@[expose] def bdOperatorMatrix {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) (x y : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n,
    (-(B j x + D j x) * (if x = y then 1 else 0) +
      (if x j ≠ 0 ∧ x - Pi.single j 1 = y then B j y else 0) +
      (if x + Pi.single j 1 = y then D j y else 0))

/-- Defining equation for `bdOperatorMatrix`. -/
theorem bdOperatorMatrix_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) (x y : Fin n → ℕ) :
    bdOperatorMatrix B D x y =
      ∑ j : Fin n,
        (-(B j x + D j x) * (if x = y then 1 else 0) +
          (if x j ≠ 0 ∧ x - Pi.single j 1 = y then B j y else 0) +
          (if x + Pi.single j 1 = y then D j y else 0)) := rfl

/-- Action of the matrix kernel `bdOperatorMatrix` via unconditional summation over
$y \in \mathbb{N}_0^n$ reproduces `bdOperator`. -/
theorem tsum_bdOperatorMatrix_mul_eq_bdOperator {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    (∑' y, bdOperatorMatrix B D x y * f y) = bdOperator B D f x := by
  classical
  let S : Finset (Fin n → ℕ) :=
    {x} ∪ Finset.univ.image (fun j : Fin n ↦ x + Pi.single j 1) ∪
      Finset.univ.image (fun j : Fin n ↦ x - Pi.single j 1)
  have hxS : x ∈ S := by simp [S]
  have hupS : ∀ j : Fin n, x + Pi.single j 1 ∈ S := fun j ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨j, rfl⟩)
  have hdnS : ∀ j : Fin n, x - Pi.single j 1 ∈ S := fun j ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨j, rfl⟩
  have hvanish : ∀ y ∉ S, bdOperatorMatrix B D x y * f y = 0 := fun y hy ↦ by
    have hmat : bdOperatorMatrix B D x y = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [show x ≠ y from fun hE ↦ hy (hE ▸ hxS),
        show x + Pi.single j 1 ≠ y from fun hE ↦ hy (hE ▸ hupS j),
        show x - Pi.single j 1 ≠ y from fun hE ↦ hy (hE ▸ hdnS j)]
    simp [hmat]
  rw [tsum_eq_sum hvanish]
  simp only [bdOperatorMatrix_def, Finset.sum_mul]
  rw [Finset.sum_comm, bdOperator_apply]
  have hsum :
      ∑ j : Fin n, ∑ y ∈ S,
        ((-(B j x + D j x) * (if x = y then 1 else 0) +
          (if x j ≠ 0 ∧ x - Pi.single j 1 = y then B j y else 0) +
          (if x + Pi.single j 1 = y then D j y else 0)) * f y) =
      ∑ j : Fin n, (-(B j x + D j x) * f x + latticeShiftDown j (fun y ↦ B j y * f y) x +
          D j (x + Pi.single j 1) * f (x + Pi.single j 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ y ∈ S, -(B j x + D j x) * (if x = y then 1 else 0) * f y) =
        -(B j x + D j x) * f x :=
      (Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx.symm])
        (fun hA ↦ (hA hxS).elim)).trans (by simp)
    have h2 : (∑ y ∈ S, (if x j ≠ 0 ∧ x - Pi.single j 1 = y then B j y else 0) * f y) =
        latticeShiftDown j (fun y ↦ B j y * f y) x := by
      by_cases hxj : x j = 0
      · simp [hxj]
      · exact (Finset.sum_eq_single (x - Pi.single j 1) (fun y _ hy ↦ by simp [hy.symm])
          (fun hA ↦ (hA (hdnS j)).elim)).trans (by simp [hxj])
    have h3 : (∑ y ∈ S, (if x + Pi.single j 1 = y then D j y else 0) * f y) =
        D j (x + Pi.single j 1) * f (x + Pi.single j 1) :=
      (Finset.sum_eq_single (x + Pi.single j 1) (fun y _ hy ↦ by simp [hy.symm])
        (fun hA ↦ (hA (hupS j)).elim)).trans (by simp)
    rw [h1, h2, h3]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 2; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expanded shift-operator representation of $L_{\mathrm{BD}}$:
$(L_{\mathrm{BD}} f)(x) = -\sum_j \bigl(B_j(x) f(x) - (e^{-\partial_j} (B_j f))(x)
  + D_j(x) f(x) - D_j(x + e_j) (e^{\partial_j} f)(x)\bigr)$. -/
theorem bdOperator_eq_neg_sum_expanded {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D f x =
      -∑ j : Fin n,
        (B j x * f x - latticeShiftDown j (fun y ↦ B j y * f y) x +
          D j x * f x - D j (x + Pi.single j 1) * latticeShiftUp j f x) := by
  rw [bdOperator_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [latticeShiftUp_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Shift-operator representation of $L_{\mathrm{BD}}$ in terms of $(1 - e^{-\partial_j}) B_j$
and $(1 - e^{\partial_j}) D_j$. -/
theorem bdOperator_eq_neg_sum_shift {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D f x =
      -∑ j : Fin n,
        ((B j x * f x - latticeShiftDown j (fun y ↦ B j y * f y) x) +
          (D j x * f x - latticeShiftUp j (fun y ↦ D j y * f y) x)) := by
  rw [bdOperator_eq_neg_sum_expanded]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [latticeShiftUp_apply]; ring

/-- Factored representation
$L_{\mathrm{BD}} = -\sum_{j=1}^n (1 - e^{-\partial_j})(B_j(x) - D_j(x + e_j) e^{\partial_j})$
under the boundary condition $D_j(x) = 0$ when $x_j = 0$. -/
theorem bdOperator_eq_neg_sum_one_sub_shiftDown {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hD0 : ∀ j : Fin n, ∀ x : Fin n → ℕ, x j = 0 → D j x = 0)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D f x =
      -∑ j : Fin n,
        ((B j x * f x - D j (x + Pi.single j 1) * f (x + Pi.single j 1)) -
          latticeShiftDown j
            (fun y ↦ B j y * f y - D j (y + Pi.single j 1) * f (y + Pi.single j 1)) x) := by
  have hterm : ∀ j : Fin n,
      (B j x * f x - D j (x + Pi.single j 1) * f (x + Pi.single j 1)) -
          latticeShiftDown j
            (fun y ↦ B j y * f y - D j (y + Pi.single j 1) * f (y + Pi.single j 1)) x =
        (B j x + D j x) * f x - latticeShiftDown j (fun y ↦ B j y * f y) x -
          D j (x + Pi.single j 1) * f (x + Pi.single j 1) := by
    intro j
    have hsub :
        latticeShiftDown j
          (fun y ↦ B j y * f y - D j (y + Pi.single j 1) * f (y + Pi.single j 1)) x =
        latticeShiftDown j (fun y ↦ B j y * f y) x -
          latticeShiftDown j (fun y ↦ D j (y + Pi.single j 1) * f (y + Pi.single j 1)) x := by
      by_cases hx : x j = 0 <;> simp [hx]
    have hDshift :
        latticeShiftDown j (fun y ↦ D j (y + Pi.single j 1) * f (y + Pi.single j 1)) x =
          D j x * f x :=
      latticeShiftDown_shiftUp_of_eq_zero (g := fun y ↦ D j y * f y) j
        (fun y hy ↦ by simp [hD0 j y hy]) x
    rw [hsub, hDshift]; ring
  simp_rw [hterm]
  rw [bdOperator_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

/-! ### Section 5.1: Detailed balance, compatibility, and stationary weights -/

/-- Detailed-balance condition $(B_j(x) - D_j(x + e_j) e^{\partial_j}) W(x) = 0$ for a weight
$W : \mathbb{N}_0^n \to \mathbb{R}$. -/
@[expose] def SatisfiesDetailedBalance {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (W : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ j : Fin n, ∀ x : Fin n → ℕ, B j x * W x = D j (x + Pi.single j 1) * W (x + Pi.single j 1)

/-- Defining equation for `SatisfiesDetailedBalance`. -/
theorem satisfiesDetailedBalance_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (W : (Fin n → ℕ) → ℝ) :
    SatisfiesDetailedBalance B D W =
      (∀ j : Fin n, ∀ x : Fin n → ℕ,
        B j x * W x = D j (x + Pi.single j 1) * W (x + Pi.single j 1)) := rfl

@[simp, grind =]
theorem satisfiesDetailedBalance_iff {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} :
    SatisfiesDetailedBalance B D W ↔
      ∀ j : Fin n, ∀ x : Fin n → ℕ,
        B j x * W x = D j (x + Pi.single j 1) * W (x + Pi.single j 1) := Iff.rfl

/-- Ratio characterization of detailed balance: when $W$ and $D_j(x + e_j)$ are everywhere
nonvanishing, `SatisfiesDetailedBalance B D W` is equivalent to
$W(x + e_j) / W(x) = B_j(x) / D_j(x + e_j)$. -/
theorem satisfiesDetailedBalance_iff_div_eq {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} (hW : ∀ x, W x ≠ 0)
    (hD : ∀ j : Fin n, ∀ x : Fin n → ℕ, D j (x + Pi.single j 1) ≠ 0) :
    SatisfiesDetailedBalance B D W ↔
      ∀ j : Fin n, ∀ x : Fin n → ℕ,
        W (x + Pi.single j 1) / W x = B j x / D j (x + Pi.single j 1) := by
  rw [satisfiesDetailedBalance_iff]
  refine forall_congr' fun j ↦ forall_congr' fun x ↦ ?_
  rw [div_eq_div_iff (hW x) (hD j x)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any weight $W$ satisfying detailed balance is a zero mode of $L_{\mathrm{BD}}$ when $D_j$
vanishes on the coordinate boundaries $x_j = 0$. -/
theorem bdOperator_eq_zero_of_satisfiesDetailedBalance {n : ℕ}
    {B D : Fin n → (Fin n → ℕ) → ℝ} {W : (Fin n → ℕ) → ℝ}
    (hD0 : ∀ j : Fin n, ∀ x : Fin n → ℕ, x j = 0 → D j x = 0)
    (hDB : SatisfiesDetailedBalance B D W) (x : Fin n → ℕ) :
    bdOperator B D W x = 0 := by
  rw [bdOperator_eq_neg_sum_one_sub_shiftDown hD0]
  simp [fun j y ↦ sub_eq_zero.mpr (hDB j y)]

/-- Compatibility condition ensuring path-independent ratios when stepping along $e_j$ then $e_k$
versus $e_k$ then $e_j$ on $\mathbb{N}_0^n$. -/
@[expose] def SatisfiesBDCompatibility {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) : Prop :=
  ∀ j k : Fin n, ∀ x : Fin n → ℕ,
    (B j x / D j (x + Pi.single j 1)) *
        (B k (x + Pi.single j 1) / D k (x + Pi.single j 1 + Pi.single k 1)) =
      (B k x / D k (x + Pi.single k 1)) *
        (B j (x + Pi.single k 1) / D j (x + Pi.single k 1 + Pi.single j 1))

/-- Defining equation for `SatisfiesBDCompatibility`. -/
theorem satisfiesBDCompatibility_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) :
    SatisfiesBDCompatibility B D =
      (∀ j k : Fin n, ∀ x : Fin n → ℕ,
        (B j x / D j (x + Pi.single j 1)) *
            (B k (x + Pi.single j 1) / D k (x + Pi.single j 1 + Pi.single k 1)) =
          (B k x / D k (x + Pi.single k 1)) *
            (B j (x + Pi.single k 1) / D j (x + Pi.single k 1 + Pi.single j 1))) := rfl

@[simp, grind =]
theorem satisfiesBDCompatibility_iff {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ} :
    SatisfiesBDCompatibility B D ↔
      ∀ j k : Fin n, ∀ x : Fin n → ℕ,
        (B j x / D j (x + Pi.single j 1)) *
            (B k (x + Pi.single j 1) / D k (x + Pi.single j 1 + Pi.single k 1)) =
          (B k x / D k (x + Pi.single k 1)) *
            (B j (x + Pi.single k 1) / D j (x + Pi.single k 1 + Pi.single j 1)) := Iff.rfl

/-- Necessity of the compatibility condition: if a nowhere-vanishing weight $W$ satisfies detailed
balance for valid birth-and-death rates $(B, D)$, then $(B, D)$ satisfies
`SatisfiesBDCompatibility`. -/
theorem satisfiesBDCompatibility_of_satisfiesDetailedBalance {n : ℕ}
    {B D : Fin n → (Fin n → ℕ) → ℝ} {W : (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hW : ∀ x, W x ≠ 0) (hDB : SatisfiesDetailedBalance B D W) :
    SatisfiesBDCompatibility B D := by
  have hdiv := (satisfiesDetailedBalance_iff_div_eq hW hBD.D_add_single_ne_zero).mp hDB
  intro j k x
  rw [← hdiv j x, ← hdiv k (x + Pi.single j 1), ← hdiv k x, ← hdiv j (x + Pi.single k 1),
    add_right_comm x (Pi.single k 1) (Pi.single j 1)]
  have hWx := hW x; have hWj := hW (x + Pi.single j 1); have hWk := hW (x + Pi.single k 1)
  field_simp

private lemma sum_add_single {n : ℕ} (j : Fin n) (y : Fin n → ℕ) :
    (∑ i : Fin n, (y + (Pi.single j 1 : Fin n → ℕ)) i) = (∑ i : Fin n, y i) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

/-- Uniqueness of stationary weights from the origin: under `IsBirthDeathRates B D`, any two
solutions $W_1, W_2$ of `SatisfiesDetailedBalance B D` agreeing at $0$ are equal everywhere on
$\mathbb{N}_0^n$. -/
theorem eq_of_satisfiesDetailedBalance {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W₁ W₂ : (Fin n → ℕ) → ℝ} (hBD : IsBirthDeathRates B D)
    (hDB₁ : SatisfiesDetailedBalance B D W₁) (hDB₂ : SatisfiesDetailedBalance B D W₂)
    (h0 : W₁ 0 = W₂ 0) : W₁ = W₂ := by
  suffices ∀ m : ℕ, ∀ x : Fin n → ℕ, (∑ i : Fin n, x i) = m → W₁ x = W₂ x by
    ext x; exact this (∑ i : Fin n, x i) x rfl
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [show x = 0 from funext fun i ↦ Finset.sum_eq_zero_iff.mp hx i (Finset.mem_univ i), h0]
  | succ m ih =>
    intro x hx
    have hne : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : (∑ i : Fin n, x i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hne
    let y : Fin n → ℕ := x - Pi.single j 1
    have hyx : y + Pi.single j 1 = x := sub_single_add_single j hj
    have hsum_y : (∑ i : Fin n, y i) = m := by
      have h1 := sum_add_single j y; rw [hyx, hx] at h1; omega
    have hstep₁ := hDB₁ j y; have hstep₂ := hDB₂ j y
    rw [ih y hsum_y] at hstep₁; rw [← hyx]
    exact mul_left_cancel₀ (hBD.D_add_single_ne_zero j y) (by linarith)

/-- Canonical stationary weight $W : \mathbb{N}_0^n \to \mathbb{R}$ constructed from the origin
value $w_0$ along the axis-aligned staircase path on $\mathbb{N}_0^n$. -/
@[expose] noncomputable def bdStationaryWeight {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (w₀ : ℝ) (x : Fin n → ℕ) : ℝ :=
  w₀ * ∏ i : Fin n, ∏ r ∈ Finset.range (x i),
    (B i (fun l : Fin n ↦ if l < i then x l else if l = i then r else 0) /
      D i ((fun l : Fin n ↦ if l < i then x l else if l = i then r else 0) + Pi.single i 1))

/-- Defining equation for `bdStationaryWeight`. -/
theorem bdStationaryWeight_def {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ)
    (w₀ : ℝ) (x : Fin n → ℕ) :
    bdStationaryWeight B D w₀ x =
      w₀ * ∏ i : Fin n, ∏ r ∈ Finset.range (x i),
        (B i (fun l : Fin n ↦ if l < i then x l else if l = i then r else 0) /
          D i ((fun l : Fin n ↦ if l < i then x l else if l = i then r else 0) + Pi.single i 1)) :=
  rfl

/-- Origin normalization `bdStationaryWeight B D w₀ 0 = w₀`. -/
@[simp]
theorem bdStationaryWeight_zero {n : ℕ} (B D : Fin n → (Fin n → ℕ) → ℝ) (w₀ : ℝ) :
    bdStationaryWeight B D w₀ 0 = w₀ := by simp [bdStationaryWeight]

private lemma prod_step_comm {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hComp : SatisfiesBDCompatibility B D) (j i : Fin n) (z : Fin n → ℕ) (m : ℕ) :
    (B j z / D j (z + Pi.single j 1)) *
      (∏ r ∈ Finset.range m,
        (B i (z + Pi.single j 1 + Pi.single i r) /
          D i (z + Pi.single j 1 + Pi.single i r + Pi.single i 1))) =
      (∏ r ∈ Finset.range m,
        (B i (z + Pi.single i r) / D i (z + Pi.single i r + Pi.single i 1))) *
        (B j (z + Pi.single i m) / D j (z + Pi.single i m + Pi.single j 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc]
    have h1 : z + Pi.single i m + Pi.single j 1 = z + Pi.single j 1 + Pi.single i m :=
      add_right_comm z (Pi.single i m) (Pi.single j 1)
    have h2 : z + Pi.single i (m + 1) = z + Pi.single i m + Pi.single i 1 := by
      ext l; by_cases hli : l = i
      · subst hli; simp [add_assoc]
      · simp [Pi.single_eq_of_ne hli]
    rw [← h1, hComp j i (z + (Pi.single i m : Fin n → ℕ)), ← mul_assoc,
      ← Finset.prod_range_succ, h2]

private lemma bdStationaryWeight_one_add_single {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hComp : SatisfiesBDCompatibility B D) (j : Fin n) (x : Fin n → ℕ) :
    bdStationaryWeight B D 1 (x + Pi.single j 1) =
      (B j x / D j (x + Pi.single j 1)) * bdStationaryWeight B D 1 x := by
  simp only [bdStationaryWeight_def, one_mul]
  let pref : (Fin n → ℕ) → Fin n → (Fin n → ℕ) := fun y i l ↦ if l < i then y l else 0
  have hstep_pt : ∀ (y : Fin n → ℕ) (i : Fin n) (r : ℕ),
      (fun l : Fin n ↦ if l < i then y l else if l = i then r else 0) =
        pref y i + Pi.single i r := by
    intro y i r; ext l
    by_cases hli : l < i
    · simp [pref, hli, Pi.single_eq_of_ne (ne_of_lt hli)]
    · by_cases heq : l = i
      · subst heq; simp [pref]
      · simp [pref, hli, heq]
  simp_rw [hstep_pt]
  let F : (Fin n → ℕ) → Fin n → ℝ := fun y i ↦
    ∏ r ∈ Finset.range (y i),
      (B i (pref y i + Pi.single i r) / D i (pref y i + Pi.single i r + Pi.single i 1))
  have hF_lt : ∀ i : Fin n, i < j → F (x + Pi.single j 1) i = F x i := by
    intro i hij
    have hxi : (x + (Pi.single j 1 : Fin n → ℕ)) i = x i := by
      simp [Pi.single_eq_of_ne (ne_of_lt hij)]
    have hpref : pref (x + Pi.single j 1) i = pref x i := by
      ext l; by_cases hli : l < i
      · simp [pref, hli, Pi.single_eq_of_ne (ne_of_lt (hli.trans hij))]
      · simp [pref, hli]
    simp only [F, hxi, hpref]
  have hF_eq : F (x + Pi.single j 1) j =
      F x j * (B j (pref x j + Pi.single j (x j)) /
        D j (pref x j + Pi.single j (x j) + Pi.single j 1)) := by
    have hxj : (x + (Pi.single j 1 : Fin n → ℕ)) j = x j + 1 := by simp
    have hpref : pref (x + Pi.single j 1) j = pref x j := by
      ext l; by_cases hlj : l < j
      · simp [pref, hlj, Pi.single_eq_of_ne (ne_of_lt hlj)]
      · simp [pref, hlj]
    simp only [F, hxj, hpref, Finset.prod_range_succ]
  have hF_gt : ∀ i : Fin n, j < i →
      (B j (pref x i) / D j (pref x i + Pi.single j 1)) * F (x + Pi.single j 1) i =
        F x i * (B j (pref x i + Pi.single i (x i)) /
          D j (pref x i + Pi.single i (x i) + Pi.single j 1)) := by
    intro i hij
    have hxi : (x + (Pi.single j 1 : Fin n → ℕ)) i = x i := by
      simp [Pi.single_eq_of_ne (ne_of_gt hij)]
    have hpref : pref (x + Pi.single j 1) i = pref x i + Pi.single j 1 := by
      ext l; by_cases hli : l < i
      · by_cases hlj : l = j
        · subst hlj; simp [pref, hij]
        · simp [pref, hli, Pi.single_eq_of_ne hlj]
      · simp [pref, hli, Pi.single_eq_of_ne (show l ≠ j from fun h ↦ hli (h ▸ hij))]
    simp only [F, hxi, hpref]
    exact prod_step_comm hComp j i (pref x i) (x i)
  let P : ℕ → (Fin n → ℕ) := fun k l ↦ if l.1 < k then x l else 0
  have hPn : P n = x := by ext l; simp [P, l.isLt]
  have hP_pref : ∀ i : Fin n, P i.1 = pref x i := fun _ ↦ rfl
  have hP_succ : ∀ i : Fin n, P (i.1 + 1) = pref x i + Pi.single i (x i) := by
    intro i; ext l
    by_cases hli : l.1 < i.1
    · have hli' : l < i := hli
      simp [P, pref, hli', Nat.lt_succ_of_lt hli, Pi.single_eq_of_ne (Fin.ne_of_lt hli)]
    · by_cases heq : l = i
      · subst heq; simp [P, pref]
      · have hne_val : l.1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
        have hli' : ¬ l < i := hli
        simp [P, pref, hli', show ¬ l.1 < i.1 + 1 by omega, Pi.single_eq_of_ne heq]
  have hind : ∀ m : ℕ, m ≤ n →
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), F (x + Pi.single j 1) i =
        if j.1 < m then
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), F x i) *
            (B j (P m) / D j (P m + Pi.single j 1))
        else
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), F x i := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      let im : Fin n := ⟨m, hm⟩
      have hfilt : ∀ g : Fin n → ℝ,
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1), g i =
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), g i) * g im := fun g ↦ by
        have heq_set : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
            insert im (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).symm.imp Fin.ext id,
            fun h ↦ h.elim (fun hEq ↦ hEq ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
        rw [heq_set, Finset.prod_insert (by simp [im]), mul_comm]
      rw [hfilt, hfilt, ihm (Nat.le_of_lt hm)]
      rcases lt_trichotomy im j with hlt | rfl | hgt
      · have hm_lt_j : m < j.1 := hlt
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hF_lt im hlt]
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), hF_eq, hP_succ im,
          mul_assoc]
      · have hj1 : j.1 < m := hgt
        rw [ite_eq_left hj1, ite_eq_left (Nat.lt_succ_of_lt hj1), mul_assoc, hP_pref im,
          hF_gt im hgt, ← hP_succ im, mul_assoc]
  have hfull := hind n le_rfl
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ by ext i; simp,
    ite_eq_left j.isLt, hPn] at hfull
  change (∏ i : Fin n, F (x + Pi.single j 1) i) =
    (B j x / D j (x + Pi.single j 1)) * ∏ i : Fin n, F x i
  rw [hfull, mul_comm]

/-- Detailed-balance specification for `bdStationaryWeight` under `IsBirthDeathRates` and
`SatisfiesBDCompatibility`. -/
theorem bdStationaryWeight_spec {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hComp : SatisfiesBDCompatibility B D) (w₀ : ℝ) :
    SatisfiesDetailedBalance B D (bdStationaryWeight B D w₀) ∧
      bdStationaryWeight B D w₀ 0 = w₀ := by
  have hmul : ∀ x, bdStationaryWeight B D w₀ x = w₀ * bdStationaryWeight B D 1 x := fun x ↦ by
    simp [bdStationaryWeight_def]
  refine ⟨fun j x ↦ ?_, bdStationaryWeight_zero B D w₀⟩
  rw [hmul x, hmul (x + Pi.single j 1), bdStationaryWeight_one_add_single hComp j x]
  have hDne : D j (x + Pi.single j 1) ≠ 0 := hBD.D_add_single_ne_zero j x
  field_simp

/-- Any solution of `SatisfiesDetailedBalance B D W` equals `bdStationaryWeight B D (W 0)`. -/
theorem eq_bdStationaryWeight_of_satisfiesDetailedBalance {n : ℕ}
    {B D : Fin n → (Fin n → ℕ) → ℝ} {W : (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hComp : SatisfiesBDCompatibility B D)
    (hDB : SatisfiesDetailedBalance B D W) :
    W = bdStationaryWeight B D (W 0) :=
  eq_of_satisfiesDetailedBalance hBD hDB (bdStationaryWeight_spec hBD hComp (W 0)).1
    (bdStationaryWeight_zero B D (W 0)).symm

/-- Strict positivity of `bdStationaryWeight B D w₀` when $w_0 > 0$. -/
theorem bdStationaryWeight_pos {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) {w₀ : ℝ} (hw₀ : 0 < w₀) (x : Fin n → ℕ) :
    0 < bdStationaryWeight B D w₀ x := by
  rw [bdStationaryWeight_def]
  exact mul_pos hw₀ (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun _ _ ↦
    div_pos (hBD.B_pos i _) (hBD.D_add_single_pos i _))

/-- Constructive existence and uniqueness of a stationary weight from the origin: under
`IsBirthDeathRates B D` and `SatisfiesBDCompatibility B D`, for any initial value
$w_0 \in \mathbb{R}$ at the origin there exists a unique function
$W : \mathbb{N}_0^n \to \mathbb{R}$ satisfying detailed balance with $W(0) = w_0$. -/
theorem existsUnique_satisfiesDetailedBalance {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hComp : SatisfiesBDCompatibility B D) (w₀ : ℝ) :
    ∃! W : (Fin n → ℕ) → ℝ, SatisfiesDetailedBalance B D W ∧ W 0 = w₀ :=
  ⟨bdStationaryWeight B D w₀, bdStationaryWeight_spec hBD hComp w₀, fun _ ⟨hDB', hW'0⟩ ↦
    hW'0 ▸ eq_bdStationaryWeight_of_satisfiesDetailedBalance hBD hComp hDB'⟩

/-- Positivity of the stationary weight: if $W$ satisfies detailed balance for valid birth-and-death
rates $(B, D)$ and $W(0) > 0$, then $W(x) > 0$ for all $x \in \mathbb{N}_0^n$. -/
theorem pos_of_satisfiesDetailedBalance {n : ℕ} {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} (hBD : IsBirthDeathRates B D)
    (hDB : SatisfiesDetailedBalance B D W) (hW0 : 0 < W 0) (x : Fin n → ℕ) :
    0 < W x := by
  suffices ∀ m : ℕ, ∀ y : Fin n → ℕ, (∑ i : Fin n, y i) = m → 0 < W y from
    this (∑ i : Fin n, x i) x rfl
  intro m
  induction m with
  | zero =>
    intro y hy
    rwa [show y = 0 from funext fun i ↦ Finset.sum_eq_zero_iff.mp hy i (Finset.mem_univ i)]
  | succ m ih =>
    intro y hy
    have hne : ∃ j : Fin n, y j ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : (∑ i : Fin n, y i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hne
    let z : Fin n → ℕ := y - Pi.single j 1
    have hzy : z + Pi.single j 1 = y := sub_single_add_single j hj
    have hsum_z : (∑ i : Fin n, z i) = m := by
      have h1 := sum_add_single j z; rw [hzy, hy] at h1; omega
    have hstep := hDB j z; rw [hzy] at hstep
    exact pos_of_mul_pos_right (hstep ▸ mul_pos (hBD.B_pos j z) (ih z hsum_z)) (hBD.D_nonneg j y)

end Papers.arxiv_2310_04968

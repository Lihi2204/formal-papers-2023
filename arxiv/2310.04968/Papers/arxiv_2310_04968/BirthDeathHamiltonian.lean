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

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2310_04968.BirthDeath

/-!
# Birth and Death Hamiltonian, Ladder Operators, and Meixner Difference Operator

Lean 4 formalization of the symmetric Birth-and-Death Hamiltonian $\mathcal{H}$, its ladder
factorization $\mathcal{H} = \sum_{j=1}^n \mathcal{A}_j^T \mathcal{A}_j$, the similarity-transformed
difference operator $\widetilde{\mathcal{H}}$, and the multivariate Meixner difference operator
on `MvPolynomial (Fin n) K` from Sections 5.1, 5.2, and 5.6 of Ryu Sasaki,
*Multivariate Meixner polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.bdLadderOp`, `Papers.arxiv_2310_04968.bdLadderOpAdj`,
  `Papers.arxiv_2310_04968.bdHamiltonian`, `Papers.arxiv_2310_04968.bdHamiltonianMatrix`:
  ladder operators $\mathcal{A}_j, \mathcal{A}_j^T$ and symmetric Hamiltonian $\mathcal{H}$,
  with `bdHamiltonianMatrix_symm`, `bdHamiltonian_eq_sum_ladderOpAdj_ladderOp`,
  `finsupp_sum_mul_bdHamiltonian_nonneg`, and `bdHamiltonian_eq_neg_sqrt_inv_bdOperator_mul_sqrt`.
* `Papers.arxiv_2310_04968.bdDiffOp`: similarity-transformed difference operator
  $\widetilde{\mathcal{H}}$, with `bdDiffOp_eq_sqrt_inv_bdHamiltonian_mul_sqrt` and
  `bdOperator_mul_eq_neg_mul_bdDiffOp`.
* `Papers.arxiv_2310_04968.meixnerBirthRate`, `Papers.arxiv_2310_04968.meixnerDeathRate`,
  `Papers.arxiv_2310_04968.mvMeixnerDiffOpPoly`: multivariate Meixner rates and algebraic
  $K$-linear Meixner difference operator on `MvPolynomial (Fin n) K`, with
  `eval_natCast_mvMeixnerDiffOpPoly`, `mvMeixnerDiffOpPoly_X`, `mvMeixnerDiffOpPoly_X_sub_X`, and
  `mvMeixnerDiffOpPoly_mem_restrictTotalDegree`.

## Source correspondence

* `\label{Hdef}`, `\label{Hdef3}`: `bdHamiltonian`, `bdHamiltonianMatrix`,
  `bdHamiltonianMatrix_symm`, `tsum_bdHamiltonianMatrix_mul_eq_bdHamiltonian`,
  `bdHamiltonian_eq_neg_sqrt_inv_bdOperator_mul_sqrt`.
* `\label{Hfac}`, `\label{zeromodes}`: `bdLadderOp`, `bdLadderOpAdj`,
  `bdHamiltonian_eq_sum_ladderOpAdj_ladderOp`, `finsupp_sum_mul_bdHamiltonian_eq`,
  `finsupp_sum_mul_bdHamiltonian_nonneg`, `bdLadderOp_sqrt_eq_zero`,
  `bdHamiltonian_sqrt_eq_zero`.
* `\label{Hthdef}`, `\label{Hthzero}`: `bdDiffOp`,
  `bdDiffOp_eq_sqrt_inv_bdHamiltonian_mul_sqrt`, `bdOperator_mul_eq_neg_mul_bdDiffOp`,
  `bdDiffOp_const`.
* `\label{BDMeidef}`: `meixnerBirthRate`, `meixnerDeathRate`, `isBirthDeathRates_meixner`,
  `satisfiesBDCompatibility_meixner`.
* `\label{HtMeix}` and Section 5.2 degree filtration (`main.tex` lines 516–529, 951):
  `mvMeixnerDiffOpPoly`, `eval_natCast_mvMeixnerDiffOpPoly`, `mvMeixnerDiffOpPoly_X`,
  `mvMeixnerDiffOpPoly_X_sub_X`, `mvMeixnerDiffOpPoly_mem_restrictTotalDegree`.

## Formalization Notes

None. Note a minor typographical slip in the unnumbered display following `\label{BDMeidef}`
(`main.tex` line 491, writing `c_k c_k` in place of `c_j c_k`); the surrounding compatibility
equation itself holds identically and is formalized in `satisfiesBDCompatibility_meixner`.
-/

public section

namespace Papers.arxiv_2310_04968

open MvPolynomial

section

variable {n : ℕ}

private lemma add_single_sub_single (j : Fin n) (x : Fin n → ℕ) :
    x + Pi.single j 1 - Pi.single j 1 = x := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

private lemma sub_single_add_single (j : Fin n) {x : Fin n → ℕ} (hx : x j ≠ 0) :
    x - Pi.single j 1 + Pi.single j 1 = x := by
  ext i; by_cases hij : i = j
  · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hij]

private lemma add_single_apply_ne_zero (j : Fin n) (x : Fin n → ℕ) :
    (x + (Pi.single j 1 : Fin n → ℕ)) j ≠ 0 := by simp

private lemma sum_add_single (j : Fin n) (y : Fin n → ℕ) :
    (∑ i : Fin n, (y + (Pi.single j 1 : Fin n → ℕ)) i) = (∑ i : Fin n, y i) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

/-! ### Section 5.1: Hamiltonian $\mathcal{H}$, ladder operators, and $\widetilde{\mathcal{H}}$ -/

/-- Forward ladder operator $\mathcal{A}_j(x) = \sqrt{B_j(x)} - e^{\partial_j}\sqrt{D_j(x)}$
acting on $f : \mathbb{N}_0^n \to \mathbb{R}$. -/
@[expose] noncomputable def bdLadderOp (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  Real.sqrt (B j x) * f x - Real.sqrt (D j (x + Pi.single j 1)) * f (x + Pi.single j 1)

/-- Defining equation for `bdLadderOp`. -/
theorem bdLadderOp_def (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n) (f : (Fin n → ℕ) → ℝ) :
    bdLadderOp B D j f = fun x ↦
      Real.sqrt (B j x) * f x - Real.sqrt (D j (x + Pi.single j 1)) * f (x + Pi.single j 1) := rfl

@[simp, grind =]
theorem bdLadderOp_apply (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdLadderOp B D j f x =
      Real.sqrt (B j x) * f x - Real.sqrt (D j (x + Pi.single j 1)) * f (x + Pi.single j 1) := rfl

/-- Formal transpose ladder operator
$\mathcal{A}_j(x)^T = \sqrt{B_j(x)} - \sqrt{D_j(x)} e^{-\partial_j}$ acting on
$f : \mathbb{N}_0^n \to \mathbb{R}$. -/
@[expose] noncomputable def bdLadderOpAdj (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  Real.sqrt (B j x) * f x - Real.sqrt (D j x) * latticeShiftDown j f x

/-- Defining equation for `bdLadderOpAdj`. -/
theorem bdLadderOpAdj_def (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n) (f : (Fin n → ℕ) → ℝ) :
    bdLadderOpAdj B D j f = fun x ↦
      Real.sqrt (B j x) * f x - Real.sqrt (D j x) * latticeShiftDown j f x := rfl

@[simp, grind =]
theorem bdLadderOpAdj_apply (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdLadderOpAdj B D j f x =
      Real.sqrt (B j x) * f x - Real.sqrt (D j x) * latticeShiftDown j f x := rfl

/-- Symmetric Birth-and-Death Hamiltonian $\mathcal{H}$ on $f : \mathbb{N}_0^n \to \mathbb{R}$:
$(\mathcal{H} f)(x) = \sum_{j=1}^n \bigl((B_j(x) + D_j(x)) f(x)
  - \sqrt{B_j(x) D_j(x + e_j)} f(x + e_j)
  - \sqrt{B_j(x - e_j) D_j(x)} (e^{-\partial_j} f)(x)\bigr)$. -/
@[expose] noncomputable def bdHamiltonian (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n, ((B j x + D j x) * f x -
    Real.sqrt (B j x * D j (x + Pi.single j 1)) * f (x + Pi.single j 1) -
    Real.sqrt (B j (x - Pi.single j 1) * D j x) * latticeShiftDown j f x)

/-- Defining equation for `bdHamiltonian`. -/
theorem bdHamiltonian_def (B D : Fin n → (Fin n → ℕ) → ℝ) (f : (Fin n → ℕ) → ℝ) :
    bdHamiltonian B D f = fun x ↦ ∑ j : Fin n, ((B j x + D j x) * f x -
      Real.sqrt (B j x * D j (x + Pi.single j 1)) * f (x + Pi.single j 1) -
      Real.sqrt (B j (x - Pi.single j 1) * D j x) * latticeShiftDown j f x) := rfl

@[simp, grind =]
theorem bdHamiltonian_apply (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdHamiltonian B D f x = ∑ j : Fin n, ((B j x + D j x) * f x -
      Real.sqrt (B j x * D j (x + Pi.single j 1)) * f (x + Pi.single j 1) -
      Real.sqrt (B j (x - Pi.single j 1) * D j x) * latticeShiftDown j f x) := rfl

/-- Matrix kernel $\mathcal{H}_{x, y}$ of the symmetric Birth-and-Death Hamiltonian on
$\mathbb{N}_0^n \times \mathbb{N}_0^n$. -/
@[expose] noncomputable def bdHamiltonianMatrix (B D : Fin n → (Fin n → ℕ) → ℝ)
    (x y : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n, ((B j x + D j x) * (if x = y then 1 else 0) -
    (if x + Pi.single j 1 = y then Real.sqrt (B j x * D j y) else 0) -
    (if y + Pi.single j 1 = x then Real.sqrt (B j y * D j x) else 0))

/-- Defining equation for `bdHamiltonianMatrix`. -/
theorem bdHamiltonianMatrix_def (B D : Fin n → (Fin n → ℕ) → ℝ) (x y : Fin n → ℕ) :
    bdHamiltonianMatrix B D x y = ∑ j : Fin n, ((B j x + D j x) * (if x = y then 1 else 0) -
      (if x + Pi.single j 1 = y then Real.sqrt (B j x * D j y) else 0) -
      (if y + Pi.single j 1 = x then Real.sqrt (B j y * D j x) else 0)) := rfl

/-- Real symmetry $\mathcal{H}_{x, y} = \mathcal{H}_{y, x}$ of the Birth-and-Death Hamiltonian
matrix kernel. -/
theorem bdHamiltonianMatrix_symm (B D : Fin n → (Fin n → ℕ) → ℝ) (x y : Fin n → ℕ) :
    bdHamiltonianMatrix B D x y = bdHamiltonianMatrix B D y x := by
  rw [bdHamiltonianMatrix_def, bdHamiltonianMatrix_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiag : (B j x + D j x) * (if x = y then 1 else 0) =
      (B j y + D j y) * (if y = x then 1 else 0) := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  rw [hdiag]; ring

/-- Action of the symmetric matrix kernel `bdHamiltonianMatrix` via unconditional summation over
$y \in \mathbb{N}_0^n$ reproduces `bdHamiltonian`. -/
theorem tsum_bdHamiltonianMatrix_mul_eq_bdHamiltonian (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    (∑' y, bdHamiltonianMatrix B D x y * f y) = bdHamiltonian B D f x := by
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
  have hsub_iff : ∀ (j : Fin n) (y : Fin n → ℕ),
      (y + Pi.single j 1 = x) ↔ (x j ≠ 0 ∧ x - Pi.single j 1 = y) := fun j y ↦
    ⟨by rintro rfl; exact ⟨add_single_apply_ne_zero j y, add_single_sub_single j y⟩,
     by rintro ⟨hxj, rfl⟩; exact sub_single_add_single j hxj⟩
  have hvanish : ∀ y ∉ S, bdHamiltonianMatrix B D x y * f y = 0 := fun y hy ↦ by
    have hmat : bdHamiltonianMatrix B D x y = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [show x ≠ y from fun hE ↦ hy (hE ▸ hxS),
        show x + Pi.single j 1 ≠ y from fun hE ↦ hy (hE ▸ hupS j),
        show y + Pi.single j 1 ≠ x from fun hE ↦ hy (((hsub_iff j y).mp hE).2 ▸ hdnS j)]
    simp [hmat]
  rw [tsum_eq_sum hvanish]
  simp only [bdHamiltonianMatrix_def, Finset.sum_mul]
  rw [Finset.sum_comm, bdHamiltonian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ y ∈ S, (B j x + D j x) * (if x = y then 1 else 0) * f y) =
      (B j x + D j x) * f x :=
    (Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx.symm])
      (fun hA ↦ (hA hxS).elim)).trans (by simp)
  have h2 : (∑ y ∈ S, (if x + Pi.single j 1 = y then Real.sqrt (B j x * D j y) else 0) * f y) =
      Real.sqrt (B j x * D j (x + Pi.single j 1)) * f (x + Pi.single j 1) :=
    (Finset.sum_eq_single (x + Pi.single j 1) (fun y _ hy ↦ by simp [hy.symm])
      (fun hA ↦ (hA (hupS j)).elim)).trans (by simp)
  have h3 : (∑ y ∈ S, (if y + Pi.single j 1 = x then Real.sqrt (B j y * D j x) else 0) * f y) =
      Real.sqrt (B j (x - Pi.single j 1) * D j x) * latticeShiftDown j f x := by
    simp_rw [hsub_iff j]
    by_cases hxj : x j = 0
    · simp [hxj]
    · exact (Finset.sum_eq_single (x - Pi.single j 1) (fun y _ hy ↦ by simp [hy.symm])
        (fun hA ↦ (hA (hdnS j)).elim)).trans (by simp [hxj])
  rw [h1, h2, h3]

/-- Exact ladder-operator factorization
$\mathcal{H} = \sum_{j=1}^n \mathcal{A}_j(x)^T \mathcal{A}_j(x)$ everywhere on $\mathbb{N}_0^n$
(including boundary points $x_j = 0$) under `IsBirthDeathRates B D`. -/
theorem bdHamiltonian_eq_sum_ladderOpAdj_ladderOp {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdHamiltonian B D f x = ∑ j : Fin n, bdLadderOpAdj B D j (bdLadderOp B D j f) x := by
  rw [bdHamiltonian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hBnonneg : 0 ≤ B j x := hBD.B_nonneg j x
  have hBsq : Real.sqrt (B j x) ^ 2 = B j x := Real.sq_sqrt hBnonneg
  by_cases hxj : x j = 0
  · have hDx : D j x = 0 := hBD.D_eq_zero j hxj
    simp only [bdLadderOpAdj_apply, bdLadderOp_apply, hxj, latticeShiftDown_apply, ↓reduceIte,
      hDx, add_zero, Real.sqrt_zero, sub_zero, mul_zero]
    rw [Real.sqrt_mul hBnonneg]; linear_combination -f x * hBsq
  · have hDsq : Real.sqrt (D j x) ^ 2 = D j x := Real.sq_sqrt (hBD.D_nonneg j x)
    have hBprev : 0 ≤ B j (x - Pi.single j 1) := hBD.B_nonneg j (x - Pi.single j 1)
    rw [latticeShiftDown_of_ne_zero j f hxj, bdLadderOpAdj_apply,
      latticeShiftDown_of_ne_zero j (bdLadderOp B D j f) hxj, bdLadderOp_apply, bdLadderOp_apply,
      sub_single_add_single j hxj, Real.sqrt_mul hBnonneg, Real.sqrt_mul hBprev]
    linear_combination -f x * hBsq - f x * hDsq

private lemma summable_of_finsupp_left (g : (Fin n → ℕ) →₀ ℝ) (h : (Fin n → ℕ) → ℝ) :
    Summable (fun x ↦ g x * h x) :=
  summable_of_ne_finset_zero (s := g.support) fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]

private lemma summable_of_finsupp_right (f : (Fin n → ℕ) →₀ ℝ) (h : (Fin n → ℕ) → ℝ) :
    Summable (fun x ↦ h x * f x) :=
  summable_of_ne_finset_zero (s := f.support) fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]

/-- Adjointness of `bdLadderOp` and `bdLadderOpAdj` on finitely supported functions
$f, g : \mathbb{N}_0^n \to_0 \mathbb{R}$. -/
theorem tsum_mul_bdLadderOp_finsupp (B D : Fin n → (Fin n → ℕ) → ℝ) (j : Fin n)
    (f g : (Fin n → ℕ) →₀ ℝ) :
    (∑' x, g x * bdLadderOp B D j f x) = ∑' x, bdLadderOpAdj B D j g x * f x := by
  let gD : (Fin n → ℕ) → ℝ := fun z ↦ g z * Real.sqrt (D j (z + Pi.single j 1))
  have hsum1 : Summable (fun x ↦ g x * (Real.sqrt (B j x) * f x)) := summable_of_finsupp_left g _
  have hsum2 : Summable (fun x ↦ gD x * latticeShiftUp j f x) :=
    (summable_mul_latticeShiftUp_iff j f gD).mpr (summable_of_finsupp_right f _)
  have hlhs : (∑' x, g x * bdLadderOp B D j f x) =
      (∑' x, g x * (Real.sqrt (B j x) * f x)) - ∑' x, gD x * latticeShiftUp j f x := by
    have hsplit : (fun x ↦ g x * bdLadderOp B D j f x) = fun x ↦
        g x * (Real.sqrt (B j x) * f x) - gD x * latticeShiftUp j f x := funext fun x ↦ by
      simp only [bdLadderOp_apply, gD, latticeShiftUp_apply]; ring
    rw [hsplit, hsum1.tsum_sub hsum2]
  rw [hlhs, tsum_mul_latticeShiftUp]
  have hshift_eq : ∀ y : Fin n → ℕ,
      latticeShiftDown j gD y = Real.sqrt (D j y) * latticeShiftDown j g y := fun y ↦ by
    by_cases hy : y j = 0
    · simp [hy]
    · simp only [gD, latticeShiftDown_apply, hy, ↓reduceIte, sub_single_add_single j hy]; ring
  rw [tsum_congr (fun y ↦ show g y * (Real.sqrt (B j y) * f y) = (Real.sqrt (B j y) * g y) * f y
        by ring),
    tsum_congr (fun y ↦ show latticeShiftDown j gD y * f y =
        (Real.sqrt (D j y) * latticeShiftDown j g y) * f y by rw [hshift_eq y]),
    ← (summable_of_finsupp_right f _).tsum_sub (summable_of_finsupp_right f _)]
  exact tsum_congr fun y ↦ by simp only [bdLadderOpAdj_apply]; ring

/-- Sum-of-squares quadratic form identity
$\sum_{x \in \mathrm{supp}(f)} f(x) (\mathcal{H} f)(x) = \sum_{j=1}^n \sum_x (\mathcal{A}_j f(x))^2$
for finitely supported $f : \mathbb{N}_0^n \to_0 \mathbb{R}$. -/
theorem finsupp_sum_mul_bdHamiltonian_eq {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (f : (Fin n → ℕ) →₀ ℝ) :
    (∑ x ∈ f.support, f x * bdHamiltonian B D f x) =
      ∑ j : Fin n, ∑' x, (bdLadderOp B D j f x) ^ 2 := by
  have htsum : (∑ x ∈ f.support, f x * bdHamiltonian B D f x) =
      ∑' x, f x * bdHamiltonian B D f x :=
    (tsum_eq_sum fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]).symm
  rw [htsum]
  simp_rw [show ∀ x : Fin n → ℕ, f x * bdHamiltonian B D f x =
      ∑ j : Fin n, f x * bdLadderOpAdj B D j (bdLadderOp B D j f) x from fun x ↦ by
    rw [bdHamiltonian_eq_sum_ladderOpAdj_ladderOp hBD, Finset.mul_sum]]
  rw [Summable.tsum_finsetSum (fun j _ ↦ summable_of_finsupp_left f _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  classical
  let T : Finset (Fin n → ℕ) := f.support ∪ f.support.image (fun y ↦ y - Pi.single j 1)
  have hvanish_lad : ∀ x ∉ T, bdLadderOp B D j f x = 0 := fun x hxT ↦ by
    have hfx : f x = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hxT (Finset.mem_union_left _ hm)
    have hfx1 : f (x + Pi.single j 1) = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hxT <|
      Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨x + Pi.single j 1, hm,
        add_single_sub_single j x⟩
    simp [bdLadderOp_apply, hfx, hfx1]
  let g : (Fin n → ℕ) →₀ ℝ := Finsupp.onFinset T (bdLadderOp B D j f)
    (fun x hx ↦ by by_contra hn; exact hx (hvanish_lad x hn))
  have hg_fn : (g : (Fin n → ℕ) → ℝ) = bdLadderOp B D j f := rfl
  calc
    (∑' x, f x * bdLadderOpAdj B D j (bdLadderOp B D j f) x)
      = ∑' x, bdLadderOpAdj B D j g x * f x := tsum_congr fun x ↦ by rw [hg_fn, mul_comm]
    _ = ∑' x, g x * bdLadderOp B D j f x := (tsum_mul_bdLadderOp_finsupp B D j f g).symm
    _ = ∑' x, (bdLadderOp B D j f x) ^ 2 := tsum_congr fun x ↦ by rw [hg_fn, sq]

/-- Positive semi-definiteness of the Birth-and-Death Hamiltonian $\mathcal{H}$ on finitely
supported functions: $\sum_{x \in \mathrm{supp}(f)} f(x) (\mathcal{H} f)(x) \ge 0$. -/
theorem finsupp_sum_mul_bdHamiltonian_nonneg {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (f : (Fin n → ℕ) →₀ ℝ) :
    0 ≤ ∑ x ∈ f.support, f x * bdHamiltonian B D f x := by
  rw [finsupp_sum_mul_bdHamiltonian_eq hBD]
  exact Finset.sum_nonneg fun j _ ↦ tsum_nonneg fun x ↦ sq_nonneg _

/-- Similarity transformation identity
$\mathcal{H} = -(\sqrt{W(x)})^{-1} L_{\mathrm{BD}} \sqrt{W(x)}$ under `IsBirthDeathRates B D`,
strict positivity $W(x) > 0$, and detailed balance `SatisfiesDetailedBalance B D W`. -/
theorem bdHamiltonian_eq_neg_sqrt_inv_bdOperator_mul_sqrt {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} (hBD : IsBirthDeathRates B D) (hW : ∀ x, 0 < W x)
    (hDB : SatisfiesDetailedBalance B D W) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdHamiltonian B D f x =
      -(Real.sqrt (W x))⁻¹ * bdOperator B D (fun y ↦ Real.sqrt (W y) * f y) x := by
  rw [satisfiesDetailedBalance_iff] at hDB
  have hsqrt_ne : Real.sqrt (W x) ≠ 0 := (Real.sqrt_pos.mpr (hW x)).ne'
  have hinv_cancel : ∀ z : ℝ, Real.sqrt (W x) * ((Real.sqrt (W x))⁻¹ * z) = z := fun z ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [bdHamiltonian_apply, bdOperator_apply]
  have hup_term : ∀ j : Fin n,
      Real.sqrt (B j x * D j (x + Pi.single j 1)) * f (x + Pi.single j 1) =
        (Real.sqrt (W x))⁻¹ * (D j (x + Pi.single j 1) *
          (Real.sqrt (W (x + Pi.single j 1)) * f (x + Pi.single j 1))) := fun j ↦ by
    have hDpos : 0 ≤ D j (x + Pi.single j 1) := (hBD.D_add_single_pos j x).le
    have hBpos : 0 ≤ B j x := hBD.B_nonneg j x
    have hsq_eq : Real.sqrt (B j x) * Real.sqrt (W x) =
        Real.sqrt (D j (x + Pi.single j 1)) * Real.sqrt (W (x + Pi.single j 1)) := by
      rw [← Real.sqrt_mul hBpos, ← Real.sqrt_mul hDpos, hDB j x]
    rw [Real.sqrt_mul hBpos]
    apply mul_left_cancel₀ hsqrt_ne; rw [hinv_cancel]
    linear_combination (Real.sqrt (D j (x + Pi.single j 1)) * f (x + Pi.single j 1)) * hsq_eq +
      (Real.sqrt (W (x + Pi.single j 1)) * f (x + Pi.single j 1)) * Real.sq_sqrt hDpos
  have hdn_term : ∀ j : Fin n,
      Real.sqrt (B j (x - Pi.single j 1) * D j x) * latticeShiftDown j f x =
        (Real.sqrt (W x))⁻¹ * latticeShiftDown j (fun y ↦ B j y * (Real.sqrt (W y) * f y)) x := by
    intro j
    by_cases hxj : x j = 0
    · simp [hxj]
    · let y := x - Pi.single j 1
      have hDBj := hDB j y; rw [sub_single_add_single j hxj] at hDBj
      simp only [latticeShiftDown_apply, hxj, ↓reduceIte]
      change Real.sqrt (B j y * D j x) * f y =
        (Real.sqrt (W x))⁻¹ * (B j y * (Real.sqrt (W y) * f y))
      have hBpos : 0 ≤ B j y := hBD.B_nonneg j y
      have hsq_eq : Real.sqrt (B j y) * Real.sqrt (W y) = Real.sqrt (D j x) * Real.sqrt (W x) := by
        rw [← Real.sqrt_mul hBpos, ← Real.sqrt_mul (hBD.D_nonneg j x), hDBj]
      rw [Real.sqrt_mul hBpos]
      apply mul_left_cancel₀ hsqrt_ne; rw [hinv_cancel]
      linear_combination -(Real.sqrt (B j y) * f y) * hsq_eq +
        (Real.sqrt (W y) * f y) * Real.sq_sqrt hBpos
  have hdiag_term : ∀ j : Fin n, (B j x + D j x) * f x =
      (Real.sqrt (W x))⁻¹ * ((B j x + D j x) * (Real.sqrt (W x) * f x)) := fun j ↦ by
    apply mul_left_cancel₀ hsqrt_ne; rw [hinv_cancel]; ring
  simp_rw [hup_term, hdn_term, hdiag_term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]; ring

/-- Square-root zero mode of the forward ladder operators:
$\mathcal{A}_j(x) \sqrt{W(x)} = 0$ when $W$ satisfies detailed balance for valid birth-and-death
rates. -/
theorem bdLadderOp_sqrt_eq_zero {B D : Fin n → (Fin n → ℕ) → ℝ} {W : (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hDB : SatisfiesDetailedBalance B D W)
    (j : Fin n) (x : Fin n → ℕ) :
    bdLadderOp B D j (fun y ↦ Real.sqrt (W y)) x = 0 := by
  rw [satisfiesDetailedBalance_iff] at hDB
  rw [bdLadderOp_apply, ← Real.sqrt_mul (hBD.B_nonneg j x),
    ← Real.sqrt_mul (hBD.D_add_single_pos j x).le, hDB j x, sub_self]

/-- Square-root zero mode of the symmetric Hamiltonian: $\mathcal{H} \sqrt{W(x)} = 0$ when $W$
satisfies detailed balance for valid birth-and-death rates. -/
theorem bdHamiltonian_sqrt_eq_zero {B D : Fin n → (Fin n → ℕ) → ℝ} {W : (Fin n → ℕ) → ℝ}
    (hBD : IsBirthDeathRates B D) (hDB : SatisfiesDetailedBalance B D W) (x : Fin n → ℕ) :
    bdHamiltonian B D (fun y ↦ Real.sqrt (W y)) x = 0 := by
  rw [bdHamiltonian_eq_sum_ladderOpAdj_ladderOp hBD]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [funext (bdLadderOp_sqrt_eq_zero hBD hDB j)]; by_cases hxj : x j = 0 <;> simp [hxj]

/-- Second-order Birth-and-Death difference operator
$\widetilde{\mathcal{H}} = \sum_{j=1}^n \bigl(B_j(x)(1 - e^{\partial_j})
  + D_j(x)(1 - e^{-\partial_j})\bigr)$ acting on functions $f : \mathbb{N}_0^n \to \mathbb{R}$. -/
@[expose] def bdDiffOp (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n, (B j x * (f x - f (x + Pi.single j 1)) + D j x * (f x - latticeShiftDown j f x))

/-- Defining equation for `bdDiffOp`. -/
theorem bdDiffOp_def (B D : Fin n → (Fin n → ℕ) → ℝ) (f : (Fin n → ℕ) → ℝ) :
    bdDiffOp B D f = fun x ↦ ∑ j : Fin n,
      (B j x * (f x - f (x + Pi.single j 1)) + D j x * (f x - latticeShiftDown j f x)) := rfl

@[simp, grind =]
theorem bdDiffOp_apply (B D : Fin n → (Fin n → ℕ) → ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdDiffOp B D f x = ∑ j : Fin n,
      (B j x * (f x - f (x + Pi.single j 1)) + D j x * (f x - latticeShiftDown j f x)) := rfl

/-- Constant functions are zero modes of $\widetilde{\mathcal{H}}$ wherever $D_j$ vanishes on the
boundary $x_j = 0$: $\widetilde{\mathcal{H}}\, a = 0$. -/
theorem bdDiffOp_const {B D : Fin n → (Fin n → ℕ) → ℝ}
    (hD0 : ∀ j : Fin n, ∀ x : Fin n → ℕ, x j = 0 → D j x = 0) (a : ℝ) (x : Fin n → ℕ) :
    bdDiffOp B D (fun _ ↦ a) x = 0 := by
  rw [bdDiffOp_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hxj : x j = 0 <;> simp [hxj, hD0 j x]

/-- Direct intertwining identity $L_{\mathrm{BD}}(W f)(x) = -W(x) (\widetilde{\mathcal{H}} f)(x)$
under boundary vanishing $D_j(x) = 0$ at $x_j = 0$ and detailed balance
`SatisfiesDetailedBalance B D W`. -/
theorem bdOperator_mul_eq_neg_mul_bdDiffOp {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} (hD0 : ∀ j : Fin n, ∀ x : Fin n → ℕ, x j = 0 → D j x = 0)
    (hDB : SatisfiesDetailedBalance B D W) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D (fun y ↦ W y * f y) x = -W x * bdDiffOp B D f x := by
  rw [satisfiesDetailedBalance_iff] at hDB
  rw [bdOperator_apply, bdDiffOp_apply]
  have hup : ∀ j : Fin n,
      D j (x + Pi.single j 1) * (W (x + Pi.single j 1) * f (x + Pi.single j 1)) =
        W x * (B j x * f (x + Pi.single j 1)) := fun j ↦ by rw [← mul_assoc, ← hDB j x]; ring
  have hdn : ∀ j : Fin n,
      latticeShiftDown j (fun y ↦ B j y * (W y * f y)) x =
        W x * (D j x * latticeShiftDown j f x) := fun j ↦ by
    by_cases hxj : x j = 0
    · simp [hxj, hD0 j x hxj]
    · let y := x - Pi.single j 1
      have hDBj := hDB j y; rw [sub_single_add_single j hxj] at hDBj
      simp only [latticeShiftDown_apply, hxj, ↓reduceIte]
      change B j y * (W y * f y) = W x * (D j x * f y)
      rw [← mul_assoc, hDBj]; ring
  simp_rw [hup, hdn, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag : (∑ j : Fin n, (B j x + D j x) * (W x * f x)) =
      W x * ((∑ j : Fin n, B j x * f x) + ∑ j : Fin n, D j x * f x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag]; ring

/-- Similarity transformation identity
$\widetilde{\mathcal{H}} = (\sqrt{W(x)})^{-1} \mathcal{H} \sqrt{W(x)}$ under
`IsBirthDeathRates B D`, strict positivity $W(x) > 0$, and detailed balance
`SatisfiesDetailedBalance B D W`. -/
theorem bdDiffOp_eq_sqrt_inv_bdHamiltonian_mul_sqrt {B D : Fin n → (Fin n → ℕ) → ℝ}
    {W : (Fin n → ℕ) → ℝ} (hBD : IsBirthDeathRates B D) (hW : ∀ x, 0 < W x)
    (hDB : SatisfiesDetailedBalance B D W) (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdDiffOp B D f x =
      (Real.sqrt (W x))⁻¹ * bdHamiltonian B D (fun y ↦ Real.sqrt (W y) * f y) x := by
  rw [bdHamiltonian_eq_neg_sqrt_inv_bdOperator_mul_sqrt hBD hW hDB,
    show (fun y ↦ Real.sqrt (W y) * (Real.sqrt (W y) * f y)) = fun y ↦ W y * f y from
      funext fun y ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hW y).le],
    bdOperator_mul_eq_neg_mul_bdDiffOp (fun j y hy ↦ hBD.D_eq_zero j hy) hDB]
  have hne : Real.sqrt (W x) ≠ 0 := (Real.sqrt_pos.mpr (hW x)).ne'
  have hsq : Real.sqrt (W x) ^ 2 = W x := Real.sq_sqrt (hW x).le
  field_simp; linear_combination bdDiffOp B D f x * hsq

/-! ### Section 5.2: Multivariate Meixner birth and death rates -/

/-- Multivariate Meixner birth rate $B_j(x) = \beta + |x| = \beta + \sum_{i=1}^n x_i$, independent
of the group index $j$. -/
@[expose] def meixnerBirthRate (β : ℝ) (_ : Fin n) (x : Fin n → ℕ) : ℝ :=
  β + ∑ i : Fin n, (x i : ℝ)

/-- Defining equation for `meixnerBirthRate`. -/
theorem meixnerBirthRate_def (β : ℝ) (j : Fin n) (x : Fin n → ℕ) :
    meixnerBirthRate β j x = β + ∑ i : Fin n, (x i : ℝ) := rfl

@[simp, grind =]
theorem meixnerBirthRate_apply (β : ℝ) (j : Fin n) (x : Fin n → ℕ) :
    meixnerBirthRate β j x = β + ∑ i : Fin n, (x i : ℝ) := rfl

/-- Multivariate Meixner death rate $D_j(x) = c_j^{-1} x_j$ for population group $j$. -/
@[expose] noncomputable def meixnerDeathRate (c : Fin n → ℝ) (j : Fin n) (x : Fin n → ℕ) : ℝ :=
  (c j)⁻¹ * (x j : ℝ)

/-- Defining equation for `meixnerDeathRate`. -/
theorem meixnerDeathRate_def (c : Fin n → ℝ) (j : Fin n) (x : Fin n → ℕ) :
    meixnerDeathRate c j x = (c j)⁻¹ * (x j : ℝ) := rfl

@[simp, grind =]
theorem meixnerDeathRate_apply (c : Fin n → ℝ) (j : Fin n) (x : Fin n → ℕ) :
    meixnerDeathRate c j x = (c j)⁻¹ * (x j : ℝ) := rfl

/-- For $\beta > 0$ and $c_j > 0$, the multivariate Meixner rates $(B_j, D_j)$ satisfy
`IsBirthDeathRates`. -/
theorem isBirthDeathRates_meixner {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ j : Fin n, 0 < c j) :
    IsBirthDeathRates (meixnerBirthRate β) (meixnerDeathRate c) := by
  rw [isBirthDeathRates_iff]
  refine ⟨fun j x ↦ ?_, fun j x hx ↦ ?_, fun j x hx ↦ by simp [hx]⟩
  · rw [meixnerBirthRate_apply]
    have hsum : (0 : ℝ) ≤ ∑ i : Fin n, (x i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i)
    linarith
  · rw [meixnerDeathRate_apply]
    exact mul_pos (inv_pos.mpr (hc j)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx))

/-- The multivariate Meixner birth and death rates satisfy the path-independence compatibility
condition `SatisfiesBDCompatibility` whenever $c_j > 0$. -/
theorem satisfiesBDCompatibility_meixner (β : ℝ) {c : Fin n → ℝ} (hc : ∀ j : Fin n, 0 < c j) :
    SatisfiesBDCompatibility (meixnerBirthRate β) (meixnerDeathRate c) := by
  rw [satisfiesBDCompatibility_iff]
  intro j k x
  have hcj : c j ≠ 0 := (hc j).ne'
  have hck : c k ≠ 0 := (hc k).ne'
  have hsum_step : ∀ i : Fin n, ∀ y : Fin n → ℕ,
      (∑ l : Fin n, ((y + (Pi.single i 1 : Fin n → ℕ)) l : ℝ)) =
        (∑ l : Fin n, (y l : ℝ)) + 1 := fun i y ↦ by exact_mod_cast sum_add_single i y
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [meixnerBirthRate_apply, meixnerDeathRate_apply]
    rw [hsum_step j x, hsum_step k x]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
      Pi.single_eq_of_ne (Ne.symm hjk), Nat.cast_add, Nat.cast_one, add_zero]
    have hxj1 : ((x j : ℝ) + 1) ≠ 0 := by positivity
    have hxk1 : ((x k : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-! ### Section 5.2: Algebraic polynomial Meixner difference operator on `MvPolynomial` -/

/-- Algebraic $K$-linear second-order Meixner difference operator
$\widetilde{\mathcal{H}} = (\beta + \sum_i X_i) \sum_j (1 - e^{\partial_j})
  + \sum_j c_j^{-1} X_j (1 - e^{-\partial_j})$ acting on `MvPolynomial (Fin n) K`. -/
@[expose] noncomputable def mvMeixnerDiffOpPoly {K : Type*} [Field K] (β : K) (c : Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K where
  toFun P :=
    (C β + ∑ i : Fin n, X i) *
        ∑ j : Fin n, (P - aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) P) +
      ∑ j : Fin n, C (c j)⁻¹ * X j *
        (P - aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) P)
  map_add' P Q := by
    let φ : Fin n → MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      fun j ↦ aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0)
    let ψ : Fin n → MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      fun j ↦ aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0)
    change (C β + ∑ i : Fin n, X i) * ∑ j : Fin n, (P + Q - φ j (P + Q)) +
      ∑ j : Fin n, C (c j)⁻¹ * X j * (P + Q - ψ j (P + Q)) = _
    simp only [map_add]
    have h1 : (∑ j : Fin n, (P + Q - (φ j P + φ j Q))) =
        (∑ j : Fin n, (P - φ j P)) + ∑ j : Fin n, (Q - φ j Q) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ j : Fin n, C (c j)⁻¹ * X j * (P + Q - (ψ j P + ψ j Q))) =
        (∑ j : Fin n, C (c j)⁻¹ * X j * (P - ψ j P)) +
          ∑ j : Fin n, C (c j)⁻¹ * X j * (Q - ψ j Q) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  map_smul' r P := by
    let φ : Fin n → MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      fun j ↦ aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0)
    let ψ : Fin n → MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      fun j ↦ aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0)
    change (C β + ∑ i : Fin n, X i) * ∑ j : Fin n, (r • P - φ j (r • P)) +
      ∑ j : Fin n, C (c j)⁻¹ * X j * (r • P - ψ j (r • P)) =
      r • ((C β + ∑ i : Fin n, X i) * ∑ j : Fin n, (P - φ j P) +
        ∑ j : Fin n, C (c j)⁻¹ * X j * (P - ψ j P))
    have hφC : ∀ j : Fin n, φ j (C r * P) = C r * φ j P := by simp
    have hψC : ∀ j : Fin n, ψ j (C r * P) = C r * ψ j P := by simp
    simp only [smul_eq_C_mul, hφC, hψC, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Defining equation for `mvMeixnerDiffOpPoly`. -/
theorem mvMeixnerDiffOpPoly_def {K : Type*} [Field K] (β : K) (c : Fin n → K)
    (P : MvPolynomial (Fin n) K) :
    mvMeixnerDiffOpPoly β c P =
      (C β + ∑ i : Fin n, X i) *
          ∑ j : Fin n, (P - aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) P) +
        ∑ j : Fin n, C (c j)⁻¹ * X j *
          (P - aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) P) := rfl

@[simp, grind =]
theorem mvMeixnerDiffOpPoly_apply {K : Type*} [Field K] (β : K) (c : Fin n → K)
    (P : MvPolynomial (Fin n) K) :
    mvMeixnerDiffOpPoly β c P =
      (C β + ∑ i : Fin n, X i) *
          ∑ j : Fin n, (P - aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) P) +
        ∑ j : Fin n, C (c j)⁻¹ * X j *
          (P - aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) P) := rfl

/-- Constant polynomials lie in the kernel of `mvMeixnerDiffOpPoly`. -/
theorem mvMeixnerDiffOpPoly_C {K : Type*} [Field K] (β : K) (c : Fin n → K) (a : K) :
    mvMeixnerDiffOpPoly β c (C a) = 0 := by simp [mvMeixnerDiffOpPoly_apply]

/-- Action of `mvMeixnerDiffOpPoly` on a coordinate indeterminate $X_i$:
$\widetilde{\mathcal{H}}(X_i) = -\beta + (c_i^{-1} X_i - \sum_{k=1}^n X_k)$. -/
theorem mvMeixnerDiffOpPoly_X {K : Type*} [Field K] (β : K) (c : Fin n → K) (i : Fin n) :
    mvMeixnerDiffOpPoly β c (X i) = -C β + (C (c i)⁻¹ * X i - ∑ k : Fin n, X k) := by
  rw [mvMeixnerDiffOpPoly_apply]
  have h1 : (∑ j : Fin n,
      (X i - aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) (X i : MvPolynomial (Fin n) K))) =
      (-1 : MvPolynomial (Fin n) K) := by
    simp only [aeval_X]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hA ↦ (hA (Finset.mem_univ i)).elim)).trans (by simp)
  have h2 : (∑ j : Fin n, C (c j)⁻¹ * X j *
      (X i - aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) (X i : MvPolynomial (Fin n) K))) =
      C (c i)⁻¹ * X i := by
    simp only [aeval_X]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hA ↦ (hA (Finset.mem_univ i)).elim)).trans (by simp)
  rw [h1, h2]; ring

/-- Exceptional linear eigenpolynomial identity for coalescing parameters: when $c_j = c_k$, the
homogeneous degree-$1$ polynomial $X_j - X_k$ is an eigenpolynomial of `mvMeixnerDiffOpPoly β c`
with eigenvalue $c_j^{-1}$. -/
theorem mvMeixnerDiffOpPoly_X_sub_X {K : Type*} [Field K] (β : K) (c : Fin n → K)
    {j k : Fin n} (hjk : c j = c k) :
    mvMeixnerDiffOpPoly β c (X j - X k) = C (c j)⁻¹ * (X j - X k) := by
  rw [map_sub, mvMeixnerDiffOpPoly_X, mvMeixnerDiffOpPoly_X, ← hjk]; ring

private lemma eval_aeval_eq (v : Fin n → ℝ)
    (g : Fin n → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) :
    eval v (aeval g P) = eval (fun k ↦ eval v (g k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

/-- Lattice evaluation bridge: evaluating `mvMeixnerDiffOpPoly β c P` at any lattice point
$x \in \mathbb{N}_0^n$ agrees identically with the discrete Birth-and-Death difference operator
`bdDiffOp` applied to the polynomial function $y \mapsto P(y)$. -/
theorem eval_natCast_mvMeixnerDiffOpPoly (β : ℝ) (c : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℕ) :
    eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerDiffOpPoly β c P) =
      bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
        (fun y : Fin n → ℕ ↦ eval (fun i : Fin n ↦ (y i : ℝ)) P) x := by
  rw [mvMeixnerDiffOpPoly_apply, bdDiffOp_apply]
  simp only [map_add, map_mul, map_sum, map_sub, eval_C, eval_X,
    meixnerBirthRate_apply, meixnerDeathRate_apply]
  have hcomp_up : ∀ j : Fin n, eval (fun i : Fin n ↦ (x i : ℝ))
      (aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) P) =
      eval (fun i : Fin n ↦ ((x + (Pi.single j 1 : Fin n → ℕ)) i : ℝ)) P := fun j ↦ by
    rw [eval_aeval_eq]
    refine congrArg (fun v ↦ eval v P) (funext fun k ↦ ?_)
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hcomp_dn : ∀ j : Fin n, (c j)⁻¹ * (x j : ℝ) *
      (eval (fun i : Fin n ↦ (x i : ℝ)) P - eval (fun i : Fin n ↦ (x i : ℝ))
        (aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) P)) =
      (c j)⁻¹ * (x j : ℝ) * (eval (fun i : Fin n ↦ (x i : ℝ)) P -
        latticeShiftDown j
          (fun y : Fin n → ℕ ↦ eval (fun i : Fin n ↦ (y i : ℝ)) P) x) := fun j ↦ by
    by_cases hxj : x j = 0
    · simp [hxj]
    · congr 2; rw [latticeShiftDown_of_ne_zero j _ hxj, eval_aeval_eq]
      refine congrArg (fun v ↦ eval v P) (funext fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hxj)]
      · simp [hkj]
  simp_rw [hcomp_up, hcomp_dn]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma totalDegree_monomial_sub_shift_le {K : Type*} [Field K]
    (j : Fin n) (a : K) (s : Fin n →₀ ℕ) (hs : 1 ≤ (s.sum fun _ e ↦ e)) :
    (monomial s (1 : K) -
      (aeval (fun k : Fin n ↦ X k + if k = j then C a else 0) :
        MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
          (monomial s (1 : K))).totalDegree ≤ (s.sum fun _ e ↦ e) - 1 := by
  classical
  let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (fun k : Fin n ↦ X k + if k = j then C a else 0)
  let deg : ℕ := s.sum fun _ e ↦ e
  change (monomial s (1 : K) - φ (monomial s (1 : K))).totalDegree ≤ deg - 1
  have hmono_prod : (monomial s (1 : K)) = ∏ k ∈ s.support, X k ^ s k := by
    rw [monomial_eq, C_1, one_mul]; rfl
  by_cases hj : j ∉ s.support
  · have hfix : φ (monomial s (1 : K)) = monomial s (1 : K) := by
      rw [hmono_prod, map_prod]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [φ, show k ≠ j from fun hE ↦ hj (hE ▸ hk)]
    rw [hfix, sub_self, totalDegree_zero]; exact Nat.zero_le _
  · push Not at hj
    have hsj_pos : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    let rest : MvPolynomial (Fin n) K := ∏ k ∈ s.support.erase j, X k ^ s k
    have hsplit : monomial s (1 : K) = rest * X j ^ s j := by
      rw [hmono_prod, ← Finset.mul_prod_erase s.support (fun k ↦ X k ^ s k) hj, mul_comm]
    have hrest_fix : φ rest = rest := by
      simp only [rest, map_prod]
      exact Finset.prod_congr rfl fun k hk ↦ by simp [φ, Finset.ne_of_mem_erase hk]
    have hsum_erase : (∑ k ∈ s.support.erase j, s k) + s j = deg := by
      change (∑ k ∈ s.support.erase j, s k) + s j = ∑ k ∈ s.support, s k
      rw [add_comm, Finset.add_sum_erase s.support (fun k ↦ s k) hj]
    have hrest_deg : rest.totalDegree ≤ deg - s j := by
      have h1 := totalDegree_finsetProd (s.support.erase j)
        (fun k ↦ (X k ^ s k : MvPolynomial (Fin n) K))
      have h2 : (∑ k ∈ s.support.erase j, (X k ^ s k : MvPolynomial (Fin n) K).totalDegree) =
          ∑ k ∈ s.support.erase j, s k := Finset.sum_congr rfl fun k _ ↦ totalDegree_X_pow k (s k)
      change rest.totalDegree ≤ _ at h1; omega
    have hdiff_pow : ((X j : MvPolynomial (Fin n) K) ^ s j - (X j + C a) ^ s j).totalDegree ≤
        s j - 1 := by
      have hbinom : (X j + C a : MvPolynomial (Fin n) K) ^ s j =
          (∑ m ∈ Finset.range (s j),
            X j ^ m * C a ^ (s j - m) * ((s j).choose m : MvPolynomial (Fin n) K)) + X j ^ s j := by
        rw [add_pow, Finset.sum_range_succ]; simp
      have hsub_eq : (X j : MvPolynomial (Fin n) K) ^ s j - (X j + C a) ^ s j =
          -(∑ m ∈ Finset.range (s j),
            X j ^ m * C a ^ (s j - m) * ((s j).choose m : MvPolynomial (Fin n) K)) := by
        rw [hbinom]; ring
      rw [hsub_eq, totalDegree_neg]
      refine totalDegree_finsetSum_le fun m hm ↦ ?_
      have hm_lt : m < s j := Finset.mem_range.mp hm
      have hcoef : X j ^ m * C a ^ (s j - m) * ((s j).choose m : MvPolynomial (Fin n) K) =
          C (a ^ (s j - m) * ((s j).choose m : K)) * X j ^ m := by
        rw [← C_pow, ← map_natCast (C : K →+* MvPolynomial (Fin n) K), mul_assoc, ← C_mul]
        ring
      rw [hcoef]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_X_pow]; omega
    have haeval_split : φ (rest * X j ^ s j) = rest * (X j + C a) ^ s j := by
      rw [map_mul, hrest_fix, map_pow]; simp [φ]
    rw [hsplit, haeval_split, ← mul_sub]
    exact (totalDegree_mul _ _).trans ((add_le_add hrest_deg hdiff_pow).trans_eq (by omega))

private lemma sub_aeval_shift_totalDegree_le {K : Type*} [Field K]
    (j : Fin n) (a : K) {M : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.totalDegree ≤ M) :
    (P - (aeval (fun k : Fin n ↦ X k + if k = j then C a else 0) :
      MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) P).totalDegree ≤ M - 1 := by
  classical
  let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (fun k : Fin n ↦ X k + if k = j then C a else 0)
  change (P - φ P).totalDegree ≤ M - 1
  conv_lhs => rw [P.as_sum]
  have hlin : (∑ s ∈ P.support, monomial s (P.coeff s)) -
      φ (∑ s ∈ P.support, monomial s (P.coeff s)) =
      ∑ s ∈ P.support, C (P.coeff s) * (monomial s 1 - φ (monomial s 1)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsm : monomial s (P.coeff s) = C (P.coeff s) * monomial s 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsm, map_mul, show φ (C (P.coeff s)) = C (P.coeff s) from aeval_C _ _, mul_sub]
  rw [hlin]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  have hs_le : (s.sum fun _ e ↦ e) ≤ M := (le_totalDegree hs).trans hP
  by_cases hs0 : (s.sum fun _ e ↦ e) = 0
  · have hs_eq_zero : s = 0 := by
      ext k; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hne
      have hle : s k ≤ ∑ x ∈ s.support, s x :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      change ∑ x ∈ s.support, s x = 0 at hs0; omega
    subst hs_eq_zero; simp [show φ 1 = 1 from map_one φ]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_sub_shift_le j a s (Nat.one_le_iff_ne_zero.mpr hs0)).trans
      (Nat.sub_le_sub_right hs_le 1)

/-- Total-degree filtration invariance of the multivariate Meixner polynomial difference operator:
for every $M \in \mathbb{N}$, the subspace $V_M = \{P \mid \deg P \le M\}$
(`MvPolynomial.restrictTotalDegree (Fin n) K M`) is invariant under `mvMeixnerDiffOpPoly β c`. -/
theorem mvMeixnerDiffOpPoly_mem_restrictTotalDegree {K : Type*} [Field K]
    (β : K) (c : Fin n → K) (M : ℕ) {P : MvPolynomial (Fin n) K}
    (hP : P ∈ restrictTotalDegree (Fin n) K M) :
    mvMeixnerDiffOpPoly β c P ∈ restrictTotalDegree (Fin n) K M := by
  rw [mem_restrictTotalDegree] at hP ⊢
  by_cases hM : M = 0
  · subst hM
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP), mvMeixnerDiffOpPoly_C,
      totalDegree_zero]
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    rw [mvMeixnerDiffOpPoly_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hlin_deg : (C β + ∑ i : Fin n, (X i : MvPolynomial (Fin n) K)).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp)
          (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le))
      have hsum_deg : (∑ j : Fin n,
          (P - aeval (fun k : Fin n ↦ X k + if k = j then 1 else 0) P)).totalDegree ≤ M - 1 := by
        refine totalDegree_finsetSum_le fun j _ ↦ ?_
        have h1 : (fun k : Fin n ↦ X k + if k = j then (1 : MvPolynomial (Fin n) K) else 0) =
            (fun k : Fin n ↦ X k + if k = j then C (1 : K) else 0) := by ext k; simp
        rw [h1]; exact sub_aeval_shift_totalDegree_le j 1 hP
      exact (add_le_add hlin_deg hsum_deg).trans_eq (by omega)
    · refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
      have hcx_deg : (C (c j)⁻¹ * X j : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
      have hdn_deg : (P - aeval (fun k : Fin n ↦ X k - if k = j then 1 else 0) P).totalDegree ≤
          M - 1 := by
        have hm1 : (fun k : Fin n ↦ X k - if k = j then (1 : MvPolynomial (Fin n) K) else 0) =
            (fun k : Fin n ↦ X k + if k = j then C (-1 : K) else 0) := by
          ext k; by_cases hkj : k = j <;> simp [hkj, sub_eq_add_neg]
        rw [hm1]; exact sub_aeval_shift_totalDegree_le j (-1) hP
      exact (add_le_add hcx_deg hdn_deg).trans_eq (by omega)

end

end Papers.arxiv_2310_04968

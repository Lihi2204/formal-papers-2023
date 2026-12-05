module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Krishnaswami, T. R. Vishnu,
   "Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model",
   arXiv:2312.13122 (v1), https://arxiv.org/abs/2312.13122, DOI:
   https://doi.org/10.1016/j.physd.2024.134170. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2312_13122.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generalized Radial Ansatz and Finite-Difference Tridiagonal Hamiltonian

Formalizes Section 4 (`s:finite-difference method`, Eqs. 19–24) of Krishnaswami and Vishnu
(`arXiv:2312.13122v1`):
1. The generalized radial separation ansatz
   $\psi_a(r, \theta, z) = r^{-a} \rho(r) e^{i l \theta} e^{i p_z z / \hbar}$ (Eq. 19) and its
   generalized radial differential operator (Eq. 20), reducing to the $a = 1/2$ radial operator
   `radialOp` of Section 1.
2. Centered finite-difference discretization on the uniform radial grid $r_i = (i + 1) \delta$
   ($i \in \{0, \dots, N_r - 1\}$, corresponding to $1$-based index $i_1 = i + 1 \in \{1, \dots,
   N_r\}$) with Dirichlet boundary conditions $\rho(-1) = \rho(N_r) = 0$ (Eqs. 21–22).
3. The $N_r \times N_r$ discrete radial Hamiltonian matrix $H^r_{ij}$ (Eq. 24), its tridiagonal
   structure (`Matrix.IsTridiagonal`), equivalence of matrix-vector multiplication with the
   finite-difference operator, and real symmetry (Hermiticity) with constant off-diagonal hopping
   $-\hbar^2 / (2 \mu \delta^2)$ at $a = 1/2$.

## Main declarations
- `cylindricalSchrodingerActionGen`, `radialOpGen`, `radialOpGen_half_eq`,
  `cylindrical_separation_gen_iff`: generalized radial wavefunction ansatz and separation of
  variables.
- `radialFiniteDiffAction`, `radialFiniteDiffAction_eq_radialOpGen`: centered finite-difference
  radial action with Dirichlet zero boundary extension.
- `radialFiniteDiffMatrix`, `radialFiniteDiffMatrix_isTridiagonal`,
  `radialFiniteDiffMatrix_mulVec`, `radialFiniteDiffMatrix_half_transpose`,
  `radialFiniteDiffMatrix_half_isHermitian`, `radialFiniteDiffMatrix_half_offdiag`: discrete
  tridiagonal radial Hamiltonian matrix and its $a = 1/2$ symmetry.

## Source correspondence
- `Screwon-Spectrum.tex` (`s:finite-difference method`,
  lines 315–365, Eqs. 19–24).

## Formalization notes
- In Eq. (23) (line 350), the off-diagonal matrix element formula
  $H^r_{i, i \pm 1} = -\hbar^2 / (2 \mu \delta^2) \pm (1 - 2a) / (2 i \delta^2)$ omits the factor
  $\hbar^2 / (2 \mu)$ in front of the second term; the full prefactor is restored in Eq. (24)
  (line 357).
-/

namespace Papers.arxiv_2312_13122

open scoped Matrix
open Complex

public noncomputable section

/-- Generalized radial Schrödinger operator acting on `ρ(r)` with derivatives `ρ'(r)`, `ρ''(r)`
under the separation ansatz `ψ_a(r, θ, z) = r^(-a) ρ(r) exp(i l θ) exp(i p_z z / ℏ)` (Eq. 20). -/
def radialOpGen (hbar mu k m lam pz a : ℝ) (l : ℤ) (r rho rho' rho'' : ℝ) : ℝ :=
  -(hbar ^ 2 / (2 * mu)) *
    (rho'' + (1 - 2 * a) / r * rho' + (a ^ 2 - (l : ℝ) ^ 2) / r ^ 2 * rho) +
    (radialPotential mu k m lam pz r +
      hbar * (l : ℝ) * lam * k * m / (2 * mu) +
      pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho

/-- Definitional equation for `radialOpGen`. -/
theorem radialOpGen_def (hbar mu k m lam pz a : ℝ) (l : ℤ) (r rho rho' rho'' : ℝ) :
    radialOpGen hbar mu k m lam pz a l r rho rho' rho'' =
      -(hbar ^ 2 / (2 * mu)) *
        (rho'' + (1 - 2 * a) / r * rho' + (a ^ 2 - (l : ℝ) ^ 2) / r ^ 2 * rho) +
        (radialPotential mu k m lam pz r +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho := by
  simp only [radialOpGen]

/-- Action of the cylindrical 3D Schrödinger operator on the generalized separated mode
`ψ_a(r, θ, z) = r^(-a) ρ(r) exp(i l θ) exp(i p_z z / ℏ)` (Eq. 19). -/
def cylindricalSchrodingerActionGen (hbar mu k m lam pz a : ℝ) (l : ℤ)
    (rho rho' rho'' r theta z : ℝ) : ℂ :=
  let phase : ℂ :=
    exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ))
  let ra : ℂ := ((r ^ (-a) : ℝ) : ℂ)
  let psi : ℂ := ra * (rho : ℂ) * phase
  let dpsi_dr : ℂ :=
    (((-a * r ^ (-a - 1) * rho + r ^ (-a) * rho' : ℝ) : ℂ)) * phase
  let d2psi_dr2 : ℂ :=
    (((a * (a + 1) * r ^ (-a - 2) * rho - 2 * a * r ^ (-a - 1) * rho' +
      r ^ (-a) * rho'' : ℝ) : ℂ)) * phase
  let laplacian_psi : ℂ :=
    d2psi_dr2 + ((1 / r : ℝ) : ℂ) * dpsi_dr -
      (((l : ℝ) ^ 2 / r ^ 2 + pz ^ 2 / hbar ^ 2 : ℝ) : ℂ) * psi
  (-((hbar ^ 2 / (2 * mu) : ℝ) : ℂ)) * laplacian_psi +
    (((hbar * (l : ℝ) * lam * k * m / (2 * mu) + radialPotential mu k m lam pz r +
      k ^ 2 * m ^ 2 / 2 : ℝ) : ℂ)) * psi

/-- Specialization `a = 1 / 2` of `radialOpGen` recovers the standard radial operator `radialOp`
from Section 1. -/
theorem radialOpGen_half_eq (hbar mu k m lam pz : ℝ) (l : ℤ) (r rho rho' rho'' : ℝ) :
    radialOpGen hbar mu k m lam pz (1 / 2) l r rho rho' rho'' =
      radialOp hbar mu k m lam pz l r rho rho'' := by
  have h1 : radialOpGen hbar mu k m lam pz (1 / 2) l r rho rho' rho'' =
      -(hbar ^ 2 / (2 * mu)) *
        (rho'' + (1 - 2 * (1 / 2)) / r * rho' +
          ((1 / 2) ^ 2 - (l : ℝ) ^ 2) / r ^ 2 * rho) +
        (radialPotential mu k m lam pz r +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho := by
    simp only [radialOpGen]
  have h2 : radialOp hbar mu k m lam pz l r rho rho'' =
      -(hbar ^ 2 / (2 * mu)) * rho'' +
        (radialPotential mu k m lam pz r +
          (hbar ^ 2 / (2 * mu * r ^ 2)) * ((l : ℝ) ^ 2 - 1 / 4) +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho :=
    radialOp_def hbar mu k m lam pz l r rho rho''
  rw [h1, h2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Generalized cylindrical separation of variables** (Eqs. 19–20): for `r > 0`, `ℏ ≠ 0`, `μ ≠ 0`,
the 3D Schrödinger eigenvalue equation `H ψ_a = E ψ_a` for
`ψ_a(r, θ, z) = r^(-a) ρ(r) e^{i l θ} e^{i p_z z / ℏ}` is equivalent to the radial equation
`radialOpGen ... r ρ ρ' ρ'' = E ρ`. -/
theorem cylindrical_separation_gen_iff {hbar mu r : ℝ} (hhbar : hbar ≠ 0) (hmu : mu ≠ 0)
    (hr : 0 < r) (k m lam pz a E : ℝ) (l : ℤ) (rho rho' rho'' theta z : ℝ) :
    cylindricalSchrodingerActionGen hbar mu k m lam pz a l rho rho' rho'' r theta z =
      (E : ℂ) * (((r ^ (-a) : ℝ) : ℂ) * (rho : ℂ) *
        (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) ↔
    radialOpGen hbar mu k m lam pz a l r rho rho' rho'' = E * rho := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hpow1 : r ^ (-a - 1) = r ^ (-a) * r⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one]
  have hpow2 : r ^ (-a - 2) = r ^ (-a) * (r ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg hr.le 2, Real.rpow_two r]
  have hphase_ne : exp (I * (l : ℂ) * (theta : ℂ)) *
      exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have hra_ne : ((r ^ (-a) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hlhs :
      cylindricalSchrodingerActionGen hbar mu k m lam pz a l rho rho' rho'' r theta z =
        (((r ^ (-a) : ℝ) : ℂ) *
          (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) *
        ((radialOpGen hbar mu k m lam pz a l r rho rho' rho'' : ℝ) : ℂ) := by
    simp only [cylindricalSchrodingerActionGen, radialOpGen, hpow1, hpow2]
    push_cast
    field_simp [hhbar, hmu, hr_ne]
    ring
  rw [hlhs]
  have hrhs : (E : ℂ) * (((r ^ (-a) : ℝ) : ℂ) * (rho : ℂ) *
      (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) =
      (((r ^ (-a) : ℝ) : ℂ) *
        (exp (I * (l : ℂ) * (theta : ℂ)) * exp (I * (pz : ℂ) * (z : ℂ) / (hbar : ℂ)))) *
      ((E * rho : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrhs, mul_right_inj' (mul_ne_zero hra_ne hphase_ne), ofReal_inj]

/-- Centered finite-difference discretization of the generalized radial operator (Eqs. 21–22)
on the uniform grid `r_i = (i + 1) * delta` (`i : Fin Nr`) with Dirichlet boundary conditions
`ρ(-1) = 0` and `ρ(Nr) = 0`. -/
def radialFiniteDiffAction (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ)
    (rho : Fin Nr → ℝ) (i : Fin Nr) : ℝ :=
  let i1 : ℝ := (i.val : ℝ) + 1;
  let rhoNext : ℝ := if h : i.val + 1 < Nr then rho ⟨i.val + 1, h⟩ else 0;
  let rhoPrev : ℝ := if h : 0 < i.val then rho ⟨i.val - 1, by omega⟩ else 0;
  -(hbar ^ 2 / (2 * mu)) *
    ((rhoNext - 2 * rho i + rhoPrev) / delta ^ 2 +
      (1 - 2 * a) * (rhoNext - rhoPrev) / (2 * i1 * delta ^ 2)) +
    ((hbar ^ 2 / (2 * mu * i1 ^ 2 * delta ^ 2)) * ((l : ℝ) ^ 2 - a ^ 2) +
      alphaCoeff mu k m lam pz * i1 ^ 2 * delta ^ 2 +
      betaCoeff mu k lam * i1 ^ 4 * delta ^ 4 +
      hbar * (l : ℝ) * lam * k * m / (2 * mu) +
      pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2) * rho i

/-- The centered finite-difference action (Eq. 22) equals `radialOpGen` evaluated at
`r_i = (i + 1) * delta` with centered first and second differences (Eq. 21). -/
theorem radialFiniteDiffAction_eq_radialOpGen (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ)
    (rho : Fin Nr → ℝ) (i : Fin Nr) :
    radialFiniteDiffAction Nr hbar mu k m lam pz a delta l rho i =
      let i1 : ℝ := (i.val : ℝ) + 1;
      let rhoNext : ℝ := if h : i.val + 1 < Nr then rho ⟨i.val + 1, h⟩ else 0;
      let rhoPrev : ℝ := if h : 0 < i.val then rho ⟨i.val - 1, by omega⟩ else 0;
      radialOpGen hbar mu k m lam pz a l (i1 * delta) (rho i)
        ((rhoNext - rhoPrev) / (2 * delta))
        ((rhoNext - 2 * rho i + rhoPrev) / delta ^ 2) := by
  have hpot : ∀ r : ℝ,
      radialPotential mu k m lam pz r =
        alphaCoeff mu k m lam pz * r ^ 2 + betaCoeff mu k lam * r ^ 4 :=
    fun r ↦ radialPotential_def mu k m lam pz r
  simp only [radialFiniteDiffAction, radialOpGen, hpot, div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- The `Nr × Nr` discrete radial Hamiltonian matrix `H^r_{ij}` (Eq. 24) indexed by `i, j : Fin Nr`
with 1-based radial coordinate index `i_1 = (i.val : ℝ) + 1` and Dirichlet boundaries
`H^r_{1,0} = H^r_{Nr, Nr+1} = 0`. -/
def radialFiniteDiffMatrix (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ) :
    Matrix (Fin Nr) (Fin Nr) ℝ :=
  Matrix.of fun i j ↦
    let i1 : ℝ := (i.val : ℝ) + 1;
    if i = j then
      -(hbar ^ 2 / (2 * mu)) * (-(2 / delta ^ 2) + (a ^ 2 - (l : ℝ) ^ 2) / (i1 ^ 2 * delta ^ 2)) +
        alphaCoeff mu k m lam pz * i1 ^ 2 * delta ^ 2 +
        betaCoeff mu k lam * i1 ^ 4 * delta ^ 4 +
        hbar * (l : ℝ) * lam * k * m / (2 * mu) +
        pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2
    else if i.val + 1 = j.val then
      -(hbar ^ 2 / (2 * mu)) * (1 / delta ^ 2 + (1 - 2 * a) / (2 * i1 * delta ^ 2))
    else if j.val + 1 = i.val then
      -(hbar ^ 2 / (2 * mu)) * (1 / delta ^ 2 - (1 - 2 * a) / (2 * i1 * delta ^ 2))
    else
      0

/-- Entrywise evaluation of `radialFiniteDiffMatrix`. -/
@[simp]
theorem radialFiniteDiffMatrix_apply (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ)
    (i j : Fin Nr) :
    radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l i j =
      let i1 : ℝ := (i.val : ℝ) + 1;
      if i = j then
        -(hbar ^ 2 / (2 * mu)) * (-(2 / delta ^ 2) + (a ^ 2 - (l : ℝ) ^ 2) / (i1 ^ 2 * delta ^ 2)) +
          alphaCoeff mu k m lam pz * i1 ^ 2 * delta ^ 2 +
          betaCoeff mu k lam * i1 ^ 4 * delta ^ 4 +
          hbar * (l : ℝ) * lam * k * m / (2 * mu) +
          pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2
      else if i.val + 1 = j.val then
        -(hbar ^ 2 / (2 * mu)) * (1 / delta ^ 2 + (1 - 2 * a) / (2 * i1 * delta ^ 2))
      else if j.val + 1 = i.val then
        -(hbar ^ 2 / (2 * mu)) * (1 / delta ^ 2 - (1 - 2 * a) / (2 * i1 * delta ^ 2))
      else
        0 := by
  simp only [radialFiniteDiffMatrix, Matrix.of_apply]

/-- The discrete radial Hamiltonian matrix `radialFiniteDiffMatrix` is tridiagonal. -/
theorem radialFiniteDiffMatrix_isTridiagonal (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ) :
    (radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l).IsTridiagonal := by
  refine Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_
  change i.val + 1 < j.val ∨ j.val + 1 < i.val at hij
  simp only [radialFiniteDiffMatrix, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | omega | rfl

private lemma sum_tridiag_row {Nr : ℕ} (f : Fin Nr → ℝ) (i : Fin Nr)
    (hf : ∀ j : Fin Nr, j ≠ i → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → f j = 0) :
    ∑ j : Fin Nr, f j =
      f i + (if h : i.val + 1 < Nr then f ⟨i.val + 1, h⟩ else 0) +
        (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) := by
  have hi := i.isLt
  let sNext : Finset (Fin Nr) := if h : i.val + 1 < Nr then {⟨i.val + 1, h⟩} else ∅
  let sPrev : Finset (Fin Nr) := if h : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅
  have hdisj1 : Disjoint ({i} : Finset (Fin Nr)) sNext := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_singleton] at hx1
    subst hx1
    by_cases h1 : x.val + 1 < Nr
    · simp only [sNext, h1, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff] at hx2
      omega
    · simp [sNext, h1] at hx2
  have hdisj2 : Disjoint ({i} ∪ sNext) sPrev := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    by_cases h0 : 0 < i.val
    · simp only [sPrev, h0, ↓reduceDIte, Finset.mem_singleton] at hx2
      subst hx2
      rw [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hx1
      rcases hx1 with hEq | hMem
      · dsimp at hEq; omega
      · by_cases h1 : i.val + 1 < Nr
        · simp only [sNext, h1, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff] at hMem
          omega
        · simp [sNext, h1] at hMem
    · simp [sPrev, h0] at hx2
  have hsub : ∑ j ∈ {i} ∪ sNext ∪ sPrev, f j = ∑ j : Fin Nr, f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnotmem ↦ ?_
    have hj := j.isLt
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hnotmem
    push Not at hnotmem
    rcases hnotmem with ⟨⟨hne1, hnotNext⟩, hnotPrev⟩
    refine hf j (Fin.ne_of_val_ne hne1) ?_ ?_
    · intro h1
      apply hnotNext
      have hlt : i.val + 1 < Nr := by omega
      simp only [sNext, hlt, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]
      omega
    · intro h2
      apply hnotPrev
      have hpos : 0 < i.val := by omega
      simp only [sPrev, hpos, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]
      omega
  rw [← hsub, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hsNext : ∑ j ∈ sNext, f j = if h : i.val + 1 < Nr then f ⟨i.val + 1, h⟩ else 0 := by
    dsimp only [sNext]; split_ifs <;> simp
  have hsPrev : ∑ j ∈ sPrev, f j = if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    dsimp only [sPrev]; split_ifs <;> simp
  rw [hsNext, hsPrev]

/-- Matrix-vector multiplication by `radialFiniteDiffMatrix` reproduces the centered
finite-difference action `radialFiniteDiffAction` with Dirichlet boundary conditions (Eq. 22). -/
theorem radialFiniteDiffMatrix_mulVec (Nr : ℕ) (hbar mu k m lam pz a delta : ℝ) (l : ℤ)
    (rho : Fin Nr → ℝ) (i : Fin Nr) :
    (radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l).mulVec rho i =
      radialFiniteDiffAction Nr hbar mu k m lam pz a delta l rho i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_tridiag_row]
  · have hdiag : radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l i i =
        -(hbar ^ 2 / (2 * mu)) *
          (-(2 / delta ^ 2) + (a ^ 2 - (l : ℝ) ^ 2) / (((i.val : ℝ) + 1) ^ 2 * delta ^ 2)) +
        alphaCoeff mu k m lam pz * ((i.val : ℝ) + 1) ^ 2 * delta ^ 2 +
        betaCoeff mu k lam * ((i.val : ℝ) + 1) ^ 4 * delta ^ 4 +
        hbar * (l : ℝ) * lam * k * m / (2 * mu) +
        pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2 := by
      simp [radialFiniteDiffMatrix]
    have hnextTerm :
        (if h : i.val + 1 < Nr then
          radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l i ⟨i.val + 1, h⟩ *
            rho ⟨i.val + 1, h⟩ else 0) =
        -(hbar ^ 2 / (2 * mu)) *
          (1 / delta ^ 2 + (1 - 2 * a) / (2 * ((i.val : ℝ) + 1) * delta ^ 2)) *
          (if h : i.val + 1 < Nr then rho ⟨i.val + 1, h⟩ else 0) := by
      split_ifs with h
      · have hne : i ≠ ⟨i.val + 1, h⟩ := by simp [Fin.ext_iff]
        simp [radialFiniteDiffMatrix, hne]
      · ring
    have hprevTerm :
        (if h : 0 < i.val then
          radialFiniteDiffMatrix Nr hbar mu k m lam pz a delta l i ⟨i.val - 1, by omega⟩ *
            rho ⟨i.val - 1, by omega⟩ else 0) =
        -(hbar ^ 2 / (2 * mu)) *
          (1 / delta ^ 2 - (1 - 2 * a) / (2 * ((i.val : ℝ) + 1) * delta ^ 2)) *
          (if h : 0 < i.val then rho ⟨i.val - 1, by omega⟩ else 0) := by
      split_ifs with h
      · have hne : i ≠ ⟨i.val - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hne2 : ¬ (i.val + 1 = (⟨i.val - 1, by omega⟩ : Fin Nr).val) := by dsimp; omega
        have heq3 : (⟨i.val - 1, by omega⟩ : Fin Nr).val + 1 = i.val := by dsimp; omega
        simp [radialFiniteDiffMatrix, hne, hne2, heq3]
      · ring
    rw [hdiag, hnextTerm, hprevTerm]
    simp only [radialFiniteDiffAction, div_eq_mul_inv, mul_inv]
    ring
  · intro j hne1 hne2 hne3
    simp only [radialFiniteDiffMatrix, Matrix.of_apply, hne1.symm, hne2, hne3, ↓reduceIte,
      zero_mul]

/-- When `a = 1 / 2`, the discrete radial Hamiltonian matrix is symmetric (`Hᵀ = H`). -/
theorem radialFiniteDiffMatrix_half_transpose (Nr : ℕ) (hbar mu k m lam pz delta : ℝ) (l : ℤ) :
    (radialFiniteDiffMatrix Nr hbar mu k m lam pz (1 / 2) delta l)ᵀ =
      radialFiniteDiffMatrix Nr hbar mu k m lam pz (1 / 2) delta l := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.transpose_apply]
    have hij' : j ≠ i := Ne.symm hij
    simp only [radialFiniteDiffMatrix, Matrix.of_apply, hij, hij', ↓reduceIte,
      div_eq_mul_inv, mul_inv]
    split_ifs <;> first | omega | ring

/-- When `a = 1 / 2`, the real symmetric discrete radial Hamiltonian matrix is Hermitian. -/
theorem radialFiniteDiffMatrix_half_isHermitian (Nr : ℕ) (hbar mu k m lam pz delta : ℝ) (l : ℤ) :
    (radialFiniteDiffMatrix Nr hbar mu k m lam pz (1 / 2) delta l).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (radialFiniteDiffMatrix_half_transpose Nr hbar mu k m lam pz delta l)

/-- When `a = 1 / 2`, every nearest-neighbor off-diagonal entry (`|i - j| = 1`) of
`radialFiniteDiffMatrix` equals `-(hbar ^ 2 / (2 * mu * delta ^ 2))`. -/
theorem radialFiniteDiffMatrix_half_offdiag (Nr : ℕ) (hbar mu k m lam pz delta : ℝ) (l : ℤ)
    {i j : Fin Nr} (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    radialFiniteDiffMatrix Nr hbar mu k m lam pz (1 / 2) delta l i j =
      -(hbar ^ 2 / (2 * mu * delta ^ 2)) := by
  simp only [radialFiniteDiffMatrix, Matrix.of_apply]
  split_ifs <;> try omega
  all_goals simp only [div_eq_mul_inv, mul_inv]; ring

/-- Counterexample witnessing the missing `ℏ² / (2 μ)` prefactor in Eq. (23) (`Screwon-Spectrum.tex`
line 350): for `Nr = 2`, `a = 1`, `ℏ = 2`, `μ = 1`, `δ = 1`, the `(0, 1)` entry of
`radialFiniteDiffMatrix` (matching Eq. 24) equals `-1`, whereas omitting `ℏ² / (2 μ)` from the
second term yields `-2 + (1 - 2 * 1) / (2 * 1 * 1²) = -5 / 2 ≠ -1` (and `-2 - (-1 / 2) = -3 / 2
≠ -1` with the Eq. 24 sign). -/
theorem erratum_eq23_missing_prefactor_counterexample :
    radialFiniteDiffMatrix 2 2 1 1 1 1 1 1 1 0 ⟨0, by decide⟩ ⟨1, by decide⟩ = -1 ∧
    -(2 ^ 2 / (2 * 1 * 1 ^ 2 : ℝ)) + (1 - 2 * 1) / (2 * 1 * 1 ^ 2) ≠
      radialFiniteDiffMatrix 2 2 1 1 1 1 1 1 1 0 ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  simp only [radialFiniteDiffMatrix_apply]
  norm_num

end

end Papers.arxiv_2312_13122

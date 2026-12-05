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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2312_13122.Model
public import Papers.arxiv_2312_13122.VariationalPerturbation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak-Coupling Degeneracy, Cumulative Staircase, and Semiclassical Polar Sectors

Formalizes Sections 5.0 and 5.1 (`s:energy-level-statistics`, `s:semiclass-density-states`,
Eqs. 26–34) of Krishnaswami and Vishnu (`arXiv:2312.13122v1`):
1. Exact $(2n + |l| + 1)$-fold degeneracy of the $\lambda = 0$ radial spectrum and the
   $(E - 1)$-fold degeneracy for unit parameters $\hbar = m = \mu = k = p_z = 1$ (Eq. 26).
2. Cumulative energy level staircase function $n(E) = \sum_{i=1}^N \theta(E - E_i)$, its
   monotonicity, and exact evaluation at nondegenerate levels and degenerate blocks (Eqs. 27, 34).
3. Canonical polar transformation $(r, \theta, p_r, p_\theta) \mapsto (x, y, p_x, p_y)$, partial
   derivatives, unit Jacobian determinant, and equivalence of Cartesian and polar 2D
   Rajeev–Ranken Hamiltonians (Eqs. 28–29).
4. Quadratic angular-momentum roots $p_\theta^\pm(r, p_r; E)$ solving $H_{\mathrm{polar}} = E$
   and the degree-8 turning-point polynomial in $r$ (quartic in $r^2$) at radial extrema with
   $p_r = 0$ (Eqs. 32–33).

## Source correspondence
- `Screwon-Spectrum.tex` (`s:energy-level-statistics`,
  `s:semiclass-density-states`, lines 382–511, Eqs. 26–34).

## Formalization notes
- None in Sections 5.0–5.1.
-/

namespace Papers.arxiv_2312_13122

open scoped Matrix

public noncomputable section

/-! ### 1. Weak-coupling (`λ = 0`) energy levels and degeneracy count -/

/-- For unit parameters $\hbar = m = \mu = k = p_z = 1$, $E_{n,l} = 2n + |l| + 2$ (Eq. 26). -/
theorem weakCouplingEnergy_unit (n : ℕ) (l : ℤ) :
    weakCouplingEnergy 1 1 1 1 1 n l = ((2 * n + l.natAbs + 2 : ℕ) : ℝ) := by
  have hl : (|(l : ℝ)| : ℝ) = (l.natAbs : ℝ) := by
    rw [← Int.cast_abs]
    rcases Int.natAbs_eq l with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [weakCouplingEnergy_def, hl]
  simp only [abs_one, Real.sqrt_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Quantum number pairs $(n, l) \in \mathbb{N} \times \mathbb{Z}$ with $2n + |l| = M$
(lines 390–402). -/
def weakCouplingLevelPairs (M : ℕ) : Finset (ℕ × ℤ) :=
  ((Finset.range (M + 1)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
    (fun p ↦ 2 * p.1 + p.2.natAbs = M)

private lemma mem_weakCouplingLevelPairs_iff {M : ℕ} {p : ℕ × ℤ} :
    p ∈ weakCouplingLevelPairs M ↔ 2 * p.1 + p.2.natAbs = M := by
  simp only [weakCouplingLevelPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_, ?_⟩, h⟩⟩ <;> omega

private lemma weakCouplingLevelPairs_zero : weakCouplingLevelPairs 0 = {(0, 0)} := by
  ext ⟨n, l⟩
  simp only [mem_weakCouplingLevelPairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma weakCouplingLevelPairs_one : weakCouplingLevelPairs 1 = {(0, 1), (0, -1)} := by
  ext ⟨n, l⟩
  simp only [mem_weakCouplingLevelPairs_iff, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  omega

private def shiftN : ℕ × ℤ ↪ ℕ × ℤ :=
  ⟨fun p ↦ (p.1 + 1, p.2), fun _ _ h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2⟩

@[simp]
private lemma shiftN_apply (p : ℕ × ℤ) : shiftN p = (p.1 + 1, p.2) := rfl

private lemma weakCouplingLevelPairs_add_two (M : ℕ) :
    weakCouplingLevelPairs (M + 2) =
      insert (0, ((M + 2 : ℕ) : ℤ)) (insert (0, -((M + 2 : ℕ) : ℤ))
        ((weakCouplingLevelPairs M).map shiftN)) := by
  ext ⟨n, l⟩
  simp only [mem_weakCouplingLevelPairs_iff, Finset.mem_insert, Finset.mem_map,
    Prod.exists, shiftN_apply, Prod.mk.injEq]
  constructor
  · intro h
    rcases n with _ | n
    · have habs : l.natAbs = M + 2 := by omega
      rcases Int.natAbs_eq l with hl | hl
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega⟩
    · right; right; exact ⟨n, l, by omega, by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n', l', h', rfl, rfl⟩) <;> omega

/-- Exact multiplet degeneracy: $\#\{(n, l) \in \mathbb{N} \times \mathbb{Z} \mid
2n + |l| = M\} = M + 1$ (line 402). -/
theorem card_weakCouplingLevelPairs (M : ℕ) :
    (weakCouplingLevelPairs M).card = M + 1 := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    rcases M with _ | _ | M
    · simp [weakCouplingLevelPairs_zero]
    · simp [weakCouplingLevelPairs_one]
    · rw [weakCouplingLevelPairs_add_two]
      have h1 : (0, ((M + 2 : ℕ) : ℤ)) ∉
          insert (0, -((M + 2 : ℕ) : ℤ)) ((weakCouplingLevelPairs M).map shiftN) := by
        simp only [Finset.mem_insert, Finset.mem_map, Prod.exists, shiftN_apply, Prod.mk.injEq]
        omega
      have h2 : (0, -((M + 2 : ℕ) : ℤ)) ∉ (weakCouplingLevelPairs M).map shiftN := by
        simp only [Finset.mem_map, Prod.exists, shiftN_apply, Prod.mk.injEq]
        omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_map,
        ih M (by omega)]

/-- At unit parameters $\hbar = m = \mu = k = p_z = 1$, the energy level $E \ge 2$ has
exact degeneracy $E - 1$ (lines 394–402). -/
theorem unit_param_degeneracy {E : ℕ} (hE : 2 ≤ E) :
    ((weakCouplingLevelPairs (E - 2)).filter fun p ↦ 2 * p.1 + p.2.natAbs + 2 = E).card =
      E - 1 := by
  have hfilt : ((weakCouplingLevelPairs (E - 2)).filter
      fun p ↦ 2 * p.1 + p.2.natAbs + 2 = E) = weakCouplingLevelPairs (E - 2) := by
    ext p
    simp only [Finset.mem_filter, mem_weakCouplingLevelPairs_iff]
    omega
  rw [hfilt, card_weakCouplingLevelPairs]
  omega

/-! ### 2. Cumulative energy level staircase function -/

/-- Cumulative energy level distribution $n(E) = \sum_{i=1}^N \theta(E - E_i)$ counting
levels with $E_i \le E$ (Eqs. 27, 34). -/
def levelStaircase {N : ℕ} (levels : Fin N → ℝ) (E : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ levels i ≤ E).card

/-- The cumulative level staircase function $E \mapsto n(E)$ is monotone nondecreasing. -/
theorem levelStaircase_mono {N : ℕ} (levels : Fin N → ℝ) :
    Monotone (levelStaircase levels) := by
  intro E₁ E₂ hE
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hE

/-- For strictly increasing levels $E_0 < E_1 < \dots < E_{N-1}$, $n(E_j) = j + 1$
(line 509). -/
theorem levelStaircase_strictMono_apply {N : ℕ} {levels : Fin N → ℝ}
    (hlevels : StrictMono levels) (j : Fin N) :
    levelStaircase levels (levels j) = j.val + 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ levels i ≤ levels j) = Finset.Iic j := by
    ext i; simp [hlevels.le_iff_le]
  simp [levelStaircase, hfilt, Fin.card_Iic]

/-- For nondecreasing levels with a degenerate block ending at $m \le N$ ($E_i = E_j$ for
$j \le i < m$ and $E_j < E_k$ for $m \le k$), $n(E_j) = m$ (lines 509–510). -/
theorem levelStaircase_sorted_block {N m : ℕ} (hm : m ≤ N) {levels : Fin N → ℝ}
    (hmono : Monotone levels) {j : Fin N}
    (hblock : ∀ i : Fin N, j ≤ i → i.val < m → levels i = levels j)
    (hpost : ∀ k : Fin N, m ≤ k.val → levels j < levels k) :
    levelStaircase levels (levels j) = m := by
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ levels i ≤ levels j) =
      Finset.univ.filter fun i : Fin N ↦ i.val < m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hle ↦ by_contra fun hnot ↦ not_lt_of_ge hle (hpost i (Nat.not_lt.mp hnot)), ?_⟩
    intro him
    rcases le_total i j with hij | hji
    · exact hmono hij
    · exact le_of_eq (hblock i hji him)
  have himg : (Finset.univ.filter fun i : Fin N ↦ i.val < m).image Fin.val = Finset.range m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, him, hx⟩ ↦ hx ▸ him, fun hxm ↦ ⟨⟨x, lt_of_lt_of_le hxm hm⟩, hxm, rfl⟩⟩
  rw [levelStaircase, hfilt, ← Finset.card_image_of_injective _ Fin.val_injective, himg,
    Finset.card_range]

/-! ### 3. Canonical polar transformation and 2D polar Hamiltonian -/

/-- Canonical transformation $(r, \theta, p_r, p_\theta) \mapsto (x, y, p_x, p_y)$ from polar
to Cartesian phase-space coordinates (Eq. 28, line 441). -/
def polarToCartesian (r theta pr ptheta : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (r * Real.cos theta, r * Real.sin theta,
   pr * Real.cos theta - (ptheta / r) * Real.sin theta,
   pr * Real.sin theta + (ptheta / r) * Real.cos theta)

/-- Radial distance squared $x^2 + y^2 = r^2$ under `polarToCartesian`. -/
theorem polarToCartesian_radius_sq (r theta pr ptheta : ℝ) :
    let c := polarToCartesian r theta pr ptheta
    c.1 ^ 2 + c.2.1 ^ 2 = r ^ 2 := by
  dsimp only [polarToCartesian]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq theta

/-- Radial momentum $(x p_x + y p_y) / r = p_r$ for $r \ne 0$ (line 441). -/
theorem polarToCartesian_radial_mom {r : ℝ} (hr : r ≠ 0) (theta pr ptheta : ℝ) :
    let c := polarToCartesian r theta pr ptheta
    (c.1 * c.2.2.1 + c.2.1 * c.2.2.2) / r = pr := by
  dsimp only [polarToCartesian]
  field_simp [hr]
  linear_combination r * pr * Real.sin_sq_add_cos_sq theta

/-- Angular momentum $x p_y - y p_x = p_\theta$ for $r \ne 0$ (line 441). -/
theorem polarToCartesian_ang_mom {r : ℝ} (hr : r ≠ 0) (theta pr ptheta : ℝ) :
    let c := polarToCartesian r theta pr ptheta
    c.1 * c.2.2.2 - c.2.1 * c.2.2.1 = ptheta := by
  dsimp only [polarToCartesian]
  field_simp [hr]
  linear_combination ptheta * Real.sin_sq_add_cos_sq theta

/-- The $4 \times 4$ Jacobian matrix $\partial(x, y, p_x, p_y) / \partial(r, \theta, p_r, p_\theta)$
of `polarToCartesian` (Eq. 28). -/
def polarJacobian (r theta pr ptheta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos theta, -r * Real.sin theta, 0, 0;
     Real.sin theta, r * Real.cos theta, 0, 0;
     (ptheta / r ^ 2) * Real.sin theta, -pr * Real.sin theta - (ptheta / r) * Real.cos theta,
       Real.cos theta, -Real.sin theta / r;
     -(ptheta / r ^ 2) * Real.cos theta, pr * Real.cos theta - (ptheta / r) * Real.sin theta,
       Real.sin theta, Real.cos theta / r]

/-- Partial derivative of `polarToCartesian` with respect to $r$ at $r \ne 0$. -/
theorem hasDerivAt_polarToCartesian_r {r : ℝ} (hr : r ≠ 0) (theta pr ptheta : ℝ) :
    HasDerivAt (fun s ↦ polarToCartesian s theta pr ptheta)
      (polarJacobian r theta pr ptheta 0 0, polarJacobian r theta pr ptheta 1 0,
       polarJacobian r theta pr ptheta 2 0, polarJacobian r theta pr ptheta 3 0) r := by
  have hx : HasDerivAt (fun s ↦ s * Real.cos theta) (Real.cos theta) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos theta)
  have hy : HasDerivAt (fun s ↦ s * Real.sin theta) (Real.sin theta) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin theta)
  have hinv : HasDerivAt (fun s ↦ ptheta / s) (-(ptheta / r ^ 2)) r := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hr).const_mul ptheta
  have hpx : HasDerivAt (fun s ↦ pr * Real.cos theta - (ptheta / s) * Real.sin theta)
      ((ptheta / r ^ 2) * Real.sin theta) r := by
    simpa using (hasDerivAt_const r (pr * Real.cos theta)).fun_sub
      (hinv.mul_const (Real.sin theta))
  have hpy : HasDerivAt (fun s ↦ pr * Real.sin theta + (ptheta / s) * Real.cos theta)
      (-(ptheta / r ^ 2) * Real.cos theta) r := by
    simpa using (hasDerivAt_const r (pr * Real.sin theta)).fun_add
      (hinv.mul_const (Real.cos theta))
  simpa [polarToCartesian, polarJacobian] using
    HasDerivAt.prodMk hx (HasDerivAt.prodMk hy (HasDerivAt.prodMk hpx hpy))

/-- Partial derivative of `polarToCartesian` with respect to $\theta$. -/
theorem hasDerivAt_polarToCartesian_theta (r theta pr ptheta : ℝ) :
    HasDerivAt (fun s ↦ polarToCartesian r s pr ptheta)
      (polarJacobian r theta pr ptheta 0 1, polarJacobian r theta pr ptheta 1 1,
       polarJacobian r theta pr ptheta 2 1, polarJacobian r theta pr ptheta 3 1) theta := by
  have hcos := Real.hasDerivAt_cos theta
  have hsin := Real.hasDerivAt_sin theta
  have hx : HasDerivAt (fun s ↦ r * Real.cos s) (-r * Real.sin theta) theta := by
    simpa [neg_mul] using hcos.const_mul r
  have hy : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos theta) theta := by
    simpa using hsin.const_mul r
  have hpx : HasDerivAt (fun s ↦ pr * Real.cos s - (ptheta / r) * Real.sin s)
      (-pr * Real.sin theta - (ptheta / r) * Real.cos theta) theta := by
    simpa [neg_mul] using (hcos.const_mul pr).fun_sub (hsin.const_mul (ptheta / r))
  have hpy : HasDerivAt (fun s ↦ pr * Real.sin s + (ptheta / r) * Real.cos s)
      (pr * Real.cos theta - (ptheta / r) * Real.sin theta) theta := by
    simpa [sub_eq_add_neg] using (hsin.const_mul pr).fun_add (hcos.const_mul (ptheta / r))
  simpa [polarToCartesian, polarJacobian] using
    HasDerivAt.prodMk hx (HasDerivAt.prodMk hy (HasDerivAt.prodMk hpx hpy))

/-- Partial derivative of `polarToCartesian` with respect to $p_r$. -/
theorem hasDerivAt_polarToCartesian_pr (r theta pr ptheta : ℝ) :
    HasDerivAt (fun s ↦ polarToCartesian r theta s ptheta)
      (polarJacobian r theta pr ptheta 0 2, polarJacobian r theta pr ptheta 1 2,
       polarJacobian r theta pr ptheta 2 2, polarJacobian r theta pr ptheta 3 2) pr := by
  have hpx : HasDerivAt (fun s ↦ s * Real.cos theta - (ptheta / r) * Real.sin theta)
      (Real.cos theta) pr := by
    simpa using ((hasDerivAt_id pr).mul_const (Real.cos theta)).sub_const
      ((ptheta / r) * Real.sin theta)
  have hpy : HasDerivAt (fun s ↦ s * Real.sin theta + (ptheta / r) * Real.cos theta)
      (Real.sin theta) pr := by
    simpa using ((hasDerivAt_id pr).mul_const (Real.sin theta)).add_const
      ((ptheta / r) * Real.cos theta)
  simpa [polarToCartesian, polarJacobian] using
    HasDerivAt.prodMk (hasDerivAt_const pr (r * Real.cos theta))
      (HasDerivAt.prodMk (hasDerivAt_const pr (r * Real.sin theta)) (HasDerivAt.prodMk hpx hpy))

/-- Partial derivative of `polarToCartesian` with respect to $p_\theta$. -/
theorem hasDerivAt_polarToCartesian_ptheta (r theta pr ptheta : ℝ) :
    HasDerivAt (fun s ↦ polarToCartesian r theta pr s)
      (polarJacobian r theta pr ptheta 0 3, polarJacobian r theta pr ptheta 1 3,
       polarJacobian r theta pr ptheta 2 3, polarJacobian r theta pr ptheta 3 3) ptheta := by
  have hdiv : HasDerivAt (fun s ↦ s / r) (1 / r) ptheta := by
    simpa using (hasDerivAt_id ptheta).div_const r
  have hpx : HasDerivAt (fun s ↦ pr * Real.cos theta - (s / r) * Real.sin theta)
      (-Real.sin theta / r) ptheta := by
    convert (hasDerivAt_const ptheta (pr * Real.cos theta)).fun_sub
      (hdiv.mul_const (Real.sin theta)) using 1; ring
  have hpy : HasDerivAt (fun s ↦ pr * Real.sin theta + (s / r) * Real.cos theta)
      (Real.cos theta / r) ptheta := by
    convert (hasDerivAt_const ptheta (pr * Real.sin theta)).fun_add
      (hdiv.mul_const (Real.cos theta)) using 1; ring
  simpa [polarToCartesian, polarJacobian] using
    HasDerivAt.prodMk (hasDerivAt_const ptheta (r * Real.cos theta))
      (HasDerivAt.prodMk (hasDerivAt_const ptheta (r * Real.sin theta))
        (HasDerivAt.prodMk hpx hpy))

/-- **Canonical polar transformation**: the Jacobian determinant of
$(r, \theta, p_r, p_\theta) \mapsto (x, y, p_x, p_y)$ equals $1$ for $r \ne 0$ (Eq. 28). -/
theorem det_polarJacobian_eq_one {r : ℝ} (hr : r ≠ 0) (theta pr ptheta : ℝ) :
    (polarJacobian r theta pr ptheta).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero, Fin.sum_univ_three,
    polarJacobian, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def]
  norm_num
  field_simp [hr]
  linear_combination (Real.sin theta ^ 2 + Real.cos theta ^ 2 + 1) * Real.sin_sq_add_cos_sq theta

/-- Classical 2D Rajeev–Ranken Hamiltonian in polar coordinates $(r, \theta, p_r, p_\theta)$
at fixed axial momentum $p_z$ (Eq. 29). -/
def rrHamiltonianPolar (mu k m lam pz r pr ptheta : ℝ) : ℝ :=
  pr ^ 2 / (2 * mu) + ptheta ^ 2 / (2 * mu * r ^ 2) +
    alphaCoeff mu k m lam pz * r ^ 2 + betaCoeff mu k lam * r ^ 4 +
    lam * k * m * ptheta / (2 * mu) + pz ^ 2 / (2 * mu) + k ^ 2 * m ^ 2 / 2

/-- **Polar-Cartesian Hamiltonian equivalence** (Eq. 29): substituting
$(x, y, p_x, p_y) = \mathrm{polarToCartesian}(r, \theta, p_r, p_\theta)$ with $r \ne 0$
identifies `rrHamiltonianCartesian` with `rrHamiltonianPolar`. -/
theorem rrHamiltonianCartesian_polar {r : ℝ} (hr : r ≠ 0)
    (mu k m lam pz theta pr ptheta : ℝ) :
    let c := polarToCartesian r theta pr ptheta
    rrHamiltonianCartesian mu k m lam c.1 c.2.1 c.2.2.1 c.2.2.2 pz =
      rrHamiltonianPolar mu k m lam pz r pr ptheta := by
  dsimp only [polarToCartesian, rrHamiltonianPolar]
  rw [rrHamiltonianCartesian_def, alphaCoeff_def, betaCoeff_def]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hsc := Real.sin_sq_add_cos_sq theta
  have hxy : (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * hsc
  have hmom : (pr * Real.cos theta - ptheta / r * Real.sin theta) ^ 2 +
      (pr * Real.sin theta + ptheta / r * Real.cos theta) ^ 2 =
      pr ^ 2 + ptheta ^ 2 / r ^ 2 := by
    linear_combination (pr ^ 2 + (ptheta / r) ^ 2) * hsc
  have hang : (r * Real.cos theta) * (pr * Real.sin theta + ptheta / r * Real.cos theta) -
      (r * Real.sin theta) * (pr * Real.cos theta - ptheta / r * Real.sin theta) = ptheta := by
    field_simp [hr]; linear_combination ptheta * hsc
  rw [hxy, hmom, hang]
  field_simp [hr2]
  ring

/-! ### 4. Quadratic angular-momentum roots and turning-point quartic in `r²` -/

/-- Discriminant inside the radical of $p_\theta^\pm(r, p_r; E)$ (Eq. 32). -/
def polarDiscriminant (mu k m lam pz r pr E : ℝ) : ℝ :=
  -4 * pr ^ 2 - (lam * k * r ^ 2 - 2 * pz) ^ 2 + 8 * E * mu - 4 * k ^ 2 * mu * (m ^ 2 + r ^ 2)

/-- Upper angular-momentum branch $p_\theta^+(r, p_r; E)$ solving $H = E$ (Eq. 32). -/
def pthetaPlus (mu k m lam pz r pr E : ℝ) : ℝ :=
  (r / 2) * (-k * m * lam * r + Real.sqrt (polarDiscriminant mu k m lam pz r pr E))

/-- Lower angular-momentum branch $p_\theta^-(r, p_r; E)$ solving $H = E$ (Eq. 32). -/
def pthetaMinus (mu k m lam pz r pr E : ℝ) : ℝ :=
  (r / 2) * (-k * m * lam * r - Real.sqrt (polarDiscriminant mu k m lam pz r pr E))

/-- **Quadratic angular-momentum roots** (Eq. 32): for $\mu > 0$ and $r > 0$,
$H_{\mathrm{polar}}(r, p_r, p_\theta) = E$ holds iff the discriminant is nonnegative and
$p_\theta \in \{p_\theta^+, p_\theta^-\}$. -/
theorem rrHamiltonianPolar_eq_iff_ptheta {mu r : ℝ} (hmu : 0 < mu) (hr : 0 < r)
    (k m lam pz pr ptheta E : ℝ) :
    rrHamiltonianPolar mu k m lam pz r pr ptheta = E ↔
      0 ≤ polarDiscriminant mu k m lam pz r pr E ∧
        (ptheta = pthetaPlus mu k m lam pz r pr E ∨
         ptheta = pthetaMinus mu k m lam pz r pr E) := by
  have hden : 2 * mu * r ^ 2 ≠ 0 := by positivity
  have hquad : 2 * mu * r ^ 2 * (rrHamiltonianPolar mu k m lam pz r pr ptheta - E) =
      (ptheta + k * m * lam * r ^ 2 / 2) ^ 2 -
        (r / 2) ^ 2 * polarDiscriminant mu k m lam pz r pr E := by
    simp only [rrHamiltonianPolar, alphaCoeff_apply, betaCoeff_apply, polarDiscriminant]
    field_simp [hden]; ring
  have hr2_pos : 0 < (r / 2) ^ 2 := by positivity
  constructor
  · intro hE
    have h0 : (ptheta + k * m * lam * r ^ 2 / 2) ^ 2 =
        (r / 2) ^ 2 * polarDiscriminant mu k m lam pz r pr E := by
      have := hquad; rw [hE, sub_self, mul_zero] at this; linarith
    have hD_nonneg : 0 ≤ polarDiscriminant mu k m lam pz r pr E := by
      nlinarith [sq_nonneg (ptheta + k * m * lam * r ^ 2 / 2)]
    refine ⟨hD_nonneg, ?_⟩
    have hsq : (ptheta + k * m * lam * r ^ 2 / 2) ^ 2 =
        ((r / 2) * Real.sqrt (polarDiscriminant mu k m lam pz r pr E)) ^ 2 := by
      rw [h0, mul_pow, Real.sq_sqrt hD_nonneg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; simp only [pthetaPlus]; linarith
    · right; simp only [pthetaMinus]; linarith
  · rintro ⟨hD_nonneg, hbranch⟩
    have hsq := Real.sq_sqrt hD_nonneg
    have h0 : (ptheta + k * m * lam * r ^ 2 / 2) ^ 2 -
        (r / 2) ^ 2 * polarDiscriminant mu k m lam pz r pr E = 0 := by
      rcases hbranch with rfl | rfl
      · simp only [pthetaPlus]
        have halg : (r / 2 * (-k * m * lam * r +
            Real.sqrt (polarDiscriminant mu k m lam pz r pr E)) + k * m * lam * r ^ 2 / 2) ^ 2 =
            (r / 2) ^ 2 * Real.sqrt (polarDiscriminant mu k m lam pz r pr E) ^ 2 := by ring
        rw [halg, hsq, sub_self]
      · simp only [pthetaMinus]
        have halg : (r / 2 * (-k * m * lam * r -
            Real.sqrt (polarDiscriminant mu k m lam pz r pr E)) + k * m * lam * r ^ 2 / 2) ^ 2 =
            (r / 2) ^ 2 * Real.sqrt (polarDiscriminant mu k m lam pz r pr E) ^ 2 := by ring
        rw [halg, hsq, sub_self]
    rw [← hquad, mul_eq_zero, or_iff_right hden] at h0
    linarith

/-- Degree-8 polynomial in $r$ (quartic in $r^2$) whose roots determine the radial turning
points of $p_\theta^\pm(r, 0; E)$ (Eq. 33, lines 462–468). -/
def turningPointPoly (k m lam mu pz E r : ℝ) : ℝ :=
  9 * k ^ 4 * lam ^ 4 * r ^ 8 -
    4 * k ^ 3 * lam ^ 2 * (12 * lam * pz - k * lam ^ 2 * m ^ 2 - 12 * k * mu) * r ^ 6 -
    8 * k ^ 2 * (6 * E * lam ^ 2 * mu - 11 * lam ^ 2 * pz ^ 2 +
      2 * k * pz * lam * (m ^ 2 * lam ^ 2 + 8 * mu) -
      k ^ 2 * mu * (5 * m ^ 2 * lam ^ 2 + 8 * mu)) * r ^ 4 +
    16 * k * (k * m ^ 2 * lam ^ 2 + 4 * k * mu - 4 * pz * lam) *
      (pz ^ 2 - 2 * E * mu + k ^ 2 * m ^ 2 * mu) * r ^ 2 +
    16 * (pz ^ 2 - 2 * E * mu + k ^ 2 * m ^ 2 * mu) ^ 2

/-- **Radial turning-point polynomial** (Eq. 33): whenever $D(r) > 0$ at $p_r = 0$ and the
radial derivative $\frac{d}{dr}(-k m \lambda r^2 \pm r \sqrt{D(r)})$ vanishes at $r$,
`turningPointPoly` vanishes at $r$. -/
theorem turningPointPoly_eq_zero_of_extremum {k m lam mu pz E r : ℝ}
    (hD : 0 < -(lam * k * r ^ 2 - 2 * pz) ^ 2 + 8 * E * mu -
      4 * k ^ 2 * mu * (m ^ 2 + r ^ 2))
    (hext :
      HasDerivAt (fun x ↦ -k * m * lam * x ^ 2 +
        x * Real.sqrt (-(lam * k * x ^ 2 - 2 * pz) ^ 2 + 8 * E * mu -
          4 * k ^ 2 * mu * (m ^ 2 + x ^ 2))) 0 r ∨
      HasDerivAt (fun x ↦ -k * m * lam * x ^ 2 -
        x * Real.sqrt (-(lam * k * x ^ 2 - 2 * pz) ^ 2 + 8 * E * mu -
          4 * k ^ 2 * mu * (m ^ 2 + x ^ 2))) 0 r) :
    turningPointPoly k m lam mu pz E r = 0 := by
  let D : ℝ → ℝ := fun x ↦
    -(lam * k * x ^ 2 - 2 * pz) ^ 2 + 8 * E * mu - 4 * k ^ 2 * mu * (m ^ 2 + x ^ 2)
  let D' : ℝ :=
    -2 * (lam * k * r ^ 2 - 2 * pz) * (lam * k * (2 * r)) - 4 * k ^ 2 * mu * (2 * r)
  have hD_deriv : HasDerivAt D D' r := by
    have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h1 : HasDerivAt (fun x ↦ lam * k * x ^ 2 - 2 * pz) (lam * k * (2 * r)) r := by
      simpa using (hx2.const_mul (lam * k)).sub_const (2 * pz)
    have h2 : HasDerivAt (fun x ↦ -((lam * k * x ^ 2 - 2 * pz) ^ 2))
        (-2 * (lam * k * r ^ 2 - 2 * pz) * (lam * k * (2 * r))) r := by
      convert (h1.pow 2).neg using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have h3 : HasDerivAt (fun x ↦ 4 * k ^ 2 * mu * (m ^ 2 + x ^ 2))
        (4 * k ^ 2 * mu * (2 * r)) r := by
      simpa using ((hx2.const_add (m ^ 2)).const_mul (4 * k ^ 2 * mu))
    simpa [D, D', sub_eq_add_neg] using (h2.add_const (8 * E * mu)).fun_sub h3
  have hterm1 : HasDerivAt (fun x ↦ -k * m * lam * x ^ 2) (-2 * k * m * lam * r) r := by
    convert (hasDerivAt_pow 2 r).const_mul (-k * m * lam) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hterm2 : HasDerivAt (fun x ↦ x * Real.sqrt (D x))
      (Real.sqrt (D r) + r * (D' / (2 * Real.sqrt (D r)))) r := by
    simpa using (hasDerivAt_id r).fun_mul (hD_deriv.sqrt hD.ne')
  have hsqrt_ne : Real.sqrt (D r) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h2 : 2 * Real.sqrt (D r) * (Real.sqrt (D r) + r * (D' / (2 * Real.sqrt (D r)))) =
      2 * D r + r * D' := by
    field_simp [hsqrt_ne]; linear_combination 2 * Real.sq_sqrt (le_of_lt hD)
  have hsq_eq : (2 * D r + r * D') ^ 2 = 16 * k ^ 2 * m ^ 2 * lam ^ 2 * r ^ 2 * D r := by
    rcases hext with hplus | hminus
    · have hval := (hterm1.fun_add hterm2).unique hplus
      have h1 : 2 * Real.sqrt (D r) * (-2 * k * m * lam * r +
          (Real.sqrt (D r) + r * (D' / (2 * Real.sqrt (D r))))) = 0 := by rw [hval, mul_zero]
      have hlin : 2 * D r + r * D' = 4 * k * m * lam * r * Real.sqrt (D r) := by linarith
      rw [hlin]; linear_combination (4 * k * m * lam * r) ^ 2 * Real.sq_sqrt (le_of_lt hD)
    · have hval := (hterm1.fun_sub hterm2).unique hminus
      have h1 : 2 * Real.sqrt (D r) * (-2 * k * m * lam * r -
          (Real.sqrt (D r) + r * (D' / (2 * Real.sqrt (D r))))) = 0 := by rw [hval, mul_zero]
      have hlin : 2 * D r + r * D' = -(4 * k * m * lam * r * Real.sqrt (D r)) := by linarith
      rw [hlin]; linear_combination (4 * k * m * lam * r) ^ 2 * Real.sq_sqrt (le_of_lt hD)
  have hpoly : 4 * turningPointPoly k m lam mu pz E r =
      (2 * D r + r * D') ^ 2 - 16 * k ^ 2 * m ^ 2 * lam ^ 2 * r ^ 2 * D r := by
    dsimp only [turningPointPoly, D, D']; ring
  linarith

/-- Sign reflection invariance of the classical 2D polar Hamiltonian after subtracting the
rotational shift: `rrHamiltonianPolar μ k m λ p_z r p_r (-p_θ) - (-λ k m p_θ / (2 μ)) =
rrHamiltonianPolar μ k m λ p_z r p_r p_θ - (λ k m p_θ / (2 μ))` (line 493), showing that
`E - E_0(p_θ)` and `n(E; p_θ)` depend on `p_θ` only through `|p_θ|`. -/
theorem rrHamiltonianPolar_sub_rotational_neg_ptheta (mu k m lam pz r pr ptheta : ℝ) :
    rrHamiltonianPolar mu k m lam pz r pr (-ptheta) - lam * k * m * (-ptheta) / (2 * mu) =
      rrHamiltonianPolar mu k m lam pz r pr ptheta - lam * k * m * ptheta / (2 * mu) := by
  simp only [rrHamiltonianPolar]
  ring

/-- Shifted energy threshold invariance for fixed-`p_θ` semiclassical states: for any `ΔE`,
`rrHamiltonianPolar ... p_θ ≤ (lam * k * m * p_θ / (2 * μ)) + ΔE` depends only on `|p_θ|`,
matching Eq. (31) and line 493 (`ζ(p_θ)` depends only on `|p_θ|`). -/
theorem rrHamiltonianPolar_shifted_le_iff_neg_ptheta (mu k m lam pz r pr ptheta dE : ℝ) :
    rrHamiltonianPolar mu k m lam pz r pr (-ptheta) - lam * k * m * (-ptheta) / (2 * mu) ≤ dE ↔
      rrHamiltonianPolar mu k m lam pz r pr ptheta - lam * k * m * ptheta / (2 * mu) ≤ dE := by
  rw [rrHamiltonianPolar_sub_rotational_neg_ptheta]

end

end Papers.arxiv_2312_13122

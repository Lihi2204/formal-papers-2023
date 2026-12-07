module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Dudt, Alan G. Goodman, Rory
   Conlin, Dario Panici, Egemen Kolemen, "Magnetic Fields with General Omnigenity",
   arXiv:2305.08026 (v3), https://arxiv.org/abs/2305.08026, DOI:
   https://doi.org/10.1017/S0022377824000151. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2305_08026.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinate Transformation, Boundary Constraints, and Single-Valuedness

This module formalizes the boundary condition equivalence, Boozer-to-computational coordinate
system inversion, contour-closure helicity periodicity, and single-valuedness amplitude criterion
from Sections 2.2–2.4 of:

* Daniel W. Dudt, Alan G. Goodman, Rory Conlin, Dario Panici, and Egemen Kolemen,
  *Magnetic Fields with General Omnigenity*, Journal of Plasma Physics **90** (2024), 905900120
  (`arXiv:2305.08026v3`).

## Main results

* `compHelicityCoord_boundary_of_evenModeConstraint`,
  `evenModeBoundaryConstraint_of_compHelicityCoord_boundary`, and `compHelicityCoord_boundary_iff`:
  necessary and sufficient characterization of the $B_{\max}$ boundary conditions
  $h(\rho, -\pi/2, \alpha) = 0$ and $h(\rho, \pi/2, \alpha) = 2\pi$ via the linear constraint
  $\sum_{m \text{ even}} (-1)^{m/2} x_{lmn} = 0$ (Section 2.2, Eq. 2.9, lines 179–185).
* `forwardMatrixPoloidal_mul_inverseMatrixPoloidal`,
  `forwardMatrixToroidal_mul_inverseMatrixToroidal`,
  `forwardMatrixHelical_mul_inverseMatrixHelical`, `matrix_mulVec_poloidal`,
  `matrix_mulVec_toroidal`, `matrix_mulVec_helical`, `computationalToBoozer_poloidal_iff`,
  `computationalToBoozer_toroidal_iff`, `computationalToBoozer_helical_iff`, and
  `computationalToBoozer_iff`: exact two-sided $2 \times 2$ matrix inversion and
  Boozer-to-computational coordinate bijection across all three helicity classes
  (Section 2.3, Eqs. 2.11a–c and 2.12a–c).
* `modelBoozerCoords_shift_two_pi_alpha` and `modelBoozerCoords_bmax_straight_contour`: constant-$B$
  contours close after $M$ toroidal and $N$ poloidal turns as $\alpha$ advances by $2\pi$, and the
  $B_{\max}$ contours ($\eta = \pm\pi/2$) are straight lines $h = 0, 2\pi$ in Boozer coordinates
  (Section 2, lines 108–116, 179–185).
* `hasDerivAt_compHelicityCoord_eta`, `compHelicityCoord_strictMono_eta`, and
  `compHelicityCoord_bijOn_Icc`: explicit amplitude bound $\sum_{l,m,n} m |x_{lmn}| < 2$ ensuring
  $\partial h / \partial \eta > 0$, strict monotonicity, and a bijection
  $\eta \mapsto h(\rho, \eta, \alpha) : [-\pi/2, \pi/2] \to [0, 2\pi]$ so that Eq. (2.7) defines a
  single-valued target magnetic field (Section 2.4, line 318).
-/

namespace Papers.arxiv_2305_08026

open Real Matrix Polynomial Polynomial.Chebyshev
open scoped BigOperators Real

public section

/-! ## Section 2.2: Boundary Condition Characterization at $B_{\max}$ (Eq. 2.9) -/

/-- For every non-negative $\eta$-mode $m \in \mathbb{N}$, the Fourier basis function $F_m$ takes
identical values at the two boundary points $\eta = -\pi/2$ and $\eta = \pi/2$
(Section 2.2, lines 179–185). -/
theorem fourierMode_natCast_neg_half_pi (m : ℕ) :
    fourierMode (m : ℤ) (-(π / 2)) = fourierMode (m : ℤ) (π / 2) :=
  fourierMode_natCast_neg m (π / 2)

/-- For any $\eta$-mode $m \in \mathbb{N}$, $F_m(\pi/2)$ equals $(-1)^{m/2}$ if $m$ is even and
$0$ if $m$ is odd (Section 2.2, Eq. 2.9). -/
theorem fourierMode_natCast_half_pi (m : ℕ) :
    fourierMode (m : ℤ) (π / 2) = if Even m then (-1 : ℝ) ^ (m / 2) else 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    simp only [hev, ↓reduceIte]
    rw [h2k, Nat.mul_div_right k (by decide : 0 < 2)]
    exact fourierMode_two_mul_half_pi k
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
    simp only [hodd, ↓reduceIte]
    exact fourierMode_two_mul_add_one_half_pi k

/-- Evaluating a finite $\eta$-Fourier sum $\sum_{m=0}^{M_\eta} a_m F_m(\pm\pi/2)$ at the boundary
$\eta = \pm\pi/2$ collapses to the alternating sum over even modes
$\sum_{m \text{ even}} (-1)^{m/2} a_m$ (Section 2.2, Eq. 2.9, lines 180–184). -/
theorem sum_fourierMode_half_pi_eq_sum_even (Mη : ℕ) (a : ℕ → ℝ) :
    ∑ m ∈ Finset.Iic Mη, a m * fourierMode (m : ℤ) (π / 2) =
      ∑ m ∈ (Finset.Iic Mη).filter Even, (-1 : ℝ) ^ (m / 2) * a m := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fourierMode_natCast_half_pi]
  split_ifs with hm
  · ring
  · ring

/-- For any coefficient array $x_{lmn}$, the computational coordinate $h(\rho, \eta, \alpha)$
increases by exactly $2\pi$ between the two $B_{\max}$ boundaries $\eta = -\pi/2$ and
$\eta = \pi/2$ (Section 2.2, line 185). -/
theorem compHelicityCoord_eval_half_pi_sub_neg_half_pi
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ α : ℝ) :
    compHelicityCoord res x ρ (π / 2) α - compHelicityCoord res x ρ (-(π / 2)) α = 2 * π := by
  simp only [compHelicityCoord_def, fourierMode_natCast_neg]
  ring

/-- The boundary condition $h(\rho, -\pi/2, \alpha) = 0$ is equivalent to the periodicity condition
$h(\rho, \pi/2, \alpha) = 2\pi$ (Section 2.2, lines 179–185). -/
theorem compHelicityCoord_eval_half_pi_eq_two_pi_iff
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ α : ℝ) :
    compHelicityCoord res x ρ (π / 2) α = 2 * π ↔
      compHelicityCoord res x ρ (-(π / 2)) α = 0 := by
  have hdiff := compHelicityCoord_eval_half_pi_sub_neg_half_pi res x ρ α
  constructor <;> intro h <;> linarith

/-- Explicit evaluation of $h(\rho, -\pi/2, \alpha)$ in terms of the even-mode linear sums
$\sum_{m \text{ even}} (-1)^{m/2} x_{lmn}$ (Section 2.2, Eqs. 2.7 and 2.9). -/
theorem compHelicityCoord_eval_neg_half_pi
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ α : ℝ) :
    compHelicityCoord res x ρ (-(π / 2)) α =
      ∑ l ∈ Finset.Iic res.Lρ,
        ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
          chebyshevRadialBasis l ρ * fourierMode (n * (res.NFP : ℤ)) α *
            (∑ m ∈ (Finset.Iic res.Mη).filter Even, (-1 : ℝ) ^ (m / 2) * x l m n) := by
  rw [compHelicityCoord_def]
  have hlin : 2 * -(π / 2) + π = 0 := by ring
  rw [hlin, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sum_fourierMode_half_pi_eq_sum_even res.Mη (fun m => x l m n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fourierMode_natCast_neg]
  ring

/-- **Boundary Condition Sufficiency Theorem (Eq. 2.9, lines 179–185)**:
If the linear constraint $\sum_{m=0,2,4,\dots}^{M_\eta} (-1)^{m/2} x_{lmn} = 0$ holds for all
$l \in [0, L_\rho]$ and $n \in [-N_\alpha, N_\alpha]$, then both $B_{\max}$ boundary conditions
$h(\rho, -\pi/2, \alpha) = 0$ and $h(\rho, \pi/2, \alpha) = 2\pi$ hold for all $\rho$ and
$\alpha$. -/
theorem compHelicityCoord_boundary_of_evenModeConstraint
    {res : CompResolution} {x : ℕ → ℕ → ℤ → ℝ}
    (hbc : EvenModeBoundaryConstraint res x) (ρ α : ℝ) :
    compHelicityCoord res x ρ (-(π / 2)) α = 0 ∧
      compHelicityCoord res x ρ (π / 2) α = 2 * π := by
  rw [evenModeBoundaryConstraint_iff] at hbc
  have hneg : compHelicityCoord res x ρ (-(π / 2)) α = 0 := by
    rw [compHelicityCoord_eval_neg_half_pi]
    refine Finset.sum_eq_zero fun l hl => ?_
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [hbc l hl n hn, mul_zero]
  exact ⟨hneg, (compHelicityCoord_eval_half_pi_eq_two_pi_iff res x ρ α).mpr hneg⟩

private theorem chebyshevT_natDegree_and_coeff_ne_zero :
    ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).natDegree = n ∧
      (Polynomial.Chebyshev.T ℝ n).coeff n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      rw [Nat.cast_add, Nat.cast_one] at hk1
      have hrec : Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) :=
        Polynomial.Chebyshev.T_add_two (R := ℝ) (k : ℤ)
      have hcoeff_k : (Polynomial.Chebyshev.T ℝ (k : ℤ)).coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hk0.1]; omega)
      have h2C : (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) := (Polynomial.C_ofNat 2).symm
      have hcoeff : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).coeff (k + 2) =
          2 * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).coeff (k + 1) := by
        rw [hrec, Polynomial.coeff_sub, hcoeff_k, sub_zero]
        have hmul : 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) =
            Polynomial.C 2 * (Polynomial.X * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)) := by
          rw [h2C, mul_assoc]
        rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hne : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).coeff (k + 2) ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero two_ne_zero hk1.2
      have hle : (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).natDegree ≤ k + 2 := by
        rw [hrec]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by rw [hk0.1]; omega))
        have hdegX : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          rw [h2C]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact (Polynomial.natDegree_mul_le).trans (by rw [hk1.1]; omega)
      have hge : k + 2 ≤ (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hne
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hcast]
      exact ⟨le_antisymm hle hge, hne⟩

private theorem chebyshev_sum_eq_zero_imp (L : ℕ) (a : ℕ → ℝ)
    (hzero : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ∑ l ∈ Finset.Iic L, a l * (Polynomial.Chebyshev.T ℝ l).eval y = 0) :
    ∀ l ∈ Finset.Iic L, a l = 0 := by
  let P : Polynomial ℝ := ∑ l ∈ Finset.Iic L, Polynomial.C (a l) * Polynomial.Chebyshev.T ℝ l
  have hPeval : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.eval y = 0 := by
    intro y hy
    have hev : P.eval y = ∑ l ∈ Finset.Iic L, a l * (Polynomial.Chebyshev.T ℝ l).eval y := by
      change (Polynomial.evalRingHom y) P = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp
    rw [hev]
    exact hzero y hy
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ) := by
      intro y hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hPeval y hy
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  have hdown : ∀ d : ℕ, ∀ l : ℕ, l ≤ L → L - l = d → a l = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro l hl hd
      have hcoeff0 : P.coeff l = 0 := by rw [hP0]; simp
      have hsum_coeff :
          P.coeff l = ∑ j ∈ Finset.Iic L, a j * (Polynomial.Chebyshev.T ℝ j).coeff l := by
        change (Polynomial.lcoeff ℝ l) P = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      have hsingle :
          ∑ j ∈ Finset.Iic L, a j * (Polynomial.Chebyshev.T ℝ j).coeff l =
            a l * (Polynomial.Chebyshev.T ℝ l).coeff l := by
        refine Finset.sum_eq_single l (fun j hj hjl => ?_)
          (fun hnot => absurd (Finset.mem_Iic.mpr hl) hnot)
        rcases lt_or_gt_of_ne hjl with hlt | hgt
        · have hdeg : (Polynomial.Chebyshev.T ℝ j).natDegree < l := by
            rw [(chebyshevT_natDegree_and_coeff_ne_zero j).1]; exact hlt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        · have hjL : j ≤ L := Finset.mem_Iic.mp hj
          have hdj : L - j < d := by omega
          rw [ih (L - j) hdj j hjL rfl, zero_mul]
      rw [hsum_coeff, hsingle] at hcoeff0
      exact (mul_eq_zero.mp hcoeff0).resolve_right (chebyshevT_natDegree_and_coeff_ne_zero l).2
  intro l hl
  exact hdown (L - l) l (Finset.mem_Iic.mp hl) rfl

private theorem integral_cos_int_mul_zero_two_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ α in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * α) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ))
        (Real.cos ((k : ℝ) * α)) α := by
    intro α _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) α := by
      simpa using (hasDerivAt_id α).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * α) * (k : ℝ)) α :=
      (Real.hasDerivAt_sin ((k : ℝ) * α)).comp α h1
    simpa [mul_div_cancel_right₀ _ hkR] using h2.div_const (k : ℝ)
  have hint : IntervalIntegrable (fun α : ℝ => Real.cos ((k : ℝ) * α))
      MeasureTheory.volume 0 (2 * π) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin2pi : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
    have harg : (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π := by push_cast; ring
    rw [harg, Real.sin_int_mul_pi]
  simp [hsin2pi]

private theorem integral_sin_int_mul_zero_two_pi (k : ℤ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * α) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => -Real.cos ((k : ℝ) * t) / (k : ℝ))
          (Real.sin ((k : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (k : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.cos ((k : ℝ) * t))
          (-Real.sin ((k : ℝ) * α) * (k : ℝ)) α :=
        (Real.hasDerivAt_cos ((k : ℝ) * α)).comp α h1
      have h3 := h2.neg.div_const (k : ℝ)
      have hval : -(-Real.sin ((k : ℝ) * α) * (k : ℝ)) / (k : ℝ) = Real.sin ((k : ℝ) * α) := by
        field_simp [hkR]
      rw [hval] at h3
      exact h3
    have hint : IntervalIntegrable (fun α : ℝ => Real.sin ((k : ℝ) * α))
        MeasureTheory.volume 0 (2 * π) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos2pi : Real.cos ((k : ℝ) * (2 * π)) = 1 := by
      have harg : (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π := by push_cast; ring
      rw [harg, Real.cos_int_mul_pi]
      have hev : Even (2 * k) := ⟨k, by ring⟩
      exact hev.neg_one_zpow
    simp [hcos2pi]

private theorem integral_fourierMode_mul_self_pos (k : ℤ) :
    0 < ∫ α in (0 : ℝ)..(2 * π), fourierMode k α * fourierMode k α := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hfun : (fun α : ℝ => fourierMode k α * fourierMode k α) =
        fun α : ℝ => (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (((2 * (-k) : ℤ) : ℝ) * α) := by
      ext α
      rw [fourierMode_of_neg hk]
      have harg : ((2 * (-k) : ℤ) : ℝ) * α = 2 * (-(k : ℝ) * α) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (-(k : ℝ) * α)
      nlinarith
    rw [hfun]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 (2 * π) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun α : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * (-k) : ℤ) : ℝ) * α))
        MeasureTheory.volume 0 (2 * π) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_cos_int_mul_zero_two_pi (by omega : 2 * (-k) ≠ 0)]
    simp only [sub_zero, smul_eq_mul, mul_zero]
    nlinarith [Real.pi_pos]
  · simp only [fourierMode_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    positivity
  · have hk0 : 0 ≤ k := le_of_lt hk
    have hfun : (fun α : ℝ => fourierMode k α * fourierMode k α) =
        fun α : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * k : ℤ) : ℝ) * α) := by
      ext α
      rw [fourierMode_of_nonneg hk0]
      have harg : ((2 * k : ℤ) : ℝ) * α = 2 * ((k : ℝ) * α) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
      nlinarith
    rw [hfun]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 (2 * π) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun α : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * k : ℤ) : ℝ) * α))
        MeasureTheory.volume 0 (2 * π) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      integral_cos_int_mul_zero_two_pi (by omega : 2 * k ≠ 0)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    nlinarith [Real.pi_pos]

private theorem integral_fourierMode_mul_of_ne {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    ∫ α in (0 : ℝ)..(2 * π), fourierMode k₁ α * fourierMode k₂ α = 0 := by
  have hint_cos : ∀ m : ℤ, IntervalIntegrable (fun α : ℝ => Real.cos ((m : ℝ) * α))
      MeasureTheory.volume 0 (2 * π) := fun m =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint_sin : ∀ m : ℤ, IntervalIntegrable (fun α : ℝ => Real.sin ((m : ℝ) * α))
      MeasureTheory.volume 0 (2 * π) := fun m =>
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rcases le_or_gt 0 k₁ with h1 | h1 <;> rcases le_or_gt 0 k₂ with h2 | h2
  · have hfun : (fun α : ℝ => fourierMode k₁ α * fourierMode k₂ α) =
        fun α : ℝ => (1 / 2 : ℝ) *
          (Real.cos (((k₁ - k₂ : ℤ) : ℝ) * α) + Real.cos (((k₁ + k₂ : ℤ) : ℝ) * α)) := by
      ext α
      rw [fourierMode_of_nonneg h1, fourierMode_of_nonneg h2]
      have ha : ((k₁ - k₂ : ℤ) : ℝ) * α = (k₁ : ℝ) * α - (k₂ : ℝ) * α := by push_cast; ring
      have hb : ((k₁ + k₂ : ℤ) : ℝ) * α = (k₁ : ℝ) * α + (k₂ : ℝ) * α := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_cos _) (hint_cos _),
      integral_cos_int_mul_zero_two_pi (by omega : k₁ - k₂ ≠ 0),
      integral_cos_int_mul_zero_two_pi (by omega : k₁ + k₂ ≠ 0)]
    ring
  · have hfun : (fun α : ℝ => fourierMode k₁ α * fourierMode k₂ α) =
        fun α : ℝ => (1 / 2 : ℝ) *
          (Real.sin (((k₁ - k₂ : ℤ) : ℝ) * α) - Real.sin (((k₁ + k₂ : ℤ) : ℝ) * α)) := by
      ext α
      rw [fourierMode_of_nonneg h1, fourierMode_of_neg h2]
      have ha : ((k₁ - k₂ : ℤ) : ℝ) * α = (k₁ : ℝ) * α + (-(k₂ : ℝ) * α) := by push_cast; ring
      have hb : ((k₁ + k₂ : ℤ) : ℝ) * α = (k₁ : ℝ) * α - (-(k₂ : ℝ) * α) := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_sin _) (hint_sin _),
      integral_sin_int_mul_zero_two_pi, integral_sin_int_mul_zero_two_pi]
    ring
  · have hfun : (fun α : ℝ => fourierMode k₁ α * fourierMode k₂ α) =
        fun α : ℝ => (1 / 2 : ℝ) *
          (Real.sin (((k₂ - k₁ : ℤ) : ℝ) * α) - Real.sin (((k₂ + k₁ : ℤ) : ℝ) * α)) := by
      ext α
      rw [fourierMode_of_neg h1, fourierMode_of_nonneg h2]
      have ha : ((k₂ - k₁ : ℤ) : ℝ) * α = (k₂ : ℝ) * α + (-(k₁ : ℝ) * α) := by push_cast; ring
      have hb : ((k₂ + k₁ : ℤ) : ℝ) * α = (k₂ : ℝ) * α - (-(k₁ : ℝ) * α) := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_sin _) (hint_sin _),
      integral_sin_int_mul_zero_two_pi, integral_sin_int_mul_zero_two_pi]
    ring
  · have hfun : (fun α : ℝ => fourierMode k₁ α * fourierMode k₂ α) =
        fun α : ℝ => (1 / 2 : ℝ) *
          (Real.cos (((k₂ - k₁ : ℤ) : ℝ) * α) - Real.cos (((-(k₁ + k₂) : ℤ) : ℝ) * α)) := by
      ext α
      rw [fourierMode_of_neg h1, fourierMode_of_neg h2]
      have ha : ((k₂ - k₁ : ℤ) : ℝ) * α = (-(k₁ : ℝ) * α) - (-(k₂ : ℝ) * α) := by push_cast; ring
      have hb : ((-(k₁ + k₂) : ℤ) : ℝ) * α = (-(k₁ : ℝ) * α) + (-(k₂ : ℝ) * α) := by
        push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_cos _) (hint_cos _),
      integral_cos_int_mul_zero_two_pi (by omega : k₂ - k₁ ≠ 0),
      integral_cos_int_mul_zero_two_pi (by omega : -(k₁ + k₂) ≠ 0)]
    ring

private theorem continuous_fourierMode (k : ℤ) : Continuous (fourierMode k) := by
  have hfun : fourierMode k =
      if 0 ≤ k then (fun y => Real.cos (|(k : ℝ)| * y))
      else (fun y => Real.sin (|(k : ℝ)| * y)) := by
    ext y; rw [fourierMode_def]; split_ifs <;> rfl
  rw [hfun]
  split_ifs
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)

private theorem intervalIntegrable_finset_sum_aux {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem intervalIntegral_finset_sum_aux {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int := intervalIntegrable_finset_sum_aux s f a b hfs
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add hfi hsum_int, ih hfs, Finset.sum_insert hi]

private theorem fourier_sum_eq_zero_imp (Nα NFP : ℕ) (hNFP : NFP ≠ 0) (c : ℤ → ℝ)
    (hzero : ∀ α : ℝ,
      ∑ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ), c n * fourierMode (n * (NFP : ℤ)) α = 0) :
    ∀ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ), c n = 0 := by
  intro n₀ hn₀
  have hint : ∀ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ),
      IntervalIntegrable
        (fun α : ℝ => c n * (fourierMode (n * (NFP : ℤ)) α * fourierMode (n₀ * (NFP : ℤ)) α))
        MeasureTheory.volume 0 (2 * π) := fun n _ =>
    (continuous_const.mul ((continuous_fourierMode _).mul
      (continuous_fourierMode _))).intervalIntegrable _ _
  have h0 :
      ∫ α in (0 : ℝ)..(2 * π),
        (∑ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ),
          c n * (fourierMode (n * (NFP : ℤ)) α * fourierMode (n₀ * (NFP : ℤ)) α)) = 0 := by
    have hfun : (fun α : ℝ =>
        ∑ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ),
          c n * (fourierMode (n * (NFP : ℤ)) α * fourierMode (n₀ * (NFP : ℤ)) α)) =
        fun _ => (0 : ℝ) := by
      ext α
      have hmul :
          (∑ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ), c n * fourierMode (n * (NFP : ℤ)) α) *
            fourierMode (n₀ * (NFP : ℤ)) α = 0 := by
        rw [hzero α, zero_mul]
      rw [Finset.sum_mul] at hmul
      simpa [mul_assoc] using hmul
    rw [hfun, intervalIntegral.integral_zero]
  rw [intervalIntegral_finset_sum_aux _ _ _ _ hint] at h0
  have hsingle :
      ∑ n ∈ Finset.Icc (-(Nα : ℤ)) (Nα : ℤ),
        (∫ α in (0 : ℝ)..(2 * π),
          c n * (fourierMode (n * (NFP : ℤ)) α * fourierMode (n₀ * (NFP : ℤ)) α)) =
      c n₀ * (∫ α in (0 : ℝ)..(2 * π),
        fourierMode (n₀ * (NFP : ℤ)) α * fourierMode (n₀ * (NFP : ℤ)) α) := by
    rw [Finset.sum_eq_single n₀]
    · rw [intervalIntegral.integral_const_mul]
    · intro n _ hne
      rw [intervalIntegral.integral_const_mul]
      have hkne : n * (NFP : ℤ) ≠ n₀ * (NFP : ℤ) := by
        intro heq
        exact hne (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hNFP) heq)
      rw [integral_fourierMode_mul_of_ne hkne, mul_zero]
    · intro hnot; exact absurd hn₀ hnot
  rw [hsingle] at h0
  exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (integral_fourierMode_mul_self_pos _))

/-- **Boundary Condition Necessity Theorem (Eq. 2.9, lines 179–185)**:
When the number of field periods satisfies $N_{\mathrm{FP}} \neq 0$, the vanishing boundary
condition $h(\rho, -\pi/2, \alpha) = 0$ for all $\rho \in [0, 1]$ and $\alpha \in \mathbb{R}$
forces the linear even-mode constraint $\sum_{m \text{ even}} (-1)^{m/2} x_{lmn} = 0$ for all
$l \in [0, L_\rho]$ and $n \in [-N_\alpha, N_\alpha]$. -/
theorem evenModeBoundaryConstraint_of_compHelicityCoord_boundary
    {res : CompResolution} (hNFP : res.NFP ≠ 0) {x : ℕ → ℕ → ℤ → ℝ}
    (hbc : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ α : ℝ, compHelicityCoord res x ρ (-(π / 2)) α = 0) :
    EvenModeBoundaryConstraint res x := by
  rw [evenModeBoundaryConstraint_iff]
  let c : ℕ → ℤ → ℝ := fun l n =>
    ∑ m ∈ (Finset.Iic res.Mη).filter Even, (-1 : ℝ) ^ (m / 2) * x l m n
  have hcheb : ∀ α : ℝ, ∀ l ∈ Finset.Iic res.Lρ,
      ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
        c l n * fourierMode (n * (res.NFP : ℤ)) α = 0 := by
    intro α
    refine chebyshev_sum_eq_zero_imp res.Lρ
      (fun l => ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
        c l n * fourierMode (n * (res.NFP : ℤ)) α) ?_
    intro y hy
    have hρ : (y + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h0 := hbc ((y + 1) / 2) hρ α
    rw [compHelicityCoord_eval_neg_half_pi] at h0
    have harg : 2 * ((y + 1) / 2) - 1 = y := by ring
    convert h0 using 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [chebyshevRadialBasis_def, harg]
    ring
  intro l hl
  exact fourier_sum_eq_zero_imp res.Nα res.NFP hNFP (c l) (fun α => hcheb α l hl)

/-- Complete equivalence between the linear even-mode constraint (Eq. 2.9) and the $B_{\max}$
boundary conditions $h(\rho, -\pi/2, \alpha) = 0$ and $h(\rho, \pi/2, \alpha) = 2\pi$ on
$\rho \in [0, 1]$ when $N_{\mathrm{FP}} \neq 0$. -/
theorem compHelicityCoord_boundary_iff
    {res : CompResolution} (hNFP : res.NFP ≠ 0) (x : ℕ → ℕ → ℤ → ℝ) :
    EvenModeBoundaryConstraint res x ↔
      ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ α : ℝ,
        compHelicityCoord res x ρ (-(π / 2)) α = 0 ∧
          compHelicityCoord res x ρ (π / 2) α = 2 * π := by
  constructor
  · intro h ρ _ α
    exact compHelicityCoord_boundary_of_evenModeConstraint h ρ α
  · intro h
    exact evenModeBoundaryConstraint_of_compHelicityCoord_boundary hNFP
      (fun ρ hρ α => (h ρ hρ α).1)

/-! ## Section 2.3: Coordinate Mapping System and Matrix Inversion (Eqs. 2.11–2.12) -/

/-- Forward $2 \times 2$ transformation matrix from $(\theta_B, \zeta_B)$ to $(\alpha, h)$ for
poloidally closed contours ($M = 0, N \neq 0$, Eq. 2.11a):
$$\begin{bmatrix} 1/N & -\iotabar/N \\ 0 & N \end{bmatrix}.$$ -/
@[expose] noncomputable def forwardMatrixPoloidal (N : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (N : ℝ), -iotabar / (N : ℝ);
     0,           (N : ℝ)]

theorem forwardMatrixPoloidal_def (N : ℤ) (iotabar : ℝ) :
    forwardMatrixPoloidal N iotabar =
      !![1 / (N : ℝ), -iotabar / (N : ℝ);
         0,           (N : ℝ)] := by rfl

/-- Inverse $2 \times 2$ transformation matrix from $(\alpha, h)$ to $(\theta_B, \zeta_B)$ for
poloidally closed contours ($M = 0, N \neq 0$, Eq. 2.12a):
$$\begin{bmatrix} N & \iotabar/N \\ 0 & 1/N \end{bmatrix}.$$ -/
@[expose] noncomputable def inverseMatrixPoloidal (N : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(N : ℝ), iotabar / (N : ℝ);
     0,       1 / (N : ℝ)]

theorem inverseMatrixPoloidal_def (N : ℤ) (iotabar : ℝ) :
    inverseMatrixPoloidal N iotabar =
      !![(N : ℝ), iotabar / (N : ℝ);
         0,       1 / (N : ℝ)] := by rfl

/-- Forward $2 \times 2$ transformation matrix from $(\theta_B, \zeta_B)$ to $(\alpha, h)$ for
toroidally closed contours ($M \neq 0, N = 0$, Eq. 2.11b):
$$\begin{bmatrix} -1/(M\iotabar) & 1/M \\ -1 & 0 \end{bmatrix}.$$ -/
@[expose] noncomputable def forwardMatrixToroidal (M : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / ((M : ℝ) * iotabar), 1 / (M : ℝ);
     -1,                       0]

theorem forwardMatrixToroidal_def (M : ℤ) (iotabar : ℝ) :
    forwardMatrixToroidal M iotabar =
      !![-1 / ((M : ℝ) * iotabar), 1 / (M : ℝ);
         -1,                       0] := by rfl

/-- Inverse $2 \times 2$ transformation matrix from $(\alpha, h)$ to $(\theta_B, \zeta_B)$ for
toroidally closed contours ($M \neq 0, N = 0$, Eq. 2.12b):
$$\begin{bmatrix} 0 & -1 \\ M & -1/\iotabar \end{bmatrix}.$$ -/
@[expose] noncomputable def inverseMatrixToroidal (M : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0,       -1;
     (M : ℝ), -1 / iotabar]

theorem inverseMatrixToroidal_def (M : ℤ) (iotabar : ℝ) :
    inverseMatrixToroidal M iotabar =
      !![0,       -1;
         (M : ℝ), -1 / iotabar] := by rfl

/-- Forward $2 \times 2$ transformation matrix from $(\theta_B, \zeta_B)$ to $(\alpha, h)$ for
helically closed contours ($M \neq 0, N \neq 0$, Eq. 2.11c):
$$\begin{bmatrix} 1/(N - M\iotabar) & -\iotabar/(N - M\iotabar) \\ -1 & N/M \end{bmatrix}.$$ -/
@[expose] noncomputable def forwardMatrixHelical (M N : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / ((N : ℝ) - (M : ℝ) * iotabar), -iotabar / ((N : ℝ) - (M : ℝ) * iotabar);
     -1,                                (N : ℝ) / (M : ℝ)]

theorem forwardMatrixHelical_def (M N : ℤ) (iotabar : ℝ) :
    forwardMatrixHelical M N iotabar =
      !![1 / ((N : ℝ) - (M : ℝ) * iotabar), -iotabar / ((N : ℝ) - (M : ℝ) * iotabar);
         -1,                                (N : ℝ) / (M : ℝ)] := by rfl

/-- Inverse $2 \times 2$ transformation matrix from $(\alpha, h)$ to $(\theta_B, \zeta_B)$ for
helically closed contours ($M \neq 0, N \neq 0$, Eq. 2.12c):
$$\begin{bmatrix} N & M\iotabar/(N - M\iotabar) \\ M & M/(N - M\iotabar) \end{bmatrix}.$$ -/
@[expose] noncomputable def inverseMatrixHelical (M N : ℤ) (iotabar : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(N : ℝ), (M : ℝ) * iotabar / ((N : ℝ) - (M : ℝ) * iotabar);
     (M : ℝ), (M : ℝ) / ((N : ℝ) - (M : ℝ) * iotabar)]

theorem inverseMatrixHelical_def (M N : ℤ) (iotabar : ℝ) :
    inverseMatrixHelical M N iotabar =
      !![(N : ℝ), (M : ℝ) * iotabar / ((N : ℝ) - (M : ℝ) * iotabar);
         (M : ℝ), (M : ℝ) / ((N : ℝ) - (M : ℝ) * iotabar)] := by rfl

/-- Two-sided matrix inversion identity for the poloidal coordinate mapping ($M = 0, N \neq 0$,
Eqs. 2.11a and 2.12a). -/
theorem forwardMatrixPoloidal_mul_inverseMatrixPoloidal {N : ℤ} (hN : N ≠ 0) (iotabar : ℝ) :
    forwardMatrixPoloidal N iotabar * inverseMatrixPoloidal N iotabar = 1 ∧
      inverseMatrixPoloidal N iotabar * forwardMatrixPoloidal N iotabar = 1 := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixPoloidal, inverseMatrixPoloidal];
       field_simp [hNR]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixPoloidal, inverseMatrixPoloidal];
       field_simp [hNR]; ring)

/-- Two-sided matrix inversion identity for the toroidal coordinate mapping
($M \neq 0, N = 0, \iotabar \neq 0$, Eqs. 2.11b and 2.12b). -/
theorem forwardMatrixToroidal_mul_inverseMatrixToroidal {M : ℤ} (hM : M ≠ 0) {iotabar : ℝ}
    (hiota : iotabar ≠ 0) :
    forwardMatrixToroidal M iotabar * inverseMatrixToroidal M iotabar = 1 ∧
      inverseMatrixToroidal M iotabar * forwardMatrixToroidal M iotabar = 1 := by
  have hMR : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixToroidal, inverseMatrixToroidal];
       field_simp [hMR, hiota]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixToroidal, inverseMatrixToroidal];
       field_simp [hMR, hiota]; ring)

/-- Two-sided matrix inversion identity for the helical coordinate mapping
($M \neq 0, N \neq 0, N - M\iotabar \neq 0$, Eqs. 2.11c and 2.12c). -/
theorem forwardMatrixHelical_mul_inverseMatrixHelical {M N : ℤ} (hM : M ≠ 0) {iotabar : ℝ}
    (hdenom : (N : ℝ) - (M : ℝ) * iotabar ≠ 0) :
    forwardMatrixHelical M N iotabar * inverseMatrixHelical M N iotabar = 1 ∧
      inverseMatrixHelical M N iotabar * forwardMatrixHelical M N iotabar = 1 := by
  have hMR : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixHelical, inverseMatrixHelical];
       field_simp [hMR, hdenom]; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
         Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
         Matrix.one_apply_ne];
       dsimp [forwardMatrixHelical, inverseMatrixHelical];
       field_simp [hMR, hdenom]; ring)

/-- The inverse mapping $(\alpha, h) \mapsto (\theta_B, \zeta_B)$ from computational coordinates to
Boozer coordinates across all three helicity classes (Section 2.3, Eqs. 2.12a–c, lines 246–294). -/
noncomputable def computationalToBoozer (h : Helicity) (iotabar α hval : ℝ) : ℝ × ℝ :=
  if h.M = 0 then
    ((h.N : ℝ) * α + (iotabar / (h.N : ℝ)) * hval, (1 / (h.N : ℝ)) * hval)
  else if h.N = 0 then
    (-hval, (h.M : ℝ) * α + (-1 / iotabar) * hval)
  else
    ((h.N : ℝ) * α + ((h.M : ℝ) * iotabar / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * hval,
     (h.M : ℝ) * α + ((h.M : ℝ) / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * hval)

theorem computationalToBoozer_def (h : Helicity) (iotabar α hval : ℝ) :
    computationalToBoozer h iotabar α hval =
      if h.M = 0 then
        ((h.N : ℝ) * α + (iotabar / (h.N : ℝ)) * hval, (1 / (h.N : ℝ)) * hval)
      else if h.N = 0 then
        (-hval, (h.M : ℝ) * α + (-1 / iotabar) * hval)
      else
        ((h.N : ℝ) * α + ((h.M : ℝ) * iotabar / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * hval,
         (h.M : ℝ) * α + ((h.M : ℝ) / ((h.N : ℝ) - (h.M : ℝ) * iotabar)) * hval) := by rfl

/-- The forward poloidal matrix (Eq. 2.11a) sends $(\theta_B, \zeta_B)$ to
$(\alpha, h(\theta_B, \zeta_B))$, and its inverse (Eq. 2.12a) implements `computationalToBoozer`. -/
theorem matrix_mulVec_poloidal {h : Helicity} (hp : h.IsPoloidal) (iotabar θB ζB α hval : ℝ) :
    forwardMatrixPoloidal h.N iotabar *ᵥ ![θB, ζB] =
      ![fieldLineLabel h iotabar θB ζB, boozerHelicityCoord h θB ζB] ∧
    inverseMatrixPoloidal h.N iotabar *ᵥ ![α, hval] =
      ![(computationalToBoozer h iotabar α hval).1,
        (computationalToBoozer h iotabar α hval).2] := by
  rw [Helicity.isPoloidal_iff] at hp
  rcases hp with ⟨hM, _⟩
  constructor <;> ext i <;> fin_cases i <;>
    simp [forwardMatrixPoloidal, inverseMatrixPoloidal, fieldLineLabel_def,
      computationalToBoozer_def, Matrix.mulVec, dotProduct, hM]
  ring

/-- The forward toroidal matrix (Eq. 2.11b) sends $(\theta_B, \zeta_B)$ to
$(\alpha, h(\theta_B, \zeta_B))$, and its inverse (Eq. 2.12b) implements `computationalToBoozer`. -/
theorem matrix_mulVec_toroidal {h : Helicity} (ht : h.IsToroidal) {iotabar : ℝ}
    (hiota : iotabar ≠ 0) (θB ζB α hval : ℝ) :
    forwardMatrixToroidal h.M iotabar *ᵥ ![θB, ζB] =
      ![fieldLineLabel h iotabar θB ζB, boozerHelicityCoord h θB ζB] ∧
    inverseMatrixToroidal h.M iotabar *ᵥ ![α, hval] =
      ![(computationalToBoozer h iotabar α hval).1,
        (computationalToBoozer h iotabar α hval).2] := by
  rw [Helicity.isToroidal_iff] at ht
  rcases ht with ⟨hM, hN⟩
  have hMR : (h.M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  constructor <;> ext i <;> fin_cases i <;>
    simp [forwardMatrixToroidal, inverseMatrixToroidal, fieldLineLabel_def,
      computationalToBoozer_def, Matrix.mulVec, dotProduct, hM, hN]
  field_simp [hMR, hiota]; ring

/-- The forward helical matrix (Eq. 2.11c) sends $(\theta_B, \zeta_B)$ to
$(\alpha, h(\theta_B, \zeta_B))$, and its inverse (Eq. 2.12c) implements `computationalToBoozer`. -/
theorem matrix_mulVec_helical {h : Helicity} (hh : h.IsHelical) {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0) (θB ζB α hval : ℝ) :
    forwardMatrixHelical h.M h.N iotabar *ᵥ ![θB, ζB] =
      ![fieldLineLabel h iotabar θB ζB, boozerHelicityCoord h θB ζB] ∧
    inverseMatrixHelical h.M h.N iotabar *ᵥ ![α, hval] =
      ![(computationalToBoozer h iotabar α hval).1,
        (computationalToBoozer h iotabar α hval).2] := by
  rw [Helicity.isHelical_iff] at hh
  rcases hh with ⟨hM, hN⟩
  have hdenom' : (h.N : ℝ) - iotabar * (h.M : ℝ) ≠ 0 := by
    intro h0; apply hdenom; linarith
  constructor <;> ext i <;> fin_cases i <;>
    simp [forwardMatrixHelical, inverseMatrixHelical, fieldLineLabel_def,
      computationalToBoozer_def, Matrix.mulVec, dotProduct, hM, hN]
  · field_simp [hdenom, hdenom']; ring

/-- Exact coordinate inversion equivalence for poloidal contours ($M = 0, N \neq 0$,
Eqs. 2.1, 2.6, 2.11a, 2.12a). -/
theorem computationalToBoozer_poloidal_iff {h : Helicity} (hp : h.IsPoloidal)
    (iotabar α hval θB ζB : ℝ) :
    computationalToBoozer h iotabar α hval = (θB, ζB) ↔
      fieldLineLabel h iotabar θB ζB = α ∧ boozerHelicityCoord h θB ζB = hval := by
  rw [Helicity.isPoloidal_iff] at hp
  rcases hp with ⟨hM, hN⟩
  have hNR : (h.N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  simp only [computationalToBoozer_def, fieldLineLabel_def, boozerHelicityCoord_def,
    hM, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp [hNR]; ring, by field_simp [hNR]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp [hNR]; ring, by field_simp [hNR]⟩

/-- Exact coordinate inversion equivalence for toroidal contours
($M \neq 0, N = 0, \iotabar \neq 0$, Eqs. 2.1, 2.6, 2.11b, 2.12b). -/
theorem computationalToBoozer_toroidal_iff {h : Helicity} (ht : h.IsToroidal)
    {iotabar : ℝ} (hiota : iotabar ≠ 0) (α hval θB ζB : ℝ) :
    computationalToBoozer h iotabar α hval = (θB, ζB) ↔
      fieldLineLabel h iotabar θB ζB = α ∧ boozerHelicityCoord h θB ζB = hval := by
  rw [Helicity.isToroidal_iff] at ht
  rcases ht with ⟨hM, hN⟩
  have hMR : (h.M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  simp only [computationalToBoozer_def, fieldLineLabel_def, boozerHelicityCoord_def,
    hM, hN, ↓reduceIte, Int.cast_zero, zero_sub, zero_div, zero_mul, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp [hMR, hiota]; ring, by ring⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, by field_simp [hMR, hiota]; ring⟩

/-- Exact coordinate inversion equivalence for helical contours
($M \neq 0, N \neq 0, N - M\iotabar \neq 0$, Eqs. 2.1, 2.6, 2.11c, 2.12c). -/
theorem computationalToBoozer_helical_iff {h : Helicity} (hh : h.IsHelical)
    {iotabar : ℝ} (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0) (α hval θB ζB : ℝ) :
    computationalToBoozer h iotabar α hval = (θB, ζB) ↔
      fieldLineLabel h iotabar θB ζB = α ∧ boozerHelicityCoord h θB ζB = hval := by
  rw [Helicity.isHelical_iff] at hh
  rcases hh with ⟨hM, hN⟩
  have hMR : (h.M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hdenom' : (h.N : ℝ) - iotabar * (h.M : ℝ) ≠ 0 := by
    intro h0; apply hdenom; linarith
  simp only [computationalToBoozer_def, fieldLineLabel_def, boozerHelicityCoord_def,
    hM, hN, ↓reduceIte, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp [hMR, hdenom, hdenom']; ring, by field_simp [hMR, hdenom, hdenom']; ring⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by field_simp [hMR, hdenom, hdenom']; ring, by field_simp [hMR, hdenom, hdenom']; ring⟩

/-- Unified coordinate inversion equivalence across all three helicity classes under the single
non-resonance condition $N - M\iotabar \neq 0$. -/
theorem computationalToBoozer_iff {h : Helicity} {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0) (α hval θB ζB : ℝ) :
    computationalToBoozer h iotabar α hval = (θB, ζB) ↔
      fieldLineLabel h iotabar θB ζB = α ∧ boozerHelicityCoord h θB ζB = hval := by
  obtain ⟨hnd, _, hN0⟩ := Helicity.isNonDegenerate_of_nonResonant hdenom
  rcases h.trichotomy hnd with hp | ht | hh
  · exact computationalToBoozer_poloidal_iff hp iotabar α hval θB ζB
  · have hN : h.N = 0 := ((Helicity.isToroidal_iff h).mp ht).2
    exact computationalToBoozer_toroidal_iff ht (hN0 hN).2 α hval θB ζB
  · exact computationalToBoozer_helical_iff hh hdenom α hval θB ζB

/-! ## Model Boozer Coordinates, Contour Closure, and Straight $B_{\max}$ Contours -/

/-- Boozer coordinates $(\theta_B(\rho, \eta, \alpha), \zeta_B(\rho, \eta, \alpha))$ obtained by
composing the computational helicity coordinate $h(\rho, \eta, \alpha)$ (Eq. 2.7) with the inverse
coordinate mapping (Eqs. 2.12a–c, Section 2.3, line 296). -/
noncomputable def modelBoozerCoords (h : Helicity) (iotabar : ℝ)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) : ℝ × ℝ :=
  computationalToBoozer h iotabar α (compHelicityCoord res x ρ η α)

theorem modelBoozerCoords_def (h : Helicity) (iotabar : ℝ)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBoozerCoords h iotabar res x ρ η α =
      computationalToBoozer h iotabar α (compHelicityCoord res x ρ η α) := by rfl

/-- The computational coordinate $h(\rho, \eta, \alpha)$ is $2\pi$-periodic in the field line
label $\alpha$ (and $2\pi / N_{\mathrm{FP}}$-periodic when $N_{\mathrm{FP}} \neq 0$). -/
theorem compHelicityCoord_periodic_alpha (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ)
    (ρ η α : ℝ) :
    compHelicityCoord res x ρ η (α + 2 * π) = compHelicityCoord res x ρ η α := by
  rw [compHelicityCoord_def, compHelicityCoord_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  rw [fourierMode_add_two_pi]

/-- **Contour-Closure Helicity Property (Section 2, lines 108–116)**:
Under the non-resonance condition $N - M\iotabar \neq 0$, as the field line label $\alpha$
increases by $2\pi$ along a constant-$\eta$ (constant-$B$) contour, the Boozer coordinates
$(\theta_B, \zeta_B)$ shift by $(2\pi N, 2\pi M)$ — closing the contour after $M$ toroidal
and $N$ poloidal turns around the torus. -/
theorem modelBoozerCoords_shift_two_pi_alpha {h : Helicity} {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) (ρ η α : ℝ) :
    modelBoozerCoords h iotabar res x ρ η (α + 2 * π) =
      ((modelBoozerCoords h iotabar res x ρ η α).1 + 2 * π * (h.N : ℝ),
       (modelBoozerCoords h iotabar res x ρ η α).2 + 2 * π * (h.M : ℝ)) := by
  have hp := (computationalToBoozer_iff hdenom α (compHelicityCoord res x ρ η α)
    (modelBoozerCoords h iotabar res x ρ η α).1
    (modelBoozerCoords h iotabar res x ρ η α).2).mp (by rw [modelBoozerCoords_def])
  have hdenom' : (h.N : ℝ) - iotabar * (h.M : ℝ) ≠ 0 := by
    simpa [mul_comm] using hdenom
  have hboozer :
      boozerHelicityCoord h
          ((modelBoozerCoords h iotabar res x ρ η α).1 + 2 * π * (h.N : ℝ))
          ((modelBoozerCoords h iotabar res x ρ η α).2 + 2 * π * (h.M : ℝ)) =
        boozerHelicityCoord h
          (modelBoozerCoords h iotabar res x ρ η α).1
          (modelBoozerCoords h iotabar res x ρ η α).2 := by
    by_cases hM : h.M = 0
    · simp [hM]
    · have hMR : (h.M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
      simp only [boozerHelicityCoord_of_M_ne_zero hM]
      field_simp [hMR]
      ring
  rw [modelBoozerCoords_def, computationalToBoozer_iff hdenom]
  refine ⟨?_, ?_⟩
  · rw [fieldLineLabel_shift_closed_contour h iotabar _ _ hdenom', hp.1]
  · rw [hboozer, hp.2, compHelicityCoord_periodic_alpha]

/-- **Straight $B_{\max}$ Contour Theorem (Section 1, line 54 & Section 2.2, lines 179–185)**:
Under the linear even-mode constraint (Eq. 2.9) and non-resonance $N - M\iotabar \neq 0$, the
mapped $B_{\max}$ contours at $\eta = -\pi/2$ and $\eta = \pi/2$ lie identically on the straight
Boozer lines $h(\theta_B, \zeta_B) = 0$ and $h(\theta_B, \zeta_B) = 2\pi$. -/
theorem modelBoozerCoords_bmax_straight_contour {h : Helicity} {iotabar : ℝ}
    (hdenom : (h.N : ℝ) - (h.M : ℝ) * iotabar ≠ 0)
    {res : CompResolution} {x : ℕ → ℕ → ℤ → ℝ}
    (hbc : EvenModeBoundaryConstraint res x) (ρ α : ℝ) :
    boozerHelicityCoord h
      (modelBoozerCoords h iotabar res x ρ (-(π / 2)) α).1
      (modelBoozerCoords h iotabar res x ρ (-(π / 2)) α).2 = 0 ∧
    boozerHelicityCoord h
      (modelBoozerCoords h iotabar res x ρ (π / 2) α).1
      (modelBoozerCoords h iotabar res x ρ (π / 2) α).2 = 2 * π := by
  obtain ⟨hneg, hpos⟩ := compHelicityCoord_boundary_of_evenModeConstraint hbc ρ α
  have h1 := (computationalToBoozer_iff hdenom α
    (compHelicityCoord res x ρ (-(π / 2)) α)
    (modelBoozerCoords h iotabar res x ρ (-(π / 2)) α).1
    (modelBoozerCoords h iotabar res x ρ (-(π / 2)) α).2).mp (by rw [modelBoozerCoords_def])
  have h2 := (computationalToBoozer_iff hdenom α
    (compHelicityCoord res x ρ (π / 2) α)
    (modelBoozerCoords h iotabar res x ρ (π / 2) α).1
    (modelBoozerCoords h iotabar res x ρ (π / 2) α).2).mp (by rw [modelBoozerCoords_def])
  exact ⟨h1.2.trans hneg, h2.2.trans hpos⟩

/-! ## Section 2.4: Amplitude Bound and Single-Valuedness of $h(\rho, \eta, \alpha)$ -/

/-- Weighted $\ell^1$ amplitude sum $\sum_{l, m, n} m |x_{lmn}|$ controlling the $\eta$-derivative
of $h(\rho, \eta, \alpha)$ (Section 2.4, line 318). -/
noncomputable def etaDerivSumBound (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Iic res.Lρ,
    ∑ m ∈ Finset.Iic res.Mη,
      ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ), (m : ℝ) * |x l m n|

theorem etaDerivSumBound_def (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ) :
    etaDerivSumBound res x =
      ∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ), (m : ℝ) * |x l m n| := by rfl

/-- Exact partial derivative $\frac{\partial h}{\partial \eta}(\rho, \eta, \alpha)$ of the
computational coordinate expansion (Eq. 2.7). -/
theorem hasDerivAt_compHelicityCoord_eta (res : CompResolution) (x : ℕ → ℕ → ℤ → ℝ)
    (ρ α η : ℝ) :
    HasDerivAt (fun η' => compHelicityCoord res x ρ η' α)
      (2 - ∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
            x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
              fourierMode (n * (res.NFP : ℤ)) α) η := by
  have hlin : HasDerivAt (fun η' : ℝ => 2 * η' + π) 2 η := by
    simpa using ((hasDerivAt_id η).const_mul (2 : ℝ)).add_const π
  have hterm : ∀ l m (n : ℤ),
      HasDerivAt
        (fun η' : ℝ => x l m n * chebyshevRadialBasis l ρ * fourierMode (m : ℤ) η' *
          fourierMode (n * (res.NFP : ℤ)) α)
        (-(x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
          fourierMode (n * (res.NFP : ℤ)) α)) η := by
    intro l m n
    have h1 : HasDerivAt (fun η' : ℝ => (m : ℝ) * η') (m : ℝ) η := by
      simpa using (hasDerivAt_id η).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun η' : ℝ => Real.cos ((m : ℝ) * η'))
        (-Real.sin ((m : ℝ) * η) * (m : ℝ)) η :=
      (Real.hasDerivAt_cos ((m : ℝ) * η)).comp η h1
    have h2' : HasDerivAt (fun η' : ℝ => fourierMode (m : ℤ) η')
        (-Real.sin ((m : ℝ) * η) * (m : ℝ)) η := by
      simpa [fourierMode_natCast] using h2
    have h3 := (h2'.const_mul (x l m n * chebyshevRadialBasis l ρ)).mul_const
      (fourierMode (n * (res.NFP : ℤ)) α)
    have hval :
        x l m n * chebyshevRadialBasis l ρ * (-Real.sin ((m : ℝ) * η) * (m : ℝ)) *
          fourierMode (n * (res.NFP : ℤ)) α =
        -(x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
          fourierMode (n * (res.NFP : ℤ)) α) := by ring
    rw [hval] at h3
    exact h3
  have hsum : HasDerivAt
      (fun η' =>
        ∑ l ∈ Finset.Iic res.Lρ,
          ∑ m ∈ Finset.Iic res.Mη,
            ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
              x l m n * chebyshevRadialBasis l ρ * fourierMode (m : ℤ) η' *
                fourierMode (n * (res.NFP : ℤ)) α)
      (∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
            -(x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
              fourierMode (n * (res.NFP : ℤ)) α)) η := by
    exact HasDerivAt.fun_sum fun l _ =>
      HasDerivAt.fun_sum fun m _ =>
        HasDerivAt.fun_sum fun n _ => hterm l m n
  have htot := hlin.add hsum
  have hneg :
      2 + ∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
            -(x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
              fourierMode (n * (res.NFP : ℤ)) α) =
      2 - ∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
            x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
              fourierMode (n * (res.NFP : ℤ)) α := by
    simp only [Finset.sum_neg_distrib]
    ring
  rw [hneg] at htot
  have hfun : (fun η' => compHelicityCoord res x ρ η' α) =
      (fun η' : ℝ => 2 * η' + π) +
        (fun η' =>
          ∑ l ∈ Finset.Iic res.Lρ,
            ∑ m ∈ Finset.Iic res.Mη,
              ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
                x l m n * chebyshevRadialBasis l ρ * fourierMode (m : ℤ) η' *
                  fourierMode (n * (res.NFP : ℤ)) α) := by
    ext η'
    exact compHelicityCoord_def res x ρ η' α
  rw [hfun]
  exact htot

/-- **Single-Valuedness Monotonicity Criterion (Section 2.4, line 318)**:
Whenever the coefficient amplitude sum satisfies $\sum_{l,m,n} m |x_{lmn}| < 2$, on every flux
surface $\rho \in [0, 1]$ and every field line $\alpha$, the derivative $\partial h / \partial \eta$
is strictly positive everywhere, so $\eta \mapsto h(\rho, \eta, \alpha)$ is strictly increasing. -/
theorem compHelicityCoord_strictMono_eta
    {res : CompResolution} {x : ℕ → ℕ → ℤ → ℝ}
    (hamp : etaDerivSumBound res x < 2)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) :
    StrictMono (fun η => compHelicityCoord res x ρ η α) := by
  refine strictMono_of_deriv_pos fun η => ?_
  have hd := hasDerivAt_compHelicityCoord_eta res x ρ α η
  rw [hd.deriv]
  have hle :
      |∑ l ∈ Finset.Iic res.Lρ,
        ∑ m ∈ Finset.Iic res.Mη,
          ∑ n ∈ Finset.Icc (-(res.Nα : ℤ)) (res.Nα : ℤ),
            x l m n * chebyshevRadialBasis l ρ * ((m : ℝ) * Real.sin ((m : ℝ) * η)) *
              fourierMode (n * (res.NFP : ℤ)) α| ≤ etaDerivSumBound res x := by
    rw [etaDerivSumBound_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast]
    have hT : |chebyshevRadialBasis l ρ| ≤ 1 := chebyshevRadialBasis_abs_le_one l hρ
    have hS : |Real.sin ((m : ℝ) * η)| ≤ 1 := Real.abs_sin_le_one _
    have hF : |fourierMode (n * (res.NFP : ℤ)) α| ≤ 1 := fourierMode_abs_le_one _ _
    have h1 : |x l m n| * |chebyshevRadialBasis l ρ| ≤ |x l m n| :=
      mul_le_of_le_one_right (abs_nonneg _) hT
    have h2 : (m : ℝ) * |Real.sin ((m : ℝ) * η)| ≤ (m : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hS
    have h3 : |x l m n| * |chebyshevRadialBasis l ρ| * ((m : ℝ) * |Real.sin ((m : ℝ) * η)|) ≤
        |x l m n| * (m : ℝ) :=
      mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
    have h4 :
        |x l m n| * |chebyshevRadialBasis l ρ| * ((m : ℝ) * |Real.sin ((m : ℝ) * η)|) *
          |fourierMode (n * (res.NFP : ℤ)) α| ≤ |x l m n| * (m : ℝ) :=
      (mul_le_of_le_one_right (by positivity) hF).trans h3
    linarith
  have habs := (abs_le.mp hle).2
  linarith

/-- **Single-Valued Bijection Theorem (Section 2.4, line 318 & Eq. 2.9)**:
Under the amplitude bound $\sum_{l,m,n} m |x_{lmn}| < 2$ and the even-mode boundary constraint
(Eq. 2.9), on every flux surface $\rho \in [0, 1]$ and every field line $\alpha$, the map
$\eta \mapsto h(\rho, \eta, \alpha)$ is a bijection from $[-\pi/2, \pi/2]$ onto $[0, 2\pi]$. -/
theorem compHelicityCoord_bijOn_Icc
    {res : CompResolution} {x : ℕ → ℕ → ℤ → ℝ}
    (hamp : etaDerivSumBound res x < 2)
    (hbc : EvenModeBoundaryConstraint res x)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) :
    Set.BijOn (fun η => compHelicityCoord res x ρ η α)
      (Set.Icc (-(π / 2)) (π / 2)) (Set.Icc 0 (2 * π)) := by
  have hmono := compHelicityCoord_strictMono_eta hamp hρ α
  obtain ⟨hneg, hpos⟩ := compHelicityCoord_boundary_of_evenModeConstraint hbc ρ α
  have hcont : Continuous (fun η => compHelicityCoord res x ρ η α) :=
    continuous_iff_continuousAt.mpr fun η =>
      (hasDerivAt_compHelicityCoord_eta res x ρ α η).continuousAt
  refine ⟨?_, hmono.injective.injOn, ?_⟩
  · intro η hη
    exact ⟨hneg ▸ hmono.monotone hη.1, hpos ▸ hmono.monotone hη.2⟩
  · have hivt := intermediate_value_Icc (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)
      hcont.continuousOn
    rwa [hneg, hpos] at hivt

end

end Papers.arxiv_2305_08026

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Hamiltonians
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Momentum-Space Spin Ladder Operators, Commutators, and Bloch Wall States

Formalizes the momentum-$\ell$ spin raising and lowering operators $\widehat{S}^\pm_\ell$, their
adjoints and symmetry conjugations, first and double commutators with $H^{\mathrm{FM}}(T_L)$,
Bloch wall states, single-magnon spin-wave dispersion, and iterated commutator expansions from
Sections 2–4 of Heson, Starr, and Thornton (`arXiv:2307.12773v1`).

## Main declarations

* `qRoot`, `fourierPhase`, `fourier_orthogonality`: primitive root $q_L = e^{2\pi i/L}$,
  $1$-based phases $e^{2\pi i \ell(\alpha+1)/L}$, and discrete Fourier orthogonality.
* `widehatSpinPlus`, `widehatSpinMinus`, `reflectionOp_spinFlipOp_conj_widehatSpinPlus`,
  `shiftedReflectFlipOp_conj_widehatSpinPlus`: momentum ladder operators and conjugations.
* `commutatorOp_widehatSpinPlus_ringHamiltonian`,
  `doubleCommutator_widehatSpinMinus_widehatSpinPlus_ringHamiltonian`,
  `doubleCommutator_widehatSpinPlus_ringHamiltonian`,
  `doubleCommutator_widehatSpinPlus_ringHamiltonian_fourier`: commutators with
  $H^{\mathrm{FM}}(T_L)$.
* `blochWallState`, `blochWallApproxEnergy`,
  `commutatorOp_ringHamiltonian_widehatSpinMinus_allUp`,
  `commutatorOp_ringHamiltonian_widehatSpinPlus_allDown`,
  `hamiltonian_pow_expansion`, `commutator_pow_expansion`: Bloch walls, 1-magnon dispersion, and
  iterated commutator expansions.

## Formalization Notes

* Section 2 (lines 708–709): with $1$-based phases, $\mathcal{R}\mathcal{F}\widehat{S}^+_\ell
  \mathcal{F}\mathcal{R} = e^{2\pi i\ell/L}\widehat{S}^-_{-\ell}$; conjugating by
  $U = \mathcal{T}\mathcal{R}\mathcal{F}$ eliminates the extra phase.
* Section 4 (lines 1341–1342): the Fourier double commutator requires $1/L$ and $i$ in
  $e^{-2\pi i m/L}$.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

/-! ### Momentum phases and discrete Fourier orthogonality -/

section MomentumPhases

/-- The primitive $L$-th root of unity $q_L = e^{2\pi i / L}$ (Section 2, line 779). -/
noncomputable def qRoot (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))

/-- Definitional unfolding of `qRoot`. -/
lemma qRoot_def (L : ℕ) : qRoot L = Complex.exp (2 * Real.pi * Complex.I / (L : ℂ)) := by rfl

/-- Integer powers of $q_L$: $q_L^\ell = e^{2\pi i \ell / L}$. -/
lemma qRoot_zpow (L : ℕ) (ℓ : ℤ) :
    (qRoot L) ^ ℓ = Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ)) := by
  rw [qRoot_def, ← Complex.exp_int_mul]; congr 1; ring

/-- The $1$-based lattice Fourier phase $e^{2\pi i \ell (\alpha + 1) / L}$ for
$\alpha \in \mathrm{Fin}\,L$, matching $\sum_{\alpha=1}^L e^{2\pi i \ell\alpha / L} S^\pm_\alpha$
in Section 2, line 499. -/
noncomputable def fourierPhase (L : ℕ) (ℓ : ℤ) (α : Fin L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((α.val + 1 : ℕ) : ℂ) / (L : ℂ))

/-- Definitional unfolding of `fourierPhase`. -/
lemma fourierPhase_def (L : ℕ) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L ℓ α =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((α.val + 1 : ℕ) : ℂ) / (L : ℂ)) := by
  rfl

/-- Expression of `fourierPhase` as an integer power of `qRoot L`. -/
lemma fourierPhase_eq_qRoot_zpow (L : ℕ) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L ℓ α = (qRoot L) ^ (ℓ * (α.val + 1 : ℤ)) := by
  rw [fourierPhase_def, qRoot_zpow]; congr 1; push_cast; ring

/-- At zero momentum $\ell = 0$, every Fourier phase equals $1$. -/
@[simp]
lemma fourierPhase_zero (L : ℕ) (α : Fin L) : fourierPhase L 0 α = 1 := by
  simp [fourierPhase_def]

/-- Complex conjugation negates the momentum index of `fourierPhase`. -/
lemma star_fourierPhase (L : ℕ) (ℓ : ℤ) (α : Fin L) :
    star (fourierPhase L ℓ α) = fourierPhase L (-ℓ) α := by
  rw [fourierPhase_def, fourierPhase_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [map_ofNat, Complex.conj_ofReal]

/-- Opposite-momentum Fourier phases at the same site multiply to $1$. -/
lemma fourierPhase_mul_neg (L : ℕ) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L (-ℓ) α * fourierPhase L ℓ α = 1 := by
  rw [fourierPhase_def, fourierPhase_def, ← Complex.exp_add]
  convert Complex.exp_zero using 2; push_cast; ring

/-- Lattice cyclic shift multiplies `fourierPhase L ℓ` by $e^{2\pi i \ell / L}$ for $L > 0$. -/
lemma fourierPhase_finRotate {L : ℕ} (hL : 0 < L) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L ℓ (finRotate L α) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ)) * fourierPhase L ℓ α := by
  cases L with
  | zero => omega
  | succ m =>
    have hLne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [fourierPhase_def, fourierPhase_def, ← Complex.exp_add]
    by_cases hlast : α = Fin.last m
    · subst hlast; rw [finRotate_last]
      have hexp : 2 * Real.pi * Complex.I * (ℓ : ℂ) / ((m + 1 : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * (ℓ : ℂ) * (((Fin.last m).val + 1 : ℕ) : ℂ) /
            ((m + 1 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * (ℓ : ℂ) * (((0 : Fin (m + 1)).val + 1 : ℕ) : ℂ) /
            ((m + 1 : ℕ) : ℂ) + (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [Fin.val_last, Fin.val_zero]; field_simp [hLne]; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · congr 1; rw [coe_finRotate_of_ne_last hlast]; push_cast; ring

/-- Site reversal sends `fourierPhase L ℓ` to $e^{2\pi i\ell/L}$ times `fourierPhase L (-ℓ)`. -/
lemma fourierPhase_revPerm {L : ℕ} (hL : 0 < L) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L ℓ (Fin.revPerm α) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ)) * fourierPhase L (-ℓ) α := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  rw [fourierPhase_def, fourierPhase_def, ← Complex.exp_add]
  have hval : (((Fin.revPerm α).val + 1 : ℕ) : ℂ) + ((α.val + 1 : ℕ) : ℂ) = (L : ℂ) + 1 := by
    exact_mod_cast (show ((Fin.revPerm α).val + 1 : ℕ) + (α.val + 1) = L + 1 by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
  have hexp : 2 * Real.pi * Complex.I * (ℓ : ℂ) * (((Fin.revPerm α).val + 1 : ℕ) : ℂ) / (L : ℂ) =
      (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ) +
        2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) * ((α.val + 1 : ℕ) : ℂ) / (L : ℂ)) +
        (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsub : (((Fin.revPerm α).val + 1 : ℕ) : ℂ) = (L : ℂ) + 1 - ((α.val + 1 : ℕ) : ℂ) := by
      linear_combination hval
    rw [hsub]; push_cast; field_simp [hLne]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifted reversal `(finRotate L).symm ∘ Fin.revPerm` negates the momentum index of
`fourierPhase` without any extra phase factor. -/
lemma fourierPhase_shiftedRev {L : ℕ} (hL : 0 < L) (ℓ : ℤ) (α : Fin L) :
    fourierPhase L ℓ ((finRotate L).symm (Fin.revPerm α)) = fourierPhase L (-ℓ) α := by
  have h1 := fourierPhase_finRotate hL ℓ ((finRotate L).symm (Fin.revPerm α))
  rw [Equiv.apply_symm_apply, fourierPhase_revPerm hL ℓ α] at h1
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1.symm

/-- Trigonometric identity $(1 - q_L^\ell) + (1 - q_L^{-\ell}) = 4 \sin^2(\pi\ell/L)$. -/
lemma one_sub_qRoot_add_inv (L : ℕ) (ℓ : ℤ) :
    (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) +
      (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))) =
      (4 * Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2 : ℝ) := by
  set θ : ℝ := Real.pi * (ℓ : ℝ) / (L : ℝ)
  have h1 : 2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ) =
      ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, Real.cos_two_mul', Real.cos_sq']
  push_cast; ring

/-- Trigonometric identity $(1 - q_L^\ell)(1 - q_L^{-\ell}) = 4 \sin^2(\pi\ell/L)$. -/
lemma one_sub_qRoot_mul_inv (L : ℕ) (ℓ : ℤ) :
    (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))) =
      (4 * Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2 : ℝ) := by
  have hprod : Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  rw [← one_sub_qRoot_add_inv L ℓ]
  linear_combination hprod

/-- Discrete Fourier orthogonality on the $L$-site ring: for $L > 0$ and $\alpha, \beta \in
\mathrm{Fin}\,L$,
$\sum_{m=0}^{L-1} e^{2\pi i m (\beta - \alpha - 1)/L} =
L\,\delta_{\beta, \mathrm{finRotate}\,L\,\alpha}$. -/
lemma fourier_orthogonality {L : ℕ} (hL : 0 < L) (α β : Fin L) :
    ∑ m : Fin L, Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
        ((β.val : ℂ) - (α.val : ℂ) - 1) / (L : ℂ)) =
      if β = finRotate L α then (L : ℂ) else 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((β.val : ℂ) - (α.val : ℂ) - 1) / (L : ℂ))
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hterm : ∀ m : Fin L, Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
      ((β.val : ℂ) - (α.val : ℂ) - 1) / (L : ℂ)) = z ^ m.val := fun m ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ z ^ m)]
  split_ifs with h
  · subst h
    have hz1 : z = 1 := by
      cases L with
      | zero => omega
      | succ n =>
        dsimp only [z]
        by_cases hlast : α = Fin.last n
        · subst hlast; rw [finRotate_last]
          have hexp : 2 * Real.pi * Complex.I *
              (((0 : Fin (n + 1)).val : ℂ) - ((Fin.last n).val : ℂ) - 1) / ((n + 1 : ℕ) : ℂ) =
              ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            simp only [Fin.val_zero, Fin.val_last]; push_cast; field_simp [hLne]; ring
          rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
        · rw [coe_finRotate_of_ne_last hlast]; convert Complex.exp_zero using 2; push_cast; ring
    simp [hz1]
  · have hzne : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : (((β.val : ℤ) - (α.val : ℤ) - 1 : ℤ) : ℂ) = ((k * (L : ℤ) : ℤ) : ℂ) := by
        have hmul : 2 * Real.pi * Complex.I * ((β.val : ℂ) - (α.val : ℂ) - 1) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (L : ℂ) := by
          simpa [div_mul_cancel₀ _ hLne] using congrArg (· * (L : ℂ)) hk
        push_cast
        exact mul_left_cancel₀ h2piI (by linear_combination hmul)
      have hZ : (β.val : ℤ) - (α.val : ℤ) - 1 = k * (L : ℤ) := Int.cast_inj.mp hC
      cases L with
      | zero => omega
      | succ n =>
        have hα : (α.val : ℤ) ≤ n := by omega
        have hβ : (β.val : ℤ) ≤ n := by omega
        have hk_cases : k = 0 ∨ k = -1 := by
          by_contra hne
          have : 1 ≤ k ∨ k ≤ -2 := by omega
          have h0α : (0 : ℤ) ≤ α.val := Nat.cast_nonneg _
          have h0β : (0 : ℤ) ≤ β.val := Nat.cast_nonneg _
          have h0n : (0 : ℤ) ≤ n := Nat.cast_nonneg _
          push_cast at hZ
          rcases this with hge | hle <;> nlinarith
        rcases hk_cases with rfl | rfl
        · have hne_last : α ≠ Fin.last n := fun hlast ↦ by
            subst hlast; simp only [Fin.val_last] at hZ; omega
          exact h (Fin.ext (by rw [coe_finRotate_of_ne_last hne_last]; omega))
        · have hlast : α = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hlast
          simp only [Fin.val_last] at hZ
          exact h (by rw [finRotate_last]; apply Fin.ext; simp only [Fin.val_zero]; omega)
    have hzL : z ^ L = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (L : ℂ) *
          (2 * Real.pi * Complex.I * ((β.val : ℂ) - (α.val : ℂ) - 1) / (L : ℂ)) =
          (((β.val : ℤ) - (α.val : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hzL, sub_self])).resolve_right
      (sub_ne_zero.mpr hzne)

end MomentumPhases

/-! ### Momentum-$\ell$ spin ladder operators and symmetry conjugations -/

section MomentumOperators

/-- Momentum-$\ell$ spin raising operator
$\widehat{S}^+_\ell = \sum_{\alpha=1}^L e^{2\pi i \ell\alpha/L} S^+_\alpha$
(Section 2, line 499). -/
noncomputable def widehatSpinPlus (L : ℕ) (ℓ : ℤ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, fourierPhase L ℓ α • spinPlus α

/-- Momentum-$\ell$ spin lowering operator
$\widehat{S}^-_\ell = \sum_{\alpha=1}^L e^{2\pi i \ell\alpha/L} S^-_\alpha$
(Section 2, line 499). -/
noncomputable def widehatSpinMinus (L : ℕ) (ℓ : ℤ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, fourierPhase L ℓ α • spinMinus α

/-- Definitional unfolding of `widehatSpinPlus`. -/
lemma widehatSpinPlus_def (L : ℕ) (ℓ : ℤ) :
    widehatSpinPlus L ℓ = ∑ α : Fin L, fourierPhase L ℓ α • spinPlus α := by rfl

/-- Definitional unfolding of `widehatSpinMinus`. -/
lemma widehatSpinMinus_def (L : ℕ) (ℓ : ℤ) :
    widehatSpinMinus L ℓ = ∑ α : Fin L, fourierPhase L ℓ α • spinMinus α := by rfl

/-- At zero momentum, $\widehat{S}^+_0 = S^+_{\mathrm{tot}}$. -/
@[simp]
lemma widehatSpinPlus_zero (L : ℕ) : widehatSpinPlus L 0 = totalSpinPlus L := by
  simp [widehatSpinPlus_def, totalSpinPlus_def]

/-- At zero momentum, $\widehat{S}^-_0 = S^-_{\mathrm{tot}}$. -/
@[simp]
lemma widehatSpinMinus_zero (L : ℕ) : widehatSpinMinus L 0 = totalSpinMinus L := by
  simp [widehatSpinMinus_def, totalSpinMinus_def]

/-- Inner-product adjoint relation $\langle \widehat{S}^+_\ell \varphi, \psi \rangle =
\langle \varphi, \widehat{S}^-_{-\ell} \psi \rangle$. -/
lemma inner_widehatSpinPlus_left (L : ℕ) (ℓ : ℤ) (φ ψ : QubitSpace L) :
    ⟪widehatSpinPlus L ℓ φ, ψ⟫_ℂ = ⟪φ, widehatSpinMinus L (-ℓ) ψ⟫_ℂ := by
  simp only [widehatSpinPlus_def, widehatSpinMinus_def, LinearMap.sum_apply, LinearMap.smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [inner_spinPlus_left, ← Complex.star_def, star_fourierPhase]

/-- Inner-product adjoint relation $\langle \widehat{S}^-_\ell \varphi, \psi \rangle =
\langle \varphi, \widehat{S}^+_{-\ell} \psi \rangle$. -/
lemma inner_widehatSpinMinus_left (L : ℕ) (ℓ : ℤ) (φ ψ : QubitSpace L) :
    ⟪widehatSpinMinus L ℓ φ, ψ⟫_ℂ = ⟪φ, widehatSpinPlus L (-ℓ) ψ⟫_ℂ := by
  have h := inner_widehatSpinPlus_left L (-ℓ) ψ φ
  rw [neg_neg] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- Operator adjoint identity $(\widehat{S}^+_\ell)^* = \widehat{S}^-_{-\ell}$
(Section 2, line 704). -/
@[simp]
lemma adjoint_widehatSpinPlus (L : ℕ) (ℓ : ℤ) :
    LinearMap.adjoint (widehatSpinPlus L ℓ) = widehatSpinMinus L (-ℓ) := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_widehatSpinPlus_left]

/-- Operator adjoint identity $(\widehat{S}^-_\ell)^* = \widehat{S}^+_{-\ell}$. -/
@[simp]
lemma adjoint_widehatSpinMinus (L : ℕ) (ℓ : ℤ) :
    LinearMap.adjoint (widehatSpinMinus L ℓ) = widehatSpinPlus L (-ℓ) := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_widehatSpinMinus_left]

private lemma commutatorOp_weighted_sum_zero {L : ℕ} (c d : Fin L → ℂ)
    (T : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L) (hT : ∀ α β, T α ∘ₗ T β = T β ∘ₗ T α) :
    commutatorOp (∑ α : Fin L, c α • T α) (∑ β : Fin L, d β • T β) = 0 := by
  rw [commutatorOp_def, linearMap_sum_comp, linearMap_sum_comp]
  simp_rw [linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun β α ↦ (d β * c α) • (T β ∘ₗ T α))]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
    rw [mul_comm (d β), hT β α, sub_self]

/-- All momentum raising operators commute pairwise:
$[\widehat{S}^+_k, \widehat{S}^+_\ell] = 0$ (Section 4, line 1366). -/
lemma commutatorOp_widehatSpinPlus (L : ℕ) (k ℓ : ℤ) :
    commutatorOp (widehatSpinPlus L k) (widehatSpinPlus L ℓ) = 0 :=
  commutatorOp_weighted_sum_zero _ _ spinPlus spinPlus_comm

/-- All momentum lowering operators commute pairwise:
$[\widehat{S}^-_k, \widehat{S}^-_\ell] = 0$. -/
lemma commutatorOp_widehatSpinMinus (L : ℕ) (k ℓ : ℤ) :
    commutatorOp (widehatSpinMinus L k) (widehatSpinMinus L ℓ) = 0 :=
  commutatorOp_weighted_sum_zero _ _ spinMinus spinMinus_comm

/-- Exact conjugation of $\widehat{S}^+_\ell$ by $\mathcal{R}\mathcal{F}$ for even $L > 0$:
$\mathcal{R}\mathcal{F}\widehat{S}^+_\ell\mathcal{F}\mathcal{R} =
e^{2\pi i\ell/L}\widehat{S}^-_{-\ell}$ (correcting the omitted phase factor in Section 2,
lines 708–709). -/
theorem reflectionOp_spinFlipOp_conj_widehatSpinPlus {L : ℕ} (hL : Even L) (hL0 : 0 < L) (ℓ : ℤ) :
    reflectionOp L ∘ₗ spinFlipOp L ∘ₗ widehatSpinPlus L ℓ ∘ₗ spinFlipOp L ∘ₗ reflectionOp L =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ)) • widehatSpinMinus L (-ℓ) := by
  rw [widehatSpinPlus_def, widehatSpinMinus_def, Finset.smul_sum]
  simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.comp_smul, LinearMap.smul_comp]
  have hterm : ∀ α : Fin L,
      reflectionOp L ∘ₗ spinFlipOp L ∘ₗ spinPlus α ∘ₗ spinFlipOp L ∘ₗ reflectionOp L =
        spinMinus (Fin.revPerm α) := fun α ↦ by
    have h1 : reflectionOp L ∘ₗ spinFlipOp L ∘ₗ spinPlus α =
        spinMinus (Fin.revPerm α) ∘ₗ reflectionOp L ∘ₗ spinFlipOp L := by
      rw [spinFlipOp_comp_spinPlus, ← LinearMap.comp_assoc, reflectionOp_def,
        permOp_comp_spinMinus, LinearMap.comp_assoc]
    calc
      reflectionOp L ∘ₗ spinFlipOp L ∘ₗ spinPlus α ∘ₗ spinFlipOp L ∘ₗ reflectionOp L
          = (reflectionOp L ∘ₗ spinFlipOp L ∘ₗ spinPlus α) ∘ₗ
              (spinFlipOp L ∘ₗ reflectionOp L) := by simp only [LinearMap.comp_assoc]
      _ = spinMinus (Fin.revPerm α) ∘ₗ reflectionOp L ∘ₗ
            (spinFlipOp L ∘ₗ spinFlipOp L) ∘ₗ reflectionOp L := by
            rw [h1]; simp only [LinearMap.comp_assoc]
      _ = spinMinus (Fin.revPerm α) := by
            rw [spinFlipOp_comp_self_of_even hL, LinearMap.id_comp, reflectionOp_comp_self,
              LinearMap.comp_id]
  simp_rw [hterm]
  rw [← Equiv.sum_comp Fin.revPerm (fun β ↦ fourierPhase L ℓ β • spinMinus (Fin.revPerm β))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fourierPhase_revPerm hL0 ℓ α, smul_smul]; simp

/-- Repaired exact conjugation of $\widehat{S}^+_\ell$ by the self-adjoint unitary
$U = \mathcal{T}\mathcal{R}\mathcal{F}$ for even $L > 0$:
$U \widehat{S}^+_\ell U = \widehat{S}^-_{-\ell}$. -/
theorem shiftedReflectFlipOp_conj_widehatSpinPlus {L : ℕ} (hL : Even L) (hL0 : 0 < L) (ℓ : ℤ) :
    shiftedReflectFlipOp L ∘ₗ widehatSpinPlus L ℓ ∘ₗ shiftedReflectFlipOp L =
      widehatSpinMinus L (-ℓ) := by
  let σ : Equiv.Perm (Fin L) := (finRotate L).symm * Fin.revPerm
  have hσ_invol : ∀ β : Fin L, σ (σ β) = β := fun β ↦ by
    change (finRotate L).symm (Fin.revPerm ((finRotate L).symm (Fin.revPerm β))) = β
    have hb := revPerm_finRotate L ((finRotate L).symm (Fin.revPerm β))
    rw [Equiv.apply_symm_apply] at hb
    have h' := congrArg (finRotate L) hb
    rw [Equiv.apply_symm_apply] at h'
    rw [← h', Equiv.symm_apply_apply]; simp
  have hU : shiftedReflectFlipOp L = permOp σ ∘ₗ spinFlipOp L := by
    rw [shiftedReflectFlipOp_def, translationOp_def, reflectionOp_def, ← LinearMap.comp_assoc,
      ← permOp_mul]
  rw [widehatSpinPlus_def, widehatSpinMinus_def]
  simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.comp_smul, LinearMap.smul_comp]
  have hterm : ∀ α : Fin L,
      shiftedReflectFlipOp L ∘ₗ spinPlus α ∘ₗ shiftedReflectFlipOp L = spinMinus (σ α) := fun α ↦ by
    have hcomm : shiftedReflectFlipOp L ∘ₗ spinPlus α =
        spinMinus (σ α) ∘ₗ shiftedReflectFlipOp L := by
      rw [hU, LinearMap.comp_assoc, spinFlipOp_comp_spinPlus, ← LinearMap.comp_assoc,
        permOp_comp_spinMinus, LinearMap.comp_assoc]
    rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc,
      shiftedReflectFlipOp_comp_self_of_even hL, LinearMap.comp_id]
  simp_rw [hterm]
  rw [← Equiv.sum_comp σ (fun β ↦ fourierPhase L ℓ β • spinMinus (σ β))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hσ_invol α]
  exact congrArg (· • spinMinus α) (fourierPhase_shiftedRev hL0 ℓ α)

end MomentumOperators

/-! ### First and double commutators with `ringHamiltonian` -/

section HamiltonianCommutators

private lemma commutatorOp_of_comm {H : Type*} [AddCommGroup H] [Module ℂ H]
    {A B : H →ₗ[ℂ] H} (h : A ∘ₗ B = B ∘ₗ A) : commutatorOp A B = 0 := by
  rw [commutatorOp_def, h, sub_self]

private lemma commutatorOp_antisymm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : H →ₗ[ℂ] H) : commutatorOp A B = -commutatorOp B A := by
  simp [commutatorOp_def]

private lemma commutatorOp_sub_right {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B C : H →ₗ[ℂ] H) :
    commutatorOp A (B - C) = commutatorOp A B - commutatorOp A C := by
  simp only [commutatorOp_def, LinearMap.comp_sub, LinearMap.sub_comp]; abel

private lemma commutatorOp_smul_left {H : Type*} [AddCommGroup H] [Module ℂ H]
    (c : ℂ) (A B : H →ₗ[ℂ] H) : commutatorOp (c • A) B = c • commutatorOp A B := by
  simp only [commutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

private lemma commutatorOp_smul_right {H : Type*} [AddCommGroup H] [Module ℂ H]
    (c : ℂ) (A B : H →ₗ[ℂ] H) : commutatorOp A (c • B) = c • commutatorOp A B := by
  simp only [commutatorOp_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

private lemma commutatorOp_comp_right {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B C : H →ₗ[ℂ] H) :
    commutatorOp A (B ∘ₗ C) = commutatorOp A B ∘ₗ C + B ∘ₗ commutatorOp A C := by
  simp only [commutatorOp_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel

private lemma commutatorOp_sum_left {ι H : Type*} [AddCommGroup H] [Module ℂ H]
    (s : Finset ι) (f : ι → H →ₗ[ℂ] H) (B : H →ₗ[ℂ] H) :
    commutatorOp (∑ i ∈ s, f i) B = ∑ i ∈ s, commutatorOp (f i) B := by
  rw [commutatorOp_def, linearMap_sum_comp, linearMap_comp_sum, ← Finset.sum_sub_distrib]; rfl

private lemma commutatorOp_sum_right' {ι H : Type*} [AddCommGroup H] [Module ℂ H]
    (s : Finset ι) (A : H →ₗ[ℂ] H) (f : ι → H →ₗ[ℂ] H) :
    commutatorOp A (∑ i ∈ s, f i) = ∑ i ∈ s, commutatorOp A (f i) := by
  rw [commutatorOp_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_sub_distrib]; rfl

private lemma commutatorOp_spinPlus_heisenbergBond_left {L : ℕ} {α β : Fin L} (h : α ≠ β) :
    commutatorOp (spinPlus α) (heisenbergBond α β) =
      spinPlus α ∘ₗ spinZ β - spinZ α ∘ₗ spinPlus β := by
  rw [heisenbergBond_eq_ladder]
  have hid : commutatorOp (spinPlus α) LinearMap.id = 0 := by simp [commutatorOp_def]
  have hzp : commutatorOp (spinPlus α) (spinZ α) = -spinPlus α := by
    rw [commutatorOp_antisymm, commutatorOp_spinZ_spinPlus_same]
  simp only [commutatorOp_sub_right, commutatorOp_smul_right, commutatorOp_comp_right, hid, hzp,
    commutatorOp_of_comm (spinZ_spinPlus_comm h.symm).symm,
    commutatorOp_of_comm (spinPlus_spinMinus_comm h),
    commutatorOp_of_comm (spinPlus_comm α β), commutatorOp_of_comm rfl,
    commutatorOp_spinPlus_spinMinus_same, LinearMap.zero_comp, LinearMap.comp_zero,
    LinearMap.neg_comp, LinearMap.smul_comp, smul_zero, add_zero, zero_sub, sub_zero, neg_neg,
    smul_smul]
  norm_num

private lemma commutatorOp_spinPlus_heisenbergBond_of_ne {L : ℕ} {α β γ : Fin L}
    (hγα : γ ≠ α) (hγβ : γ ≠ β) :
    commutatorOp (spinPlus γ) (heisenbergBond α β) = 0 := by
  rw [heisenbergBond_eq_ladder]
  have hid : commutatorOp (spinPlus γ) LinearMap.id = 0 := by simp [commutatorOp_def]
  simp only [commutatorOp_sub_right, commutatorOp_smul_right, commutatorOp_comp_right, hid,
    commutatorOp_of_comm (spinZ_spinPlus_comm hγα.symm).symm,
    commutatorOp_of_comm (spinZ_spinPlus_comm hγβ.symm).symm,
    commutatorOp_of_comm (spinPlus_comm γ α), commutatorOp_of_comm (spinPlus_comm γ β),
    commutatorOp_of_comm (spinPlus_spinMinus_comm hγα),
    commutatorOp_of_comm (spinPlus_spinMinus_comm hγβ),
    LinearMap.zero_comp, LinearMap.comp_zero, smul_zero, add_zero, sub_zero]

/-- First commutator of $\widehat{S}^+_k$ with the spin-ring Hamiltonian $H^{\mathrm{FM}}(T_L)$
for $L \ge 2$ (Section 4, lines 1323–1327). -/
theorem commutatorOp_widehatSpinPlus_ringHamiltonian {L : ℕ} (hL : 2 ≤ L) (k : ℤ) :
    commutatorOp (widehatSpinPlus L k) (ringHamiltonian L) =
      ∑ α : Fin L, (fourierPhase L k α - fourierPhase L k (finRotate L α)) •
        (spinPlus α ∘ₗ spinZ (finRotate L α) - spinZ α ∘ₗ spinPlus (finRotate L α)) := by
  rw [ringHamiltonian_def, commutatorOp_sum_right']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hne : α ≠ finRotate L α := finRotate_ne_self (by omega) α
  have hright : commutatorOp (spinPlus (finRotate L α)) (heisenbergBond α (finRotate L α)) =
      -(spinPlus α ∘ₗ spinZ (finRotate L α) - spinZ α ∘ₗ spinPlus (finRotate L α)) := by
    rw [heisenbergBond_comm, commutatorOp_spinPlus_heisenbergBond_left hne.symm,
      ← spinZ_spinPlus_comm hne, spinZ_spinPlus_comm hne.symm, neg_sub]
  rw [widehatSpinPlus_def, commutatorOp_sum_left]
  simp_rw [commutatorOp_smul_left]
  rw [Finset.sum_eq_add α (finRotate L α) hne
    (fun γ _ ⟨hγα, hγβ⟩ ↦ by rw [commutatorOp_spinPlus_heisenbergBond_of_ne hγα hγβ, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ α) h)
    (fun h ↦ absurd (Finset.mem_univ (finRotate L α)) h)]
  rw [commutatorOp_spinPlus_heisenbergBond_left hne, hright, smul_neg, ← sub_eq_add_neg,
    ← sub_smul]

private lemma commutatorOp_spinMinus_bondComm_left {L : ℕ} {α β : Fin L} (h : α ≠ β) :
    commutatorOp (spinMinus α) (spinPlus α ∘ₗ spinZ β - spinZ α ∘ₗ spinPlus β) =
      -((2 : ℂ) • (spinZ α ∘ₗ spinZ β)) - spinMinus α ∘ₗ spinPlus β := by
  have hmp : commutatorOp (spinMinus α) (spinPlus α) = -((2 : ℂ) • spinZ α) := by
    rw [commutatorOp_antisymm, commutatorOp_spinPlus_spinMinus_same]
  have hmz : commutatorOp (spinMinus α) (spinZ α) = spinMinus α := by
    rw [commutatorOp_antisymm, commutatorOp_spinZ_spinMinus_same, neg_neg]
  simp only [commutatorOp_sub_right, commutatorOp_comp_right, hmp, hmz,
    commutatorOp_of_comm (spinZ_spinMinus_comm h.symm).symm,
    commutatorOp_of_comm (spinPlus_spinMinus_comm h.symm).symm,
    LinearMap.comp_zero, LinearMap.neg_comp, LinearMap.smul_comp, add_zero]

private lemma commutatorOp_spinMinus_bondComm_right {L : ℕ} {α β : Fin L} (h : α ≠ β) :
    commutatorOp (spinMinus β) (spinPlus α ∘ₗ spinZ β - spinZ α ∘ₗ spinPlus β) =
      (2 : ℂ) • (spinZ α ∘ₗ spinZ β) + spinPlus α ∘ₗ spinMinus β := by
  have hmp : commutatorOp (spinMinus β) (spinPlus β) = -((2 : ℂ) • spinZ β) := by
    rw [commutatorOp_antisymm, commutatorOp_spinPlus_spinMinus_same]
  have hmz : commutatorOp (spinMinus β) (spinZ β) = spinMinus β := by
    rw [commutatorOp_antisymm, commutatorOp_spinZ_spinMinus_same, neg_neg]
  simp only [commutatorOp_sub_right, commutatorOp_comp_right, hmp, hmz,
    commutatorOp_of_comm (spinPlus_spinMinus_comm h).symm,
    commutatorOp_of_comm (spinZ_spinMinus_comm h).symm,
    LinearMap.zero_comp, LinearMap.comp_neg, LinearMap.comp_smul, zero_add, sub_neg_eq_add]
  abel

/-- Double commutator $[\widehat{S}^-_{-\ell}, [\widehat{S}^+_\ell, H^{\mathrm{FM}}(T_L)]]$ for
$L \ge 2$ (Equation `eq:DoubleCommFinal`, Section 2, lines 782–786). -/
theorem doubleCommutator_widehatSpinMinus_widehatSpinPlus_ringHamiltonian
    {L : ℕ} (hL : 2 ≤ L) (ℓ : ℤ) :
    commutatorOp (widehatSpinMinus L (-ℓ))
        (commutatorOp (widehatSpinPlus L ℓ) (ringHamiltonian L)) =
      -∑ α : Fin L,
        ((2 * (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ)))) •
            (spinZ α ∘ₗ spinZ (finRotate L α)) +
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) •
            (spinMinus α ∘ₗ spinPlus (finRotate L α)) +
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))) •
            (spinPlus α ∘ₗ spinMinus (finRotate L α))) := by
  have hL0 : 0 < L := by omega
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))
  set qinv : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))
  have hqq : q * qinv = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  rw [commutatorOp_widehatSpinPlus_ringHamiltonian hL ℓ, commutatorOp_sum_right',
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hne : α ≠ finRotate L α := finRotate_ne_self (by omega) α
  rw [commutatorOp_smul_right, widehatSpinMinus_def, commutatorOp_sum_left]
  simp_rw [commutatorOp_smul_left]
  rw [Finset.sum_eq_add α (finRotate L α) hne
    (fun γ _ ⟨hγα, hγβ⟩ ↦ by
      simp only [commutatorOp_sub_right, commutatorOp_comp_right,
        commutatorOp_of_comm (spinPlus_spinMinus_comm hγα.symm).symm,
        commutatorOp_of_comm (spinZ_spinMinus_comm hγβ.symm).symm,
        commutatorOp_of_comm (spinZ_spinMinus_comm hγα.symm).symm,
        commutatorOp_of_comm (spinPlus_spinMinus_comm hγβ.symm).symm,
        LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_self, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ α) h)
    (fun h ↦ absurd (Finset.mem_univ (finRotate L α)) h)]
  rw [commutatorOp_spinMinus_bondComm_left hne, commutatorOp_spinMinus_bondComm_right hne]
  have hpa := fourierPhase_finRotate hL0 ℓ α
  have hma := fourierPhase_finRotate hL0 (-ℓ) α
  have hprod := fourierPhase_mul_neg L ℓ α
  set a : ℂ := fourierPhase L ℓ α - fourierPhase L ℓ (finRotate L α)
  set c₁ : ℂ := fourierPhase L (-ℓ) α
  set c₂ : ℂ := fourierPhase L (-ℓ) (finRotate L α)
  have hZ : a * (-(c₁ * 2) + c₂ * 2) = -(2 * (1 - q) * (1 - qinv)) := by
    simp only [a, c₁, c₂, hpa, hma]; linear_combination -2 * (1 - q) * (1 - qinv) * hprod
  have hMP : a * (-c₁) = -(1 - q) := by
    simp only [a, c₁, hpa]; linear_combination -(1 - q) * hprod
  have hPM : a * c₂ = -(1 - qinv) := by
    simp only [a, c₂, hpa, hma]; linear_combination (1 - q) * qinv * hprod - hqq
  simp only [smul_add, smul_sub, smul_smul, neg_add, ← neg_smul]
  rw [← hZ, ← hMP, ← hPM]
  simp only [mul_add, mul_neg, add_smul, neg_smul]; abel

/-- Sign-flipped form $[\widehat{S}^-_{-\ell}, [H^{\mathrm{FM}}(T_L), \widehat{S}^+_\ell]]$
used in Corollary `cor:Pert` and Corollary `cor:SMA`. -/
theorem doubleCommutator_widehatSpinMinus_ringHamiltonian_widehatSpinPlus
    {L : ℕ} (hL : 2 ≤ L) (ℓ : ℤ) :
    commutatorOp (widehatSpinMinus L (-ℓ))
        (commutatorOp (ringHamiltonian L) (widehatSpinPlus L ℓ)) =
      ∑ α : Fin L,
        ((2 * (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ)))) •
            (spinZ α ∘ₗ spinZ (finRotate L α)) +
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) •
            (spinMinus α ∘ₗ spinPlus (finRotate L α)) +
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))) •
            (spinPlus α ∘ₗ spinMinus (finRotate L α))) := by
  have hanti : commutatorOp (ringHamiltonian L) (widehatSpinPlus L ℓ) =
      (-1 : ℂ) • commutatorOp (widehatSpinPlus L ℓ) (ringHamiltonian L) := by
    rw [commutatorOp_antisymm, neg_one_smul]
  rw [hanti, commutatorOp_smul_right, neg_one_smul,
    doubleCommutator_widehatSpinMinus_widehatSpinPlus_ringHamiltonian hL ℓ, neg_neg]

/-- Double raising commutator $[\widehat{S}^+_\ell, [\widehat{S}^+_k, H^{\mathrm{FM}}(T_L)]]$
in position space for $L \ge 2$ (Section 4, lines 1329–1333). -/
theorem doubleCommutator_widehatSpinPlus_ringHamiltonian {L : ℕ} (hL : 2 ≤ L) (k ℓ : ℤ) :
    commutatorOp (widehatSpinPlus L ℓ)
        (commutatorOp (widehatSpinPlus L k) (ringHamiltonian L)) =
      ∑ α : Fin L,
        ((fourierPhase L k α - fourierPhase L k (finRotate L α)) *
          (fourierPhase L ℓ α - fourierPhase L ℓ (finRotate L α))) •
          (spinPlus α ∘ₗ spinPlus (finRotate L α)) := by
  rw [commutatorOp_widehatSpinPlus_ringHamiltonian hL k, commutatorOp_sum_right']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hne : α ≠ finRotate L α := finRotate_ne_self (by omega) α
  have hzp : ∀ γ : Fin L, commutatorOp (spinPlus γ) (spinZ γ) = -spinPlus γ := fun γ ↦ by
    rw [commutatorOp_antisymm, commutatorOp_spinZ_spinPlus_same]
  have hleft : commutatorOp (spinPlus α)
      (spinPlus α ∘ₗ spinZ (finRotate L α) - spinZ α ∘ₗ spinPlus (finRotate L α)) =
      spinPlus α ∘ₗ spinPlus (finRotate L α) := by
    simp only [commutatorOp_sub_right, commutatorOp_comp_right, hzp,
      commutatorOp_of_comm rfl, commutatorOp_of_comm (spinZ_spinPlus_comm hne.symm).symm,
      commutatorOp_of_comm (spinPlus_comm α (finRotate L α)),
      LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.neg_comp, add_zero, zero_sub, neg_neg]
  have hright : commutatorOp (spinPlus (finRotate L α))
      (spinPlus α ∘ₗ spinZ (finRotate L α) - spinZ α ∘ₗ spinPlus (finRotate L α)) =
      -(spinPlus α ∘ₗ spinPlus (finRotate L α)) := by
    simp only [commutatorOp_sub_right, commutatorOp_comp_right, hzp,
      commutatorOp_of_comm rfl, commutatorOp_of_comm (spinZ_spinPlus_comm hne).symm,
      commutatorOp_of_comm (spinPlus_comm (finRotate L α) α),
      LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.comp_neg, zero_add, sub_zero]
  rw [commutatorOp_smul_right, widehatSpinPlus_def, commutatorOp_sum_left]
  simp_rw [commutatorOp_smul_left]
  rw [Finset.sum_eq_add α (finRotate L α) hne
    (fun γ _ ⟨hγα, hγβ⟩ ↦ by
      simp only [commutatorOp_sub_right, commutatorOp_comp_right,
        commutatorOp_of_comm (spinPlus_comm γ α), commutatorOp_of_comm (spinPlus_comm γ _),
        commutatorOp_of_comm (spinZ_spinPlus_comm hγα.symm).symm,
        commutatorOp_of_comm (spinZ_spinPlus_comm hγβ.symm).symm,
        LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_self, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ α) h)
    (fun h ↦ absurd (Finset.mem_univ (finRotate L α)) h)]
  rw [hleft, hright, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]

/-- Repaired Fourier-space form of
$[\widehat{S}^+_\ell, [\widehat{S}^+_k, H^{\mathrm{FM}}(T_L)]]$ for $L \ge 2$ (restoring the
omitted $1/L$ factor and imaginary unit $i$ in Section 4, lines 1341–1342). -/
theorem doubleCommutator_widehatSpinPlus_ringHamiltonian_fourier
    {L : ℕ} (hL : 2 ≤ L) (k ℓ : ℤ) :
    commutatorOp (widehatSpinPlus L ℓ)
        (commutatorOp (widehatSpinPlus L k) (ringHamiltonian L)) =
      ((1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))) / (L : ℂ)) •
        ∑ m : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (L : ℂ)) •
          (widehatSpinPlus L (m.val : ℤ) ∘ₗ widehatSpinPlus L (k + ℓ - m.val)) := by
  have hL0 : 0 < L := by omega
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_m :
      ∑ m : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (L : ℂ)) •
          (widehatSpinPlus L (m.val : ℤ) ∘ₗ widehatSpinPlus L (k + ℓ - m.val)) =
        ∑ β : Fin L, ((L : ℂ) * (fourierPhase L k β * fourierPhase L ℓ β)) •
          (spinPlus β ∘ₗ spinPlus (finRotate L β)) := by
    have hexpand : ∀ m : Fin L,
        Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (L : ℂ)) •
          (widehatSpinPlus L (m.val : ℤ) ∘ₗ widehatSpinPlus L (k + ℓ - m.val)) =
        ∑ β : Fin L, ∑ α : Fin L, ((fourierPhase L k β * fourierPhase L ℓ β) *
          Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
            ((α.val : ℂ) - (β.val : ℂ) - 1) / (L : ℂ))) •
          (spinPlus α ∘ₗ spinPlus β) := fun m ↦ by
      rw [widehatSpinPlus_def, widehatSpinPlus_def, linearMap_sum_comp]
      simp_rw [linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1; simp only [fourierPhase_def, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ α : Fin L,
        ∑ m : Fin L, ((fourierPhase L k β * fourierPhase L ℓ β) *
            Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) *
              ((α.val : ℂ) - (β.val : ℂ) - 1) / (L : ℂ))) • (spinPlus α ∘ₗ spinPlus β) =
          if α = finRotate L β then
            ((L : ℂ) * (fourierPhase L k β * fourierPhase L ℓ β)) • (spinPlus α ∘ₗ spinPlus β)
          else 0 := fun α ↦ by
      rw [← Finset.sum_smul, ← Finset.mul_sum, fourier_orthogonality hL0 β α]
      split_ifs <;> simp [mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (finRotate L β)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [spinPlus_comm]
  rw [doubleCommutator_widehatSpinPlus_ringHamiltonian hL k ℓ, hsum_m, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul, fourierPhase_finRotate hL0 k α, fourierPhase_finRotate hL0 ℓ α]
  congr 1; field_simp [hLne]

end HamiltonianCommutators

/-! ### Bloch wall states, single-magnon dispersion, and commutator expansions -/

section BlochWallAndExpansions

/-- The Bloch wall trial state
$\Xi_L^{\mathrm{Bloch}}(S) = (\widehat{S}^-_1)^{\lfloor L/2 \rfloor - S}
(\Psi_{1/2,1/2} \otimes \cdots \otimes \Psi_{1/2,1/2})$ from Dhar–Shastry (Section 3,
line 820). -/
noncomputable def blochWallState (L S : ℕ) : QubitSpace L :=
  (widehatSpinMinus L 1 ^ (L / 2 - S)) (ket (fun _ ↦ false))

/-- Definitional unfolding of `blochWallState`. -/
lemma blochWallState_def (L S : ℕ) :
    blochWallState L S = (widehatSpinMinus L 1 ^ (L / 2 - S)) (ket (fun _ ↦ false)) := by rfl

/-- Dhar–Shastry asymptotic Bloch wall energy formula
$\widetilde{E}_L^{\mathrm{Bloch}}(S) = \frac{\pi^2}{2L}\left(1 - \frac{4S^2}{L^2}\right)$
(Section 3, line 829). -/
noncomputable def blochWallApproxEnergy (L S : ℕ) : ℝ :=
  Real.pi ^ 2 / (2 * (L : ℝ)) * (1 - 4 * (S : ℝ) ^ 2 / (L : ℝ) ^ 2)

/-- Definitional unfolding of `blochWallApproxEnergy`. -/
lemma blochWallApproxEnergy_def (L S : ℕ) :
    blochWallApproxEnergy L S =
      Real.pi ^ 2 / (2 * (L : ℝ)) * (1 - 4 * (S : ℝ) ^ 2 / (L : ℝ) ^ 2) := by rfl

private lemma ringHamiltonian_ket_const {L : ℕ} (hL : L ≠ 1) (b : Bool) :
    ringHamiltonian L (ket (fun _ ↦ b)) = 0 := by
  rw [ringHamiltonian_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [heisenbergBond_ket (finRotate_ne_self hL α)]
  have hcomp : (fun _ : Fin L ↦ b) ∘ Equiv.swap α (finRotate L α) = fun _ ↦ b := rfl
  rw [hcomp, sub_self, smul_zero]

private lemma ringHamiltonian_allUp_aux {L : ℕ} (hL : L ≠ 1) :
    ringHamiltonian L (ket (fun _ ↦ false)) = 0 := ringHamiltonian_ket_const hL false

/-- The all-down ferromagnetic ground state $|\downarrow\cdots\downarrow\rangle$ is annihilated by
$H^{\mathrm{FM}}(T_L)$ for $L \ne 1$. -/
lemma ringHamiltonian_allDown {L : ℕ} (hL : L ≠ 1) :
    ringHamiltonian L (ket (fun _ ↦ true)) = 0 := ringHamiltonian_ket_const hL true

/-- Every momentum raising operator $\widehat{S}^+_k$ annihilates the all-up state
$|\uparrow\cdots\uparrow\rangle$. -/
lemma widehatSpinPlus_allUp (L : ℕ) (k : ℤ) :
    widehatSpinPlus L k (ket (fun _ ↦ false)) = 0 := by
  rw [widehatSpinPlus_def, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [LinearMap.smul_apply, spinPlus_ket]; simp

/-- Every momentum lowering operator $\widehat{S}^-_k$ annihilates the all-down state
$|\downarrow\cdots\downarrow\rangle$. -/
lemma widehatSpinMinus_allDown (L : ℕ) (k : ℤ) :
    widehatSpinMinus L k (ket (fun _ ↦ true)) = 0 := by
  rw [widehatSpinMinus_def, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [LinearMap.smul_apply, spinMinus_ket]; simp

/-- Identity from Section 4 (lines 1336–1337) on the all-up state $|\uparrow\cdots\uparrow\rangle$
(both sides vanish since $\widehat{S}^+_k|\uparrow\cdots\uparrow\rangle = 0$; see
`commutatorOp_ringHamiltonian_widehatSpinMinus_allUp` and
`commutatorOp_ringHamiltonian_widehatSpinPlus_allDown` for the nontrivial single-magnon
spin-wave dispersion). -/
lemma commutatorOp_widehatSpinPlus_ringHamiltonian_allUp (L : ℕ) (k : ℤ) :
    commutatorOp (widehatSpinPlus L k) (ringHamiltonian L) (ket (fun _ ↦ false)) =
      ((1 - Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        widehatSpinPlus L k (ket (fun _ ↦ false)) := by
  rw [commutatorOp_apply, widehatSpinPlus_allUp, map_zero, sub_zero, smul_zero]
  by_cases hL : L = 1
  · subst hL
    have hH1 : ringHamiltonian 1 (ket (fun _ ↦ false)) =
        (-(1 / 2 : ℂ)) • ket (fun _ ↦ false) := by
      have hrot : finRotate 1 0 = 0 := Subsingleton.elim _ _
      rw [ringHamiltonian_def, Fin.sum_univ_one, hrot, heisenbergBond_eq_ladder]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.comp_apply, spinZ_ket, spinPlus_ket, spinMinus_ket, bitSpin_false,
        Bool.false_eq_true, ↓reduceIte, map_smul, map_zero, bitFlip_same, Bool.not_false,
        bitFlip_bitFlip, smul_smul, smul_zero, sub_zero, Complex.ofReal_one, mul_one]
      rw [← sub_smul, ← sub_smul]; congr 1; norm_num
    rw [hH1, map_smul, widehatSpinPlus_allUp, smul_zero]
  · rw [ringHamiltonian_allUp_aux hL, map_zero]

private lemma bitFlip_const_comp_swap {L : ℕ} (α β γ : Fin L) (b : Bool) :
    bitFlip γ (fun _ ↦ b) ∘ Equiv.swap α β = bitFlip (Equiv.swap α β γ) (fun _ ↦ b) := by
  funext i
  by_cases hi : i = Equiv.swap α β γ
  · subst hi; simp [Function.comp_apply, Equiv.swap_apply_self, bitFlip_same]
  · have hne : Equiv.swap α β i ≠ γ := fun heq ↦ hi (by rw [← heq, Equiv.swap_apply_self])
    simp [Function.comp_apply, bitFlip_ne _ hne, bitFlip_ne _ hi]

private lemma ringHamiltonian_ket_bitFlip_const {L : ℕ} (hL : 2 ≤ L) (b : Bool) (γ : Fin L) :
    ringHamiltonian L (ket (bitFlip γ (fun _ ↦ b))) =
      ket (bitFlip γ (fun _ ↦ b)) -
        (1 / 2 : ℂ) • ket (bitFlip (finRotate L γ) (fun _ ↦ b)) -
        (1 / 2 : ℂ) • ket (bitFlip ((finRotate L).symm γ) (fun _ ↦ b)) := by
  have hne : γ ≠ (finRotate L).symm γ := fun h ↦ by
    have h' := congrArg (finRotate L) h; rw [Equiv.apply_symm_apply] at h'
    exact finRotate_ne_self (by omega) γ h'.symm
  rw [ringHamiltonian_def, LinearMap.sum_apply, Finset.sum_eq_add γ ((finRotate L).symm γ) hne
    (fun α _ ⟨hαγ, hαr⟩ ↦ by
      rw [heisenbergBond_ket (finRotate_ne_self (by omega) α), bitFlip_const_comp_swap]
      have hne2 : γ ≠ finRotate L α := fun h ↦ hαr (by rw [h, Equiv.symm_apply_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hαγ.symm hne2, sub_self, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ γ) h)
    (fun h ↦ absurd (Finset.mem_univ ((finRotate L).symm γ)) h)]
  rw [heisenbergBond_ket (finRotate_ne_self (by omega) γ),
    heisenbergBond_ket (finRotate_ne_self (by omega) ((finRotate L).symm γ)),
    bitFlip_const_comp_swap, bitFlip_const_comp_swap, Equiv.apply_symm_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, smul_sub, smul_sub]
  module

private lemma ringHamiltonian_sum_fourierPhase_bitFlip {L : ℕ} (hL : 2 ≤ L) (k : ℤ) (b : Bool) :
    ringHamiltonian L (∑ γ : Fin L, fourierPhase L k γ • ket (bitFlip γ (fun _ ↦ b))) =
      ((1 - Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        ∑ γ : Fin L, fourierPhase L k γ • ket (bitFlip γ (fun _ ↦ b)) := by
  have hL0 : 0 < L := by omega
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))
  set qinv : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)))
  have hqq : qinv * q = 1 := by rw [← Complex.exp_add]; simp
  have hsymm : ∀ γ : Fin L, fourierPhase L k ((finRotate L).symm γ) = qinv * fourierPhase L k γ :=
    fun γ ↦ by
      have h := fourierPhase_finRotate hL0 k ((finRotate L).symm γ)
      rw [Equiv.apply_symm_apply] at h
      calc fourierPhase L k ((finRotate L).symm γ)
          = qinv * (q * fourierPhase L k ((finRotate L).symm γ)) := by
            rw [← mul_assoc, hqq, one_mul]
        _ = qinv * fourierPhase L k γ := by rw [← h]
  have hcos : (1 : ℂ) - (1 / 2 : ℂ) * qinv - (1 / 2 : ℂ) * q =
      ((1 - Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) : ℝ) : ℂ) := by
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
    have hq : q = Complex.exp ((θ : ℂ) * Complex.I) := by simp only [q, θ]; congr 1; push_cast; ring
    have hqi : qinv = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      simp only [qinv, θ]; congr 1; push_cast; ring
    rw [hq, hqi, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos]; push_cast; ring
  rw [map_sum]
  simp_rw [map_smul, ringHamiltonian_ket_bitFlip_const hL b, smul_sub, smul_smul,
    Finset.sum_sub_distrib]
  have hsum1 : ∑ γ : Fin L,
      (fourierPhase L k γ * (1 / 2 : ℂ)) • ket (bitFlip (finRotate L γ) (fun _ ↦ b)) =
      ∑ γ : Fin L, ((1 / 2 : ℂ) * qinv * fourierPhase L k γ) • ket (bitFlip γ (fun _ ↦ b)) := by
    rw [← Equiv.sum_comp (finRotate L).symm
      (fun γ ↦ (fourierPhase L k γ * (1 / 2 : ℂ)) • ket (bitFlip (finRotate L γ) (fun _ ↦ b)))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Equiv.apply_symm_apply, hsymm γ]; congr 1; ring
  have hsum2 : ∑ γ : Fin L,
      (fourierPhase L k γ * (1 / 2 : ℂ)) • ket (bitFlip ((finRotate L).symm γ) (fun _ ↦ b)) =
      ∑ γ : Fin L, ((1 / 2 : ℂ) * q * fourierPhase L k γ) • ket (bitFlip γ (fun _ ↦ b)) := by
    rw [← Equiv.sum_comp (finRotate L)
      (fun γ ↦ (fourierPhase L k γ * (1 / 2 : ℂ)) •
        ket (bitFlip ((finRotate L).symm γ) (fun _ ↦ b)))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Equiv.symm_apply_apply, fourierPhase_finRotate hL0 k γ]; congr 1; ring
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← sub_smul, ← sub_smul, smul_smul, ← hcos]; congr 1; ring

/-- Single-magnon spin-wave dispersion on the all-up ferromagnetic ground state for $L \ge 2$:
$[H^{\mathrm{FM}}(T_L), \widehat{S}^-_k] |\uparrow\cdots\uparrow\rangle =
(1 - \cos(2\pi k/L))\,\widehat{S}^-_k |\uparrow\cdots\uparrow\rangle$. -/
theorem commutatorOp_ringHamiltonian_widehatSpinMinus_allUp {L : ℕ} (hL : 2 ≤ L) (k : ℤ) :
    commutatorOp (ringHamiltonian L) (widehatSpinMinus L k) (ket (fun _ ↦ false)) =
      ((1 - Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        widehatSpinMinus L k (ket (fun _ ↦ false)) := by
  have hvec : widehatSpinMinus L k (ket (fun _ ↦ false)) =
      ∑ γ : Fin L, fourierPhase L k γ • ket (bitFlip γ (fun _ ↦ false)) := by
    rw [widehatSpinMinus_def, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [LinearMap.smul_apply, spinMinus_ket]; simp
  rw [commutatorOp_apply, ringHamiltonian_allUp_aux (by omega), map_zero, sub_zero, hvec,
    ringHamiltonian_sum_fourierPhase_bitFlip hL k false]

/-- Dual single-magnon spin-wave dispersion on the all-down ferromagnetic ground state for
$L \ge 2$:
$[H^{\mathrm{FM}}(T_L), \widehat{S}^+_k] |\downarrow\cdots\downarrow\rangle =
(1 - \cos(2\pi k/L))\,\widehat{S}^+_k |\downarrow\cdots\downarrow\rangle$. -/
theorem commutatorOp_ringHamiltonian_widehatSpinPlus_allDown {L : ℕ} (hL : 2 ≤ L) (k : ℤ) :
    commutatorOp (ringHamiltonian L) (widehatSpinPlus L k) (ket (fun _ ↦ true)) =
      ((1 - Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        widehatSpinPlus L k (ket (fun _ ↦ true)) := by
  have hvec : widehatSpinPlus L k (ket (fun _ ↦ true)) =
      ∑ γ : Fin L, fourierPhase L k γ • ket (bitFlip γ (fun _ ↦ true)) := by
    rw [widehatSpinPlus_def, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [LinearMap.smul_apply, spinPlus_ket]; simp
  rw [commutatorOp_apply, ringHamiltonian_allDown (by omega), map_zero, sub_zero, hvec,
    ringHamiltonian_sum_fourierPhase_bitFlip hL k true]

/-- Operator commutator expansion of $H A^n$ (Section 4, lines 1347–1352):
$H A^n = \sum_{r=0}^{n-1} A^r [H, A] A^{n-1-r} + A^n H$. -/
theorem hamiltonian_pow_expansion {L : ℕ} (H A : QubitSpace L →ₗ[ℂ] QubitSpace L) (n : ℕ) :
    H ∘ₗ (A ^ n) =
      (∑ r ∈ Finset.range n, (A ^ r) ∘ₗ commutatorOp H A ∘ₗ (A ^ (n - 1 - r))) + (A ^ n) ∘ₗ H := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    have hstep : H ∘ₗ A = commutatorOp H A + A ∘ₗ H := by rw [commutatorOp_def, sub_add_cancel]
    have hApow : A ∘ₗ (A ^ m) = A ^ (m + 1) := by rw [pow_succ', Module.End.mul_eq_comp]
    have hpow : H ∘ₗ (A ^ (m + 1)) = commutatorOp H A ∘ₗ (A ^ m) + A ∘ₗ (H ∘ₗ (A ^ m)) := by
      rw [← hApow, ← LinearMap.comp_assoc, hstep, LinearMap.add_comp, LinearMap.comp_assoc]
    rw [hpow, ih, LinearMap.comp_add, linearMap_comp_sum, ← add_assoc, ← LinearMap.comp_assoc,
      hApow]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : m - (r + 1) = m - 1 - r := by omega
    rw [hexp, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Second-order operator commutator expansion of $A^r [H, A] A^{n-1-r}$ for $r < n$
(Section 4, lines 1357–1364):
$A^r [H, A] A^{n-1-r} = \sum_{s=0}^{n-r-2} A^{r+s} [[H, A], A] A^{n-2-r-s} + A^{n-1} [H, A]$. -/
theorem commutator_pow_expansion {L : ℕ} (H A : QubitSpace L →ₗ[ℂ] QubitSpace L)
    (n r : ℕ) (hr : r < n) :
    (A ^ r) ∘ₗ commutatorOp H A ∘ₗ (A ^ (n - 1 - r)) =
      (∑ s ∈ Finset.range (n - 1 - r),
        (A ^ (r + s)) ∘ₗ commutatorOp (commutatorOp H A) A ∘ₗ (A ^ (n - 2 - r - s))) +
      (A ^ (n - 1)) ∘ₗ commutatorOp H A := by
  have hmul : ∀ a b : ℕ, (A ^ a) ∘ₗ (A ^ b) = A ^ (a + b) := fun a b ↦ by
    rw [pow_add, Module.End.mul_eq_comp]
  have hexp := hamiltonian_pow_expansion (commutatorOp H A) A (n - 1 - r)
  rw [hexp, LinearMap.comp_add, linearMap_comp_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hidx : n - 1 - r - 1 - s = n - 2 - r - s := by omega
    rw [hidx, ← LinearMap.comp_assoc, hmul]
  · have hidx : r + (n - 1 - r) = n - 1 := by omega
    rw [← LinearMap.comp_assoc, hmul, hidx]

end BlochWallAndExpansions

end Papers.arxiv_2307_12773

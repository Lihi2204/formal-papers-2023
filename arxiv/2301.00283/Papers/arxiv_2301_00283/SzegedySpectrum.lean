module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2301_00283.JacobiSpectrum

/-!
# Spectral Decomposition of Szegedy's Discrete-Time Quantum Walk on the Path Graph

Establishes the complete spectral theory of Szegedy's discrete-time quantum walk step operator
`U = S * C` (`B.dtqwStep`) and time-evolution operator `U_DTQW(t) = (S * C)^t` (`B.dtqwOp t`) from
Section 3 of Yusuke Ide, `arXiv:2301.00283v1`:

1. Lifts each real orthonormal Jacobi eigenvector `v_ℓ` (`B.jacobiEigVec ℓ`) to the unit coin-space
   ket `|v̄_ℓ⟩` (`B.liftedEigVec ℓ`), proving the boundary-interior sum decomposition.
2. Proves the algebraic Szegedy reflection identities `C |v̄_ℓ⟩ = |v̄_ℓ⟩` and
   `C S |v̄_ℓ⟩ = 2 λ_ℓ |v̄_ℓ⟩ - S |v̄_ℓ⟩`, together with the resulting action of `U = S C` and
   inner-product formulas on `span{|v̄_ℓ⟩, S |v̄_ℓ⟩}`.
3. Constructs the active eigenvalues `μ_0 = 1`, `μ_{±ℓ} = exp(±i arccos λ_ℓ)` (`0 < ℓ < n`), and
   `μ_n = -1` and matching eigenvectors `|u_0⟩`, `|u_{±ℓ}⟩`, `|u_n⟩`, proving eigenvector
   equations, squared norms `2(1 - λ_ℓ^2)`, mutual orthogonality, and pairwise distinctness
   (simplicity) of all `2n` eigenvalues on the active arc subspace.
4. Establishes the spectral decomposition of `B.dtqwOp t` both on the full `2(n + 1)`-dimensional
   vertex-coin space (accounting for the two unused reflecting-boundary basis kets `(0, L)` and
   `(n, R)`) and on the `2n`-dimensional active arc subspace `B.arcProj` containing the initial
   state `|0⟩ ⊗ |R⟩`, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00283.BirthDeathChain.liftedEigVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.liftedEigVec_eq_piecewise`: lifted Jacobi kets
  `|v̄_ℓ⟩`.
- `Papers.arxiv_2301_00283.BirthDeathChain.coinOp_mulVec_liftedEigVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.coinOp_mulVec_shiftOp_liftedEigVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwStep_mulVec_liftedEigVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwStep_mulVec_shiftOp_liftedEigVec`.
- `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigZero`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigPos`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigNeg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigLast`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigVecZero`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigVecPos`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigVecNeg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.szegedyEigVecLast`.
- `Papers.arxiv_2301_00283.BirthDeathChain.arcProj`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwOp_mul_arcProj`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwOp_eq_sum_proj`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwOp_mulVec_init`.

## Source correspondence

- `main.tex`: Section 3 (, lines 358–401).

## Formalization Notes

- Display equation on lines 360–371 of `main.tex` omits the time
  exponent `t` on the eigenvalues `μ_0^t`, `μ_{±ℓ}^t`, `μ_n^t` in the spectral decomposition of
  `U_DTQW(t)` and omits the two stationary boundary kets `|0⟩ ⊗ |L⟩` and `|n⟩ ⊗ |R⟩` outside the
  `2n`-dimensional active arc subspace; formalized with exact `t`-th powers on both `B.arcProj`
  (`dtqwOp_mul_arcProj`) and the full space (`dtqwOp_eq_sum_proj`).
- Line 386 of `main.tex` writes `|u_{n-1}⟩ = |v̄_{n-1}⟩` for the
  `μ_n = -1` eigenstate instead of `|u_n⟩ = |v̄_n⟩`; repaired in `szegedyEigVecLast`.
-/

public section

namespace Papers.arxiv_2301_00283

namespace BirthDeathChain

open Matrix

private theorem vecMulVec_mulVec_complex {ι : Type*} [Fintype ι]
    (u v w : ι → ℂ) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem dotProduct_star_self_eq_zero_complex {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : star v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hre := congrArg Complex.re h
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
  have hterm : ∀ j : ι, (star (v j) * v j).re = ‖v j‖ ^ 2 := fun j ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm] at hre
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖v j‖)).mp hre i
    (Finset.mem_univ i)

private theorem star_pi_single_one {ι : Type*} [DecidableEq ι] (p : ι) :
    star (Pi.single p (1 : ℂ) : ι → ℂ) = (Pi.single p (1 : ℂ) : ι → ℂ) := by
  ext q; by_cases h : q = p <;> simp [h]

private theorem sum_fin_zero_interior_last {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → M) :
    ∑ ℓ : Fin (n + 1), g ℓ =
      g 0 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n), g ℓ) +
        g (Fin.last n) := by
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv : (0 : ℕ) = n := congrArg Fin.val h; omega
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin (n + 1)))]
  have hmem_last : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add ((Finset.univ : Finset (Fin (n + 1))).erase 0) g hmem_last]
  have hfilter : ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase (Fin.last n) =
      Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n) := by
    ext ℓ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have h1' : (ℓ : ℕ) ≠ n := fun h ↦ h1 (Fin.ext h)
      have h2' : (ℓ : ℕ) ≠ 0 := fun h ↦ h2 (Fin.ext h)
      have hlt := ℓ.isLt; omega
    · rintro rfl; simp at h2
    · rintro rfl; simp at h1
  rw [hfilter, add_assoc]

section LiftedEigVec

variable {n : ℕ} (B : BirthDeathChain n)

theorem phiVec_zero_left : B.phiVec 0 .L = 0 := by
  rw [phiVec_left, B.left_zero, Real.sqrt_zero, Complex.ofReal_zero]

theorem phiVec_zero_right : B.phiVec 0 .R = 1 := by
  rw [phiVec_right, B.right_zero, Real.sqrt_one, Complex.ofReal_one]

theorem phiVec_last_left : B.phiVec (Fin.last n) .L = 1 := by
  rw [phiVec_left, B.left_last, Real.sqrt_one, Complex.ofReal_one]

theorem phiVec_last_right : B.phiVec (Fin.last n) .R = 0 := by
  rw [phiVec_right, B.right_last, Real.sqrt_zero, Complex.ofReal_zero]

/-- Lifted ket `|v̄_ℓ⟩` in `Fin (n + 1) × CoinDir → ℂ` associated with the `ℓ`-th Jacobi
eigenvector `B.jacobiEigVec ℓ`. -/
noncomputable def liftedEigVec (ℓ : Fin (n + 1)) (p : Fin (n + 1) × CoinDir) : ℂ :=
  (B.jacobiEigVec ℓ p.1 : ℂ) * B.phiVec p.1 p.2

/-- Unapplied definitional formula for `liftedEigVec`. -/
theorem liftedEigVec_def (ℓ : Fin (n + 1)) :
    B.liftedEigVec ℓ = fun p ↦ (B.jacobiEigVec ℓ p.1 : ℂ) * B.phiVec p.1 p.2 := by
  funext p; rw [liftedEigVec]

/-- Coordinate evaluation of `liftedEigVec` at `(j, d)`. -/
@[simp]
theorem liftedEigVec_apply (ℓ j : Fin (n + 1)) (d : CoinDir) :
    B.liftedEigVec ℓ (j, d) = (B.jacobiEigVec ℓ j : ℂ) * B.phiVec j d := by
  rw [liftedEigVec]

theorem liftedEigVec_zero_left (ℓ : Fin (n + 1)) : B.liftedEigVec ℓ (0, .L) = 0 := by
  rw [liftedEigVec_apply, B.phiVec_zero_left, mul_zero]

theorem liftedEigVec_zero_right (ℓ : Fin (n + 1)) :
    B.liftedEigVec ℓ (0, .R) = (B.jacobiEigVec ℓ 0 : ℂ) := by
  rw [liftedEigVec_apply, B.phiVec_zero_right, mul_one]

theorem liftedEigVec_last_left (ℓ : Fin (n + 1)) :
    B.liftedEigVec ℓ (Fin.last n, .L) = (B.jacobiEigVec ℓ (Fin.last n) : ℂ) := by
  rw [liftedEigVec_apply, B.phiVec_last_left, mul_one]

theorem liftedEigVec_last_right (ℓ : Fin (n + 1)) :
    B.liftedEigVec ℓ (Fin.last n, .R) = 0 := by
  rw [liftedEigVec_apply, B.phiVec_last_right, mul_zero]

/-- Piecewise decomposition
`|v̄_ℓ⟩ = v_ℓ(0)|0⟩⊗|R⟩ + ∑_{0 < j < n} v_ℓ(j)|j⟩⊗|φ_j⟩ + v_ℓ(n)|n⟩⊗|L⟩`. -/
theorem liftedEigVec_eq_piecewise (ℓ : Fin (n + 1)) :
    B.liftedEigVec ℓ =
      (B.jacobiEigVec ℓ 0 : ℂ) • Pi.single (0, CoinDir.R) 1 +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n),
          (B.jacobiEigVec ℓ j : ℂ) •
            (fun p : Fin (n + 1) × CoinDir ↦ if p.1 = j then B.phiVec j p.2 else 0)) +
        (B.jacobiEigVec ℓ (Fin.last n) : ℂ) • Pi.single (Fin.last n, CoinDir.L) 1 := by
  ext ⟨k, d⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  by_cases hk0 : (k : ℕ) = 0
  · have hk : k = 0 := Fin.ext hk0; subst hk
    have hklast : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
      B.ne_zero_n (congrArg Fin.val h).symm
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n),
        (B.jacobiEigVec ℓ j : ℂ) * (if (0 : Fin (n + 1)) = j then B.phiVec j d else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        have hne : (0 : Fin (n + 1)) ≠ j := fun h ↦ by rw [← h] at hj; simp at hj
        simp [hne]
    rw [hsum, add_zero]
    cases d
    · rw [B.liftedEigVec_zero_left]; simp [hklast]
    · rw [B.liftedEigVec_zero_right]; simp [hklast]
  · by_cases hkn : (k : ℕ) = n
    · have hk : k = Fin.last n := Fin.ext hkn; subst hk
      have hklast : Fin.last n ≠ (0 : Fin (n + 1)) := fun h ↦
        B.ne_zero_n (congrArg Fin.val h)
      have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ 0 < (j : ℕ) ∧ (j : ℕ) < n),
          (B.jacobiEigVec ℓ j : ℂ) *
            (if Fin.last n = j then B.phiVec j d else 0)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          have hne : Fin.last n ≠ j := fun h ↦ by
            have hv : n = (j : ℕ) := congrArg Fin.val h; omega
          simp [hne]
      rw [hsum, add_zero]
      cases d
      · rw [B.liftedEigVec_last_left]; simp [hklast]
      · rw [B.liftedEigVec_last_right]; simp [hklast]
    · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk0
      have hk_lt : (k : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn
      have hk_ne0 : (k, d) ≠ ((0 : Fin (n + 1)), CoinDir.R) :=
        fun h ↦ hk0 (by simpa using congrArg (fun p : Fin (n + 1) × CoinDir ↦ (p.1 : ℕ)) h)
      have hk_nelast : (k, d) ≠ (Fin.last n, CoinDir.L) :=
        fun h ↦ hkn (by simpa using congrArg (fun p : Fin (n + 1) × CoinDir ↦ (p.1 : ℕ)) h)
      rw [Pi.single_eq_of_ne hk_ne0, Pi.single_eq_of_ne hk_nelast, mul_zero, mul_zero,
        zero_add, add_zero, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos, hk_lt⟩))

end LiftedEigVec

section CoinAndShiftAction

/-- Coordinate evaluation of `shiftOp n *ᵥ w` via `shiftPerm n`. -/
@[simp]
theorem shiftOp_mulVec_apply (n : ℕ) (w : Fin (n + 1) × CoinDir → ℂ)
    (p : Fin (n + 1) × CoinDir) :
    (shiftOp n *ᵥ w) p = w (shiftPerm n p) := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (shiftPerm n p)]
  · simp [shiftOp_apply, shiftPerm_involutive n p]
  · intro q _ hq
    have hne : p ≠ shiftPerm n q := fun h ↦ hq (by simpa [h] using (shiftPerm_involutive n q).symm)
    rw [shiftOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

variable {n : ℕ} (B : BirthDeathChain n)

/-- Coordinate evaluation of `B.coinOp *ᵥ w` via the local coin matrix `B.localCoin j`. -/
theorem coinOp_mulVec_apply (w : Fin (n + 1) × CoinDir → ℂ) (j : Fin (n + 1)) (d : CoinDir) :
    (B.coinOp *ᵥ w) (j, d) = (B.localCoin j *ᵥ fun e ↦ w (j, e)) d := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [mulVec, dotProduct, B.coinOp_apply]
  · intro k _ hk
    exact Finset.sum_eq_zero fun e _ ↦ by simp [B.coinOp_apply, hk.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Every local coin operator fixes `B.phiVec j`. -/
@[simp]
theorem localCoin_mulVec_phiVec (j : Fin (n + 1)) :
    B.localCoin j *ᵥ B.phiVec j = B.phiVec j := by
  rw [B.localCoin_def]
  split_ifs
  · simp
  · rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec_complex, B.dotProduct_star_phiVec j,
      one_smul, one_mulVec]
    ext d; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Global coin invariance `C |v̄_ℓ⟩ = |v̄_ℓ⟩`. -/
@[simp]
theorem coinOp_mulVec_liftedEigVec (ℓ : Fin (n + 1)) :
    B.coinOp *ᵥ B.liftedEigVec ℓ = B.liftedEigVec ℓ := by
  ext ⟨j, d⟩
  rw [B.coinOp_mulVec_apply]
  have hslice : (fun e ↦ B.liftedEigVec ℓ (j, e)) = (B.jacobiEigVec ℓ j : ℂ) • B.phiVec j := by
    ext e; simp
  rw [hslice, mulVec_smul, B.localCoin_mulVec_phiVec j]; simp

theorem shiftOp_mulVec_liftedEigVec_zero_left (ℓ : Fin (n + 1)) :
    (shiftOp n *ᵥ B.liftedEigVec ℓ) (0, .L) = 0 := by
  simp [B.phiVec_zero_left]

theorem shiftOp_mulVec_liftedEigVec_zero_right (ℓ : Fin (n + 1)) :
    (shiftOp n *ᵥ B.liftedEigVec ℓ) (0, .R) =
      (B.jacobiEig ℓ : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) := by
  rw [shiftOp_mulVec_apply, shiftPerm_right_of_lt n B.pos_n, liftedEigVec_apply, phiVec_left]
  have hrec := B.jacobiEigVec_zero_recurrence ℓ
  calc (B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ : ℂ) *
        (Real.sqrt (B.pL ⟨1, by have := B.one_le; omega⟩) : ℂ)
      = ((Real.sqrt (B.pL ⟨1, by have := B.one_le; omega⟩) *
          B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ : ℝ) : ℂ) := by push_cast; ring
    _ = ((B.jacobiEig ℓ * B.jacobiEigVec ℓ 0 : ℝ) : ℂ) := by rw [hrec]
    _ = (B.jacobiEig ℓ : ℂ) * (B.jacobiEigVec ℓ 0 : ℂ) := by push_cast; rfl

theorem shiftOp_mulVec_liftedEigVec_last_left (ℓ : Fin (n + 1)) :
    (shiftOp n *ᵥ B.liftedEigVec ℓ) (Fin.last n, .L) =
      (B.jacobiEig ℓ : ℂ) * (B.jacobiEigVec ℓ (Fin.last n) : ℂ) := by
  rw [shiftOp_mulVec_apply, shiftPerm_left_of_pos n B.pos_n, liftedEigVec_apply, phiVec_right]
  have hrec := B.jacobiEigVec_last_recurrence ℓ
  calc (B.jacobiEigVec ℓ ⟨n - 1, by have := B.one_le; omega⟩ : ℂ) *
        (Real.sqrt (B.pR ⟨n - 1, by have := B.one_le; omega⟩) : ℂ)
      = ((Real.sqrt (B.pR ⟨n - 1, by have := B.one_le; omega⟩) *
          B.jacobiEigVec ℓ ⟨n - 1, by have := B.one_le; omega⟩ : ℝ) : ℂ) := by push_cast; ring
    _ = ((B.jacobiEig ℓ * B.jacobiEigVec ℓ (Fin.last n) : ℝ) : ℂ) := by rw [hrec]
    _ = (B.jacobiEig ℓ : ℂ) * (B.jacobiEigVec ℓ (Fin.last n) : ℂ) := by push_cast; rfl

theorem shiftOp_mulVec_liftedEigVec_last_right (ℓ : Fin (n + 1)) :
    (shiftOp n *ᵥ B.liftedEigVec ℓ) (Fin.last n, .R) = 0 := by
  simp [B.phiVec_last_right]

/-- Szegedy reflection identity `C (S |v̄_ℓ⟩) = 2 λ_ℓ |v̄_ℓ⟩ - S |v̄_ℓ⟩`. -/
theorem coinOp_mulVec_shiftOp_liftedEigVec (ℓ : Fin (n + 1)) :
    B.coinOp *ᵥ (shiftOp n *ᵥ B.liftedEigVec ℓ) =
      (2 * (B.jacobiEig ℓ : ℂ)) • B.liftedEigVec ℓ - shiftOp n *ᵥ B.liftedEigVec ℓ := by
  ext ⟨j, d⟩
  rw [B.coinOp_mulVec_apply]
  by_cases hj0 : (j : ℕ) = 0
  · have hj : j = 0 := Fin.ext hj0; subst hj
    rw [B.localCoin_zero, one_mulVec]
    cases d
    · simp [B.phiVec_zero_left]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, B.liftedEigVec_zero_right,
        B.shiftOp_mulVec_liftedEigVec_zero_right]; ring
  · by_cases hjn : (j : ℕ) = n
    · have hj : j = Fin.last n := Fin.ext hjn; subst hj
      rw [B.localCoin_last, one_mulVec]
      cases d
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, B.liftedEigVec_last_left,
          B.shiftOp_mulVec_liftedEigVec_last_left]; ring
      · simp [B.phiVec_last_right]
    · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
      have hj_lt : (j : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      rw [B.localCoin_interior hj_pos hj_lt, sub_mulVec, smul_mulVec,
        vecMulVec_mulVec_complex, one_mulVec]
      let jm : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
      let jp : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hdot : star (B.phiVec j) ⬝ᵥ (fun e ↦ (shiftOp n *ᵥ B.liftedEigVec ℓ) (j, e)) =
          (B.jacobiEig ℓ : ℂ) * (B.jacobiEigVec ℓ j : ℂ) := by
        simp only [dotProduct, sum_coinDir, Pi.star_apply, phiVec_left, phiVec_right,
          Complex.star_def, Complex.conj_ofReal, shiftOp_mulVec_apply,
          shiftPerm_left_of_pos n hj_pos, shiftPerm_right_of_lt n hj_lt, liftedEigVec_apply]
        have hsqrt1 := Real.sqrt_mul (B.right_nonneg jm) (B.pL j)
        have hsqrt2 := Real.sqrt_mul (B.right_nonneg j) (B.pL jp)
        have hrec := B.jacobiEigVec_interior_recurrence ℓ hj_pos hj_lt
        change Real.sqrt (B.pR jm * B.pL j) * B.jacobiEigVec ℓ jm +
            Real.sqrt (B.pR j * B.pL jp) * B.jacobiEigVec ℓ jp =
            B.jacobiEig ℓ * B.jacobiEigVec ℓ j at hrec
        rw [hsqrt1, hsqrt2] at hrec
        have hrec' : Real.sqrt (B.pL j) * (B.jacobiEigVec ℓ jm * Real.sqrt (B.pR jm)) +
            Real.sqrt (B.pR j) * (B.jacobiEigVec ℓ jp * Real.sqrt (B.pL jp)) =
            B.jacobiEig ℓ * B.jacobiEigVec ℓ j := by linarith [hrec]
        exact_mod_cast hrec'
      rw [hdot]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, liftedEigVec_apply]; ring

/-- Action of `U = S C` on `|v̄_ℓ⟩`: `U |v̄_ℓ⟩ = S |v̄_ℓ⟩`. -/
theorem dtqwStep_mulVec_liftedEigVec (ℓ : Fin (n + 1)) :
    B.dtqwStep *ᵥ B.liftedEigVec ℓ = shiftOp n *ᵥ B.liftedEigVec ℓ := by
  rw [B.dtqwStep_def, ← mulVec_mulVec, B.coinOp_mulVec_liftedEigVec]

/-- Action of `U = S C` on `S |v̄_ℓ⟩`: `U (S |v̄_ℓ⟩) = 2 λ_ℓ S |v̄_ℓ⟩ - |v̄_ℓ⟩`. -/
theorem dtqwStep_mulVec_shiftOp_liftedEigVec (ℓ : Fin (n + 1)) :
    B.dtqwStep *ᵥ (shiftOp n *ᵥ B.liftedEigVec ℓ) =
      (2 * (B.jacobiEig ℓ : ℂ)) • (shiftOp n *ᵥ B.liftedEigVec ℓ) - B.liftedEigVec ℓ := by
  rw [B.dtqwStep_def, ← mulVec_mulVec, B.coinOp_mulVec_shiftOp_liftedEigVec,
    mulVec_sub, mulVec_smul, mulVec_mulVec, shiftOp_mul_self, one_mulVec]

/-- Orthonormality `⟨v̄_ℓ, v̄_m⟩ = δ_{ℓ,m}` of the lifted Jacobi eigenvectors. -/
theorem liftedEigVec_dotProduct (ℓ m : Fin (n + 1)) :
    star (B.liftedEigVec ℓ) ⬝ᵥ B.liftedEigVec m = if ℓ = m then 1 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [Pi.star_apply]
  have hrow : ∀ j : Fin (n + 1),
      (∑ d : CoinDir, star (B.liftedEigVec ℓ (j, d)) * B.liftedEigVec m (j, d)) =
        (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec m j : ℂ) := fun j ↦ by
    calc ∑ d : CoinDir, star (B.liftedEigVec ℓ (j, d)) * B.liftedEigVec m (j, d)
        = (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec m j : ℂ) *
            ∑ d : CoinDir, star (B.phiVec j d) * B.phiVec j d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp only [liftedEigVec_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = (B.jacobiEigVec ℓ j : ℂ) * (B.jacobiEigVec m j : ℂ) := by
            have hphi := B.dotProduct_star_phiVec j
            simp only [dotProduct, Pi.star_apply] at hphi
            rw [hphi, mul_one]
  simp_rw [hrow]
  have hj := B.jacobiEigVec_dotProduct ℓ m
  rw [dotProduct] at hj
  have hjc := congrArg Complex.ofReal hj
  push_cast at hjc
  rw [hjc]; split_ifs <;> rfl

/-- Cross inner product `⟨v̄_ℓ, S v̄_m⟩ = λ_ℓ δ_{ℓ,m}`. -/
theorem liftedEigVec_dotProduct_shiftOp (ℓ m : Fin (n + 1)) :
    star (B.liftedEigVec ℓ) ⬝ᵥ (shiftOp n *ᵥ B.liftedEigVec m) =
      if ℓ = m then (B.jacobiEig ℓ : ℂ) else 0 := by
  set z : ℂ := star (B.liftedEigVec ℓ) ⬝ᵥ (shiftOp n *ᵥ B.liftedEigVec m)
  have h1 : z = 2 * (B.jacobiEig m : ℂ) * (if ℓ = m then 1 else 0) - z := by
    calc z
        = star (B.coinOp *ᵥ B.liftedEigVec ℓ) ⬝ᵥ (shiftOp n *ᵥ B.liftedEigVec m) := by
            rw [B.coinOp_mulVec_liftedEigVec]
      _ = star (B.liftedEigVec ℓ) ⬝ᵥ (B.coinOpᴴ *ᵥ (shiftOp n *ᵥ B.liftedEigVec m)) := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star (B.liftedEigVec ℓ) ⬝ᵥ (B.coinOp *ᵥ (shiftOp n *ᵥ B.liftedEigVec m)) := by
            rw [B.coinOp_isHermitian.eq]
      _ = star (B.liftedEigVec ℓ) ⬝ᵥ
            ((2 * (B.jacobiEig m : ℂ)) • B.liftedEigVec m -
              shiftOp n *ᵥ B.liftedEigVec m) := by
            rw [B.coinOp_mulVec_shiftOp_liftedEigVec]
      _ = 2 * (B.jacobiEig m : ℂ) * (if ℓ = m then 1 else 0) - z := by
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, B.liftedEigVec_dotProduct]
  have h2 : (2 : ℂ) * z = (2 : ℂ) * (if ℓ = m then (B.jacobiEig ℓ : ℂ) else 0) := by
    by_cases hℓm : ℓ = m
    · subst hℓm; simp only [↓reduceIte, mul_one] at h1 ⊢; linear_combination h1
    · simp only [hℓm, ↓reduceIte, mul_zero, zero_sub] at h1 ⊢; linear_combination h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Symmetric cross inner product `⟨S v̄_ℓ, v̄_m⟩ = λ_ℓ δ_{ℓ,m}`. -/
theorem shiftOp_liftedEigVec_dotProduct (ℓ m : Fin (n + 1)) :
    star (shiftOp n *ᵥ B.liftedEigVec ℓ) ⬝ᵥ B.liftedEigVec m =
      if ℓ = m then (B.jacobiEig ℓ : ℂ) else 0 := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (shiftOp_isHermitian n).eq,
    B.liftedEigVec_dotProduct_shiftOp]

/-- Orthonormality `⟨S v̄_ℓ, S v̄_m⟩ = δ_{ℓ,m}` of the shifted Jacobi kets. -/
theorem shiftOp_liftedEigVec_dotProduct_shiftOp (ℓ m : Fin (n + 1)) :
    star (shiftOp n *ᵥ B.liftedEigVec ℓ) ⬝ᵥ (shiftOp n *ᵥ B.liftedEigVec m) =
      if ℓ = m then 1 else 0 := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, (shiftOp_isHermitian n).eq,
    mulVec_mulVec, shiftOp_mul_self, one_mulVec, B.liftedEigVec_dotProduct]

private theorem liftedEigVec_combo_dotProduct (ℓ m : Fin (n + 1)) (α β : ℂ) :
    star (B.liftedEigVec ℓ - α • (shiftOp n *ᵥ B.liftedEigVec ℓ)) ⬝ᵥ
        (B.liftedEigVec m - β • (shiftOp n *ᵥ B.liftedEigVec m)) =
      if ℓ = m then 1 - (star α + β) * (B.jacobiEig ℓ : ℂ) + star α * β else 0 := by
  rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, B.liftedEigVec_dotProduct,
    B.liftedEigVec_dotProduct_shiftOp, B.shiftOp_liftedEigVec_dotProduct,
    B.shiftOp_liftedEigVec_dotProduct_shiftOp]
  by_cases hℓm : ℓ = m
  · subst hℓm; simp only [↓reduceIte, smul_eq_mul]; ring
  · simp [hℓm]

end CoinAndShiftAction

section Eigenpairs

variable {n : ℕ} (B : BirthDeathChain n)

private theorem pow_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) (μ : ℂ) (h : M *ᵥ v = μ • v) (t : ℕ) :
    (M ^ t) *ᵥ v = (μ ^ t) • v := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ', mul_comm]

/-- Ground-state eigenvalue `μ_0 = λ_0 = 1` of Szegedy's walk. -/
noncomputable def szegedyEigZero : ℂ :=
  (B.jacobiEig 0 : ℂ)

/-- Definitional formula for `szegedyEigZero`. -/
theorem szegedyEigZero_def : B.szegedyEigZero = (B.jacobiEig 0 : ℂ) := by
  rw [szegedyEigZero]

@[simp]
theorem szegedyEigZero_eq_one : B.szegedyEigZero = 1 := by
  rw [szegedyEigZero_def, B.jacobiEig_zero, Complex.ofReal_one]

/-- Anti-ferromagnetic eigenvalue `μ_n = λ_n = -1` of Szegedy's walk. -/
noncomputable def szegedyEigLast : ℂ :=
  (B.jacobiEig (Fin.last n) : ℂ)

/-- Definitional formula for `szegedyEigLast`. -/
theorem szegedyEigLast_def : B.szegedyEigLast = (B.jacobiEig (Fin.last n) : ℂ) := by
  rw [szegedyEigLast]

@[simp]
theorem szegedyEigLast_eq_neg_one : B.szegedyEigLast = -1 := by
  rw [szegedyEigLast_def, B.jacobiEig_last, Complex.ofReal_neg, Complex.ofReal_one]

/-- Positive-branch Szegedy eigenvalue `μ_{+ℓ} = exp(i arccos λ_ℓ)`. -/
noncomputable def szegedyEigPos (ℓ : Fin (n + 1)) : ℂ :=
  Complex.exp (Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ))

/-- Negative-branch Szegedy eigenvalue `μ_{-ℓ} = exp(-i arccos λ_ℓ)`. -/
noncomputable def szegedyEigNeg (ℓ : Fin (n + 1)) : ℂ :=
  Complex.exp (-Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ))

/-- Definitional formula for `szegedyEigPos`. -/
theorem szegedyEigPos_def (ℓ : Fin (n + 1)) :
    B.szegedyEigPos ℓ = Complex.exp (Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ)) := by
  rw [szegedyEigPos]

/-- Definitional formula for `szegedyEigNeg`. -/
theorem szegedyEigNeg_def (ℓ : Fin (n + 1)) :
    B.szegedyEigNeg ℓ = Complex.exp (-Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ)) := by
  rw [szegedyEigNeg]

@[simp]
theorem star_szegedyEigPos (ℓ : Fin (n + 1)) :
    star (B.szegedyEigPos ℓ) = B.szegedyEigNeg ℓ := by
  rw [szegedyEigPos_def, szegedyEigNeg_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

@[simp]
theorem star_szegedyEigNeg (ℓ : Fin (n + 1)) :
    star (B.szegedyEigNeg ℓ) = B.szegedyEigPos ℓ := by
  rw [← B.star_szegedyEigPos ℓ, star_star]

@[simp]
theorem szegedyEigPos_re (ℓ : Fin (n + 1)) : (B.szegedyEigPos ℓ).re = B.jacobiEig ℓ := by
  have hbd := abs_le.mp (B.abs_jacobiEig_le_one ℓ)
  rw [szegedyEigPos_def, mul_comm, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hbd.1 hbd.2]

@[simp]
theorem szegedyEigPos_im (ℓ : Fin (n + 1)) :
    (B.szegedyEigPos ℓ).im = Real.sqrt (1 - B.jacobiEig ℓ ^ 2) := by
  rw [szegedyEigPos_def, mul_comm, Complex.exp_ofReal_mul_I_im, Real.sin_arccos]

@[simp]
theorem szegedyEigNeg_re (ℓ : Fin (n + 1)) : (B.szegedyEigNeg ℓ).re = B.jacobiEig ℓ := by
  rw [← B.star_szegedyEigPos ℓ, Complex.star_def, Complex.conj_re, B.szegedyEigPos_re]

@[simp]
theorem szegedyEigNeg_im (ℓ : Fin (n + 1)) :
    (B.szegedyEigNeg ℓ).im = -Real.sqrt (1 - B.jacobiEig ℓ ^ 2) := by
  rw [← B.star_szegedyEigPos ℓ, Complex.star_def, Complex.conj_im, B.szegedyEigPos_im]

@[simp]
theorem norm_szegedyEigPos (ℓ : Fin (n + 1)) : ‖B.szegedyEigPos ℓ‖ = 1 := by
  rw [szegedyEigPos_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem norm_szegedyEigNeg (ℓ : Fin (n + 1)) : ‖B.szegedyEigNeg ℓ‖ = 1 := by
  rw [← B.star_szegedyEigPos ℓ, norm_star, B.norm_szegedyEigPos]

/-- Sum of conjugate Szegedy eigenvalues: `μ_{+ℓ} + μ_{-ℓ} = 2 λ_ℓ`. -/
theorem szegedyEigPos_add_szegedyEigNeg (ℓ : Fin (n + 1)) :
    B.szegedyEigPos ℓ + B.szegedyEigNeg ℓ = 2 * (B.jacobiEig ℓ : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

/-- Difference of conjugate Szegedy eigenvalues:
`μ_{+ℓ} - μ_{-ℓ} = 2 i √(1 - λ_ℓ^2)`. -/
theorem szegedyEigPos_sub_szegedyEigNeg (ℓ : Fin (n + 1)) :
    B.szegedyEigPos ℓ - B.szegedyEigNeg ℓ =
      2 * Complex.I * (Real.sqrt (1 - B.jacobiEig ℓ ^ 2) : ℂ) := by
  apply Complex.ext
  · simp
  · simp; ring

/-- Product of conjugate Szegedy eigenvalues: `μ_{+ℓ} * μ_{-ℓ} = 1`. -/
@[simp]
theorem szegedyEigPos_mul_szegedyEigNeg (ℓ : Fin (n + 1)) :
    B.szegedyEigPos ℓ * B.szegedyEigNeg ℓ = 1 := by
  rw [szegedyEigPos_def, szegedyEigNeg_def, ← Complex.exp_add]
  have h0 : Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ) +
      -Complex.I * (Real.arccos (B.jacobiEig ℓ) : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

@[simp]
theorem szegedyEigNeg_mul_szegedyEigPos (ℓ : Fin (n + 1)) :
    B.szegedyEigNeg ℓ * B.szegedyEigPos ℓ = 1 := by
  rw [mul_comm, B.szegedyEigPos_mul_szegedyEigNeg]

/-- Characteristic quadratic equation `μ_{+ℓ}^2 - 2 λ_ℓ μ_{+ℓ} + 1 = 0`. -/
theorem szegedyEigPos_sq (ℓ : Fin (n + 1)) :
    B.szegedyEigPos ℓ ^ 2 - 2 * (B.jacobiEig ℓ : ℂ) * B.szegedyEigPos ℓ + 1 = 0 := by
  rw [← B.szegedyEigPos_add_szegedyEigNeg ℓ, ← B.szegedyEigPos_mul_szegedyEigNeg ℓ]; ring

/-- Characteristic quadratic equation `μ_{-ℓ}^2 - 2 λ_ℓ μ_{-ℓ} + 1 = 0`. -/
theorem szegedyEigNeg_sq (ℓ : Fin (n + 1)) :
    B.szegedyEigNeg ℓ ^ 2 - 2 * (B.jacobiEig ℓ : ℂ) * B.szegedyEigNeg ℓ + 1 = 0 := by
  rw [← B.szegedyEigPos_add_szegedyEigNeg ℓ, ← B.szegedyEigPos_mul_szegedyEigNeg ℓ]; ring

/-- Shift invariance `S |v̄_0⟩ = |v̄_0⟩` at `ℓ = 0` (`λ_0 = 1`). -/
theorem shiftOp_mulVec_liftedEigVec_zero :
    shiftOp n *ᵥ B.liftedEigVec 0 = B.liftedEigVec 0 := by
  have hdiff : B.liftedEigVec 0 - (1 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec 0) = 0 := by
    apply dotProduct_star_self_eq_zero_complex
    rw [B.liftedEigVec_combo_dotProduct 0 0 1 1]; simp
  rw [one_smul, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- Shift anti-invariance `S |v̄_n⟩ = -|v̄_n⟩` at `ℓ = Fin.last n` (`λ_n = -1`). -/
theorem shiftOp_mulVec_liftedEigVec_last :
    shiftOp n *ᵥ B.liftedEigVec (Fin.last n) = -B.liftedEigVec (Fin.last n) := by
  have hsum : B.liftedEigVec (Fin.last n) -
      (-1 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec (Fin.last n)) = 0 := by
    apply dotProduct_star_self_eq_zero_complex
    rw [B.liftedEigVec_combo_dotProduct (Fin.last n) (Fin.last n) (-1) (-1)]; simp
  ext p
  have hp := congr_fun hsum p
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul] at hp ⊢
  linear_combination hp

/-- Stationary `+1`-eigenvector `|u_0⟩ = |v̄_0⟩` of `B.dtqwStep`. -/
noncomputable def szegedyEigVecZero : Fin (n + 1) × CoinDir → ℂ :=
  B.liftedEigVec 0

theorem szegedyEigVecZero_def : B.szegedyEigVecZero = B.liftedEigVec 0 := by
  rw [szegedyEigVecZero]

@[simp]
theorem szegedyEigVecZero_apply (p : Fin (n + 1) × CoinDir) :
    B.szegedyEigVecZero p = B.liftedEigVec 0 p := by
  rw [szegedyEigVecZero]

/-- Anti-ferromagnetic `-1`-eigenvector `|u_n⟩ = |v̄_n⟩` of `B.dtqwStep`. -/
noncomputable def szegedyEigVecLast : Fin (n + 1) × CoinDir → ℂ :=
  B.liftedEigVec (Fin.last n)

theorem szegedyEigVecLast_def : B.szegedyEigVecLast = B.liftedEigVec (Fin.last n) := by
  rw [szegedyEigVecLast]

@[simp]
theorem szegedyEigVecLast_apply (p : Fin (n + 1) × CoinDir) :
    B.szegedyEigVecLast p = B.liftedEigVec (Fin.last n) p := by
  rw [szegedyEigVecLast]

/-- Positive-branch Szegedy eigenvector `|u_{+ℓ}⟩ = |v̄_ℓ⟩ - μ_{+ℓ} S |v̄_ℓ⟩`. -/
noncomputable def szegedyEigVecPos (ℓ : Fin (n + 1)) : Fin (n + 1) × CoinDir → ℂ :=
  B.liftedEigVec ℓ - B.szegedyEigPos ℓ • (shiftOp n *ᵥ B.liftedEigVec ℓ)

theorem szegedyEigVecPos_def (ℓ : Fin (n + 1)) :
    B.szegedyEigVecPos ℓ =
      B.liftedEigVec ℓ - B.szegedyEigPos ℓ • (shiftOp n *ᵥ B.liftedEigVec ℓ) := by
  rw [szegedyEigVecPos]

@[simp]
theorem szegedyEigVecPos_apply (ℓ : Fin (n + 1)) (p : Fin (n + 1) × CoinDir) :
    B.szegedyEigVecPos ℓ p =
      B.liftedEigVec ℓ p - B.szegedyEigPos ℓ * (shiftOp n *ᵥ B.liftedEigVec ℓ) p := by
  rw [szegedyEigVecPos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Negative-branch Szegedy eigenvector `|u_{-ℓ}⟩ = |v̄_ℓ⟩ - μ_{-ℓ} S |v̄_ℓ⟩`. -/
noncomputable def szegedyEigVecNeg (ℓ : Fin (n + 1)) : Fin (n + 1) × CoinDir → ℂ :=
  B.liftedEigVec ℓ - B.szegedyEigNeg ℓ • (shiftOp n *ᵥ B.liftedEigVec ℓ)

theorem szegedyEigVecNeg_def (ℓ : Fin (n + 1)) :
    B.szegedyEigVecNeg ℓ =
      B.liftedEigVec ℓ - B.szegedyEigNeg ℓ • (shiftOp n *ᵥ B.liftedEigVec ℓ) := by
  rw [szegedyEigVecNeg]

@[simp]
theorem szegedyEigVecNeg_apply (ℓ : Fin (n + 1)) (p : Fin (n + 1) × CoinDir) :
    B.szegedyEigVecNeg ℓ p =
      B.liftedEigVec ℓ p - B.szegedyEigNeg ℓ * (shiftOp n *ᵥ B.liftedEigVec ℓ) p := by
  rw [szegedyEigVecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Eigenvector equation `U |u_0⟩ = |u_0⟩`. -/
theorem dtqwStep_mulVec_szegedyEigVecZero :
    B.dtqwStep *ᵥ B.szegedyEigVecZero = B.szegedyEigVecZero := by
  rw [B.szegedyEigVecZero_def, B.dtqwStep_mulVec_liftedEigVec, B.shiftOp_mulVec_liftedEigVec_zero]

/-- Eigenvector equation `U |u_n⟩ = (-1) • |u_n⟩`. -/
theorem dtqwStep_mulVec_szegedyEigVecLast :
    B.dtqwStep *ᵥ B.szegedyEigVecLast = (-1 : ℂ) • B.szegedyEigVecLast := by
  rw [B.szegedyEigVecLast_def, B.dtqwStep_mulVec_liftedEigVec,
    B.shiftOp_mulVec_liftedEigVec_last, neg_one_smul]

/-- Eigenvector equation `U |u_{+ℓ}⟩ = μ_{+ℓ} • |u_{+ℓ}⟩`. -/
theorem dtqwStep_mulVec_szegedyEigVecPos (ℓ : Fin (n + 1)) :
    B.dtqwStep *ᵥ B.szegedyEigVecPos ℓ = B.szegedyEigPos ℓ • B.szegedyEigVecPos ℓ := by
  rw [B.szegedyEigVecPos_def, mulVec_sub, mulVec_smul, B.dtqwStep_mulVec_liftedEigVec,
    B.dtqwStep_mulVec_shiftOp_liftedEigVec]
  ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (shiftOp n *ᵥ B.liftedEigVec ℓ) p * B.szegedyEigPos_sq ℓ

/-- Eigenvector equation `U |u_{-ℓ}⟩ = μ_{-ℓ} • |u_{-ℓ}⟩`. -/
theorem dtqwStep_mulVec_szegedyEigVecNeg (ℓ : Fin (n + 1)) :
    B.dtqwStep *ᵥ B.szegedyEigVecNeg ℓ = B.szegedyEigNeg ℓ • B.szegedyEigVecNeg ℓ := by
  rw [B.szegedyEigVecNeg_def, mulVec_sub, mulVec_smul, B.dtqwStep_mulVec_liftedEigVec,
    B.dtqwStep_mulVec_shiftOp_liftedEigVec]
  ext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (shiftOp n *ᵥ B.liftedEigVec ℓ) p * B.szegedyEigNeg_sq ℓ

/-- Time-evolved eigenvector equation `U_DTQW(t) |u_0⟩ = |u_0⟩`. -/
theorem dtqwOp_mulVec_szegedyEigVecZero (t : ℕ) :
    B.dtqwOp t *ᵥ B.szegedyEigVecZero = B.szegedyEigVecZero := by
  rw [B.dtqwOp_def,
    pow_mulVec_of_mulVec_eq_smul B.dtqwStep _ 1
      (by simpa using B.dtqwStep_mulVec_szegedyEigVecZero) t,
    one_pow, one_smul]

/-- Time-evolved eigenvector equation `U_DTQW(t) |u_n⟩ = (-1)^t • |u_n⟩`. -/
theorem dtqwOp_mulVec_szegedyEigVecLast (t : ℕ) :
    B.dtqwOp t *ᵥ B.szegedyEigVecLast = ((-1 : ℂ) ^ t) • B.szegedyEigVecLast := by
  rw [B.dtqwOp_def]
  exact pow_mulVec_of_mulVec_eq_smul B.dtqwStep _ (-1) B.dtqwStep_mulVec_szegedyEigVecLast t

/-- Time-evolved eigenvector equation `U_DTQW(t) |u_{+ℓ}⟩ = μ_{+ℓ}^t • |u_{+ℓ}⟩`. -/
theorem dtqwOp_mulVec_szegedyEigVecPos (t : ℕ) (ℓ : Fin (n + 1)) :
    B.dtqwOp t *ᵥ B.szegedyEigVecPos ℓ = (B.szegedyEigPos ℓ ^ t) • B.szegedyEigVecPos ℓ := by
  rw [B.dtqwOp_def]
  exact pow_mulVec_of_mulVec_eq_smul B.dtqwStep _ _ (B.dtqwStep_mulVec_szegedyEigVecPos ℓ) t

/-- Time-evolved eigenvector equation `U_DTQW(t) |u_{-ℓ}⟩ = μ_{-ℓ}^t • |u_{-ℓ}⟩`. -/
theorem dtqwOp_mulVec_szegedyEigVecNeg (t : ℕ) (ℓ : Fin (n + 1)) :
    B.dtqwOp t *ᵥ B.szegedyEigVecNeg ℓ = (B.szegedyEigNeg ℓ ^ t) • B.szegedyEigVecNeg ℓ := by
  rw [B.dtqwOp_def]
  exact pow_mulVec_of_mulVec_eq_smul B.dtqwStep _ _ (B.dtqwStep_mulVec_szegedyEigVecNeg ℓ) t

/-- Norm-squared `⟨u_0, u_0⟩ = 1`. -/
@[simp]
theorem szegedyEigVecZero_dotProduct_self :
    star B.szegedyEigVecZero ⬝ᵥ B.szegedyEigVecZero = 1 := by
  rw [B.szegedyEigVecZero_def, B.liftedEigVec_dotProduct]; simp

/-- Norm-squared `⟨u_n, u_n⟩ = 1`. -/
@[simp]
theorem szegedyEigVecLast_dotProduct_self :
    star B.szegedyEigVecLast ⬝ᵥ B.szegedyEigVecLast = 1 := by
  rw [B.szegedyEigVecLast_def, B.liftedEigVec_dotProduct]; simp

/-- Norm-squared `⟨u_{+ℓ}, u_{+ℓ}⟩ = 2 (1 - λ_ℓ^2)`. -/
theorem szegedyEigVecPos_dotProduct_self (ℓ : Fin (n + 1)) :
    star (B.szegedyEigVecPos ℓ) ⬝ᵥ B.szegedyEigVecPos ℓ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2)) := by
  rw [B.szegedyEigVecPos_def, B.liftedEigVec_combo_dotProduct]
  simp only [↓reduceIte, B.star_szegedyEigPos]
  rw [add_comm (B.szegedyEigNeg ℓ), B.szegedyEigPos_add_szegedyEigNeg,
    B.szegedyEigNeg_mul_szegedyEigPos]; ring

/-- Norm-squared `⟨u_{-ℓ}, u_{-ℓ}⟩ = 2 (1 - λ_ℓ^2)`. -/
theorem szegedyEigVecNeg_dotProduct_self (ℓ : Fin (n + 1)) :
    star (B.szegedyEigVecNeg ℓ) ⬝ᵥ B.szegedyEigVecNeg ℓ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2)) := by
  rw [B.szegedyEigVecNeg_def, B.liftedEigVec_combo_dotProduct]
  simp only [↓reduceIte, B.star_szegedyEigNeg, B.szegedyEigPos_add_szegedyEigNeg,
    B.szegedyEigPos_mul_szegedyEigNeg]; ring

/-- Mutual orthogonality `⟨u_{+ℓ}, u_{-m}⟩ = 0` for all `ℓ, m`. -/
theorem szegedyEigVecPos_dotProduct_szegedyEigVecNeg (ℓ m : Fin (n + 1)) :
    star (B.szegedyEigVecPos ℓ) ⬝ᵥ B.szegedyEigVecNeg m = 0 := by
  rw [B.szegedyEigVecPos_def, B.szegedyEigVecNeg_def, B.liftedEigVec_combo_dotProduct]
  by_cases hℓm : ℓ = m
  · subst hℓm; simp only [↓reduceIte, B.star_szegedyEigPos]
    linear_combination B.szegedyEigNeg_sq ℓ
  · simp [hℓm]

/-- Mutual orthogonality `⟨u_{-ℓ}, u_{+m}⟩ = 0` for all `ℓ, m`. -/
theorem szegedyEigVecNeg_dotProduct_szegedyEigVecPos (ℓ m : Fin (n + 1)) :
    star (B.szegedyEigVecNeg ℓ) ⬝ᵥ B.szegedyEigVecPos m = 0 := by
  rw [B.szegedyEigVecNeg_def, B.szegedyEigVecPos_def, B.liftedEigVec_combo_dotProduct]
  by_cases hℓm : ℓ = m
  · subst hℓm; simp only [↓reduceIte, B.star_szegedyEigNeg]
    linear_combination B.szegedyEigPos_sq ℓ
  · simp [hℓm]

/-- Orthogonality `⟨u_{+ℓ}, u_{+m}⟩ = 0` for `ℓ ≠ m`. -/
theorem szegedyEigVecPos_dotProduct_of_ne {ℓ m : Fin (n + 1)} (hne : ℓ ≠ m) :
    star (B.szegedyEigVecPos ℓ) ⬝ᵥ B.szegedyEigVecPos m = 0 := by
  rw [B.szegedyEigVecPos_def, B.szegedyEigVecPos_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Orthogonality `⟨u_{-ℓ}, u_{-m}⟩ = 0` for `ℓ ≠ m`. -/
theorem szegedyEigVecNeg_dotProduct_of_ne {ℓ m : Fin (n + 1)} (hne : ℓ ≠ m) :
    star (B.szegedyEigVecNeg ℓ) ⬝ᵥ B.szegedyEigVecNeg m = 0 := by
  rw [B.szegedyEigVecNeg_def, B.szegedyEigVecNeg_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Orthogonality `⟨u_0, u_n⟩ = 0`. -/
theorem szegedyEigVecZero_dotProduct_szegedyEigVecLast :
    star B.szegedyEigVecZero ⬝ᵥ B.szegedyEigVecLast = 0 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    B.ne_zero_n (congrArg Fin.val h).symm
  rw [B.szegedyEigVecZero_def, B.szegedyEigVecLast_def, B.liftedEigVec_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Orthogonality `⟨u_0, u_{+ℓ}⟩ = 0` for `ℓ ≠ 0`. -/
theorem szegedyEigVecZero_dotProduct_szegedyEigVecPos {ℓ : Fin (n + 1)} (hℓ : ℓ ≠ 0) :
    star B.szegedyEigVecZero ⬝ᵥ B.szegedyEigVecPos ℓ = 0 := by
  have hz : B.szegedyEigVecZero = B.liftedEigVec 0 - (0 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec 0) := by
    simp [B.szegedyEigVecZero_def]
  rw [hz, B.szegedyEigVecPos_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hℓ)]

/-- Orthogonality `⟨u_0, u_{-ℓ}⟩ = 0` for `ℓ ≠ 0`. -/
theorem szegedyEigVecZero_dotProduct_szegedyEigVecNeg {ℓ : Fin (n + 1)} (hℓ : ℓ ≠ 0) :
    star B.szegedyEigVecZero ⬝ᵥ B.szegedyEigVecNeg ℓ = 0 := by
  have hz : B.szegedyEigVecZero = B.liftedEigVec 0 - (0 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec 0) := by
    simp [B.szegedyEigVecZero_def]
  rw [hz, B.szegedyEigVecNeg_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hℓ)]

/-- Orthogonality `⟨u_n, u_{+ℓ}⟩ = 0` for `ℓ ≠ Fin.last n`. -/
theorem szegedyEigVecLast_dotProduct_szegedyEigVecPos {ℓ : Fin (n + 1)} (hℓ : ℓ ≠ Fin.last n) :
    star B.szegedyEigVecLast ⬝ᵥ B.szegedyEigVecPos ℓ = 0 := by
  have hl : B.szegedyEigVecLast =
      B.liftedEigVec (Fin.last n) - (0 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec (Fin.last n)) := by
    simp [B.szegedyEigVecLast_def]
  rw [hl, B.szegedyEigVecPos_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hℓ)]

/-- Orthogonality `⟨u_n, u_{-ℓ}⟩ = 0` for `ℓ ≠ Fin.last n`. -/
theorem szegedyEigVecLast_dotProduct_szegedyEigVecNeg {ℓ : Fin (n + 1)} (hℓ : ℓ ≠ Fin.last n) :
    star B.szegedyEigVecLast ⬝ᵥ B.szegedyEigVecNeg ℓ = 0 := by
  have hl : B.szegedyEigVecLast =
      B.liftedEigVec (Fin.last n) - (0 : ℂ) • (shiftOp n *ᵥ B.liftedEigVec (Fin.last n)) := by
    simp [B.szegedyEigVecLast_def]
  rw [hl, B.szegedyEigVecNeg_def, B.liftedEigVec_combo_dotProduct,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hℓ)]

/-- Positive imaginary part `Im(μ_{+ℓ}) > 0` for interior indices `0 < ℓ < n`. -/
theorem szegedyEigPos_im_pos {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    0 < (B.szegedyEigPos ℓ).im := by
  rw [B.szegedyEigPos_im]
  exact Real.sqrt_pos.mpr (B.one_sub_jacobiEig_sq_pos hℓ0 hℓn)

/-- Negative imaginary part `Im(μ_{-ℓ}) < 0` for interior indices `0 < ℓ < n`. -/
theorem szegedyEigNeg_im_neg {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    (B.szegedyEigNeg ℓ).im < 0 := by
  rw [B.szegedyEigNeg_im, neg_lt_zero]
  exact Real.sqrt_pos.mpr (B.one_sub_jacobiEig_sq_pos hℓ0 hℓn)

theorem szegedyEigPos_ne_one {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigPos ℓ ≠ 1 := fun h ↦ by
  have him := congrArg Complex.im h
  linarith [B.szegedyEigPos_im_pos hℓ0 hℓn, Complex.one_im]

theorem szegedyEigPos_ne_neg_one {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigPos ℓ ≠ -1 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
  linarith [B.szegedyEigPos_im_pos hℓ0 hℓn]

theorem szegedyEigNeg_ne_one {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigNeg ℓ ≠ 1 := fun h ↦ by
  have him := congrArg Complex.im h
  linarith [B.szegedyEigNeg_im_neg hℓ0 hℓn, Complex.one_im]

theorem szegedyEigNeg_ne_neg_one {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigNeg ℓ ≠ -1 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
  linarith [B.szegedyEigNeg_im_neg hℓ0 hℓn]

theorem szegedyEigPos_ne_szegedyEigNeg_of_interior {ℓ : Fin (n + 1)} (m : Fin (n + 1))
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigPos ℓ ≠ B.szegedyEigNeg m := fun h ↦ by
  have him := congrArg Complex.im h
  rw [B.szegedyEigNeg_im] at him
  linarith [B.szegedyEigPos_im_pos hℓ0 hℓn, Real.sqrt_nonneg (1 - B.jacobiEig m ^ 2)]

theorem szegedyEigPos_ne_szegedyEigNeg {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    B.szegedyEigPos ℓ ≠ B.szegedyEigNeg ℓ :=
  B.szegedyEigPos_ne_szegedyEigNeg_of_interior ℓ hℓ0 hℓn

/-- Injectivity of `szegedyEigPos` across all `ℓ : Fin (n + 1)`. -/
theorem szegedyEigPos_injective : Function.Injective B.szegedyEigPos := fun _ _ h ↦
  B.jacobiEig_injective (by simpa only [B.szegedyEigPos_re] using congrArg Complex.re h)

/-- Injectivity of `szegedyEigNeg` across all `ℓ : Fin (n + 1)`. -/
theorem szegedyEigNeg_injective : Function.Injective B.szegedyEigNeg := fun _ _ h ↦
  B.jacobiEig_injective (by simpa only [B.szegedyEigNeg_re] using congrArg Complex.re h)

end Eigenpairs

section SpectralDecomposition

variable {n : ℕ} (B : BirthDeathChain n)

/-- Unused left-boundary basis ket `(0, L)` is fixed by `B.dtqwStep`. -/
theorem dtqwStep_mulVec_single_zero_left :
    B.dtqwStep *ᵥ (Pi.single ((0 : Fin (n + 1)), CoinDir.L) 1 : Fin (n + 1) × CoinDir → ℂ) =
      Pi.single ((0 : Fin (n + 1)), CoinDir.L) 1 := by
  let v : Fin (n + 1) × CoinDir → ℂ := Pi.single ((0 : Fin (n + 1)), CoinDir.L) 1
  have hc : B.coinOp *ᵥ v = v := by
    ext ⟨j, d⟩
    rw [B.coinOp_mulVec_apply]
    by_cases hj : j = 0
    · subst hj; simp [v, B.localCoin_zero]
    · have h0 : (fun e ↦ v (j, e)) = 0 := by ext e; simp [v, hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [v, hj]
  rw [B.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single, shiftPerm_zero_left]

/-- Unused right-boundary basis ket `(Fin.last n, R)` is fixed by `B.dtqwStep`. -/
theorem dtqwStep_mulVec_single_last_right :
    B.dtqwStep *ᵥ (Pi.single (Fin.last n, CoinDir.R) 1 : Fin (n + 1) × CoinDir → ℂ) =
      Pi.single (Fin.last n, CoinDir.R) 1 := by
  let v : Fin (n + 1) × CoinDir → ℂ := Pi.single (Fin.last n, CoinDir.R) 1
  have hc : B.coinOp *ᵥ v = v := by
    ext ⟨j, d⟩
    rw [B.coinOp_mulVec_apply]
    by_cases hj : j = Fin.last n
    · subst hj; simp [v, B.localCoin_last]
    · have h0 : (fun e ↦ v (j, e)) = 0 := by ext e; simp [v, hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [v, hj]
  rw [B.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single, shiftPerm_last_right]

/-- Rank-one orthogonal projector `|u_0⟩⟨u_0|` onto the `+1` active eigenstate. -/
noncomputable def szegedyProjZero :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  Matrix.vecMulVec B.szegedyEigVecZero (star B.szegedyEigVecZero)

theorem szegedyProjZero_def :
    B.szegedyProjZero = Matrix.vecMulVec B.szegedyEigVecZero (star B.szegedyEigVecZero) := by
  rw [szegedyProjZero]

/-- Rank-one orthogonal projector `|u_n⟩⟨u_n|` onto the `-1` active eigenstate. -/
noncomputable def szegedyProjLast :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  Matrix.vecMulVec B.szegedyEigVecLast (star B.szegedyEigVecLast)

theorem szegedyProjLast_def :
    B.szegedyProjLast = Matrix.vecMulVec B.szegedyEigVecLast (star B.szegedyEigVecLast) := by
  rw [szegedyProjLast]

/-- Rank-one normalized projector `(2(1 - λ_ℓ^2))⁻¹ |u_{+ℓ}⟩⟨u_{+ℓ}|`. -/
noncomputable def szegedyProjPos (ℓ : Fin (n + 1)) :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ •
    Matrix.vecMulVec (B.szegedyEigVecPos ℓ) (star (B.szegedyEigVecPos ℓ))

theorem szegedyProjPos_def (ℓ : Fin (n + 1)) :
    B.szegedyProjPos ℓ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ •
        Matrix.vecMulVec (B.szegedyEigVecPos ℓ) (star (B.szegedyEigVecPos ℓ)) := by
  rw [szegedyProjPos]

/-- Rank-one normalized projector `(2(1 - λ_ℓ^2))⁻¹ |u_{-ℓ}⟩⟨u_{-ℓ}|`. -/
noncomputable def szegedyProjNeg (ℓ : Fin (n + 1)) :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ •
    Matrix.vecMulVec (B.szegedyEigVecNeg ℓ) (star (B.szegedyEigVecNeg ℓ))

theorem szegedyProjNeg_def (ℓ : Fin (n + 1)) :
    B.szegedyProjNeg ℓ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ •
        Matrix.vecMulVec (B.szegedyEigVecNeg ℓ) (star (B.szegedyEigVecNeg ℓ)) := by
  rw [szegedyProjNeg]

/-- Orthogonal projector onto the `2n`-dimensional active arc subspace complementary to
`|0⟩ ⊗ |L⟩` and `|n⟩ ⊗ |R⟩`. -/
noncomputable def arcProj {n : ℕ} (_ : BirthDeathChain n) :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  1 - Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) -
    Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
      (Pi.single (Fin.last n, CoinDir.R) 1)

theorem arcProj_def :
    B.arcProj =
      1 - Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) -
        Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
          (Pi.single (Fin.last n, CoinDir.R) 1) := by
  rw [arcProj]

/-- Complete `Fin (n + 1) × CoinDir`-indexed orthonormal eigenbasis of `B.dtqwStep`, combining
the two unused boundary basis kets with the `2n` normalized active Szegedy eigenvectors. -/
noncomputable def szegedyBasisVec (p : Fin (n + 1) × CoinDir) :
    Fin (n + 1) × CoinDir → ℂ :=
  if (p.1 : ℕ) = 0 then
    match p.2 with
    | .L => Pi.single (0, CoinDir.L) 1
    | .R => B.szegedyEigVecZero
  else if (p.1 : ℕ) = n then
    match p.2 with
    | .L => B.szegedyEigVecLast
    | .R => Pi.single (Fin.last n, CoinDir.R) 1
  else
    match p.2 with
    | .L => ((Real.sqrt (2 * (1 - B.jacobiEig p.1 ^ 2)) : ℂ))⁻¹ • B.szegedyEigVecPos p.1
    | .R => ((Real.sqrt (2 * (1 - B.jacobiEig p.1 ^ 2)) : ℂ))⁻¹ • B.szegedyEigVecNeg p.1

theorem szegedyBasisVec_def (p : Fin (n + 1) × CoinDir) :
    B.szegedyBasisVec p =
      if (p.1 : ℕ) = 0 then
        match p.2 with
        | .L => Pi.single (0, CoinDir.L) 1
        | .R => B.szegedyEigVecZero
      else if (p.1 : ℕ) = n then
        match p.2 with
        | .L => B.szegedyEigVecLast
        | .R => Pi.single (Fin.last n, CoinDir.R) 1
      else
        match p.2 with
        | .L => ((Real.sqrt (2 * (1 - B.jacobiEig p.1 ^ 2)) : ℂ))⁻¹ • B.szegedyEigVecPos p.1
        | .R => ((Real.sqrt (2 * (1 - B.jacobiEig p.1 ^ 2)) : ℂ))⁻¹ • B.szegedyEigVecNeg p.1 := by
  rw [szegedyBasisVec]; split_ifs <;> rfl

/-- Eigenvalue of `B.dtqwStep` attached to `B.szegedyBasisVec p`. -/
noncomputable def szegedyBasisEig (p : Fin (n + 1) × CoinDir) : ℂ :=
  if (p.1 : ℕ) = 0 then 1
  else if (p.1 : ℕ) = n then
    match p.2 with
    | .L => -1
    | .R => 1
  else
    match p.2 with
    | .L => B.szegedyEigPos p.1
    | .R => B.szegedyEigNeg p.1

theorem szegedyBasisEig_def (p : Fin (n + 1) × CoinDir) :
    B.szegedyBasisEig p =
      if (p.1 : ℕ) = 0 then 1
      else if (p.1 : ℕ) = n then
        match p.2 with
        | .L => -1
        | .R => 1
      else
        match p.2 with
        | .L => B.szegedyEigPos p.1
        | .R => B.szegedyEigNeg p.1 := by
  rw [szegedyBasisEig]; split_ifs <;> rfl

/-- Every `B.szegedyBasisVec p` is an eigenvector of `B.dtqwStep` with eigenvalue
`B.szegedyBasisEig p`. -/
theorem dtqwStep_mulVec_szegedyBasisVec (p : Fin (n + 1) × CoinDir) :
    B.dtqwStep *ᵥ B.szegedyBasisVec p = B.szegedyBasisEig p • B.szegedyBasisVec p := by
  rcases p with ⟨ℓ, d⟩
  simp only [szegedyBasisVec, szegedyBasisEig]
  split_ifs with h0 hn
  · cases d
    · rw [one_smul]; exact B.dtqwStep_mulVec_single_zero_left
    · rw [one_smul]; exact B.dtqwStep_mulVec_szegedyEigVecZero
  · cases d
    · exact B.dtqwStep_mulVec_szegedyEigVecLast
    · rw [one_smul]; exact B.dtqwStep_mulVec_single_last_right
  · cases d
    · rw [mulVec_smul, B.dtqwStep_mulVec_szegedyEigVecPos, smul_comm]
    · rw [mulVec_smul, B.dtqwStep_mulVec_szegedyEigVecNeg, smul_comm]

/-- Time-evolution action `U_DTQW(t) |e_p⟩ = μ_p^t • |e_p⟩` on `B.szegedyBasisVec p`. -/
theorem dtqwOp_mulVec_szegedyBasisVec (t : ℕ) (p : Fin (n + 1) × CoinDir) :
    B.dtqwOp t *ᵥ B.szegedyBasisVec p = (B.szegedyBasisEig p ^ t) • B.szegedyBasisVec p := by
  rw [B.dtqwOp_def]
  exact pow_mulVec_of_mulVec_eq_smul B.dtqwStep _ _ (B.dtqwStep_mulVec_szegedyBasisVec p) t

private theorem szegedyBasisEig_re_of_active {p : Fin (n + 1) × CoinDir}
    (hp : p ≠ (0, CoinDir.L) ∧ p ≠ (Fin.last n, CoinDir.R)) :
    (B.szegedyBasisEig p).re = B.jacobiEig p.1 := by
  rcases p with ⟨ℓ, d⟩
  simp only [szegedyBasisEig]
  split_ifs with h0 hn
  · have hℓ : ℓ = 0 := Fin.ext h0; subst hℓ; simp
  · have hℓ : ℓ = Fin.last n := Fin.ext hn; subst hℓ
    cases d
    · simp
    · exact False.elim (hp.2 rfl)
  · cases d <;> simp

/-- Pairwise distinctness (simplicity) of all `2n` active eigenvalues of `B.dtqwStep` on the
complement of `{(0, L), (Fin.last n, R)}`. -/
theorem szegedyBasisEig_injOn_active :
    Set.InjOn B.szegedyBasisEig
      { p : Fin (n + 1) × CoinDir | p ≠ (0, CoinDir.L) ∧ p ≠ (Fin.last n, CoinDir.R) } := by
  rintro ⟨ℓ₁, d₁⟩ h₁ ⟨ℓ₂, d₂⟩ h₂ heq
  dsimp at h₁ h₂
  have hℓ : ℓ₁ = ℓ₂ := B.jacobiEig_injective (by
    rw [← B.szegedyBasisEig_re_of_active h₁, ← B.szegedyBasisEig_re_of_active h₂, heq])
  subst hℓ
  simp only [szegedyBasisEig] at heq
  split_ifs at heq with h0 hn
  · have hℓ0 : ℓ₁ = 0 := Fin.ext h0; subst hℓ0
    cases d₁ <;> cases d₂ <;> first | rfl | exact False.elim (h₁.1 rfl) |
      exact False.elim (h₂.1 rfl)
  · have hℓn : ℓ₁ = Fin.last n := Fin.ext hn; subst hℓn
    cases d₁ <;> cases d₂ <;> first | rfl | exact False.elim (h₁.2 rfl) |
      exact False.elim (h₂.2 rfl)
  · have hpos : 0 < (ℓ₁ : ℕ) := Nat.pos_of_ne_zero h0
    have hlt : (ℓ₁ : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ₁.isLt) hn
    cases d₁ <;> cases d₂
    · rfl
    · exact absurd heq (B.szegedyEigPos_ne_szegedyEigNeg hpos hlt)
    · exact absurd heq.symm (B.szegedyEigPos_ne_szegedyEigNeg hpos hlt)
    · rfl

/-- Orthonormality `⟨e_p, e_q⟩ = δ_{p,q}` of the full `2(n + 1)` Szegedy eigenbasis. -/
theorem szegedyBasisVec_dotProduct (p q : Fin (n + 1) × CoinDir) :
    star (B.szegedyBasisVec p) ⬝ᵥ B.szegedyBasisVec q = if p = q then 1 else 0 := by
  have h0L_ne_nR : ((0 : Fin (n + 1)), CoinDir.L) ≠ (Fin.last n, CoinDir.R) :=
    fun h ↦ CoinDir.noConfusion (congrArg Prod.snd h)
  have h_zero_L : ∀ r : Fin (n + 1) × CoinDir,
      r ≠ (0, CoinDir.L) → B.szegedyBasisVec r (0, CoinDir.L) = 0 := by
    rintro ⟨ℓ, d⟩ hr
    simp only [szegedyBasisVec]
    split_ifs with h0 hn
    · cases d
      · exact False.elim (hr (Prod.ext (Fin.ext h0) rfl))
      · simp [B.phiVec_zero_left]
    · cases d
      · simp [B.phiVec_zero_left]
      · simp
    · cases d <;> simp [B.phiVec_zero_left]
  have h_last_R : ∀ r : Fin (n + 1) × CoinDir,
      r ≠ (Fin.last n, CoinDir.R) → B.szegedyBasisVec r (Fin.last n, CoinDir.R) = 0 := by
    rintro ⟨ℓ, d⟩ hr
    simp only [szegedyBasisVec]
    split_ifs with h0 hn
    · cases d
      · simp
      · simp [B.phiVec_last_right]
    · cases d
      · simp [B.phiVec_last_right]
      · exact False.elim (hr (Prod.ext (Fin.ext hn) rfl))
    · cases d <;> simp [B.phiVec_last_right]
  have hb0 : B.szegedyBasisVec (0, CoinDir.L) = Pi.single (0, CoinDir.L) 1 := by
    simp [szegedyBasisVec]
  have hbn : B.szegedyBasisVec (Fin.last n, CoinDir.R) = Pi.single (Fin.last n, CoinDir.R) 1 := by
    simp [szegedyBasisVec, B.ne_zero_n]
  by_cases hp0L : p = (0, CoinDir.L)
  · subst hp0L; rw [hb0, star_pi_single_one, single_dotProduct, one_mul]
    by_cases hq : (0, CoinDir.L) = q
    · subst hq; simp [hb0]
    · simp [hq, h_zero_L q (Ne.symm hq)]
  · by_cases hq0L : q = (0, CoinDir.L)
    · subst hq0L; rw [hb0, dotProduct_single, mul_one, Pi.star_apply, h_zero_L p hp0L]; simp [hp0L]
    · by_cases hpnR : p = (Fin.last n, CoinDir.R)
      · subst hpnR; rw [hbn, star_pi_single_one, single_dotProduct, one_mul]
        by_cases hq : (Fin.last n, CoinDir.R) = q
        · subst hq; simp [hbn]
        · simp [hq, h_last_R q (Ne.symm hq)]
      · by_cases hqnR : q = (Fin.last n, CoinDir.R)
        · subst hqnR
          rw [hbn, dotProduct_single, mul_one, Pi.star_apply, h_last_R p hpnR]; simp [hpnR]
        · by_cases hpq : p = q
          · subst hpq
            rcases p with ⟨ℓ, d⟩
            simp only [↓reduceIte, szegedyBasisVec]
            split_ifs with h0 hn
            · cases d
              · exact False.elim (hp0L (Prod.ext (Fin.ext h0) rfl))
              · exact B.szegedyEigVecZero_dotProduct_self
            · cases d
              · exact B.szegedyEigVecLast_dotProduct_self
              · exact False.elim (hpnR (Prod.ext (Fin.ext hn) rfl))
            · have hpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero h0
              have hlt : (ℓ : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.isLt) hn
              have h2pos : 0 < 2 * (1 - B.jacobiEig ℓ ^ 2) :=
                mul_pos two_pos (B.one_sub_jacobiEig_sq_pos hpos hlt)
              have hsq : ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ *
                  ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ *
                  (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2)) = 1 := by
                have hne : (Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pos).ne'
                have hreal : (Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ) *
                    (Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ) =
                    2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2) := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2pos.le]; push_cast; rfl
                rw [← hreal]; field_simp [hne]
              cases d
              · rw [star_smul, smul_dotProduct, dotProduct_smul,
                  B.szegedyEigVecPos_dotProduct_self]
                simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, smul_eq_mul]
                linear_combination hsq
              · rw [star_smul, smul_dotProduct, dotProduct_smul,
                  B.szegedyEigVecNeg_dotProduct_self]
                simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, smul_eq_mul]
                linear_combination hsq
          · simp only [hpq, ↓reduceIte]
            have heig_ne : B.szegedyBasisEig p ≠ B.szegedyBasisEig q := fun h ↦
              hpq (B.szegedyBasisEig_injOn_active ⟨hp0L, hpnR⟩ ⟨hq0L, hqnR⟩ h)
            have hunit : star (B.dtqwStep *ᵥ B.szegedyBasisVec p) ⬝ᵥ
                (B.dtqwStep *ᵥ B.szegedyBasisVec q) =
                star (B.szegedyBasisVec p) ⬝ᵥ B.szegedyBasisVec q := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, mulVec_mulVec,
                B.dtqwStep_conjTranspose_mul, one_mulVec]
            rw [B.dtqwStep_mulVec_szegedyBasisVec p, B.dtqwStep_mulVec_szegedyBasisVec q,
              star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              ← mul_assoc] at hunit
            have hnorm1 : star (B.szegedyBasisEig p) * B.szegedyBasisEig p = 1 := by
              rcases p with ⟨ℓ, d⟩
              simp only [szegedyBasisEig]; split_ifs
              · simp
              · cases d <;> simp
              · cases d
                · rw [B.star_szegedyEigPos, B.szegedyEigNeg_mul_szegedyEigPos]
                · rw [B.star_szegedyEigNeg, B.szegedyEigPos_mul_szegedyEigNeg]
            have hprod_ne : star (B.szegedyBasisEig p) * B.szegedyBasisEig q ≠ 1 := fun h1 ↦
              heig_ne (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hnorm1) (hnorm1.trans h1.symm))
            have hzero : (star (B.szegedyBasisEig p) * B.szegedyBasisEig q - 1) *
                (star (B.szegedyBasisVec p) ⬝ᵥ B.szegedyBasisVec q) = 0 := by
              linear_combination hunit
            exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hprod_ne)

/-- Completeness relation `∑ p, |e_p⟩⟨e_p| = 1` of the Szegedy eigenbasis. -/
theorem sum_szegedyBasisVec_vecMulVec :
    (∑ p : Fin (n + 1) × CoinDir,
      Matrix.vecMulVec (B.szegedyBasisVec p) (star (B.szegedyBasisVec p))) = 1 := by
  let W : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
    Matrix.of fun a b ↦ B.szegedyBasisVec b a
  have hWhW : Wᴴ * W = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [W, conjTranspose_apply, dotProduct] using B.szegedyBasisVec_dotProduct a b
  have hWWh : W * Wᴴ = 1 := mul_eq_one_comm.mp hWhW
  ext a b
  simpa [W, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, conjTranspose_apply]
    using congr_fun (congr_fun hWWh a) b

private theorem vecMulVec_szegedyBasisVec_interior_left {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    Matrix.vecMulVec (B.szegedyBasisVec (ℓ, .L)) (star (B.szegedyBasisVec (ℓ, .L))) =
      B.szegedyProjPos ℓ := by
  have h0 : (ℓ : ℕ) ≠ 0 := Nat.ne_of_gt hℓ0
  have hn : (ℓ : ℕ) ≠ n := Nat.ne_of_lt hℓn
  have h2pos : 0 < 2 * (1 - B.jacobiEig ℓ ^ 2) :=
    mul_pos two_pos (B.one_sub_jacobiEig_sq_pos hℓ0 hℓn)
  have hsq : ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ *
      ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pos.le]; push_cast; rfl
  ext a b
  simp only [szegedyBasisVec, h0, hn, ↓reduceIte, B.szegedyProjPos_def, Matrix.vecMulVec_apply,
    Matrix.smul_apply, Pi.smul_apply, Pi.star_apply, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal, smul_eq_mul, ← hsq]; ring

private theorem vecMulVec_szegedyBasisVec_interior_right {ℓ : Fin (n + 1)}
    (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    Matrix.vecMulVec (B.szegedyBasisVec (ℓ, .R)) (star (B.szegedyBasisVec (ℓ, .R))) =
      B.szegedyProjNeg ℓ := by
  have h0 : (ℓ : ℕ) ≠ 0 := Nat.ne_of_gt hℓ0
  have hn : (ℓ : ℕ) ≠ n := Nat.ne_of_lt hℓn
  have h2pos : 0 < 2 * (1 - B.jacobiEig ℓ ^ 2) :=
    mul_pos two_pos (B.one_sub_jacobiEig_sq_pos hℓ0 hℓn)
  have hsq : ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ *
      ((Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2)) : ℂ))⁻¹ =
      (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pos.le]; push_cast; rfl
  ext a b
  simp only [szegedyBasisVec, h0, hn, ↓reduceIte, B.szegedyProjNeg_def, Matrix.vecMulVec_apply,
    Matrix.smul_apply, Pi.smul_apply, Pi.star_apply, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal, smul_eq_mul, ← hsq]; ring

/-- Resolution of the identity across the two boundary kets and the `2n` active Szegedy
projectors. -/
theorem one_eq_sum_proj :
    (1 : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ) =
      Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) +
        Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
          (Pi.single (Fin.last n, CoinDir.R) 1) +
        B.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B.szegedyProjPos ℓ + B.szegedyProjNeg ℓ)) +
        B.szegedyProjLast := by
  rw [← B.sum_szegedyBasisVec_vecMulVec, Fintype.sum_prod_type]
  simp_rw [sum_coinDir]
  rw [sum_fin_zero_interior_last B.one_le]
  have h0L : B.szegedyBasisVec (0, CoinDir.L) = Pi.single (0, CoinDir.L) 1 := by
    simp [szegedyBasisVec]
  have h0R : B.szegedyBasisVec (0, CoinDir.R) = B.szegedyEigVecZero := by
    simp [szegedyBasisVec]
  have hnL : B.szegedyBasisVec (Fin.last n, CoinDir.L) = B.szegedyEigVecLast := by
    simp [szegedyBasisVec, B.ne_zero_n]
  have hnR : B.szegedyBasisVec (Fin.last n, CoinDir.R) = Pi.single (Fin.last n, CoinDir.R) 1 := by
    simp [szegedyBasisVec, B.ne_zero_n]
  have hint : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
      (Matrix.vecMulVec (B.szegedyBasisVec (ℓ, .L)) (star (B.szegedyBasisVec (ℓ, .L))) +
        Matrix.vecMulVec (B.szegedyBasisVec (ℓ, .R)) (star (B.szegedyBasisVec (ℓ, .R))))) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        (B.szegedyProjPos ℓ + B.szegedyProjNeg ℓ) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    rw [B.vecMulVec_szegedyBasisVec_interior_left hℓ.2.1 hℓ.2.2,
      B.vecMulVec_szegedyBasisVec_interior_right hℓ.2.1 hℓ.2.2]
  rw [h0L, h0R, hnL, hnR, hint, star_pi_single_one, star_pi_single_one,
    ← B.szegedyProjZero_def, ← B.szegedyProjLast_def]
  abel

/-- Decomposition of the active arc-subspace projector `B.arcProj` into the `2n` Szegedy
eigenprojectors. -/
theorem arcProj_eq_sum_proj :
    B.arcProj =
      B.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B.szegedyProjPos ℓ + B.szegedyProjNeg ℓ)) +
        B.szegedyProjLast := by
  rw [B.arcProj_def]
  conv_lhs => rw [B.one_eq_sum_proj]
  abel

private theorem dtqwOp_mul_vecMulVec_of_eig (t : ℕ) (v : Fin (n + 1) × CoinDir → ℂ) (μ : ℂ)
    (hv : B.dtqwStep *ᵥ v = μ • v) :
    B.dtqwOp t * Matrix.vecMulVec v (star v) = (μ ^ t) • Matrix.vecMulVec v (star v) := by
  have hpow := pow_mulVec_of_mulVec_eq_smul B.dtqwStep v μ hv t
  ext a b
  have hcol : (B.dtqwOp t * Matrix.vecMulVec v (star v)) a b =
      (B.dtqwOp t *ᵥ v) a * (star v) b := by
    rw [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hcol, B.dtqwOp_def, hpow]
  simp [Matrix.vecMulVec_apply, mul_assoc]

/-- Spectral sum `U_DTQW(t) = ∑ p, μ_p^t • |e_p⟩⟨e_p|` in the orthonormal basis
`B.szegedyBasisVec`. -/
theorem dtqwOp_eq_sum_szegedyBasisVec (t : ℕ) :
    B.dtqwOp t =
      ∑ p : Fin (n + 1) × CoinDir,
        (B.szegedyBasisEig p ^ t) •
          Matrix.vecMulVec (B.szegedyBasisVec p) (star (B.szegedyBasisVec p)) := by
  conv_lhs => rw [← Matrix.mul_one (B.dtqwOp t), ← B.sum_szegedyBasisVec_vecMulVec]
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    B.dtqwOp_mul_vecMulVec_of_eig t _ _ (B.dtqwStep_mulVec_szegedyBasisVec p)

/-- Spectral decomposition of `U_DTQW(t)` restricted to the `2n`-dimensional active arc subspace
`B.arcProj`. -/
theorem dtqwOp_mul_arcProj (t : ℕ) :
    B.dtqwOp t * B.arcProj =
      B.szegedyEigZero ^ t • B.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B.szegedyEigPos ℓ ^ t • B.szegedyProjPos ℓ +
            B.szegedyEigNeg ℓ ^ t • B.szegedyProjNeg ℓ)) +
        B.szegedyEigLast ^ t • B.szegedyProjLast := by
  rw [B.arcProj_eq_sum_proj]
  simp only [Matrix.mul_add, Matrix.mul_sum]
  have h0 : B.dtqwOp t * B.szegedyProjZero = B.szegedyEigZero ^ t • B.szegedyProjZero := by
    rw [B.szegedyProjZero_def,
      B.dtqwOp_mul_vecMulVec_of_eig t _ 1 (by simpa using B.dtqwStep_mulVec_szegedyEigVecZero),
      B.szegedyEigZero_eq_one]
  have hlast : B.dtqwOp t * B.szegedyProjLast = B.szegedyEigLast ^ t • B.szegedyProjLast := by
    rw [B.szegedyProjLast_def,
      B.dtqwOp_mul_vecMulVec_of_eig t _ (-1) B.dtqwStep_mulVec_szegedyEigVecLast,
      B.szegedyEigLast_eq_neg_one]
  have hint : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
      (B.dtqwOp t * B.szegedyProjPos ℓ + B.dtqwOp t * B.szegedyProjNeg ℓ)) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        (B.szegedyEigPos ℓ ^ t • B.szegedyProjPos ℓ +
          B.szegedyEigNeg ℓ ^ t • B.szegedyProjNeg ℓ) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [B.szegedyProjPos_def, B.szegedyProjNeg_def, Matrix.mul_smul, Matrix.mul_smul,
      B.dtqwOp_mul_vecMulVec_of_eig t _ _ (B.dtqwStep_mulVec_szegedyEigVecPos ℓ),
      B.dtqwOp_mul_vecMulVec_of_eig t _ _ (B.dtqwStep_mulVec_szegedyEigVecNeg ℓ),
      smul_comm, smul_comm (2 * (1 - (B.jacobiEig ℓ : ℂ) ^ 2))⁻¹]
  rw [h0, hint, hlast]

/-- Full `2(n + 1) × 2(n + 1)` spectral decomposition of `B.dtqwOp t = (S * C)^t`. -/
theorem dtqwOp_eq_sum_proj (t : ℕ) :
    B.dtqwOp t =
      Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) +
        Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
          (Pi.single (Fin.last n, CoinDir.R) 1) +
        B.szegedyEigZero ^ t • B.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B.szegedyEigPos ℓ ^ t • B.szegedyProjPos ℓ +
            B.szegedyEigNeg ℓ ^ t • B.szegedyProjNeg ℓ)) +
        B.szegedyEigLast ^ t • B.szegedyProjLast := by
  have h1 : B.dtqwOp t * Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1)
      (Pi.single (0, CoinDir.L) 1) =
      Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) := by
    let e0 : Fin (n + 1) × CoinDir → ℂ := Pi.single (0, CoinDir.L) 1
    have hm := B.dtqwOp_mul_vecMulVec_of_eig t e0 1
      (by rw [one_smul]; exact B.dtqwStep_mulVec_single_zero_left)
    rw [star_pi_single_one, one_pow, one_smul] at hm
    exact hm
  have h2 : B.dtqwOp t *
      Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
        (Pi.single (Fin.last n, CoinDir.R) 1) =
      Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
        (Pi.single (Fin.last n, CoinDir.R) 1) := by
    let en : Fin (n + 1) × CoinDir → ℂ := Pi.single (Fin.last n, CoinDir.R) 1
    have hm := B.dtqwOp_mul_vecMulVec_of_eig t en 1
      (by rw [one_smul]; exact B.dtqwStep_mulVec_single_last_right)
    rw [star_pi_single_one, one_pow, one_smul] at hm
    exact hm
  have hid : (1 : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ) =
      Matrix.vecMulVec (Pi.single (0, CoinDir.L) 1) (Pi.single (0, CoinDir.L) 1) +
        Matrix.vecMulVec (Pi.single (Fin.last n, CoinDir.R) 1)
          (Pi.single (Fin.last n, CoinDir.R) 1) + B.arcProj := by
    rw [B.arcProj_def]; abel
  conv_lhs => rw [← Matrix.mul_one (B.dtqwOp t), hid]
  rw [Matrix.mul_add, Matrix.mul_add, h1, h2, B.dtqwOp_mul_arcProj]
  abel

/-- Initial walk state `|0⟩ ⊗ |R⟩` lies inside the active arc subspace `B.arcProj`. -/
theorem arcProj_mulVec_init :
    B.arcProj *ᵥ (Pi.single ((0 : Fin (n + 1)), CoinDir.R) 1 : Fin (n + 1) × CoinDir → ℂ) =
      Pi.single ((0 : Fin (n + 1)), CoinDir.R) 1 := by
  rw [B.arcProj_def, sub_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec_complex,
    vecMulVec_mulVec_complex, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    B.ne_zero_n (congrArg Fin.val h).symm
  have h1 : (Pi.single (0, CoinDir.L) 1 : Fin (n + 1) × CoinDir → ℂ) (0, CoinDir.R) = 0 := by
    simp
  have h2 : (Pi.single (Fin.last n, CoinDir.R) 1 : Fin (n + 1) × CoinDir → ℂ)
      (0, CoinDir.R) = 0 := by
    simp [h0last]
  rw [h1, h2, zero_smul, zero_smul, sub_zero, sub_zero]

/-- Spectral expansion of the evolved state `U_DTQW(t) (|0⟩ ⊗ |R⟩)` from the initial state
`|0⟩ ⊗ |R⟩`. -/
theorem dtqwOp_mulVec_init (t : ℕ) :
    B.dtqwOp t *ᵥ Pi.single (0, CoinDir.R) 1 =
      (B.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (B.szegedyEigPos ℓ ^ t • B.szegedyProjPos ℓ +
            B.szegedyEigNeg ℓ ^ t • B.szegedyProjNeg ℓ)) +
        (-1 : ℂ) ^ t • B.szegedyProjLast) *ᵥ Pi.single (0, CoinDir.R) 1 := by
  conv_lhs => rw [← B.arcProj_mulVec_init, mulVec_mulVec, B.dtqwOp_mul_arcProj]
  simp only [B.szegedyEigZero_eq_one, one_pow, one_smul, B.szegedyEigLast_eq_neg_one]

end SpectralDecomposition

end BirthDeathChain

end Papers.arxiv_2301_00283

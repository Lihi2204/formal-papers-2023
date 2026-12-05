module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_2312_09784.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical 1D Periodic Advection Discretization and Sparsity

This module formalizes the classical finite-difference operator properties from Sections I, II,
and IV of Peter Brearley and Sylvain Laizet,
*"Quantum Algorithm for Solving the Advection Equation using Hamiltonian Simulation"*
(`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)).

## Main results

* `centralDiffOperator_antiHermitian` and `exp_centralDiffOperator_mem_unitaryGroup`:
  anti-Hermiticity of the 1D periodic second-order central difference operator `M` and unitarity
  of `exp(t M)` (Section I, `main.tex:107`).
* `advectionMatrix_normal` and `advectionMatrix_not_unitary`: normality and non-unitarity
  (`A† A ≠ I` and `A A† ≠ I` for `N ≥ 3, r ≠ 0`) of the FTCS advection matrix `A`
  (Section II, `main.tex:151`).
* `advectionMatrix_classical_unstable`: unconditional instability of classical FTCS advection
  (`‖A‖₂ > 1` and `‖A^t‖₂ → ∞` as `t → ∞` for `N ≥ 3, r ≠ 0`, `main.tex:125`).
* `advectionMatrix_sqrt_gram_sub_one_norm`: quantitative `O(r²)` Gram-matrix bounds
  `‖A† A - I‖₂ ≤ r²` and `‖√(A† A) - I‖₂ ≤ r² / 2` (Section II, `main.tex:182`).
* `advectionMatrix_sparsity` and `hamiltonianEmbedding_sparsity`: sparsity `s = 3` for 1D
  second-order central advection (`N ≥ 3, r ≠ 0`) and exact sparsity preservation under the
  Hamiltonian embedding `H` (`main.tex:142, 357`).
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix ComplexOrder InnerProductSpace

/-- The 1D periodic central finite-difference operator `M` is anti-Hermitian: `Mᴴ = -M`
(Section I, `main.tex:107`). -/
theorem centralDiffOperator_antiHermitian (N : ℕ) [NeZero N] (u dx : ℝ) :
    (centralDiffOperator N u dx)ᴴ = -centralDiffOperator N u dx := by
  rw [centralDiffOperator_eq_circulant, Matrix.Fin.conjTranspose_circulant,
    ← Matrix.circulant_neg]
  congr 1
  ext i
  simp only [Pi.star_apply, Pi.neg_apply, centralDiffRow_apply]
  have h1 : (-i = (-1 : Fin N)) ↔ (i = 1) := by
    constructor <;> intro h
    · simpa using congr_arg Neg.neg h
    · simp [h]
  have h2 : (-i = (1 : Fin N)) ↔ (i = -1) := by
    constructor <;> intro h
    · simpa using congr_arg Neg.neg h
    · simp [h]
  simp only [h1, h2]
  split_ifs <;> simp

/-- Unitary evolution `exp(t M) ∈ U(N)` for the anti-Hermitian 1D periodic central-difference
operator `M` (Section I, `main.tex:107`). -/
theorem exp_centralDiffOperator_mem_unitaryGroup (N : ℕ) [NeZero N] (u dx t : ℝ) :
    NormedSpace.exp ((t : ℂ) • centralDiffOperator N u dx) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hskew : ((t : ℂ) • centralDiffOperator N u dx)ᴴ =
      -((t : ℂ) • centralDiffOperator N u dx) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      centralDiffOperator_antiHermitian, smul_neg]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hskew, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.isUnit_exp _))

/-- The 1D periodic advection matrix `A` is normal: `Aᴴ A = A Aᴴ`. -/
theorem advectionMatrix_normal (N : ℕ) [NeZero N] (r : ℝ) :
    (advectionMatrix N r)ᴴ * advectionMatrix N r =
      advectionMatrix N r * (advectionMatrix N r)ᴴ := by
  rw [advectionMatrix_eq_circulant, Matrix.Fin.conjTranspose_circulant]
  exact Matrix.Fin.circulant_mul_comm _ _

/-- For `N ≥ 3`, the elements `0, 1, -1` in `Fin N` are pairwise distinct. -/
private lemma fin_zero_one_neg_one_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (0 : Fin N) ≠ 1 ∧ (0 : Fin N) ≠ -1 ∧ (1 : Fin N) ≠ -1 := by
  have h1val : ((1 : Fin N) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hm1val : ((-1 : Fin N) : ℕ) = N - 1 := by
    rw [Fin.val_neg', h1val]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hv := congr_arg Fin.val h; rw [Fin.val_zero, h1val] at hv; omega
  · intro h; have hv := congr_arg Fin.val h; rw [Fin.val_zero, hm1val] at hv; omega
  · intro h; have hv := congr_arg Fin.val h; rw [h1val, hm1val] at hv; omega

/-- For `N ≥ 3` and `r ≠ 0`, the forward-time central-space advection matrix `A` is non-unitary:
both `Aᴴ A ≠ I` and `A Aᴴ ≠ I` (Section II, `main.tex:151`). -/
theorem advectionMatrix_not_unitary {N : ℕ} [NeZero N] (hN : 3 ≤ N) {r : ℝ} (hr : r ≠ 0) :
    (advectionMatrix N r)ᴴ * advectionMatrix N r ≠ 1 ∧
      advectionMatrix N r * (advectionMatrix N r)ᴴ ≠ 1 := by
  have hne := fin_zero_one_neg_one_ne hN
  have hdiag : ((advectionMatrix N r)ᴴ * advectionMatrix N r) 0 0 =
      ((1 + r ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, advectionMatrix_eq_circulant, Matrix.circulant_apply,
      sub_zero, advectionRow_apply]
    have hsum : ∀ x : Fin N,
        star ((if x = 0 then (1 : ℂ) else 0) + (if x = -1 then -((r / 2 : ℝ) : ℂ) else 0) +
          (if x = 1 then ((r / 2 : ℝ) : ℂ) else 0)) *
        ((if x = 0 then (1 : ℂ) else 0) + (if x = -1 then -((r / 2 : ℝ) : ℂ) else 0) +
          (if x = 1 then ((r / 2 : ℝ) : ℂ) else 0)) =
        (if x = 0 then (1 : ℂ) else 0) + (if x = -1 then ((r ^ 2 / 4 : ℝ) : ℂ) else 0) +
          (if x = 1 then ((r ^ 2 / 4 : ℝ) : ℂ) else 0) := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        simp [hne.1, hne.2.1]
      · by_cases hxm : x = -1
        · subst hxm
          simp only [hne.2.1.symm, hne.2.2.symm, ↓reduceIte, zero_add, add_zero, star_neg,
            Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        · by_cases hx1 : x = 1
          · subst hx1
            simp only [hne.1.symm, hne.2.2, ↓reduceIte, zero_add, add_zero, Complex.star_def,
              Complex.conj_ofReal]
            push_cast; ring
          · simp [hx0, hxm, hx1]
    simp_rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  have hneq1 : (advectionMatrix N r)ᴴ * advectionMatrix N r ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hdiag, Matrix.one_apply_eq] at h00
    have hre : 1 + r ^ 2 / 2 = 1 := by exact_mod_cast h00
    have hr2 : r ^ 2 = 0 := by linarith
    exact hr (sq_eq_zero_iff.mp hr2)
  exact ⟨hneq1, by rwa [← advectionMatrix_normal]⟩

/-- Action of `advectionMatrix N r` on the fundamental Fourier mode
`v_j = exp(2π i j / N)`: it is an eigenvector with eigenvalue `1 - i r sin(2π / N)`. -/
private lemma advectionMatrix_mulVec_fourier (N : ℕ) [NeZero N] (r : ℝ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    let v : Fin N → ℂ := fun j ↦ ω ^ (j : ℕ)
    advectionMatrix N r *ᵥ v =
      (1 - Complex.I * ((r * Real.sin (2 * Real.pi / N) : ℝ) : ℂ)) • v := by
  intro ω v
  ext m
  rw [advectionMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hNpos : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hωN : ω ^ N = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have : (N : ℂ) * (2 * ↑Real.pi * Complex.I / ↑N) = 2 * ↑Real.pi * Complex.I := by
      field_simp [hNpos]
    rw [this]
    exact Complex.exp_two_pi_mul_I
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_inv : ω⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I / (N : ℂ))) := by
    rw [Complex.exp_neg]
  have hpow_mod : ∀ a : ℕ, ω ^ (a % N) = ω ^ a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a N]
    rw [pow_add, pow_mul, hωN, one_pow, one_mul]
  have hm_add : v (m + 1) = ω * v m := by
    dsimp only [v]
    have hv : ((m + 1 : Fin N) : ℕ) = (m.val + 1) % N := by simp [Fin.val_add]
    rw [hv, hpow_mod, pow_succ, mul_comm]
  have hm_sub : v (m - 1) = ω⁻¹ * v m := by
    have hmul : ω * v (m - 1) = v m := by
      have := congr_fun (show (fun k : Fin N ↦ v (k + 1)) = (fun k : Fin N ↦ ω * v k) by
        ext k
        dsimp only [v]
        have hv : ((k + 1 : Fin N) : ℕ) = (k.val + 1) % N := by simp [Fin.val_add]
        rw [hv, hpow_mod, pow_succ, mul_comm]) (m - 1)
      simpa [sub_add_cancel] using this.symm
    calc v (m - 1) = ω⁻¹ * (ω * v (m - 1)) := by rw [← mul_assoc, inv_mul_cancel₀ hω_ne, one_mul]
      _ = ω⁻¹ * v m := by rw [hmul]
  rw [hm_add, hm_sub]
  have hdiff : ω - ω⁻¹ = 2 * Complex.I * ((Real.sin (2 * Real.pi / N) : ℝ) : ℂ) := by
    rw [hω_inv]
    dsimp only [ω]
    have h1 : 2 * ↑Real.pi * Complex.I / (N : ℂ) =
        (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  calc v m - ((r / 2 : ℝ) : ℂ) * (ω * v m - ω⁻¹ * v m)
      = (1 - ((r / 2 : ℝ) : ℂ) * (ω - ω⁻¹)) * v m := by ring
    _ = (1 - ((r / 2 : ℝ) : ℂ) *
          (2 * Complex.I * ((Real.sin (2 * Real.pi / N) : ℝ) : ℂ))) * v m := by rw [hdiff]
    _ = (1 - Complex.I * ((r * Real.sin (2 * Real.pi / N) : ℝ) : ℂ)) * v m := by push_cast; ring

/-- Classical forward-time central-space advection is unconditionally unstable for `N ≥ 3` and
`r ≠ 0`: `‖A‖₂ > 1` and `‖A^t‖₂ → ∞` as `t → ∞` (Section II, `main.tex:125`). -/
theorem advectionMatrix_classical_unstable {N : ℕ} [NeZero N] (hN : 3 ≤ N) {r : ℝ} (hr : r ≠ 0) :
    1 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r)‖ ∧
      Filter.Tendsto (fun t : ℕ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r ^ t)‖)
        Filter.atTop Filter.atTop := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun j ↦ ω ^ (j : ℕ)
  let c : ℝ := r * Real.sin (2 * Real.pi / N)
  let lam : ℂ := 1 - Complex.I * (c : ℂ)
  have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r) v = lam • v := by
    apply (EuclideanSpace.equiv (Fin N) ℂ).injective
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r) v).ofLp = (lam • v).ofLp
    rw [Matrix.ofLp_toEuclideanCLM]
    exact advectionMatrix_mulVec_fourier N r
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congr_fun (congr_arg WithLp.ofLp h0) (0 : Fin N)
    simp [v] at h
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hsin_pos : 0 < Real.sin (2 * Real.pi / N) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  have hlam_gt : 1 < ‖lam‖ := by
    have hre : lam.re = 1 := by simp [lam]
    have him : lam.im = -c := by simp [lam]
    have hc_ne : c ≠ 0 := mul_ne_zero hr hsin_pos.ne'
    have hsq : 1 < ‖lam‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
      nlinarith
    nlinarith [norm_nonneg lam]
  have hpow_eig : ∀ t : ℕ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r ^ t) v = (lam ^ t) • v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, map_mul]
      change Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r ^ t)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r) v) = _
      rw [heig, map_smul, ih, smul_smul, pow_succ']
  have hpow_ge : ∀ t : ℕ,
      ‖lam‖ ^ t ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r ^ t)‖ := by
    intro t
    have h1 := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionMatrix N r ^ t)) v
    rw [hpow_eig t, norm_smul, norm_pow] at h1
    exact le_of_mul_le_mul_right h1 hv_pos
  refine ⟨lt_of_lt_of_le hlam_gt (by simpa using hpow_ge 1), ?_⟩
  exact Filter.tendsto_atTop_mono hpow_ge (tendsto_pow_atTop_atTop_of_one_lt hlam_gt)

/-- The unit-velocity central difference operator `D = centralDiffOperator N 1 1` satisfies
`‖D‖₂ ≤ 1`. -/
private lemma norm_centralDiffOperator_one_le (N : ℕ) [NeZero N] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (centralDiffOperator N 1 1)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hact : ∀ m : Fin N,
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (centralDiffOperator N 1 1) x).ofLp m =
        ((1 / 2 : ℝ) : ℂ) * (x.ofLp (m - 1) - x.ofLp (m + 1)) := by
    intro m
    rw [Matrix.ofLp_toEuclideanCLM]
    have hA := advectionMatrix_mulVec_apply N 1 x.ofLp m
    have hrel := advectionMatrix_eq_one_add_smul_centralDiff N 1 1 1
    simp only [mul_one, div_one, Complex.ofReal_one, one_smul] at hrel
    have hm : (advectionMatrix N 1 *ᵥ x.ofLp) m =
        x.ofLp m + (centralDiffOperator N 1 1 *ᵥ x.ofLp) m := by
      rw [hrel, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    linear_combination hA - hm
  let y1 : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun m ↦ x.ofLp (m - 1)
  let y2 : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun m ↦ x.ofLp (m + 1)
  have hy1 : ‖y1‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.subRight (1 : Fin N)) (fun m ↦ ‖x.ofLp m‖ ^ 2)
  have hy2 : ‖y2‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun m ↦ ‖x.ofLp m‖ ^ 2)
  have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (centralDiffOperator N 1 1) x =
      ((1 / 2 : ℝ) : ℂ) • (y1 - y2) := by
    apply (EuclideanSpace.equiv (Fin N) ℂ).injective
    ext m
    simpa [y1, y2] using hact m
  rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖y1 - y2‖
      ≤ (1 / 2 : ℝ) * (‖y1‖ + ‖y2‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le y1 y2) (by norm_num)
    _ = ‖x‖ := by rw [hy1, hy2]; ring

section GramBound

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_toEuclideanCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = ‖A‖ :=
  rfl

/-- Conjugating a matrix by a unitary matrix preserves its L2 operator norm. -/
private lemma l2_opNorm_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (M : Matrix m m ℂ) :
    ‖Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) U M‖ = ‖M‖ := by
  rw [Unitary.conjStarAlgAut_apply]
  have hnorm_U : ‖(U : Matrix m m ℂ)‖ ≤ 1 := by
    have hsq : ‖(U : Matrix m m ℂ)‖ * ‖(U : Matrix m m ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp U.2]
      rw [← l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    nlinarith [norm_nonneg (U : Matrix m m ℂ)]
  have hnorm_sU : ‖star (U : Matrix m m ℂ)‖ ≤ 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hnorm_U
  apply le_antisymm
  · calc ‖(U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ)‖
        ≤ ‖(U : Matrix m m ℂ) * M‖ * ‖star (U : Matrix m m ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix m m ℂ)‖ * ‖M‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_sU (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖M‖) * 1 := by nlinarith [norm_nonneg M]
      _ = ‖M‖ := by ring
  · have hrec : M = star (U : Matrix m m ℂ) * ((U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ)) *
        (U : Matrix m m ℂ) := by
      simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
    conv_lhs => rw [hrec]
    calc ‖star (U : Matrix m m ℂ) * ((U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ)) *
            (U : Matrix m m ℂ)‖
        ≤ ‖star (U : Matrix m m ℂ) * ((U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ))‖ *
            ‖(U : Matrix m m ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖(U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ)‖) * 1 :=
          mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right hnorm_sU (norm_nonneg _)))
            hnorm_U (norm_nonneg _) (by positivity)
      _ = ‖(U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ)‖ := by ring

/-- Quantitative `O(r²)` Gram-matrix and square-root bounds for 1D periodic advection
(Section II, `main.tex:182`): `‖A† A - I‖₂ ≤ r²` and `‖√(A† A) - I‖₂ ≤ r² / 2`. -/
theorem advectionMatrix_sqrt_gram_sub_one_norm (N : ℕ) [NeZero N] (r : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N)
        ((advectionMatrix N r)ᴴ * advectionMatrix N r - 1)‖ ≤ r ^ 2 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin N)
        (cfc Real.sqrt ((advectionMatrix N r)ᴴ * advectionMatrix N r) - 1)‖ ≤ r ^ 2 / 2 := by
  set D := centralDiffOperator N 1 1
  have hA : advectionMatrix N r = 1 + (r : ℂ) • D := by
    have h := advectionMatrix_eq_one_add_smul_centralDiff N 1 r 1
    simpa [D] using h
  have hD_skew : Dᴴ = -D := centralDiffOperator_antiHermitian N 1 1
  have hgram : (advectionMatrix N r)ᴴ * advectionMatrix N r - 1 =
      ((r : ℂ) • D)ᴴ * ((r : ℂ) • D) := by
    rw [hA, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hD_skew, smul_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
    abel
  have hD_le : ‖D‖ ≤ 1 := by
    simpa [l2_opNorm_toEuclideanCLM] using norm_centralDiffOperator_one_le N
  have hgram_norm : ‖(advectionMatrix N r)ᴴ * advectionMatrix N r - 1‖ ≤ r ^ 2 := by
    rw [hgram, Matrix.l2_opNorm_conjTranspose_mul_self, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |r| * ‖D‖ ≤ |r| := mul_le_of_le_one_right (abs_nonneg r) hD_le
    have h2 : (|r| * ‖D‖) * (|r| * ‖D‖) ≤ |r| * |r| :=
      mul_le_mul h1 h1 (by positivity) (abs_nonneg r)
    simpa [sq_abs, sq] using h2
  refine ⟨by rw [l2_opNorm_toEuclideanCLM]; exact hgram_norm, ?_⟩
  set P := (advectionMatrix N r)ᴴ * advectionMatrix N r
  have hP_herm : P.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self _).1
  have hdiff_cfc : cfc Real.sqrt P - 1 = cfc (fun lam : ℝ ↦ Real.sqrt lam - 1) P := by
    rw [Matrix.IsHermitian.cfc_eq hP_herm, Matrix.IsHermitian.cfc_eq hP_herm,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) =
        Unitary.conjStarAlgAut ℂ _ hP_herm.eigenvectorUnitary (Matrix.diagonal fun _ ↦ (1 : ℂ))
        := by
      simp [Unitary.conjStarAlgAut_apply, Matrix.diagonal_one]
    conv_lhs => rw [h1]
    rw [← map_sub, Matrix.diagonal_sub]
    congr 1; ext i; simp [Function.comp_def]
  have heig_bounds : ∀ i : Fin N, 1 ≤ hP_herm.eigenvalues i ∧ hP_herm.eigenvalues i ≤ 1 + r ^ 2
      := by
    intro i
    let v := hP_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hP_herm.eigenvectorBasis.orthonormal.1 i
    have hPv : P *ᵥ v.ofLp = (hP_herm.eigenvalues i : ℂ) • v.ofLp :=
      hP_herm.mulVec_eigenvectorBasis i
    have hinner_ge : 0 ≤ (star v.ofLp ⬝ᵥ (P - 1) *ᵥ v.ofLp).re := by
      rw [hgram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvec : star v.ofLp ᵥ* ((r : ℂ) • D)ᴴ = star (((r : ℂ) • D) *ᵥ v.ofLp) := by
        ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_nonneg _
    have hvv : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ⟪v, v⟫_ℂ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]
        norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hquad : star v.ofLp ⬝ᵥ (P - 1) *ᵥ v.ofLp = ((hP_herm.eigenvalues i - 1 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hPv, dotProduct_smul, hvv,
        smul_eq_mul, mul_one]
      push_cast; ring
    have hge1 : 1 ≤ hP_herm.eigenvalues i := by
      rw [hquad, Complex.ofReal_re] at hinner_ge
      linarith
    have hnorm_eig : |hP_herm.eigenvalues i - 1| ≤ r ^ 2 := by
      have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (P - 1) v =
          ((hP_herm.eigenvalues i - 1 : ℝ) : ℂ) • v := by
        apply (EuclideanSpace.equiv (Fin N) ℂ).injective
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - 1) v).ofLp = _
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec, Matrix.one_mulVec, hPv]
        ext j; simp [sub_mul]
      have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (P - 1)) v
      rw [hact, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        l2_opNorm_toEuclideanCLM] at hle
      exact hle.trans hgram_norm
    exact ⟨hge1, by linarith [(abs_le.mp hnorm_eig).2]⟩
  rw [l2_opNorm_toEuclideanCLM, hdiff_cfc, Matrix.IsHermitian.cfc_eq hP_herm,
    Matrix.IsHermitian.cfc, l2_opNorm_conj_unitary, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Function.comp_apply, RCLike.norm_ofReal]
  obtain ⟨hge1, hle⟩ := heig_bounds i
  have hsq_ge1 : 1 ≤ Real.sqrt (hP_herm.eigenvalues i) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hge1
  rw [abs_of_nonneg (by linarith)]
  have h0 : 0 ≤ hP_herm.eigenvalues i := by linarith
  have hprod : (Real.sqrt (hP_herm.eigenvalues i) - 1) *
      (Real.sqrt (hP_herm.eigenvalues i) + 1) = hP_herm.eigenvalues i - 1 := by
    nlinarith [Real.sq_sqrt h0]
  nlinarith

end GramBound

/-- The 1D periodic second-order central advection matrix has sparsity `s = 3` (`1 + D k` for
`D = 1, k = 2`) whenever `N ≥ 3` and `r ≠ 0` (Section II, `main.tex:142`). -/
theorem advectionMatrix_sparsity {N : ℕ} [NeZero N] (hN : 3 ≤ N) {r : ℝ} (hr : r ≠ 0) :
    matrixSparsity (advectionMatrix N r) = 3 := by
  classical
  have hne := fin_zero_one_neg_one_ne hN
  have hrow_card : ∀ i : Fin N,
      (Finset.univ.filter fun j : Fin N ↦ advectionMatrix N r i j ≠ 0).card = 3 := by
    intro i
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ advectionMatrix N r i j ≠ 0) =
        {i, i + 1, i - 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, advectionMatrix_eq_circulant, Matrix.circulant_apply,
        advectionRow_apply]
      constructor
      · intro hnz
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hji, hj1, hjm1⟩
        have h1 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
        have h2 : i - j ≠ -1 := by
          intro h; apply hj1
          calc j = i - (i - j) := by abel
            _ = i - (-1) := by rw [h]
            _ = i + 1 := by abel
        have h3 : i - j ≠ 1 := by
          intro h; apply hjm1
          calc j = i - (i - j) := by abel
            _ = i - 1 := by rw [h]
        exact hnz (by simp [h1, h2, h3])
      · rintro (rfl | rfl | rfl)
        · simp [hne.1, hne.2.1]
        · have hsub : i - (i + 1) = -1 := by abel
          rw [hsub]
          simp [hne.2.1.symm, hne.2.2.symm, hr]
        · have hsub : i - (i - 1) = 1 := by abel
          rw [hsub]
          simp [hne.1.symm, hne.2.2, hr]
    rw [hfilt]
    have hd1 : i ≠ i + 1 := by
      intro h; exact hne.1 (by simpa using congr_arg (fun x ↦ x - i) h)
    have hd2 : i ≠ i - 1 := by
      intro h; exact hne.2.1 (by simpa using congr_arg (fun x ↦ x - i) h)
    have hd3 : i + 1 ≠ i - 1 := by
      intro h; exact hne.2.2 (by simpa [sub_eq_add_neg] using congr_arg (fun x ↦ x - i) h)
    rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]),
      Finset.card_insert_of_notMem (by simp [hd3]), Finset.card_singleton]
  have hcol_card : ∀ i : Fin N,
      (Finset.univ.filter fun j : Fin N ↦ (advectionMatrix N r)ᵀ i j ≠ 0).card = 3 := by
    intro i
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ (advectionMatrix N r)ᵀ i j ≠ 0) =
        {i, i - 1, i + 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Matrix.transpose_apply, advectionMatrix_eq_circulant,
        Matrix.circulant_apply, advectionRow_apply]
      constructor
      · intro hnz
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hji, hjm1, hj1⟩
        have h1 : j - i ≠ 0 := sub_ne_zero.mpr hji
        have h2 : j - i ≠ -1 := by
          intro h; apply hjm1
          calc j = i + (j - i) := by abel
            _ = i + (-1) := by rw [h]
            _ = i - 1 := by abel
        have h3 : j - i ≠ 1 := by
          intro h; apply hj1
          calc j = i + (j - i) := by abel
            _ = i + 1 := by rw [h]
        exact hnz (by simp [h1, h2, h3])
      · rintro (rfl | rfl | rfl)
        · simp [hne.1, hne.2.1]
        · have hsub : (i - 1) - i = -1 := by abel
          rw [hsub]
          simp [hne.2.1.symm, hne.2.2.symm, hr]
        · have hsub : (i + 1) - i = 1 := by abel
          rw [hsub]
          simp [hne.1.symm, hne.2.2, hr]
    rw [hfilt]
    have hd1 : i ≠ i - 1 := by
      intro h; exact hne.2.1 (by simpa using congr_arg (fun x ↦ x - i) h)
    have hd2 : i ≠ i + 1 := by
      intro h; exact hne.1 (by simpa using congr_arg (fun x ↦ x - i) h)
    have hd3 : i - 1 ≠ i + 1 := by
      intro h; exact hne.2.2.symm (by simpa [sub_eq_add_neg] using congr_arg (fun x ↦ x - i) h)
    rw [Finset.card_insert_of_notMem (by simp [hd1, hd2]),
      Finset.card_insert_of_notMem (by simp [hd3]), Finset.card_singleton]
  have hneU : (Finset.univ : Finset (Fin N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rw [matrixSparsity_eq_max, matrixRowSparsity_eq_sup, matrixRowSparsity_eq_sup]
  have h1 : (Finset.univ.sup fun i : Fin N ↦
      (Finset.univ.filter fun j ↦ advectionMatrix N r i j ≠ 0).card) = 3 := by
    simp_rw [hrow_card]
    exact Finset.sup_const hneU 3
  have h2 : (Finset.univ.sup fun i : Fin N ↦
      (Finset.univ.filter fun j ↦ (advectionMatrix N r)ᵀ i j ≠ 0).card) = 3 := by
    simp_rw [hcol_card]
    exact Finset.sup_const hneU 3
  rw [h1, h2, max_self]

/-- The block-encoded Hamiltonian `H = [[0, i A], [-i A†, 0]]` has the exact same sparsity as `A`
(Section IV, `main.tex:357`). -/
theorem hamiltonianEmbedding_sparsity {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    matrixSparsity (hamiltonianEmbedding A) = matrixSparsity A := by
  classical
  have hH_row_inl : ∀ i : n,
      (Finset.univ.filter fun j : n ⊕ n ↦ hamiltonianEmbedding A (Sum.inl i) j ≠ 0).card =
        (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card := by
    intro i
    refine (Finset.card_bij (fun j _ ↦ Sum.inr j) ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hamiltonianEmbedding_eq_fromBlocks,
        Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul] at hj ⊢
      exact mul_ne_zero Complex.I_ne_zero hj
    · intro a _ b _ h; exact Sum.inr.inj h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hamiltonianEmbedding_eq_fromBlocks]
        at hb
      cases b with
      | inl j => simp at hb
      | inr j =>
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul] at hb
        exact right_ne_zero_of_mul hb
  have hH_row_inr : ∀ i : n,
      (Finset.univ.filter fun j : n ⊕ n ↦ hamiltonianEmbedding A (Sum.inr i) j ≠ 0).card =
        (Finset.univ.filter fun j : n ↦ Aᵀ i j ≠ 0).card := by
    intro i
    refine (Finset.card_bij (fun j _ ↦ Sum.inl j) ?_ ?_ ?_).symm
    · intro j hj
      have hj' : A j i ≠ 0 := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hamiltonianEmbedding_eq_fromBlocks,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (star_ne_zero.mpr hj')
    · intro a _ b _ h; exact Sum.inl.inj h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hamiltonianEmbedding_eq_fromBlocks]
        at hb
      cases b with
      | inr j => simp at hb
      | inl j =>
        refine ⟨j, ?_, rfl⟩
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul,
          Matrix.conjTranspose_apply] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, star_ne_zero.mp (right_ne_zero_of_mul hb)⟩
  have hH_row : matrixRowSparsity (hamiltonianEmbedding A) = matrixSparsity A := by
    rw [matrixRowSparsity_eq_sup, matrixSparsity_eq_max, matrixRowSparsity_eq_sup,
      matrixRowSparsity_eq_sup]
    apply le_antisymm
    · refine Finset.sup_le fun s _ ↦ ?_
      cases s with
      | inl i =>
        rw [hH_row_inl i]
        exact le_max_of_le_left (Finset.le_sup (f := fun i ↦
          (Finset.univ.filter fun j ↦ A i j ≠ 0).card) (Finset.mem_univ i))
      | inr i =>
        rw [hH_row_inr i]
        exact le_max_of_le_right (Finset.le_sup (f := fun i ↦
          (Finset.univ.filter fun j ↦ Aᵀ i j ≠ 0).card) (Finset.mem_univ i))
    · refine max_le (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · rw [← hH_row_inl i]
        exact Finset.le_sup (f := fun s ↦
          (Finset.univ.filter fun j ↦ hamiltonianEmbedding A s j ≠ 0).card)
          (Finset.mem_univ (Sum.inl i))
      · rw [← hH_row_inr i]
        exact Finset.le_sup (f := fun s ↦
          (Finset.univ.filter fun j ↦ hamiltonianEmbedding A s j ≠ 0).card)
          (Finset.mem_univ (Sum.inr i))
  have hH_trans_row : matrixRowSparsity (hamiltonianEmbedding A)ᵀ = matrixSparsity A := by
    have hH_herm : (hamiltonianEmbedding A)ᴴ = hamiltonianEmbedding A := by
      rw [hamiltonianEmbedding_eq_fromBlocks, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose]
      simp
    have hcard_eq : ∀ s : n ⊕ n,
        (Finset.univ.filter fun j : n ⊕ n ↦ (hamiltonianEmbedding A)ᵀ s j ≠ 0).card =
          (Finset.univ.filter fun j : n ⊕ n ↦ hamiltonianEmbedding A s j ≠ 0).card := by
      intro s
      congr 1; ext j
      have hentry : (hamiltonianEmbedding A)ᵀ s j = star (hamiltonianEmbedding A s j) := by
        have := congr_fun (congr_fun hH_herm j) s
        simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this.symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hentry, star_ne_zero]
    rw [matrixRowSparsity_eq_sup]
    simp_rw [hcard_eq]
    rw [← matrixRowSparsity_eq_sup, hH_row]
  rw [matrixSparsity_eq_max, hH_row, hH_trans_row, max_self]

end Papers.arxiv_2312_09784

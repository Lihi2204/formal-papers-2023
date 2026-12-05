module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin-chain XYZ Hamiltonian and second-order Suzuki–Trotter bounds (§2.1)

This module formalizes Section 2.1 ("Time Evolution", `main.tex:83–115`) of Robertson, Akhriev,
Vala, and Zhuk (`arXiv:2301.08609`).

## Main results

* **Spin-1/2 and site-operator algebra (`main.tex:90`)**: `spinX_isHermitian`, `spinY_isHermitian`,
  `spinZ_isHermitian`, `spinX_spinY_commutator`, `siteOp_commute_of_ne`, and
  `twoSiteTerm_commute_of_disjoint`.
* **XYZ Hamiltonian and exact Schrödinger evolution (Eq. (1)–(2), `main.tex:86–101`)**:
  `xyzHamiltonian_isHermitian`, `xyzHamiltonian_eq_add` (`H_XYZ = H_1 + H_2 + H_Z`),
  `exactTimeEvolution_mem_unitaryGroup`, `exactTimeEvolution_add`, `hasDerivAt_exactTimeEvolution`,
  `hasDerivAt_schrodingerState`, and `norm_neelState`.
* **Symmetric second-order Suzuki–Trotter operator (Eq. (3), `main.tex:103–115`)**:
  `suzukiTrotter2_eq_five_exps`, `suzukiTrotter2_mem_unitaryGroup`,
  `suzukiTrotter2_neg_eq_conjTranspose`, `trotterEvenHalf_mul_self`, and
  `suzukiTrotter2_pow_succ_fused` (half-step fusion).
* **Local `O(dt^3)` and global `O(t^3 / r^2)` Suzuki–Trotter error bounds (Eq. (4),
  `main.tex:111–113`)**: `strang2_error_bound`, `strang3_error_bound`,
  `suzukiTrotter2_error_bound`, `suzukiTrotter2_isBigO`, and `suzukiTrotter2_pow_error_bound`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum NormedSpace
open scoped Topology

/-! ### Spin-1/2 and single-site operator algebra -/

/-- `S^x` is Hermitian. -/
theorem spinX_isHermitian : spinX.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, spinX_apply]

/-- `S^y` is Hermitian. -/
theorem spinY_isHermitian : spinY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, spinY_apply] <;> ring

/-- `S^z` is Hermitian. -/
theorem spinZ_isHermitian : spinZ.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, spinZ_apply]

/-- `(S^x)² = (1/4) I`. -/
theorem spinX_mul_self : spinX * spinX = ((4 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinX_apply] <;> ring

/-- `(S^y)² = (1/4) I`. -/
theorem spinY_mul_self : spinY * spinY = ((4 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinY_apply] <;>
    linear_combination (-(1 / 4 : ℂ)) * Complex.I_sq

/-- `(S^z)² = (1/4) I`. -/
theorem spinZ_mul_self : spinZ * spinZ = ((4 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinZ_apply] <;> ring

/-- Canonical `su(2)` spin-1/2 commutation relation `[S^x, S^y] = i S^z`. -/
theorem spinX_spinY_commutator : spinX * spinY - spinY * spinX = Complex.I • spinZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinX_apply, spinY_apply, spinZ_apply] <;> ring

/-- Canonical `su(2)` spin-1/2 commutation relation `[S^y, S^z] = i S^x`. -/
theorem spinY_spinZ_commutator : spinY * spinZ - spinZ * spinY = Complex.I • spinX := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinX_apply, spinY_apply, spinZ_apply] <;> ring

/-- Canonical `su(2)` spin-1/2 commutation relation `[S^z, S^x] = i S^y`. -/
theorem spinZ_spinX_commutator : spinZ * spinX - spinX * spinZ = Complex.I • spinY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, spinX_apply, spinY_apply, spinZ_apply]
  · linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · linear_combination (-(1 / 2 : ℂ)) * Complex.I_sq

/-- Lifting the identity matrix to site `i` yields the `L`-qubit identity matrix. -/
theorem siteOp_one (L : ℕ) (i : Fin L) :
    siteOp L i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  rw [siteOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases hoff : ∀ j, j ≠ i → y j = x j
    · have hne : y i ≠ x i := by
        intro heq
        apply h
        funext j
        by_cases hj : j = i
        · exact hj ▸ heq
        · exact hoff j hj
      rw [ite_eq_left hoff, ite_eq_right hne]
    · rw [ite_eq_right hoff]

/-- Lifting preserves single-site matrix multiplication on the same site `i`. -/
theorem siteOp_mul (L : ℕ) (i : Fin L) (M N : Matrix Bool Bool ℂ) :
    siteOp L i M * siteOp L i N = siteOp L i (M * N) := by
  ext y x
  rw [Matrix.mul_apply, siteOp_apply]
  by_cases hoff : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left hoff, Matrix.mul_apply]
    have hsupp : ∀ z : Fin L → Bool,
        z ≠ Function.update x i false → z ≠ Function.update x i true →
          siteOp L i M y z * siteOp L i N z x = 0 := by
      intro z hz0 hz1
      have hnot : ¬(∀ j, j ≠ i → z j = x j) := by
        intro hzx
        cases hzi : z i
        · apply hz0
          funext j
          by_cases hj : j = i
          · subst hj; simp [hzi]
          · simp [hj, hzx j hj]
        · apply hz1
          funext j
          by_cases hj : j = i
          · subst hj; simp [hzi]
          · simp [hj, hzx j hj]
      rw [siteOp_apply L i N, ite_eq_right hnot, mul_zero]
    have hne : Function.update x i false ≠ Function.update x i true := by
      intro heq
      have := congr_fun heq i
      simp at this
    rw [Finset.sum_eq_add (Function.update x i false) (Function.update x i true) hne]
    · simp only [Fintype.sum_bool, siteOp_apply]
      have hf1 : ∀ j, j ≠ i → y j = Function.update x i false j := fun j hj => by
        rw [Function.update_of_ne hj]; exact hoff j hj
      have hf2 : ∀ j, j ≠ i → Function.update x i false j = x j := fun j hj =>
        Function.update_of_ne hj _ _
      have ht1 : ∀ j, j ≠ i → y j = Function.update x i true j := fun j hj => by
        rw [Function.update_of_ne hj]; exact hoff j hj
      have ht2 : ∀ j, j ≠ i → Function.update x i true j = x j := fun j hj =>
        Function.update_of_ne hj _ _
      rw [ite_eq_left hf1, ite_eq_left hf2, ite_eq_left ht1, ite_eq_left ht2,
        Function.update_self, Function.update_self, add_comm]
    · intro z _ ⟨h0, h1⟩
      exact hsupp z h0 h1
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hoff]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hyz : ∀ j, j ≠ i → y j = z j
    · have hzx : ¬(∀ j, j ≠ i → z j = x j) := by
        intro hzx
        exact hoff fun j hj => (hyz j hj).trans (hzx j hj)
      rw [siteOp_apply L i N, ite_eq_right hzx, mul_zero]
    · rw [siteOp_apply L i M, ite_eq_right hyz, zero_mul]

/-- Conjugate transpose commutes with single-site lifting. -/
theorem siteOp_conjTranspose (L : ℕ) (i : Fin L) (M : Matrix Bool Bool ℂ) :
    (siteOp L i M)ᴴ = siteOp L i Mᴴ := by
  ext y x
  rw [conjTranspose_apply, siteOp_apply, siteOp_apply, conjTranspose_apply]
  have heq : (∀ j, j ≠ i → x j = y j) ↔ (∀ j, j ≠ i → y j = x j) := by
    constructor <;> intro h j hj <;> exact (h j hj).symm
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h, star_zero]

/-- Single-site lift of a Hermitian operator is Hermitian. -/
theorem siteOp_isHermitian (L : ℕ) (i : Fin L) {M : Matrix Bool Bool ℂ} (hM : M.IsHermitian) :
    (siteOp L i M).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp_conjTranspose, hM.eq]

/-- Product of two single-site lifts on distinct sites `i ≠ j` (entrywise formula). -/
theorem siteOp_mul_siteOp_of_ne (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) (y x : Fin L → Bool) :
    (siteOp L i M * siteOp L j N) y x =
      if ∀ k, k ≠ i → k ≠ j → y k = x k then M (y i) (x i) * N (y j) (x j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hoff : ∀ k, k ≠ i → k ≠ j → y k = x k
  · rw [ite_eq_left hoff]
    let z0 : Fin L → Bool := Function.update x j (y j)
    rw [Finset.sum_eq_single z0]
    · rw [siteOp_apply, siteOp_apply]
      have hyz : ∀ k, k ≠ i → y k = z0 k := by
        intro k hki
        by_cases hkj : k = j
        · subst hkj; simp [z0]
        · simp [z0, hkj, hoff k hki hkj]
      have hzx : ∀ k, k ≠ j → z0 k = x k := fun k hkj => by simp [z0, hkj]
      rw [ite_eq_left hyz, ite_eq_left hzx]
      simp [z0, hij]
    · intro z _ hz
      by_cases hyz : ∀ k, k ≠ i → y k = z k
      · have hzx : ¬(∀ k, k ≠ j → z k = x k) := by
          intro hzx
          apply hz
          funext k
          by_cases hkj : k = j
          · rw [hkj]; simp [z0, (hyz j hij.symm).symm]
          · simp [z0, hkj, hzx k hkj]
        rw [siteOp_apply L j N, ite_eq_right hzx, mul_zero]
      · rw [siteOp_apply L i M, ite_eq_right hyz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z0) h
  · rw [ite_eq_right hoff]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hyz : ∀ k, k ≠ i → y k = z k
    · have hzx : ¬(∀ k, k ≠ j → z k = x k) := by
        intro hzx
        exact hoff fun k hki hkj => (hyz k hki).trans (hzx k hkj)
      rw [siteOp_apply L j N, ite_eq_right hzx, mul_zero]
    · rw [siteOp_apply L i M, ite_eq_right hyz, zero_mul]

/-- Operators lifted to distinct sites `i ≠ j` commute. -/
theorem siteOp_commute_of_ne (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) :
    Commute (siteOp L i M) (siteOp L j N) := by
  rw [Commute, SemiconjBy]
  ext y x
  rw [siteOp_mul_siteOp_of_ne L hij, siteOp_mul_siteOp_of_ne L hij.symm]
  have hiff : (∀ k, k ≠ i → k ≠ j → y k = x k) ↔ (∀ k, k ≠ j → k ≠ i → y k = x k) := by
    constructor <;> intro h k h1 h2 <;> exact h k h2 h1
  by_cases h : ∀ k, k ≠ i → k ≠ j → y k = x k
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Two-site lift `twoSiteOp w` is a `⋆`-algebra homomorphism from `Matrix (Fin 2 → Bool)`. -/
theorem twoSiteOp_mul {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M N : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    twoSiteOp w M * twoSiteOp w N = twoSiteOp w (M * N) := by
  ext y x
  rw [Matrix.mul_apply, twoSiteOp_apply]
  by_cases hoff : ∀ j, (¬∃ k, w k = j) → y j = x j
  · rw [ite_eq_left hoff, Matrix.mul_apply]
    let e := splitEquiv w
    have hsum :
        ∑ z : Fin L → Bool, twoSiteOp w M y z * twoSiteOp w N z x =
          ∑ b : Fin 2 → Bool,
            twoSiteOp w M y (e.symm (b, (e x).2)) * twoSiteOp w N (e.symm (b, (e x).2)) x := by
      rw [← Fintype.sum_equiv e.symm _ (fun z => twoSiteOp w M y z * twoSiteOp w N z x)
        (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (e x).2]
      · intro r _ hr
        have hnot : ¬(∀ j, (¬∃ k, w k = j) → e.symm (b, r) j = x j) := by
          intro h
          apply hr
          funext j
          have := h j.1 j.2
          rw [splitEquiv_symm_apply_of_not w b r j.1 j.2] at this
          simpa [e, splitEquiv_apply_snd] using this
        rw [twoSiteOp_apply w N, ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [twoSiteOp_apply, twoSiteOp_apply]
    have h1 : ∀ j, (¬∃ k, w k = j) → y j = e.symm (b, (e x).2) j := by
      intro j hj
      rw [splitEquiv_symm_apply_of_not w b (e x).2 j hj, splitEquiv_apply_snd]
      exact hoff j hj
    have h2 : ∀ j, (¬∃ k, w k = j) → e.symm (b, (e x).2) j = x j := by
      intro j hj
      rw [splitEquiv_symm_apply_of_not w b (e x).2 j hj, splitEquiv_apply_snd]
    have hc : e.symm (b, (e x).2) ∘ w = b := by
      funext k
      exact splitEquiv_symm_apply_wire w b (e x).2 k
    rw [ite_eq_left h1, ite_eq_left h2, hc]
  · rw [ite_eq_right hoff]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hyz : ∀ j, (¬∃ k, w k = j) → y j = z j
    · have hzx : ¬(∀ j, (¬∃ k, w k = j) → z j = x j) := by
        intro hzx
        exact hoff fun j hj => (hyz j hj).trans (hzx j hj)
      rw [twoSiteOp_apply w N, ite_eq_right hzx, mul_zero]
    · rw [twoSiteOp_apply w M, ite_eq_right hyz, zero_mul]

/-- `twoSiteOp w` preserves the identity matrix. -/
theorem twoSiteOp_one {L : ℕ} (w : Fin 2 ↪ Fin L) :
    twoSiteOp w (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) = 1 := by
  ext y x
  rw [twoSiteOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases hoff : ∀ j, (¬∃ k, w k = j) → y j = x j
    · have hne : y ∘ w ≠ x ∘ w := by
        intro heq
        apply h
        funext j
        by_cases hj : ∃ k, w k = j
        · rcases hj with ⟨k, rfl⟩
          exact congr_fun heq k
        · exact hoff j hj
      rw [ite_eq_left hoff, ite_eq_right hne]
    · rw [ite_eq_right hoff]

/-- `twoSiteOp w` is linear (additive and scalar-homogeneous). -/
theorem twoSiteOp_add {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M N : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    twoSiteOp w (M + N) = twoSiteOp w M + twoSiteOp w N := by
  ext y x
  simp only [twoSiteOp_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `twoSiteOp w` preserves scalar multiplication. -/
theorem twoSiteOp_smul {L : ℕ} (w : Fin 2 ↪ Fin L) (c : ℂ)
    (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    twoSiteOp w (c • M) = c • twoSiteOp w M := by
  ext y x
  simp only [twoSiteOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem matrix_expSeries_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • A ^ n) := by
    let C : ℝ := 1 + ∑ r : ι, ∑ c : ι, ‖A r c‖
    have hC : 0 ≤ C := by positivity
    have hpow_le : ∀ n : ℕ, ∀ r c : ι, ‖(A ^ n) r c‖ ≤ C ^ n := by
      intro n
      induction n with
      | zero =>
        intro r c
        rw [pow_zero, pow_zero, Matrix.one_apply]
        split_ifs <;> simp
      | succ n ih =>
        intro r c
        rw [pow_succ, pow_succ, Matrix.mul_apply]
        calc
          ‖∑ k : ι, (A ^ n) r k * A k c‖
            ≤ ∑ k : ι, ‖(A ^ n) r k * A k c‖ := norm_sum_le _ _
          _ ≤ ∑ k : ι, C ^ n * ‖A k c‖ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (ih r k) (norm_nonneg _)
          _ = C ^ n * ∑ k : ι, ‖A k c‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ C ^ n * C := by
              gcongr
              have hle : ∑ k : ι, ‖A k c‖ ≤ ∑ r' : ι, ∑ c' : ι, ‖A r' c'‖ := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact Finset.single_le_sum (fun c' _ => norm_nonneg (A k c')) (Finset.mem_univ c)
              linarith
    have hentry : ∀ i j : ι, Summable (fun n : ℕ => (((n.factorial : ℚ)⁻¹) • A ^ n) i j) := by
      intro i j
      refine Summable.of_norm_bounded (g := fun n : ℕ => C ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial C) fun n => ?_
      change ‖((n.factorial : ℚ)⁻¹ • (A ^ n) i j : ℂ)‖ ≤ C ^ n / (n.factorial : ℝ)
      rw [Rat.smul_def, norm_mul, Complex.norm_ratCast, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left (hpow_le n i j) (by positivity)
    exact Pi.summable.mpr fun i => Pi.summable.mpr fun j => hentry i j
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hsum.hasSum

private theorem map_matrix_exp {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] [Algebra ℚ B]
    (f : Matrix ι ι ℂ →+* B) (hf : Continuous f) (A : Matrix ι ι ℂ) :
    f (NormedSpace.exp A) = NormedSpace.exp (f A) := by
  have h1 : HasSum (fun n : ℕ => f (((n.factorial : ℚ)⁻¹) • A ^ n)) (f (NormedSpace.exp A)) :=
    (matrix_expSeries_hasSum A).map f.toAddMonoidHom hf
  have h2 : (fun n : ℕ => f (((n.factorial : ℚ)⁻¹) • A ^ n)) =
      fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (f A) ^ n := by
    funext n
    rw [map_rat_smul f, map_pow]
  rw [h2] at h1
  exact h1.tsum_eq.symm.trans (by rw [NormedSpace.exp_eq_tsum_rat])

/-- `twoSiteOp w` commutes with the matrix exponential. -/
theorem twoSiteOp_exp {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    twoSiteOp w (NormedSpace.exp M) = NormedSpace.exp (twoSiteOp w M) := by
  let f : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ →+*
      Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
    { toFun := twoSiteOp w
      map_one' := twoSiteOp_one w
      map_mul' := fun A B => (twoSiteOp_mul w A B).symm
      map_zero' := by ext y x; simp [twoSiteOp_apply]
      map_add' := twoSiteOp_add w }
  have hcont : Continuous f := by
    refine continuous_pi fun y => continuous_pi fun x => ?_
    change Continuous fun A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ => twoSiteOp w A y x
    simp only [twoSiteOp_apply]
    split_ifs
    · exact (continuous_apply (x ∘ w)).comp (continuous_apply (y ∘ w))
    · exact continuous_const
  exact map_matrix_exp f hcont M

/-- `twoSiteOp w` agrees with `Cslib.Quantum.place w` on unitary 2-qubit gates. -/
theorem twoSiteOp_eq_place {L : ℕ} (w : Fin 2 ↪ Fin L) (U : Gate 2) :
    twoSiteOp w (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (place w U : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) := by
  ext y x
  rw [twoSiteOp_apply, place_apply]

/-- A product of two single-site lifts `M` on `w 0` and `N` on `w 1` equals the two-site lift
`twoSiteOp w (siteOp 2 0 M * siteOp 2 1 N)`. -/
theorem siteOp_mul_siteOp_eq_twoSiteOp {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M N : Matrix Bool Bool ℂ) :
    siteOp L (w 0) M * siteOp L (w 1) N =
      twoSiteOp w (siteOp 2 0 M * siteOp 2 1 N) := by
  have h01 : w 0 ≠ w 1 := fun h => by
    have := w.injective h
    exact absurd this (by decide)
  ext y x
  rw [siteOp_mul_siteOp_of_ne L h01, twoSiteOp_apply,
    siteOp_mul_siteOp_of_ne 2 (by decide : (0 : Fin 2) ≠ 1)]
  have hvac : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → (y ∘ w) k = (x ∘ w) k := by
    intro k hk0 hk1; fin_cases k <;> contradiction
  rw [ite_eq_left hvac]
  have hiff : (∀ k, k ≠ w 0 → k ≠ w 1 → y k = x k) ↔ (∀ j, (¬∃ k, w k = j) → y j = x j) := by
    constructor
    · intro h j hj
      exact h j (fun h0 => hj ⟨0, h0.symm⟩) (fun h1 => hj ⟨1, h1.symm⟩)
    · intro h j hj0 hj1
      refine h j ?_
      rintro ⟨k, rfl⟩
      fin_cases k
      · exact hj0 rfl
      · exact hj1 rfl
  by_cases hc : ∀ k, k ≠ w 0 → k ≠ w 1 → y k = x k
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; rfl
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

/-- Each nearest-neighbor bond interaction `twoSiteTerm p i` equals `twoSiteOp` applied to the
local 2-qubit Hamiltonian `localTwoSiteTerm (p.alpha i) (p.beta i) (p.delta i)`. -/
theorem twoSiteTerm_eq_twoSiteOp {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) (hi1 : i.1 + 1 < L) :
    twoSiteTerm p i =
      twoSiteOp (adjacentWires i.1 hi1) (localTwoSiteTerm (p.alpha i) (p.beta i) (p.delta i)) := by
  rw [twoSiteTerm_eq p i hi1, localTwoSiteTerm_eq, twoSiteOp_add, twoSiteOp_add,
    twoSiteOp_smul, twoSiteOp_smul, twoSiteOp_smul]
  rw [← siteOp_mul_siteOp_eq_twoSiteOp (adjacentWires i.1 hi1),
    ← siteOp_mul_siteOp_eq_twoSiteOp (adjacentWires i.1 hi1),
    ← siteOp_mul_siteOp_eq_twoSiteOp (adjacentWires i.1 hi1)]
  simp only [adjacentWires_zero, adjacentWires_one]

/-- Every bond term `h_{i, i+1}` is Hermitian. -/
theorem twoSiteTerm_isHermitian {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) :
    (twoSiteTerm p i).IsHermitian := by
  have hi1 : i.1 + 1 < L := by omega
  rw [twoSiteTerm_eq p i hi1]
  have hne : (⟨i.1, Nat.lt_of_succ_lt hi1⟩ : Fin L) ≠ ⟨i.1 + 1, hi1⟩ := by
    simp [Fin.ext_iff]
  have hterm : ∀ (c : ℝ) (M : Matrix Bool Bool ℂ), M.IsHermitian →
      ((c : ℂ) • (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ M *
        siteOp L ⟨i.1 + 1, hi1⟩ M)).IsHermitian := by
    intro c M hM
    rw [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      conjTranspose_mul, (siteOp_isHermitian L _ hM).eq, (siteOp_isHermitian L _ hM).eq,
      (siteOp_commute_of_ne L hne M M).eq]
  exact ((hterm _ _ spinX_isHermitian).add (hterm _ _ spinY_isHermitian)).add
    (hterm _ _ spinZ_isHermitian)

/-- Bond terms `h_{i, i+1}` and `h_{j, j+1}` supported on disjoint pairs of sites commute. -/
theorem twoSiteTerm_commute_of_disjoint {L : ℕ} (p : XYZParams L) {i j : Fin (L - 1)}
    (hdisj : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    Commute (twoSiteTerm p i) (twoSiteTerm p j) := by
  have hi1 : i.1 + 1 < L := by omega
  have hj1 : j.1 + 1 < L := by omega
  rw [twoSiteTerm_eq p i hi1, twoSiteTerm_eq p j hj1]
  have hne00 : (⟨i.1, Nat.lt_of_succ_lt hi1⟩ : Fin L) ≠ ⟨j.1, Nat.lt_of_succ_lt hj1⟩ := by
    simp [Fin.ext_iff]; omega
  have hne01 : (⟨i.1, Nat.lt_of_succ_lt hi1⟩ : Fin L) ≠ ⟨j.1 + 1, hj1⟩ := by
    simp [Fin.ext_iff]; omega
  have hne10 : (⟨i.1 + 1, hi1⟩ : Fin L) ≠ ⟨j.1, Nat.lt_of_succ_lt hj1⟩ := by
    simp [Fin.ext_iff]; omega
  have hne11 : (⟨i.1 + 1, hi1⟩ : Fin L) ≠ ⟨j.1 + 1, hj1⟩ := by
    simp [Fin.ext_iff]; omega
  have hpair : ∀ (M N : Matrix Bool Bool ℂ),
      Commute
        (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ M * siteOp L ⟨i.1 + 1, hi1⟩ M)
        (siteOp L ⟨j.1, Nat.lt_of_succ_lt hj1⟩ N * siteOp L ⟨j.1 + 1, hj1⟩ N) := fun M N =>
    ((siteOp_commute_of_ne L hne00 M N).mul_right (siteOp_commute_of_ne L hne01 M N)).mul_left
      ((siteOp_commute_of_ne L hne10 M N).mul_right (siteOp_commute_of_ne L hne11 M N))
  refine Commute.add_left (Commute.add_left ?_ ?_) ?_ <;>
    refine Commute.add_right (Commute.add_right ?_ ?_) ?_ <;>
    exact ((hpair _ _).smul_left _).smul_right _

/-! ### XYZ Hamiltonian, specializations, and exact Schrödinger evolution (Eq. (1)–(2)) -/

/-- The XYZ spin-chain Hamiltonian `H_XYZ` is Hermitian (Eq. (1), `main.tex:86–88`). -/
theorem xyzHamiltonian_isHermitian {L : ℕ} (p : XYZParams L) :
    (xyzHamiltonian p).IsHermitian := by
  rw [xyzHamiltonian_eq]
  have h1 : (-(∑ i : Fin (L - 1), twoSiteTerm p i)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (twoSiteTerm_isHermitian p i).eq
  have h2 : (∑ i : Fin L, (p.field i : ℂ) • siteOp L i spinZ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      (siteOp_isHermitian L i spinZ_isHermitian).eq]
  exact h1.add h2

/-- Decomposition `H_XYZ = H_1 + H_2 + H_Z` into odd bonds, even bonds, and field
(`main.tex:101`). -/
theorem xyzHamiltonian_eq_add {L : ℕ} (p : XYZParams L) :
    xyzHamiltonian p = oddBondHamiltonian p + evenBondHamiltonian p + fieldHamiltonian p := by
  rw [xyzHamiltonian_eq, oddBondHamiltonian_eq, evenBondHamiltonian_eq, fieldHamiltonian_eq]
  have hpart :
      ∑ i : Fin (L - 1), twoSiteTerm p i =
        (∑ i : Fin (L - 1) with i.1 % 2 = 1, twoSiteTerm p i) +
          (∑ i : Fin (L - 1) with i.1 % 2 = 0, twoSiteTerm p i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (L - 1) => i.1 % 2 = 1)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hpart, neg_add]

/-- Recovery of the XXZ Hamiltonian by setting `α_i = β_i = 1` (`main.tex:90`). -/
theorem xyzHamiltonian_xxz (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ)
    (i : Fin (L - 1)) (hi1 : i.1 + 1 < L) :
    twoSiteTerm (xxzParams L delta field) i =
      siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinX * siteOp L ⟨i.1 + 1, hi1⟩ spinX +
        siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinY * siteOp L ⟨i.1 + 1, hi1⟩ spinY +
        (delta i : ℂ) •
          (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinZ * siteOp L ⟨i.1 + 1, hi1⟩ spinZ) := by
  rw [twoSiteTerm_eq _ i hi1]
  simp [xxzParams_alpha, xxzParams_beta, xxzParams_delta]

/-- Recovery of the isotropic XXX Hamiltonian by setting `α_i = β_i = Δ_i = 1` (`main.tex:90`). -/
theorem xyzHamiltonian_xxx (L : ℕ) (field : Fin L → ℝ) (i : Fin (L - 1)) (hi1 : i.1 + 1 < L) :
    twoSiteTerm (xxxParams L field) i =
      siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinX * siteOp L ⟨i.1 + 1, hi1⟩ spinX +
        siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinY * siteOp L ⟨i.1 + 1, hi1⟩ spinY +
        siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinZ * siteOp L ⟨i.1 + 1, hi1⟩ spinZ := by
  rw [twoSiteTerm_eq _ i hi1]
  simp [xxxParams_alpha, xxxParams_beta, xxxParams_delta]

/-- Exponential of `i t H` for any Hermitian matrix `H` and real `t` is unitary. -/
theorem exp_i_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  have hstar : star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
    rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul,
      RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, hH.eq, neg_mul, neg_smul]
  rw [hstar,
    ← Matrix.exp_add_of_commute ((Complex.I * (t : ℂ)) • H) (-((Complex.I * (t : ℂ)) • H))
      (Commute.neg_right (Commute.refl ((Complex.I * (t : ℂ)) • H))),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Exponential of `-i t H` for any Hermitian matrix `H` and real `t` is unitary. -/
theorem exp_neg_i_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  have h := exp_i_smul_mem_unitaryGroup hH (-t)
  simpa [neg_mul, mul_neg] using h

/-- Exact time-evolution operator `U(t) = exp(-i H_XYZ t)` is unitary (Eq. (2), `main.tex:95`). -/
theorem exactTimeEvolution_mem_unitaryGroup {L : ℕ} (p : XYZParams L) (t : ℝ) :
    exactTimeEvolution p t ∈ unitaryGroup (Fin L → Bool) ℂ := by
  rw [exactTimeEvolution_eq]
  exact exp_neg_i_smul_mem_unitaryGroup (xyzHamiltonian_isHermitian p) t

/-- `U(0) = I`. -/
theorem exactTimeEvolution_zero {L : ℕ} (p : XYZParams L) :
    exactTimeEvolution p 0 = 1 := by
  simp [exactTimeEvolution_eq]

/-- Semigroup/group law `U(s + t) = U(s) U(t)` for exact time evolution. -/
theorem exactTimeEvolution_add {L : ℕ} (p : XYZParams L) (s t : ℝ) :
    exactTimeEvolution p (s + t) = exactTimeEvolution p s * exactTimeEvolution p t := by
  rw [exactTimeEvolution_eq, exactTimeEvolution_eq, exactTimeEvolution_eq]
  have hadd : (-(Complex.I * ((s + t : ℝ) : ℂ))) • xyzHamiltonian p =
      (-(Complex.I * (s : ℂ))) • xyzHamiltonian p +
        (-(Complex.I * (t : ℂ))) • xyzHamiltonian p := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hadd]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

/-- Time reversal `U(-t) = U(t)†`. -/
theorem exactTimeEvolution_neg_eq_conjTranspose {L : ℕ} (p : XYZParams L) (t : ℝ) :
    exactTimeEvolution p (-t) = (exactTimeEvolution p t)ᴴ := by
  rw [exactTimeEvolution_eq, exactTimeEvolution_eq, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, RCLike.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    (xyzHamiltonian_isHermitian p).eq]
  congr 1
  simp [mul_neg]

/-- Exact time evolution preserves state norm: `‖|ψ(t)⟩‖ = ‖|ψ(0)⟩‖`. -/
theorem norm_schrodingerState {L : ℕ} (p : XYZParams L) (t : ℝ) (ψ₀ : Qubits L) :
    ‖schrodingerState p t ψ₀‖ = ‖ψ₀‖ := by
  rw [schrodingerState_eq]
  exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
    (exactTimeEvolution_mem_unitaryGroup p t) ψ₀

/-- The Néel initial state `|1010...10⟩` is normalized (`main.tex:98`). -/
theorem norm_neelState (L : ℕ) : ‖neelState L‖ = 1 := by
  rw [neelState_eq]
  exact norm_ket (neelBitstring L)

/-- Helper: `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp`. -/
theorem toEuclideanCLM_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  let f : Matrix ι ι ℂ →+* (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toRingHom
  have hcont : Continuous f := by
    let e : Matrix ι ι ℂ →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    exact e.continuous_of_finiteDimensional
  exact map_matrix_exp f hcont A

/-- Operator-level Schrödinger ODE `d/dt U(t) = -i H_XYZ U(t)` (`main.tex:92–96`). -/
theorem hasDerivAt_exactTimeEvolution {L : ℕ} (p : XYZParams L) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p u))
      ((-Complex.I • Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (xyzHamiltonian p)) *
        Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p t)) t := by
  let A : EuclideanSpace ℂ (Fin L → Bool) →L[ℂ] EuclideanSpace ℂ (Fin L → Bool) :=
    (-Complex.I) • Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (xyzHamiltonian p)
  have hfun : ∀ u : ℝ,
      Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p u) =
        NormedSpace.exp (u • A) := by
    intro u
    rw [exactTimeEvolution_eq, toEuclideanCLM_exp, map_smul]
    congr 1
    ext ψ i
    simp only [A, smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hfn : (fun u : ℝ =>
      Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p u)) =
      fun u : ℝ => NormedSpace.exp (u • A) := funext hfun
  rw [hfn, hfun t]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t

/-- State-level Schrödinger equation `d/dt |ψ(t)⟩ = -i H_XYZ |ψ(t)⟩` (Eq. (2), `main.tex:92–96`). -/
theorem hasDerivAt_schrodingerState {L : ℕ} (p : XYZParams L) (t : ℝ) (ψ₀ : Qubits L) :
    HasDerivAt (fun u : ℝ => schrodingerState p u ψ₀)
      ((-Complex.I) •
        Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (xyzHamiltonian p)
          (schrodingerState p t ψ₀)) t := by
  let ev : (Qubits L →L[ℂ] Qubits L) →L[ℝ] Qubits L :=
    (ContinuousLinearMap.apply ℂ (Qubits L) ψ₀).restrictScalars ℝ
  have h1 : HasFDerivAt
      (ev ∘ fun u : ℝ =>
        Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p u))
      (ev.comp (ContinuousLinearMap.toSpanSingleton ℝ
        ((-Complex.I • Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (xyzHamiltonian p)) *
          Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p t)))) t :=
    ev.hasFDerivAt.comp t (hasDerivAt_exactTimeEvolution p t)
  rw [ContinuousLinearMap.comp_toSpanSingleton] at h1
  simpa [Function.comp_def, ev, schrodingerState_eq, mul_apply_eq_comp] using h1.hasDerivAt

/-! ### Commuting layer collapse and symmetric second-order Suzuki–Trotter operator (Eq. (3)) -/

private theorem foldr_mul_exp_of_pairwise_commute {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (f : α → Matrix ι ι ℂ)
    (hcomm : l.Pairwise (fun a b => Commute (f a) (f b))) :
    l.foldr (fun a acc => NormedSpace.exp (f a) * acc) 1 =
      NormedSpace.exp (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hcomm
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [ih hcomm.2]
    have hc : Commute (f a) (tl.map f).sum := by
      have : ∀ (ms : List α), (∀ b ∈ ms, Commute (f a) (f b)) →
          Commute (f a) (ms.map f).sum := by
        intro ms hms
        induction ms with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          exact (hms b List.mem_cons_self).add_right
            (ihb fun c hc => hms c (List.mem_cons_of_mem b hc))
      exact this tl hcomm.1
    exact (Matrix.exp_add_of_commute (f a) (tl.map f).sum hc).symm

/-- Even-bond half-step layer equals `exp(-i (dt/2) H_2)` (`main.tex:105`). -/
theorem trotterEvenHalf_eq_exp {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterEvenHalf p dt =
      NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • evenBondHamiltonian p) := by
  rw [trotterEvenHalf_eq]
  have hcomm : (List.finRange m).Pairwise (fun j k =>
      Commute ((Complex.I * ((dt / 2 : ℝ) : ℂ)) • twoSiteTerm p ⟨2 * j.1, by omega⟩)
        ((Complex.I * ((dt / 2 : ℝ) : ℂ)) • twoSiteTerm p ⟨2 * k.1, by omega⟩)) := by
    refine List.Pairwise.imp ?_ (List.nodup_finRange m)
    intro j k hjk
    have hdisj : 2 * j.1 + 1 < 2 * k.1 ∨ 2 * k.1 + 1 < 2 * j.1 := by
      have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      omega
    exact ((twoSiteTerm_commute_of_disjoint p hdisj).smul_left _).smul_right _
  have hfold := foldr_mul_exp_of_pairwise_commute (List.finRange m)
    (fun j => (Complex.I * ((dt / 2 : ℝ) : ℂ)) • twoSiteTerm p ⟨2 * j.1, by omega⟩) hcomm
  simp only [twoSiteUnitary_eq] at *
  rw [hfold]
  congr 1
  rw [evenBondHamiltonian_eq, smul_neg, neg_smul, neg_neg, Finset.smul_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  have hfin : (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  rw [hfin]
  refine Finset.sum_nbij (fun j : Fin m => (⟨2 * j.1, by omega⟩ : Fin (2 * m - 1))) ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro j _ k _ hjk
    ext
    have := congr_arg Fin.val hjk
    dsimp at this
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext
    dsimp
    omega
  · intro j _; rfl

/-- Even-bond full-step layer equals `exp(-i dt H_2)` (`main.tex:115`). -/
theorem trotterEvenFull_eq_exp {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterEvenFull p dt =
      NormedSpace.exp (-(Complex.I * (dt : ℂ)) • evenBondHamiltonian p) := by
  have h := trotterEvenHalf_eq_exp p (2 * dt)
  have heq : trotterEvenFull p dt = trotterEvenHalf p (2 * dt) := by
    rw [trotterEvenFull_eq, trotterEvenHalf_eq]
    congr 1; funext j acc; simp [mul_div_cancel_left₀]
  rw [heq, h]
  simp [mul_div_cancel_left₀]

/-- Odd-bond full-step layer equals `exp(-i dt H_1)` (`main.tex:105`). -/
theorem trotterOddFull_eq_exp {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterOddFull p dt =
      NormedSpace.exp (-(Complex.I * (dt : ℂ)) • oddBondHamiltonian p) := by
  rw [trotterOddFull_eq]
  have hcomm : (List.finRange (m - 1)).Pairwise (fun j k =>
      Commute ((Complex.I * (dt : ℂ)) • twoSiteTerm p ⟨2 * j.1 + 1, by omega⟩)
        ((Complex.I * (dt : ℂ)) • twoSiteTerm p ⟨2 * k.1 + 1, by omega⟩)) := by
    refine List.Pairwise.imp ?_ (List.nodup_finRange (m - 1))
    intro j k hjk
    have hdisj : (2 * j.1 + 1) + 1 < 2 * k.1 + 1 ∨ (2 * k.1 + 1) + 1 < 2 * j.1 + 1 := by
      have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      omega
    exact ((twoSiteTerm_commute_of_disjoint p hdisj).smul_left _).smul_right _
  have hfold := foldr_mul_exp_of_pairwise_commute (List.finRange (m - 1))
    (fun j => (Complex.I * (dt : ℂ)) • twoSiteTerm p ⟨2 * j.1 + 1, by omega⟩) hcomm
  simp only [twoSiteUnitary_eq] at *
  rw [hfold]
  congr 1
  rw [oddBondHamiltonian_eq, smul_neg, neg_smul, neg_neg, Finset.smul_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange (m - 1))]
  have hfin : (List.finRange (m - 1)).toFinset = Finset.univ := by
    ext x; simp
  rw [hfin]
  refine Finset.sum_nbij (fun j : Fin (m - 1) => (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m - 1)))
    ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro j _ k _ hjk
    ext
    have := congr_arg Fin.val hjk
    dsimp at this
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext
    dsimp
    omega
  · intro j _; rfl

/-- Longitudinal-field half-step layer equals `exp(-i (dt/2) H_Z)` (`main.tex:105`). -/
theorem trotterFieldHalf_eq_exp {L : ℕ} (p : XYZParams L) (dt : ℝ) :
    trotterFieldHalf p dt =
      NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • fieldHamiltonian p) := by
  rw [trotterFieldHalf_eq]
  have hcomm : (List.finRange L).Pairwise (fun j k =>
      Commute (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp L j spinZ)
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field k : ℂ)) • siteOp L k spinZ)) := by
    refine List.Pairwise.imp ?_ (List.nodup_finRange L)
    intro j k hjk
    exact ((siteOp_commute_of_ne L hjk spinZ spinZ).smul_left _).smul_right _
  have hfold := foldr_mul_exp_of_pairwise_commute (List.finRange L)
    (fun j => -(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp L j spinZ) hcomm
  simp only [fieldHalfUnitary_eq] at *
  rw [hfold]
  congr 1
  rw [fieldHamiltonian_eq, Finset.smul_sum]
  rw [← List.sum_toFinset _ (List.nodup_finRange L)]
  have hfin : (List.finRange L).toFinset = Finset.univ := by
    ext x; simp
  rw [hfin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- Five-exponential symmetric Strang form of `U_trott(dt)` (Eq. (3), `main.tex:103–107`). -/
theorem suzukiTrotter2_eq_five_exps {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    suzukiTrotter2 p dt =
      NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • evenBondHamiltonian p) *
        NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • fieldHamiltonian p) *
        NormedSpace.exp (-(Complex.I * (dt : ℂ)) • oddBondHamiltonian p) *
        NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • fieldHamiltonian p) *
        NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • evenBondHamiltonian p) := by
  rw [suzukiTrotter2_eq, trotterEvenHalf_eq_exp, trotterFieldHalf_eq_exp, trotterOddFull_eq_exp]

private theorem evenBondHamiltonian_isHermitian {L : ℕ} (p : XYZParams L) :
    (evenBondHamiltonian p).IsHermitian := by
  rw [evenBondHamiltonian_eq, Matrix.IsHermitian, conjTranspose_neg, conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (twoSiteTerm_isHermitian p i).eq

private theorem oddBondHamiltonian_isHermitian {L : ℕ} (p : XYZParams L) :
    (oddBondHamiltonian p).IsHermitian := by
  rw [oddBondHamiltonian_eq, Matrix.IsHermitian, conjTranspose_neg, conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (twoSiteTerm_isHermitian p i).eq

private theorem fieldHamiltonian_isHermitian {L : ℕ} (p : XYZParams L) :
    (fieldHamiltonian p).IsHermitian := by
  rw [fieldHamiltonian_eq, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (siteOp_isHermitian L i spinZ_isHermitian).eq]

/-- `U_trott(dt)` is unitary for all `dt : ℝ`. -/
theorem suzukiTrotter2_mem_unitaryGroup {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    suzukiTrotter2 p dt ∈ unitaryGroup (Fin (2 * m) → Bool) ℂ := by
  rw [suzukiTrotter2_eq_five_exps]
  have hE := exp_neg_i_smul_mem_unitaryGroup (evenBondHamiltonian_isHermitian p) (dt / 2)
  have hF := exp_neg_i_smul_mem_unitaryGroup (fieldHamiltonian_isHermitian p) (dt / 2)
  have hO := exp_neg_i_smul_mem_unitaryGroup (oddBondHamiltonian_isHermitian p) dt
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ hE hF) hO) hF) hE

/-- Time-reversal symmetry of the second-order Suzuki–Trotter operator:
`U_trott(-dt) = U_trott(dt)†`. -/
theorem suzukiTrotter2_neg_eq_conjTranspose {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    suzukiTrotter2 p (-dt) = (suzukiTrotter2 p dt)ᴴ := by
  have hrev : ∀ {H : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ}, H.IsHermitian →
      ∀ s : ℝ, NormedSpace.exp (-(Complex.I * ((-s : ℝ) : ℂ)) • H) =
        (NormedSpace.exp (-(Complex.I * (s : ℂ)) • H))ᴴ := by
    intro H hH s
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, RCLike.star_def, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hH.eq]
    congr 1; simp [mul_neg]
  rw [suzukiTrotter2_eq_five_exps, suzukiTrotter2_eq_five_exps]
  have h1 := hrev (evenBondHamiltonian_isHermitian p) (dt / 2)
  have h2 := hrev (fieldHamiltonian_isHermitian p) (dt / 2)
  have h3 := hrev (oddBondHamiltonian_isHermitian p) dt
  rw [neg_div, h1, h2, h3]
  simp [conjTranspose_mul, Matrix.mul_assoc]

/-- Half-step fusion: two adjacent even-bond half steps fuse into one full even-bond step
(`main.tex:115`). -/
theorem trotterEvenHalf_mul_self {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterEvenHalf p dt * trotterEvenHalf p dt = trotterEvenFull p dt := by
  rw [trotterEvenHalf_eq_exp, trotterEvenFull_eq_exp,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  ring

/-- Multi-step half-step fusion (`main.tex:115`): in `(U_trott(dt))^{k+1}`, all `k` interior
pairs of adjacent even half-steps fuse into full even-bond layers `trotterEvenFull p dt`, so
half-steps appear only at the beginning and end. -/
theorem suzukiTrotter2_pow_succ_fused {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) (k : ℕ) :
    (suzukiTrotter2 p dt) ^ (k + 1) =
      trotterEvenHalf p dt *
        (trotterFieldHalf p dt * trotterOddFull p dt * trotterFieldHalf p dt *
          trotterEvenFull p dt) ^ k *
        (trotterFieldHalf p dt * trotterOddFull p dt * trotterFieldHalf p dt *
          trotterEvenHalf p dt) := by
  induction k with
  | zero =>
    simp [suzukiTrotter2_eq, Matrix.mul_assoc]
  | succ k ih =>
    rw [pow_succ, ih]
    set M := trotterFieldHalf p dt * trotterOddFull p dt * trotterFieldHalf p dt
    have hU : suzukiTrotter2 p dt = trotterEvenHalf p dt * M * trotterEvenHalf p dt := by
      simp [suzukiTrotter2_eq, M, Matrix.mul_assoc]
    rw [hU]
    calc
      trotterEvenHalf p dt * (M * trotterEvenFull p dt) ^ k * (M * trotterEvenHalf p dt) *
          (trotterEvenHalf p dt * M * trotterEvenHalf p dt)
        = trotterEvenHalf p dt * (M * trotterEvenFull p dt) ^ k *
            (M * (trotterEvenHalf p dt * trotterEvenHalf p dt)) *
            (M * trotterEvenHalf p dt) := by
          simp only [Matrix.mul_assoc]
      _ = trotterEvenHalf p dt * ((M * trotterEvenFull p dt) ^ k * (M * trotterEvenFull p dt)) *
            (M * trotterEvenHalf p dt) := by
          rw [trotterEvenHalf_mul_self]
          simp only [Matrix.mul_assoc]
      _ = trotterEvenHalf p dt * (M * trotterEvenFull p dt) ^ (k + 1) *
            (M * trotterEvenHalf p dt) := by
          rw [← pow_succ]

/-! ### Second-order Suzuki–Trotter `O(dt^3)` and `O(t^3 / r^2)` error bounds (Eq. (4)) -/

section StrangError

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Cubic Taylor remainder bound for `NormedSpace.exp`:
`‖exp X - (1 + X + (1/2) • X²)‖ ≤ (1/6) ‖X‖³ exp(‖X‖)`. -/
theorem norm_exp_sub_taylor2_le (X : 𝔸) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2)‖ ≤
      (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp ‖X‖ := by
  let f : ℕ → 𝔸 := fun n => ((n.factorial : ℝ)⁻¹) • X ^ n
  have hsum : HasSum f (NormedSpace.exp X) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
    simpa [f] using h
  have hnsum : Summable fun n => ‖f n‖ := by
    simpa [f] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  have hsplit : ∑ i ∈ Finset.range 3, f i + ∑' k, f (k + 3) = NormedSpace.exp X := by
    have := hsum.summable.sum_add_tsum_nat_add 3
    rw [hsum.tsum_eq] at this
    exact this
  have hpart : ∑ i ∈ Finset.range 3, f i = 1 + X + (1 / 2 : ℝ) • X ^ 2 := by
    simp [Finset.sum_range_succ, f, Nat.factorial]
  have hdiff : NormedSpace.exp X - (1 + X + (1 / 2 : ℝ) • X ^ 2) = ∑' k, f (k + 3) := by
    rw [← hpart, ← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hmaj_sum : Summable fun k : ℕ =>
      ((1 / 6 : ℝ) * ‖X‖ ^ 3) * (‖X‖ ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_left _
  have hterm : ∀ k : ℕ, ‖f (k + 3)‖ ≤
      ((1 / 6 : ℝ) * ‖X‖ ^ 3) * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac : (6 : ℝ) * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      have hn : 6 * k.factorial ≤ (k + 3).factorial := by
        simp only [Nat.factorial_succ]
        have h1 : 1 ≤ k + 1 := by omega
        have h2 : 2 ≤ k + 2 := by omega
        have h3 : 3 ≤ k + 3 := by omega
        calc
          6 * k.factorial = 3 * (2 * (1 * k.factorial)) := by ring
          _ ≤ (k + 3) * ((k + 2) * ((k + 1) * k.factorial)) := by
            gcongr
      exact_mod_cast hn
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hinv : ((k + 3).factorial : ℝ)⁻¹ ≤ (6 * (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hfac
    have hpow : ‖X ^ (k + 3)‖ ≤ ‖X‖ ^ (k + 3) :=
      norm_pow_le' X (by omega)
    calc
      ‖f (k + 3)‖ = ((k + 3).factorial : ℝ)⁻¹ * ‖X ^ (k + 3)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (6 * (k.factorial : ℝ))⁻¹ * ‖X‖ ^ (k + 3) := by
        gcongr
      _ = ((1 / 6 : ℝ) * ‖X‖ ^ 3) * (‖X‖ ^ k / (k.factorial : ℝ)) := by
        rw [pow_add]
        ring
  calc
    ‖∑' k, f (k + 3)‖ ≤ ∑' k, ‖f (k + 3)‖ :=
      norm_tsum_le_tsum_norm (hnsum.comp_injective (add_left_injective 3))
    _ ≤ ∑' k, ((1 / 6 : ℝ) * ‖X‖ ^ 3) * (‖X‖ ^ k / (k.factorial : ℝ)) :=
      (hnsum.comp_injective (add_left_injective 3)).tsum_le_tsum hterm hmaj_sum
    _ = ((1 / 6 : ℝ) * ‖X‖ ^ 3) * ∑' k, ‖X‖ ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = (1 / 6 : ℝ) * ‖X‖ ^ 3 * Real.exp ‖X‖ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem norm_exp_le_one_add_real_exp (X : 𝔸) :
    ‖NormedSpace.exp X‖ ≤ ‖(1 : 𝔸)‖ + Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hnsum : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • X ^ n‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  have hsplit := hsum.summable.sum_add_tsum_nat_add 1
  rw [hsum.tsum_eq] at hsplit
  have h0 : ∑ i ∈ Finset.range 1, ((i.factorial : ℝ)⁻¹) • X ^ i = 1 := by
    simp
  rw [← hsplit, h0]
  have htail : ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ ≤ Real.exp ‖X‖ := by
    have hterm : ∀ k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ ≤
        ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos k)) (by positivity)
    have hmaj : Summable fun k : ℕ => ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      (Real.summable_pow_div_factorial ‖X‖).comp_injective (add_left_injective 1)
    calc
      ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm (hnsum.comp_injective (add_left_injective 1))
      _ ≤ ∑' k : ℕ, ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          (hnsum.comp_injective (add_left_injective 1)).tsum_le_tsum hterm hmaj
      _ ≤ ∑' n : ℕ, ‖X‖ ^ n / (n.factorial : ℝ) := by
          have hs := (Real.summable_pow_div_factorial ‖X‖).sum_add_tsum_nat_add 1
          rw [← hs]
          have h0pos : (0 : ℝ) ≤ ∑ i ∈ Finset.range 1, ‖X‖ ^ i / (i.factorial : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ = Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact le_trans (norm_add_le _ _) (add_le_add_right htail _)

omit [CompleteSpace 𝔸] in
private theorem strang2_poly_sub (U Y : 𝔸) (t : ℝ) :
    (1 + t • U + ((t ^ 2 / 2 : ℝ)) • U ^ 2) *
        (1 + t • Y + ((t ^ 2 / 2 : ℝ)) • Y ^ 2) *
        (1 + t • U + ((t ^ 2 / 2 : ℝ)) • U ^ 2) -
      (1 + t • ((2 : ℝ) • U + Y) + ((t ^ 2 / 2 : ℝ)) • ((2 : ℝ) • U + Y) ^ 2) =
      t ^ 3 • ((1 / 2 : ℝ) • (U ^ 2 * Y + Y * U ^ 2 + U * Y ^ 2 + Y ^ 2 * U) +
          U * Y * U + U ^ 3) +
        t ^ 4 • ((1 / 4 : ℝ) • (U ^ 2 * Y ^ 2 + Y ^ 2 * U ^ 2) +
          (1 / 2 : ℝ) • (U ^ 2 * Y * U + U * Y * U ^ 2 + U * Y ^ 2 * U) +
          (1 / 4 : ℝ) • U ^ 4) +
        t ^ 5 • ((1 / 4 : ℝ) • (U ^ 2 * Y ^ 2 * U + U * Y ^ 2 * U ^ 2 + U ^ 2 * Y * U ^ 2)) +
        t ^ 6 • ((1 / 8 : ℝ) • (U ^ 2 * Y ^ 2 * U ^ 2)) := by
  simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ,
    pow_zero, one_mul, mul_one, mul_assoc]
  module

/-- Two-operator symmetric Strang splitting error bound:
`‖exp((t/2) • X) * exp(t • Y) * exp((t/2) • X) - exp(t • (X + Y))‖ ≤ K * |t|³` for `|t| ≤ 1`. -/
theorem strang2_error_bound (X Y : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp ((t / 2 : ℝ) • X) * NormedSpace.exp (t • Y) *
          NormedSpace.exp ((t / 2 : ℝ) • X) -
        NormedSpace.exp (t • (X + Y))‖ ≤ K * |t| ^ 3 := by
  let U : 𝔸 := (1 / 2 : ℝ) • X
  have h2U : (2 : ℝ) • U + Y = X + Y := by
    simp [U, smul_smul]
  let R3 : 𝔸 := (1 / 2 : ℝ) • (U ^ 2 * Y + Y * U ^ 2 + U * Y ^ 2 + Y ^ 2 * U) +
    U * Y * U + U ^ 3
  let R4 : 𝔸 := (1 / 4 : ℝ) • (U ^ 2 * Y ^ 2 + Y ^ 2 * U ^ 2) +
    (1 / 2 : ℝ) • (U ^ 2 * Y * U + U * Y * U ^ 2 + U * Y ^ 2 * U) + (1 / 4 : ℝ) • U ^ 4
  let R5 : 𝔸 := (1 / 4 : ℝ) • (U ^ 2 * Y ^ 2 * U + U * Y ^ 2 * U ^ 2 + U ^ 2 * Y * U ^ 2)
  let R6 : 𝔸 := (1 / 8 : ℝ) • (U ^ 2 * Y ^ 2 * U ^ 2)
  let M : ℝ := max (max (‖(1 : 𝔸)‖ + Real.exp ‖U‖) (‖(1 : 𝔸)‖ + Real.exp ‖Y‖))
    (max (‖(1 : 𝔸)‖ + ‖U‖ + (1 / 2 : ℝ) * ‖U ^ 2‖)
      (‖(1 : 𝔸)‖ + ‖Y‖ + (1 / 2 : ℝ) * ‖Y ^ 2‖))
  have hM_nonneg : 0 ≤ M := by positivity
  let cU : ℝ := (1 / 6 : ℝ) * ‖U‖ ^ 3 * Real.exp ‖U‖
  let cY : ℝ := (1 / 6 : ℝ) * ‖Y‖ ^ 3 * Real.exp ‖Y‖
  let cS : ℝ := (1 / 6 : ℝ) * ‖X + Y‖ ^ 3 * Real.exp ‖X + Y‖
  let K : ℝ := (cU + cY + cU) * M ^ 2 + (‖R3‖ + ‖R4‖ + ‖R5‖ + ‖R6‖) + cS
  refine ⟨K, by positivity, fun t ht => ?_⟩
  let eU := NormedSpace.exp (t • U)
  let eY := NormedSpace.exp (t • Y)
  let pU := (1 : 𝔸) + t • U + (t ^ 2 / 2 : ℝ) • U ^ 2
  let pY := (1 : 𝔸) + t • Y + (t ^ 2 / 2 : ℝ) • Y ^ 2
  let pS := (1 : 𝔸) + t • (X + Y) + (t ^ 2 / 2 : ℝ) • (X + Y) ^ 2
  have htU : (t / 2 : ℝ) • X = t • U := by
    simp only [U, smul_smul]; ring_nf
  rw [htU]
  have htsq : t ^ 2 ≤ 1 := by
    have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    rwa [sq_abs] at this
  have hbound_tail : ∀ Z : 𝔸,
      ‖NormedSpace.exp (t • Z) - (1 + t • Z + (t ^ 2 / 2 : ℝ) • Z ^ 2)‖ ≤
        ((1 / 6 : ℝ) * ‖Z‖ ^ 3 * Real.exp ‖Z‖) * |t| ^ 3 := by
    intro Z
    have hsm : (1 / 2 : ℝ) • (t • Z) ^ 2 = (t ^ 2 / 2 : ℝ) • Z ^ 2 := by
      rw [smul_pow, smul_smul]; ring_nf
    rw [← hsm]
    have h1 := norm_exp_sub_taylor2_le (t • Z)
    have hnorm : ‖t • Z‖ = |t| * ‖Z‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hle : ‖t • Z‖ ≤ ‖Z‖ := by
      rw [hnorm]
      nlinarith [norm_nonneg Z]
    have hexp : Real.exp ‖t • Z‖ ≤ Real.exp ‖Z‖ := Real.exp_le_exp.mpr hle
    calc
      ‖NormedSpace.exp (t • Z) - (1 + t • Z + (1 / 2 : ℝ) • (t • Z) ^ 2)‖
        ≤ (1 / 6 : ℝ) * ‖t • Z‖ ^ 3 * Real.exp ‖t • Z‖ := h1
      _ ≤ (1 / 6 : ℝ) * (|t| * ‖Z‖) ^ 3 * Real.exp ‖Z‖ := by
        rw [hnorm] at hexp ⊢
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((1 / 6 : ℝ) * ‖Z‖ ^ 3 * Real.exp ‖Z‖) * |t| ^ 3 := by ring
  have heU_norm : ‖eU‖ ≤ M := by
    have h1 : ‖eU‖ ≤ ‖(1 : 𝔸)‖ + Real.exp ‖U‖ := le_trans (norm_exp_le_one_add_real_exp _)
      (add_le_add_right
        (Real.exp_le_exp.mpr (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg U])) _)
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have heY_norm : ‖eY‖ ≤ M := by
    have h1 : ‖eY‖ ≤ ‖(1 : 𝔸)‖ + Real.exp ‖Y‖ := le_trans (norm_exp_le_one_add_real_exp _)
      (add_le_add_right
        (Real.exp_le_exp.mpr (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg Y])) _)
    exact le_trans h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hp_norm_aux : ∀ Z : 𝔸,
      ‖(1 : 𝔸) + t • Z + (t ^ 2 / 2 : ℝ) • Z ^ 2‖ ≤ ‖(1 : 𝔸)‖ + ‖Z‖ + (1 / 2 : ℝ) * ‖Z ^ 2‖ := by
    intro Z
    have h1 : ‖(1 : 𝔸) + t • Z + (t ^ 2 / 2 : ℝ) • Z ^ 2‖ ≤
        ‖(1 : 𝔸)‖ + ‖t • Z‖ + ‖(t ^ 2 / 2 : ℝ) • Z ^ 2‖ := by
      have ha := norm_add_le ((1 : 𝔸) + t • Z) ((t ^ 2 / 2 : ℝ) • Z ^ 2)
      have hb := norm_add_le (1 : 𝔸) (t • Z)
      linarith
    have h2 : ‖t • Z‖ ≤ ‖Z‖ := by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg Z]
    have h3 : ‖(t ^ 2 / 2 : ℝ) • Z ^ 2‖ ≤ (1 / 2 : ℝ) * ‖Z ^ 2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (Z ^ 2)]
    linarith
  have hpU_norm : ‖pU‖ ≤ M :=
    le_trans (hp_norm_aux U) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hpY_norm : ‖pY‖ ≤ M :=
    le_trans (hp_norm_aux Y) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hprod : ‖eU * eY * eU - pU * pY * pU‖ ≤ (cU + cY + cU) * M ^ 2 * |t| ^ 3 := by
    have hid : eU * eY * eU - pU * pY * pU =
        (eU - pU) * (eY * eU) + pU * ((eY - pY) * eU) + pU * (pY * (eU - pU)) := by
      noncomm_ring
    rw [hid]
    have h1 : ‖(eU - pU) * (eY * eU)‖ ≤ cU * M ^ 2 * |t| ^ 3 := by
      calc
        ‖(eU - pU) * (eY * eU)‖ ≤ ‖eU - pU‖ * (‖eY‖ * ‖eU‖) :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (cU * |t| ^ 3) * (M * M) := by gcongr; exact hbound_tail U
        _ = cU * M ^ 2 * |t| ^ 3 := by ring
    have h2 : ‖pU * ((eY - pY) * eU)‖ ≤ cY * M ^ 2 * |t| ^ 3 := by
      calc
        ‖pU * ((eY - pY) * eU)‖ ≤ ‖pU‖ * (‖eY - pY‖ * ‖eU‖) :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * ((cY * |t| ^ 3) * M) := by gcongr; exact hbound_tail Y
        _ = cY * M ^ 2 * |t| ^ 3 := by ring
    have h3 : ‖pU * (pY * (eU - pU))‖ ≤ cU * M ^ 2 * |t| ^ 3 := by
      calc
        ‖pU * (pY * (eU - pU))‖ ≤ ‖pU‖ * (‖pY‖ * ‖eU - pU‖) :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * (M * (cU * |t| ^ 3)) := by gcongr; exact hbound_tail U
        _ = cU * M ^ 2 * |t| ^ 3 := by ring
    have htri3 : ‖(eU - pU) * (eY * eU) + pU * ((eY - pY) * eU) + pU * (pY * (eU - pU))‖ ≤
        ‖(eU - pU) * (eY * eU)‖ + ‖pU * ((eY - pY) * eU)‖ + ‖pU * (pY * (eU - pU))‖ := by
      have ha := norm_add_le ((eU - pU) * (eY * eU) + pU * ((eY - pY) * eU))
        (pU * (pY * (eU - pU)))
      have hb := norm_add_le ((eU - pU) * (eY * eU)) (pU * ((eY - pY) * eU))
      linarith
    linarith
  have hpoly : ‖pU * pY * pU - pS‖ ≤ (‖R3‖ + ‖R4‖ + ‖R5‖ + ‖R6‖) * |t| ^ 3 := by
    have heq : pU * pY * pU - pS =
        t ^ 3 • R3 + t ^ 4 • R4 + t ^ 5 • R5 + t ^ 6 • R6 := by
      have h := strang2_poly_sub U Y t
      rw [h2U] at h
      exact h
    rw [heq]
    have hp4 : |t| ^ 4 ≤ |t| ^ 3 := by
      calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
        _ ≤ |t| ^ 3 * 1 := by gcongr
        _ = |t| ^ 3 := mul_one _
    have hp5 : |t| ^ 5 ≤ |t| ^ 3 := by
      calc |t| ^ 5 = |t| ^ 4 * |t| := by ring
        _ ≤ |t| ^ 3 * 1 := by gcongr
        _ = |t| ^ 3 := mul_one _
    have hp6 : |t| ^ 6 ≤ |t| ^ 3 := by
      calc |t| ^ 6 = |t| ^ 5 * |t| := by ring
        _ ≤ |t| ^ 3 * 1 := by gcongr
        _ = |t| ^ 3 := mul_one _
    have htri4 : ‖t ^ 3 • R3 + t ^ 4 • R4 + t ^ 5 • R5 + t ^ 6 • R6‖ ≤
        ‖t ^ 3 • R3‖ + ‖t ^ 4 • R4‖ + ‖t ^ 5 • R5‖ + ‖t ^ 6 • R6‖ := by
      have ha := norm_add_le (t ^ 3 • R3 + t ^ 4 • R4 + t ^ 5 • R5) (t ^ 6 • R6)
      have hb := norm_add_le (t ^ 3 • R3 + t ^ 4 • R4) (t ^ 5 • R5)
      have hc := norm_add_le (t ^ 3 • R3) (t ^ 4 • R4)
      linarith
    calc
      ‖t ^ 3 • R3 + t ^ 4 • R4 + t ^ 5 • R5 + t ^ 6 • R6‖
        ≤ ‖t ^ 3 • R3‖ + ‖t ^ 4 • R4‖ + ‖t ^ 5 • R5‖ + ‖t ^ 6 • R6‖ := htri4
      _ = |t| ^ 3 * ‖R3‖ + |t| ^ 4 * ‖R4‖ + |t| ^ 5 * ‖R5‖ + |t| ^ 6 * ‖R6‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ |t| ^ 3 * ‖R3‖ + |t| ^ 3 * ‖R4‖ + |t| ^ 3 * ‖R5‖ + |t| ^ 3 * ‖R6‖ := by
          gcongr
      _ = (‖R3‖ + ‖R4‖ + ‖R5‖ + ‖R6‖) * |t| ^ 3 := by ring
  have hS : ‖pS - NormedSpace.exp (t • (X + Y))‖ ≤ cS * |t| ^ 3 := by
    rw [norm_sub_rev]
    exact hbound_tail (X + Y)
  have htri : eU * eY * eU - NormedSpace.exp (t • (X + Y)) =
      (eU * eY * eU - pU * pY * pU) + (pU * pY * pU - pS) +
        (pS - NormedSpace.exp (t • (X + Y))) := by
    abel
  rw [htri]
  have htri3 : ‖(eU * eY * eU - pU * pY * pU) + (pU * pY * pU - pS) +
        (pS - NormedSpace.exp (t • (X + Y)))‖ ≤
      ‖eU * eY * eU - pU * pY * pU‖ + ‖pU * pY * pU - pS‖ +
        ‖pS - NormedSpace.exp (t • (X + Y))‖ := by
    have ha := norm_add_le ((eU * eY * eU - pU * pY * pU) + (pU * pY * pU - pS))
      (pS - NormedSpace.exp (t • (X + Y)))
    have hb := norm_add_le (eU * eY * eU - pU * pY * pU) (pU * pY * pU - pS)
    linarith
  calc
    ‖(eU * eY * eU - pU * pY * pU) + (pU * pY * pU - pS) +
        (pS - NormedSpace.exp (t • (X + Y)))‖
      ≤ ‖eU * eY * eU - pU * pY * pU‖ + ‖pU * pY * pU - pS‖ +
          ‖pS - NormedSpace.exp (t • (X + Y))‖ := htri3
    _ ≤ (cU + cY + cU) * M ^ 2 * |t| ^ 3 + (‖R3‖ + ‖R4‖ + ‖R5‖ + ‖R6‖) * |t| ^ 3 +
          cS * |t| ^ 3 := by linarith
    _ = K * |t| ^ 3 := by simp only [K]; ring

/-- Three-operator symmetric second-order Suzuki–Trotter splitting bound:
`‖exp((t/2) • A) exp((t/2) • B) exp(t • C) exp((t/2) • B) exp((t/2) • A) - exp(t • (A + B + C))‖
≤ K * |t|³` for `|t| ≤ 1`. -/
theorem strang3_error_bound (A B C : 𝔸) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp ((t / 2 : ℝ) • A) * NormedSpace.exp ((t / 2 : ℝ) • B) *
          NormedSpace.exp (t • C) * NormedSpace.exp ((t / 2 : ℝ) • B) *
          NormedSpace.exp ((t / 2 : ℝ) • A) -
        NormedSpace.exp (t • (A + B + C))‖ ≤ K * |t| ^ 3 := by
  obtain ⟨K1, hK1, hinner⟩ := strang2_error_bound B C
  obtain ⟨K2, hK2, houter⟩ := strang2_error_bound A (B + C)
  let EA : ℝ := ‖(1 : 𝔸)‖ + Real.exp (‖A‖ / 2)
  refine ⟨EA ^ 2 * K1 + K2, by positivity, fun t ht => ?_⟩
  let eA := NormedSpace.exp ((t / 2 : ℝ) • A)
  let eB := NormedSpace.exp ((t / 2 : ℝ) • B)
  let eC := NormedSpace.exp (t • C)
  have heA_le : ‖eA‖ ≤ EA := by
    have h1 : ‖(t / 2 : ℝ) • A‖ ≤ ‖A‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [norm_nonneg A]
    exact le_trans (norm_exp_le_one_add_real_exp _) (add_le_add_right (Real.exp_le_exp.mpr h1) _)
  have hsplit : eA * eB * eC * eB * eA - NormedSpace.exp (t • (A + B + C)) =
      eA * (eB * eC * eB - NormedSpace.exp (t • (B + C))) * eA +
        (eA * NormedSpace.exp (t • (B + C)) * eA - NormedSpace.exp (t • (A + (B + C)))) := by
    rw [add_assoc A B C]
    noncomm_ring
  rw [hsplit]
  have hterm1 : ‖eA * (eB * eC * eB - NormedSpace.exp (t • (B + C))) * eA‖ ≤
      EA ^ 2 * K1 * |t| ^ 3 := by
    calc
      ‖eA * (eB * eC * eB - NormedSpace.exp (t • (B + C))) * eA‖
        ≤ ‖eA‖ * ‖eB * eC * eB - NormedSpace.exp (t • (B + C))‖ * ‖eA‖ :=
          le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ EA * (K1 * |t| ^ 3) * EA := by
          gcongr
          exact hinner t ht
      _ = EA ^ 2 * K1 * |t| ^ 3 := by ring
  calc
    ‖eA * (eB * eC * eB - NormedSpace.exp (t • (B + C))) * eA +
        (eA * NormedSpace.exp (t • (B + C)) * eA - NormedSpace.exp (t • (A + (B + C))))‖
      ≤ ‖eA * (eB * eC * eB - NormedSpace.exp (t • (B + C))) * eA‖ +
          ‖eA * NormedSpace.exp (t • (B + C)) * eA - NormedSpace.exp (t • (A + (B + C)))‖ :=
        norm_add_le _ _
    _ ≤ EA ^ 2 * K1 * |t| ^ 3 + K2 * |t| ^ 3 := add_le_add hterm1 (houter t ht)
    _ = (EA ^ 2 * K1 + K2) * |t| ^ 3 := by ring

end StrangError

private theorem toEuclideanCLM_norm_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v]

private theorem norm_pow_sub_pow_le_of_norm_le_one {𝔸 : Type*} [NormedRing 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) {U V : 𝔸} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (r : ℕ) :
    ‖U ^ r - V ^ r‖ ≤ (r : ℝ) * ‖U - V‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hVpow : ‖V ^ r‖ ≤ 1 := by
      cases r with
      | zero => rw [pow_zero]; exact h1
      | succ k =>
        exact le_trans (norm_pow_le' V (Nat.succ_pos k)) (pow_le_one₀ (norm_nonneg V) hV)
    have hid : U ^ (r + 1) - V ^ (r + 1) = U * (U ^ r - V ^ r) + (U - V) * V ^ r := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hid]
    calc
      ‖U * (U ^ r - V ^ r) + (U - V) * V ^ r‖
        ≤ ‖U * (U ^ r - V ^ r)‖ + ‖(U - V) * V ^ r‖ := norm_add_le _ _
      _ ≤ ‖U‖ * ‖U ^ r - V ^ r‖ + ‖U - V‖ * ‖V ^ r‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ((r : ℝ) * ‖U - V‖) + ‖U - V‖ * 1 := by gcongr
      _ = ((r + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

/-- Local second-order Suzuki–Trotter error bound (Eq. (4), `main.tex:111–113`):
for every even-length XYZ chain `p`, there exists a constant `K ≥ 0` such that
`‖U_trott(dt) - e^{-i H_XYZ dt}‖_op ≤ K |dt|³` for all `|dt| ≤ 1`. -/
theorem suzukiTrotter2_error_bound {m : ℕ} (p : XYZParams (2 * m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ dt : ℝ, |dt| ≤ 1 →
      ‖Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
        (suzukiTrotter2 p dt - exactTimeEvolution p dt)‖ ≤ K * |dt| ^ 3 := by
  let eCLM := Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
  let A := (-Complex.I) • eCLM (evenBondHamiltonian p)
  let B := (-Complex.I) • eCLM (fieldHamiltonian p)
  let C := (-Complex.I) • eCLM (oddBondHamiltonian p)
  obtain ⟨K, hK, hbound⟩ := strang3_error_bound A B C
  refine ⟨K, hK, fun dt hdt => ?_⟩
  have hsmul : ∀ (s : ℝ) (H : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ),
      eCLM (NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)) =
        NormedSpace.exp (s • ((-Complex.I) • eCLM H)) := by
    intro s H
    rw [toEuclideanCLM_exp, map_smul]
    congr 1
    ext ψ i
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hsum : A + B + C = (-Complex.I) • eCLM (xyzHamiltonian p) := by
    rw [xyzHamiltonian_eq_add, map_add, map_add, smul_add, smul_add]
    simp only [A, B, C]
    abel
  have hL : eCLM (suzukiTrotter2 p dt - exactTimeEvolution p dt) =
      NormedSpace.exp ((dt / 2 : ℝ) • A) * NormedSpace.exp ((dt / 2 : ℝ) • B) *
        NormedSpace.exp (dt • C) * NormedSpace.exp ((dt / 2 : ℝ) • B) *
        NormedSpace.exp ((dt / 2 : ℝ) • A) -
      NormedSpace.exp (dt • (A + B + C)) := by
    rw [map_sub, suzukiTrotter2_eq_five_exps, exactTimeEvolution_eq,
      map_mul, map_mul, map_mul, map_mul, hsmul, hsmul, hsmul, hsmul, hsum]
  rw [hL]
  exact hbound dt hdt

/-- Asymptotic second-order Suzuki–Trotter error `U_trott(dt) - e^{-i H_XYZ dt} = O(dt³)`
as `dt → 0` (Eq. (4), `main.tex:111–113`). -/
theorem suzukiTrotter2_isBigO {m : ℕ} (p : XYZParams (2 * m)) :
    (fun dt : ℝ => Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
      (suzukiTrotter2 p dt - exactTimeEvolution p dt)) =O[𝓝 (0 : ℝ)]
      fun dt : ℝ => dt ^ 3 := by
  obtain ⟨K, _, hbound⟩ := suzukiTrotter2_error_bound p
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun dt hdt => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hdt
  rw [Real.norm_eq_abs, abs_pow]
  exact hbound dt (le_of_lt hdt)

/-- Global `r`-step second-order Suzuki–Trotter error bound:
`‖(U_trott(t / r))^r - e^{-i H_XYZ t}‖_op ≤ K |t|³ / r²` whenever `r ≥ 1` and `|t| ≤ r`. -/
theorem suzukiTrotter2_pow_error_bound {m : ℕ} (p : XYZParams (2 * m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (r : ℕ), 1 ≤ r → |t| ≤ (r : ℝ) →
      ‖Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
        ((suzukiTrotter2 p (t / (r : ℝ))) ^ r - exactTimeEvolution p t)‖ ≤
        K * |t| ^ 3 / (r : ℝ) ^ 2 := by
  obtain ⟨K, hK, hlocal⟩ := suzukiTrotter2_error_bound p
  refine ⟨K, hK, fun t r hr htr => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdt : |t / (r : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact htr
  have hexact_pow : (exactTimeEvolution p (t / (r : ℝ))) ^ r = exactTimeEvolution p t := by
    have hrec : ∀ k : ℕ, (exactTimeEvolution p (t / (r : ℝ))) ^ k =
        exactTimeEvolution p ((k : ℝ) * (t / (r : ℝ))) := by
      intro k
      induction k with
      | zero => simp [exactTimeEvolution_zero]
      | succ k ih =>
        rw [pow_succ, ih, ← exactTimeEvolution_add]
        congr 1; push_cast; ring
    rw [hrec r, mul_div_cancel₀ _ (ne_of_gt hr_pos)]
  rw [← hexact_pow, map_sub, map_pow, map_pow]
  have hU := toEuclideanCLM_norm_le_one_of_unitary
    (suzukiTrotter2_mem_unitaryGroup p (t / (r : ℝ)))
  have hV := toEuclideanCLM_norm_le_one_of_unitary
    (exactTimeEvolution_mem_unitaryGroup p (t / (r : ℝ)))
  have hstep := hlocal (t / (r : ℝ)) hdt
  rw [map_sub] at hstep
  have htele := norm_pow_sub_pow_le_of_norm_le_one
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Qubits (2 * m))) hU hV r
  calc
    ‖(Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
        (suzukiTrotter2 p (t / (r : ℝ)))) ^ r -
      (Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
        (exactTimeEvolution p (t / (r : ℝ)))) ^ r‖
      ≤ (r : ℝ) * (K * |t / (r : ℝ)| ^ 3) :=
        le_trans htele (mul_le_mul_of_nonneg_left hstep (le_of_lt hr_pos))
    _ = K * |t| ^ 3 / (r : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hr_pos, div_pow]
      field_simp

end Papers.arxiv_2301_08609

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09599.LagrangeInterp
public import Papers.arxiv_2310_09599.PeriodicCoarse

import Mathlib.Tactic

/-!
# Section 5 (Part 2): Periodic Two-Grid Fine Scheme and Main Theorem (`arXiv:2310.09599`)

Formalization of the periodic two-grid interpolation error estimates, fine-grid linearized
compact BDF2 unique solvability, and main convergence theorem (`thmp:Conver_Non`) from Section 5
of Zhang and Fu (`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`).

## Main declarations

- `periodic_interp_err`: periodic discrete `L^2`, `L^\infty`, and `B_\delta` interpolation bounds.
- `periodic_fine_unique_solva`: global unique solvability of the periodic fine-grid linearized
  compact BDF2 scheme under `6 K_f \tau \le 1` and `\Pi_H u_H^n \in B_\delta`.
- `thmp_conver_non`: Theorem `thmp:Conver_Non`, unique solvability and
  `C_{12}(\tau^2 + h^4 + H^7)` error bound for the periodic two-grid compact BDF2 scheme.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators InnerProductSpace
open NumericalAnalysis NumericalAnalysis.VariableBDF2

/-! ### 1. Periodic Interpolation Error Bounds -/

section PeriodicInterpErr

/-- Periodic analogue of Corollary `cor:Inter_err`: discrete `L^2`, `L^\infty`, and `B_\delta`
bounds for `\Pi_H u_H^n`. -/
theorem periodic_interp_err {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 M4 ρ : ℝ}
    {Nx Ny Mx My N : ℕ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N)
    (hH1 : max (gridStep Lx Nx) (gridStep Ly Ny) ≤ 1)
    (hmesh : IsTimeMesh t τ N T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hu4 : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ u s y (t n)) x ∧ ContDiffAt ℝ 4 (fun s ↦ u x s (t n)) y ∧
        |iteratedDeriv 4 (fun s ↦ u s y (t n)) x| ≤ M4 ∧
        |iteratedDeriv 4 (fun s ↦ u x s (t n)) y| ≤ M4)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall10 : periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
        ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
          max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ≤ δ)
    (huH_per : ∀ n ∈ Finset.Icc 1 N, IsPeriodicGrid (uH n))
    (huH_err : ∀ n ∈ Finset.Icc 1 N,
      normPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n - uH n) ≤
        periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4)) :
    ∀ n ∈ Finset.Icc 1 N,
      normPer (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ∧
      normInf (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - interp2D Nx Ny Mx My (uH n)) ≤
        periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
          ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
            max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ∧
      (∀ p, interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ)) := by
  have ⟨hreg0, hperX, hperY⟩ := (isPeriodicRegularSolution_iff ..).mp hreg
  have hrange := ((isRegularSolution_iff ..).mp hreg0).2.1
  set Hx := gridStep Lx Nx
  set Hy := gridStep Ly Ny
  set H := max Hx Hy
  set hx := gridStep Lx (Mx * Nx)
  set hy := gridStep Ly (My * Ny)
  set τm := maxStep τ N
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hH_pos : 0 < H := lt_max_of_lt_left hHx
  have hhx_eq : hx = Hx / (Mx : ℝ) := gridStep_mul Lx Mx Nx
  have hhy_eq : hy = Hy / (My : ℝ) := gridStep_mul Ly My Ny
  have hNxh : 1 ≤ Mx * Nx := by nlinarith
  have hNyh : 1 ≤ My * Ny := by nlinarith
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans
    (hu4 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩).2.2.1
  intro n hn
  have hnN := (Finset.mem_Icc.mp hn).2
  set Uh := exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n
  set UH := exactGrid Lx Ly Nx Ny u t n
  have hUh_eq : Uh = fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
      u (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1) (t n) := by
    ext p; simp only [Uh, exactGrid_apply]
  have hUH_eq : UH = fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
      u (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) (t n) := by
    ext p; simp only [UH, exactGrid_apply]
  have hsplit : Uh - interp2D Nx Ny Mx My (uH n) =
      (Uh - interp2D Nx Ny Mx My UH) + interp2D Nx Ny Mx My (UH - uH n) := by
    rw [interp2D_sub]; abel
  have hUH_per : IsPeriodicGrid UH := by
    dsimp only [UH]; rw [exactGrid_def]
    exact isPeriodicGrid_sampleGrid (by omega) (by omega)
      (fun x y ↦ hperX x y (t n)) (fun x y ↦ hperY x y (t n))
  have heH_per : IsPeriodicGrid (UH - uH n) := isPeriodicGrid_sub hUH_per (huH_per n hn)
  have hL2 : normPer hx hy (Uh - interp2D Nx Ny Mx My (uH n)) ≤
      periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 * (τm ^ 2 + H ^ 4) := by
    rw [hsplit]
    have htri := normPer_add_le hhx.le hhy.le
      (Uh - interp2D Nx Ny Mx My UH) (interp2D Nx Ny Mx My (UH - uH n))
    have hc2 := cubic_interp_error_L2_periodic hLx hLy hNx hNy hMx hMy (hu4 n hn)
    rw [← hhx_eq, ← hhy_eq, ← hUh_eq, ← hUH_eq] at hc2
    have hC2_nn : 0 ≤ cubicErrConstC2 Lx Ly M4 := by
      rw [cubicErrConstC2_apply, cubicErrConstC1_apply]; positivity
    have h1 : normPer hx hy (Uh - interp2D Nx Ny Mx My UH) ≤
        cubicErrConstC2 Lx Ly M4 * (τm ^ 2 + H ^ 4) :=
      hc2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg τm]) hC2_nn)
    have h2 : normPer hx hy (interp2D Nx Ny Mx My (UH - uH n)) ≤
        lagrangeConstC3 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4) := by
      have hlag := lagrange_bounds_L2_periodic hHx hHy hNx hNy hMx hMy heH_per
      rw [← hhx_eq, ← hhy_eq] at hlag
      calc normPer hx hy (interp2D Nx Ny Mx My (UH - uH n))
          ≤ lagrangeConstC3 * normPer Hx Hy (UH - uH n) := hlag
        _ ≤ lagrangeConstC3 * (periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4)) :=
            mul_le_mul_of_nonneg_left (huH_err n hn) lagrangeConstC3_pos.le
        _ = lagrangeConstC3 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4) := by
            ring
    rw [periodicConstC9_apply]
    linarith
  have hInf : normInf (Uh - interp2D Nx Ny Mx My (uH n)) ≤
      periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * (H⁻¹ * τm ^ 2 + H ^ 3) := by
    rw [hsplit]
    have htri := normInf_add_le
      (Uh - interp2D Nx Ny Mx My UH) (interp2D Nx Ny Mx My (UH - uH n))
    have hc1 := cubic_interp_error_inf hLx hLy hNx hNy hMx hMy (hu4 n hn)
    rw [← hUh_eq, ← hUH_eq] at hc1
    have hC1_nn : 0 ≤ cubicErrConstC1 M4 := by rw [cubicErrConstC1_apply]; positivity
    have hH4_le : H ^ 4 ≤ H⁻¹ * τm ^ 2 + H ^ 3 := by
      have h1 : H ^ 4 ≤ H ^ 3 := by
        calc H ^ 4 = H * H ^ 3 := by ring
          _ ≤ 1 * H ^ 3 := mul_le_mul_of_nonneg_right hH1 (by positivity)
          _ = H ^ 3 := one_mul _
      have h2 : 0 ≤ H⁻¹ * τm ^ 2 := by positivity
      linarith
    have h1 : normInf (Uh - interp2D Nx Ny Mx My UH) ≤
        cubicErrConstC1 M4 * (H⁻¹ * τm ^ 2 + H ^ 3) :=
      hc1.trans (mul_le_mul_of_nonneg_left hH4_le hC1_nn)
    have h2 : normInf (interp2D Nx Ny Mx My (UH - uH n)) ≤
        Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (H⁻¹ * τm ^ 2 + H ^ 3) := by
      have hlag := (lagrange_bounds_Inf_periodic hNx hNy hMx hMy heH_per).2
      have hinv := inverse_ineq_periodic hHx hHy (by omega) (by omega) hρ heH_per
      have hHpow : H⁻¹ * (τm ^ 2 + H ^ 4) = H⁻¹ * τm ^ 2 + H ^ 3 := by
        have hHne : H ≠ 0 := hH_pos.ne'
        field_simp [hHne]
      calc normInf (interp2D Nx Ny Mx My (UH - uH n))
          ≤ lagrangeConstC4 * normInf (UH - uH n) := hlag
        _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ * normPer Hx Hy (UH - uH n)) :=
            mul_le_mul_of_nonneg_left hinv lagrangeConstC4_pos.le
        _ ≤ lagrangeConstC4 * (Real.sqrt ρ * H⁻¹ *
              (periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 * (τm ^ 2 + H ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (huH_err n hn) (by positivity))
              lagrangeConstC4_pos.le
        _ = Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (H⁻¹ * (τm ^ 2 + H ^ 4)) := by ring
        _ = Real.sqrt ρ * lagrangeConstC4 * periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
              (H⁻¹ * τm ^ 2 + H ^ 3) := by rw [hHpow]
    rw [periodicConstC10_apply]
    linarith
  refine ⟨hL2, hInf, fun p ↦ ?_⟩
  have habs : |Uh p - interp2D Nx Ny Mx My (uH n) p| ≤ δ :=
    (abs_apply_le_normInf (Uh - interp2D Nx Ny Mx My (uH n)) p).trans (hInf.trans hsmall10)
  have hU_mem := hrange _ (gridCoord_mem_Icc hLx.le hNxh p.1)
    _ (gridCoord_mem_Icc hLy.le hNyh p.2) _ (hmesh.mem_Icc hnN)
  dsimp only [Uh] at habs
  rw [exactGrid_apply, abs_le] at habs
  exact ⟨by linarith [hU_mem.1, habs.2], by linarith [hU_mem.2, habs.1]⟩

end PeriodicInterpErr

/-! ### 2. Fine-Grid Linear Unique Solvability and Theorem `thmp:Conver_Non` -/

section FinePeriodic

/-- Global unique solvability of the periodic fine-grid linearized compact BDF2 scheme under
`6 K_f \tau \le 1` and `\Pi_H u_H^n \in B_\delta`. -/
theorem periodic_fine_unique_solva {Lx Ly T c m M δ Kf : ℝ} {Nx Ny Mx My N : ℕ}
    {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    {u0h : GridFun (Mx * Nx) (My * Ny)} {uH : ℕ → GridFun Nx Ny}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hc : 0 ≤ c)
    (hmesh : IsTimeMesh t τ N T) (hf : HasLocalC2Bound f m M δ Kf)
    (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (hv : ∀ n ∈ Finset.Icc 1 N, ∀ p, interp2D Nx Ny Mx My (uH n) p ∈ Set.Icc (m - δ) (M + δ)) :
    ∃ uh : ℕ → GridFun (Mx * Nx) (My * Ny),
      IsPeriodicFineSol Lx Ly c Nx Ny Mx My N f g t τ u0h uH uh ∧
      (∀ vh : ℕ → GridFun (Mx * Nx) (My * Ny),
        IsPeriodicFineSol Lx Ly c Nx Ny Mx My N f g t τ u0h uH vh →
        ∀ n ∈ Finset.Icc 0 N, vh n = uh n) := by
  let Nxh := Mx * Nx
  let Nyh := My * Ny
  have hNxh : 1 ≤ Nxh := Nat.mul_pos hMx hNx
  have hNyh : 1 ≤ Nyh := Nat.mul_pos hMy hNy
  set hx := gridStep Lx Nxh
  set hy := gridStep Ly Nyh
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hKf_nn : 0 ≤ Kf := (abs_nonneg _).trans
    (hf.abs_deriv_le (hv 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) (0, 0)))
  -- Step 1: Existence by induction on `K ≤ N`
  have hind : ∀ K ≤ N, ∃ uh : ℕ → GridFun Nxh Nyh,
      uh 0 = u0h ∧
      (∀ n ∈ Finset.Icc 1 K, IsPeriodicGrid (uh n)) ∧
      (∀ n ∈ Finset.Icc 1 K, ∀ p : Fin Nxh × Fin Nyh,
        let q : Fin (Nxh + 1) × Fin (Nyh + 1) := (p.1.succ, p.2.succ)
        bdf2Diff τ (fun k ↦ compactOpPer (uh k)) n q -
            c * compactLaplacianPer hx hy (uh n) q =
          compactOpPer (periodicNewtonF f (interp2D Nx Ny Mx My (uH n)) (uh n)) q +
            compactOpPer (sampleGrid Lx Ly Nxh Nyh (fun x y ↦ g x y (t n))) q) := by
    intro K
    induction K with
    | zero =>
      intro _
      exact ⟨fun _ ↦ u0h, rfl, fun n hn ↦ by simp at hn, fun n hn ↦ by simp at hn⟩
    | succ K ih =>
      intro hKN
      obtain ⟨uPrev, hu0, hperPrev, heqPrev⟩ := ih (by omega)
      have hnN : K + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hKN⟩
      have hb0_ge := bdf2Kernel_zero_ge_inv hmesh hnN
      have hτk_pos : 0 < τ (K + 1) := hmesh.tau_pos hnN
      have hb0_pos : 0 < bdf2Kernel τ (K + 1) 0 := lt_of_lt_of_le (by positivity) hb0_ge
      have h6Kf : 6 * Kf ≤ bdf2Kernel τ (K + 1) 0 := by
        have hτk_le : τ (K + 1) ≤ maxStep τ N := tau_le_maxStep hnN
        have h1 : 6 * Kf * τ (K + 1) ≤ 1 := by nlinarith
        exact ((le_div_iff₀ hτk_pos).mpr h1).trans hb0_ge
      obtain ⟨hist, hhist⟩ := bdf2Diff_split_head τ (fun k ↦ compactOpPer (uPrev k))
        (n := K + 1) (by omega)
      let v : GridFun Nxh Nyh := interp2D Nx Ny Mx My (uH (K + 1))
      let rhs : GridFun Nxh Nyh :=
        hist + compactOpPer (sampleGrid Lx Ly Nxh Nyh (fun x y ↦ g x y (t (K + 1))))
      obtain ⟨w, hw_per, hw_eq⟩ := periodic_step_exists hNxh hNyh hhx hhy hb0_pos hc h6Kf rhs
        (fun z ↦ periodicNewtonF f v z)
        (fun r ↦ by
          simp only [periodicNewtonF_apply]
          exact continuous_const.add
            (continuous_const.mul ((continuous_apply r).sub continuous_const)))
        (fun z ↦ normPer_comp_affine_le hhx.le hhy.le hKf_nn
          (b := fun r ↦ f (v r) - deriv f (v r) * v r) fun p ↦ by
            set q := (p.1.succ, p.2.succ)
            have hderiv : |deriv f (v q)| ≤ Kf := hf.abs_deriv_le (hv (K + 1) hnN q)
            have heqF : periodicNewtonF f v z q =
                deriv f (v q) * z q + (f (v q) - deriv f (v q) * v q) := by
              rw [periodicNewtonF_apply]; ring
            rw [heqF]
            calc |deriv f (v q) * z q + (f (v q) - deriv f (v q) * v q)|
                ≤ |deriv f (v q) * z q| + |f (v q) - deriv f (v q) * v q| := abs_add_le _ _
              _ = |deriv f (v q)| * |z q| + |f (v q) - deriv f (v q) * v q| := by rw [abs_mul]
              _ ≤ Kf * |z q| + |f (v q) - deriv f (v q) * v q| :=
                  add_le_add_left (mul_le_mul_of_nonneg_right hderiv (abs_nonneg _)) _)
      let uNext : ℕ → GridFun Nxh Nyh := fun k ↦ if k = K + 1 then w else uPrev k
      refine ⟨uNext, by simp [uNext, hu0], ?_, ?_⟩
      · intro n hn
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).2 with rfl | hlt
        · simp only [uNext, ↓reduceIte]; exact hw_per
        · simp only [uNext, ne_of_lt hlt, ↓reduceIte]
          exact hperPrev n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩)
      · intro n hn p
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hn).2 with rfl | hlt
        · have hsp := hhist (fun k ↦ compactOpPer (uNext k)) (fun k hk ↦ by
            simp [uNext, ne_of_lt hk])
          dsimp only at hsp ⊢
          rw [hsp]
          have hwp := hw_eq p
          dsimp only [uNext, rhs, v] at hwp ⊢
          simp only [↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwp ⊢
          linarith
        · have hne : n ≠ K + 1 := ne_of_lt hlt
          have hprev := heqPrev n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by omega⟩) p
          have hdiff : bdf2Diff τ (fun k ↦ compactOpPer (uNext k)) n =
              bdf2Diff τ (fun k ↦ compactOpPer (uPrev k)) n := by
            rw [bdf2Diff_def, bdf2Diff_def]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkIcc := Finset.mem_Icc.mp hk
            have hk1 : k ≠ K + 1 := by omega
            have hk2 : k - 1 ≠ K + 1 := by omega
            simp [uNext, hk1, hk2]
          dsimp only at hprev ⊢
          rw [hdiff]
          simpa only [uNext, hne, ↓reduceIte] using hprev
  obtain ⟨uh, huh0, huh_per, huh_eq⟩ := hind N le_rfl
  refine ⟨uh, (isPeriodicFineSol_iff ..).mpr ⟨huh0, huh_per, huh_eq⟩, fun vh hvh ↦ ?_⟩
  have ⟨hvh0, hvh_per, hvh_eq⟩ := (isPeriodicFineSol_iff ..).mp hvh
  -- Step 2: Global uniqueness by strong induction on `n` using one-step coercivity
  have huniq : ∀ n, n ≤ N → vh n = uh n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      by_cases hn0 : n = 0
      · subst hn0; rw [hvh0, huh0]
      · have hn1 : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
        have hb0_ge := bdf2Kernel_zero_ge_inv hmesh hn1
        have hτn_pos : 0 < τ n := hmesh.tau_pos hn1
        have hb0_pos : 0 < bdf2Kernel τ n 0 := lt_of_lt_of_le (by positivity) hb0_ge
        have h6Kf : 6 * Kf ≤ bdf2Kernel τ n 0 := by
          have hτn_le : τ n ≤ maxStep τ N := tau_le_maxStep hn1
          have h1 : 6 * Kf * τ n ≤ 1 := by nlinarith
          exact ((le_div_iff₀ hτn_pos).mpr h1).trans hb0_ge
        let d : GridFun Nxh Nyh := vh n - uh n
        let v : GridFun Nxh Nyh := interp2D Nx Ny Mx My (uH n)
        have hd_eq : ∀ p : Fin Nxh × Fin Nyh,
            let q : Fin (Nxh + 1) × Fin (Nyh + 1) := (p.1.succ, p.2.succ)
            (bdf2Kernel τ n 0 • compactOpPer d - c • compactLaplacianPer hx hy d) q =
              compactOpPer (fun r ↦ deriv f (v r) * d r) q := by
          intro p
          have h1 := hvh_eq n hn1 p
          have h2 := huh_eq n hn1 p
          obtain ⟨hist, hhist⟩ := bdf2Diff_split_head τ (fun k ↦ compactOpPer (uh k))
            (n := n) (by omega)
          have hsp1 := hhist (fun k ↦ compactOpPer (vh k)) (fun k hk ↦ by
            rw [ih k hk (by omega)])
          have hsp2 := hhist (fun k ↦ compactOpPer (uh k)) (fun _ _ ↦ rfl)
          have hnewt : periodicNewtonF f v (vh n) - periodicNewtonF f v (uh n) =
              fun r ↦ deriv f (v r) * d r := by
            ext r; simp only [Pi.sub_apply, periodicNewtonF_apply, d]; ring
          dsimp only [d, v] at h1 h2 hsp1 hsp2 hnewt ⊢
          rw [hsp1] at h1
          rw [hsp2] at h2
          rw [compactOpPer_sub, compactLaplacianPer_sub, ← hnewt, compactOpPer_sub]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
          linarith
        have hinner := innerPer_eq_of_eq_on_periodic (hx := hx) (hy := hy) (w := d) hd_eq
        rw [innerPer_sub_left, innerPer_smul_left, innerPer_smul_left] at hinner
        have h1 : (4 / 9 : ℝ) * bdf2Kernel τ n 0 * normPer hx hy d ^ 2 ≤
            bdf2Kernel τ n 0 * innerPer hx hy (compactOpPer d) d := by
          rw [normPer_sq hhx.le hhy.le d]
          nlinarith [innerPer_compactOpPer_self_ge hhx.le hhy.le d]
        have h2 : 0 ≤ c * (-innerPer hx hy (compactLaplacianPer hx hy d) d) :=
          mul_nonneg hc (neg_innerPer_compactLaplacianPer_nonneg hhx hhy d)
        have h3 : innerPer hx hy (compactOpPer (fun r ↦ deriv f (v r) * d r)) d ≤
            Kf * normPer hx hy d ^ 2 := by
          have hbound : normPer hx hy (fun r ↦ deriv f (v r) * d r) ≤ Kf * normPer hx hy d := by
            have h := normPer_comp_affine_le hhx.le hhy.le hKf_nn
              (w := fun r ↦ deriv f (v r) * d r) (v := d) (b := 0) fun p ↦ by
                simp only [Pi.zero_apply, abs_zero, add_zero, abs_mul]
                exact mul_le_mul_of_nonneg_right (hf.abs_deriv_le (hv n hn1 _)) (abs_nonneg _)
            have h0 : normPer hx hy (0 : GridFun Nxh Nyh) = 0 := by simp [normPer_def, innerPer_def]
            linarith
          calc innerPer hx hy (compactOpPer (fun r ↦ deriv f (v r) * d r)) d
              ≤ normPer hx hy (compactOpPer (fun r ↦ deriv f (v r) * d r)) * normPer hx hy d :=
                innerPer_le_normPer_mul_normPer hhx.le hhy.le _ _
            _ ≤ normPer hx hy (fun r ↦ deriv f (v r) * d r) * normPer hx hy d :=
                mul_le_mul_of_nonneg_right (normPer_compactOpPer_le hhx.le hhy.le _)
                  (normPer_nonneg hx hy d)
            _ ≤ (Kf * normPer hx hy d) * normPer hx hy d :=
                mul_le_mul_of_nonneg_right hbound (normPer_nonneg hx hy d)
            _ = Kf * normPer hx hy d ^ 2 := by ring
        have hsq0 : normPer hx hy d ^ 2 ≤ 0 := by
          have hcoerc : (5 / 18 : ℝ) * bdf2Kernel τ n 0 * normPer hx hy d ^ 2 ≤ 0 := by
            nlinarith [hinner, h1, h2, h3, h6Kf, sq_nonneg (normPer hx hy d)]
          nlinarith [hb0_pos]
        have hd0 : normPer hx hy d = 0 := by
          nlinarith [normPer_nonneg hx hy d, sq_nonneg (normPer hx hy d)]
        have hd_per : IsPeriodicGrid d := isPeriodicGrid_sub (hvh_per n hn1) (huh_per n hn1)
        exact sub_eq_zero.mp ((normPer_eq_zero_iff hhx hhy hNxh hNyh hd_per).mp hd0)
  exact fun n hn ↦ huniq n (Finset.mem_Icc.mp hn).2

/-- **Theorem `thmp:Conver_Non`** (Section 5 main theorem):
unique solvability (`B_\delta`-unique on the coarse nonlinear grid, globally unique on the fine
linearized grid) and fourth-order/seventh-order error estimate
`\|U^n - u_h^n\|_h \le C_{12}(\tau^2 + h^4 + H^7)` for the periodic two-grid compact BDF2 scheme. -/
theorem thmp_conver_non {Lx Ly T c m M δ Kf Mt2 Mt3 Ms6 M4 ρ : ℝ}
    {Nx Ny Mx My N : ℕ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (hN : 1 ≤ N) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hH1 : max (gridStep Lx Nx) (gridStep Ly Ny) ≤ 1)
    (hHtau : (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
        2 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3 ≤ 1)
    (hmesh : IsTimeMesh t τ N T) (hratio : StepRatioBound τ N)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (hu4 : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ u s y (t n)) x ∧ ContDiffAt ℝ 4 (fun s ↦ u x s (t n)) y ∧
        |iteratedDeriv 4 (fun s ↦ u s y (t n)) x| ≤ M4 ∧
        |iteratedDeriv 4 (fun s ↦ u x s (t n)) y| ≤ M4)
    (hf : HasLocalC2Bound f m M δ Kf) (hτ : 6 * Kf * maxStep τ N ≤ 1)
    (hρ : max (gridStep Lx Nx) (gridStep Ly Ny) / min (gridStep Lx Nx) (gridStep Ly Ny) ≤ ρ)
    (hsmall8 : Real.sqrt ρ * (max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ *
        periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 *
          (maxStep τ N ^ 2 + max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) ≤ δ)
    (hsmall10 : periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
        ((max (gridStep Lx Nx) (gridStep Ly Ny))⁻¹ * maxStep τ N ^ 2 +
          max (gridStep Lx Nx) (gridStep Ly Ny) ^ 3) ≤ δ) :
    ∃ (uH : ℕ → GridFun Nx Ny) (uh : ℕ → GridFun (Mx * Nx) (My * Ny)),
      IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ (exactGrid Lx Ly Nx Ny u t 0) uH ∧
      (∀ n ∈ Finset.Icc 1 N, ∀ p, uH n p ∈ Set.Icc (m - δ) (M + δ)) ∧
      (∀ vH : ℕ → GridFun Nx Ny,
        IsPeriodicNonlinearSol Lx Ly c Nx Ny N f g t τ (exactGrid Lx Ly Nx Ny u t 0) vH →
        (∀ n ∈ Finset.Icc 1 N, ∀ p, vH n p ∈ Set.Icc (m - δ) (M + δ)) →
        ∀ n ∈ Finset.Icc 0 N, vH n = uH n) ∧
      IsPeriodicFineSol Lx Ly c Nx Ny Mx My N f g t τ
        (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0) uH uh ∧
      (∀ vh : ℕ → GridFun (Mx * Nx) (My * Ny),
        IsPeriodicFineSol Lx Ly c Nx Ny Mx My N f g t τ
          (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t 0) uH vh →
        ∀ n ∈ Finset.Icc 0 N, vh n = uh n) ∧
      ∀ n ∈ Finset.Icc 1 N,
        normPer (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny))
            (exactGrid Lx Ly (Mx * Nx) (My * Ny) u t n - uh n) ≤
          periodicConstC12 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ *
            (maxStep τ N ^ 2 + max (gridStep Lx (Mx * Nx)) (gridStep Ly (My * Ny)) ^ 4 +
              max (gridStep Lx Nx) (gridStep Ly Ny) ^ 7) := by
  obtain ⟨uH, huH_nl, huH_mem, huH_err, huH_uniq⟩ := periodic_coarse_conver
    hLx hLy (by omega) (by omega) hN hc hδ hmesh hratio hreg hf hτ hρ hsmall8
  have huH_per := ((isPeriodicNonlinearSol_iff ..).mp huH_nl).2.1
  have hinterp := periodic_interp_err hLx hLy hNx hNy hMx hMy hN hH1 hmesh hreg hu4
    hρ hsmall10 huH_per huH_err
  obtain ⟨uh, huh_sol, huh_uniq⟩ := periodic_fine_unique_solva hLx hLy (by omega) (by omega)
    hMx hMy hN hc hmesh hf hτ (fun n hn ↦ (hinterp n hn).2.2)
  refine ⟨uH, uh, huH_nl, huH_mem, huH_uniq, huh_sol, huh_uniq, ?_⟩
  have ⟨huh0, _, huh_eq⟩ := (isPeriodicFineSol_iff ..).mp huh_sol
  have ⟨hreg0, _, _⟩ := (isPeriodicRegularSolution_iff ..).mp hreg
  have hrange := ((isRegularSolution_iff ..).mp hreg0).2.1
  let Nxh := Mx * Nx
  let Nyh := My * Ny
  have hNxh : 1 ≤ Nxh := Nat.mul_pos hMx (by omega)
  have hNyh : 1 ≤ Nyh := Nat.mul_pos hMy (by omega)
  set hx := gridStep Lx Nxh
  set hy := gridStep Ly Nyh
  set hh := max hx hy
  set H := max (gridStep Lx Nx) (gridStep Ly Ny)
  set τm := maxStep τ N
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have hH_pos : 0 < H := lt_max_of_lt_left (gridStep_pos hLx (by omega))
  have hT_pos : 0 < T := hmesh.T_pos hN
  have ⟨hmM, hMt2_nn, hMt3_nn, hMs6_nn⟩ := periodicRegularSolution_bounds hLx hLy hT_pos.le hreg
  have hKf_nn : 0 ≤ Kf := hf.nonneg (by linarith)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans
    (hu4 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩).2.2.1
  set C9 := periodicConstC9 Lx Ly T c Kf Mt2 Mt3 Ms6 M4
  set C10 := periodicConstC10 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ
  have hC8_nn : 0 ≤ periodicConstC8 Lx Ly T c Kf Mt2 Mt3 Ms6 := by
    rw [periodicConstC8_apply]
    refine mul_nonneg (by positivity) (le_max_of_le_right ?_)
    rw [truncConstC7_apply]; positivity
  have hC9_nn : 0 ≤ C9 := by
    dsimp only [C9]; rw [periodicConstC9_apply, cubicErrConstC2_apply, cubicErrConstC1_apply]
    exact add_nonneg (by positivity) (mul_nonneg lagrangeConstC3_pos.le hC8_nn)
  have hC10_nn : 0 ≤ C10 := by
    dsimp only [C10]; rw [periodicConstC10_apply, cubicErrConstC1_apply]
    exact add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) lagrangeConstC4_pos.le) hC8_nn)
  let Uh := exactGrid Lx Ly Nxh Nyh u t
  let e : ℕ → GridFun Nxh Nyh := fun k ↦ Uh k - uh k
  let nl : ℕ → GridFun Nxh Nyh := fun k r ↦
    f (Uh k r) - periodicNewtonF f (interp2D Nx Ny Mx My (uH k)) (uh k) r
  set β0 : ℝ := (Kf / 2) * (C9 * C10) * (τm ^ 2 + H ^ 7)
  have hβ0_nn : 0 ≤ β0 := by positivity
  set B : ℝ := 2 * ((6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T +
      C9 * C10 * Kf * T) * τm ^ 2 +
      9 * truncConstC7 Lx Ly c Ms6 * T * hh ^ 4 +
      C9 * C10 * Kf * T * H ^ 7)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    rw [truncConstC5_apply, truncConstC6_apply, truncConstC7_apply]
    positivity
  have hbd := periodic_doc_gronwall_bound hhx hhy hc hKf_nn hB_nn hmesh hratio hτ
    (e := e) (nl := nl) (rem := truncErrPer Lx Ly c Nxh Nyh u t τ) (β := fun _ ↦ β0)
    (by simp [e, Uh, Nxh, Nyh, huh0])
    (fun k hk p ↦ by
      have hkIcc := Finset.mem_Icc.mp hk
      have hres := congrFun (exact_residual_eq_per hLx.le hLy.le hNxh hNyh hkIcc.2 hmesh hreg0)
        (p.1.succ, p.2.succ)
      have hsch := huh_eq k hk p
      have hbd1 : bdf2Diff τ (fun j ↦ compactOpPer (Uh j - uh j)) k =
          bdf2Diff τ (fun j ↦ compactOpPer (Uh j)) k -
            bdf2Diff τ (fun j ↦ compactOpPer (uh j)) k := by
        simp_rw [compactOpPer_sub]; exact bdf2Diff_sub τ _ _ k
      have hnl_eq : nl k =
          (fun r ↦ f (Uh k r)) - periodicNewtonF f (interp2D Nx Ny Mx My (uH k)) (uh k) := rfl
      dsimp only [e, Uh] at hres hsch ⊢
      rw [hbd1, compactLaplacianPer_sub, hnl_eq, compactOpPer_sub]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hres hsch ⊢
      linarith)
    (fun k hk ↦ by
      set v := interp2D Nx Ny Mx My (uH k)
      have hkN := (Finset.mem_Icc.mp hk).2
      have hpw : ∀ p : Fin Nxh × Fin Nyh,
          let q := (p.1.succ, p.2.succ)
          |nl k q| ≤ Kf * |e k q| + |(Kf / 2) * (Uh k q - v q) ^ 2| := by
        intro p
        dsimp only
        set q := (p.1.succ, p.2.succ)
        have hUq_mem : Uh k q ∈ Set.Icc (m - δ) (M + δ) := by
          have h := hrange _ (gridCoord_mem_Icc hLx.le hNxh q.1)
            _ (gridCoord_mem_Icc hLy.le hNyh q.2) _ (hmesh.mem_Icc hkN)
          simp only [Uh, exactGrid_apply, Set.mem_Icc]
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
        have hvq_mem : v q ∈ Set.Icc (m - δ) (M + δ) := (hinterp k hk).2.2 q
        have hdecomp : nl k q =
            deriv f (v q) * e k q +
              (f (Uh k q) - (f (v q) + deriv f (v q) * (Uh k q - v q))) := by
          simp only [nl, e, v, Pi.sub_apply, periodicNewtonF_apply]; ring
        have htay := taylor_linear_remainder_le hf hUq_mem hvq_mem
        have hderiv := hf.abs_deriv_le hvq_mem
        rw [hdecomp, abs_of_nonneg (by positivity : 0 ≤ (Kf / 2) * (Uh k q - v q) ^ 2)]
        calc |deriv f (v q) * e k q +
                (f (Uh k q) - (f (v q) + deriv f (v q) * (Uh k q - v q)))|
            ≤ |deriv f (v q) * e k q| +
                |f (Uh k q) - (f (v q) + deriv f (v q) * (Uh k q - v q))| := abs_add_le _ _
          _ = |deriv f (v q)| * |e k q| +
                |f (Uh k q) - (f (v q) + deriv f (v q) * (Uh k q - v q))| := by rw [abs_mul]
          _ ≤ Kf * |e k q| + (Kf / 2) * (Uh k q - v q) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hderiv (abs_nonneg _)) htay
      have h1 := normPer_comp_affine_le hhx.le hhy.le hKf_nn
        (w := nl k) (v := e k) (b := (Kf / 2) • fun r ↦ (Uh k r - v r) ^ 2) hpw
      have h2 : normPer hx hy ((Kf / 2) • fun r ↦ (Uh k r - v r) ^ 2) ≤ β0 := by
        rw [normPer_smul, abs_of_nonneg (by linarith)]
        have hsq : normPer hx hy (fun r ↦ (Uh k r - v r) ^ 2) ≤
            normInf (Uh k - v) * normPer hx hy (Uh k - v) := by
          have hpw2 := normPer_comp_affine_le hhx.le hhy.le (normInf_nonneg (Uh k - v))
            (w := fun r ↦ (Uh k r - v r) ^ 2) (v := Uh k - v) (b := 0) fun p ↦ by
              simp only [Pi.zero_apply, abs_zero, add_zero, sq, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (abs_apply_le_normInf (Uh k - v) _) (abs_nonneg _)
          have h0 : normPer hx hy (0 : GridFun Nxh Nyh) = 0 := by
            simp [normPer_def, innerPer_def]
          linarith
        have hprod : (H⁻¹ * τm ^ 2 + H ^ 3) * (τm ^ 2 + H ^ 4) ≤ τm ^ 2 + H ^ 7 := by
          have hid : (H⁻¹ * τm ^ 2 + H ^ 3) * (τm ^ 2 + H ^ 4) =
              (H⁻¹ * τm ^ 2 + 2 * H ^ 3) * τm ^ 2 + H ^ 7 := by
            have hHne : H ≠ 0 := hH_pos.ne'
            field_simp [hHne]; ring
          rw [hid]
          nlinarith [sq_nonneg τm]
        have hiL2 := (hinterp k hk).1
        have hiInf := (hinterp k hk).2.1
        calc (Kf / 2) * normPer hx hy (fun r ↦ (Uh k r - v r) ^ 2)
            ≤ (Kf / 2) * (normInf (Uh k - v) * normPer hx hy (Uh k - v)) :=
              mul_le_mul_of_nonneg_left hsq (by linarith)
          _ ≤ (Kf / 2) * ((C10 * (H⁻¹ * τm ^ 2 + H ^ 3)) * (C9 * (τm ^ 2 + H ^ 4))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact mul_le_mul hiInf hiL2 (normPer_nonneg ..) (by positivity)
          _ = (Kf / 2) * (C9 * C10) * ((H⁻¹ * τm ^ 2 + H ^ 3) * (τm ^ 2 + H ^ 4)) := by ring
          _ ≤ (Kf / 2) * (C9 * C10) * (τm ^ 2 + H ^ 7) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      linarith)
    (fun _ _ ↦ hβ0_nn)
    (fun n hn ↦ by
      have hd := double_sum_docKernel_truncErrPer_le hLx hLy hNxh hNyh hn hmesh hreg
      have hβsum : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β0 ≤
          T * β0 := by
        have heq1 : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β0 =
            (∑ k ∈ Finset.Icc 1 n, τ k) * β0 := by
          calc ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * β0
              = ∑ k ∈ Finset.Icc 1 n, (∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m)) * β0 :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
            _ = ∑ k ∈ Finset.Icc 1 n, τ k * β0 :=
                Finset.sum_congr rfl fun k hk ↦ by rw [sum_docKernel_row τ (Finset.mem_Icc.mp hk).1]
            _ = (∑ k ∈ Finset.Icc 1 n, τ k) * β0 := (Finset.sum_mul ..).symm
        rw [heq1]
        have hτsum : ∑ k ∈ Finset.Icc 1 n, τ k ≤ T := by
          calc ∑ k ∈ Finset.Icc 1 n, τ k
              ≤ ∑ k ∈ Finset.Icc 1 N, τ k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hn).2)
                  fun k hk _ ↦ (hmesh.tau_pos hk).le
            _ = T := hmesh.sum_tau_eq_T
        exact mul_le_mul_of_nonneg_right hτsum hβ0_nn
      have h2β : 2 * (T * β0) = C9 * C10 * Kf * T * (τm ^ 2 + H ^ 7) := by
        dsimp only [β0]; ring
      dsimp only [B]
      linarith)
  intro n hn
  have h1 := hbd n hn
  set A1 := 6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T + C9 * C10 * Kf * T
  set A2 := 9 * truncConstC7 Lx Ly c Ms6 * T
  set Mmax := max A1 A2
  have hB_le : B ≤ 2 * Mmax * (τm ^ 2 + hh ^ 4 + H ^ 7) := by
    have hA1 : A1 ≤ Mmax := le_max_left A1 A2
    have hA2 : A2 ≤ Mmax := le_max_right A1 A2
    have hA3 : C9 * C10 * Kf * T ≤ Mmax := by
      have hnn : 0 ≤ 6 * truncConstC5 Lx Ly Mt2 + 3 * truncConstC6 Lx Ly Mt3 * T := by
        rw [truncConstC5_apply, truncConstC6_apply]; positivity
      exact (show C9 * C10 * Kf * T ≤ A1 by dsimp only [A1]; linarith).trans hA1
    have hτ2 : 0 ≤ τm ^ 2 := sq_nonneg _
    have hh4 : 0 ≤ hh ^ 4 := by positivity
    have hH7 : 0 ≤ H ^ 7 := by positivity
    dsimp only [B, A1, A2] at hA1 hA2 hA3 ⊢
    nlinarith
  calc normPer hx hy (e n)
      ≤ (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * B := h1
    _ ≤ (3 / 2 : ℝ) * Real.exp (6 * Kf * T) * (2 * Mmax * (τm ^ 2 + hh ^ 4 + H ^ 7)) :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
    _ = periodicConstC12 Lx Ly T c Kf Mt2 Mt3 Ms6 M4 ρ * (τm ^ 2 + hh ^ 4 + H ^ 7) := by
        rw [periodicConstC12_apply]; ring

end FinePeriodic

end Papers.arxiv_2310_09599

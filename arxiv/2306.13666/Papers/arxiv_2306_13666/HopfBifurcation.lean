module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_13666.Defs
public import Papers.arxiv_2306_13666.EquilibriaAndJacobian
public import Papers.arxiv_2306_13666.LocalExistence
public import Papers.arxiv_2306_13666.StabilityAndBifurcation

import PaperLib.Analysis.ODE.HopfBifurcation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poincaré–Andronov–Hopf Bifurcation and Global Asymptotic Stability

This module completes the dynamical analysis of Section 6 (`Theorem 8`, `Theorem 9`, `Example 1`,
and `Remark 2`) of Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Poincaré–Andronov–Hopf Bifurcation (`Theorem 9`, lines 718–724)**:
  `hopf_bifurcation_periodic_orbit_branch` applies `ODE.exists_hopf_periodicOrbit_branch_matrix`
  to obtain a continuous branch of non-constant positive periodic orbits emerging from `E₂` at
  `C = C_H` with limiting period `2π / √(det J(E₂))`, together with the unconditional `Example 1`
  witness `example1_hopf_bifurcation_witness` (`\label{exam1}`, lines 728–737).
- **Global Existence & Exponential Asymptotic Stability (`Theorem 8`,
  lines 708–714)**: `interiorEq_global_asymptotic_stability` combines local existence, uniqueness,
  the bounded-predator continuation criterion, and the quadratic Lyapunov bound to construct a
  unique global positive solution on `[0, ∞)` decaying exponentially to `E₂`, together with the
  unconditional `Remark 2` witness `remark2_global_asymptotic_stability` (lines 291–296).
-/

public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Private helpers for the Poincaré–Andronov–Hopf bifurcation -/

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq _ 0,
    Matrix.charmatrix_apply_eq _ 1, Matrix.charmatrix_apply_ne _ 0 1 (by decide),
    Matrix.charmatrix_apply_ne _ 1 0 (by decide), Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [map_add, map_sub, map_mul]
  ring

private lemma aeval_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly = z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
  rw [charpoly_fin_two]; simp

private lemma contDiffOn_modelField {R K M D E A p : ℝ} (hA : 0 < A) :
    ContDiffOn ℝ (1 + 1)
      (Function.uncurry fun C (z : Fin 2 → ℝ) ↦
        ![preyRhs R K M C p (z 0) (z 1), predatorRhs D E A (z 0) (z 1)])
      (Set.Ioi 0 ×ˢ {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1}) := by
  have hC : ContDiff ℝ (1 + 1) (fun u : ℝ × (Fin 2 → ℝ) ↦ u.1) := contDiff_fst
  have hx : ContDiff ℝ (1 + 1) (fun u : ℝ × (Fin 2 → ℝ) ↦ u.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_snd
  have hy : ContDiff ℝ (1 + 1) (fun u : ℝ × (Fin 2 → ℝ) ↦ u.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_snd
  refine contDiffOn_pi.mpr (Fin.forall_fin_two.mpr ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩)
  · simp only [Function.uncurry, Matrix.cons_val_zero, preyRhs_def]
    exact (((contDiffAt_const.mul hx.contDiffAt).mul
      (contDiffAt_const.sub (hx.contDiffAt.div_const K))).sub
      (((contDiffAt_const.mul hx.contDiffAt).mul hy.contDiffAt).div
        ((hx.contDiffAt.rpow_const_of_ne (ne_of_gt hw.2.1)).add hC.contDiffAt)
        (ne_of_gt (prey_denom_pos hw.1 hw.2.1)))).contDiffWithinAt
  · simp only [Function.uncurry, Matrix.cons_val_one, predatorRhs_def]
    exact ((contDiffAt_const.sub (contDiffAt_const.div (hx.contDiffAt.add contDiffAt_const)
      (ne_of_gt (predator_denom_pos hA hw.2.1)))).mul (hy.contDiffAt.pow 2)).contDiffWithinAt

private lemma hasFDerivAt_modelField {R K M C D E A p X Y : ℝ}
    (hC : 0 < C) (hX : 0 < X) (hAX : 0 < A + X) :
    HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ ![preyRhs R K M C p (z 0) (z 1), predatorRhs D E A (z 0) (z 1)])
      (LinearMap.toContinuousLinearMap (jacobianMatrix R K M C D E A p X Y).mulVecLin)
      ![X, Y] := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have he_app : ∀ z : Fin 2 → ℝ, e z = (z 0, z 1) := fun _ ↦ rfl
  have he_symm : ∀ w : ℝ × ℝ, e.symm w = ![w.1, w.2] := fun _ ↦ rfl
  have hcomp :
      (fun z : Fin 2 → ℝ ↦ ![preyRhs R K M C p (z 0) (z 1), predatorRhs D E A (z 0) (z 1)]) =
        e.symm ∘ vectorField R K M C D E A p ∘ e := by
    ext z i; fin_cases i <;> simp [he_app, he_symm]
  rw [hcomp]
  have hvf : HasFDerivAt (vectorField R K M C D E A p)
      (jacobianLin R K M C D E A p X Y) (e ![X, Y]) := by
    rw [show e ![X, Y] = (X, Y) from rfl]
    exact hasFDerivAt_vectorField hC hX hAX
  refine (e.symm.hasFDerivAt.comp ![X, Y] (hvf.comp ![X, Y] e.hasFDerivAt)).congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [he_app, he_symm, jacobianLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hasDerivAt_det_jacobian_interiorEq {R K M D E A p C₀ : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hK : 0 < K) (hM : 0 < M)
    (hAD : A * D < E) (hC₀ : 0 < C₀) :
    ∃ ddet : ℝ, HasDerivAt
      (fun C' ↦ (jacobianMatrix R K M C' D E A p
        (interiorPreyEq D E A) (interiorPredatorEq R K M C' D E A p)).det)
      ddet C₀ := by
  set S₀ : ℝ := (E / D - A) ^ p
  set α : ℝ := R ^ 2 * (E - A * D) * (A * D + D * K - E) ^ 2 / (D * E * K ^ 2 * M)
  have hS₀ : 0 < S₀ := Real.rpow_pos_of_pos (sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)) p
  have hd : HasDerivAt (fun C' : ℝ ↦ α * (S₀ + C')) α C₀ := by
    simpa using ((hasDerivAt_id C₀).const_add S₀).const_mul α
  refine ⟨α, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds (by linarith : -S₀ < C₀)] with C' hC'
  have hlt : -S₀ < C' := hC'
  rw [det_jacobian_interiorEq (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM)
    (by linarith : S₀ + C' ≠ 0)]
  dsimp only [α, S₀]; ring

/-! ### Full Poincaré–Andronov–Hopf bifurcation branch and Example 1 witness -/

/-- Full Poincaré–Andronov–Hopf bifurcation of periodic orbits around the interior equilibrium:
when `C_H > 0` and `A * D < E < D * (A + K)` (with positive parameters), a continuous branch of
non-constant positive periodic orbits emerges from the interior coexistence equilibrium at
`C = C_H` with limiting period `2π / ω₀`, where `ω₀ = √(det J(E₂))`. -/
theorem hopf_bifurcation_periodic_orbit_branch
    {R K M D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hAD : A * D < E) (hDK : E < D * (A + K))
    (hCH : 0 < hopfThreshold K D E A p) :
    let C_H := hopfThreshold K D E A p
    let ω₀ := Real.sqrt (jacobianMatrix R K M C_H D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C_H D E A p)).det
    ∃ (ε₀ : ℝ) (CBranch TBranch : ℝ → ℝ) (XBranch YBranch : ℝ → ℝ → ℝ),
      0 < ε₀ ∧
      ContinuousOn CBranch (Set.Ioo (-ε₀) ε₀) ∧
      ContinuousOn TBranch (Set.Ioo (-ε₀) ε₀) ∧
      CBranch 0 = C_H ∧
      TBranch 0 = 2 * Real.pi / ω₀ ∧
      ∀ ε ∈ Set.Ioo (-ε₀) ε₀, 0 < CBranch ε ∧
        (ε ≠ 0 →
          IsPositivePeriodicOrbit R K M (CBranch ε) D E A p
            (TBranch ε) (XBranch ε) (YBranch ε)) := by
  dsimp only
  set C_H : ℝ := hopfThreshold K D E A p
  let f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun C z ↦
    ![preyRhs R K M C p (z 0) (z 1), predatorRhs D E A (z 0) (z 1)]
  let xStar : ℝ → Fin 2 → ℝ := fun C ↦
    ![interiorPreyEq D E A, interiorPredatorEq R K M C D E A p]
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun C ↦
    jacobianMatrix R K M C D E A p (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p)
  set ω₀ : ℝ := Real.sqrt (J C_H).det
  let U : Set ℝ := Set.Ioi 0
  let Ω : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1}
  have hXpos : 0 < interiorPreyEq D E A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
  have hpos_CH :=
    (interiorEq_pos_iff (E := E) (A := A) (p := p) hR hK hM hCH hD).mpr ⟨hAD, hDK⟩
  obtain ⟨htr0, hdet0, hω₀, _⟩ :=
    hopf_bifurcation_pure_imaginary_eigenvalues hR hK hM hD hE hAD hDK hCH
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hxStar_cd : ContDiffOn ℝ (1 + 1) xStar U := by
    refine (contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨contDiff_const, ?_⟩)).contDiffOn
    simp only [xStar, Matrix.cons_val_one, interiorPredatorEq_def]
    exact (contDiff_const.mul (contDiff_const.add contDiff_id)).div_const M
  have hf_eq : ∀ C ∈ U, f C (xStar C) = 0 := fun C hC ↦ by
    have heq := interiorEq_isEquilibrium (R := R) (p := p) (ne_of_gt hD) (ne_of_gt hE)
      (ne_of_gt hK) (ne_of_gt hM) (ne_of_gt (prey_denom_pos hC hXpos))
    ext i; fin_cases i
    · simpa [f, xStar, vectorField_fst, interiorEq_fst, interiorEq_snd] using congrArg Prod.fst heq
    · simpa [f, xStar, vectorField_snd, interiorEq_fst, interiorEq_snd] using congrArg Prod.snd heq
  have hJ : ∀ C ∈ U,
      HasFDerivAt (f C) (LinearMap.toContinuousLinearMap (J C).mulVecLin) (xStar C) :=
    fun C hC ↦ hasFDerivAt_modelField hC hXpos (add_pos hA hXpos)
  have hcp0 : (J C_H).charpoly = Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2) := by
    rw [charpoly_fin_two, show (J C_H).trace = 0 from htr0,
      show ω₀ ^ 2 = (J C_H).det from Real.sq_sqrt hdet0.le]
    simp
  have hroot : Polynomial.aeval (Complex.I * ω₀) (J C_H).charpoly = 0 := by
    rw [hcp0]; simp [mul_pow, Complex.I_sq]
  have hderiv_eval :
      Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (J C_H).charpoly) =
        2 * Complex.I * ω₀ := by
    rw [hcp0, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C]
    simp [mul_assoc]
  have hden_ne : (2 * Complex.I * ω₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω₀.ne')
  have hsimple :
      Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (J C_H).charpoly) ≠ 0 :=
    hderiv_eval ▸ hden_ne
  have hnonres : ∀ m : ℤ, m ≠ 1 → m ≠ -1 →
      Polynomial.aeval (Complex.I * (m : ℂ) * ω₀) (J C_H).charpoly ≠ 0 := by
    intro m hm1 hm_1 h0
    rw [hcp0] at h0
    have hfac : ((1 - m ^ 2 : ℤ) : ℂ) * (ω₀ : ℂ) ^ 2 = 0 := by
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow,
        Complex.I_sq, Complex.coe_algebraMap] at h0
      push_cast; linear_combination h0
    have hint : 1 - m ^ 2 = 0 := Int.cast_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hω₀.ne')))
    rcases sq_eq_one_iff.mp (by omega : m ^ 2 = 1) with rfl | rfl <;> contradiction
  have htrans :
      (-(deriv (fun C ↦ Polynomial.aeval (Complex.I * ω₀) (J C).charpoly) C_H) /
        Polynomial.aeval (Complex.I * ω₀) (Polynomial.derivative (J C_H).charpoly)).re ≠ 0 := by
    obtain ⟨hdtr, hdtr_neg, _⟩ :=
      hopf_bifurcation_transversality (M := M) hR hK hM hD hE hAD hCH
    obtain ⟨ddet, hddet⟩ :=
      hasDerivAt_det_jacobian_interiorEq (R := R) (p := p) hD hE hK hM hAD hCH
    set dtr : ℝ := R * (A * D - E) / (D * K * ((E / D - A) ^ p + C_H))
    have haev : (fun C : ℝ ↦ Polynomial.aeval (Complex.I * ω₀) (J C).charpoly) =
        fun C : ℝ ↦
          (Complex.I * ω₀) ^ 2 - ((J C).trace : ℂ) * (Complex.I * ω₀) + ((J C).det : ℂ) :=
      funext fun C ↦ aeval_charpoly_fin_two (J C) (Complex.I * ω₀)
    have hderiv_cp : HasDerivAt
        (fun C : ℝ ↦
          (Complex.I * ω₀) ^ 2 - ((J C).trace : ℂ) * (Complex.I * ω₀) + ((J C).det : ℂ))
        (-(dtr : ℂ) * (Complex.I * ω₀) + (ddet : ℂ)) C_H := by
      convert ((hasDerivAt_const C_H ((Complex.I * ω₀) ^ 2)).sub
        (hdtr.ofReal_comp.mul_const (Complex.I * ω₀))).add hddet.ofReal_comp using 1
      ring
    rw [haev, hderiv_cp.deriv, hderiv_eval]
    have hdiv_eq : -(-(dtr : ℂ) * (Complex.I * ω₀) + (ddet : ℂ)) / (2 * Complex.I * ω₀) =
        ((dtr / 2 : ℝ) : ℂ) + ((ddet / (2 * ω₀) : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff hden_ne]; push_cast
      have hω_ne : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
      have h1 : (ddet : ℂ) / (2 * (ω₀ : ℂ)) * Complex.I * (2 * Complex.I * (ω₀ : ℂ)) =
          -(ddet : ℂ) := by
        calc (ddet : ℂ) / (2 * (ω₀ : ℂ)) * Complex.I * (2 * Complex.I * (ω₀ : ℂ))
          _ = (ddet : ℂ) * (2 * (ω₀ : ℂ)) / (2 * (ω₀ : ℂ)) * Complex.I ^ 2 := by ring
          _ = (ddet : ℂ) * (-1) := by
              rw [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hω_ne), Complex.I_sq]
          _ = -(ddet : ℂ) := by ring
      rw [add_mul, h1]
      ring
    rw [hdiv_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith
  obtain ⟨ε₀, _, CBranch, TBranch, _, orb, hε₀, _, hC_cd, hT_cd, _, hC0, hT0, _, horb⟩ :=
    ODE.exists_hopf_periodicOrbit_branch_matrix (k := 1)
      isOpen_Ioi hΩ_open hCH ⟨hpos_CH.1, hpos_CH.2⟩ le_rfl hω₀
      (contDiffOn_modelField hA) hxStar_cd hf_eq hJ hroot hsimple hnonres htrans
  refine ⟨ε₀, CBranch, TBranch, fun ε t ↦ orb ε t 0, fun ε t ↦ orb ε t 1,
    hε₀, hC_cd.continuousOn, hT_cd.continuousOn, hC0, hT0, fun ε hε ↦ ?_⟩
  obtain ⟨hCε, hTε, hper, _, hode, hne⟩ := horb ε hε
  refine ⟨hCε, fun hε0 ↦ ⟨hTε, fun t ↦ (hode t).1, fun t ↦ ?_,
    fun t ↦ ⟨congrFun (hper t) 0, congrFun (hper t) 1⟩, ?_⟩⟩
  · have hd0 : HasDerivAt (fun s ↦ orb ε s 0) (f (CBranch ε) (orb ε t) 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        t (hode t).2
    have hd1 : HasDerivAt (fun s ↦ orb ε s 1) (f (CBranch ε) (orb ε t) 1) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        t (hode t).2
    exact ⟨by simpa [f] using hd0, by simpa [f] using hd1⟩
  · obtain ⟨t, ht⟩ := (hne hε0).2.2
    refine ⟨t, fun heq ↦ ht ?_⟩
    ext i; fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq

/-- Unconditional non-vacuity witness for the Poincaré–Andronov–Hopf bifurcation theorem at the
worked parameters `R = K = 1`, `M = 1.2`, `D = 0.4`, `E = 0.2`, `A = 0.2`, `p = 2`
(`C_H = 33 / 100`). -/
theorem example1_hopf_bifurcation_witness :
    let C_H := hopfThreshold 1 (4 / 10) (2 / 10) (2 / 10) 2
    let ω₀ := Real.sqrt (jacobianMatrix 1 1 (12 / 10) C_H (4 / 10) (2 / 10) (2 / 10) 2
      (interiorPreyEq (4 / 10) (2 / 10) (2 / 10))
      (interiorPredatorEq 1 1 (12 / 10) C_H (4 / 10) (2 / 10) (2 / 10) 2)).det
    C_H = 33 / 100 ∧
    ∃ (ε₀ : ℝ) (CBranch TBranch : ℝ → ℝ) (XBranch YBranch : ℝ → ℝ → ℝ),
      0 < ε₀ ∧ CBranch 0 = 33 / 100 ∧ TBranch 0 = 2 * Real.pi / ω₀ ∧
      ∀ ε ∈ Set.Ioo (-ε₀) ε₀, 0 < CBranch ε ∧
        (ε ≠ 0 →
          IsPositivePeriodicOrbit 1 1 (12 / 10) (CBranch ε) (4 / 10) (2 / 10) (2 / 10) 2
            (TBranch ε) (XBranch ε) (YBranch ε)) := by
  dsimp only
  have hCH_eq : hopfThreshold 1 (4 / 10) (2 / 10) (2 / 10) 2 = 33 / 100 := example1_hopfThreshold
  have hCH_pos : 0 < hopfThreshold 1 (4 / 10) (2 / 10) (2 / 10) 2 := by rw [hCH_eq]; norm_num
  obtain ⟨ε₀, CBranch, TBranch, XBranch, YBranch, hε₀, _, _, hC0, hT0, horb⟩ :=
    hopf_bifurcation_periodic_orbit_branch (R := 1) (K := 1) (M := 12 / 10)
      (D := 4 / 10) (E := 2 / 10) (A := 2 / 10) (p := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hCH_pos
  exact ⟨hCH_eq, ε₀, CBranch, TBranch, XBranch, YBranch, hε₀, hC0.trans hCH_eq, hT0, horb⟩

/-! ### Global existence and exponential asymptotic stability around the interior equilibrium -/

private lemma exists_glued_positive_solution {R K M C D E A p X₀ Y₀ : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hX₀ : 0 < X₀) (hY₀ : 0 < Y₀) :
    let S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ, X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsPositiveSolution R K M C D E A p T X Y}
    ∃ X Y : ℝ → ℝ,
      X 0 = X₀ ∧ Y 0 = Y₀ ∧
      ∀ T_end : ℝ, 0 < T_end → (∀ t ∈ Set.Ico 0 T_end, ∃ T ∈ S, t < T) →
        IsPositiveSolution R K M C D E A p T_end X Y := by
  classical
  intro S
  obtain ⟨δ₀, X_loc, Y_loc, hδ₀, hXloc0, hYloc0, hloc⟩ :=
    exists_local_positive_solution_at (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
      (t₀ := 0) hC hA hX₀ hY₀
  have hloc_sol : IsPositiveSolution R K M C D E A p δ₀ X_loc Y_loc :=
    ⟨fun t ht ↦ ⟨(hloc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
      (hloc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.1⟩,
     fun t ht ↦ (hloc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2⟩
  let P : ℝ → Prop := fun t ↦ ∃ T ∈ S, t < T
  let X : ℝ → ℝ := fun t ↦
    if t < 0 then X_loc t else if h : P t then h.choose_spec.1.2.choose t else 0
  let Y : ℝ → ℝ := fun t ↦
    if t < 0 then Y_loc t else if h : P t then h.choose_spec.1.2.choose_spec.choose t else 0
  have hagree : ∀ (T₁ : ℝ) (X₁ Y₁ : ℝ → ℝ),
      X₁ 0 = X₀ → Y₁ 0 = Y₀ → IsPositiveSolution R K M C D E A p T₁ X₁ Y₁ →
      ∀ t ∈ Set.Ico 0 T₁, X t = X₁ t ∧ Y t = Y₁ t := by
    intro T₁ X₁ Y₁ hX10 hY10 hsol₁ t ht
    have hPt : P t := ⟨T₁, ⟨lt_of_le_of_lt ht.1 ht.2, X₁, Y₁, hX10, hY10, hsol₁⟩, ht.2⟩
    simp only [X, Y, not_lt.mpr ht.1, ↓reduceIte, hPt]
    obtain ⟨hXT0, hYT0, hsolT⟩ := hPt.choose_spec.1.2.choose_spec.choose_spec
    exact positive_solution_unique hC hA
      ⟨fun s hs ↦ hsolT.1 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩,
       fun s hs ↦ hsolT.2 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩⟩
      ⟨fun s hs ↦ hsol₁.1 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩,
       fun s hs ↦ hsol₁.2 s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩⟩
      (hXT0.trans hX10.symm) (hYT0.trans hY10.symm) ⟨ht.1, lt_min hPt.choose_spec.2 ht.2⟩
  have hX0Y0 : X 0 = X₀ ∧ Y 0 = Y₀ :=
    ⟨(hagree δ₀ X_loc Y_loc hXloc0 hYloc0 hloc_sol 0 ⟨le_rfl, hδ₀⟩).1.trans hXloc0,
     (hagree δ₀ X_loc Y_loc hXloc0 hYloc0 hloc_sol 0 ⟨le_rfl, hδ₀⟩).2.trans hYloc0⟩
  refine ⟨X, Y, hX0Y0.1, hX0Y0.2, fun T_end _ hcover ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := hloc 0 ⟨by linarith, by linarith⟩
      rw [hX0Y0.1, hX0Y0.2, ← hXloc0, ← hYloc0]
      refine ⟨h0.1.congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀) fun s hs ↦ ?_),
        h0.2.1.congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀) fun s hs ↦ ?_)⟩
      · by_cases hs0 : s < 0
        · simp [X, hs0]
        · exact (hagree δ₀ X_loc Y_loc hXloc0 hYloc0 hloc_sol s ⟨not_lt.mp hs0, hs.2⟩).1
      · by_cases hs0 : s < 0
        · simp [Y, hs0]
        · exact (hagree δ₀ X_loc Y_loc hXloc0 hYloc0 hloc_sol s ⟨not_lt.mp hs0, hs.2⟩).2
    · obtain ⟨T₁, ⟨_, X₁, Y₁, hX10, hY10, hsol₁⟩, htT₁⟩ := hcover t ht
      have hEq := hagree T₁ X₁ Y₁ hX10 hY10 hsol₁ t ⟨ht.1, htT₁⟩
      rw [hEq.1, hEq.2]
      exact ⟨(hsol₁.1 t ⟨ht.1, htT₁⟩).1.congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos htT₁) fun s hs ↦
            (hagree T₁ X₁ Y₁ hX10 hY10 hsol₁ s ⟨hs.1.le, hs.2⟩).1),
        (hsol₁.1 t ⟨ht.1, htT₁⟩).2.congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds ht_pos htT₁) fun s hs ↦
            (hagree T₁ X₁ Y₁ hX10 hY10 hsol₁ s ⟨hs.1.le, hs.2⟩).2)⟩
  · obtain ⟨T₁, ⟨_, X₁, Y₁, hX10, hY10, hsol₁⟩, htT₁⟩ := hcover t ht
    have hEq := hagree T₁ X₁ Y₁ hX10 hY10 hsol₁ t ⟨ht.1, htT₁⟩
    rw [hEq.1, hEq.2]
    exact hsol₁.2 t ⟨ht.1, htT₁⟩

/-- Global existence and exponential asymptotic stability of the interior coexistence equilibrium:
when `C > C_H` and `A * D < E < D * (A + K)` (with positive parameters), every initial state
sufficiently close to `E₂` generates a global positive classical solution on `[0, ∞)` that decays
exponentially and converges to `E₂` as `t → +∞`. -/
theorem interiorEq_global_asymptotic_stability
    {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hAD : A * D < E) (hDK : E < D * (A + K))
    (hCH : hopfThreshold K D E A p < C) :
    ∃ (δ c C₀ : ℝ), 0 < δ ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (X₀ Y₀ : ℝ),
        ‖(X₀, Y₀) - interiorEq R K M C D E A p‖ < δ →
        ∃ (X Y : ℝ → ℝ),
          X 0 = X₀ ∧ Y 0 = Y₀ ∧
          (∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T X Y) ∧
          (∀ t : ℝ, 0 ≤ t →
            ‖(X t, Y t) - interiorEq R K M C D E A p‖ ≤
              C₀ * ‖(X₀, Y₀) - interiorEq R K M C D E A p‖ * Real.exp (-c * t)) ∧
          Tendsto (fun t ↦ (X t, Y t)) atTop (𝓝 (interiorEq R K M C D E A p)) := by
  obtain ⟨δ₁, c, C₀, hδ₁, hc, hC₀, hstab⟩ :=
    interiorEq_nonlinear_lyapunov_stable hR hK hM hC hD hE hA hAD hDK hCH
  have hpos := (interiorEq_pos_iff (E := E) (A := A) (p := p) hR hK hM hC hD).mpr ⟨hAD, hDK⟩
  let Xstar : ℝ := interiorPreyEq D E A
  let Ystar : ℝ := interiorPredatorEq R K M C D E A p
  have hXstar : 0 < Xstar := hpos.1
  have hYstar : 0 < Ystar := hpos.2
  let δ : ℝ := min δ₁ (min (Xstar / 2) (Ystar / 2))
  refine ⟨δ, c, C₀, lt_min hδ₁ (lt_min (half_pos hXstar) (half_pos hYstar)), hc, hC₀,
    fun X₀ Y₀ hinit ↦ ?_⟩
  have hinit₁ : ‖(X₀, Y₀) - interiorEq R K M C D E A p‖ < δ₁ :=
    lt_of_lt_of_le hinit (min_le_left _ _)
  have hnorm : |X₀ - Xstar| < δ ∧ |Y₀ - Ystar| < δ := by
    have h1 : ‖(X₀, Y₀) - (Xstar, Ystar)‖ < δ := hinit
    rw [Prod.norm_def, max_lt_iff] at h1
    simpa [Real.norm_eq_abs] using h1
  have hX₀ : 0 < X₀ :=
    by linarith [(abs_lt.mp (lt_of_lt_of_le hnorm.1 (le_trans (min_le_right _ _)
      (min_le_left _ _)))).1, hXstar]
  have hY₀ : 0 < Y₀ :=
    by linarith [(abs_lt.mp (lt_of_lt_of_le hnorm.2 (le_trans (min_le_right _ _)
      (min_le_right _ _)))).1, hYstar]
  set S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ X Y : ℝ → ℝ, X 0 = X₀ ∧ Y 0 = Y₀ ∧
    IsPositiveSolution R K M C D E A p T X Y}
  obtain ⟨X, Y, hX0, hY0, hglue⟩ := exists_glued_positive_solution (R := R) (K := K) (M := M)
    (D := D) (E := E) (p := p) hC hA hX₀ hY₀
  have hS_ne : S.Nonempty := by
    obtain ⟨T₀, X_l, Y_l, hT₀, hXl0, hYl0, hsol_l⟩ :=
      exists_local_positive_solution (R := R) (K := K) (M := M) (D := D) (E := E) (p := p)
        hC hA hX₀ hY₀
    exact ⟨T₀, hT₀, X_l, Y_l, hXl0, hYl0, hsol_l⟩
  have hS_unbdd : ¬ BddAbove S := by
    intro hbdd
    set Tmax : ℝ := sSup S
    have hTmax_pos : 0 < Tmax := by
      obtain ⟨T₀, hT₀S⟩ := hS_ne
      exact lt_of_lt_of_le hT₀S.1 (le_csSup hbdd hT₀S)
    have hsol_max : IsPositiveSolution R K M C D E A p Tmax X Y :=
      hglue Tmax hTmax_pos fun t ht ↦ exists_lt_of_lt_csSup hS_ne ht.2
    have hY_bdd : ∃ MY : ℝ, ∀ t ∈ Set.Ico 0 Tmax, Y t ≤ MY := by
      refine ⟨Ystar + C₀ * δ₁, fun t ht ↦ ?_⟩
      have hdec := (hstab Tmax X Y hsol_max.1 (by simpa [hX0, hY0] using hinit₁) t ht).2.2
      have hnorm_le : ‖(X t, Y t) - interiorEq R K M C D E A p‖ ≤ C₀ * δ₁ := by
        calc ‖(X t, Y t) - interiorEq R K M C D E A p‖
          _ ≤ C₀ * ‖(X 0, Y 0) - interiorEq R K M C D E A p‖ * Real.exp (-c * t) := hdec
          _ ≤ C₀ * δ₁ * 1 := by
              rw [hX0, hY0]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hinit₁.le hC₀.le)
                (Real.exp_le_one_iff.mpr (by nlinarith [hc, ht.1]))
                (Real.exp_nonneg _) (mul_nonneg hC₀.le hδ₁.le)
          _ = C₀ * δ₁ := mul_one _
      have hY_abs : |Y t - Ystar| ≤ C₀ * δ₁ :=
        (Real.norm_eq_abs _ ▸ norm_snd_le ((X t, Y t) - interiorEq R K M C D E A p)).trans hnorm_le
      linarith [(abs_le.mp hY_abs).2]
    obtain ⟨δ_ext, X_ext, Y_ext, hδ_ext, hext, hagree⟩ :=
      blowup_alternative_of_bounded_predator hR hK hM hC hD hE hA hTmax_pos hsol_max hY_bdd
    have hmem_ext : Tmax + δ_ext ∈ S :=
      ⟨by linarith, X_ext, Y_ext, (hagree 0 ⟨le_rfl, hTmax_pos⟩).1.trans hX0,
        (hagree 0 ⟨le_rfl, hTmax_pos⟩).2.trans hY0, hext⟩
    linarith [le_csSup hbdd hmem_ext]
  have hglobal : ∀ T : ℝ, 0 < T → IsPositiveSolution R K M C D E A p T X Y := fun T hT ↦
    hglue T hT fun t ht ↦ by
      obtain ⟨T', hT'S, hTT'⟩ := not_bddAbove_iff.mp hS_unbdd T
      exact ⟨T', hT'S, lt_trans ht.2 hTT'⟩
  have hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖(X t, Y t) - interiorEq R K M C D E A p‖ ≤
        C₀ * ‖(X₀, Y₀) - interiorEq R K M C D E A p‖ * Real.exp (-c * t) := fun t ht ↦ by
    simpa [hX0, hY0] using (hstab (t + 1) X Y (hglobal (t + 1) (by linarith)).1
      (by simpa [hX0, hY0] using hinit₁) t ⟨ht, by linarith⟩).2.2
  have htend : Tendsto (fun t ↦ (X t, Y t)) atTop (𝓝 (interiorEq R K M C D E A p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp_zero : Tendsto (fun t : ℝ ↦
        C₀ * ‖(X₀, Y₀) - interiorEq R K M C D E A p‖ * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul
        (C₀ * ‖(X₀, Y₀) - interiorEq R K M C D E A p‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay t ht) hexp_zero
  exact ⟨X, Y, hX0, hY0, hglobal, hdecay, htend⟩

/-- Unconditional non-vacuity witness for global existence and exponential asymptotic stability at
the worked parameters `R = K = 1`, `M = 1.2`, `C = 0.3`, `D = 0.5`, `E = 0.2`, `A = 0.2`,
`p = 2`. -/
theorem remark2_global_asymptotic_stability :
    ∃ (δ c C₀ : ℝ), 0 < δ ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (X₀ Y₀ : ℝ),
        ‖(X₀, Y₀) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ < δ →
        ∃ (X Y : ℝ → ℝ),
          X 0 = X₀ ∧ Y 0 = Y₀ ∧
          (∀ T : ℝ, 0 < T →
            IsPositiveSolution 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2 T X Y) ∧
          (∀ t : ℝ, 0 ≤ t →
            ‖(X t, Y t) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ ≤
              C₀ * ‖(X₀, Y₀) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ *
                Real.exp (-c * t)) ∧
          Tendsto (fun t ↦ (X t, Y t)) atTop
            (𝓝 (interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2)) :=
  interiorEq_global_asymptotic_stability
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) remark2_interior_stable.2.1

end

end Papers.arxiv_2306_13666

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05799.SeeingDouble

import PaperLib.Analysis.ODE.NonlinearComparison
import PaperLib.Analysis.ODE.PeriodicPoincare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2305_05799.FloquetAndSymmetry
import Papers.arxiv_2305_05799.OrbitGeometry
import Papers.arxiv_2305_05799.RidgeAndRC
import Papers.arxiv_2305_05799.Witnesses

/-!
# Non-Degenerate Seeing-Double Symmetry and `±xcen` Parity Witnesses

This module constructs concrete, non-degenerate $N = 2$, $D = 2$ open-loop steady-state and ridge
regression witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for
Flynn, Tsachouridis, and Amann, *Seeing double with a multifunctional reservoir computer*
(`arXiv:2305.05799`):

1. **`witness_symmetry_kills_square_finTwo`**: at $x_{\mathrm{cen}} = 0$ with $\gamma = 5$,
   $\sigma = 2/5$, $\mathbf{M} = \frac{1}{2}\mathbf{I}_2$,
   $\mathbf{W}_{\mathrm{in}} = \frac{1}{2}\mathbf{I}_2$, and $\beta = 10^{-2}$, the unique
   $2\pi$-periodic open-loop solutions
   $\boldsymbol{r}_A, \boldsymbol{r}_B \in (-1, 1)^2$ are $\pi$-antiperiodic; uniformly sampling
   at $t_k = k\pi/2$ ($k = 0, 1, 2, 3$) kills the quadratic block
   (`readoutSquare Wout = 0`) while keeping `readoutLinear Wout ≠ 0` and `Wout ≠ 0`.
2. **`witness_pmxcen_parity_finTwo`**: at $x_{\mathrm{cen}} = \pm 3$ with the same reservoir
   parameters, the $2\pi$-periodic open-loop trajectories satisfy the exact $\pi$-shifted parity
   $\boldsymbol{r}_A^-(t + \pi) = -\boldsymbol{r}_A^+(t)$ and
   $\boldsymbol{r}_B^-(t + \pi) = -\boldsymbol{r}_B^+(t)$, forcing
   $\mathbf{W}_{\mathrm{out}}^{(1)}(-3) = \mathbf{W}_{\mathrm{out}}^{(1)}(3)$ and
   $\mathbf{W}_{\mathrm{out}}^{(2)}(-3) = -\mathbf{W}_{\mathrm{out}}^{(2)}(3)$ while proving
   strict non-vanishing $\mathbf{W}_{\mathrm{out}}^{(2)}(3) \neq 0$ (hence
   $\mathbf{W}_{\mathrm{out}}(-3) \neq \mathbf{W}_{\mathrm{out}}(3)$).

## Source correspondence (`MAIN_rev2_2.tex`)

* Appendix B.1 (lines 950–982), Eqs. (B1)–(B3): `witness_symmetry_kills_square_finTwo`.
* Appendix B.3 (lines 1030–1060), Eqs. (B4)–(B9):
  `witness_pmxcen_parity_finTwo`.

## Formalization notes

None (these witnesses verify the repaired $\pi$-shifted symmetry and ridge-parity statements on
periodic steady-state open-loop trajectories).
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section PeriodicOpenLoopHelpers

private noncomputable def symM : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma openLoopField_two_fifths_half_win_eq (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    openLoopField rcDecayRate (2 / 5) symM ((1 / 2 : ℝ) • 1) u t r =
      openLoopField rcDecayRate (1 / 5) symM 1 u t r := by
  ext i
  simp only [openLoopField_apply, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]
  ring_nf

private lemma symWin_row_spec :
    ∀ i : Fin 2, ∃! j : Fin 2,
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j ≠ 0 ∧
      |((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| < 1 := fun i ↦
  ⟨i, by fin_cases i <;> simp <;> norm_num,
    fun j hj ↦ by fin_cases i <;> fin_cases j <;> simp at hj ⊢⟩

private lemma symM_opNorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) symM‖ = 1 / 2 :=
  opNorm_toEuclideanCLM_half_one

private lemma symM_opNorm_lt_one : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) symM‖ < 1 := by
  rw [symM_opNorm]; norm_num

private lemma sym_openLoopField_apply (u : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    openLoopField rcDecayRate (1 / 5) symM 1 u t r i =
      5 * (-r i + Real.tanh (r i / 2 + u t i / 5)) := by
  rw [openLoopField_apply, rcDecayRate_def]
  simp only [symM, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  ring_nf

private lemma exists_periodic_openLoop_finTwo {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u (2 * Real.pi)) :
    ∃ r : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic r (2 * Real.pi) ∧
      (∀ t : ℝ, r t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt r (openLoopField rcDecayRate (1 / 5) symM 1 u t (r t)) t) := by
  let f := openLoopField rcDecayRate (1 / 5) symM 1 u
  have hf_per : ∀ t y, f (t + 2 * Real.pi) y = f t y := fun t y ↦ by
    ext i; simp only [f, openLoopField_apply, hu_per t]
  have hf_cont : ContinuousOn (uncurry f) (Set.univ ×ˢ Metric.closedBall 0 2) :=
    (continuous_uncurry_openLoopField rcDecayRate (1 / 5) symM 1 hu_cont).continuousOn
  have hf_lip : ∀ t : ℝ, LipschitzOnWith (8 : ℝ≥0) (f t) (Metric.closedBall 0 2) := by
    intro t; refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hlip := lipschitz_openLoopField rcDecayRate (1 / 5) symM 1 u t x y
    have hcoeff : |rcDecayRate| * (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) symM‖) ≤ 8 := by
      rw [rcDecayRate_def, symM_opNorm, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      norm_num
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have hf_inward :
      ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ = 2 → ⟪x - 0, f t x⟫ ≤ 0 := by
    intro t x hx
    rw [sub_zero] at hx ⊢
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, f, sym_openLoopField_apply]
    have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = 4 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      rw [Fin.sum_univ_two, hx] at h; linarith
    have ht0 : |Real.tanh (x 0 / 2 + u t 0 / 5)| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have ht1 : |Real.tanh (x 1 / 2 + u t 1 / 5)| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have hsum_sq : (|x 0| + |x 1|) ^ 2 ≤ 8 := by
      have h2 := sq_nonneg (|x 0| - |x 1|)
      nlinarith [sq_abs (x 0), sq_abs (x 1)]
    have hsum_le : |x 0| + |x 1| ≤ 3 := le_of_sq_le_sq (by linarith) (by norm_num)
    have hprod0 : x 0 * Real.tanh (x 0 / 2 + u t 0 / 5) ≤ |x 0| := by
      have hle := le_abs_self (x 0 * Real.tanh (x 0 / 2 + u t 0 / 5))
      rw [abs_mul] at hle
      exact hle.trans (mul_le_of_le_one_right (abs_nonneg _) ht0)
    have hprod1 : x 1 * Real.tanh (x 1 / 2 + u t 1 / 5) ≤ |x 1| := by
      have hle := le_abs_self (x 1 * Real.tanh (x 1 / 2 + u t 1 / 5))
      rw [abs_mul] at hle
      exact hle.trans (mul_le_of_le_one_right (abs_nonneg _) ht1)
    nlinarith
  obtain ⟨r, hr_per_sol, -⟩ := ODE.exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos
    (by norm_num : (0 : ℝ) < 2) Real.two_pi_pos hf_per hf_cont hf_lip hf_inward
  refine ⟨r, hr_per_sol.1, fun t ↦ mem_openUnitCube.mpr fun i ↦ ?_, hr_per_sol.2⟩
  let g : ℝ → ℝ := fun s ↦ r s i
  have hg_cont : Continuous g :=
    (EuclideanSpace.proj i).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hr_per_sol.2 s).continuousAt)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun s ↦ by
    dsimp [g]; rw [hr_per_sol.1 s]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (5 * (-g s +
      Real.tanh (r s i / 2 + u s i / 5))) s := fun s ↦ by
    have hd := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (hr_per_sol.2 s)
    simpa only [f, sym_openLoopField_apply, g, EuclideanSpace.coe_proj, Function.comp_def] using hd
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨tMax, -, htMax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn
  obtain ⟨tMin, -, htMin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
  have htMax_univ : IsMaxOn g Set.univ tMax := fun s _ ↦ by
    obtain ⟨s', hs', heq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos s
    change g s ≤ g tMax; rw [heq]; exact htMax ⟨hs'.1, hs'.2.le⟩
  have htMin_univ : IsMinOn g Set.univ tMin := fun s _ ↦ by
    obtain ⟨s', hs', heq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos s
    change g tMin ≤ g s; rw [heq]; exact htMin ⟨hs'.1, hs'.2.le⟩
  have hdMax : deriv g tMax = 0 := (htMax_univ.isLocalMax Filter.univ_mem).deriv_eq_zero
  have hdMin : deriv g tMin = 0 := (htMin_univ.isLocalMin Filter.univ_mem).deriv_eq_zero
  rw [(hg_deriv tMax).deriv] at hdMax
  rw [(hg_deriv tMin).deriv] at hdMin
  have hmax_lt : g tMax < 1 := by
    have h0 : -g tMax + Real.tanh (r tMax i / 2 + u tMax i / 5) = 0 := by linarith
    have hlt := Real.tanh_lt_one (r tMax i / 2 + u tMax i / 5)
    linarith
  have hmin_gt : -1 < g tMin := by
    have h0 : -g tMin + Real.tanh (r tMin i / 2 + u tMin i / 5) = 0 := by linarith
    have hgt := Real.neg_one_lt_tanh (r tMin i / 2 + u tMin i / 5)
    linarith
  have hle_max : g t ≤ g tMax := htMax_univ (Set.mem_univ t)
  have hge_min : g tMin ≤ g t := htMin_univ (Set.mem_univ t)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma seeingDouble_periodic_decouple (xcen : ℝ)
    {rA rB : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hpA : Function.Periodic rA (2 * Real.pi)) (hpB : Function.Periodic rB (2 * Real.pi))
    (hrA : ∀ t, HasDerivAt rA (openLoopField rcDecayRate (1 / 5) symM 1
      (seeingDoubleInputA xcen) t (rA t)) t)
    (hrB : ∀ t, HasDerivAt rB (openLoopField rcDecayRate (1 / 5) symM 1
      (seeingDoubleInputB xcen) t (rB t)) t) (t : ℝ) :
    rB t 0 = -(rA t 0) ∧ rB t 1 = rA t 1 := by
  let rB' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 (-(rA s 0)) (rA s 1)
  have hpB' : Function.Periodic rB' (2 * Real.pi) := fun s ↦ by
    dsimp [rB']; rw [hpA s]
  have hrB' : ∀ s : ℝ, HasDerivAt rB' (openLoopField rcDecayRate (1 / 5) symM 1
      (seeingDoubleInputB xcen) s (rB' s)) s := fun s ↦ by
    have hd0 := ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hrA s)).neg
    have hd1 := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hrA s)
    refine (hasDerivAt_vec2 hd0 hd1).congr_deriv ?_
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [vec2_zero, EuclideanSpace.coe_proj, sym_openLoopField_apply,
        seeingDoubleInputA_zero, rB', seeingDoubleInputB_zero]
      have harg : -(rA s 0) / 2 + (-5 * Real.cos s - xcen) / 5 =
          -(rA s 0 / 2 + (5 * Real.cos s + xcen) / 5) := by ring
      rw [harg, Real.tanh_neg]; ring
    · simp only [vec2_one, EuclideanSpace.coe_proj, sym_openLoopField_apply,
        seeingDoubleInputA_one, rB', seeingDoubleInputB_one]
  have heq := periodic_eq_of_hasDerivAt_openLoopField_of_opNorm_lt_one rcDecayRate_pos (1 / 5)
    symM_opNorm_lt_one 1 (seeingDoubleInputB xcen) Real.two_pi_pos hpB hpB' hrB hrB' t
  exact ⟨by simpa [rB'] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq,
    by simpa [rB'] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq⟩

private lemma exp_five_mul_sub_le {y : ℝ → ℝ} {f : ℝ → ℝ} (a b C : ℝ) (hab : a ≤ b)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt y (5 * (-y s + f s)) s)
    (hf : ∀ s ∈ Set.Icc a b, C ≤ f s) :
    Real.exp (-(5 * (b - a))) * (y a - C) ≤ y b - C := by
  let h : ℝ → ℝ := fun s ↦ Real.exp (5 * s) * (y s - C)
  have hcont : ContinuousOn h (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul fun s hs ↦
      ((hderiv s hs).continuousAt.sub continuousAt_const).continuousWithinAt
  have hmono : MonotoneOn h (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Set.Icc a b := interior_subset hs
      have hexp := ((hasDerivAt_id' s).const_mul 5).exp
      exact (hexp.mul ((hderiv s hs').sub_const C)).differentiableAt.differentiableWithinAt
    · have hs' : s ∈ Set.Icc a b := interior_subset hs
      have hexp := ((hasDerivAt_id' s).const_mul 5).exp
      have heq_d : HasDerivAt h (Real.exp (5 * s) * (5 * (f s - C))) s :=
        (hexp.mul ((hderiv s hs').sub_const C)).congr_deriv (by ring)
      rw [heq_d.deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (sub_nonneg.mpr (hf s hs')))
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(5 * b))).le
  change Real.exp (-(5 * b)) * (Real.exp (5 * a) * (y a - C)) ≤
    Real.exp (-(5 * b)) * (Real.exp (5 * b) * (y b - C)) at hmul
  have hlhs : Real.exp (-(5 * b)) * (Real.exp (5 * a) * (y a - C)) =
      Real.exp (-(5 * (b - a))) * (y a - C) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs : Real.exp (-(5 * b)) * (Real.exp (5 * b) * (y b - C)) = y b - C := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

private lemma exp_five_mul_sub_ge {y : ℝ → ℝ} {f : ℝ → ℝ} (a b C : ℝ) (hab : a ≤ b)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt y (5 * (-y s + f s)) s)
    (hf : ∀ s ∈ Set.Icc a b, f s ≤ C) :
    y b - C ≤ Real.exp (-(5 * (b - a))) * (y a - C) := by
  have h := exp_five_mul_sub_le (y := fun s ↦ -y s) (f := fun s ↦ -f s) a b (-C) hab
    (fun s hs ↦ (hderiv s hs).neg.congr_deriv (by ring))
    (fun s hs ↦ neg_le_neg (hf s hs))
  linarith

private lemma ge_of_lt_hasDerivAt_nonneg_on_Icc {y y' : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn y (Set.Icc a b)) (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s)
    (hya : c ≤ y a) (hinc : ∀ s ∈ Set.Icc a b, y s < c → 0 ≤ y' s) :
    ∀ t ∈ Set.Icc a b, c ≤ y t := by
  intro t ht
  by_contra hlt
  have hlt' : y t < c := lt_of_not_ge hlt
  let T : Set ℝ := {s ∈ Set.Icc a t | c ≤ y s}
  have hT_ne : T.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hya⟩
  have hT_closed : IsClosed T :=
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hT_bdd : BddAbove T := ⟨t, fun _ h ↦ h.1.2⟩
  let tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    have hc := htstar_mem.2; rw [h] at hc; linarith
  have hsub : Set.Icc tstar t ⊆ Set.Icc a b :=
    fun _ h ↦ ⟨htstar_mem.1.1.trans h.1, h.2.trans ht.2⟩
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope y y' htstar_lt (hcont.mono hsub)
    fun x hx ↦ hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)
  have hξ_not_T : ξ ∉ T := fun h ↦ absurd (le_csSup hT_bdd h) (not_le_of_gt hξ.1)
  have hξ_Icc : ξ ∈ Set.Icc a t := ⟨htstar_mem.1.1.trans hξ.1.le, hξ.2.le⟩
  have hξ_lt : y ξ < c := by
    by_contra hge; exact hξ_not_T ⟨hξ_Icc, not_lt.mp hge⟩
  have hy'_nonneg := hinc ξ ⟨hξ_Icc.1, hξ_Icc.2.trans ht.2⟩ hξ_lt
  have hslope_neg : (y t - y tstar) / (t - tstar) < 0 :=
    div_neg_of_neg_of_pos (by linarith [htstar_mem.2]) (sub_pos.mpr htstar_lt)
  linarith

private lemma periodic_neg_sample_halfShift {E : Type*} [Neg E] {m : ℕ} (hm : 0 < m)
    (t₀ : ℝ) {f_pos f_neg : ℝ → E} (hf_per : Function.Periodic f_neg (2 * Real.pi))
    (hf_shift : ∀ t : ℝ, f_neg (t + Real.pi) = -f_pos t) (k : Fin (2 * m)) :
    f_neg (t₀ + ((halfShiftPerm m k : ℕ) : ℝ) * (Real.pi / m)) =
      -f_pos (t₀ + (k : ℝ) * (Real.pi / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hk : k.1 < m
  · rw [halfShiftPerm_apply_lt hk, Nat.cast_add, add_mul, mul_div_cancel₀ _ hm0, ← add_assoc]
    exact hf_shift _
  · have hge : m ≤ k.1 := le_of_not_gt hk
    rw [halfShiftPerm_apply_ge hge, Nat.cast_sub hge, sub_mul, mul_div_cancel₀ _ hm0]
    have heq : t₀ + ((k : ℝ) * (Real.pi / m) - Real.pi) + 2 * Real.pi =
        t₀ + (k : ℝ) * (Real.pi / m) + Real.pi := by ring
    rw [← hf_per, heq]; exact hf_shift _

end PeriodicOpenLoopHelpers

section NumericalTanhAndExpBounds

private lemma abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith); simpa [Real.tanh_neg, abs_neg] using h
  rw [abs_of_nonneg (Real.tanh_nonneg hz), abs_of_nonneg hz]
  let f : ℝ → ℝ := fun x ↦ x - Real.tanh x
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn
      (fun x _ ↦
        ((hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    have hd : HasDerivAt f (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    rw [hd.deriv]
    have h1 : 1 / Real.cosh x ^ 2 ≤ 1 := by
      rw [one_div, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (Real.one_le_cosh x)
    linarith
  have h0 : f 0 ≤ f z := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at h0; simp only [Real.tanh_zero, sub_zero] at h0; linarith

private lemma abs_tanh_sub_tanh_le_local (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a)]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 / Real.cosh z ^ 2) hlt
      (fun z _ ↦ Real.continuous_tanh.continuousWithinAt) (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : |1 / Real.cosh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh c)
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a), hs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hle

private lemma tanh_one_fifth_gt : (1 / 6 : ℝ) < Real.tanh (1 / 5) := by
  have he : (7 / 5 : ℝ) < Real.exp (2 / 5) := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 / 5 : ℝ) ≠ 0)]
  have hpos : 0 < Real.exp (1 / 5) := Real.exp_pos _
  have hprod : Real.exp (1 / 5) * Real.exp (1 / 5) = Real.exp (2 / 5) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (7 / 5 : ℝ) * Real.exp (-(1 / 5)) < Real.exp (1 / 5) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  linarith

private lemma tanh_three_fifths_gt : (1 / 2 : ℝ) < Real.tanh (3 / 5) := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have he6 : Real.exp (6 / 5) ^ 5 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hcmp : (3 : ℝ) ^ 5 < (27 / 10 : ℝ) ^ 6 := by norm_num
  have hexp : (3 : ℝ) < Real.exp (6 / 5) :=
    lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le (hcmp.trans (hpow.trans_eq he6.symm))
  have hpos : 0 < Real.exp (3 / 5) := Real.exp_pos _
  have hprod : Real.exp (3 / 5) * Real.exp (3 / 5) = Real.exp (6 / 5) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (3 : ℝ) * Real.exp (-(3 / 5)) < Real.exp (3 / 5) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  linarith

private lemma tanh_three_fifths_lt : Real.tanh (3 / 5) < 5 / 9 := by
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ 6 < (272 / 100 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
  have he6 : Real.exp (6 / 5) ^ 5 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hcmp : (272 / 100 : ℝ) ^ 6 < (7 / 2 : ℝ) ^ 5 := by norm_num
  have hexp : Real.exp (6 / 5) < 7 / 2 :=
    lt_of_pow_lt_pow_left₀ 5 (by norm_num) ((he6.symm ▸ hpow).trans hcmp)
  have hpos : 0 < Real.exp (3 / 5) := Real.exp_pos _
  have hprod : Real.exp (3 / 5) * Real.exp (3 / 5) = Real.exp (6 / 5) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (3 / 5) < (7 / 2 : ℝ) * Real.exp (-(3 / 5)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos]; linarith
  rw [Real.tanh_eq, div_lt_iff₀ (by positivity)]
  linarith

private lemma tanh_three_halves_gt : (9 / 10 : ℝ) < Real.tanh (3 / 2) := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : (19 : ℝ) < Real.exp 3 := by
    have hpow : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hcmp : (19 : ℝ) < (271 / 100 : ℝ) ^ 3 := by norm_num
    linarith
  have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
  have hprod : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (19 : ℝ) * Real.exp (-(3 / 2)) < Real.exp (3 / 2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  linarith

private lemma tanh_nine_tenths_lt : Real.tanh (9 / 10) < 3 / 4 := by
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ 9 < (272 / 100 : ℝ) ^ 9 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
  have he9 : Real.exp (9 / 5) ^ 5 = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hcmp : (272 / 100 : ℝ) ^ 9 < (7 : ℝ) ^ 5 := by norm_num
  have hexp : Real.exp (9 / 5) < 7 :=
    lt_of_pow_lt_pow_left₀ 5 (by norm_num) ((he9.symm ▸ hpow).trans hcmp)
  have hpos : 0 < Real.exp (9 / 10) := Real.exp_pos _
  have hprod : Real.exp (9 / 10) * Real.exp (9 / 10) = Real.exp (9 / 5) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (9 / 10) < 7 * Real.exp (-(9 / 10)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos]; linarith
  rw [Real.tanh_eq, div_lt_iff₀ (by positivity)]
  linarith

private lemma tanh_39_40_gt : (3 / 4 : ℝ) < Real.tanh (39 / 40) := by
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (2718 / 1000 : ℝ) ^ 2 < Real.exp 2 := by
    have hpow : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hm : (19 / 20 : ℝ) < Real.exp (-(1 / 20)) := by
    have h := Real.add_one_lt_exp (by norm_num : -(1 / 20 : ℝ) ≠ 0)
    linarith
  have hexp : (7 : ℝ) < Real.exp (39 / 20) := by
    have he39 : Real.exp (39 / 20) = Real.exp 2 * Real.exp (-(1 / 20)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [he39]
    have hprod : (2718 / 1000 : ℝ) ^ 2 * (19 / 20 : ℝ) < Real.exp 2 * Real.exp (-(1 / 20)) :=
      mul_lt_mul' he2.le hm (by norm_num) (Real.exp_pos _)
    have hnum : (7 : ℝ) < (2718 / 1000 : ℝ) ^ 2 * (19 / 20 : ℝ) := by norm_num
    linarith
  have hpos : 0 < Real.exp (39 / 40) := Real.exp_pos _
  have hprod : Real.exp (39 / 40) * Real.exp (39 / 40) = Real.exp (39 / 20) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 7 * Real.exp (-(39 / 40)) < Real.exp (39 / 40) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  linarith

private lemma tanh_49_50_lt : Real.tanh (49 / 50) < 19 / 25 := by
  have he1 : Real.exp 1 < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 < (2719 / 1000 : ℝ) ^ 2 := by
    have hpow : (Real.exp 1) ^ 2 < (2719 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hm : (26 / 25 : ℝ) < Real.exp (1 / 25) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 25 : ℝ) ≠ 0)]
  have hm_inv : Real.exp (-(1 / 25)) < 25 / 26 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hexp : Real.exp (49 / 25) < 22 / 3 := by
    have he49 : Real.exp (49 / 25) = Real.exp 2 * Real.exp (-(1 / 25)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [he49]
    have hprod : Real.exp 2 * Real.exp (-(1 / 25)) < (2719 / 1000 : ℝ) ^ 2 * (25 / 26 : ℝ) :=
      mul_lt_mul'' he2 hm_inv (Real.exp_pos _).le (Real.exp_pos _).le
    have hnum : (2719 / 1000 : ℝ) ^ 2 * (25 / 26 : ℝ) < 22 / 3 := by norm_num
    linarith
  have hpos : 0 < Real.exp (49 / 50) := Real.exp_pos _
  have hprod : Real.exp (49 / 50) * Real.exp (49 / 50) = Real.exp (49 / 25) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (49 / 50) < (22 / 3 : ℝ) * Real.exp (-(49 / 50)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos]; linarith
  rw [Real.tanh_eq, div_lt_iff₀ (by positivity)]
  linarith

private lemma exp_neg_five_pi_div_four_lt : Real.exp (-(5 * Real.pi / 4)) < 1 / 18 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3 : (18 : ℝ) < Real.exp 3 := by
    have hpow : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hcmp : (18 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
    linarith
  have hlt : (3 : ℝ) < 5 * Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hexp_gt : (18 : ℝ) < Real.exp (5 * Real.pi / 4) := hexp3.trans (Real.exp_lt_exp.mpr hlt)
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith

private lemma exp_neg_five_pi_div_six_lt : Real.exp (-(5 * Real.pi / 6)) < 1 / 12 := by
  have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp52 : (12 : ℝ) < Real.exp (5 / 2) := by
    have hpow : (271 / 100 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have he5 : Real.exp (5 / 2) ^ 2 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hcmp : (12 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 5 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le (hcmp.trans (hpow.trans_eq he5.symm))
  have hlt : (5 / 2 : ℝ) < 5 * Real.pi / 6 := by linarith [Real.pi_gt_three]
  have hexp_gt : (12 : ℝ) < Real.exp (5 * Real.pi / 6) := hexp52.trans (Real.exp_lt_exp.mpr hlt)
  rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
  linarith

private lemma exp_neg_five_pi_div_sixteen_gt : (16 / 45 : ℝ) < Real.exp (-(5 * Real.pi / 16)) := by
  have he1 : Real.exp 1 < (45 / 16 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlt : 5 * Real.pi / 16 < 1 := by linarith [Real.pi_lt_d2]
  have hexp_lt : Real.exp (5 * Real.pi / 16) < 45 / 16 := (Real.exp_lt_exp.mpr hlt).trans he1
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma exp_neg_five_pi_div_eight_gt : (1 / 8 : ℝ) < Real.exp (-(5 * Real.pi / 8)) := by
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 < 8 := by
    have hpow : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hcmp : (272 / 100 : ℝ) ^ 2 < 8 := by norm_num
    linarith
  have hlt : 5 * Real.pi / 8 < 2 := by linarith [Real.pi_lt_d2]
  have hexp_lt : Real.exp (5 * Real.pi / 8) < 8 := (Real.exp_lt_exp.mpr hlt).trans he2
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma cos_pi_div_four_gt_seven_tenths : (7 / 10 : ℝ) < Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have hsq : (7 / 5 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 7 / 5 < Real.sqrt 2 := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  linarith

private lemma cos_pi_div_six_gt_four_fifths : (4 / 5 : ℝ) < Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]
  have hsq : (8 / 5 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 8 / 5 < Real.sqrt 3 := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  linarith

end NumericalTanhAndExpBounds

/-! ### 1. Symmetry Kills the Square Witness at `xcen = 0` -/

section SymmetryKillsWitness

/-- Concrete `N = 2, D = 2` witness of "symmetry kills the square" (`xcen = 0`, `m = 2`,
`t₀ = 0`): for `γ = 5`, `σ = 2/5`, `M = (1/2) I₂`, `Win = (1/2) I₂` (satisfying Appendix A's
single-nonzero-per-row `(-1, 1)` bound), `β = rcRegParam`, the unique `2π`-periodic open-loop
responses `rA, rB` stay in `openUnitCube 2`, satisfy `rA (t + π) = -rA t` and
`rB (t + π) = -rB t`, and yield a trained ridge readout `Wout` with `readoutSquare Wout = 0`,
`readoutLinear Wout ≠ 0`, and `Wout ≠ 0`. -/
theorem witness_symmetry_kills_square_finTwo :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 2 / 5
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let β : ℝ := rcRegParam
    M ≠ 0 ∧ M.realSpectralRadius = 1 / 2 ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ = 1 / 2 ∧
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    ∃ rA rB : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic rA (2 * Real.pi) ∧
      Function.Periodic rB (2 * Real.pi) ∧
      (∀ t : ℝ, rA t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rB t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt rA (openLoopField γ σ M Win (seeingDoubleInputA 0) t (rA t)) t) ∧
      (∀ t : ℝ, HasDerivAt rB (openLoopField γ σ M Win (seeingDoubleInputB 0) t (rB t)) t) ∧
      (∀ t : ℝ, rA (t + Real.pi) = -rA t) ∧
      (∀ t : ℝ, rB (t + Real.pi) = -rB t) ∧
      let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
        fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
      let Wout := rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA) (qFeature ∘ sample rB))
        (Fin.append (sample (seeingDoubleInputA 0)) (sample (seeingDoubleInputB 0))) β
      Wout ≠ 0 ∧ readoutLinear Wout ≠ 0 ∧ readoutSquare Wout = 0 := by
  dsimp only
  have hM_ne : symM ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; simp [symM] at h0
  have hM_spec : symM.realSpectralRadius = 1 / 2 := by
    dsimp [symM]
    rw [realSpectralRadius_smul, realSpectralRadius_one_finTwo, abs_of_pos (by norm_num), mul_one]
  refine ⟨hM_ne, hM_spec, symM_opNorm, symWin_row_spec, ?_⟩
  obtain ⟨rA, hpA, hcubeA, hderivA⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputA 0) (periodic_seeingDoubleInputA 0)
  obtain ⟨rB, hpB, hcubeB, hderivB⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputB 0) (periodic_seeingDoubleInputB 0)
  have hantiA : ∀ t : ℝ, rA (t + Real.pi) = -rA t :=
    antiperiodic_of_periodic_openLoopField_of_opNorm_lt_one rcDecayRate_pos (1 / 5)
      symM_opNorm_lt_one 1 (seeingDoubleInputA 0) Real.pi_pos seeingDoubleInputA_add_pi_zero
      (by simpa [two_mul] using hpA) hderivA
  have hantiB : ∀ t : ℝ, rB (t + Real.pi) = -rB t :=
    antiperiodic_of_periodic_openLoopField_of_opNorm_lt_one rcDecayRate_pos (1 / 5)
      symM_opNorm_lt_one 1 (seeingDoubleInputB 0) Real.pi_pos seeingDoubleInputB_add_pi_zero
      (by simpa [two_mul] using hpB) hderivB
  have hdec : ∀ t : ℝ, rB t 0 = -(rA t 0) ∧ rB t 1 = rA t 1 :=
    seeingDouble_periodic_decouple 0 hpA hpB hderivA hderivB
  let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
    fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
  let X := Fin.append (qFeature ∘ sample rA) (qFeature ∘ sample rB)
  let Y := Fin.append (sample (seeingDoubleInputA 0)) (sample (seeingDoubleInputB 0))
  let Wout := rcRidgeSolution X Y rcRegParam
  have hWsq : readoutSquare Wout = 0 := by
    refine readoutSquare_rcRidgeSolution_append_eq_zero_of_half_add_pair (m₁ := 2) (m₂ := 2)
      (sample rA) (sample (seeingDoubleInputA 0)) (sample rB) (sample (seeingDoubleInputB 0))
      (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) rcRegParam_pos
    · have hk := periodic_neg_sample_halfShift (m := 2) (by norm_num) 0 hpA hantiA k
      simpa [sample] using hk
    · have hk := periodic_neg_sample_halfShift (m := 2) (by norm_num) 0
        (periodic_seeingDoubleInputA 0) seeingDoubleInputA_add_pi_zero k
      simpa [sample] using hk
    · have hk := periodic_neg_sample_halfShift (m := 2) (by norm_num) 0 hpB hantiB k
      simpa [sample] using hk
    · have hk := periodic_neg_sample_halfShift (m := 2) (by norm_num) 0
        (periodic_seeingDoubleInputB 0) seeingDoubleInputB_add_pi_zero k
      simpa [sample] using hk
  let x : ℝ → ℝ := fun t ↦ rA t 0
  have hx_deriv : ∀ s ∈ Set.Icc (-(Real.pi / 4)) 0,
      HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s))) s := fun s _ ↦ by
    have hd := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hderivA s)
    simp only [EuclideanSpace.coe_proj, Function.comp_def, sym_openLoopField_apply,
      seeingDoubleInputA_zero] at hd
    rw [show (5 * Real.cos s + 0) / 5 = Real.cos s by ring] at hd
    exact hd
  have hcos_lb : ∀ s ∈ Set.Icc (-(Real.pi / 4)) 0,
      1 / 5 < x s / 2 + Real.cos s := fun s hs ↦ by
    have hcos_s : (7 / 10 : ℝ) < Real.cos s := by
      have hc : Real.cos (Real.pi / 4) ≤ Real.cos s := by
        rw [← Real.cos_neg s]
        exact Real.antitoneOn_cos ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hs.1])
      exact cos_pi_div_four_gt_seven_tenths.trans_le hc
    have hx_gt : -1 < x s := (abs_lt.mp (mem_openUnitCube.mp (hcubeA s) 0)).1
    linarith
  have hle_exp := exp_five_mul_sub_le (y := x)
    (f := fun s ↦ Real.tanh (x s / 2 + Real.cos s)) (-(Real.pi / 4)) 0 (1 / 6)
    (by linarith [Real.pi_pos]) hx_deriv
    fun s hs ↦ (tanh_one_fifth_gt.trans (Real.tanh_strictMono (hcos_lb s hs))).le
  have hx0_pos : 0 < x 0 := by
    have hx_neg : -1 < x (-(Real.pi / 4)) :=
      (abs_lt.mp (mem_openUnitCube.mp (hcubeA (-(Real.pi / 4))) 0)).1
    have hexp_lt : Real.exp (-(5 * (0 - -(Real.pi / 4)))) < 1 / 18 := by
      rw [show -(5 * (0 - -(Real.pi / 4))) = -(5 * Real.pi / 4) by ring]
      exact exp_neg_five_pi_div_four_lt
    have hexp_pos : 0 < Real.exp (-(5 * (0 - -(Real.pi / 4)))) := Real.exp_pos _
    nlinarith
  have hs0 : ∀ {E : Type} (f : ℝ → E), sample f 0 = f 0 := fun _ ↦ by simp [sample]
  have hs1 : ∀ {E : Type} (f : ℝ → E), sample f 1 = f (Real.pi / 2) := fun _ ↦ by simp [sample]
  have hs2 : ∀ {E : Type} (f : ℝ → E), sample f 2 = f Real.pi := fun _ ↦ by
    dsimp [sample]; congr 1; ring
  have hs3 : ∀ {E : Type} (f : ℝ → E), sample f 3 = f (3 * Real.pi / 2) := fun _ ↦ by
    dsimp [sample]; congr 1; ring
  have hYX_pos : (sampleMatrix Y * (sampleMatrix X)ᵀ) 0 (Sum.inl 0) = 20 * x 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply, Y, X]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, qFeature_apply_inl,
      Fin.sum_univ_four, hs0, hs1, hs2, hs3]
    have hxpi : rA Real.pi 0 = -x 0 := by
      simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hantiA 0)
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [seeingDoubleInputA_zero, seeingDoubleInputB_zero, (hdec _).1, hxpi,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, hcos3]
    dsimp [x]; ring
  have hW_ne : Wout ≠ 0 := by
    intro h0
    have hnorm := rcRidgeSolution_mul_gram_add_smul_one X Y rcRegParam_pos
    change Wout * _ = _ at hnorm
    rw [h0, Matrix.zero_mul] at hnorm
    have hent := congrFun (congrFun hnorm 0) (Sum.inl 0)
    rw [Matrix.zero_apply, hYX_pos] at hent
    linarith
  have hWlin_ne : readoutLinear Wout ≠ 0 := by
    intro h0; apply hW_ne; ext d s
    rcases s with j | j
    · simpa [readoutLinear_apply] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A d j) h0
    · simpa [readoutSquare_apply] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A d j) hWsq
  exact ⟨rA, rB, hpA, hpB, hcubeA, hcubeB,
    fun t ↦ (hderivA t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    fun t ↦ (hderivB t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    hantiA, hantiB, hW_ne, hWlin_ne, hWsq⟩

end SymmetryKillsWitness

/-! ### 2. `±xcen` Parity Witness at `xcen = 3` -/

section PmXcenParityWitness

private noncomputable def symSample {E : Type*} (f : ℝ → E) (k : Fin 4) : E :=
  f ((k : ℝ) * (Real.pi / 2))

@[simp] private lemma symSample_zero {E : Type*} (f : ℝ → E) : symSample f 0 = f 0 := by
  simp [symSample]

@[simp] private lemma symSample_one {E : Type*} (f : ℝ → E) :
    symSample f 1 = f (Real.pi / 2) := by
  simp [symSample]

@[simp] private lemma symSample_two {E : Type*} (f : ℝ → E) :
    symSample f 2 = f Real.pi := by
  dsimp [symSample]; congr 1; ring

@[simp] private lemma symSample_three {E : Type*} (f : ℝ → E) :
    symSample f 3 = f (3 * Real.pi / 2) := by
  dsimp [symSample]; congr 1; ring

private lemma sum_fin_four_add_four (F : Fin (4 + 4) → ℝ) :
    (∑ k : Fin (4 + 4), F k) =
      F (Fin.castAdd 4 0) + F (Fin.castAdd 4 1) + F (Fin.castAdd 4 2) + F (Fin.castAdd 4 3) +
      F (Fin.natAdd 4 0) + F (Fin.natAdd 4 1) + F (Fin.natAdd 4 2) + F (Fin.natAdd 4 3) := by
  rw [Fin.sum_univ_eight]; rfl

private lemma xcen3_y_pi_div_two_pos {y : ℝ → ℝ} (hy_bnd : ∀ t : ℝ, |y t| < 1)
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (5 * (-y s + Real.tanh (y s / 2 + Real.sin s))) s) :
    0 < y (Real.pi / 2) := by
  have hsin_lb : ∀ s ∈ Set.Icc (Real.pi / 4) (Real.pi / 2),
      1 / 5 < y s / 2 + Real.sin s := fun s hs ↦ by
    have hsin_s : (7 / 10 : ℝ) < Real.sin s := by
      have hsin_cos : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs1 : Real.sin (Real.pi / 4) ≤ Real.sin s :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hs.2 hs.1
      rw [hsin_cos] at hs1
      exact cos_pi_div_four_gt_seven_tenths.trans_le hs1
    have hy_gt : -1 < y s := (abs_lt.mp (hy_bnd s)).1
    linarith
  have hle := exp_five_mul_sub_le (y := y) (f := fun s ↦ Real.tanh (y s / 2 + Real.sin s))
    (Real.pi / 4) (Real.pi / 2) (1 / 6) (by linarith [Real.pi_pos]) (fun s _ ↦ hy_deriv s)
    fun s hs ↦ (tanh_one_fifth_gt.trans (Real.tanh_strictMono (hsin_lb s hs))).le
  have hy_neg : -1 < y (Real.pi / 4) := (abs_lt.mp (hy_bnd (Real.pi / 4))).1
  have hexp : Real.exp (-(5 * (Real.pi / 2 - Real.pi / 4))) < 1 / 18 := by
    rw [show -(5 * (Real.pi / 2 - Real.pi / 4)) = -(5 * Real.pi / 4) by ring]
    exact exp_neg_five_pi_div_four_lt
  have hexp_pos : 0 < Real.exp (-(5 * (Real.pi / 2 - Real.pi / 4))) := Real.exp_pos _
  nlinarith

private lemma xcen3_y_pi_nonneg {y : ℝ → ℝ} (hy_pos : 0 < y (Real.pi / 2))
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (5 * (-y s + Real.tanh (y s / 2 + Real.sin s))) s) :
    0 ≤ y Real.pi := by
  have hy_cont : ContinuousOn y (Set.Icc (Real.pi / 2) Real.pi) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt).continuousOn
  refine ge_of_lt_hasDerivAt_nonneg_on_Icc hy_cont
    (fun s _ ↦ hy_deriv s) hy_pos.le (fun s hs hy_lt ↦ ?_) Real.pi ⟨by linarith [Real.pi_pos],
      le_rfl⟩
  have hsin : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1, Real.pi_pos]) hs.2
  have htanh_ge : y s / 2 ≤ Real.tanh (y s / 2) := by
    have ha := abs_tanh_le_abs (y s / 2)
    have hnonpos : y s / 2 ≤ 0 := by linarith
    have htanh_nonpos : Real.tanh (y s / 2) ≤ 0 :=
      (Real.tanh_strictMono.monotone hnonpos).trans_eq Real.tanh_zero
    rw [abs_of_nonpos hnonpos, abs_of_nonpos htanh_nonpos] at ha
    linarith
  have hmono := Real.tanh_strictMono.monotone (show y s / 2 ≤ y s / 2 + Real.sin s by linarith)
  linarith

private lemma xcen3_x_zero_ge_four_fifths {x : ℝ → ℝ} (hx_bnd : ∀ t : ℝ, |x t| < 1)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s) :
    4 / 5 ≤ x 0 := by
  have hx_cont : ContinuousOn x (Set.Icc (-(Real.pi / 6)) 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt).continuousOn
  have hcos1 : ∀ s ∈ Set.Icc (-(Real.pi / 3)) (-(Real.pi / 6)), (1 / 2 : ℝ) ≤ Real.cos s := by
    intro s hs
    rw [← Real.cos_neg s, ← Real.cos_pi_div_three]
    exact Real.antitoneOn_cos ⟨by linarith [hs.2, Real.pi_pos], by linarith [hs.1, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hs.1])
  have hle1 := exp_five_mul_sub_le (y := x)
    (f := fun s ↦ Real.tanh (x s / 2 + Real.cos s + 3 / 5)) (-(Real.pi / 3)) (-(Real.pi / 6))
    (1 / 2) (by linarith [Real.pi_pos]) (fun s _ ↦ hx_deriv s) fun s hs ↦ by
      have hx_gt : -1 < x s := (abs_lt.mp (hx_bnd s)).1
      have harg : 3 / 5 < x s / 2 + Real.cos s + 3 / 5 := by linarith [hcos1 s hs]
      exact (tanh_three_fifths_gt.trans (Real.tanh_strictMono harg)).le
  have hx_pi6_ge : 1 / 3 ≤ x (-(Real.pi / 6)) := by
    have hx_gt : -1 < x (-(Real.pi / 3)) := (abs_lt.mp (hx_bnd _)).1
    have hexp : Real.exp (-(5 * (-(Real.pi / 6) - -(Real.pi / 3)))) < 1 / 12 := by
      rw [show -(5 * (-(Real.pi / 6) - -(Real.pi / 3))) = -(5 * Real.pi / 6) by ring]
      exact exp_neg_five_pi_div_six_lt
    have hexp_pos : 0 < Real.exp (-(5 * (-(Real.pi / 6) - -(Real.pi / 3)))) := Real.exp_pos _
    nlinarith
  have hcos2 : ∀ s ∈ Set.Icc (-(Real.pi / 6)) 0, (4 / 5 : ℝ) < Real.cos s := fun s hs ↦ by
    have hc : Real.cos (Real.pi / 6) ≤ Real.cos s := by
      rw [← Real.cos_neg s]
      exact Real.antitoneOn_cos ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hs.1])
    exact cos_pi_div_six_gt_four_fifths.trans_le hc
  have hx_ge_third : ∀ s ∈ Set.Icc (-(Real.pi / 6)) 0, 1 / 3 ≤ x s :=
    ge_of_lt_hasDerivAt_nonneg_on_Icc hx_cont
      (fun s _ ↦ hx_deriv s) hx_pi6_ge fun s hs hxs ↦ by
        have hx_gt : -1 < x s := (abs_lt.mp (hx_bnd s)).1
        have harg : 3 / 5 < x s / 2 + Real.cos s + 3 / 5 := by linarith [hcos2 s hs]
        have ht := tanh_three_fifths_gt.trans (Real.tanh_strictMono harg)
        linarith
  have hle2 := exp_five_mul_sub_le (y := x)
    (f := fun s ↦ Real.tanh (x s / 2 + Real.cos s + 3 / 5)) (-(Real.pi / 6)) 0 (9 / 10)
    (by linarith [Real.pi_pos]) (fun s _ ↦ hx_deriv s) fun s hs ↦ by
      have harg : 3 / 2 < x s / 2 + Real.cos s + 3 / 5 := by
        linarith [hx_ge_third s hs, hcos2 s hs]
      exact (tanh_three_halves_gt.trans (Real.tanh_strictMono harg)).le
  have hexp2 : Real.exp (-(5 * (0 - -(Real.pi / 6)))) < 1 / 12 := by
    rw [show -(5 * (0 - -(Real.pi / 6))) = -(5 * Real.pi / 6) by ring]
    exact exp_neg_five_pi_div_six_lt
  have hexp2_pos : 0 < Real.exp (-(5 * (0 - -(Real.pi / 6)))) := Real.exp_pos _
  nlinarith

private lemma xcen3_x_gt_neg_three_fourths {x : ℝ → ℝ} (hx_per : Function.Periodic x (2 * Real.pi))
    (hx_bnd : ∀ t : ℝ, |x t| < 1)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s)
    (t : ℝ) : -(3 / 4 : ℝ) < x t := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  obtain ⟨tMin, -, htMin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, le_rfl, Real.two_pi_pos.le⟩ : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
    hx_cont.continuousOn
  have htMin_univ : IsMinOn x Set.univ tMin := fun s _ ↦ by
    obtain ⟨s', hs', heq⟩ := hx_per.exists_mem_Ico₀ Real.two_pi_pos s
    change x tMin ≤ x s; rw [heq]; exact htMin ⟨hs'.1, hs'.2.le⟩
  have hdMin : deriv x tMin = 0 := (htMin_univ.isLocalMin Filter.univ_mem).deriv_eq_zero
  rw [(hx_deriv tMin).deriv] at hdMin
  have hmin_eq : x tMin = Real.tanh (x tMin / 2 + Real.cos tMin + 3 / 5) := by linarith
  have harg_gt : -(9 / 10 : ℝ) < x tMin / 2 + Real.cos tMin + 3 / 5 := by
    have hcos : -1 ≤ Real.cos tMin := Real.neg_one_le_cos tMin
    have hx_gt : -1 < x tMin := (abs_lt.mp (hx_bnd tMin)).1
    linarith
  have htanh_gt : -(3 / 4 : ℝ) < Real.tanh (-(9 / 10)) := by
    have h := tanh_nine_tenths_lt; rw [Real.tanh_neg]; linarith
  have hmin_gt : -(3 / 4 : ℝ) < x tMin := by
    rw [hmin_eq]; exact htanh_gt.trans (Real.tanh_strictMono harg_gt)
  exact hmin_gt.trans_le (htMin_univ (Set.mem_univ t))

private lemma xcen3_abs_x_pi_le {x : ℝ → ℝ} (hx_per : Function.Periodic x (2 * Real.pi))
    (hx_bnd : ∀ t : ℝ, |x t| < 1)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s) :
    |x Real.pi| ≤ 3 / 4 := by
  have hlo : -(3 / 4 : ℝ) ≤ x Real.pi := (xcen3_x_gt_neg_three_fourths hx_per hx_bnd hx_deriv _).le
  have hcos_ub : ∀ s ∈ Set.Icc (2 * Real.pi / 3) Real.pi, Real.cos s ≤ -(1 / 2) := fun s hs ↦ by
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← hcos_2pi3]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩ hs.1
  have hge := exp_five_mul_sub_ge (y := x)
    (f := fun s ↦ Real.tanh (x s / 2 + Real.cos s + 3 / 5)) (2 * Real.pi / 3) Real.pi (5 / 9)
    (by linarith [Real.pi_pos]) (fun s _ ↦ hx_deriv s) fun s hs ↦ by
      have hx_lt : x s < 1 := (abs_lt.mp (hx_bnd s)).2
      have harg : x s / 2 + Real.cos s + 3 / 5 < 3 / 5 := by linarith [hcos_ub s hs]
      exact ((Real.tanh_strictMono harg).trans tanh_three_fifths_lt).le
  have hxp_lt : x (2 * Real.pi / 3) < 1 := (abs_lt.mp (hx_bnd _)).2
  have hexp : Real.exp (-(5 * (Real.pi - 2 * Real.pi / 3))) < 1 / 18 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp3 : (18 : ℝ) < Real.exp 3 := by
      have hpow : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hcmp : (18 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
      linarith
    have hlt : (3 : ℝ) < 5 * (Real.pi - 2 * Real.pi / 3) := by linarith [Real.pi_gt_three]
    have hgt := hexp3.trans (Real.exp_lt_exp.mpr hlt)
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hexp_pos : 0 < Real.exp (-(5 * (Real.pi - 2 * Real.pi / 3))) := Real.exp_pos _
  exact abs_le.mpr ⟨hlo, by nlinarith⟩

private lemma xcen3_x_pi_div_two_ge {x : ℝ → ℝ} (hx0 : 4 / 5 ≤ x 0)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s) :
    3 / 4 ≤ x (Real.pi / 2) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 (Real.pi / 2)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt).continuousOn
  refine ge_of_lt_hasDerivAt_nonneg_on_Icc hx_cont (fun s _ ↦ hx_deriv s)
    (by linarith) (fun s hs hxs ↦ ?_) (Real.pi / 2) ⟨by positivity, le_rfl⟩
  have hcos : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have htanh_ge : 3 / 4 - (3 / 4 - x s) / 2 < Real.tanh (x s / 2 + Real.cos s + 3 / 5) := by
    by_cases hbig : 39 / 40 ≤ x s / 2 + Real.cos s + 3 / 5
    · have ht1 : 3 / 4 < Real.tanh (39 / 40) := tanh_39_40_gt
      have ht2 := Real.tanh_strictMono.monotone hbig
      linarith
    · have hlip := abs_tanh_sub_tanh_le_local (39 / 40) (x s / 2 + Real.cos s + 3 / 5)
      have hdiff_nonneg : 0 ≤ 39 / 40 - (x s / 2 + Real.cos s + 3 / 5) := by linarith
      have hdiff_le : 39 / 40 - (x s / 2 + Real.cos s + 3 / 5) ≤ (3 / 4 - x s) / 2 := by linarith
      have ht1 : 3 / 4 < Real.tanh (39 / 40) := tanh_39_40_gt
      linarith [(abs_le.mp hlip).2, abs_of_nonneg hdiff_nonneg]
  linarith

private lemma xcen3_abs_x_three_pi_div_two_le {x : ℝ → ℝ}
    (hx_bnd : ∀ t : ℝ, |x t| < 1)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s) :
    |x (3 * Real.pi / 2)| ≤ 37 / 50 := by
  have hlo : -(37 / 50 : ℝ) ≤ x (3 * Real.pi / 2) := by
    have hcos_lb : ∀ s ∈ Set.Icc (4 * Real.pi / 3) (3 * Real.pi / 2),
        -(1 / 2 : ℝ) ≤ Real.cos s := by
      intro s hs
      have heq : Real.cos s = Real.cos (2 * Real.pi - s) := by
        rw [Real.cos_two_pi_sub]
      rw [heq]
      have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      rw [← hcos_2pi3]
      exact Real.antitoneOn_cos ⟨by linarith [hs.2, Real.pi_pos], by linarith [hs.1, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hs.1])
    have hle := exp_five_mul_sub_le (y := x)
      (f := fun s ↦ Real.tanh (x s / 2 + Real.cos s + 3 / 5)) (4 * Real.pi / 3) (3 * Real.pi / 2)
      (-(2 / 5)) (by linarith [Real.pi_pos]) (fun s _ ↦ hx_deriv s) fun s hs ↦ by
        have hx_gt : -1 < x s := (abs_lt.mp (hx_bnd s)).1
        have harg : -(2 / 5 : ℝ) ≤ x s / 2 + Real.cos s + 3 / 5 := by linarith [hcos_lb s hs]
        have ht_ge : -(2 / 5 : ℝ) ≤ Real.tanh (-(2 / 5)) := by
          have ha := abs_tanh_le_abs (-(2 / 5 : ℝ))
          have htanh_nonpos : Real.tanh (-(2 / 5 : ℝ)) ≤ 0 :=
            (Real.tanh_strictMono.monotone (by norm_num : -(2 / 5 : ℝ) ≤ 0)).trans_eq
              Real.tanh_zero
          rw [abs_of_neg (by norm_num : -(2 / 5 : ℝ) < 0), abs_of_nonpos htanh_nonpos] at ha
          linarith
        exact ht_ge.trans (Real.tanh_strictMono.monotone harg)
    have hx_gt : -1 < x (4 * Real.pi / 3) := (abs_lt.mp (hx_bnd _)).1
    have hexp : Real.exp (-(5 * (3 * Real.pi / 2 - 4 * Real.pi / 3))) < 1 / 12 := by
      rw [show -(5 * (3 * Real.pi / 2 - 4 * Real.pi / 3)) = -(5 * Real.pi / 6) by ring]
      exact exp_neg_five_pi_div_six_lt
    have hexp_pos : 0 < Real.exp (-(5 * (3 * Real.pi / 2 - 4 * Real.pi / 3))) := Real.exp_pos _
    nlinarith
  let F : ℝ → ℝ → ℝ := fun t y ↦ 5 * (-y + Real.tanh (y / 2 + Real.cos t + 3 / 5))
  have hF_lip : ∀ (t : ℝ) (y₁ y₂ : ℝ), y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ 0 * (y₁ - y₂) := by
    intro t y₁ y₂ hy
    have hdiff := abs_tanh_sub_tanh_le_local (y₁ / 2 + Real.cos t + 3 / 5)
      (y₂ / 2 + Real.cos t + 3 / 5)
    have hsub : |Real.tanh (y₁ / 2 + Real.cos t + 3 / 5) -
        Real.tanh (y₂ / 2 + Real.cos t + 3 / 5)| ≤ (y₁ - y₂) / 2 :=
      hdiff.trans (by rw [show y₁ / 2 + Real.cos t + 3 / 5 - (y₂ / 2 + Real.cos t + 3 / 5) =
        (y₁ - y₂) / 2 by ring, abs_of_nonneg (by linarith)])
    have hle := (abs_le.mp hsub).2
    dsimp [F]; linarith
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  have hx_5pi4 : x (5 * Real.pi / 4) ≤ 11 / 45 := by
    let φ : ℝ → ℝ := fun s ↦ 1 / 5 + (4 / 5) * Real.exp (-(5 / 2) * (s - 3 * Real.pi / 4))
    let φ' : ℝ → ℝ := fun s ↦ -(5 / 2) * (φ s - 1 / 5)
    have hφ_deriv : ∀ s ∈ Set.Ioo (3 * Real.pi / 4) (5 * Real.pi / 4),
        HasDerivAt φ (φ' s) s := fun s _ ↦ by
      have hexp := (Real.hasDerivAt_exp (-(5 / 2) * (s - 3 * Real.pi / 4))).comp s
        (((hasDerivAt_id s).sub_const _).const_mul (-(5 / 2)))
      exact ((hasDerivAt_const s (1 / 5 : ℝ)).add (hexp.const_mul (4 / 5))).congr_deriv (by
        dsimp [φ, φ']; ring)
    have hcos_ub : ∀ s ∈ Set.Ioo (3 * Real.pi / 4) (5 * Real.pi / 4),
        Real.cos s ≤ -(7 / 10) := fun s hs ↦ by
      have hgt := cos_pi_div_four_gt_seven_tenths
      have hc : Real.cos s ≤ -Real.cos (Real.pi / 4) := by
        rcases le_total s Real.pi with hle | hge
        · rw [← Real.cos_pi_sub (Real.pi / 4),
            show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring]
          exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [hs.1, Real.pi_pos], hle⟩ hs.1.le
        · rw [← Real.cos_two_pi_sub s, ← Real.cos_pi_sub (Real.pi / 4),
            show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring]
          exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [hs.2, Real.pi_pos], by linarith⟩ (by linarith [hs.2])
      linarith
    have hcmp := ODE.ode_comparison_le_of_le (a := 3 * Real.pi / 4) (b := 5 * Real.pi / 4)
      (K := 0) (F := F) (φ₁ := x) (φ₂ := φ)
      (φ₁' := fun s ↦ F s (x s)) (φ₂' := φ') le_rfl hx_cont.continuousOn
      (by fun_prop : Continuous φ).continuousOn (fun s _ ↦ hx_deriv s) hφ_deriv
      (fun s _ y₁ y₂ hy ↦ hF_lip s y₁ y₂ hy) (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by
        have hexp_pos : 0 < Real.exp (-(5 / 2) * (s - 3 * Real.pi / 4)) := Real.exp_pos _
        have hφ_ge : 1 / 5 ≤ φ s := by dsimp [φ]; linarith
        have harg_nonneg : 0 ≤ φ s / 2 - 1 / 10 := by linarith
        have ht_ub : Real.tanh (φ s / 2 + Real.cos s + 3 / 5) ≤ φ s / 2 - 1 / 10 := by
          have hmono := Real.tanh_strictMono.monotone (show φ s / 2 + Real.cos s + 3 / 5 ≤
            φ s / 2 - 1 / 10 by linarith [hcos_ub s hs])
          have h2 : Real.tanh (φ s / 2 - 1 / 10) ≤ φ s / 2 - 1 / 10 := by
            have ha := abs_tanh_le_abs (φ s / 2 - 1 / 10)
            rw [abs_of_nonneg (Real.tanh_nonneg harg_nonneg), abs_of_nonneg harg_nonneg] at ha
            exact ha
          exact hmono.trans h2
        dsimp [F, φ']; linarith)
      (by
        have hxlt := (abs_lt.mp (hx_bnd (3 * Real.pi / 4))).2
        dsimp [φ]; norm_num; linarith)
      (5 * Real.pi / 4) ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hexp_val : Real.exp (-(5 / 2) * (5 * Real.pi / 4 - 3 * Real.pi / 4)) < 1 / 18 := by
      rw [show -(5 / 2) * (5 * Real.pi / 4 - 3 * Real.pi / 4) = -(5 * Real.pi / 4) by ring]
      exact exp_neg_five_pi_div_four_lt
    dsimp [φ] at hcmp; linarith
  have hx_11pi8 : x (11 * Real.pi / 8) ≤ 27 / 50 := by
    let φ : ℝ → ℝ := fun s ↦ 7 / 10 - (9 / 20) * Real.exp (-(5 / 2) * (s - 5 * Real.pi / 4))
    let φ' : ℝ → ℝ := fun s ↦ (5 / 2) * (7 / 10 - φ s)
    have hφ_deriv : ∀ s ∈ Set.Ioo (5 * Real.pi / 4) (11 * Real.pi / 8),
        HasDerivAt φ (φ' s) s := fun s _ ↦ by
      have hexp := (Real.hasDerivAt_exp (-(5 / 2) * (s - 5 * Real.pi / 4))).comp s
        (((hasDerivAt_id s).sub_const _).const_mul (-(5 / 2)))
      exact ((hasDerivAt_const s (7 / 10 : ℝ)).sub (hexp.const_mul (9 / 20))).congr_deriv (by
        dsimp [φ, φ']; ring)
    have hcos_ub : ∀ s ∈ Set.Ioo (5 * Real.pi / 4) (11 * Real.pi / 8),
        Real.cos s ≤ -(1 / 4) := fun s hs ↦ by
      have heq : Real.cos s = -Real.sin (3 * Real.pi / 2 - s) := by
        rw [show 3 * Real.pi / 2 - s = (Real.pi / 2 - s) + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two_sub]
        ring
      have hm := Real.mul_le_sin (x := 3 * Real.pi / 2 - s) (by linarith [hs.2, Real.pi_pos])
        (by linarith [hs.1, Real.pi_pos])
      have hlb : 1 / 4 ≤ 2 / Real.pi * (3 * Real.pi / 2 - s) := by
        have h1 : Real.pi / 8 ≤ 3 * Real.pi / 2 - s := by linarith [hs.2]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.pi)
        rwa [show 2 / Real.pi * (Real.pi / 8) = 1 / 4 by field_simp [Real.pi_ne_zero]; ring] at h2
      linarith
    have hcmp := ODE.ode_comparison_le_of_le (a := 5 * Real.pi / 4) (b := 11 * Real.pi / 8)
      (K := 0) (F := F) (φ₁ := x) (φ₂ := φ)
      (φ₁' := fun s ↦ F s (x s)) (φ₂' := φ') le_rfl hx_cont.continuousOn
      (by fun_prop : Continuous φ).continuousOn (fun s _ ↦ hx_deriv s) hφ_deriv
      (fun s _ y₁ y₂ hy ↦ hF_lip s y₁ y₂ hy) (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by
        have hexp_le : Real.exp (-(5 / 2) * (s - 5 * Real.pi / 4)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hs.1])
        have hφ_ge : 1 / 4 ≤ φ s := by dsimp [φ]; linarith
        have harg_nonneg : 0 ≤ φ s / 2 + 7 / 20 := by linarith
        have hmono := Real.tanh_strictMono.monotone (show φ s / 2 + Real.cos s + 3 / 5 ≤
          φ s / 2 + 7 / 20 by linarith [hcos_ub s hs])
        have ha := abs_tanh_le_abs (φ s / 2 + 7 / 20)
        rw [abs_of_nonneg (Real.tanh_nonneg harg_nonneg), abs_of_nonneg harg_nonneg] at ha
        dsimp [F, φ']; linarith)
      (by dsimp [φ]; norm_num; linarith)
      (11 * Real.pi / 8) ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hexp_gt := exp_neg_five_pi_div_sixteen_gt
    dsimp [φ] at hcmp
    rw [show -(5 / 2) * (11 * Real.pi / 8 - 5 * Real.pi / 4) = -(5 * Real.pi / 16) by ring]
      at hcmp
    linarith
  have hup : x (3 * Real.pi / 2) ≤ 37 / 50 := by
    let φ : ℝ → ℝ := fun s ↦ 19 / 25 - (11 / 50) * Real.exp (-5 * (s - 11 * Real.pi / 8))
    let φ' : ℝ → ℝ := fun s ↦ 5 * (19 / 25 - φ s)
    have hφ_deriv : ∀ s ∈ Set.Ioo (11 * Real.pi / 8) (3 * Real.pi / 2),
        HasDerivAt φ (φ' s) s := fun s _ ↦ by
      have hexp := (Real.hasDerivAt_exp (-5 * (s - 11 * Real.pi / 8))).comp s
        (((hasDerivAt_id s).sub_const _).const_mul (-5))
      exact ((hasDerivAt_const s (19 / 25 : ℝ)).sub (hexp.const_mul (11 / 50))).congr_deriv (by
        dsimp [φ, φ']; ring)
    have hcos_ub : ∀ s ∈ Set.Ioo (11 * Real.pi / 8) (3 * Real.pi / 2),
        Real.cos s ≤ 0 := fun s hs ↦ by
      have heq : Real.cos s = -Real.sin (3 * Real.pi / 2 - s) := by
        rw [show 3 * Real.pi / 2 - s = (Real.pi / 2 - s) + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two_sub]
        ring
      have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (x := 3 * Real.pi / 2 - s)
        (by linarith [hs.2]) (by linarith [hs.1, Real.pi_pos])
      linarith
    have hcmp := ODE.ode_comparison_le_of_le (a := 11 * Real.pi / 8) (b := 3 * Real.pi / 2)
      (K := 0) (F := F) (φ₁ := x) (φ₂ := φ)
      (φ₁' := fun s ↦ F s (x s)) (φ₂' := φ') le_rfl hx_cont.continuousOn
      (by fun_prop : Continuous φ).continuousOn (fun s _ ↦ hx_deriv s) hφ_deriv
      (fun s _ y₁ y₂ hy ↦ hF_lip s y₁ y₂ hy) (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by
        have hexp_pos : 0 < Real.exp (-5 * (s - 11 * Real.pi / 8)) := Real.exp_pos _
        have hφ_le : φ s ≤ 19 / 25 := by dsimp [φ]; linarith
        have hmono := Real.tanh_strictMono.monotone (show φ s / 2 + Real.cos s + 3 / 5 ≤ 49 / 50 by
          linarith [hcos_ub s hs])
        have ht_ub := hmono.trans tanh_49_50_lt.le
        dsimp [F, φ']; linarith)
      (by dsimp [φ]; norm_num; linarith)
      (3 * Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hexp_gt := exp_neg_five_pi_div_eight_gt
    dsimp [φ] at hcmp
    rw [show -5 * (3 * Real.pi / 2 - 11 * Real.pi / 8) = -(5 * Real.pi / 8) by ring] at hcmp
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Concrete `N = 2, D = 2` witness of the `±xcen` parity laws (`xcen = 3`, `m = 2`, `t₀ = 0`):
for `γ = 5`, `σ = 2/5`, `M = (1/2) I₂`, `Win = (1/2) I₂` (satisfying Appendix A's
single-nonzero-per-row `(-1, 1)` bound), `β = rcRegParam`, the unique `2π`-periodic open-loop
steady-state trajectories `rA_pos, rB_pos` (at `xcen = 3`) and `rA_neg, rB_neg` (at `xcen = -3`)
satisfy `rA_neg (t + π) = -rA_pos t` and `rB_neg (t + π) = -rB_pos t`, while the trained readouts
obey `readoutLinear W_neg = readoutLinear W_pos`, `readoutSquare W_neg = -readoutSquare W_pos`,
and genuine symmetry-breaking non-vanishing `readoutSquare W_pos ≠ 0` (so `W_neg ≠ W_pos`). -/
theorem witness_pmxcen_parity_finTwo :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 2 / 5
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let β : ℝ := rcRegParam
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    ∃ rA_pos rB_pos rA_neg rB_neg : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic rA_pos (2 * Real.pi) ∧
      Function.Periodic rB_pos (2 * Real.pi) ∧
      Function.Periodic rA_neg (2 * Real.pi) ∧
      Function.Periodic rB_neg (2 * Real.pi) ∧
      (∀ t : ℝ, rA_pos t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rB_pos t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rA_neg t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rB_neg t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt rA_pos (openLoopField γ σ M Win (seeingDoubleInputA 3) t (rA_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt rB_pos (openLoopField γ σ M Win (seeingDoubleInputB 3) t (rB_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt rA_neg
        (openLoopField γ σ M Win (seeingDoubleInputA (-3)) t (rA_neg t)) t) ∧
      (∀ t : ℝ, HasDerivAt rB_neg
        (openLoopField γ σ M Win (seeingDoubleInputB (-3)) t (rB_neg t)) t) ∧
      (∀ t : ℝ, rA_neg (t + Real.pi) = -rA_pos t) ∧
      (∀ t : ℝ, rB_neg (t + Real.pi) = -rB_pos t) ∧
      let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
        fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
      let W_pos := rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_pos) (qFeature ∘ sample rB_pos))
        (Fin.append (sample (seeingDoubleInputA 3)) (sample (seeingDoubleInputB 3))) β
      let W_neg := rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
        (Fin.append (sample (seeingDoubleInputA (-3))) (sample (seeingDoubleInputB (-3)))) β
      readoutLinear W_neg = readoutLinear W_pos ∧
      readoutSquare W_neg = -readoutSquare W_pos ∧
      readoutSquare W_pos ≠ 0 ∧
      W_neg ≠ W_pos := by
  dsimp only
  refine ⟨symWin_row_spec, ?_⟩
  obtain ⟨rA_pos, hpA_pos, hcA_pos, hdA_pos⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputA 3) (periodic_seeingDoubleInputA 3)
  obtain ⟨rB_pos, hpB_pos, hcB_pos, hdB_pos⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputB 3) (periodic_seeingDoubleInputB 3)
  obtain ⟨rA_neg, hpA_neg, hcA_neg, hdA_neg⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputA (-3)) (periodic_seeingDoubleInputA (-3))
  obtain ⟨rB_neg, hpB_neg, hcB_neg, hdB_neg⟩ := exists_periodic_openLoop_finTwo
    (continuous_seeingDoubleInputB (-3)) (periodic_seeingDoubleInputB (-3))
  have huA_shift : ∀ t : ℝ, seeingDoubleInputA (-3) (t + Real.pi) = -seeingDoubleInputA 3 t := by
    intro t; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]; ring
  have huB_shift : ∀ t : ℝ, seeingDoubleInputB (-3) (t + Real.pi) = -seeingDoubleInputB 3 t := by
    intro t; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]; ring
  have hshiftA : ∀ t : ℝ, rA_neg (t + Real.pi) = -rA_pos t :=
    periodic_openLoop_neg_shift_eq_of_opNorm_lt_one rcDecayRate_pos (1 / 5) symM_opNorm_lt_one 1
      Real.pi huA_shift Real.two_pi_pos hpA_pos hpA_neg hdA_pos hdA_neg
  have hshiftB : ∀ t : ℝ, rB_neg (t + Real.pi) = -rB_pos t :=
    periodic_openLoop_neg_shift_eq_of_opNorm_lt_one rcDecayRate_pos (1 / 5) symM_opNorm_lt_one 1
      Real.pi huB_shift Real.two_pi_pos hpB_pos hpB_neg hdB_pos hdB_neg
  let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
    fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
  let XA_pos := qFeature ∘ sample rA_pos
  let XB_pos := qFeature ∘ sample rB_pos
  let YA_pos := sample (seeingDoubleInputA 3)
  let YB_pos := sample (seeingDoubleInputB 3)
  let X_pos := Fin.append XA_pos XB_pos
  let Y_pos := Fin.append YA_pos YB_pos
  let W_pos := rcRidgeSolution X_pos Y_pos rcRegParam
  let W_neg := rcRidgeSolution
    (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
    (Fin.append (sample (seeingDoubleInputA (-3))) (sample (seeingDoubleInputB (-3)))) rcRegParam
  have hlin_eq : readoutLinear W_neg = readoutLinear W_pos := by
    simpa [W_neg, W_pos, X_pos, Y_pos, XA_pos, XB_pos, YA_pos, YB_pos, sample] using
      readoutLinear_seeingDouble_uniform_sample_eq (m := 2) (by norm_num) 0
        hpA_neg (periodic_seeingDoubleInputA (-3)) hpB_neg (periodic_seeingDoubleInputB (-3))
        hshiftA huA_shift hshiftB huB_shift rcRegParam_pos
  have hsq_eq : readoutSquare W_neg = -readoutSquare W_pos := by
    simpa [W_neg, W_pos, X_pos, Y_pos, XA_pos, XB_pos, YA_pos, YB_pos, sample] using
      readoutSquare_seeingDouble_uniform_sample_eq (m := 2) (by norm_num) 0
        hpA_neg (periodic_seeingDoubleInputA (-3)) hpB_neg (periodic_seeingDoubleInputB (-3))
        hshiftA huA_shift hshiftB huB_shift rcRegParam_pos
  have hsq_ne : readoutSquare W_pos ≠ 0 := by
    intro hsq0
    let x : ℝ → ℝ := fun t ↦ rA_pos t 0
    let y : ℝ → ℝ := fun t ↦ rA_pos t 1
    have hx_bnd : ∀ t : ℝ, |x t| < 1 := fun t ↦ mem_openUnitCube.mp (hcA_pos t) 0
    have hy_bnd : ∀ t : ℝ, |y t| < 1 := fun t ↦ mem_openUnitCube.mp (hcA_pos t) 1
    have hx_per : Function.Periodic x (2 * Real.pi) := fun t ↦ by
      dsimp [x]; rw [hpA_pos t]
    have hx_deriv : ∀ s : ℝ, HasDerivAt x
        (5 * (-x s + Real.tanh (x s / 2 + Real.cos s + 3 / 5))) s := fun s ↦ by
      have hd := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hdA_pos s)
      simp only [EuclideanSpace.coe_proj, Function.comp_def, sym_openLoopField_apply,
        seeingDoubleInputA_zero] at hd
      change HasDerivAt x (5 * (-x s + Real.tanh (x s / 2 + (5 * Real.cos s + 3) / 5))) s at hd
      rw [show x s / 2 + (5 * Real.cos s + 3) / 5 = x s / 2 + Real.cos s + 3 / 5 by ring] at hd
      exact hd
    have hy_deriv : ∀ s : ℝ, HasDerivAt y
        (5 * (-y s + Real.tanh (y s / 2 + Real.sin s))) s := fun s ↦ by
      have hd := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hdA_pos s)
      simp only [EuclideanSpace.coe_proj, Function.comp_def, sym_openLoopField_apply,
        seeingDoubleInputA_one] at hd
      rw [show 5 * Real.sin s / 5 = Real.sin s by ring] at hd
      exact hd
    have hy_per : Function.Periodic y (2 * Real.pi) := fun t ↦ by
      dsimp [y]; rw [hpA_pos t]
    have hy_anti : ∀ t : ℝ, y (t + Real.pi) = -y t := by
      let y' : ℝ → ℝ := fun s ↦ -y (s + Real.pi)
      have hy'_per : Function.Periodic y' (2 * Real.pi) := fun s ↦ by
        dsimp [y']; rw [show s + 2 * Real.pi + Real.pi = (s + Real.pi) + 2 * Real.pi by ring,
          hy_per (s + Real.pi)]
      have hy'_deriv : ∀ s : ℝ, HasDerivAt y'
          (5 * (-y' s + Real.tanh (y' s / 2 + Real.sin s))) s := fun s ↦ by
        have hcomp :=
          HasDerivAt.scomp s (hy_deriv (s + Real.pi)) ((hasDerivAt_id' s).add_const Real.pi)
        rw [one_smul] at hcomp
        refine hcomp.neg.congr_deriv ?_
        have hsin := Real.sin_add_pi s
        have harg : y (s + Real.pi) / 2 + Real.sin (s + Real.pi) = -(y' s / 2 + Real.sin s) := by
          dsimp [y']; rw [hsin]; ring
        rw [harg, Real.tanh_neg]; dsimp [y']; ring
      have huniq : ∀ t : ℝ, y t = y' t := fun t ↦ by
        let g : ℝ → ℝ := fun s ↦ Real.exp ((5 / 2) * s) * (y s - y' s) ^ 2
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.exp ((5 / 2) * s) *
            ((5 / 2) * (y s - y' s) ^ 2 + 2 * (y s - y' s) *
              (5 * (-(y s - y' s) + (Real.tanh (y s / 2 + Real.sin s) -
                Real.tanh (y' s / 2 + Real.sin s)))))) s := fun s ↦ by
          have hexp :=
            (Real.hasDerivAt_exp ((5 / 2) * s)).comp s ((hasDerivAt_id s).const_mul (5 / 2))
          have hsub := ((hy_deriv s).sub (hy'_deriv s)).pow 2
          exact (hexp.mul hsub).congr_deriv (by dsimp [g]; ring)
        have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv fun s ↦ by
          have hdiff := abs_tanh_sub_tanh_le_local (y s / 2 + Real.sin s) (y' s / 2 + Real.sin s)
          have hsub : |Real.tanh (y s / 2 + Real.sin s) - Real.tanh (y' s / 2 + Real.sin s)| ≤
              |y s - y' s| / 2 := hdiff.trans (by
            rw [show y s / 2 + Real.sin s - (y' s / 2 + Real.sin s) = (y s - y' s) / 2 by ring,
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
          have hprod : (y s - y' s) * (Real.tanh (y s / 2 + Real.sin s) -
              Real.tanh (y' s / 2 + Real.sin s)) ≤ (y s - y' s) ^ 2 / 2 := by
            have hle := le_abs_self ((y s - y' s) * (Real.tanh (y s / 2 + Real.sin s) -
              Real.tanh (y' s / 2 + Real.sin s)))
            rw [abs_mul] at hle
            exact hle.trans ((mul_le_mul_of_nonneg_left hsub (abs_nonneg _)).trans_eq
              (by rw [← mul_div_assoc, ← sq, sq_abs]))
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith)
        have htend : Tendsto (fun n : ℕ ↦ (y (t + (n : ℝ) * (2 * Real.pi)) -
            y' (t + (n : ℝ) * (2 * Real.pi))) ^ 2) atTop (𝓝 ((y t - y' t) ^ 2)) := by
          have hconst : (fun n : ℕ ↦ (y (t + (n : ℝ) * (2 * Real.pi)) -
              y' (t + (n : ℝ) * (2 * Real.pi))) ^ 2) = fun _ ↦ (y t - y' t) ^ 2 := by
            ext n; rw [← nsmul_eq_mul, hy_per.nsmul n t, hy'_per.nsmul n t]
          rw [hconst]; exact tendsto_const_nhds
        have hzero : Tendsto (fun n : ℕ ↦ (y (t + (n : ℝ) * (2 * Real.pi)) -
            y' (t + (n : ℝ) * (2 * Real.pi))) ^ 2) atTop (𝓝 0) := by
          have hbound : ∀ n : ℕ, (y (t + (n : ℝ) * (2 * Real.pi)) -
              y' (t + (n : ℝ) * (2 * Real.pi))) ^ 2 ≤
              Real.exp (-(5 / 2) * (n : ℝ) * (2 * Real.pi)) * (y t - y' t) ^ 2 := fun n ↦ by
            let T_n : ℝ := t + (n : ℝ) * (2 * Real.pi)
            have hgle : Real.exp ((5 / 2) * T_n) * (y T_n - y' T_n) ^ 2 ≤
                Real.exp ((5 / 2) * t) * (y t - y' t) ^ 2 :=
              hg_anti (by dsimp [T_n]; linarith [mul_nonneg (Nat.cast_nonneg n) Real.two_pi_pos.le])
            have hmul := mul_le_mul_of_nonneg_left hgle (Real.exp_pos (-((5 / 2) * T_n))).le
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
              ← mul_assoc, ← Real.exp_add] at hmul
            exact hmul.trans_eq (by dsimp [T_n]; congr 2; ring)
          have hatBot : Tendsto (fun n : ℕ ↦ -(5 / 2) * (n : ℝ) * (2 * Real.pi)) atTop atBot := by
            have hc : (fun n : ℕ ↦ -(5 / 2) * (n : ℝ) * (2 * Real.pi)) =
                fun n : ℕ ↦ (-(5 * Real.pi)) * (n : ℝ) := by ext n; ring
            rw [hc]
            exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
              tendsto_natCast_atTop_atTop
          have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(5 / 2) * (n : ℝ) * (2 * Real.pi)) *
              (y t - y' t) ^ 2) atTop (𝓝 0) := by
            simpa only [Function.comp_def, zero_mul] using
              (Real.tendsto_exp_atBot.comp hatBot).mul_const ((y t - y' t) ^ 2)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
            (fun _ ↦ sq_nonneg _) hbound
        have hsq0 : (y t - y' t) ^ 2 = 0 := tendsto_nhds_unique htend hzero
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      intro t₀
      have h := huniq t₀; dsimp [y'] at h; linarith
    have hdec : ∀ t : ℝ, rB_pos t 0 = -(rA_pos t 0) ∧ rB_pos t 1 = rA_pos t 1 :=
      seeingDouble_periodic_decouple 3 hpA_pos hpB_pos hdA_pos hdB_pos
    have ha_pos : 0 < y (Real.pi / 2) := xcen3_y_pi_div_two_pos hy_bnd hy_deriv
    have hb_nonpos : y 0 ≤ 0 := by
      have hpi := xcen3_y_pi_nonneg ha_pos hy_deriv
      have h0pi := hy_anti 0; simp only [zero_add] at h0pi; linarith
    have hx0_ge : 4 / 5 ≤ x 0 := xcen3_x_zero_ge_four_fifths hx_bnd hx_deriv
    have hxpi_abs : |x Real.pi| ≤ 3 / 4 := xcen3_abs_x_pi_le hx_per hx_bnd hx_deriv
    have hxpi2_ge : 3 / 4 ≤ x (Real.pi / 2) := xcen3_x_pi_div_two_ge hx0_ge hx_deriv
    have hx3pi2_abs : |x (3 * Real.pi / 2)| ≤ 37 / 50 :=
      xcen3_abs_x_three_pi_div_two_le hx_bnd hx_deriv
    let a : ℝ := y (Real.pi / 2)
    let b : ℝ := y 0
    let Δ₁ : ℝ := x 0 ^ 2 - x Real.pi ^ 2
    let Δ₂ : ℝ := x (Real.pi / 2) ^ 2 - x (3 * Real.pi / 2) ^ 2
    have hΔ₁_pos : 0 < Δ₁ := by
      have h1 : x Real.pi ^ 2 ≤ (3 / 4) ^ 2 := by
        rw [← sq_abs (x Real.pi)]; nlinarith [abs_nonneg (x Real.pi)]
      have h2 : (4 / 5 : ℝ) ^ 2 ≤ x 0 ^ 2 := by nlinarith
      dsimp [Δ₁]; linarith
    have hΔ₂_pos : 0 < Δ₂ := by
      have h1 : x (3 * Real.pi / 2) ^ 2 ≤ (37 / 50) ^ 2 := by
        rw [← sq_abs (x (3 * Real.pi / 2))]; nlinarith [abs_nonneg (x (3 * Real.pi / 2))]
      have h2 : (3 / 4 : ℝ) ^ 2 ≤ x (Real.pi / 2) ^ 2 := by nlinarith
      dsimp [Δ₂]; linarith
    have hnorm := rcRidgeSolution_mul_gram_add_smul_one X_pos Y_pos rcRegParam_pos
    change W_pos * _ = _ at hnorm
    have hX_eq : X_pos = Fin.append (qFeature ∘ symSample rA_pos) (qFeature ∘ symSample rB_pos) :=
      rfl
    have hY_eq : Y_pos = Fin.append (symSample (seeingDoubleInputA 3))
        (symSample (seeingDoubleInputB 3)) := rfl
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hypi' : rA_pos Real.pi 1 = -(rA_pos 0 1) := by simpa [y] using hy_anti 0
    have hy3pi2' : rA_pos (3 * Real.pi / 2) 1 = -(rA_pos (Real.pi / 2) 1) := by
      simpa [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, y] using
        hy_anti (Real.pi / 2)
    have hW_inr0 : W_pos 1 (Sum.inr 0) = 0 := by
      have := congrFun (congrFun hsq0 1) 0; simpa using this
    have hW_inr1 : W_pos 1 (Sum.inr 1) = 0 := by
      have := congrFun (congrFun hsq0 1) 1; simpa using this
    let G := sampleMatrix X_pos * (sampleMatrix X_pos)ᵀ + rcRegParam • 1
    have hrow_eq : ∀ col : Fin 2 ⊕ Fin 2,
        W_pos 1 (Sum.inl 0) * G (Sum.inl 0) col + W_pos 1 (Sum.inl 1) * G (Sum.inl 1) col =
          (sampleMatrix Y_pos * (sampleMatrix X_pos)ᵀ) 1 col := fun col ↦ by
      have h := congrFun (congrFun hnorm 1) col
      change (W_pos * G) 1 col = _ at h
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two,
        hW_inr0, hW_inr1, zero_mul, zero_mul, add_zero, add_zero] at h
      exact h
    have hG_01 : G (Sum.inl 1) (Sum.inl 0) = 0 := by
      have hreg : (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
          (Sum.inl 1) (Sum.inl 0) = 0 := by simp
      change (sampleMatrix X_pos * (sampleMatrix X_pos)ᵀ) (Sum.inl 1) (Sum.inl 0) +
          (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
            (Sum.inl 1) (Sum.inl 0) = 0
      rw [hreg, add_zero, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
      simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
        Function.comp_apply, qFeature_apply_inl, symSample_zero, symSample_one, symSample_two,
        symSample_three, (hdec _).1, (hdec _).2]
      ring
    have hYX_0 : (sampleMatrix Y_pos * (sampleMatrix X_pos)ᵀ) 1 (Sum.inl 0) = 0 := by
      rw [hY_eq, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
      simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
        Function.comp_apply, qFeature_apply_inl, symSample_zero, symSample_one, symSample_two,
        symSample_three, seeingDoubleInputA_one, seeingDoubleInputB_one, (hdec _).1]
      ring
    have hG_00_pos : 0 < G (Sum.inl 0) (Sum.inl 0) :=
      (posDef_sampleMatrix_mul_transpose_add_smul_one X_pos rcRegParam_pos).diag_pos
    have hW_inl0 : W_pos 1 (Sum.inl 0) = 0 := by
      have h0 := hrow_eq (Sum.inl 0)
      rw [hG_01, hYX_0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hG_00_pos.ne'
    have heq1 : W_pos 1 (Sum.inl 1) * (4 * (a ^ 2 + b ^ 2) + rcRegParam) = 20 * a := by
      have h1 := hrow_eq (Sum.inl 1)
      rw [hW_inl0, zero_mul, zero_add] at h1
      have hG11 : G (Sum.inl 1) (Sum.inl 1) = 4 * (a ^ 2 + b ^ 2) + rcRegParam := by
        have hreg : (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
            (Sum.inl 1) (Sum.inl 1) = rcRegParam := by simp
        change (sampleMatrix X_pos * (sampleMatrix X_pos)ᵀ) (Sum.inl 1) (Sum.inl 1) +
            (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
              (Sum.inl 1) (Sum.inl 1) = _
        rw [hreg, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
        simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
          Function.comp_apply, qFeature_apply_inl, symSample_zero, symSample_one, symSample_two,
          symSample_three, (hdec _).2, hypi', hy3pi2']
        dsimp only [a, b, y]; ring
      have hYX1 : (sampleMatrix Y_pos * (sampleMatrix X_pos)ᵀ) 1 (Sum.inl 1) = 20 * a := by
        rw [hY_eq, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
        simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
          Function.comp_apply, qFeature_apply_inl, symSample_zero, symSample_one, symSample_two,
          symSample_three, seeingDoubleInputA_one, seeingDoubleInputB_one, Real.sin_zero,
          Real.sin_pi_div_two, Real.sin_pi, hsin3, (hdec _).2, hy3pi2']
        dsimp only [a, y]; ring
      rwa [hG11, hYX1] at h1
    have heq2 : W_pos 1 (Sum.inl 1) * (2 * (b * Δ₁ + a * Δ₂)) = 10 * Δ₂ := by
      have h2 := hrow_eq (Sum.inr 0)
      rw [hW_inl0, zero_mul, zero_add] at h2
      have hG12 : G (Sum.inl 1) (Sum.inr 0) = 2 * (b * Δ₁ + a * Δ₂) := by
        have hreg : (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
            (Sum.inl 1) (Sum.inr 0) = 0 := by simp
        change (sampleMatrix X_pos * (sampleMatrix X_pos)ᵀ) (Sum.inl 1) (Sum.inr 0) +
            (rcRegParam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
              (Sum.inl 1) (Sum.inr 0) = _
        rw [hreg, add_zero, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
        simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
          Function.comp_apply, qFeature_apply_inl, qFeature_apply_inr, symSample_zero,
          symSample_one, symSample_two, symSample_three, (hdec _).1, (hdec _).2, hypi', hy3pi2']
        dsimp only [a, b, Δ₁, Δ₂, x, y]; ring
      have hYX2 : (sampleMatrix Y_pos * (sampleMatrix X_pos)ᵀ) 1 (Sum.inr 0) = 10 * Δ₂ := by
        rw [hY_eq, hX_eq, Matrix.mul_apply, sum_fin_four_add_four]
        simp only [Matrix.transpose_apply, sampleMatrix_apply, Fin.append_left, Fin.append_right,
          Function.comp_apply, qFeature_apply_inr, symSample_zero, symSample_one, symSample_two,
          symSample_three, seeingDoubleInputA_one, seeingDoubleInputB_one, Real.sin_zero,
          Real.sin_pi_div_two, Real.sin_pi, hsin3, (hdec _).1]
        dsimp only [Δ₂, x]; ring
      rwa [hG12, hYX2] at h2
    have hcross : 40 * a * b * Δ₁ = Δ₂ * (40 * b ^ 2 + 10 * rcRegParam) := by
      have h1' :
          W_pos 1 (Sum.inl 1) * (2 * (b * Δ₁ + a * Δ₂)) * (4 * (a ^ 2 + b ^ 2) + rcRegParam) =
            10 * Δ₂ * (4 * (a ^ 2 + b ^ 2) + rcRegParam) := by rw [heq2]
      have h2' :
          W_pos 1 (Sum.inl 1) * (4 * (a ^ 2 + b ^ 2) + rcRegParam) * (2 * (b * Δ₁ + a * Δ₂)) =
            20 * a * (2 * (b * Δ₁ + a * Δ₂)) := by rw [heq1]
      linarith
    change 0 < a at ha_pos
    change b ≤ 0 at hb_nonpos
    have hlhs : 40 * a * b * Δ₁ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hb_nonpos)
        hΔ₁_pos.le
    have hβ_pos : 0 < rcRegParam := rcRegParam_pos
    have hrhs : 0 < Δ₂ * (40 * b ^ 2 + 10 * rcRegParam) :=
      mul_pos hΔ₂_pos (by nlinarith [sq_nonneg b])
    linarith
  have hW_ne : W_neg ≠ W_pos := by
    intro h
    have hsq1 : readoutSquare W_neg = readoutSquare W_pos := congrArg readoutSquare h
    rw [hsq_eq] at hsq1
    apply hsq_ne; ext d j
    have := congrFun (congrFun hsq1 d) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at this ⊢; linarith
  exact ⟨rA_pos, rB_pos, rA_neg, rB_neg, hpA_pos, hpB_pos, hpA_neg, hpB_neg,
    hcA_pos, hcB_pos, hcA_neg, hcB_neg,
    fun t ↦ (hdA_pos t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    fun t ↦ (hdB_pos t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    fun t ↦ (hdA_neg t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    fun t ↦ (hdB_neg t).congr_deriv (openLoopField_two_fifths_half_win_eq _ t _).symm,
    hshiftA, hshiftB, hlin_eq, hsq_eq, hsq_ne, hW_ne⟩

end PmXcenParityWitness

end Papers.arxiv_2305_05799
